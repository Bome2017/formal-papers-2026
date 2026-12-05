module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deniz Sezer, Shanukie Vithana, Sara
   Hastings-Simon, Souren Iwazian, "A Static Mean Field Game for Optimal Renewable Energy
   Investment", arXiv:2607.03976, https://arxiv.org/abs/2607.03976. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03976.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import TauCeti.Analysis.PositiveDefinite.AddGroup
public import TauCeti.Probability.Quantile

import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.Analysis.Bochner.CharFun.PositiveDefinite
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Empirical Wind Resource, Revenue Regression, and Hybrid Covariance Structure

Formalizes empirical revenue and regression formulas (Sections 3--4), neutral log-wind scaling
and roughness-length inversion (Section 5.1), IDW interpolation, constrained sigmoid power
curves, NLS fitting, empirical quantile thresholds, and out-of-sample bias/CF_APE (Section 5.2),
and the rank-3 PCA, WLS residual correlation, dampened-oscillation covariance structure
(including collinear 1D positive semidefiniteness), and relative Frobenius error (Section 6) from
`arXiv:2607.03976`, using standard Lean axioms.

## Source correspondence & errata

- `StaticMFG.tex:553-668` (Secs 3--4), `714-745` (Sec 5.1), `747-965` (Sec 5.2), `1002-1064`
  (Sec 6).
- In `StaticMFG.tex:1032`, the paper claims via Bochner's theorem that the 2D radial kernel
  $C_X(h) = \exp(-\lambda \|h\|) \cos(\theta \|h\|)$ on $\mathbb{R}^2$ is positive definite.
  While positive definite on $\mathbb{R}$ for $\lambda \ge 0$
  (`isPositiveDefiniteSub_dampenedOscKernel_real`), the 2D claim fails in general and is refuted
  in `ErrataCounterexamples.lean`; `hybridFullCov_posSemidef` assumes `hKer` explicitly.
-/

public section

open scoped BigOperators Matrix NNReal ENNReal ComplexOrder
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2607_03976

private lemma posSemidef_rankOne_real {ι : Type*} (s : ι → ℝ) :
    Matrix.PosSemidef (Matrix.of fun i j : ι ↦ s i * s j) := by
  refine ⟨by ext i j; simp [mul_comm], fun x ↦ ?_⟩
  simp only [Matrix.of_apply, star_trivial]
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ xi * (s i * s j) * xj) =
      (x.sum fun i xi ↦ xi * s i) ^ 2 := by
    rw [sq, Finsupp.sum_mul]
    refine Finsupp.sum_congr fun i _ ↦ ?_
    rw [Finsupp.mul_sum]; exact Finsupp.sum_congr fun j _ ↦ by ring
  rw [hsum]; exact sq_nonneg _

section EmpiricalRevenueAndRegression

/-- Hourly revenue $r_t = P_t s_t - 0.37 P_t$ accounting for the AESO \$0.37/MWh charge. -/
def hourlyRevenue (P_gen s : ℝ) : ℝ := P_gen * s - 0.37 * P_gen

lemma hourlyRevenue_def (P_gen s : ℝ) :
    hourlyRevenue P_gen s = P_gen * s - 0.37 * P_gen := by rfl

lemma hourlyRevenue_eq_mul_sub (P_gen s : ℝ) :
    hourlyRevenue P_gen s = P_gen * (s - 0.37) := by rw [hourlyRevenue_def]; ring

lemma hourlyRevenue_mul_left (c P_gen s : ℝ) :
    hourlyRevenue (c * P_gen) s = c * hourlyRevenue P_gen s := by
  simp only [hourlyRevenue_def]; ring

/-- Normalized yearly revenue $R^{i,\tau} = (\sum_t r_t^{\tau,i}) / (\bar{S}^\tau c_i)$. -/
noncomputable def normalizedYearlyRevenue {T : ℕ} (P_gen s : Fin T → ℝ) (c : ℝ) : ℝ :=
  (∑ t : Fin T, hourlyRevenue (P_gen t) (s t)) / (((∑ t : Fin T, s t) / (T : ℝ)) * c)

lemma normalizedYearlyRevenue_def {T : ℕ} (P_gen s : Fin T → ℝ) (c : ℝ) :
    normalizedYearlyRevenue P_gen s c = (∑ t : Fin T, hourlyRevenue (P_gen t) (s t)) /
      (((∑ t : Fin T, s t) / (T : ℝ)) * c) := by rfl

theorem normalizedYearlyRevenue_mul_cf {T : ℕ} (cf s : Fin T → ℝ) {c : ℝ} (hc : c ≠ 0) :
    normalizedYearlyRevenue (fun t ↦ c * cf t) s c =
      (∑ t : Fin T, hourlyRevenue (cf t) (s t)) / ((∑ t : Fin T, s t) / (T : ℝ)) := by
  rw [normalizedYearlyRevenue_def]
  simp only [hourlyRevenue_mul_left, ← Finset.mul_sum]
  rw [mul_comm c, mul_div_mul_right _ _ hc]

theorem normalizedYearlyRevenue_nonneg {T : ℕ} {P_gen s : Fin T → ℝ} {c : ℝ} (hc : 0 < c)
    (hs_sum : 0 < ∑ t : Fin T, s t) (hP : ∀ t, 0 ≤ P_gen t) (hs : ∀ t, 0.37 ≤ s t) :
    0 ≤ normalizedYearlyRevenue P_gen s c := by
  rw [normalizedYearlyRevenue_def]
  refine div_nonneg (Finset.sum_nonneg fun t _ ↦ ?_)
    (mul_nonneg (div_nonneg hs_sum.le (Nat.cast_nonneg T)) hc.le)
  rw [hourlyRevenue_eq_mul_sub]; exact mul_nonneg (hP t) (sub_nonneg.mpr (hs t))

/-- Empirical mean capacity factor $\frac{1}{T} \sum_{t=1}^T W_{\mathrm{obs},t}$. -/
noncomputable def empiricalMeanCF {T : ℕ} (W_obs : Fin T → ℝ) : ℝ :=
  (∑ t : Fin T, W_obs t) / (T : ℝ)

lemma empiricalMeanCF_def {T : ℕ} (W_obs : Fin T → ℝ) :
    empiricalMeanCF W_obs = (∑ t : Fin T, W_obs t) / (T : ℝ) := by rfl

theorem empiricalMeanCF_const {T : ℕ} (hT : 0 < T) (a : ℝ) :
    empiricalMeanCF (fun _ : Fin T ↦ a) = a := by
  rw [empiricalMeanCF_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hT.ne')]

theorem empiricalMeanCF_mem_Icc {T : ℕ} (hT : 0 < T) {W_obs : Fin T → ℝ} {a b : ℝ}
    (hW : ∀ t, W_obs t ∈ Set.Icc a b) : empiricalMeanCF W_obs ∈ Set.Icc a b := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [empiricalMeanCF_def, Set.mem_Icc]
  refine ⟨(le_div_iff₀ hTpos).mpr ?_, (div_le_iff₀ hTpos).mpr ?_⟩
  · calc a * (T : ℝ) = ∑ _t : Fin T, a := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ t : Fin T, W_obs t := Finset.sum_le_sum fun t _ ↦ (hW t).1
  · calc ∑ t : Fin T, W_obs t ≤ ∑ _t : Fin T, b := Finset.sum_le_sum fun t _ ↦ (hW t).2
      _ = b * (T : ℝ) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]

/-- Mean of an observation vector restricted to a finite observation subset `S`. -/
noncomputable def empiricalSubsetMean {T : ℕ} (S : Finset (Fin T)) (W_obs : Fin T → ℝ) : ℝ :=
  (∑ t ∈ S, W_obs t) / (S.card : ℝ)

lemma empiricalSubsetMean_def {T : ℕ} (S : Finset (Fin T)) (W_obs : Fin T → ℝ) :
    empiricalSubsetMean S W_obs = (∑ t ∈ S, W_obs t) / (S.card : ℝ) := by rfl

lemma empiricalSubsetMean_univ {T : ℕ} (W_obs : Fin T → ℝ) :
    empiricalSubsetMean (Finset.univ : Finset (Fin T)) W_obs = empiricalMeanCF W_obs := by
  rw [empiricalSubsetMean_def, empiricalMeanCF_def, Finset.card_univ, Fintype.card_fin]

/-- Pairwise empirical covariance over jointly observed hours $\mathcal{T}_{ij}$. -/
noncomputable def empiricalPairwiseCov {T : ℕ} (Tij : Finset (Fin T)) (w_i w_j : Fin T → ℝ) : ℝ :=
  (∑ t ∈ Tij, (w_i t - empiricalSubsetMean Tij w_i) * (w_j t - empiricalSubsetMean Tij w_j)) /
    ((Tij.card : ℝ) - 1)

lemma empiricalPairwiseCov_def {T : ℕ} (Tij : Finset (Fin T)) (w_i w_j : Fin T → ℝ) :
    empiricalPairwiseCov Tij w_i w_j = (∑ t ∈ Tij,
      (w_i t - empiricalSubsetMean Tij w_i) * (w_j t - empiricalSubsetMean Tij w_j)) /
      ((Tij.card : ℝ) - 1) := by rfl

theorem empiricalPairwiseCov_symm {T : ℕ} (Tij : Finset (Fin T)) (w_i w_j : Fin T → ℝ) :
    empiricalPairwiseCov Tij w_i w_j = empiricalPairwiseCov Tij w_j w_i := by
  simp only [empiricalPairwiseCov_def]; congr 1
  exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _

theorem empiricalPairwiseCov_self_nonneg {T : ℕ} {Tij : Finset (Fin T)} (hTij : 1 < Tij.card)
    (w : Fin T → ℝ) : 0 ≤ empiricalPairwiseCov Tij w w := by
  rw [empiricalPairwiseCov_def]
  refine div_nonneg (Finset.sum_nonneg fun t _ ↦ mul_self_nonneg _) ?_
  have h1 : (1 : ℝ) < (Tij.card : ℝ) := by exact_mod_cast hTij
  linarith

/-- Pairwise empirical covariance matrix from per-farm observation sets `T_{ij} = obs i ∩ obs j`.
-/
noncomputable def empiricalCovMatrix {ι : Type*} {T : ℕ} (obs : ι → Finset (Fin T))
    (W_obs : ι → Fin T → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ empiricalPairwiseCov (obs i ∩ obs j) (W_obs i) (W_obs j)

lemma empiricalCovMatrix_def {ι : Type*} {T : ℕ} (obs : ι → Finset (Fin T))
    (W_obs : ι → Fin T → ℝ) : empiricalCovMatrix obs W_obs =
      Matrix.of fun i j ↦ empiricalPairwiseCov (obs i ∩ obs j) (W_obs i) (W_obs j) := by rfl

@[simp]
lemma empiricalCovMatrix_apply {ι : Type*} {T : ℕ} (obs : ι → Finset (Fin T))
    (W_obs : ι → Fin T → ℝ) (i j : ι) : empiricalCovMatrix obs W_obs i j =
      empiricalPairwiseCov (obs i ∩ obs j) (W_obs i) (W_obs j) := by rfl

theorem empiricalCovMatrix_isSymm {ι : Type*} {T : ℕ} (obs : ι → Finset (Fin T))
    (W_obs : ι → Fin T → ℝ) : (empiricalCovMatrix obs W_obs).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, empiricalCovMatrix_apply, Finset.inter_comm]
  exact empiricalPairwiseCov_symm _ _ _

/-- When all farms share an observation window `S` of cardinality `≥ 2`, `empiricalCovMatrix` is
positive semidefinite. -/
theorem empiricalCovMatrix_posSemidef_of_const_obs {ι : Type*} {T : ℕ} {S : Finset (Fin T)}
    (hS : 1 < S.card) (W_obs : ι → Fin T → ℝ) :
    (empiricalCovMatrix (fun _ ↦ S) W_obs).PosSemidef := by
  have hden : 0 ≤ ((S.card : ℝ) - 1)⁻¹ := by
    have h1 : (1 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
    exact inv_nonneg.mpr (sub_nonneg.mpr h1.le)
  have heq : empiricalCovMatrix (fun _ ↦ S) W_obs = ((S.card : ℝ) - 1)⁻¹ •
      ∑ t ∈ S, Matrix.of (fun i j : ι ↦ (W_obs i t - empiricalSubsetMean S (W_obs i)) *
        (W_obs j t - empiricalSubsetMean S (W_obs j))) := by
    ext i j; simp only [empiricalCovMatrix_apply, Finset.inter_self, empiricalPairwiseCov_def,
      Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [heq]
  exact (Matrix.posSemidef_sum S fun t _ ↦ posSemidef_rankOne_real fun i ↦
    W_obs i t - empiricalSubsetMean S (W_obs i)).smul hden

/-- Regression prediction $\hat{\lambda}\,\mathrm{meanCF} - \hat{\sigma} \sum_j c_j
\widehat{\Sigma}_{ij}$ (`StaticMFG.tex`, eq. `\eqref{eq:regression}`). -/
def regressionPredictedRevenue {ι : Type*} [Fintype ι] (lamHat sigHat meanCF : ℝ)
    (capVec : ι → ℝ) (empCov : Matrix ι ι ℝ) (i : ι) : ℝ :=
  lamHat * meanCF - sigHat * ∑ j : ι, capVec j * empCov i j

lemma regressionPredictedRevenue_def {ι : Type*} [Fintype ι] (lamHat sigHat meanCF : ℝ)
    (capVec : ι → ℝ) (empCov : Matrix ι ι ℝ) (i : ι) :
    regressionPredictedRevenue lamHat sigHat meanCF capVec empCov i =
      lamHat * meanCF - sigHat * ∑ j : ι, capVec j * empCov i j := by rfl

theorem regressionPredictedRevenue_eq_tildeF {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (P : Measure Ω) (W : ι → Ω → ℝ) (lamHat sigHat : ℝ) (capVec : ι → ℝ) (i : ι) :
    regressionPredictedRevenue lamHat sigHat (expectedCF P W i) capVec (windCovMatrix P W) i =
      tildeF P W lamHat sigHat capVec i := by
  rw [regressionPredictedRevenue_def, tildeF_apply]; congr 2
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

end EmpiricalRevenueAndRegression

section LogWindProfile

/-- Neutral log-wind height scaling $u(z_2) = u(z_1) \frac{\ln(z_2/z_0)}{\ln(z_1/z_0)}$. -/
noncomputable def logWindSpeed (u1 z1 z2 z0 : ℝ) : ℝ :=
  u1 * (Real.log (z2 / z0) / Real.log (z1 / z0))

lemma logWindSpeed_def (u1 z1 z2 z0 : ℝ) :
    logWindSpeed u1 z1 z2 z0 = u1 * (Real.log (z2 / z0) / Real.log (z1 / z0)) := by rfl

/-- Inverted roughness length
$\hat{z}_0 = \exp\bigl((u_1 \ln z_2 - u_2 \ln z_1) / (u_1 - u_2)\bigr)$. -/
noncomputable def roughnessLengthEst (u1 u2 z1 z2 : ℝ) : ℝ :=
  Real.exp ((u1 * Real.log z2 - u2 * Real.log z1) / (u1 - u2))

lemma roughnessLengthEst_def (u1 u2 z1 z2 : ℝ) : roughnessLengthEst u1 u2 z1 z2 =
    Real.exp ((u1 * Real.log z2 - u2 * Real.log z1) / (u1 - u2)) := by rfl

theorem roughnessLengthEst_pos (u1 u2 z1 z2 : ℝ) : 0 < roughnessLengthEst u1 u2 z1 z2 :=
  Real.exp_pos _

theorem logWindSpeed_eq_of_neutral {uStar kappa z0 z1 z2 : ℝ} {u : ℝ → ℝ} (huStar : uStar ≠ 0)
    (hkappa : kappa ≠ 0) (hz0 : 0 < z0) (hz1 : 0 < z1) (hne : z0 ≠ z1)
    (hprof : ∀ z, 0 < z → u z = (uStar / kappa) * Real.log (z / z0)) (hz2 : 0 < z2) :
    u z2 = logWindSpeed (u z1) z1 z2 z0 := by
  have hdiv_pos : 0 < z1 / z0 := div_pos hz1 hz0
  have hdiv_ne : z1 / z0 ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hz0.ne').mp h1).symm
  have hlog_ne : Real.log (z1 / z0) ≠ 0 := fun hlog ↦ by
    rcases Real.log_eq_zero.mp hlog with h0 | h1 | hm <;> [linarith; exact hdiv_ne h1; linarith]
  rw [logWindSpeed_def, hprof z2 hz2, hprof z1 hz1]
  have hfac : uStar / kappa ≠ 0 := div_ne_zero huStar hkappa
  field_simp [hlog_ne, hfac]

/-- Equivalence between height scaling and surface-roughness inversion on valid parameters. -/
theorem logWindSpeed_eq_iff_roughnessLengthEst_eq {u1 u2 z1 z2 z0 : ℝ}
    (hz0 : 0 < z0) (hz1 : 0 < z1) (hz2 : 0 < z2) (hne_z : z0 ≠ z1) (hne_u : u1 ≠ u2) :
    u2 = logWindSpeed u1 z1 z2 z0 ↔ z0 = roughnessLengthEst u1 u2 z1 z2 := by
  have hdiv1_pos : 0 < z1 / z0 := div_pos hz1 hz0
  have hdiv1_ne : z1 / z0 ≠ 1 := fun h1 ↦ hne_z ((div_eq_one_iff_eq hz0.ne').mp h1).symm
  have hlog_div1 : Real.log (z1 / z0) = Real.log z1 - Real.log z0 := Real.log_div hz1.ne' hz0.ne'
  have hlog_div2 : Real.log (z2 / z0) = Real.log z2 - Real.log z0 := Real.log_div hz2.ne' hz0.ne'
  have hden_log : Real.log z1 - Real.log z0 ≠ 0 := by
    rw [← hlog_div1]; intro h0
    rcases Real.log_eq_zero.mp h0 with h | h | h <;> [linarith; exact hdiv1_ne h; linarith]
  have hden_u : u1 - u2 ≠ 0 := sub_ne_zero.mpr hne_u
  rw [logWindSpeed_def, roughnessLengthEst_def, hlog_div1, hlog_div2]
  refine ⟨fun hu2 ↦ ?_, fun hz0_eq ↦ ?_⟩
  · have hmul : u2 * (Real.log z1 - Real.log z0) = u1 * (Real.log z2 - Real.log z0) := by
      rw [hu2]; field_simp [hden_log]
    have hlogz0 : Real.log z0 = (u1 * Real.log z2 - u2 * Real.log z1) / (u1 - u2) := by
      rw [eq_div_iff hden_u]; linarith
    rw [← hlogz0, Real.exp_log hz0]
  · have hlogz0 : Real.log z0 = (u1 * Real.log z2 - u2 * Real.log z1) / (u1 - u2) := by
      conv_lhs => rw [hz0_eq]; exact Real.log_exp _
    have hmul : (u1 - u2) * Real.log z0 = u1 * Real.log z2 - u2 * Real.log z1 := by
      rw [hlogz0, mul_div_cancel₀ _ hden_u]
    rw [← mul_div_assoc, eq_div_iff hden_log]; linarith

end LogWindProfile

section PowerCurveAndIDW

/-- Inverse-distance weight $(d(x, y))^{-1}$ between two spatial locations. -/
noncomputable def invDistWeight {E : Type*} [PseudoMetricSpace E] (x y : E) : ℝ := (dist x y)⁻¹

lemma invDistWeight_def {E : Type*} [PseudoMetricSpace E] (x y : E) :
    invDistWeight x y = (dist x y)⁻¹ := by rfl

lemma invDistWeight_nonneg {E : Type*} [PseudoMetricSpace E] (x y : E) :
    0 ≤ invDistWeight x y := inv_nonneg.mpr dist_nonneg

lemma invDistWeight_pos {E : Type*} [MetricSpace E] {x y : E} (hxy : x ≠ y) :
    0 < invDistWeight x y := inv_pos.mpr (dist_pos.mpr hxy)

/-- Weighted average of station wind speeds over a finite station set `S`. -/
noncomputable def idwWindSpeed {ιS : Type*} (S : Finset ιS) (w u : ιS → ℝ) : ℝ :=
  (∑ s ∈ S, w s * u s) / (∑ s ∈ S, w s)

lemma idwWindSpeed_def {ιS : Type*} (S : Finset ιS) (w u : ιS → ℝ) :
    idwWindSpeed S w u = (∑ s ∈ S, w s * u s) / (∑ s ∈ S, w s) := by rfl

theorem idwWindSpeed_mem_Icc {ιS : Type*} (S : Finset ιS) {w u : ιS → ℝ} {uMin uMax : ℝ}
    (hw_nonneg : ∀ s ∈ S, 0 ≤ w s) (hw_pos : 0 < ∑ s ∈ S, w s)
    (hu : ∀ s ∈ S, u s ∈ Set.Icc uMin uMax) : idwWindSpeed S w u ∈ Set.Icc uMin uMax := by
  rw [idwWindSpeed_def, Set.mem_Icc]
  refine ⟨(le_div_iff₀ hw_pos).mpr ?_, (div_le_iff₀ hw_pos).mpr ?_⟩
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun s hs ↦
      by rw [mul_comm uMin]; exact mul_le_mul_of_nonneg_left (hu s hs).1 (hw_nonneg s hs)
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun s hs ↦
      by rw [mul_comm uMax]; exact mul_le_mul_of_nonneg_left (hu s hs).2 (hw_nonneg s hs)

theorem idwWindSpeed_mem_Icc_inf'_sup' {ιS : Type*} {S : Finset ιS} (hS : S.Nonempty)
    {w u : ιS → ℝ} (hw_nonneg : ∀ s ∈ S, 0 ≤ w s) (hw_pos : 0 < ∑ s ∈ S, w s) :
    idwWindSpeed S w u ∈ Set.Icc (S.inf' hS u) (S.sup' hS u) :=
  idwWindSpeed_mem_Icc S hw_nonneg hw_pos fun _ hs ↦ ⟨Finset.inf'_le u hs, Finset.le_sup' u hs⟩

theorem idwWindSpeed_invDist_mem_Icc {ιS E : Type*} [MetricSpace E] {S : Finset ιS}
    (hS : S.Nonempty) {x : E} {loc : ιS → E} (hloc : ∀ s ∈ S, loc s ≠ x) (u : ιS → ℝ) :
    idwWindSpeed S (fun s ↦ invDistWeight x (loc s)) u ∈
      Set.Icc (S.inf' hS u) (S.sup' hS u) := by
  refine idwWindSpeed_mem_Icc_inf'_sup' hS (fun s _ ↦ invDistWeight_nonneg x (loc s)) ?_
  obtain ⟨s0, hs0⟩ := hS
  exact Finset.sum_pos' (fun s _ ↦ invDistWeight_nonneg x (loc s))
    ⟨s0, hs0, invDistWeight_pos (hloc s0 hs0).symm⟩

/-- Constrained logistic sigmoid power curve (`StaticMFG.tex`, eq. `\eqref{eq:sigmoid}`). -/
noncomputable def constrainedSigmoidCF (vMin vMax alpha beta v : ℝ) : ℝ :=
  if v < vMin then 0 else if v ≤ vMax then Real.sigmoid (beta * (v - alpha)) else 1

lemma constrainedSigmoidCF_def (vMin vMax alpha beta v : ℝ) :
    constrainedSigmoidCF vMin vMax alpha beta v = if v < vMin then 0 else
      if v ≤ vMax then Real.sigmoid (beta * (v - alpha)) else 1 := by rfl

lemma constrainedSigmoidCF_of_lt {vMin vMax alpha beta v : ℝ} (hv : v < vMin) :
    constrainedSigmoidCF vMin vMax alpha beta v = 0 := by
  rw [constrainedSigmoidCF_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hv h

lemma constrainedSigmoidCF_of_mem_Icc {vMin vMax alpha beta v : ℝ} (hv : v ∈ Set.Icc vMin vMax) :
    constrainedSigmoidCF vMin vMax alpha beta v = Real.sigmoid (beta * (v - alpha)) := by
  rw [constrainedSigmoidCF_def, ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge hv.1 h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hv.2).elim]

lemma constrainedSigmoidCF_of_gt {vMin vMax alpha beta v : ℝ} (hv1 : vMin ≤ v)
    (hv2 : vMax < v) : constrainedSigmoidCF vMin vMax alpha beta v = 1 := by
  rw [constrainedSigmoidCF_def, ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge hv1 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hv2 h).elim]

theorem constrainedSigmoidCF_mem_Icc (vMin vMax alpha beta v : ℝ) :
    constrainedSigmoidCF vMin vMax alpha beta v ∈ Set.Icc (0 : ℝ) 1 := by
  rw [constrainedSigmoidCF_def]; split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩
  · exact ⟨zero_le_one, le_rfl⟩

theorem constrainedSigmoidCF_inflection {vMin vMax alpha beta : ℝ}
    (halpha : alpha ∈ Set.Icc vMin vMax) :
    constrainedSigmoidCF vMin vMax alpha beta alpha = 1 / 2 := by
  rw [constrainedSigmoidCF_of_mem_Icc halpha, sub_self, mul_zero, Real.sigmoid_zero, one_div]

theorem constrainedSigmoidCF_monotone (vMin vMax alpha : ℝ) {beta : ℝ} (hbeta : 0 ≤ beta) :
    Monotone (constrainedSigmoidCF vMin vMax alpha beta) := by
  intro v1 v2 h12
  by_cases hv1 : v1 < vMin
  · rw [constrainedSigmoidCF_of_lt hv1]
    exact (constrainedSigmoidCF_mem_Icc vMin vMax alpha beta v2).1
  · have hv1_ge : vMin ≤ v1 := not_lt.mp hv1
    have hv2_ge : vMin ≤ v2 := hv1_ge.trans h12
    by_cases hv1_le : v1 ≤ vMax
    · rw [constrainedSigmoidCF_of_mem_Icc ⟨hv1_ge, hv1_le⟩]
      by_cases hv2_le : v2 ≤ vMax
      · rw [constrainedSigmoidCF_of_mem_Icc ⟨hv2_ge, hv2_le⟩]
        exact Real.sigmoid_le (mul_le_mul_of_nonneg_left (sub_le_sub_right h12 alpha) hbeta)
      · rw [constrainedSigmoidCF_of_gt hv2_ge (not_le.mp hv2_le)]; exact Real.sigmoid_le_one _
    · have hv1_gt : vMax < v1 := not_le.mp hv1_le
      rw [constrainedSigmoidCF_of_gt hv1_ge hv1_gt,
        constrainedSigmoidCF_of_gt hv2_ge (hv1_gt.trans_le h12)]

theorem constrainedSigmoidCF_strictMonoOn (vMin vMax alpha : ℝ) {beta : ℝ} (hbeta : 0 < beta) :
    StrictMonoOn (constrainedSigmoidCF vMin vMax alpha beta) (Set.Icc vMin vMax) := by
  intro v1 hv1 v2 hv2 h12
  rw [constrainedSigmoidCF_of_mem_Icc hv1, constrainedSigmoidCF_of_mem_Icc hv2]
  exact Real.sigmoid_lt (mul_lt_mul_of_pos_left (sub_lt_sub_right h12 alpha) hbeta)

theorem measurable_constrainedSigmoidCF (vMin vMax alpha beta : ℝ) :
    Measurable (constrainedSigmoidCF vMin vMax alpha beta) := by
  have hsig : Measurable fun v : ℝ ↦ Real.sigmoid (beta * (v - alpha)) :=
    (continuous_sigmoid.comp (continuous_const.mul (continuous_id.sub continuous_const))).measurable
  have hfun : constrainedSigmoidCF vMin vMax alpha beta = fun v ↦
      if v < vMin then 0 else if v ≤ vMax then Real.sigmoid (beta * (v - alpha)) else 1 := by
    ext v; exact constrainedSigmoidCF_def vMin vMax alpha beta v
  rw [hfun]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iic hsig measurable_const)

theorem memLp_constrainedSigmoidCF {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (vMin vMax alpha beta : ℝ) {v : Ω → ℝ} (hv : Measurable v) :
    MemLp (fun ω ↦ constrainedSigmoidCF vMin vMax alpha beta (v ω)) 2 P := by
  refine MemLp.of_bound ((measurable_constrainedSigmoidCF vMin vMax alpha beta).comp
    hv).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hmem := constrainedSigmoidCF_mem_Icc vMin vMax alpha beta (v ω)
  rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]; exact hmem.2

/-- Link to `Defs.windCovMatrix_posSemidef`: spatial covariance matrix of constrained sigmoid
capacity factors driven by measurable wind speeds on a finite measure space is PSD. -/
theorem windCovMatrix_constrainedSigmoidCF_posSemidef {ιX Ω : Type*} [Finite ιX]
    [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (vMin vMax alpha beta : ιX → ℝ)
    {v : ιX → Ω → ℝ} (hv : ∀ x, Measurable (v x)) :
    (windCovMatrix P fun x ω ↦
      constrainedSigmoidCF (vMin x) (vMax x) (alpha x) (beta x) (v x ω)).PosSemidef :=
  windCovMatrix_posSemidef P fun x ↦
    memLp_constrainedSigmoidCF P (vMin x) (vMax x) (alpha x) (beta x) (hv x)

/-- Normalized empirical capacity factor $\mathrm{CF}_{i,t} = P_{i,t} / P_i^{\max}$. -/
noncomputable def normEmpiricalCF (P_gen P_max : ℝ) : ℝ := P_gen / P_max

lemma normEmpiricalCF_def (P_gen P_max : ℝ) :
    normEmpiricalCF P_gen P_max = P_gen / P_max := by rfl

theorem normEmpiricalCF_mem_Icc {P_gen P_max : ℝ} (hmax : 0 < P_max) (h0 : 0 ≤ P_gen)
    (hle : P_gen ≤ P_max) : normEmpiricalCF P_gen P_max ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg h0 hmax.le, (div_le_one hmax).mpr hle⟩

/-- Empirical probability measure on `ℝ` associated with a finite wind-speed sample. -/
noncomputable def empiricalSpeedMeasure {T : ℕ} (v : Fin T → ℝ) : Measure ℝ :=
  (T : ℝ≥0∞)⁻¹ • ∑ t : Fin T, Measure.dirac (v t)

lemma empiricalSpeedMeasure_def {T : ℕ} (v : Fin T → ℝ) :
    empiricalSpeedMeasure v = (T : ℝ≥0∞)⁻¹ • ∑ t : Fin T, Measure.dirac (v t) := by rfl

lemma isProbabilityMeasure_empiricalSpeedMeasure {T : ℕ} (hT : 0 < T) (v : Fin T → ℝ) :
    IsProbabilityMeasure (empiricalSpeedMeasure v) := by
  refine ⟨?_⟩
  rw [empiricalSpeedMeasure_def, ← Measure.sum_fintype, smul_apply,
    Measure.sum_apply _ MeasurableSet.univ, smul_eq_mul, tsum_fintype]
  simp only [measure_univ, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hT.ne') (ENNReal.natCast_ne_top T)

/-- Empirical $p$-quantile $Q_p(v)$ via `MeasureTheory.Measure.quantile`. -/
noncomputable def empiricalQuantile {T : ℕ} (v : Fin T → ℝ) (p : ℝ) : ℝ :=
  (empiricalSpeedMeasure v).quantile p

lemma empiricalQuantile_def {T : ℕ} (v : Fin T → ℝ) (p : ℝ) :
    empiricalQuantile v p = (empiricalSpeedMeasure v).quantile p := by rfl

theorem empiricalQuantile_mem_Icc {T : ℕ} (hT : 0 < T) {v : Fin T → ℝ} {a b p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hv : ∀ t, v t ∈ Set.Icc a b) :
    empiricalQuantile v p ∈ Set.Icc a b := by
  have : IsProbabilityMeasure (empiricalSpeedMeasure v) :=
    isProbabilityMeasure_empiricalSpeedMeasure hT v
  rw [empiricalQuantile_def]
  refine Set.ordConnected_Icc.quantile_mem ?_ hp0 hp1
  simpa [ae_iff, empiricalSpeedMeasure_def, ← Measure.sum_fintype, smul_apply,
    Measure.sum_apply_of_countable] using hv

/-- Count $n_{\mathrm{low}} = \#\{t : P_t < 1\}$ of low-power hours. -/
noncomputable def lowPowerCount {T : ℕ} (P_gen : Fin T → ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun t : Fin T ↦ P_gen t < 1).card

/-- Count $n_{\mathrm{high}} = \#\{t : P_t > P_{\max} - 2\}$ of high-power hours. -/
noncomputable def highPowerCount {T : ℕ} (P_gen : Fin T → ℝ) (P_max : ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun t : Fin T ↦ P_max - 2 < P_gen t).card

/-- Lower quantile probability $p_0 = n_{\mathrm{low}} / T$. -/
noncomputable def lowThresholdProb {T : ℕ} (P_gen : Fin T → ℝ) : ℝ :=
  (lowPowerCount P_gen : ℝ) / (T : ℝ)

lemma lowThresholdProb_def {T : ℕ} (P_gen : Fin T → ℝ) :
    lowThresholdProb P_gen = (lowPowerCount P_gen : ℝ) / (T : ℝ) := by rfl

/-- Upper quantile probability $p_1 = 1 - n_{\mathrm{high}} / T$. -/
noncomputable def highThresholdProb {T : ℕ} (P_gen : Fin T → ℝ) (P_max : ℝ) : ℝ :=
  1 - (highPowerCount P_gen P_max : ℝ) / (T : ℝ)

lemma highThresholdProb_def {T : ℕ} (P_gen : Fin T → ℝ) (P_max : ℝ) :
    highThresholdProb P_gen P_max = 1 - (highPowerCount P_gen P_max : ℝ) / (T : ℝ) := by rfl

/-- Empirical cut-in threshold $v_{\min} = Q_{p_0}(v)$. -/
noncomputable def thresholdWindMin {T : ℕ} (P_gen v : Fin T → ℝ) : ℝ :=
  empiricalQuantile v (lowThresholdProb P_gen)

lemma thresholdWindMin_def {T : ℕ} (P_gen v : Fin T → ℝ) :
    thresholdWindMin P_gen v = empiricalQuantile v (lowThresholdProb P_gen) := by rfl

/-- Empirical rated-power threshold $v_{\max} = Q_{p_1}(v)$. -/
noncomputable def thresholdWindMax {T : ℕ} (P_gen v : Fin T → ℝ) (P_max : ℝ) : ℝ :=
  empiricalQuantile v (highThresholdProb P_gen P_max)

lemma thresholdWindMax_def {T : ℕ} (P_gen v : Fin T → ℝ) (P_max : ℝ) : thresholdWindMax P_gen v
    P_max = empiricalQuantile v (highThresholdProb P_gen P_max) := by rfl

theorem lowThresholdProb_le_highThresholdProb {T : ℕ} (hT : 0 < T) {P_gen : Fin T → ℝ}
    {P_max : ℝ} (hmax : 3 ≤ P_max) :
    lowThresholdProb P_gen ≤ highThresholdProb P_gen P_max := by
  classical
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hdisj : Disjoint (Finset.univ.filter fun t : Fin T ↦ P_gen t < 1)
      (Finset.univ.filter fun t : Fin T ↦ P_max - 2 < P_gen t) := by
    rw [Finset.disjoint_filter]; intro t _ hlt hgt; linarith
  have hcard : lowPowerCount P_gen + highPowerCount P_gen P_max ≤ T := by
    rw [lowPowerCount, highPowerCount, ← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)
  have hreal : (lowPowerCount P_gen : ℝ) + (highPowerCount P_gen P_max : ℝ) ≤ T := by
    exact_mod_cast hcard
  rw [lowThresholdProb_def, highThresholdProb_def, le_sub_iff_add_le, ← add_div, div_le_one hTpos]
  exact hreal

theorem thresholdWindMin_le_thresholdWindMax {T : ℕ} (hT : 0 < T) {P_gen v : Fin T → ℝ}
    {P_max : ℝ} (hmax : 3 ≤ P_max) (hp0 : 0 < lowThresholdProb P_gen)
    (hp1 : highThresholdProb P_gen P_max < 1) :
    thresholdWindMin P_gen v ≤ thresholdWindMax P_gen v P_max := by
  have hle := lowThresholdProb_le_highThresholdProb (P_gen := P_gen) hT hmax
  exact (empiricalSpeedMeasure v).monotoneOn_quantile
    ⟨hp0, hle.trans_lt hp1⟩ ⟨hp0.trans_le hle, hp1⟩ hle

/-- Non-linear least squares objective for fitting the sigmoid power curve over the operational
wind-speed window `[vMin, vMax]` (`StaticMFG.tex:846-852`, eq. `\eqref{eq:nls}`). -/
noncomputable def sigmoidNlsObj {T : ℕ} (v cf : Fin T → ℝ)
    (vMin vMax alpha beta : ℝ) : ℝ := by
  classical
  exact ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ v t ∈ Set.Icc vMin vMax),
    (cf t - Real.sigmoid (beta * (v t - alpha))) ^ 2

lemma sigmoidNlsObj_def {T : ℕ} (v cf : Fin T → ℝ) (vMin vMax alpha beta : ℝ)
    [DecidablePred (fun t : Fin T ↦ v t ∈ Set.Icc vMin vMax)] :
    sigmoidNlsObj v cf vMin vMax alpha beta =
      ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ v t ∈ Set.Icc vMin vMax),
        (cf t - Real.sigmoid (beta * (v t - alpha))) ^ 2 := by
  rw [sigmoidNlsObj]; convert rfl

theorem sigmoidNlsObj_nonneg {T : ℕ} (v cf : Fin T → ℝ) (vMin vMax alpha beta : ℝ) :
    0 ≤ sigmoidNlsObj v cf vMin vMax alpha beta := by
  classical
  rw [sigmoidNlsObj_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem sigmoidNlsObj_eq_sum_constrainedSigmoidCF {T : ℕ} (v cf : Fin T → ℝ)
    (vMin vMax alpha beta : ℝ) [DecidablePred (fun t : Fin T ↦ v t ∈ Set.Icc vMin vMax)] :
    sigmoidNlsObj v cf vMin vMax alpha beta =
      ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ v t ∈ Set.Icc vMin vMax),
        (cf t - constrainedSigmoidCF vMin vMax alpha beta (v t)) ^ 2 := by
  rw [sigmoidNlsObj_def]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [constrainedSigmoidCF_of_mem_Icc (Finset.mem_filter.mp ht).2]

theorem sigmoidNlsObj_eq_zero_iff {T : ℕ} (v cf : Fin T → ℝ) (vMin vMax alpha beta : ℝ) :
    sigmoidNlsObj v cf vMin vMax alpha beta = 0 ↔
      ∀ t : Fin T, v t ∈ Set.Icc vMin vMax → cf t = Real.sigmoid (beta * (v t - alpha)) := by
  classical
  rw [sigmoidNlsObj_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sq_eq_zero_iff, sub_eq_zero]

/-- Out-of-sample mean capacity factor bias $\overline{\mathrm{ECF}} - \overline{\mathrm{ACF}}$
(`StaticMFG.tex:963`, Table `tab:oos_validation`). -/
noncomputable def oosMeanBias {T : ℕ} (ecf acf : Fin T → ℝ) : ℝ :=
  empiricalMeanCF ecf - empiricalMeanCF acf

lemma oosMeanBias_def {T : ℕ} (ecf acf : Fin T → ℝ) :
    oosMeanBias ecf acf = empiricalMeanCF ecf - empiricalMeanCF acf := by rfl

theorem oosMeanBias_self {T : ℕ} (cf : Fin T → ℝ) : oosMeanBias cf cf = 0 := by
  rw [oosMeanBias_def, sub_self]

/-- Out-of-sample mean capacity factor absolute percentage error
$100 |\overline{\mathrm{ECF}} - \overline{\mathrm{ACF}}| / \overline{\mathrm{ACF}}$
(`StaticMFG.tex:963`, Table `tab:oos_validation`). -/
noncomputable def oosMeanCFAPE {T : ℕ} (ecf acf : Fin T → ℝ) : ℝ :=
  100 * |oosMeanBias ecf acf| / empiricalMeanCF acf

lemma oosMeanCFAPE_def {T : ℕ} (ecf acf : Fin T → ℝ) :
    oosMeanCFAPE ecf acf = 100 * |oosMeanBias ecf acf| / empiricalMeanCF acf := by rfl

theorem oosMeanCFAPE_nonneg {T : ℕ} (ecf : Fin T → ℝ) {acf : Fin T → ℝ}
    (hacf : 0 ≤ empiricalMeanCF acf) : 0 ≤ oosMeanCFAPE ecf acf := by
  rw [oosMeanCFAPE_def]
  exact div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hacf

theorem oosMeanCFAPE_self {T : ℕ} (cf : Fin T → ℝ) : oosMeanCFAPE cf cf = 0 := by
  rw [oosMeanCFAPE_def, oosMeanBias_self, abs_zero, mul_zero, zero_div]

end PowerCurveAndIDW

section HybridCovarianceModel

/-- Spatially dampened oscillation correlation kernel
$C_X(r) = \exp(-\lambda r) \cos(\theta r)$ (`StaticMFG.tex`, eq. `\eqref{eq:covariance_kernel}`). -/
noncomputable def dampenedOscKernel (lam theta r : ℝ) : ℝ :=
  Real.exp (-lam * r) * Real.cos (theta * r)

lemma dampenedOscKernel_def (lam theta r : ℝ) :
    dampenedOscKernel lam theta r = Real.exp (-lam * r) * Real.cos (theta * r) := by rfl

@[simp]
lemma dampenedOscKernel_zero (lam theta : ℝ) : dampenedOscKernel lam theta 0 = 1 := by
  simp [dampenedOscKernel_def]

theorem abs_dampenedOscKernel_le_one {lam r : ℝ} (theta : ℝ) (hlam : 0 ≤ lam) (hr : 0 ≤ r) :
    |dampenedOscKernel lam theta r| ≤ 1 := by
  rw [dampenedOscKernel_def, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-lam * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  exact (mul_le_mul hexp (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- On `ℝ`, $r \mapsto \exp(-\lambda |r|) \cos(\theta |r|)$ is positive definite for all
$\lambda \ge 0$ and $\theta \in \mathbb{R}$ via `TauCeti.Probability.charFun_cauchyMeasure`. -/
theorem isPositiveDefiniteSub_dampenedOscKernel_real {lam : ℝ} (hlam : 0 ≤ lam) (theta : ℝ) :
    TauCeti.IsPositiveDefiniteSub (fun r : ℝ ↦ (dampenedOscKernel lam theta |r| : ℂ)) := by
  let γ : ℝ≥0 := ⟨lam, hlam⟩
  have hre : TauCeti.IsPositiveDefiniteSub
      (fun r : ℝ ↦ ((charFun (cauchyMeasure theta γ) r).re : ℂ)) :=
    (TauCeti.isPositiveDefiniteSub_charFun (μ := cauchyMeasure theta γ)).re
  convert hre using 1
  ext r; rw [TauCeti.Probability.charFun_cauchyMeasure, Complex.exp_re]; congr 1
  rw [dampenedOscKernel_def]
  have hγ : (γ : ℝ) = lam := rfl
  have hre_arg : ((r : ℂ) * (theta : ℂ) * Complex.I - ((γ : ℝ) : ℂ) * ((|r| : ℝ) : ℂ)).re =
      -lam * |r| := by rw [hγ]; simp
  have him_arg : ((r : ℂ) * (theta : ℂ) * Complex.I - ((γ : ℝ) : ℂ) * ((|r| : ℝ) : ℂ)).im =
      r * theta := by simp
  have hcos : Real.cos (theta * |r|) = Real.cos (r * theta) := by
    rcases abs_choice r with h | h <;> simp [h, mul_comm, Real.cos_neg]
  rw [hre_arg, him_arg, hcos]

theorem posSemidef_dampenedOscKernel_real {ιX : Type*} {lam : ℝ} (hlam : 0 ≤ lam) (theta : ℝ)
    (X : ιX → ℝ) :
    (Matrix.of fun i j : ιX ↦ dampenedOscKernel lam theta |X i - X j|).PosSemidef :=
  Matrix.posSemidef_ofReal_iff.mp
    ((isPositiveDefiniteSub_dampenedOscKernel_real hlam theta).posSemidef.submatrix X)

theorem posSemidef_dampenedOscKernel_real_dist {ιX : Type*} {lam : ℝ} (hlam : 0 ≤ lam)
    (theta : ℝ) (X : ιX → ℝ) :
    (Matrix.of fun i j : ιX ↦ dampenedOscKernel lam theta (dist (X i) (X j))).PosSemidef := by
  simpa only [Real.dist_eq] using posSemidef_dampenedOscKernel_real hlam theta X

/-- Rank-3 PCA covariance $\mathbf{\Phi}^3 \mathbf{\Lambda}_3 (\mathbf{\Phi}^3)^\top$
(`StaticMFG.tex:1050`). -/
def pcaRank3Cov {ιX : Type*} (Phi : Matrix ιX (Fin 3) ℝ) (eigVals : Fin 3 → ℝ) :
    Matrix ιX ιX ℝ := Matrix.of fun i j ↦ ∑ k : Fin 3, Phi i k * Phi j k * eigVals k

lemma pcaRank3Cov_def {ιX : Type*} (Phi : Matrix ιX (Fin 3) ℝ) (eigVals : Fin 3 → ℝ) :
    pcaRank3Cov Phi eigVals =
      Matrix.of fun i j ↦ ∑ k : Fin 3, Phi i k * Phi j k * eigVals k := by rfl

@[simp]
lemma pcaRank3Cov_apply {ιX : Type*} (Phi : Matrix ιX (Fin 3) ℝ) (eigVals : Fin 3 → ℝ)
    (i j : ιX) : pcaRank3Cov Phi eigVals i j = ∑ k : Fin 3, Phi i k * Phi j k * eigVals k := by rfl

theorem pcaRank3Cov_isSymm {ιX : Type*} (Phi : Matrix ιX (Fin 3) ℝ) (eigVals : Fin 3 → ℝ) :
    (pcaRank3Cov Phi eigVals).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, pcaRank3Cov_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

theorem pcaRank3Cov_posSemidef {ιX : Type*} (Phi : Matrix ιX (Fin 3) ℝ) {eigVals : Fin 3 → ℝ}
    (heig : ∀ k : Fin 3, 0 ≤ eigVals k) : (pcaRank3Cov Phi eigVals).PosSemidef := by
  have heq : pcaRank3Cov Phi eigVals =
      ∑ k : Fin 3, eigVals k • Matrix.of (fun i j : ιX ↦ Phi i k * Phi j k) := by
    ext i j; simp only [pcaRank3Cov_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq]
  exact Matrix.posSemidef_sum Finset.univ fun k _ ↦
    (posSemidef_rankOne_real fun i ↦ Phi i k).smul (heig k)

/-- Residual variance $1 - \sum_{k=1}^3 \psi_k(X_i)^2 \lambda_k$ (`StaticMFG.tex:1041`). -/
def residualVar {ιX : Type*} (Phi : Matrix ιX (Fin 3) ℝ) (eigVals : Fin 3 → ℝ) (i : ιX) : ℝ :=
  1 - ∑ k : Fin 3, (Phi i k) ^ 2 * eigVals k

lemma residualVar_def {ιX : Type*} (Phi : Matrix ιX (Fin 3) ℝ) (eigVals : Fin 3 → ℝ)
    (i : ιX) : residualVar Phi eigVals i = 1 - ∑ k : Fin 3, (Phi i k) ^ 2 * eigVals k := by rfl

/-- Nonnegativity of residual variance from a full spectral decomposition $C = \Psi \Lambda
\Psi^\top$ with `0 ≤ allEigVals` and `C i i = 1`. -/
theorem residualVar_nonneg_of_spectral_decomp {ιX : Type*} {N : ℕ} (hN : 3 ≤ N)
    (Phi : Matrix ιX (Fin 3) ℝ) (eigVals : Fin 3 → ℝ) (C : Matrix ιX ιX ℝ)
    (Psi : Matrix ιX (Fin N) ℝ) (allEigVals : Fin N → ℝ)
    (hPhi : ∀ i (k : Fin 3), Phi i k = Psi i (Fin.castLE hN k))
    (heig : ∀ k : Fin 3, eigVals k = allEigVals (Fin.castLE hN k))
    (hall : ∀ k : Fin N, 0 ≤ allEigVals k)
    (hC : C = Psi * Matrix.diagonal allEigVals * Psiᵀ) {i : ιX} (hdiag : C i i = 1) :
    0 ≤ residualVar Phi eigVals i := by
  rw [residualVar_def, sub_nonneg]
  have hsum_full : ∑ m : Fin N, (Psi i m) ^ 2 * allEigVals m = 1 := by
    rw [← hdiag, hC, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring
  have hle : (∑ k : Fin 3, (Phi i k) ^ 2 * eigVals k) ≤
      ∑ m : Fin N, (Psi i m) ^ 2 * allEigVals m := by
    have heq : (∑ k : Fin 3, (Phi i k) ^ 2 * eigVals k) =
        ∑ m ∈ Finset.univ.image (Fin.castLE hN), (Psi i m) ^ 2 * allEigVals m := by
      symm
      rw [Finset.sum_image (g := Fin.castLE hN) fun _ _ _ _ h ↦
        Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hPhi i k, heig k]
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun m _ _ ↦ mul_nonneg (sq_nonneg _) (hall m)
  linarith

/-- Parametric residual covariance matrix $\mathbf{R}_{ij}$ (`StaticMFG.tex:1054-1057`). -/
noncomputable def hybridResidualCov {ιX : Type*} (Phi : Matrix ιX (Fin 3) ℝ)
    (eigVals : Fin 3 → ℝ) (X : ιX → EuclideanSpace ℝ (Fin 2)) (lam theta : ℝ) :
    Matrix ιX ιX ℝ := Matrix.of fun i j ↦
  dampenedOscKernel lam theta (dist (X i) (X j)) *
    Real.sqrt (residualVar Phi eigVals i * residualVar Phi eigVals j)

lemma hybridResidualCov_def {ιX : Type*} (Phi : Matrix ιX (Fin 3) ℝ) (eigVals : Fin 3 → ℝ)
    (X : ιX → EuclideanSpace ℝ (Fin 2)) (lam theta : ℝ) :
    hybridResidualCov Phi eigVals X lam theta = Matrix.of fun i j ↦
      dampenedOscKernel lam theta (dist (X i) (X j)) *
        Real.sqrt (residualVar Phi eigVals i * residualVar Phi eigVals j) := by rfl

@[simp]
lemma hybridResidualCov_apply {ιX : Type*} (Phi : Matrix ιX (Fin 3) ℝ) (eigVals : Fin 3 → ℝ)
    (X : ιX → EuclideanSpace ℝ (Fin 2)) (lam theta : ℝ) (i j : ιX) :
    hybridResidualCov Phi eigVals X lam theta i j =
      dampenedOscKernel lam theta (dist (X i) (X j)) *
        Real.sqrt (residualVar Phi eigVals i * residualVar Phi eigVals j) := by rfl

theorem hybridResidualCov_posSemidef {ιX : Type*} (Phi : Matrix ιX (Fin 3) ℝ)
    (eigVals : Fin 3 → ℝ) (X : ιX → EuclideanSpace ℝ (Fin 2)) (lam theta : ℝ)
    (hKer : (Matrix.of fun i j : ιX ↦
      dampenedOscKernel lam theta (dist (X i) (X j))).PosSemidef)
    (hres : ∀ i : ιX, 0 ≤ residualVar Phi eigVals i) :
    (hybridResidualCov Phi eigVals X lam theta).PosSemidef := by
  have hs := posSemidef_rankOne_real fun i ↦ Real.sqrt (residualVar Phi eigVals i)
  have heq : ((Matrix.of fun i j : ιX ↦ dampenedOscKernel lam theta (dist (X i) (X j))) ⊙
      (Matrix.of fun i j : ιX ↦
        Real.sqrt (residualVar Phi eigVals i) * Real.sqrt (residualVar Phi eigVals j))) =
      hybridResidualCov Phi eigVals X lam theta := by
    ext i j; simp only [Matrix.hadamard_apply, Matrix.of_apply, hybridResidualCov_apply,
      ← Real.sqrt_mul (hres i)]
  exact heq ▸ hKer.hadamard hs

/-- Full hybrid covariance matrix $\mathbf{C} = \mathbf{\Phi}^3 \mathbf{\Lambda}_3
(\mathbf{\Phi}^3)^\top + \mathbf{R}$ (`StaticMFG.tex:1050`). -/
noncomputable def hybridFullCov {ιX : Type*} (Phi : Matrix ιX (Fin 3) ℝ) (eigVals : Fin 3 → ℝ)
    (X : ιX → EuclideanSpace ℝ (Fin 2)) (lam theta : ℝ) : Matrix ιX ιX ℝ :=
  pcaRank3Cov Phi eigVals + hybridResidualCov Phi eigVals X lam theta

lemma hybridFullCov_def {ιX : Type*} (Phi : Matrix ιX (Fin 3) ℝ) (eigVals : Fin 3 → ℝ)
    (X : ιX → EuclideanSpace ℝ (Fin 2)) (lam theta : ℝ) :
    hybridFullCov Phi eigVals X lam theta =
      pcaRank3Cov Phi eigVals + hybridResidualCov Phi eigVals X lam theta := by rfl

@[simp]
lemma hybridFullCov_apply {ιX : Type*} (Phi : Matrix ιX (Fin 3) ℝ) (eigVals : Fin 3 → ℝ)
    (X : ιX → EuclideanSpace ℝ (Fin 2)) (lam theta : ℝ) (i j : ιX) :
    hybridFullCov Phi eigVals X lam theta i j =
      pcaRank3Cov Phi eigVals i j + hybridResidualCov Phi eigVals X lam theta i j := by rfl

/-- The full hybrid covariance matrix is positive semidefinite under nonnegative PCA
eigenvalues, nonnegative residual variances, and positive semidefiniteness `hKer` of the
2D residual correlation kernel matrix (the 2D kernel fails Bochner positivity for general
$(\lambda, \theta)$, as refuted in `ErrataCounterexamples.lean`). -/
theorem hybridFullCov_posSemidef {ιX : Type*} (Phi : Matrix ιX (Fin 3) ℝ)
    (eigVals : Fin 3 → ℝ) (X : ιX → EuclideanSpace ℝ (Fin 2)) (lam theta : ℝ)
    (hKer : (Matrix.of fun i j : ιX ↦
      dampenedOscKernel lam theta (dist (X i) (X j))).PosSemidef)
    (heig : ∀ k : Fin 3, 0 ≤ eigVals k)
    (hres : ∀ i : ιX, 0 ≤ residualVar Phi eigVals i) :
    (hybridFullCov Phi eigVals X lam theta).PosSemidef :=
  (pcaRank3Cov_posSemidef Phi heig).add
    (hybridResidualCov_posSemidef Phi eigVals X lam theta hKer hres)

/-- On any collinear 1D slice `X i = p₀ + t i • u` with unit direction `‖u‖ = 1`, the Euclidean
distance matrix coincides with the 1D metric `|t i - t j|`, so `hybridFullCov` is positive
semidefinite for all `0 ≤ lam` and `theta` (`StaticMFG.tex:1032, 1050`). -/
theorem hybridFullCov_posSemidef_of_collinear {ιX : Type*} (Phi : Matrix ιX (Fin 3) ℝ)
    (eigVals : Fin 3 → ℝ) (X : ιX → EuclideanSpace ℝ (Fin 2)) (lam theta : ℝ)
    {p₀ u : EuclideanSpace ℝ (Fin 2)} {t : ιX → ℝ} (hu : ‖u‖ = 1)
    (hX : ∀ i : ιX, X i = p₀ + t i • u) (hlam : 0 ≤ lam)
    (heig : ∀ k : Fin 3, 0 ≤ eigVals k) (hres : ∀ i : ιX, 0 ≤ residualVar Phi eigVals i) :
    (hybridFullCov Phi eigVals X lam theta).PosSemidef := by
  have hKer : (Matrix.of fun i j : ιX ↦
      dampenedOscKernel lam theta (dist (X i) (X j))).PosSemidef := by
    have hdist : ∀ i j : ιX, dist (X i) (X j) = dist (t i) (t j) := by
      intro i j
      rw [dist_eq_norm, hX i, hX j, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hu,
        mul_one, Real.norm_eq_abs, ← Real.dist_eq]
    have heq : (Matrix.of fun i j : ιX ↦ dampenedOscKernel lam theta (dist (X i) (X j))) =
        Matrix.of fun i j : ιX ↦ dampenedOscKernel lam theta (dist (t i) (t j)) := by
      ext i j; simp only [Matrix.of_apply, hdist i j]
    rw [heq]
    exact posSemidef_dampenedOscKernel_real_dist hlam theta t
  exact hybridFullCov_posSemidef Phi eigVals X lam theta hKer heig hres

/-- Weighted least squares objective for fitting the spatial residual correlation kernel
(`StaticMFG.tex:1035`). -/
noncomputable def wlsResidualKernelObj {ιH ιU : Type*} (S : Finset ιH) (U : Finset ιU)
    (empCorr modelCorr : ιH → ℝ) : ℝ :=
  ∑ h ∈ S, ∑ _ ∈ U, ((empCorr h - modelCorr h) / (1 - modelCorr h)) ^ 2

lemma wlsResidualKernelObj_def {ιH ιU : Type*} (S : Finset ιH) (U : Finset ιU)
    (empCorr modelCorr : ιH → ℝ) :
    wlsResidualKernelObj S U empCorr modelCorr =
      ∑ h ∈ S, ∑ _ ∈ U, ((empCorr h - modelCorr h) / (1 - modelCorr h)) ^ 2 := by rfl

theorem wlsResidualKernelObj_nonneg {ιH ιU : Type*} (S : Finset ιH) (U : Finset ιU)
    (empCorr modelCorr : ιH → ℝ) : 0 ≤ wlsResidualKernelObj S U empCorr modelCorr := by
  rw [wlsResidualKernelObj_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem wlsResidualKernelObj_self {ιH ιU : Type*} (S : Finset ιH) (U : Finset ιU)
    (corr : ιH → ℝ) (hcorr : ∀ h ∈ S, corr h ≠ 1) :
    wlsResidualKernelObj S U corr corr = 0 := by
  rw [wlsResidualKernelObj_def]
  refine Finset.sum_eq_zero fun h hh ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
  rw [sq_eq_zero_iff, div_eq_iff (sub_ne_zero.mpr (Ne.symm (hcorr h hh))), zero_mul, sub_self]

theorem wlsResidualKernelObj_eq_card_mul {ιH ιU : Type*} (S : Finset ιH) (U : Finset ιU)
    (empCorr modelCorr : ιH → ℝ) :
    wlsResidualKernelObj S U empCorr modelCorr =
      (U.card : ℝ) * ∑ h ∈ S, ((empCorr h - modelCorr h) / (1 - modelCorr h)) ^ 2 := by
  rw [wlsResidualKernelObj_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul]

theorem wlsResidualKernelObj_eq_zero_iff {ιH ιU : Type*} (S : Finset ιH) (U : Finset ιU)
    (hU : U.Nonempty) (empCorr modelCorr : ιH → ℝ)
    (hcorr : ∀ h ∈ S, modelCorr h ≠ 1) :
    wlsResidualKernelObj S U empCorr modelCorr = 0 ↔
      ∀ h ∈ S, empCorr h = modelCorr h := by
  have hcard : (U.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hU)
  rw [wlsResidualKernelObj_eq_card_mul, mul_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun hsum h hh ↦ ?_, fun heq ↦ Or.inr fun h hh ↦ ?_⟩
  · have hdiv : (empCorr h - modelCorr h) / (1 - modelCorr h) = 0 :=
      sq_eq_zero_iff.mp (hsum.resolve_left hcard h hh)
    rw [div_eq_iff (sub_ne_zero.mpr (Ne.symm (hcorr h hh))), zero_mul, sub_eq_zero] at hdiv
    exact hdiv
  · rw [heq h hh, sub_self, sq_eq_zero_iff,
      div_eq_iff (sub_ne_zero.mpr (Ne.symm (hcorr h hh))), zero_mul]

/-- Relative Frobenius-norm covariance error
$\|\hat{\mathbf{C}} - \mathbf{C}_{\mathrm{emp}}\|_F / \|\mathbf{C}_{\mathrm{emp}}\|_F$
(`StaticMFG.tex:1063`). -/
noncomputable def covRelativeFrobError {ιX : Type*} [Fintype ιX]
    (cHat cEmp : Matrix ιX ιX ℝ) : ℝ :=
  @norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm (cHat - cEmp) /
    @norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm cEmp

lemma covRelativeFrobError_def {ιX : Type*} [Fintype ιX] (cHat cEmp : Matrix ιX ιX ℝ) :
    covRelativeFrobError cHat cEmp =
      @norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm (cHat - cEmp) /
        @norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm cEmp := by rfl

theorem covRelativeFrobError_nonneg {ιX : Type*} [Fintype ιX] (cHat cEmp : Matrix ιX ιX ℝ) :
    0 ≤ covRelativeFrobError cHat cEmp := by
  rw [covRelativeFrobError_def]
  exact div_nonneg
    (@norm_nonneg _ Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup (cHat - cEmp))
    (@norm_nonneg _ Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup cEmp)

theorem covRelativeFrobError_self_eq_zero {ιX : Type*} [Fintype ιX] (cEmp : Matrix ιX ιX ℝ) :
    covRelativeFrobError cEmp cEmp = 0 := by
  rw [covRelativeFrobError_def, sub_self,
    @norm_zero _ Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup, zero_div]

theorem covRelativeFrobError_eq_sqrt_sum {ιX : Type*} [Fintype ιX]
    (cHat cEmp : Matrix ιX ιX ℝ) :
    covRelativeFrobError cHat cEmp =
      Real.sqrt (∑ i : ιX, ∑ j : ιX, (cHat i j - cEmp i j) ^ 2) /
        Real.sqrt (∑ i : ιX, ∑ j : ιX, (cEmp i j) ^ 2) := by
  have hnorm : ∀ A : Matrix ιX ιX ℝ,
      @norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm A =
        Real.sqrt (∑ i : ιX, ∑ j : ιX, (A i j) ^ 2) := by
    intro A
    let _ : SeminormedAddCommGroup (Matrix ιX ιX ℝ) := Matrix.frobeniusSeminormedAddCommGroup
    change ‖A‖ = Real.sqrt (∑ i : ιX, ∑ j : ιX, (A i j) ^ 2)
    rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, one_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [covRelativeFrobError_def, hnorm (cHat - cEmp), hnorm cEmp]
  simp only [Matrix.sub_apply]

end HybridCovarianceModel

end Papers.arxiv_2607_03976
