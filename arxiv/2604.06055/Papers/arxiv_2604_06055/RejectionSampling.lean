module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Flamich, Spencer Hill, "Singular
   Relative Entropy Coding with Bits-Back Rejection Sampling", arXiv:2604.06055 (v1),
   https://arxiv.org/abs/2604.06055. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.RejectionSampling
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2604_06055.Defs
public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import TauCeti.Probability.Distributions.Geometric.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Rejection Sampling, Geometric Entropy Calculus, and Greedy Rejection Sampling

Standard rejection sampling, geometric cross-entropy and entropy calculus (including Appendix B
tail bound `neg_mul_logb_one_sub_inv_add_one_le`), and greedy rejection sampling (GRS, including
dyadic-shell entropy `tsum_negMulLog_dyadicShell_le` and expected log-index bound
`grs_finite_sum_log_le_klDiv`) from Sections II-B, II-C, III-A, and Appendix B of *Singular
Relative Entropy Coding with Bits-Back Rejection Sampling* (`arXiv:2604.06055v1`), under standard
Lean axioms.

## Formalization notes

In Section II-B (eq. (10) `\label{eq:rs_rate}`, line 191) and Section III-A (line 389),
$\mathrm{Ent}_2[\mathrm{Geom}(M)]$ is bounded by $\log_2 M + 1$, which holds on $[1, 2]$
(`geomEntropyBits_le_logb_add_one_of_le_two`) but reverses strictly for $M > 2$
(`logb_add_one_lt_geomEntropyBits_of_two_lt`, witnessed at $M = 4$ by `geomEntropyBits_four_gt`);
the sharp bound in bits is $\log_2 M + \log_2 e$ (`geomEntropyBits_le_logb_add_logb_exp`).
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal
namespace Papers.arxiv_2604_06055
/-! ### Part 1: Rejection Sampling (Section II-B, lines 167–205) -/
section RejectionSampling
variable {Ω : Type*}

/-- Pointwise rejection sampling acceptance probability $\alpha(z) = r(z) / M$. -/
def rsAcceptProb (r : Ω → ℝ) (M : ℝ) (z : Ω) : ℝ := r z / M
/-- Pointwise evaluation of `rsAcceptProb`. -/
@[simp, grind =] lemma rsAcceptProb_apply (r : Ω → ℝ) (M : ℝ) (z : Ω) :
    rsAcceptProb r M z = r z / M := rfl
/-- `rsAcceptProb` is nonnegative whenever $r(z) \ge 0$ and $M \ge 0$. -/
lemma rsAcceptProb_nonneg {r : Ω → ℝ} {M : ℝ} {z : Ω} (hr : 0 ≤ r z) (hM : 0 ≤ M) :
    0 ≤ rsAcceptProb r M z := div_nonneg hr hM
/-- `rsAcceptProb` is at most $1$ whenever $r(z) \le M$ and $M > 0$. -/
lemma rsAcceptProb_le_one {r : Ω → ℝ} {M : ℝ} {z : Ω} (hrM : r z ≤ M) (hM : 0 < M) :
    rsAcceptProb r M z ≤ 1 := (div_le_one hM).mpr hrM
/-- Rejection sampling acceptance probability packaged in `unitInterval`. -/
def rsAcceptProbUnit {r : Ω → ℝ} {M : ℝ} {z : Ω}
    (hr : 0 ≤ r z) (hrM : r z ≤ M) (hM : 0 < M) : unitInterval :=
  ⟨rsAcceptProb r M z, ⟨rsAcceptProb_nonneg hr hM.le, rsAcceptProb_le_one hrM hM⟩⟩
/-- Coercion of `rsAcceptProbUnit` to `ℝ`. -/
@[simp, grind =] lemma coe_rsAcceptProbUnit {r : Ω → ℝ} {M : ℝ} {z : Ω}
    (hr : 0 ≤ r z) (hrM : r z ≤ M) (hM : 0 < M) :
    ((rsAcceptProbUnit hr hrM hM : unitInterval) : ℝ) = rsAcceptProb r M z := rfl
/-- Expectation of a real Bernoulli coin with parameter `rsAcceptProbUnit` equals $\alpha(z)$. -/
theorem integral_id_bernoulliMeasure_rsAcceptProbUnit {r : Ω → ℝ} {M : ℝ} {z : Ω}
    (hr : 0 ≤ r z) (hrM : r z ≤ M) (hM : 0 < M) :
    ∫ b, b ∂bernoulliMeasure (1 : ℝ) 0 (rsAcceptProbUnit hr hrM hM) = rsAcceptProb r M z := by
  rw [TauCeti.Probability.integral_id_bernoulliMeasure, coe_rsAcceptProbUnit]

variable [MeasurableSpace Ω]

/-- Single-trial unconditional acceptance probability $\int \alpha \, dP = 1 / M$. -/
theorem integral_rsAcceptProb_eq_inv (P Q : Measure Ω) [SigmaFinite P] [IsProbabilityMeasure Q]
    (hQP : Q ≪ P) (M : ℝ) :
    ∫ z, rsAcceptProb (fun z ↦ (Q.rnDeriv P z).toReal) M z ∂P = 1 / M := by
  simp_rw [rsAcceptProb_apply, div_eq_inv_mul]
  rw [integral_const_mul, Measure.integral_toReal_rnDeriv hQP, probReal_univ, mul_one, ← one_div]
/-- Variant of `integral_rsAcceptProb_eq_inv` for $r =^{\mathrm{a.e.}} dQ / dP$. -/
theorem integral_rsAcceptProb_of_ae_eq_rnDeriv (P Q : Measure Ω) [SigmaFinite P]
    [IsProbabilityMeasure Q] (hQP : Q ≪ P) {r : Ω → ℝ}
    (hr : r =ᵐ[P] fun z ↦ (Q.rnDeriv P z).toReal) (M : ℝ) :
    ∫ z, rsAcceptProb r M z ∂P = 1 / M := by
  have h : (fun z ↦ rsAcceptProb r M z) =ᵐ[P] fun z ↦
      rsAcceptProb (fun w ↦ (Q.rnDeriv P w).toReal) M z := by
    filter_upwards [hr] with z hz; simp [hz]
  rw [integral_congr_ae h, integral_rsAcceptProb_eq_inv P Q hQP M]
/-- Single-step accepted measure on $A$: $\int_A \alpha \, dP = (1 / M) Q(A)$. -/
theorem setIntegral_rsAcceptProb_eq (P Q : Measure Ω) [SigmaFinite P] [SigmaFinite Q]
    (hQP : Q ≪ P) (M : ℝ) (A : Set Ω) :
    ∫ z in A, rsAcceptProb (fun z ↦ (Q.rnDeriv P z).toReal) M z ∂P = (1 / M) * Q.real A := by
  simp_rw [rsAcceptProb_apply, div_eq_inv_mul]
  rw [integral_const_mul, Measure.setIntegral_toReal_rnDeriv hQP A]; ring
/-- Variant of `setIntegral_rsAcceptProb_eq` for $r =^{\mathrm{a.e.}} dQ / dP$. -/
theorem setIntegral_rsAcceptProb_of_ae_eq_rnDeriv (P Q : Measure Ω) [SigmaFinite P]
    [SigmaFinite Q] (hQP : Q ≪ P) {r : Ω → ℝ}
    (hr : r =ᵐ[P] fun z ↦ (Q.rnDeriv P z).toReal) (M : ℝ) (A : Set Ω) :
    ∫ z in A, rsAcceptProb r M z ∂P = (1 / M) * Q.real A := by
  have h : (fun z ↦ rsAcceptProb r M z) =ᵐ[P.restrict A] fun z ↦
      rsAcceptProb (fun w ↦ (Q.rnDeriv P w).toReal) M z := by
    filter_upwards [ae_restrict_of_ae hr] with z hz; simp [hz]
  rw [integral_congr_ae h, setIntegral_rsAcceptProb_eq P Q hQP M A]
/-- **Rejection sampling exact target law**: summing over geometric trials recovers $Q(A)$. -/
theorem tsum_geometric_setIntegral_rsAcceptProb_eq (P Q : Measure Ω) [SigmaFinite P]
    [SigmaFinite Q] (hQP : Q ≪ P) {M : ℝ} (hM : 1 ≤ M) (A : Set Ω) :
    (∑' k : ℕ, (1 - 1 / M) ^ k *
      ∫ z in A, rsAcceptProb (fun z ↦ (Q.rnDeriv P z).toReal) M z ∂P) = Q.real A := by
  have hM_p : 0 < M := zero_lt_one.trans_le hM; have hne : M ≠ 0 := hM_p.ne'
  rw [setIntegral_rsAcceptProb_eq P Q hQP M A, tsum_mul_right,
    tsum_geometric_of_lt_one (by linarith [div_le_one_of_le₀ hM hM_p.le])
      (by linarith [one_div_pos.mpr hM_p])]; field_simp; ring
/-- Variant of `tsum_geometric_setIntegral_rsAcceptProb_eq` for $r =^{\mathrm{a.e.}} dQ / dP$. -/
theorem tsum_geometric_setIntegral_rsAcceptProb_of_ae_eq_rnDeriv (P Q : Measure Ω)
    [SigmaFinite P] [SigmaFinite Q] (hQP : Q ≪ P) {r : Ω → ℝ}
    (hr : r =ᵐ[P] fun z ↦ (Q.rnDeriv P z).toReal) {M : ℝ} (hM : 1 ≤ M) (A : Set Ω) :
    (∑' k : ℕ, (1 - 1 / M) ^ k * ∫ z in A, rsAcceptProb r M z ∂P) = Q.real A := by
  simp_rw [setIntegral_rsAcceptProb_of_ae_eq_rnDeriv P Q hQP hr M A,
    ← setIntegral_rsAcceptProb_eq P Q hQP M A]
  exact tsum_geometric_setIntegral_rsAcceptProb_eq P Q hQP hM A
/-- **Bridge to canonical rejection sampling**: unconditional acceptance probability equals
$1 / M$ when $Q \ll P$ and $r = dQ / dP$ admits an a.e. envelope $M$. -/
theorem rejectionAcceptProb_rnDeriv_eq_inv (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P) {M : ℝ}
    (hEnv : ProbabilityTheory.IsAERejectionEnvelope P
      (fun z ↦ (Q.rnDeriv P z).toReal) M) :
    ProbabilityTheory.rejectionAcceptProb P (fun z ↦ (Q.rnDeriv P z).toReal) M = 1 / M := by
  rw [ProbabilityTheory.rejectionAcceptProb_eq
      (Measure.measurable_rnDeriv Q P).ennreal_toReal hEnv]
  simp_rw [abs_of_nonneg ENNReal.toReal_nonneg]
  rw [Measure.integral_toReal_rnDeriv hQP, probReal_univ, mul_one, one_div]
/-- **Bridge to canonical rejection sampling**: the accepted law recovers $Q$ when $Q \ll P$
and $r = dQ / dP$ admits an a.e. envelope $M$. -/
theorem rejectionAcceptedLaw_rnDeriv_eq (P Q : Measure Ω)
    [IsFiniteMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P) {M : ℝ}
    (hEnv : ProbabilityTheory.IsAERejectionEnvelope P
      (fun z ↦ (Q.rnDeriv P z).toReal) M) :
    ProbabilityTheory.rejectionAcceptedLaw P (fun z ↦ (Q.rnDeriv P z).toReal) M = Q := by
  rw [ProbabilityTheory.rejectionAcceptedLaw_eq_rejectionTargetMeasure
      (Measure.measurable_rnDeriv Q P).ennreal_toReal hEnv]
  have hae : (fun z ↦ ENNReal.ofReal |(Q.rnDeriv P z).toReal|) =ᵐ[P] Q.rnDeriv P := by
    filter_upwards [Measure.rnDeriv_lt_top Q P] with z hz
    rw [abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hz.ne]
  have hwd : P.withDensity (Q.rnDeriv P) = Q := Measure.withDensity_rnDeriv_eq Q P hQP
  ext s hs
  rw [ProbabilityTheory.rejectionTargetMeasure_apply P _ hs,
    lintegral_congr_ae hae, lintegral_congr_ae (ae_restrict_of_ae hae),
    ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← withDensity_apply _ hs, hwd, measure_univ, inv_one, one_mul]

end RejectionSampling
/-! ### Part 2: Geometric Cross-Entropy and Entropy Calculus -/
section GeometricEntropy
private lemma mul_log_div_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b * (Real.log a - Real.log b) ≤ a - b := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha hb)) hb.le
  rw [Real.log_div ha.ne' hb.ne'] at h
  simp only [mul_sub, mul_one, mul_div_cancel₀ _ hb.ne'] at h; linarith

/-- Geometric success probability $1 / M \in (0, 1]$ in `unitInterval` ($M \ge 1$). -/
def geomSuccessProb (M : ℝ) (hM : 1 ≤ M) : unitInterval :=
  ⟨1 / M, ⟨by positivity, div_le_one_of_le₀ hM (by positivity)⟩⟩
/-- Coercion of `geomSuccessProb M hM` to `ℝ`. -/
@[simp, grind =] lemma coe_geomSuccessProb (M : ℝ) (hM : 1 ≤ M) :
    ((geomSuccessProb M hM : unitInterval) : ℝ) = 1 / M := rfl
private lemma geomSuccessProb_ne_zero {M : ℝ} (hM : 1 ≤ M) : geomSuccessProb M hM ≠ 0 := fun h ↦
  (one_div_pos.mpr (zero_lt_one.trans_le hM)).ne'
    (by simpa using congrArg (fun u : unitInterval ↦ (u : ℝ)) h)
/-- Binary cross-entropy $\mathrm{Ent}_2[\mathrm{Geom}(M_1) \Vert \mathrm{Geom}(M_2)]$. -/
def geomCrossEntropyBits (M₁ M₂ : ℝ) : ℝ :=
  Real.logb 2 M₂ - (M₁ - 1) * Real.logb 2 (1 - 1 / M₂)
/-- Definitional unfolding of `geomCrossEntropyBits`. -/
lemma geomCrossEntropyBits_def (M₁ M₂ : ℝ) :
    geomCrossEntropyBits M₁ M₂ = Real.logb 2 M₂ - (M₁ - 1) * Real.logb 2 (1 - 1 / M₂) := rfl
/-- Binary Shannon entropy $\mathrm{Ent}_2[\mathrm{Geom}(M)]$. -/
def geomEntropyBits (M : ℝ) : ℝ := geomCrossEntropyBits M M
/-- Explicit closed form of `geomEntropyBits`. -/
lemma geomEntropyBits_eq (M : ℝ) :
    geomEntropyBits M = Real.logb 2 M - (M - 1) * Real.logb 2 (1 - 1 / M) := rfl
/-- Natural Shannon entropy $\mathrm{Ent}_e[\mathrm{Geom}(M)]$. -/
def geomEntropyNats (M : ℝ) : ℝ := Real.log M - (M - 1) * Real.log (1 - 1 / M)
/-- Definitional unfolding of `geomEntropyNats`. -/
lemma geomEntropyNats_def (M : ℝ) :
    geomEntropyNats M = Real.log M - (M - 1) * Real.log (1 - 1 / M) := rfl
/-- Conversion identity between geometric entropy in bits and in nats. -/
lemma geomEntropyBits_eq_div_log_two (M : ℝ) :
    geomEntropyBits M = geomEntropyNats M / Real.log 2 := by
  simp only [geomEntropyBits_eq, geomEntropyNats_def, Real.logb]; ring
/-- At $M = 1$, `geomEntropyNats 1 = 0`. -/
@[simp] lemma geomEntropyNats_one : geomEntropyNats 1 = 0 := by simp [geomEntropyNats_def]
/-- At $M = 1$, `geomEntropyBits 1 = 0`. -/
@[simp] lemma geomEntropyBits_one : geomEntropyBits 1 = 0 := by simp [geomEntropyBits_eq]
/-- **Integral representation of geometric cross-entropy** against `geometricMeasure`. -/
theorem integral_geometricMeasure_neg_logb_eq_geomCrossEntropyBits
    {M₁ M₂ : ℝ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 < M₂) :
    (∫ n : ℕ, -Real.logb 2 ((1 - 1 / M₂) ^ n * (1 / M₂))
      ∂geometricMeasure (geomSuccessProb M₁ hM₁)) = geomCrossEntropyBits M₁ M₂ := by
  have hM₂_p : 0 < M₂ := zero_lt_one.trans hM₂
  have hpt : ∀ n : ℕ, -Real.logb 2 ((1 - 1 / M₂) ^ n * (1 / M₂)) =
      Real.logb 2 M₂ - (n : ℝ) * Real.logb 2 (1 - 1 / M₂) := fun n ↦ by
    rw [Real.logb_mul (pow_pos (sub_pos.mpr ((div_lt_one hM₂_p).mpr hM₂)) n).ne'
      (one_div_pos.mpr hM₂_p).ne', Real.logb_pow, one_div, Real.logb_inv]; ring
  have hmean : ∫ n : ℕ, (n : ℝ) ∂geometricMeasure (geomSuccessProb M₁ hM₁) = M₁ - 1 := by
    have h2 : ∫ x : ℝ, x ∂(geometricMeasure (geomSuccessProb M₁ hM₁)).map (Nat.cast : ℕ → ℝ) =
        ∫ n : ℕ, (n : ℝ) ∂geometricMeasure (geomSuccessProb M₁ hM₁) :=
      integral_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
        aestronglyMeasurable_id
    rw [← h2, TauCeti.Probability.integral_id_map_cast_geometricMeasure, coe_geomSuccessProb]
    have := (zero_lt_one.trans_le hM₁).ne'; field_simp
  simp_rw [hpt]
  rw [integral_sub (integrable_const _)
      (TauCeti.Probability.integrable_cast_geometricMeasure.mul_const _),
    integral_const, probReal_univ, one_smul, integral_mul_const, hmean, geomCrossEntropyBits_def]
/-- **Integral representation of geometric Shannon entropy** against `geometricMeasure`. -/
theorem integral_geometricMeasure_neg_logb_eq_geomEntropyBits {M : ℝ} (hM : 1 < M) :
    (∫ n : ℕ, -Real.logb 2 ((1 - 1 / M) ^ n * (1 / M))
      ∂geometricMeasure (geomSuccessProb M hM.le)) = geomEntropyBits M :=
  integral_geometricMeasure_neg_logb_eq_geomCrossEntropyBits hM.le hM
/-- **Series representation of geometric cross-entropy** over $n \in \mathbb{N}$. -/
theorem tsum_geom_mul_neg_logb_eq_geomCrossEntropyBits
    {M₁ M₂ : ℝ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 < M₂) :
    (∑' n : ℕ, ((1 - 1 / M₁) ^ n * (1 / M₁)) *
      (-Real.logb 2 ((1 - 1 / M₂) ^ n * (1 / M₂)))) = geomCrossEntropyBits M₁ M₂ := by
  have h := integral_geometricMeasure (geomSuccessProb_ne_zero hM₁)
    (fun n : ℕ ↦ -Real.logb 2 ((1 - 1 / M₂) ^ n * (1 / M₂)))
  simp only [coe_geomSuccessProb, smul_eq_mul] at h
  rw [← h, integral_geometricMeasure_neg_logb_eq_geomCrossEntropyBits hM₁ hM₂]
/-- **Expectation linearity of geometric cross-entropy**: if $\int M_X \, d\mu = M_\Gamma$, then
$\int \mathrm{Ent}_2[\mathrm{Geom}(M_X) \Vert \mathrm{Geom}(M_\Gamma)] \, d\mu
= \mathrm{Ent}_2[\mathrm{Geom}(M_\Gamma)]$. -/
theorem integral_geomCrossEntropyBits_eq_geomEntropyBits {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {M_X : X → ℝ} (hInt : Integrable M_X μ)
    {M_Γ : ℝ} (hMean : ∫ x, M_X x ∂μ = M_Γ) :
    (∫ x, geomCrossEntropyBits (M_X x) M_Γ ∂μ) = geomEntropyBits M_Γ := by
  simp_rw [geomCrossEntropyBits_def]
  rw [integral_sub (integrable_const _) ((show Integrable (fun x ↦ M_X x - 1) μ from
    hInt.sub (integrable_const 1)).mul_const _), integral_const, probReal_univ, one_smul,
    integral_mul_const, integral_sub hInt (integrable_const 1), integral_const, probReal_univ,
    one_smul, hMean, geomEntropyBits_eq]
/-- Lower bound $\log_2 M \le \mathrm{Ent}_2[\mathrm{Geom}(M)]$ for every $M \ge 1$. -/
theorem binaryLog_le_geomEntropyBits {M : ℝ} (hM : 1 ≤ M) : binaryLog M ≤ geomEntropyBits M := by
  rw [binaryLog_def, geomEntropyBits_eq]; rcases eq_or_lt_of_le hM with rfl | hlt
  · simp
  · have := Real.logb_neg one_lt_two (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hlt)).mpr hlt))
      (by linarith [one_div_pos.mpr (zero_lt_one.trans hlt)])
    nlinarith [sub_pos.mpr hlt]
/-- Monotonicity of `geomEntropyBits` on $[1, \infty)$. -/
theorem geomEntropyBits_mono {M₁ M₂ : ℝ} (hM₁ : 1 ≤ M₁) (hM : M₁ ≤ M₂) :
    geomEntropyBits M₁ ≤ geomEntropyBits M₂ := by
  rcases eq_or_lt_of_le hM₁ with rfl | h1
  · rw [geomEntropyBits_one]; exact (binaryLog_nonneg hM).trans (binaryLog_le_geomEntropyBits hM)
  · rw [geomEntropyBits_eq_div_log_two, geomEntropyBits_eq_div_log_two]
    refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
    have h2 : 1 < M₂ := h1.trans_le hM; have hM₁_p : 0 < M₁ := zero_lt_one.trans h1
    have hM₂_p : 0 < M₂ := zero_lt_one.trans h2
    have hq₁ : 0 < 1 - 1 / M₁ := sub_pos.mpr ((div_lt_one hM₁_p).mpr h1)
    have hq₂ : 0 < 1 - 1 / M₂ := sub_pos.mpr ((div_lt_one hM₂_p).mpr h2)
    have h1a := Real.log_le_sub_one_of_pos (div_pos hM₁_p hM₂_p)
    have h1b := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq₂ hq₁))
      (sub_pos.mpr h1).le
    rw [Real.log_div hM₁_p.ne' hM₂_p.ne'] at h1a
    rw [Real.log_div hq₂.ne' hq₁.ne', show (M₁ - 1) * ((1 - 1 / M₂) / (1 - 1 / M₁) - 1) =
      1 - M₁ / M₂ by have := hM₁_p.ne'; have := hM₂_p.ne'; have := (sub_pos.mpr h1).ne'
                     field_simp; ring] at h1b
    have := Real.log_neg hq₂ (by linarith [one_div_pos.mpr hM₂_p])
    rw [geomEntropyNats_def, geomEntropyNats_def]; nlinarith
/-- For every $M > 1$, $-(M - 1) \ln(1 - 1 / M) \le 1$. -/
theorem neg_mul_log_one_sub_inv_le_one {M : ℝ} (hM : 1 < M) :
    -(M - 1) * Real.log (1 - 1 / M) ≤ 1 := by
  have hM_p : 0 < M := zero_lt_one.trans hM; have hM1_p : 0 < M - 1 := sub_pos.mpr hM
  have h1 : M ≠ 0 := hM_p.ne'; have h2 : M - 1 ≠ 0 := hM1_p.ne'
  rw [show 1 - 1 / M = ((M / (M - 1))⁻¹ : ℝ) by field_simp, Real.log_inv]
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hM_p hM1_p)) hM1_p.le
  rw [show M / (M - 1) - 1 = 1 / (M - 1) by field_simp; ring,
    mul_one_div_cancel h2] at h; linarith
/-- For every $M > 1$, $-(M - 1) \log_2(1 - 1 / M) \le \log_2 e$. -/
theorem neg_mul_logb_one_sub_inv_le_logb_exp {M : ℝ} (hM : 1 < M) :
    -(M - 1) * Real.logb 2 (1 - 1 / M) ≤ Real.logb 2 (Real.exp 1) := by
  simp only [Real.logb, Real.log_exp]; rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (neg_mul_log_one_sub_inv_le_one hM) (Real.log_pos one_lt_two).le
/-- For every $r > 0$, $-r \log_2(1 - 1 / (r + 1)) \le \log_2 e$. -/
theorem neg_mul_logb_one_sub_inv_add_one_le {r : ℝ} (hr : 0 < r) :
    -r * Real.logb 2 (1 - 1 / (r + 1)) ≤ Real.logb 2 (Real.exp 1) := by
  simpa using neg_mul_logb_one_sub_inv_le_logb_exp (show (1 : ℝ) < r + 1 by linarith)
/-- Elementary upper bound $\log_2 e < 2$. -/
lemma logb_two_exp_one_lt_two : Real.logb 2 (Real.exp 1) < 2 := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
  rw [Real.log_inv] at h; rw [Real.logb, Real.log_exp, div_lt_iff₀ (Real.log_pos one_lt_two)]
  linarith
/-- For every $M \ge 1$, $\mathrm{Ent}_e[\mathrm{Geom}(M)] \le \ln M + 1$. -/
theorem geomEntropyNats_le_log_add_one {M : ℝ} (hM : 1 ≤ M) :
    geomEntropyNats M ≤ Real.log M + 1 := by
  rcases eq_or_lt_of_le hM with rfl | hlt
  · simp
  · rw [geomEntropyNats_def]; linarith [neg_mul_log_one_sub_inv_le_one hlt]
/-- For every $M \ge 1$, $\mathrm{Ent}_2[\mathrm{Geom}(M)] \le \log_2 M + \log_2 e$. -/
theorem geomEntropyBits_le_logb_add_logb_exp {M : ℝ} (hM : 1 ≤ M) :
    geomEntropyBits M ≤ Real.logb 2 M + Real.logb 2 (Real.exp 1) := by
  have := Real.log_pos one_lt_two; rcases eq_or_lt_of_le hM with rfl | hlt
  · rw [geomEntropyBits_one, Real.logb_one, zero_add, Real.logb, Real.log_exp]; positivity
  · rw [geomEntropyBits_eq]; linarith [neg_mul_logb_one_sub_inv_le_logb_exp hlt]
/-- For every $M \ge 1$, $\mathrm{Ent}_2[\mathrm{Geom}(M)] < \log_2 M + 2$. -/
theorem geomEntropyBits_lt_logb_add_two {M : ℝ} (hM : 1 ≤ M) :
    geomEntropyBits M < Real.logb 2 M + 2 :=
  (geomEntropyBits_le_logb_add_logb_exp hM).trans_lt (by linarith [logb_two_exp_one_lt_two])
/-- For every $M \ge 1$, $\mathrm{Ent}_2[\mathrm{Geom}(M)] + 1 \le \log_2 M + 3$. -/
theorem geomEntropyBits_add_one_le_logb_add_three {M : ℝ} (hM : 1 ≤ M) :
    geomEntropyBits M + 1 ≤ Real.logb 2 M + 3 :=
  le_of_lt (by linarith [geomEntropyBits_lt_logb_add_two hM])
/-- On $1 \le M \le 2$, $\mathrm{Ent}_2[\mathrm{Geom}(M)] \le \log_2 M + 1$. -/
theorem geomEntropyBits_le_logb_add_one_of_le_two {M : ℝ} (hM₁ : 1 ≤ M) (hM₂ : M ≤ 2) :
    geomEntropyBits M ≤ Real.logb 2 M + 1 := by
  rcases eq_or_lt_of_le hM₁ with rfl | hlt
  · simp
  · have hM_p : 0 < M := zero_lt_one.trans hlt; have hM1_p : 0 < M - 1 := sub_pos.mpr hlt
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (div_pos hM_p hM1_p) (show 0 ≤ 2 - M by linarith) hM1_p.le (by ring)
    have h1 : M ≠ 0 := hM_p.ne'; have h2 : M - 1 ≠ 0 := hM1_p.ne'
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, show (2 - M) * 1 +
      (M - 1) * (M / (M - 1)) = 2 by rw [mul_div_cancel₀ M h2]; ring] at hconc
    have : -(M - 1) * Real.logb 2 (1 - 1 / M) ≤ 1 := by
      rw [Real.logb, show 1 - 1 / M = ((M / (M - 1))⁻¹ : ℝ) by field_simp, Real.log_inv,
        ← mul_div_assoc, div_le_one (Real.log_pos one_lt_two)]; linarith
    rw [geomEntropyBits_eq]; linarith
/-- At $M = 2$, $\mathrm{Ent}_2[\mathrm{Geom}(2)] = 2 = \log_2 2 + 1$. -/
@[simp] theorem geomEntropyBits_two : geomEntropyBits 2 = 2 := by
  rw [geomEntropyBits_eq, show (1 - 1 / (2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, Real.logb_inv,
    Real.logb_self_eq_one one_lt_two]; ring
/-- For every $M > 2$, $\log_2 M + 1 < \mathrm{Ent}_2[\mathrm{Geom}(M)]$. -/
theorem logb_add_one_lt_geomEntropyBits_of_two_lt {M : ℝ} (hM : 2 < M) :
    Real.logb 2 M + 1 < geomEntropyBits M := by
  have hM_p : 0 < M := by linarith
  have hM1_gt : 1 < M - 1 := by linarith
  have hM1_p : 0 < M - 1 := zero_lt_one.trans hM1_gt
  have hconc := strictConcaveOn_log_Ioi.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (by norm_num)
    (sub_pos.mpr ((div_lt_one hM1_p).mpr hM1_gt)) (one_div_pos.mpr hM1_p) (by ring)
  have h1 : M ≠ 0 := hM_p.ne'; have h2 : M - 1 ≠ 0 := hM1_p.ne'
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconc
  rw [show (1 - 1 / (M - 1)) * 1 + 1 / (M - 1) * 2 = M / (M - 1) by field_simp; ring,
    one_div_mul_eq_div, div_lt_iff₀ hM1_p] at hconc
  have : 1 < -(M - 1) * Real.logb 2 (1 - 1 / M) := by
    rw [Real.logb, show 1 - 1 / M = ((M / (M - 1))⁻¹ : ℝ) by field_simp, Real.log_inv,
      ← mul_div_assoc, one_lt_div (Real.log_pos one_lt_two)]; linarith
  rw [geomEntropyBits_eq]; linarith
/-- **Concrete discrepancy witness at $M = 4$** for Section II-B eq. (10) (`\label{eq:rs_rate}`,
line 191) and Section III-A (line 389): $\log_2 4 + 1 = 3 < \mathrm{Ent}_2[\mathrm{Geom}(4)]$. -/
theorem geomEntropyBits_four_gt : Real.logb 2 4 + 1 < geomEntropyBits 4 :=
  logb_add_one_lt_geomEntropyBits_of_two_lt (by norm_num)
/-- **Prefix-free Shannon source coding bound** when entropy is at most `geomEntropyBits M`. -/
theorem exists_isPrefixFreeCode_geomEntropyBits_bounds {X : Type*} [Fintype X]
    (p : PMF X) {M : ℝ} (hM : 1 ≤ M)
    (hEnt : InformationTheory.pmfEntropyBase 2 p ≤ geomEntropyBits M) :
    ∃ c : p.support → List Bool, InformationTheory.IsPrefixFreeCode c ∧
      InformationTheory.pmfEntropyBase 2 p ≤
        (∑ x : X, if hx : p x ≠ 0 then (p x).toReal * ((c ⟨x, hx⟩).length : ℝ) else 0) ∧
      (∑ x : X, if hx : p x ≠ 0 then (p x).toReal * ((c ⟨x, hx⟩).length : ℝ) else 0) <
        Real.logb 2 M + Real.logb 2 (Real.exp 1) + 1 ∧
      (∑ x : X, if hx : p x ≠ 0 then (p x).toReal * ((c ⟨x, hx⟩).length : ℝ) else 0) <
        Real.logb 2 M + 3 := by
  obtain ⟨c, hpf, hlo, hhi⟩ := InformationTheory.exists_isPrefixFreeCode_support_sum_bounds
    (A := Bool) (by decide : 2 ≤ Fintype.card Bool) p
  rw [Fintype.card_bool] at hlo hhi
  exact ⟨c, hpf, hlo, by linarith [geomEntropyBits_le_logb_add_logb_exp hM],
    by linarith [geomEntropyBits_le_logb_add_logb_exp hM, logb_two_exp_one_lt_two]⟩

end GeometricEntropy
/-! ### Part 3: Greedy Rejection Sampling (Section II-C, Algorithm 1 `\label{alg:grs}`) -/
section GreedyRejectionSampling
variable {Ω : Type*}

/-- Normalized indicator density ratio $r_E(y) = (1 / p) \mathbf{1}_E(y)$ of a fiber $E$. -/
def fiberDensityRatio (E : Set Ω) (p : ℝ) (y : Ω) : ℝ :=
  (1 / p) * E.indicator (fun _ ↦ (1 : ℝ)) y
/-- Evaluation of `fiberDensityRatio` inside $E$. -/
@[simp] lemma fiberDensityRatio_of_mem {E : Set Ω} {p : ℝ} {y : Ω} (hy : y ∈ E) :
    fiberDensityRatio E p y = 1 / p := by simp [fiberDensityRatio, Set.indicator_of_mem hy]
/-- Evaluation of `fiberDensityRatio` outside $E$. -/
@[simp] lemma fiberDensityRatio_of_notMem {E : Set Ω} {p : ℝ} {y : Ω} (hy : y ∉ E) :
    fiberDensityRatio E p y = 0 := by simp [fiberDensityRatio, Set.indicator_of_notMem hy]
/-- GRS superlevel set $\mathcal{H}(L) = \{y \in \Omega \mid L \le r(y)\}$. -/
def grsSuperlevelSet {α : Type*} (r : α → ℝ) (L : ℝ) : Set α := {y : α | L ≤ r y}
/-- Membership characterization for `grsSuperlevelSet`. -/
@[simp, grind =] lemma mem_grsSuperlevelSet_iff {α : Type*} (r : α → ℝ) (L : ℝ) (y : α) :
    y ∈ grsSuperlevelSet r L ↔ L ≤ r y := Iff.rfl

variable [MeasurableSpace Ω]

/-- Recursive GRS state $(L_k, S_k)$ (Algorithm 1). -/
def grsState (P : Measure Ω) (r : Ω → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | k + 1 =>
    let L_next := (grsState P r k).1 + (grsState P r k).2
    (L_next, ∫ y, max 0 (r y - L_next) ∂P)
/-- Initial GRS state `grsState P r 0 = (0, 1)`. -/
@[simp, grind =] lemma grsState_zero (P : Measure Ω) (r : Ω → ℝ) : grsState P r 0 = (0, 1) := rfl
/-- Cumulative density threshold $L_k$ at step $k$ of GRS. -/
def grsLevel (P : Measure Ω) (r : Ω → ℝ) (k : ℕ) : ℝ := (grsState P r k).1
/-- Survival probability $S_k$ at step $k$ of GRS. -/
def grsSurvival (P : Measure Ω) (r : Ω → ℝ) (k : ℕ) : ℝ := (grsState P r k).2
/-- Initial GRS level $L_0 = 0$. -/
@[simp, grind =] lemma grsLevel_zero (P : Measure Ω) (r : Ω → ℝ) : grsLevel P r 0 = 0 := rfl
/-- Initial GRS survival probability $S_0 = 1$. -/
@[simp, grind =] lemma grsSurvival_zero (P : Measure Ω) (r : Ω → ℝ) : grsSurvival P r 0 = 1 := rfl
/-- Level update equation $L_{k+1} = L_k + S_k$. -/
lemma grsLevel_succ (P : Measure Ω) (r : Ω → ℝ) (k : ℕ) :
    grsLevel P r (k + 1) = grsLevel P r k + grsSurvival P r k := rfl
/-- Survival update equation $S_{k+1} = \int \max(0, r(y) - L_{k+1}) \, dP(y)$. -/
lemma grsSurvival_succ (P : Measure Ω) (r : Ω → ℝ) (k : ℕ) :
    grsSurvival P r (k + 1) = ∫ y, max 0 (r y - grsLevel P r (k + 1)) ∂P := rfl
/-- Step-$k$ GRS acceptance probability $\alpha_k(y) = \min(1, \max(0, (r(y) - L_k) / S_k))$. -/
def grsAcceptProb (P : Measure Ω) (r : Ω → ℝ) (k : ℕ) (y : Ω) : ℝ :=
  min 1 (max 0 ((r y - grsLevel P r k) / grsSurvival P r k))
/-- Pointwise evaluation of `grsAcceptProb`. -/
@[simp, grind =] lemma grsAcceptProb_apply (P : Measure Ω) (r : Ω → ℝ) (k : ℕ) (y : Ω) :
    grsAcceptProb P r k y = min 1 (max 0 ((r y - grsLevel P r k) / grsSurvival P r k)) := rfl
/-- At every step $k$, the GRS survival mass $S_k$ is nonnegative. -/
theorem grsSurvival_nonneg (P : Measure Ω) (r : Ω → ℝ) : ∀ k : ℕ, 0 ≤ grsSurvival P r k
  | 0 => zero_le_one
  | _ + 1 => integral_nonneg fun _ ↦ le_max_left 0 _
/-- The GRS levels $k \mapsto L_k$ are monotone nondecreasing. -/
theorem grsLevel_mono (P : Measure Ω) (r : Ω → ℝ) : Monotone (grsLevel P r) :=
  monotone_nat_of_le_succ fun k ↦ by rw [grsLevel_succ]; linarith [grsSurvival_nonneg P r k]
/-- At every step $k$, the GRS level $L_k$ is nonnegative. -/
theorem grsLevel_nonneg (P : Measure Ω) (r : Ω → ℝ) (k : ℕ) : 0 ≤ grsLevel P r k := by
  simpa using grsLevel_mono P r (Nat.zero_le k)
/-- The GRS acceptance probability $\alpha_k(y)$ is always nonnegative. -/
theorem grsAcceptProb_nonneg (P : Measure Ω) (r : Ω → ℝ) (k : ℕ) (y : Ω) :
    0 ≤ grsAcceptProb P r k y := le_min zero_le_one (le_max_left 0 _)
/-- The GRS acceptance probability $\alpha_k(y)$ never exceeds $1$. -/
theorem grsAcceptProb_le_one (P : Measure Ω) (r : Ω → ℝ) (k : ℕ) (y : Ω) :
    grsAcceptProb P r k y ≤ 1 := min_le_left 1 _
/-- The GRS acceptance probability packaged in `unitInterval`. -/
def grsAcceptProbUnit (P : Measure Ω) (r : Ω → ℝ) (k : ℕ) (y : Ω) : unitInterval :=
  ⟨grsAcceptProb P r k y, ⟨grsAcceptProb_nonneg P r k y, grsAcceptProb_le_one P r k y⟩⟩
/-- Coercion of `grsAcceptProbUnit` to `ℝ`. -/
@[simp, grind =] lemma coe_grsAcceptProbUnit (P : Measure Ω) (r : Ω → ℝ) (k : ℕ) (y : Ω) :
    ((grsAcceptProbUnit P r k y : unitInterval) : ℝ) = grsAcceptProb P r k y := rfl
/-- Integral-to-superlevel identity:
$\int \max(0, r(y) - L) \, dP = \int_{\mathcal{H}(L)} r \, dP - L \cdot P(\mathcal{H}(L))$. -/
theorem integral_max_zero_sub_eq_setIntegral_sub (P : Measure Ω) [IsFiniteMeasure P]
    {r : Ω → ℝ} (hr_meas : Measurable r) (hr_int : Integrable r P) (L : ℝ) :
    (∫ y, max 0 (r y - L) ∂P) =
      (∫ y in grsSuperlevelSet r L, r y ∂P) - L * P.real (grsSuperlevelSet r L) := by
  have hind : (fun y ↦ max 0 (r y - L)) = (grsSuperlevelSet r L).indicator (fun y ↦ r y - L) := by
    ext y; by_cases hy : y ∈ grsSuperlevelSet r L
    · rw [Set.indicator_of_mem hy, max_eq_right (sub_nonneg.mpr hy)]
    · rw [Set.indicator_of_notMem hy, max_eq_left (sub_nonpos.mpr (not_le.mp hy).le)]
  rw [hind, integral_indicator (show MeasurableSet (grsSuperlevelSet r L) from
    measurableSet_le measurable_const hr_meas), integral_sub hr_int.integrableOn
    (integrableOn_const (by finiteness)), setIntegral_const, smul_eq_mul, mul_comm]
/-- **Equivalence with the superlevel-set survival update** for
$Q = P.\mathrm{withDensity}(\mathrm{ENNReal.ofReal} \circ r)$. -/
theorem grsSurvival_succ_eq_withDensity_sub (P : Measure Ω) [IsFiniteMeasure P]
    {r : Ω → ℝ} (hr_meas : Measurable r) (hr_nonneg : ∀ y, 0 ≤ r y) (hr_int : Integrable r P)
    (k : ℕ) :
    grsSurvival P r (k + 1) =
      (P.withDensity (fun y ↦ ENNReal.ofReal (r y))).real
        (grsSuperlevelSet r (grsLevel P r (k + 1))) -
      grsLevel P r (k + 1) * P.real (grsSuperlevelSet r (grsLevel P r (k + 1))) := by
  rw [grsSurvival_succ, integral_max_zero_sub_eq_setIntegral_sub P hr_meas hr_int]; congr 1
  rw [measureReal_def, withDensity_apply _ (show MeasurableSet (grsSuperlevelSet r _) from
    measurableSet_le measurable_const hr_meas), ← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ hr_nonneg) hr_meas.aestronglyMeasurable.restrict]
/-- **Equivalence with the superlevel-set survival update** for $Q \ll P$ with $r = dQ / dP$. -/
theorem grsSurvival_succ_eq_rnDeriv_sub (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hQP : Q ≪ P) (k : ℕ) :
    let r := fun y ↦ (Q.rnDeriv P y).toReal
    grsSurvival P r (k + 1) =
      Q.real (grsSuperlevelSet r (grsLevel P r (k + 1))) -
      grsLevel P r (k + 1) * P.real (grsSuperlevelSet r (grsLevel P r (k + 1))) := by
  intro r
  rw [grsSurvival_succ, integral_max_zero_sub_eq_setIntegral_sub P
    (Measure.measurable_rnDeriv Q P).ennreal_toReal Measure.integrable_toReal_rnDeriv,
    Measure.setIntegral_toReal_rnDeriv hQP]
/-- **Pointwise GRS telescoping identity**:
$S_k \alpha_k(y) = \max(0, r(y) - L_k) - \max(0, r(y) - L_{k+1})$. -/
theorem grsSurvival_mul_grsAcceptProb_eq_sub (P : Measure Ω) (r : Ω → ℝ) (k : ℕ) (y : Ω) :
    grsSurvival P r k * grsAcceptProb P r k y =
      max 0 (r y - grsLevel P r k) - max 0 (r y - grsLevel P r (k + 1)) := by
  rw [grsAcceptProb_apply, grsLevel_succ]
  set L := grsLevel P r k; set S := grsSurvival P r k; have hS : 0 ≤ S := grsSurvival_nonneg P r k
  rcases eq_or_lt_of_le hS with hS0 | hS_p
  · rw [← hS0]; simp
  · rw [mul_min_of_nonneg _ _ hS, mul_one, mul_max_of_nonneg _ _ hS, mul_zero,
      mul_div_cancel₀ _ hS_p.ne']
    rcases le_total (r y - L) 0 with h | h
    · rw [max_eq_left h, min_eq_right hS, max_eq_left (by linarith), sub_zero]
    · rcases le_total (r y - L) S with h' | h'
      · rw [max_eq_right h, min_eq_right h', max_eq_left (by linarith), sub_zero]
      · rw [max_eq_right h, min_eq_left h', max_eq_right (by linarith)]; ring
/-- When $r(y) \ge 0$, $\sum_{k=0}^{m-1} S_k \alpha_k(y) = r(y) - \max(0, r(y) - L_m)$. -/
theorem sum_grsSurvival_mul_grsAcceptProb_eq (P : Measure Ω) {r : Ω → ℝ} {y : Ω}
    (hr : 0 ≤ r y) (m : ℕ) :
    (∑ k ∈ Finset.range m, grsSurvival P r k * grsAcceptProb P r k y) =
      r y - max 0 (r y - grsLevel P r m) := by
  simp_rw [grsSurvival_mul_grsAcceptProb_eq_sub]
  simpa [max_eq_right hr] using Finset.sum_range_sub' (fun k ↦ max 0 (r y - grsLevel P r k)) m
/-- When $r \ge 0$ and $\int r \, dP = 1$, $S_k = \int \max(0, r(y) - L_k) \, dP(y)$. -/
theorem grsSurvival_eq_integral_max (P : Measure Ω) {r : Ω → ℝ}
    (hr_nonneg : ∀ y, 0 ≤ r y) (hr_one : ∫ y, r y ∂P = 1) :
    ∀ k : ℕ, grsSurvival P r k = ∫ y, max 0 (r y - grsLevel P r k) ∂P
  | 0 => by
    simp only [grsSurvival_zero, grsLevel_zero, sub_zero, max_eq_right (hr_nonneg _), hr_one]
  | _ + 1 => rfl
private lemma integrable_max_zero_sub (P : Measure Ω) [IsFiniteMeasure P]
    {r : Ω → ℝ} (hr_int : Integrable r P) (L : ℝ) : Integrable (fun y ↦ max 0 (r y - L)) P :=
  (integrable_zero Ω ℝ P).sup (hr_int.sub (integrable_const L))
/-- **Integrated GRS telescoping identity**: $\int S_k \alpha_k(y) \, dP(y) = S_k - S_{k+1}$. -/
theorem integral_grsSurvival_mul_grsAcceptProb_eq_sub (P : Measure Ω) [IsFiniteMeasure P]
    {r : Ω → ℝ} (hr_nonneg : ∀ y, 0 ≤ r y) (hr_int : Integrable r P)
    (hr_one : ∫ y, r y ∂P = 1) (k : ℕ) :
    (∫ y, grsSurvival P r k * grsAcceptProb P r k y ∂P) =
      grsSurvival P r k - grsSurvival P r (k + 1) := by
  simp_rw [grsSurvival_mul_grsAcceptProb_eq_sub]
  rw [integral_sub (integrable_max_zero_sub P hr_int _) (integrable_max_zero_sub P hr_int _),
    ← grsSurvival_eq_integral_max P hr_nonneg hr_one k,
    ← grsSurvival_eq_integral_max P hr_nonneg hr_one (k + 1)]
/-- The sequence $k \mapsto S_k$ of GRS survival probabilities is antitone nonincreasing. -/
theorem grsSurvival_antitone (P : Measure Ω) [IsFiniteMeasure P]
    {r : Ω → ℝ} (hr_nonneg : ∀ y, 0 ≤ r y) (hr_int : Integrable r P)
    (hr_one : ∫ y, r y ∂P = 1) : Antitone (grsSurvival P r) :=
  antitone_nat_of_succ_le fun k ↦ by
    have h0 := integral_nonneg (μ := P) fun y ↦
      mul_nonneg (grsSurvival_nonneg P r k) (grsAcceptProb_nonneg P r k y)
    rw [integral_grsSurvival_mul_grsAcceptProb_eq_sub P hr_nonneg hr_int hr_one k] at h0; linarith
/-- **Finite integrated GRS telescoping sum**: $\sum_{k < m} \int S_k \alpha_k = 1 - S_m$. -/
theorem sum_integral_grsSurvival_mul_grsAcceptProb_eq (P : Measure Ω) [IsFiniteMeasure P]
    {r : Ω → ℝ} (hr_nonneg : ∀ y, 0 ≤ r y) (hr_int : Integrable r P)
    (hr_one : ∫ y, r y ∂P = 1) (m : ℕ) :
    (∑ k ∈ Finset.range m, ∫ y, grsSurvival P r k * grsAcceptProb P r k y ∂P) =
      1 - grsSurvival P r m := by
  simp_rw [integral_grsSurvival_mul_grsAcceptProb_eq_sub P hr_nonneg hr_int hr_one]
  simpa using Finset.sum_range_sub' (grsSurvival P r) m
/-- Closed-form recursion for `(grsLevel, grsSurvival)` on a deterministic fiber $E$ with
$p = P(E) \in (0, 1]$: $L_k = (1 - (1 - p)^k) / p$ and $S_k = (1 - p)^k$. -/
theorem grsLevel_and_grsSurvival_fiberDensityRatio (P : Measure Ω) [IsProbabilityMeasure P]
    {E : Set Ω} (hE : MeasurableSet E) {p : ℝ} (hp_eq : p = P.real E) (hp_pos : 0 < p) (k : ℕ) :
    grsLevel P (fiberDensityRatio E p) k = (1 - (1 - p) ^ k) / p ∧
      grsSurvival P (fiberDensityRatio E p) k = (1 - p) ^ k := by
  have h1p_nn : 0 ≤ 1 - p := sub_nonneg.mpr (hp_eq ▸ measureReal_le_one)
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨hL, hS⟩
    have hLn : grsLevel P (fiberDensityRatio E p) (k + 1) = (1 - (1 - p) ^ (k + 1)) / p := by
      rw [grsLevel_succ, hL, hS]; have := hp_pos.ne'; field_simp; ring
    refine ⟨hLn, ?_⟩; rw [grsSurvival_succ, hLn]
    have hind : (fun y ↦ max 0 (fiberDensityRatio E p y - (1 - (1 - p) ^ (k + 1)) / p)) =
        E.indicator (fun _ ↦ (1 - p) ^ (k + 1) / p) := by
      ext y; by_cases hy : y ∈ E
      · rw [fiberDensityRatio_of_mem hy, Set.indicator_of_mem hy,
          show 1 / p - (1 - (1 - p) ^ (k + 1)) / p = (1 - p) ^ (k + 1) / p by ring,
          max_eq_right (div_nonneg (pow_nonneg h1p_nn _) hp_pos.le)]
      · rw [fiberDensityRatio_of_notMem hy, Set.indicator_of_notMem hy, zero_sub,
          max_eq_left (neg_nonpos.mpr (div_nonneg
            (sub_nonneg.mpr (pow_le_one₀ h1p_nn (by linarith))) hp_pos.le))]
    rw [hind, integral_indicator hE, setIntegral_const, smul_eq_mul, ← hp_eq,
      mul_div_cancel₀ _ hp_pos.ne']
/-- Closed-form GRS survival probability on a deterministic fiber $E$: $S_k = (1 - p)^k$. -/
theorem grsSurvival_indicator (P : Measure Ω) [IsProbabilityMeasure P]
    {E : Set Ω} (hE : MeasurableSet E) {p : ℝ} (hp_eq : p = P.real E) (hp_pos : 0 < p) (k : ℕ) :
    grsSurvival P (fiberDensityRatio E p) k = (1 - p) ^ k :=
  (grsLevel_and_grsSurvival_fiberDensityRatio P hE hp_eq hp_pos k).2
/-- Closed-form GRS level on a deterministic fiber $E$: $L_k = (1 - (1 - p)^k) / p$. -/
theorem grsLevel_indicator (P : Measure Ω) [IsProbabilityMeasure P]
    {E : Set Ω} (hE : MeasurableSet E) {p : ℝ} (hp_eq : p = P.real E) (hp_pos : 0 < p) (k : ℕ) :
    grsLevel P (fiberDensityRatio E p) k = (1 - (1 - p) ^ k) / p :=
  (grsLevel_and_grsSurvival_fiberDensityRatio P hE hp_eq hp_pos k).1
/-- On a deterministic fiber $E$, every $y \in E$ is accepted with $\alpha_k(y) = 1$. -/
theorem grsAcceptProb_indicator_of_mem (P : Measure Ω) [IsProbabilityMeasure P]
    {E : Set Ω} (hE : MeasurableSet E) {p : ℝ} (hp_eq : p = P.real E) (hp_pos : 0 < p)
    {k : ℕ} (hpow : (1 - p) ^ k ≠ 0) {y : Ω} (hy : y ∈ E) :
    grsAcceptProb P (fiberDensityRatio E p) k y = 1 := by
  rw [grsAcceptProb_apply, fiberDensityRatio_of_mem hy, grsLevel_indicator P hE hp_eq hp_pos k,
    grsSurvival_indicator P hE hp_eq hp_pos k,
    show 1 / p - (1 - (1 - p) ^ k) / p = (1 - p) ^ k / p by ring, div_right_comm, div_self hpow,
    max_eq_right (one_div_nonneg.mpr hp_pos.le),
    min_eq_left (one_le_one_div hp_pos (hp_eq ▸ measureReal_le_one))]
/-- Outside a deterministic fiber $E$, every $y \notin E$ is rejected ($\alpha_k(y) = 0$). -/
theorem grsAcceptProb_indicator_of_notMem (P : Measure Ω) (E : Set Ω) (p : ℝ)
    (k : ℕ) {y : Ω} (hy : y ∉ E) : grsAcceptProb P (fiberDensityRatio E p) k y = 0 := by
  rw [grsAcceptProb_apply, fiberDensityRatio_of_notMem hy, zero_sub,
    max_eq_left (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (grsLevel_nonneg P _ k))
      (grsSurvival_nonneg P _ k)), min_eq_right zero_le_one]
/-- **GRS termination**: the survival probabilities $S_k$ converge to $0$ as $k \to \infty$. -/
theorem tendsto_grsSurvival_zero (P : Measure Ω) [IsFiniteMeasure P] {r : Ω → ℝ}
    (hr_nonneg : ∀ y, 0 ≤ r y) (hr_int : Integrable r P) (hr_one : ∫ y, r y ∂P = 1) :
    Filter.Tendsto (grsSurvival P r) Filter.atTop (nhds 0) := by
  have hanti : Antitone (grsSurvival P r) := grsSurvival_antitone P hr_nonneg hr_int hr_one
  have hnn : ∀ k, 0 ≤ grsSurvival P r k := grsSurvival_nonneg P r
  have hbdd : BddBelow (Set.range (grsSurvival P r)) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hnn k⟩
  set c := ⨅ k, grsSurvival P r k
  have htend : Filter.Tendsto (grsSurvival P r) Filter.atTop (nhds c) :=
    tendsto_atTop_ciInf hanti hbdd
  have hc_nn : 0 ≤ c := le_ciInf hnn
  rcases eq_or_lt_of_le hc_nn with hc0 | hc_pos
  · exact hc0 ▸ htend
  · have hL_ge : ∀ k : ℕ, (k : ℝ) * c ≤ grsLevel P r k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, add_mul, one_mul, grsLevel_succ]
        exact add_le_add ih (ciInf_le hbdd k)
    have hlim : ∀ y : Ω,
        Filter.Tendsto (fun k ↦ max 0 (r y - grsLevel P r k)) Filter.atTop (nhds 0) := fun y ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt (r y / c)
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
      have hkc : r y < (k : ℝ) * c := by
        have h1 : r y < (N : ℝ) * c := (div_lt_iff₀ hc_pos).mp hN
        exact h1.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hc_pos.le)
      exact (max_eq_left (sub_nonpos.mpr (hkc.le.trans (hL_ge k)))).symm
    have h0 : Filter.Tendsto (fun k ↦ ∫ y, max 0 (r y - grsLevel P r k) ∂P)
        Filter.atTop (nhds (∫ _ : Ω, (0 : ℝ) ∂P)) :=
      tendsto_integral_of_dominated_convergence r
        (fun k ↦ (integrable_max_zero_sub P hr_int _).aestronglyMeasurable) hr_int
        (fun k ↦ Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (le_max_left 0 _)]
          exact max_le (hr_nonneg y) (sub_le_self _ (grsLevel_nonneg P r k)))
        (Filter.Eventually.of_forall hlim)
    rw [integral_zero] at h0
    simp_rw [← grsSurvival_eq_integral_max P hr_nonneg hr_one] at h0
    exact absurd (tendsto_nhds_unique htend h0) hc_pos.ne'
/-- **GRS stopping-time normalization**: $\sum_{k=0}^\infty (S_k - S_{k+1}) = 1$. -/
theorem grs_stopping_prob_hasSum_one (P : Measure Ω) [IsFiniteMeasure P] {r : Ω → ℝ}
    (hr_nonneg : ∀ y, 0 ≤ r y) (hr_int : Integrable r P) (hr_one : ∫ y, r y ∂P = 1) :
    HasSum (fun k : ℕ ↦ grsSurvival P r k - grsSurvival P r (k + 1)) 1 := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ sub_nonneg.mpr
    (grsSurvival_antitone P hr_nonneg hr_int hr_one (Nat.le_succ k))) 1).mpr ?_
  have hsum : ∀ m : ℕ, (∑ k ∈ Finset.range m, (grsSurvival P r k - grsSurvival P r (k + 1))) =
      1 - grsSurvival P r m := fun m ↦ by
    simpa using Finset.sum_range_sub' (grsSurvival P r) m
  simp_rw [hsum]
  simpa using tendsto_const_nhds.sub (tendsto_grsSurvival_zero P hr_nonneg hr_int hr_one)
/-- **GRS exact target law**: summing accepted measures over all steps recovers $Q(A)$. -/
theorem tsum_setIntegral_grsAcceptProb_eq (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P) (A : Set Ω) :
    let r := fun y ↦ (Q.rnDeriv P y).toReal
    (∑' k : ℕ, ∫ y in A, grsSurvival P r k * grsAcceptProb P r k y ∂P) = Q.real A := by
  intro r
  have hr_nn : ∀ y, 0 ≤ r y := fun _ ↦ ENNReal.toReal_nonneg
  have hr_int : Integrable r P := Measure.integrable_toReal_rnDeriv
  have hr_one : ∫ y, r y ∂P = 1 := by rw [Measure.integral_toReal_rnDeriv hQP, probReal_univ]
  have hint_w : ∀ k, IntegrableOn (fun y ↦ grsSurvival P r k * grsAcceptProb P r k y) A P :=
    fun k ↦ by
      simp_rw [grsSurvival_mul_grsAcceptProb_eq_sub]
      exact ((integrable_max_zero_sub P hr_int _).sub
        (integrable_max_zero_sub P hr_int _)).integrableOn
  refine HasSum.tsum_eq ((hasSum_iff_tendsto_nat_of_nonneg (fun k ↦
    integral_nonneg fun y ↦ mul_nonneg (grsSurvival_nonneg P r k)
      (grsAcceptProb_nonneg P r k y)) (Q.real A)).mpr ?_)
  have hpart : ∀ m : ℕ,
      (∑ k ∈ Finset.range m, ∫ y in A, grsSurvival P r k * grsAcceptProb P r k y ∂P) =
        Q.real A - ∫ y in A, max 0 (r y - grsLevel P r m) ∂P := fun m ↦ by
    rw [← integral_finsetSum _ fun k _ ↦ hint_w k]
    simp_rw [sum_grsSurvival_mul_grsAcceptProb_eq P (hr_nn _) m]
    rw [integral_sub hr_int.integrableOn (integrable_max_zero_sub P hr_int _).integrableOn,
      Measure.setIntegral_toReal_rnDeriv hQP A]
  simp_rw [hpart]
  have hrem : Filter.Tendsto (fun m ↦ ∫ y in A, max 0 (r y - grsLevel P r m) ∂P)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_grsSurvival_zero P hr_nn hr_int hr_one)
      (fun m ↦ integral_nonneg fun _ ↦ le_max_left 0 _)
      (fun m ↦ (setIntegral_le_integral (integrable_max_zero_sub P hr_int _)
        (Filter.Eventually.of_forall fun _ ↦ le_max_left 0 _)).trans_eq
        (grsSurvival_eq_integral_max P hr_nn hr_one m).symm)
  simpa using tendsto_const_nhds.sub hrem
/-- **Product representation of GRS survival**: $\prod_{j < k} (1 - \int \alpha_j \, dP) = S_k$. -/
theorem prod_one_sub_integral_grsAcceptProb_eq_grsSurvival (P : Measure Ω) [IsFiniteMeasure P]
    {r : Ω → ℝ} (hr_nonneg : ∀ y, 0 ≤ r y) (hr_int : Integrable r P) (hr_one : ∫ y, r y ∂P = 1)
    (k : ℕ) :
    (∏ j ∈ Finset.range k, (1 - ∫ y, grsAcceptProb P r j y ∂P)) = grsSurvival P r k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, mul_sub, mul_one, ← integral_const_mul,
      integral_grsSurvival_mul_grsAcceptProb_eq_sub P hr_nonneg hr_int hr_one k]
    ring
/-- Almost-everywhere congruence of the recursive GRS state `(grsState P r k)`. -/
theorem grsState_congr_ae (P : Measure Ω) {r r' : Ω → ℝ} (hr : r =ᵐ[P] r') (k : ℕ) :
    grsState P r k = grsState P r' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [grsState, ih]
    congr 1
    exact integral_congr_ae (hr.mono fun y hy ↦ by dsimp only; rw [hy])
/-- Almost-everywhere congruence of the GRS threshold `grsLevel P r k`. -/
theorem grsLevel_congr_ae (P : Measure Ω) {r r' : Ω → ℝ} (hr : r =ᵐ[P] r') (k : ℕ) :
    grsLevel P r k = grsLevel P r' k :=
  congrArg Prod.fst (grsState_congr_ae P hr k)
/-- Almost-everywhere congruence of the GRS survival probability `grsSurvival P r k`. -/
theorem grsSurvival_congr_ae (P : Measure Ω) {r r' : Ω → ℝ} (hr : r =ᵐ[P] r') (k : ℕ) :
    grsSurvival P r k = grsSurvival P r' k :=
  congrArg Prod.snd (grsState_congr_ae P hr k)
/-- Almost-everywhere congruence of the GRS acceptance probability `grsAcceptProb P r k`. -/
theorem grsAcceptProb_congr_ae (P : Measure Ω) {r r' : Ω → ℝ} (hr : r =ᵐ[P] r') (k : ℕ) :
    grsAcceptProb P r k =ᵐ[P] grsAcceptProb P r' k := by
  filter_upwards [hr] with y hy
  simp only [grsAcceptProb_apply, hy, grsLevel_congr_ae P hr k, grsSurvival_congr_ae P hr k]
/-- **Radon-Nikodym bridge for conditional probability**: the density $d(P[\cdot \mid E])/dP$
equals `fiberDensityRatio E (P.real E)` $P$-almost everywhere. -/
theorem cond_rnDeriv_eq_fiberDensityRatio_ae (P : Measure Ω) [IsProbabilityMeasure P]
    {E : Set Ω} (hE : MeasurableSet E) (hpos : 0 < P.real E) :
    (fun y ↦ ((P[|E]).rnDeriv P y).toReal) =ᵐ[P] fiberDensityRatio E (P.real E) := by
  have hof : (fun y ↦ ENNReal.ofReal (fiberDensityRatio E (P.real E) y)) =
      E.indicator (fun _ ↦ (P E)⁻¹) := by
    ext y; by_cases hy : y ∈ E
    · rw [fiberDensityRatio_of_mem hy, Set.indicator_of_mem hy, one_div,
        ENNReal.ofReal_inv_of_pos hpos, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top P E)]
    · rw [fiberDensityRatio_of_notMem hy, Set.indicator_of_notMem hy, ENNReal.ofReal_zero]
  have hwd : P[|E] = P.withDensity (fun y ↦ ENNReal.ofReal (fiberDensityRatio E (P.real E) y)) := by
    ext s hs
    rw [ProbabilityTheory.cond_apply hE P s, withDensity_apply _ hs, hof,
      lintegral_indicator hE, Measure.restrict_restrict hE, setLIntegral_const, mul_comm]
  have hmeas : Measurable (fun y ↦ ENNReal.ofReal (fiberDensityRatio E (P.real E) y)) := by
    rw [hof]; exact measurable_const.indicator hE
  filter_upwards [hwd ▸ Measure.rnDeriv_withDensity P hmeas] with y hy
  rw [hy, ENNReal.toReal_ofReal]
  by_cases hyE : y ∈ E
  · rw [fiberDensityRatio_of_mem hyE]; positivity
  · rw [fiberDensityRatio_of_notMem hyE]

end GreedyRejectionSampling
/-! ### Part 4: Gibbs Maximum-Entropy, Dyadic-Shell Entropy, and GRS Log-Index Bounds -/
section GRSRateBounds
private lemma negMulLog_le_geom_linear {M : ℝ} (hM : 1 < M) {q : ℝ} (hq : 0 ≤ q) (j : ℕ) :
    Real.negMulLog q ≤ q * Real.log M - (j : ℝ) * q * Real.log (1 - 1 / M) +
      ((1 - 1 / M) ^ j * (1 / M) - q) := by
  have hM_p : 0 < M := zero_lt_one.trans hM; have h1M_p : 0 < 1 / M := one_div_pos.mpr hM_p
  have hp_p : 0 < 1 - 1 / M := sub_pos.mpr ((div_lt_one hM_p).mpr hM)
  set g := (1 - 1 / M) ^ j * (1 / M); have hg_p : 0 < g := mul_pos (pow_pos hp_p j) h1M_p
  rcases eq_or_lt_of_le hq with rfl | hq_p
  · simp [hg_p.le]
  · have := mul_log_div_le hg_p hq_p
    have : Real.log g = (j : ℝ) * Real.log (1 - 1 / M) - Real.log M := by
      dsimp [g]; rw [Real.log_mul (pow_pos hp_p j).ne' h1M_p.ne', Real.log_pow, one_div,
        Real.log_inv]; ring
    rw [Real.negMulLog_def]; nlinarith
private lemma hasSum_geom_pmf {M : ℝ} (hM : 1 ≤ M) :
    HasSum (fun j : ℕ ↦ (1 - 1 / M) ^ j * (1 / M)) 1 := by
  simpa [coe_geomSuccessProb] using hasSum_one_geometricMeasure (geomSuccessProb_ne_zero hM)
private lemma summable_negMulLog_of_summable_mean {q : ℕ → ℝ} (hq_nn : ∀ j, 0 ≤ q j)
    (hq_sum : HasSum q 1) (hq_m : Summable (fun j : ℕ ↦ (j : ℝ) * q j)) :
    Summable (fun j : ℕ ↦ Real.negMulLog (q j)) :=
  Summable.of_nonneg_of_le
    (fun j ↦ Real.negMulLog_nonneg (hq_nn j) (le_hasSum hq_sum j fun k _ ↦ hq_nn k))
    (fun j ↦ negMulLog_le_geom_linear (by norm_num : (1 : ℝ) < 2) (hq_nn j) j)
    (((hq_sum.summable.mul_right _).sub (hq_m.mul_right _)).add
      ((hasSum_geom_pmf (by norm_num : (1 : ℝ) ≤ 2)).summable.sub hq_sum.summable))
/-- **Maximum-entropy property of the geometric distribution on $\mathbb{N}$**: any PMF $q$ with
finite mean $\mu$ satisfies $\mathrm{Ent}_2[q] \le \mathrm{Ent}_2[\mathrm{Geom}(\mu + 1)]$. -/
theorem tsum_negMulLog_div_log_two_le_geomEntropyBits_mean {q : ℕ → ℝ}
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : HasSum q 1)
    (hq_mean_summable : Summable (fun j : ℕ ↦ (j : ℝ) * q j)) :
    (∑' j : ℕ, Real.negMulLog (q j) / Real.log 2) ≤
      geomEntropyBits ((∑' j : ℕ, (j : ℝ) * q j) + 1) := by
  set μ := ∑' j : ℕ, (j : ℝ) * q j
  have hμ_nn : 0 ≤ μ := tsum_nonneg fun j ↦ mul_nonneg (Nat.cast_nonneg j) (hq_nonneg j)
  rcases eq_or_lt_of_le hμ_nn with hμ0 | hμ_pos
  · have hq_s : ∀ j : ℕ, q (j + 1) = 0 := fun j ↦ (mul_eq_zero.mp (le_antisymm
      (hμ0 ▸ le_hasSum hq_mean_summable.hasSum (j + 1) fun k _ ↦
        mul_nonneg (Nat.cast_nonneg k) (hq_nonneg k))
      (mul_nonneg (Nat.cast_nonneg (j + 1)) (hq_nonneg (j + 1))))).resolve_left (by positivity)
    have hq0 : q 0 = 1 := by
      have h := hq_sum.tsum_eq; rw [hq_sum.summable.tsum_eq_zero_add] at h; simpa [hq_s] using h
    have hz : ∀ j : ℕ, Real.negMulLog (q j) / Real.log 2 = 0 := fun j ↦ by
      cases j <;> simp [hq0, hq_s]
    simp [hz, ← hμ0]
  · set M := μ + 1; have hM : 1 < M := by dsimp [M]; linarith
    have hU := ((hq_sum.mul_right (Real.log M)).sub
      (hq_mean_summable.hasSum.mul_right (Real.log (1 - 1 / M)))).add
      ((hasSum_geom_pmf hM.le).sub hq_sum)
    rw [tsum_div_const, geomEntropyBits_eq_div_log_two]
    exact div_le_div_of_nonneg_right
      (((summable_negMulLog_of_summable_mean hq_nonneg hq_sum hq_mean_summable).tsum_le_tsum
        (fun j ↦ negMulLog_le_geom_linear hM (hq_nonneg j) j) hU.summable).trans_eq
        (by rw [hU.tsum_eq, geomEntropyNats_def]; dsimp [M]; ring)) (Real.log_pos one_lt_two).le
/-- **Maximum-entropy geometric bound with mean bound $I$**: if $\sum j q_j \le I$, then
$\mathrm{Ent}_2[q] \le \mathrm{Ent}_2[\mathrm{Geom}(I + 1)]$. -/
theorem tsum_negMulLog_div_log_two_le_geomEntropyBits {q : ℕ → ℝ}
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : HasSum q 1)
    (hq_mean_summable : Summable (fun j : ℕ ↦ (j : ℝ) * q j))
    {I : ℝ} (hq_mean : (∑' j : ℕ, (j : ℝ) * q j) ≤ I) :
    (∑' j : ℕ, Real.negMulLog (q j) / Real.log 2) ≤ geomEntropyBits (I + 1) := by
  have hμ : 0 ≤ ∑' j : ℕ, (j : ℝ) * q j :=
    tsum_nonneg fun j ↦ mul_nonneg (Nat.cast_nonneg j) (hq_nonneg j)
  exact (tsum_negMulLog_div_log_two_le_geomEntropyBits_mean hq_nonneg hq_sum
    hq_mean_summable).trans (geomEntropyBits_mono (by linarith) (by linarith))
/-- Corollary: any PMF $q$ on $\mathbb{N}$ with mean $\le I$ ($I \ge 0$) satisfies
$\mathrm{Ent}_2[q] \le \log_2(I + 1) + \log_2 e$. -/
theorem tsum_negMulLog_div_log_two_le_logb_add_logb_exp {q : ℕ → ℝ}
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : HasSum q 1)
    (hq_mean_summable : Summable (fun j : ℕ ↦ (j : ℝ) * q j))
    {I : ℝ} (hI_nonneg : 0 ≤ I) (hq_mean : (∑' j : ℕ, (j : ℝ) * q j) ≤ I) :
    (∑' j : ℕ, Real.negMulLog (q j) / Real.log 2) ≤
      Real.logb 2 (I + 1) + Real.logb 2 (Real.exp 1) :=
  (tsum_negMulLog_div_log_two_le_geomEntropyBits hq_nonneg hq_sum hq_mean_summable
    hq_mean).trans (geomEntropyBits_le_logb_add_logb_exp (by linarith))
private lemma sum_dyadicShell_eq_sum_range (f : ℕ → ℝ) (hf0 : f 0 = 0) (m : ℕ) :
    (∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f k) =
      ∑ k ∈ Finset.range (2 ^ m), f k := by
  have hIco : (∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f k) =
      ∑ k ∈ Finset.Ico 1 (2 ^ m), f k := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      exact Finset.sum_Ico_consecutive f Nat.one_le_two_pow
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ m))
  rw [hIco, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.two_pow_pos m) f, hf0, zero_add]
private lemma hasSum_dyadicShell {f : ℕ → ℝ} {s : ℝ} (hf0 : f 0 = 0) (hf_nn : ∀ k, 0 ≤ f k)
    (hsum : HasSum f s) : HasSum (fun j : ℕ ↦ ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f k) s := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ Finset.sum_nonneg fun k _ ↦ hf_nn k) s).mpr ?_
  simp_rw [sum_dyadicShell_eq_sum_range f hf0]
  exact hsum.tendsto_sum_nat.comp
    (Filter.tendsto_atTop_mono (fun m ↦ Nat.lt_two_pow_self.le) Filter.tendsto_id)
private lemma sum_negMulLog_dyadicShell_le {p : ℕ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (j : ℕ) :
    (∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), Real.negMulLog (p k)) ≤
      Real.negMulLog (∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), p k) +
        (∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), p k) * (j : ℝ) * Real.log 2 := by
  set S := Finset.Ico (2 ^ j) (2 ^ (j + 1)); set Q := ∑ k ∈ S, p k
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun k _ ↦ hp_nn k
  rcases eq_or_lt_of_le hQ_nn with hQ0 | hQ_p
  · have hp0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hp_nn k)).mp hQ0.symm
    rw [Finset.sum_eq_zero fun k hk ↦ by simp [hp0 k hk], ← hQ0]; simp
  · have hpow_p : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    set u := Q / (2 : ℝ) ^ j; have hu_p : 0 < u := div_pos hQ_p hpow_p
    have hle := Finset.sum_le_sum (s := S) fun k _ ↦ show
        Real.negMulLog (p k) ≤ -p k * Real.log u + (u - p k) from by
      rcases eq_or_lt_of_le (hp_nn k) with hk0 | hk_p
      · simp [← hk0, hu_p.le]
      · have := mul_log_div_le hu_p hk_p; rw [Real.negMulLog_def]; linarith
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
      show S.card = 2 ^ j by dsimp [S]; rw [Nat.card_Ico, pow_succ]; omega, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ Q hpow_p.ne', Finset.sum_neg_distrib,
      sub_self, add_zero, show Real.log u = Real.log Q - (j : ℝ) * Real.log 2 by
        dsimp [u]; rw [Real.log_div hQ_p.ne' hpow_p.ne', Real.log_pow]] at hle
    have : Real.negMulLog Q = -Q * Real.log Q := rfl; linarith
/-- **Dyadic-shell binary entropy bound on $\mathbb{N}$**: for any PMF $p$ on $k \ge 1$ with
mean $\mu_{\mathrm{shell}} = \sum_k \lfloor \log_2 k \rfloor p(k)$,
$\mathrm{Ent}_2[p] \le \mu_{\mathrm{shell}} + \log_2(\mu_{\mathrm{shell}} + 1) + \log_2 e$. -/
theorem tsum_negMulLog_dyadicShell_le {p : ℕ → ℝ} (hp0 : p 0 = 0) (hp_nonneg : ∀ k, 0 ≤ p k)
    (hp_sum : HasSum p 1) (hp_log_summable : Summable (fun k : ℕ ↦ (Nat.log 2 k : ℝ) * p k)) :
    let μ_shell := ∑' k : ℕ, (Nat.log 2 k : ℝ) * p k
    (∑' k : ℕ, Real.negMulLog (p k) / Real.log 2) ≤
      μ_shell + Real.logb 2 (μ_shell + 1) + Real.logb 2 (Real.exp 1) := by
  intro μ_shell; have hlog2_p : 0 < Real.log 2 := Real.log_pos one_lt_two
  let q : ℕ → ℝ := fun j ↦ ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), p k
  have hq_nn : ∀ j, 0 ≤ q j := fun j ↦ Finset.sum_nonneg fun k _ ↦ hp_nonneg k
  have hq_sum : HasSum q 1 := hasSum_dyadicShell hp0 hp_nonneg hp_sum
  have hq_m : HasSum (fun j : ℕ ↦ (j : ℝ) * q j) μ_shell := by
    have hsh : ∀ j : ℕ, (∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
        (Nat.log 2 k : ℝ) * p k) = (j : ℝ) * q j := fun j ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Ico] at hk
      rw [le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hk.2))
        (Nat.le_log_of_pow_le (by omega) hk.1)]
    simpa [hsh] using hasSum_dyadicShell (f := fun k ↦ (Nat.log 2 k : ℝ) * p k) (by simp [hp0])
      (fun k ↦ mul_nonneg (Nat.cast_nonneg _) (hp_nonneg k)) hp_log_summable.hasSum
  have hq_ent := summable_negMulLog_of_summable_mean hq_nn hq_sum hq_m.summable
  have hmul_eq : (fun j : ℕ ↦ q j * (j : ℝ) * Real.log 2) =
      fun j : ℕ ↦ ((j : ℝ) * q j) * Real.log 2 := funext fun j ↦ by ring
  have hmul_s := hmul_eq ▸ hq_m.summable.mul_right (Real.log 2)
  have hpnml_nn : ∀ k, 0 ≤ Real.negMulLog (p k) := fun k ↦
    Real.negMulLog_nonneg (hp_nonneg k) (le_hasSum hp_sum k fun n _ ↦ hp_nonneg n)
  let F : ℕ → ℝ := fun j ↦ ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), Real.negMulLog (p k)
  have hF_nn : ∀ j, 0 ≤ F j := fun j ↦ Finset.sum_nonneg fun k _ ↦ hpnml_nn k
  have hF_s : Summable F :=
    Summable.of_nonneg_of_le hF_nn (fun j ↦ sum_negMulLog_dyadicShell_le hp_nonneg j)
      (hq_ent.add hmul_s)
  have hp_ent : Summable (fun k ↦ Real.negMulLog (p k)) :=
    summable_of_sum_range_le hpnml_nn fun N ↦
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono Nat.lt_two_pow_self.le)
        fun k _ _ ↦ hpnml_nn k).trans <| by
        rw [← sum_dyadicShell_eq_sum_range (fun k ↦ Real.negMulLog (p k)) (by simp [hp0]) N]
        exact hF_s.sum_le_tsum (Finset.range N) fun j _ ↦ hF_nn j
  have hdiv : (∑' k : ℕ, Real.negMulLog (p k) / Real.log 2) ≤
      (∑' j : ℕ, Real.negMulLog (q j) / Real.log 2) + μ_shell := by
    rw [tsum_div_const, tsum_div_const, ← mul_div_cancel_right₀ μ_shell hlog2_p.ne', ← add_div]
    refine div_le_div_of_nonneg_right ?_ hlog2_p.le
    rw [(hasSum_dyadicShell (by simp [hp0]) hpnml_nn hp_ent.hasSum).tsum_eq.symm]
    exact (hF_s.tsum_le_tsum (fun j ↦ sum_negMulLog_dyadicShell_le hp_nonneg j)
      (hq_ent.add hmul_s)).trans_eq
      (by rw [hq_ent.tsum_add hmul_s, hmul_eq, tsum_mul_right, hq_m.tsum_eq])
  have hμ_nn : 0 ≤ μ_shell :=
    hq_m.tsum_eq ▸ tsum_nonneg fun j ↦ mul_nonneg (Nat.cast_nonneg j) (hq_nn j)
  have hq_bd := tsum_negMulLog_div_log_two_le_geomEntropyBits_mean hq_nn hq_sum hq_m.summable
  rw [hq_m.tsum_eq] at hq_bd
  linarith [geomEntropyBits_le_logb_add_logb_exp (by linarith : 1 ≤ μ_shell + 1)]
/-- **Genuine GRS expected log-index bound (Flamich–Theis)** directly from `grsState P r`:
$\sum_{k=1}^{m-1} (S_k - S_{k+1}) \ln k \le \int r(y) \ln r(y) \, dP(y) + e^{-1} + 1$. -/
theorem grs_finite_sum_log_le_klDiv {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {r : Ω → ℝ} (hr_nonneg : ∀ y, 0 ≤ r y)
    (hr_int : Integrable r P) (hr_one : ∫ y, r y ∂P = 1)
    (hrlog_int : Integrable (fun y ↦ r y * Real.log (r y)) P) (m : ℕ) :
    (∑ k ∈ Finset.Ico 1 m, (grsSurvival P r k - grsSurvival P r (k + 1)) * Real.log k) ≤
      (∫ y, r y * Real.log (r y) ∂P) + Real.exp (-1) + 1 := by
  set S := grsSurvival P r; set α := grsAcceptProb P r; set L := grsLevel P r
  let w : ℕ → Ω → ℝ := fun k y ↦ S k * α k y
  have hS_nn : ∀ k, 0 ≤ S k := grsSurvival_nonneg P r
  have hL_mono : Monotone L := grsLevel_mono P r
  have hanti : Antitone S := grsSurvival_antitone P hr_nonneg hr_int hr_one
  have hkS_le : ∀ k : ℕ, (k : ℝ) * S k ≤ L k := fun k ↦ by
    induction k with
    | zero => simp [L]
    | succ k ih =>
      have := hanti (Nat.le_succ k); rw [Nat.cast_succ]
      change ((k : ℝ) + 1) * S (k + 1) ≤ L k + S k; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hw_nn : ∀ k y, 0 ≤ w k y := fun k y ↦ mul_nonneg (hS_nn k) (grsAcceptProb_nonneg P r k y)
  have hint_w : ∀ k, Integrable (w k) P := fun k ↦ by
    change Integrable (fun y ↦ grsSurvival P r k * grsAcceptProb P r k y) P
    simp_rw [grsSurvival_mul_grsAcceptProb_eq_sub]
    exact (integrable_max_zero_sub P hr_int _).sub (integrable_max_zero_sub P hr_int _)
  have hge1 : ∀ k ∈ Finset.Ico 1 m, 1 ≤ L k := fun k hk ↦
    (show L 1 = 1 by change grsLevel P r 1 = 1; rw [grsLevel_succ]; simp) ▸
      hL_mono (Finset.mem_Ico.mp hk).1
  have hα0 : ∀ k y, r y ≤ L k → α k y = 0 := fun k y hle ↦ by
    change grsAcceptProb P r k y = 0
    rw [grsAcceptProb_apply, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle)
      (hS_nn k)), min_eq_right zero_le_one]
  have hpt : ∀ y : Ω, (∑ k ∈ Finset.Ico 1 m, w k y * Real.log k) ≤
      (r y * Real.log (r y) + Real.exp (-1)) +
        ∑ k ∈ Finset.Ico 1 m, w k y * (-Real.log (S k)) := fun y ↦ by
    have h1 : (∑ k ∈ Finset.Ico 1 m, w k y * Real.log k) ≤ (∑ k ∈ Finset.Ico 1 m, w k y) *
        Real.log (r y) + ∑ k ∈ Finset.Ico 1 m, w k y * (-Real.log (S k)) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun k hk ↦ ?_
      rcases eq_or_lt_of_le (hw_nn k y) with h0 | hpos
      · rw [← h0]; simp
      · have hS_p : 0 < S k := (hS_nn k).lt_of_ne' fun hS0 ↦ by
          dsimp [w] at hpos; rw [hS0, zero_mul] at hpos; exact hpos.false
        have hLt : L k < r y := lt_of_not_ge fun hle ↦ by
          have := pos_of_mul_pos_right hpos hS_p.le; linarith [hα0 k y hle]
        have hlog : Real.log k ≤ Real.log (r y) - Real.log (S k) := by
          rw [← Real.log_div (by linarith [hge1 k hk] : 0 < r y).ne' hS_p.ne']
          exact Real.log_le_log (Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hk).1; omega))
            ((le_div_iff₀ hS_p).mpr ((hkS_le k).trans hLt.le))
        linarith [mul_le_mul_of_nonneg_left hlog hpos.le]
    have h2 : (∑ k ∈ Finset.Ico 1 m, w k y) * Real.log (r y) ≤
        r y * Real.log (r y) + Real.exp (-1) := by
      rcases le_or_gt (r y) 1 with hr1 | hr1
      · rw [Finset.sum_eq_zero fun k hk ↦ by dsimp [w]; rw [hα0 k y (by linarith [hge1 k hk]),
          mul_zero], zero_mul]
        rcases eq_or_lt_of_le (hr_nonneg y) with h0 | hpos
        · simp [← h0, Real.exp_nonneg]
        · have := mul_log_div_le (Real.exp_pos (-1)) hpos; rw [Real.log_exp] at this; linarith
      · have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Ico 1 m)
          (t := Finset.range m) (f := fun k ↦ w k y)
          (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) (fun k _ _ ↦ hw_nn k y)
        rw [show (∑ k ∈ Finset.range m, w k y) = r y - max 0 (r y - L m) from
          sum_grsSurvival_mul_grsAcceptProb_eq P (hr_nonneg y) m] at hsub
        linarith [mul_le_mul_of_nonneg_right (show (∑ k ∈ Finset.Ico 1 m, w k y) ≤ r y by
          linarith [le_max_left 0 (r y - L m)]) (Real.log_pos hr1).le, Real.exp_pos (-1)]
    linarith
  have hR1 : Integrable (fun y ↦ r y * Real.log (r y) + Real.exp (-1)) P :=
    hrlog_int.add (integrable_const _)
  have hR2 : Integrable (fun y ↦ ∑ k ∈ Finset.Ico 1 m, w k y * (-Real.log (S k))) P :=
    integrable_finsetSum _ fun k _ ↦ (hint_w k).mul_const _
  have hmono : (∫ y, ∑ k ∈ Finset.Ico 1 m, w k y * Real.log k ∂P) ≤
      ∫ y, ((r y * Real.log (r y) + Real.exp (-1)) +
        ∑ k ∈ Finset.Ico 1 m, w k y * (-Real.log (S k))) ∂P :=
    integral_mono (integrable_finsetSum _ fun k _ ↦ (hint_w k).mul_const _) (hR1.add hR2) hpt
  rw [integral_finsetSum _ (fun k _ ↦ (hint_w k).mul_const _), integral_add hR1 hR2,
    integral_add hrlog_int (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_finsetSum _ (fun k _ ↦ (hint_w k).mul_const _)] at hmono
  simp_rw [integral_mul_const, show ∀ k, (∫ y, w k y ∂P) = S k - S (k + 1) from
    integral_grsSurvival_mul_grsAcceptProb_eq_sub P hr_nonneg hr_int hr_one] at hmono
  let Φ : ℕ → ℝ := fun k ↦ S k - S k * Real.log (S k)
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Ico 1 m) (t := Finset.range m)
    (f := fun k ↦ (S k - S (k + 1)) * (-Real.log (S k)))
    (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) (fun k _ _ ↦ mul_nonneg
      (sub_nonneg.mpr (hanti (Nat.le_succ k))) (neg_nonneg.mpr (Real.log_nonpos (hS_nn k)
        (grsSurvival_zero P r ▸ hanti (Nat.zero_le k)))))
  have h1 := Finset.sum_le_sum (s := Finset.range m) fun k _ ↦ show
      (S k - S (k + 1)) * (-Real.log (S k)) ≤ Φ k - Φ (k + 1) from by
    rcases eq_or_lt_of_le (hS_nn (k + 1)) with hb0 | hb_pos
    · dsimp [Φ]; rw [← hb0]; simp only [sub_zero, zero_mul, Real.log_zero]; linarith [hS_nn k]
    · have := mul_log_div_le (hb_pos.trans_le (hanti (Nat.le_succ k))) hb_pos
      dsimp [Φ]; nlinarith
  have h2 : (∑ k ∈ Finset.range m, (Φ k - Φ (k + 1))) = 1 - Φ m := by
    simpa [Φ, S] using Finset.sum_range_sub' Φ m
  have hΦm := Real.negMulLog_nonneg (hS_nn m) (grsSurvival_zero P r ▸ hanti (Nat.zero_le m))
  rw [Real.negMulLog_def] at hΦm; dsimp [Φ] at h2; linarith [hS_nn m]
/-- **GRS expected log-index bound via canonical `InformationTheory.klDiv`**: for $Q \ll P$,
$\sum_{k=1}^{m-1} (S_k - S_{k+1}) \ln k \le D_{\mathrm{KL}}(Q \Vert P) + e^{-1} + 1$. -/
theorem grs_finite_sum_log_le_toReal_klDiv {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    (hrlog_int : Integrable (fun y ↦ (Q.rnDeriv P y).toReal * Real.log (Q.rnDeriv P y).toReal) P)
    (m : ℕ) :
    let r := fun y ↦ (Q.rnDeriv P y).toReal
    (∑ k ∈ Finset.Ico 1 m, (grsSurvival P r k - grsSurvival P r (k + 1)) * Real.log k) ≤
      (InformationTheory.klDiv Q P).toReal + Real.exp (-1) + 1 := by
  intro r; have hr_int : Integrable r P := Measure.integrable_toReal_rnDeriv
  have hr_one : ∫ y, r y ∂P = 1 := by rw [Measure.integral_toReal_rnDeriv hQP, probReal_univ]
  have hkl : (InformationTheory.klDiv Q P).toReal = ∫ y, r y * Real.log (r y) ∂P := by
    rw [InformationTheory.toReal_klDiv_eq_integral_klFun hQP]
    simp_rw [InformationTheory.klFun_apply]
    change (∫ y, (r y * Real.log (r y) + 1) - r y ∂P) = _
    rw [integral_sub (show Integrable (fun y ↦ r y * Real.log (r y) + 1) P from
      hrlog_int.add (integrable_const 1)) hr_int, integral_add hrlog_int (integrable_const 1),
      integral_const, probReal_univ, one_smul, hr_one]; ring
  rw [hkl]
  exact grs_finite_sum_log_le_klDiv P (fun _ ↦ ENNReal.toReal_nonneg) hr_int hr_one hrlog_int m
/-- **1-indexed GRS dyadic-shell expected log bound**: for $Q \ll P$, the 1-indexed stopping-time
PMF $p_{\mathrm{stop}}(k) = S_{k-1} - S_k$ ($k \ge 1$) satisfies $\sum_k p_{\mathrm{stop}}(k) = 1$,
$\sum_k \lfloor \log_2 k \rfloor p_{\mathrm{stop}}(k) < \infty$, and
$\sum_k \lfloor \log_2 k \rfloor p_{\mathrm{stop}}(k) \le D_{\mathrm{KL}}(Q \Vert P) / \ln 2 +
(e^{-1} + 1) / \ln 2 + 1$. -/
theorem grs_stopping_dyadicShell_le_toReal_klDiv {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    (hrlog_int : Integrable (fun y ↦ (Q.rnDeriv P y).toReal * Real.log (Q.rnDeriv P y).toReal) P) :
    let r := fun y ↦ (Q.rnDeriv P y).toReal
    let p_stop : ℕ → ℝ := fun k ↦ if k = 0 then 0 else grsSurvival P r (k - 1) - grsSurvival P r k
    p_stop 0 = 0 ∧ (∀ k, 0 ≤ p_stop k) ∧ HasSum p_stop 1 ∧
      Summable (fun k : ℕ ↦ (Nat.log 2 k : ℝ) * p_stop k) ∧
      (∑' k : ℕ, (Nat.log 2 k : ℝ) * p_stop k) ≤
        (InformationTheory.klDiv Q P).toReal / Real.log 2 +
          (Real.exp (-1) + 1) / Real.log 2 + 1 := by
  intro r p_stop
  have hr_nn : ∀ y, 0 ≤ r y := fun _ ↦ ENNReal.toReal_nonneg
  have hr_int : Integrable r P := Measure.integrable_toReal_rnDeriv
  have hr_one : ∫ y, r y ∂P = 1 := by rw [Measure.integral_toReal_rnDeriv hQP, probReal_univ]
  have hanti : Antitone (grsSurvival P r) := grsSurvival_antitone P hr_nn hr_int hr_one
  have hp0 : p_stop 0 = 0 := rfl
  have hp_nn : ∀ k, 0 ≤ p_stop k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ j => exact sub_nonneg.mpr (hanti (Nat.le_succ j))
  have hp_sum : HasSum p_stop 1 := by
    have hshift : HasSum (fun k ↦ p_stop (k + 1)) 1 :=
      grs_stopping_prob_hasSum_one P hr_nn hr_int hr_one
    simpa [hp0] using (hasSum_nat_add_iff (f := p_stop) 1).mp hshift
  set C := (InformationTheory.klDiv Q P).toReal / Real.log 2 +
      (Real.exp (-1) + 1) / Real.log 2 + 1
  have hlog2_p : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC_nn : 0 ≤ C := by
    have hkl_nn : 0 ≤ (InformationTheory.klDiv Q P).toReal := ENNReal.toReal_nonneg
    have hexp_nn : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
    dsimp [C]; positivity
  have hterm_nn : ∀ k : ℕ, 0 ≤ (Nat.log 2 k : ℝ) * p_stop k := fun k ↦
    mul_nonneg (Nat.cast_nonneg _) (hp_nn k)
  have hlog_bd : ∀ j : ℕ, 1 ≤ j →
      (Nat.log 2 (j + 1) : ℝ) ≤ Real.log j / Real.log 2 + 1 := fun j hj ↦ by
    have hpow : (2 : ℝ) ^ Nat.log 2 (j + 1) ≤ 2 * (j : ℝ) := by
      have hnat : 2 ^ Nat.log 2 (j + 1) ≤ 2 * j :=
        (Nat.pow_log_le_self 2 (Nat.succ_ne_zero j)).trans (by omega)
      exact_mod_cast hnat
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_mul (by norm_num) (Nat.cast_pos.mpr hj).ne'] at hlog
    have hdiv := (le_div_iff₀ hlog2_p).mpr (show (Nat.log 2 (j + 1) : ℝ) * Real.log 2 ≤
      Real.log j + Real.log 2 by linarith)
    simpa [add_div, div_self hlog2_p.ne'] using hdiv
  have hrange : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, (Nat.log 2 k : ℝ) * p_stop k) ≤ C := fun n ↦ by
    cases n with
    | zero => simpa using hC_nn
    | succ m =>
      rw [Finset.sum_range_succ', hp0, mul_zero, add_zero]
      cases m with
      | zero => simpa using hC_nn
      | succ m' =>
        set m := m' + 1
        have hpeel : (∑ j ∈ Finset.range m, (Nat.log 2 (j + 1) : ℝ) * p_stop (j + 1)) =
            ∑ j ∈ Finset.Ico 1 m,
              (Nat.log 2 (j + 1) : ℝ) * (grsSurvival P r j - grsSurvival P r (j + 1)) := by
          rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m')]
          simp [p_stop, m]
        rw [hpeel]
        have hstep := Finset.sum_le_sum (s := Finset.Ico 1 m) fun j hj ↦ show
            (Nat.log 2 (j + 1) : ℝ) * (grsSurvival P r j - grsSurvival P r (j + 1)) ≤
              ((grsSurvival P r j - grsSurvival P r (j + 1)) * Real.log j) / Real.log 2 +
                (grsSurvival P r j - grsSurvival P r (j + 1)) from by
          have hdiff_nn : 0 ≤ grsSurvival P r j - grsSurvival P r (j + 1) :=
            sub_nonneg.mpr (hanti (Nat.le_succ j))
          have hm := mul_le_mul_of_nonneg_right (hlog_bd j (Finset.mem_Ico.mp hj).1) hdiff_nn
          linarith [show (Real.log j / Real.log 2 + 1) *
              (grsSurvival P r j - grsSurvival P r (j + 1)) =
              ((grsSurvival P r j - grsSurvival P r (j + 1)) * Real.log j) / Real.log 2 +
                (grsSurvival P r j - grsSurvival P r (j + 1)) by ring]
        rw [Finset.sum_add_distrib, ← Finset.sum_div] at hstep
        have hkl_sum := grs_finite_sum_log_le_toReal_klDiv P Q hQP hrlog_int m
        have hprob_sum : (∑ j ∈ Finset.Ico 1 m,
            (grsSurvival P r j - grsSurvival P r (j + 1))) ≤ 1 := by
          have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Ico 1 m)
            (t := Finset.range m) (f := fun j ↦ grsSurvival P r j - grsSurvival P r (j + 1))
            (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
            (fun j _ _ ↦ sub_nonneg.mpr (hanti (Nat.le_succ j)))
          have htel : (∑ j ∈ Finset.range m, (grsSurvival P r j - grsSurvival P r (j + 1))) =
              1 - grsSurvival P r m := by
            simpa using Finset.sum_range_sub' (grsSurvival P r) m
          linarith [grsSurvival_nonneg P r m]
        have hdiv_le : (∑ j ∈ Finset.Ico 1 m,
            (grsSurvival P r j - grsSurvival P r (j + 1)) * Real.log j) / Real.log 2 ≤
              (InformationTheory.klDiv Q P).toReal / Real.log 2 +
                (Real.exp (-1) + 1) / Real.log 2 := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by linarith) hlog2_p.le
        dsimp [C]; linarith
  exact ⟨hp0, hp_nn, hp_sum, summable_of_sum_range_le hterm_nn hrange,
    Real.tsum_le_of_sum_range_le hterm_nn hrange⟩
end GRSRateBounds
end Papers.arxiv_2604_06055
