module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wei Jiang, Zechao Li, Lijun Zhang,
"Revisiting Distributed Sign-Based Variance Reduction", arXiv:2609.18656 (v1),
https://arxiv.org/abs/2609.18656v1. Original paper copyright (c) 2026 Wei Jiang, Zechao Li, Lijun
Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2609_18656/README.md.
-/

public import Papers.arxiv_2609_18656.Setup
public import Papers.arxiv_2609_18656.MajorityVoting
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Concrete SSVR-MV Option 1 Path Measure and Gradient Floor (Proposition 1)

This module constructs the concrete finite-horizon Markov path space and probability measure of
SSVR-MV Option 1 (both with exact gradients and with the local STORM recursion of Eq. (10)) on
three-worker one-dimensional objectives and proves Proposition 1
(`\label{prop:majority-floor}`, Eq. (15) `\label{eq:majority-floor-main}`, `main_algorithm.tex`
lines 11–84 and Appendix A, `additional_results.tex` lines 31–132) of *Revisiting Distributed
Sign-Based Variance Reduction* (Wei Jiang, Zechao Li, Lijun Zhang, `arXiv:2609.18656v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_18656.SsvrMvPathSpace`, `ssvrMvStepVote`, `ssvrMvStepVote_eq_signOne`,
  `ssvrMvStepVote_eq_majority_sign`, `ssvrMvStepVote_eq_majority_sign_pos`, `ssvrMvPathS`,
  `ssvrMvOption1X`, `ssvrMvOption1Weight`, `ssvrMvOption1Measure`: finite-horizon three-worker
  SSVR-MV Option 1 sample path space `Fin K → Fin 3 → Bool`, majority vote steps (matching `signOne`
  from `Setup.lean` and strict/non-strict thresholds), iterate trace, and Markov path measure.
* `ssvrMvStormOption1V`, `ssvrMvStormOption1V_eq_exact`, `ssvrMvStormOption1Weight`,
  `ssvrMvStormOption1Weight_eq`, `ssvrMvStormOption1Measure`, `ssvrMvStormOption1Measure_eq`:
  path-wise local STORM estimator (`ssvrMvStormStep`, Eq. (10)), exact-oracle induction, and
  equality of the induced SSVR-MV Option 1 path measure with `ssvrMvOption1Measure`.
* `ssvrMvPathX`, `ssvrMvPathWeight`, `ssvrMvPathPMF`, `ssvrMvPathMeasure`,
  `integral_ssvrMvPathMeasure`, `integral_ssvrMvPathS_eq`, `integral_ssvrMvPathX_mul_S_eq`:
  instantiation on the Proposition 1 objectives (`majObjDeriv`, $R = 4$, $x_1 = 0$) and tower
  identities on `ssvrMvPathMeasure η K`.
* `integral_ssvrMvPathX_sq_le`, `abs_avg_majExpectedVote_le`, `ssvrMvUniformGradAbs`,
  `ssvrMvUniformGradAbs_eq`, `ssvrMvFloorLowerBound`,
  `finite_horizon_gradient_floor_uniformOutputExpectation`, `finite_horizon_gradient_floor`:
  iterate second-moment bound, average expected vote bound, and finite-horizon gradient floor
  expressed via `uniformOutputExpectation`.
* `tendsto_ssvrMvFloorLowerBound`, `tendsto_eta_mul_natCast_atTop_of_theta_inv_sqrt`,
  `ssvrMvConcreteFloorRun_liminf_ge`, `prop_majority_floor`: asymptotic lower limit
  $\liminf_{K \to \infty} \mathbb{E}|f'(x_\tau)| \ge 1/1542 > 0$ for $\eta = \Theta(K^{-1/2})$.

## Source correspondence

* `main_algorithm.tex`, Eq. (10) and
  Eq. (12): `ssvrMvStepVote`, `ssvrMvStepVote_eq_signOne`,
  `ssvrMvStepVote_eq_majority_sign`, `ssvrMvStepVote_eq_majority_sign_pos`, `ssvrMvOption1X`,
  `ssvrMvStormOption1V`, `ssvrMvStormOption1V_eq_exact`, `ssvrMvStormOption1Weight`,
  `ssvrMvStormOption1Weight_eq`, `ssvrMvStormOption1Measure`, `ssvrMvStormOption1Measure_eq`,
  `ssvrMvPathX`.
* `additional_results.tex`, Eq. (A.5), Eq. (A.6), and Eq. (A.7)
  (lines 123–127): `abs_ssvrMvPathX_le`, `integral_ssvrMvPathX_sq_eq_sum`,
  `integral_ssvrMvPathX_sq_le`, `avg_majExpectedVote_eq`, `abs_avg_majExpectedVote_le`,
  `finite_horizon_gradient_floor_uniformOutputExpectation`, `finite_horizon_gradient_floor`.
* `main_algorithm.tex`, Proposition 1
  (`\label{prop:majority-floor}`, Eq. (15) `\label{eq:majority-floor-main}`):
  `tendsto_ssvrMvFloorLowerBound`, `tendsto_eta_mul_natCast_atTop_of_theta_inv_sqrt`,
  `ssvrMvConcreteFloorRun_liminf_ge`, `prop_majority_floor`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_18656

open MeasureTheory Filter
open scoped BigOperators Topology ENNReal

/-! ### 1. Finite-Horizon SSVR-MV Option 1 Path Space and Markov Measure -/

/-- Finite-horizon sample path space of `K` three-worker randomized sign draws in SSVR-MV
Option 1: at each step `t : Fin K` and worker `j : Fin 3`, a Boolean draw encodes `±1`. -/
abbrev SsvrMvPathSpace (K : ℕ) : Type := Fin K → Fin 3 → Bool

/-- Deterministic three-worker majority vote `Sign((q_0 + q_1 + q_2) / 3)` via `majorityPoly3`. -/
def ssvrMvStepVote (q : Fin 3 → Bool) : ℝ :=
  majorityPoly3 (ssvrMvBoolSign (q 0)) (ssvrMvBoolSign (q 1)) (ssvrMvBoolSign (q 2))

theorem ssvrMvStepVote_def (q : Fin 3 → Bool) : ssvrMvStepVote q =
    majorityPoly3 (ssvrMvBoolSign (q 0)) (ssvrMvBoolSign (q 1)) (ssvrMvBoolSign (q 2)) := by rfl
@[simp, grind =] theorem ssvrMvStepVote_sq (q : Fin 3 → Bool) : (ssvrMvStepVote q) ^ 2 = 1 := by
  rw [ssvrMvStepVote_def]; exact majorityPoly3_ssvrMvBoolSign_sq (q 0) (q 1) (q 2)
@[simp, grind =] theorem abs_ssvrMvStepVote (q : Fin 3 → Bool) : |ssvrMvStepVote q| = 1 := by
  rw [ssvrMvStepVote_def]; exact abs_majorityPoly3_ssvrMvBoolSign (q 0) (q 1) (q 2)

/-- Agreement of `ssvrMvStepVote` with the server majority sign $\mathrm{Sign}(\frac13 \sum_j q_j)$
broadcast in SSVR-MV Option 1 (Eq. (12)). -/
theorem ssvrMvStepVote_eq_majority_sign (q : Fin 3 → Bool) :
    ssvrMvStepVote q =
      if 0 ≤ (3 : ℝ)⁻¹ * ∑ j : Fin 3, ssvrMvBoolSign (q j) then (1 : ℝ) else -1 := by
  rw [ssvrMvStepVote_def, Fin.sum_univ_three]
  have hcond :
      (0 ≤ (3 : ℝ)⁻¹ * (ssvrMvBoolSign (q 0) + ssvrMvBoolSign (q 1) + ssvrMvBoolSign (q 2))) ↔
        0 ≤ ssvrMvBoolSign (q 0) + ssvrMvBoolSign (q 1) + ssvrMvBoolSign (q 2) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  simp_rw [hcond]
  exact (majorityPoly3_eq_if_nonneg (ssvrMvBoolSign_eq_one_or_neg_one (q 0))
    (ssvrMvBoolSign_eq_one_or_neg_one (q 1)) (ssvrMvBoolSign_eq_one_or_neg_one (q 2))).symm

/-- Agreement of `ssvrMvStepVote` with `signOne` from `Setup.lean` (the scalar coordinate of
`signVec`) applied to the average worker sign $\frac13 \sum_{j=0}^2 q_j$ (Eq. (12)). -/
theorem ssvrMvStepVote_eq_signOne (q : Fin 3 → Bool) :
    ssvrMvStepVote q = signOne ((3 : ℝ)⁻¹ * ∑ j : Fin 3, ssvrMvBoolSign (q j)) := by
  rw [ssvrMvStepVote_eq_majority_sign, signOne_def]
  split_ifs <;> first | rfl | linarith

/-- Strict-threshold form of `ssvrMvStepVote`: because the sum of three $\pm 1$ signs is never
zero (`add_three_signs_ne_zero`), tie-breaking at `0` never arises for three workers. -/
theorem ssvrMvStepVote_eq_majority_sign_pos (q : Fin 3 → Bool) :
    ssvrMvStepVote q =
      if 0 < (3 : ℝ)⁻¹ * ∑ j : Fin 3, ssvrMvBoolSign (q j) then (1 : ℝ) else -1 := by
  rw [ssvrMvStepVote_def, Fin.sum_univ_three]
  have hcond :
      (0 < (3 : ℝ)⁻¹ * (ssvrMvBoolSign (q 0) + ssvrMvBoolSign (q 1) + ssvrMvBoolSign (q 2))) ↔
        0 < ssvrMvBoolSign (q 0) + ssvrMvBoolSign (q 1) + ssvrMvBoolSign (q 2) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  simp_rw [hcond]
  exact (majorityPoly3_eq_if_pos (ssvrMvBoolSign_eq_one_or_neg_one (q 0))
    (ssvrMvBoolSign_eq_one_or_neg_one (q 1)) (ssvrMvBoolSign_eq_one_or_neg_one (q 2))).symm

/-- Majority vote direction $s_t(\omega) \in \{-1, 1\}$ at step `t` along a horizon-`K` path. -/
def ssvrMvPathS (K t : ℕ) (ω : SsvrMvPathSpace K) : ℝ :=
  if ht : t < K then ssvrMvStepVote (ω ⟨t, ht⟩) else 1

theorem ssvrMvPathS_def (K t : ℕ) (ω : SsvrMvPathSpace K) :
    ssvrMvPathS K t ω = if ht : t < K then ssvrMvStepVote (ω ⟨t, ht⟩) else 1 := by rfl
@[simp, grind =] theorem ssvrMvPathS_sq (K t : ℕ) (ω : SsvrMvPathSpace K) :
    (ssvrMvPathS K t ω) ^ 2 = 1 := by
  rw [ssvrMvPathS_def]; split_ifs <;> simp
@[simp, grind =] theorem abs_ssvrMvPathS (K t : ℕ) (ω : SsvrMvPathSpace K) :
    |ssvrMvPathS K t ω| = 1 := by
  rw [ssvrMvPathS_def]; split_ifs <;> simp

/-- Iterate sequence $x_t(\omega)$ of SSVR-MV Option 1 initialized at `x₁` with step size `η`:
$x_0 = x_1$, $x_{t+1} = x_t - \eta s_t$. -/
def ssvrMvOption1X (x₁ η : ℝ) (K : ℕ) : ℕ → SsvrMvPathSpace K → ℝ
  | 0, _ => x₁
  | t + 1, ω => ssvrMvOption1X x₁ η K t ω - η * ssvrMvPathS K t ω

@[simp, grind =] theorem ssvrMvOption1X_zero (x₁ η : ℝ) (K : ℕ) (ω : SsvrMvPathSpace K) :
    ssvrMvOption1X x₁ η K 0 ω = x₁ := by rfl
@[simp, grind =] theorem ssvrMvOption1X_succ (x₁ η : ℝ) (K t : ℕ) (ω : SsvrMvPathSpace K) :
    ssvrMvOption1X x₁ η K (t + 1) ω = ssvrMvOption1X x₁ η K t ω - η * ssvrMvPathS K t ω := by rfl

/-- Single-step Markov transition probability of drawing sign triple `q : Fin 3 → Bool` at iterate
`x` under three-worker exact gradients `f'` and randomized-sign radius `R`. -/
def ssvrMvOption1StepProb (f' : Fin 3 → ℝ → ℝ) (R x : ℝ) (q : Fin 3 → Bool) : ℝ :=
  ∏ j : Fin 3, ssvrMvSignProb R (f' j x) (q j)

theorem ssvrMvOption1StepProb_def (f' : Fin 3 → ℝ → ℝ) (R x : ℝ) (q : Fin 3 → Bool) :
    ssvrMvOption1StepProb f' R x q = ∏ j : Fin 3, ssvrMvSignProb R (f' j x) (q j) := by rfl
theorem ssvrMvOption1StepProb_nonneg {f' : Fin 3 → ℝ → ℝ} {R x : ℝ} (hR : 0 < R)
    (hf' : ∀ j : Fin 3, |f' j x| ≤ R) (q : Fin 3 → Bool) :
    0 ≤ ssvrMvOption1StepProb f' R x q := by
  rw [ssvrMvOption1StepProb_def]
  exact Finset.prod_nonneg fun j _ ↦ ssvrMvSignProb_nonneg hR (hf' j) (q j)
@[simp, grind =] theorem sum_ssvrMvOption1StepProb (f' : Fin 3 → ℝ → ℝ) (R x : ℝ) :
    ∑ q : Fin 3 → Bool, ssvrMvOption1StepProb f' R x q = 1 := by
  simp_rw [ssvrMvOption1StepProb_def]
  rw [← Fintype.prod_sum (fun j b ↦ ssvrMvSignProb R (f' j x) b)]; simp

/-- Exact horizon-`K` Markov path weight of `ω : SsvrMvPathSpace K` for SSVR-MV Option 1 with
exact three-worker gradients `f'`, radius `R`, initialization `x₁`, and step size `η`. -/
def ssvrMvOption1Weight (f' : Fin 3 → ℝ → ℝ) (R x₁ η : ℝ) (K : ℕ)
    (ω : SsvrMvPathSpace K) : ℝ :=
  ∏ t : Fin K, ∏ j : Fin 3, ssvrMvSignProb R (f' j (ssvrMvOption1X x₁ η K t.1 ω)) (ω t j)

theorem ssvrMvOption1Weight_def (f' : Fin 3 → ℝ → ℝ) (R x₁ η : ℝ) (K : ℕ)
    (ω : SsvrMvPathSpace K) : ssvrMvOption1Weight f' R x₁ η K ω =
      ∏ t : Fin K, ∏ j : Fin 3, ssvrMvSignProb R (f' j (ssvrMvOption1X x₁ η K t.1 ω)) (ω t j) := by
  rfl
theorem ssvrMvOption1Weight_nonneg {f' : Fin 3 → ℝ → ℝ} {R x₁ η : ℝ} (hR : 0 < R)
    (hf' : ∀ j x, |f' j x| ≤ R) (K : ℕ) (ω : SsvrMvPathSpace K) :
    0 ≤ ssvrMvOption1Weight f' R x₁ η K ω := by
  rw [ssvrMvOption1Weight_def]
  exact Finset.prod_nonneg fun t _ ↦ Finset.prod_nonneg fun j _ ↦
    ssvrMvSignProb_nonneg hR (hf' j _) (ω t j)

private def splitPathEquiv (K : ℕ) :
    (SsvrMvPathSpace K × (Fin 3 → Bool)) ≃ SsvrMvPathSpace (K + 1) where
  toFun p := Fin.snoc p.1 p.2
  invFun ω := (Fin.init ω, ω (Fin.last K))
  left_inv p := by ext i j <;> simp [Fin.init_snoc, Fin.snoc_last]
  right_inv ω := Fin.snoc_init_self ω

private lemma ssvrMvPathS_snoc_of_lt {K t : ℕ} (ht : t < K)
    (ω₀ : SsvrMvPathSpace K) (q : Fin 3 → Bool) :
    ssvrMvPathS (K + 1) t (Fin.snoc ω₀ q) = ssvrMvPathS K t ω₀ := by
  simp only [ssvrMvPathS_def, ht, Nat.lt_succ_of_lt ht, ↓reduceDIte]
  rw [show (⟨t, Nat.lt_succ_of_lt ht⟩ : Fin (K + 1)) = (⟨t, ht⟩ : Fin K).castSucc from rfl,
    Fin.snoc_castSucc]

private lemma ssvrMvPathS_snoc_self (K : ℕ) (ω₀ : SsvrMvPathSpace K) (q : Fin 3 → Bool) :
    ssvrMvPathS (K + 1) K (Fin.snoc ω₀ q) = ssvrMvStepVote q := by
  simp only [ssvrMvPathS_def, Nat.lt_succ_self, ↓reduceDIte]
  rw [show (⟨K, Nat.lt_succ_self K⟩ : Fin (K + 1)) = Fin.last K from rfl, Fin.snoc_last]

private lemma ssvrMvOption1X_snoc_of_le (x₁ η : ℝ) {K t : ℕ} (ht : t ≤ K)
    (ω₀ : SsvrMvPathSpace K) (q : Fin 3 → Bool) :
    ssvrMvOption1X x₁ η (K + 1) t (Fin.snoc ω₀ q) = ssvrMvOption1X x₁ η K t ω₀ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hlt : t < K := Nat.lt_of_succ_le ht
    rw [ssvrMvOption1X_succ, ssvrMvOption1X_succ, ih (Nat.le_of_lt hlt),
      ssvrMvPathS_snoc_of_lt hlt]

private lemma ssvrMvOption1Weight_snoc (f' : Fin 3 → ℝ → ℝ) (R x₁ η : ℝ) (K : ℕ)
    (ω₀ : SsvrMvPathSpace K) (q : Fin 3 → Bool) :
    ssvrMvOption1Weight f' R x₁ η (K + 1) (Fin.snoc ω₀ q) =
      ssvrMvOption1Weight f' R x₁ η K ω₀ *
        ssvrMvOption1StepProb f' R (ssvrMvOption1X x₁ η K K ω₀) q := by
  rw [ssvrMvOption1Weight_def, ssvrMvOption1Weight_def, ssvrMvOption1StepProb_def,
    Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun t _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fin.val_castSucc, ssvrMvOption1X_snoc_of_le x₁ η (Nat.le_of_lt t.2), Fin.snoc_castSucc]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fin.val_last, ssvrMvOption1X_snoc_of_le x₁ η le_rfl, Fin.snoc_last]

@[simp, grind =] theorem sum_ssvrMvOption1Weight (f' : Fin 3 → ℝ → ℝ) (R x₁ η : ℝ) :
    ∀ K : ℕ, ∑ ω : SsvrMvPathSpace K, ssvrMvOption1Weight f' R x₁ η K ω = 1
  | 0 => by
    have h1 : ∀ ω : SsvrMvPathSpace 0, ssvrMvOption1Weight f' R x₁ η 0 ω = 1 := fun ω ↦ by
      simp [ssvrMvOption1Weight_def]
    simp [h1]
  | K + 1 => by
    rw [← Fintype.sum_equiv (splitPathEquiv K)
      (fun p ↦ ssvrMvOption1Weight f' R x₁ η (K + 1) (Fin.snoc p.1 p.2)) _ (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    simp_rw [ssvrMvOption1Weight_snoc, ← Finset.mul_sum, sum_ssvrMvOption1StepProb, mul_one]
    exact sum_ssvrMvOption1Weight f' R x₁ η K

/-- Finite-horizon path measure of SSVR-MV Option 1 for arbitrary three-worker gradients `f'`,
radius `R`, initialization `x₁`, step size `η`, and horizon `K`. -/
def ssvrMvOption1Measure (f' : Fin 3 → ℝ → ℝ) (R x₁ η : ℝ) (K : ℕ) :
    Measure (SsvrMvPathSpace K) :=
  Measure.sum fun ω : SsvrMvPathSpace K ↦
    ENNReal.ofReal (ssvrMvOption1Weight f' R x₁ η K ω) • Measure.dirac ω

theorem ssvrMvOption1Measure_def (f' : Fin 3 → ℝ → ℝ) (R x₁ η : ℝ) (K : ℕ) :
    ssvrMvOption1Measure f' R x₁ η K =
      Measure.sum fun ω : SsvrMvPathSpace K ↦
        ENNReal.ofReal (ssvrMvOption1Weight f' R x₁ η K ω) • Measure.dirac ω := by rfl

theorem ssvrMvOption1Measure_singleton (f' : Fin 3 → ℝ → ℝ) (R x₁ η : ℝ) (K : ℕ)
    (ω : SsvrMvPathSpace K) :
    ssvrMvOption1Measure f' R x₁ η K {ω} = ENNReal.ofReal (ssvrMvOption1Weight f' R x₁ η K ω) := by
  rw [ssvrMvOption1Measure_def, Measure.sum_apply _ (MeasurableSet.singleton ω), tsum_eq_single ω]
  · simp [Measure.dirac_apply' _ (MeasurableSet.singleton ω)]
  · intro ω' hne
    simp [Measure.dirac_apply' _ (MeasurableSet.singleton ω),
      Set.indicator_of_notMem (show ω' ∉ ({ω} : Set (SsvrMvPathSpace K)) from hne)]

/-- Whenever `0 < R` and `|f' j x| ≤ R` for all `j, x`, `ssvrMvOption1Measure` is a probability
measure on `SsvrMvPathSpace K`. -/
theorem isProbabilityMeasure_ssvrMvOption1Measure {f' : Fin 3 → ℝ → ℝ} {R x₁ η : ℝ} (hR : 0 < R)
    (hf' : ∀ j x, |f' j x| ≤ R) (K : ℕ) :
    IsProbabilityMeasure (ssvrMvOption1Measure f' R x₁ η K) := by
  constructor
  rw [ssvrMvOption1Measure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ ssvrMvOption1Weight_nonneg hR hf' K ω),
    sum_ssvrMvOption1Weight, ENNReal.ofReal_one]

/-- Path-wise local STORM variance-reduced estimator $v_t^j(\omega)$ (Eq. (10)) along an SSVR-MV
Option 1 trajectory under an exact local gradient
oracle `f'`: initialized at $v_0^j(\omega) = f_j'(x_1)$ and updated via
$v_{t+1}^j(\omega) = f_j'(x_{t+1}(\omega)) + (1 - \beta)(v_t^j(\omega) - f_j'(x_t(\omega)))$. -/
def ssvrMvStormOption1V (β : ℝ) (f' : Fin 3 → ℝ → ℝ) (x₁ η : ℝ) (K : ℕ) :
    ℕ → SsvrMvPathSpace K → Fin 3 → ℝ
  | 0 => fun _ j ↦ f' j x₁
  | t + 1 => fun ω j ↦
    ssvrMvStormStep β (f' j (ssvrMvOption1X x₁ η K (t + 1) ω))
      (ssvrMvStormOption1V β f' x₁ η K t ω j) (f' j (ssvrMvOption1X x₁ η K t ω))

@[simp, grind =] theorem ssvrMvStormOption1V_zero (β : ℝ) (f' : Fin 3 → ℝ → ℝ) (x₁ η : ℝ)
    (K : ℕ) (ω : SsvrMvPathSpace K) (j : Fin 3) :
    ssvrMvStormOption1V β f' x₁ η K 0 ω j = f' j x₁ := by rfl

@[simp, grind =] theorem ssvrMvStormOption1V_succ (β : ℝ) (f' : Fin 3 → ℝ → ℝ) (x₁ η : ℝ)
    (K t : ℕ) (ω : SsvrMvPathSpace K) (j : Fin 3) :
    ssvrMvStormOption1V β f' x₁ η K (t + 1) ω j =
      ssvrMvStormStep β (f' j (ssvrMvOption1X x₁ η K (t + 1) ω))
        (ssvrMvStormOption1V β f' x₁ η K t ω j) (f' j (ssvrMvOption1X x₁ η K t ω)) := by rfl

/-- Exact-oracle induction along every SSVR-MV Option 1 sample path: for every
$\beta \in \mathbb{R}$, $t \in \mathbb{N}$, path $\omega$, and worker $j$, the local STORM
estimator satisfies $v_t^j(\omega) = f_j'(x_t(\omega))$. -/
theorem ssvrMvStormOption1V_eq_exact (β : ℝ) (f' : Fin 3 → ℝ → ℝ) (x₁ η : ℝ) (K t : ℕ)
    (ω : SsvrMvPathSpace K) (j : Fin 3) :
    ssvrMvStormOption1V β f' x₁ η K t ω j = f' j (ssvrMvOption1X x₁ η K t ω) := by
  induction t with
  | zero => exact ssvrMvStormOption1V_zero β f' x₁ η K ω j
  | succ t ih => rw [ssvrMvStormOption1V_succ, ih, ssvrMvStormStep_self]

/-- Horizon-`K` SSVR-MV Option 1 path weight induced by the local STORM estimator
`ssvrMvStormOption1V` with parameter `β`. -/
def ssvrMvStormOption1Weight (β : ℝ) (f' : Fin 3 → ℝ → ℝ) (R x₁ η : ℝ) (K : ℕ)
    (ω : SsvrMvPathSpace K) : ℝ :=
  ∏ t : Fin K, ∏ j : Fin 3,
    ssvrMvSignProb R (ssvrMvStormOption1V β f' x₁ η K t.1 ω j) (ω t j)

theorem ssvrMvStormOption1Weight_def (β : ℝ) (f' : Fin 3 → ℝ → ℝ) (R x₁ η : ℝ) (K : ℕ)
    (ω : SsvrMvPathSpace K) : ssvrMvStormOption1Weight β f' R x₁ η K ω =
      ∏ t : Fin K, ∏ j : Fin 3,
        ssvrMvSignProb R (ssvrMvStormOption1V β f' x₁ η K t.1 ω j) (ω t j) := by rfl

theorem ssvrMvStormOption1Weight_eq (β : ℝ) (f' : Fin 3 → ℝ → ℝ) (R x₁ η : ℝ) (K : ℕ)
    (ω : SsvrMvPathSpace K) :
    ssvrMvStormOption1Weight β f' R x₁ η K ω = ssvrMvOption1Weight f' R x₁ η K ω := by
  rw [ssvrMvStormOption1Weight_def, ssvrMvOption1Weight_def]
  refine Finset.prod_congr rfl fun t _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [ssvrMvStormOption1V_eq_exact]

/-- Horizon-`K` SSVR-MV Option 1 path measure induced by the local STORM estimator
`ssvrMvStormOption1V` with parameter `β`. -/
def ssvrMvStormOption1Measure (β : ℝ) (f' : Fin 3 → ℝ → ℝ) (R x₁ η : ℝ) (K : ℕ) :
    Measure (SsvrMvPathSpace K) :=
  Measure.sum fun ω : SsvrMvPathSpace K ↦
    ENNReal.ofReal (ssvrMvStormOption1Weight β f' R x₁ η K ω) • Measure.dirac ω

theorem ssvrMvStormOption1Measure_def (β : ℝ) (f' : Fin 3 → ℝ → ℝ) (R x₁ η : ℝ) (K : ℕ) :
    ssvrMvStormOption1Measure β f' R x₁ η K =
      Measure.sum fun ω : SsvrMvPathSpace K ↦
        ENNReal.ofReal (ssvrMvStormOption1Weight β f' R x₁ η K ω) • Measure.dirac ω := by rfl

theorem ssvrMvStormOption1Measure_eq (β : ℝ) (f' : Fin 3 → ℝ → ℝ) (R x₁ η : ℝ) (K : ℕ) :
    ssvrMvStormOption1Measure β f' R x₁ η K = ssvrMvOption1Measure f' R x₁ η K := by
  rw [ssvrMvStormOption1Measure_def, ssvrMvOption1Measure_def]
  simp_rw [ssvrMvStormOption1Weight_eq]

theorem isProbabilityMeasure_ssvrMvStormOption1Measure (β : ℝ) {f' : Fin 3 → ℝ → ℝ}
    {R x₁ η : ℝ} (hR : 0 < R) (hf' : ∀ j x, |f' j x| ≤ R) (K : ℕ) :
    IsProbabilityMeasure (ssvrMvStormOption1Measure β f' R x₁ η K) := by
  rw [ssvrMvStormOption1Measure_eq]
  exact isProbabilityMeasure_ssvrMvOption1Measure hR hf' K

/-! ### 2. Concrete Proposition 1 Path Measure & Tower Expectation Identities -/

/-- Iterate $x_t(\omega)$ along a horizon-`K` SSVR-MV Option 1 path initialized at $x_1 = 0$. -/
def ssvrMvPathX (η : ℝ) (K t : ℕ) (ω : SsvrMvPathSpace K) : ℝ := ssvrMvOption1X 0 η K t ω

theorem ssvrMvPathX_def (η : ℝ) (K t : ℕ) (ω : SsvrMvPathSpace K) :
    ssvrMvPathX η K t ω = ssvrMvOption1X 0 η K t ω := by rfl
@[simp, grind =] theorem ssvrMvPathX_zero (η : ℝ) (K : ℕ) (ω : SsvrMvPathSpace K) :
    ssvrMvPathX η K 0 ω = 0 := by rfl
@[simp, grind =] theorem ssvrMvPathX_succ (η : ℝ) (K t : ℕ) (ω : SsvrMvPathSpace K) :
    ssvrMvPathX η K (t + 1) ω = ssvrMvPathX η K t ω - η * ssvrMvPathS K t ω := by rfl

/-- Sample-path bound $|x_t(\omega)| \le t |\eta|$ ensuring finiteness of all moments. -/
theorem abs_ssvrMvPathX_le (η : ℝ) (K t : ℕ) (ω : SsvrMvPathSpace K) :
    |ssvrMvPathX η K t ω| ≤ (t : ℝ) * |η| := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [ssvrMvPathX_succ, Nat.cast_succ]
    have hstep : |η * ssvrMvPathS K t ω| = |η| := by rw [abs_mul, abs_ssvrMvPathS, mul_one]
    linarith [abs_sub (ssvrMvPathX η K t ω) (η * ssvrMvPathS K t ω)]

/-- Exact Markov path weight on the concrete Proposition 1 objectives (`majObjDeriv`, $R = 4$,
$x_1 = 0$), explicitly invoking `ssvrMvSignProb 4 (majObjDeriv j (ssvrMvPathX η K t.1 ω))`. -/
def ssvrMvPathWeight (η : ℝ) (K : ℕ) (ω : SsvrMvPathSpace K) : ℝ :=
  ∏ t : Fin K, ∏ j : Fin 3, ssvrMvSignProb 4 (majObjDeriv j (ssvrMvPathX η K t.1 ω)) (ω t j)

theorem ssvrMvPathWeight_def (η : ℝ) (K : ℕ) (ω : SsvrMvPathSpace K) : ssvrMvPathWeight η K ω =
    ∏ t : Fin K, ∏ j : Fin 3, ssvrMvSignProb 4 (majObjDeriv j (ssvrMvPathX η K t.1 ω)) (ω t j) :=
  by rfl
theorem ssvrMvPathWeight_eq_option1 (η : ℝ) (K : ℕ) (ω : SsvrMvPathSpace K) :
    ssvrMvPathWeight η K ω = ssvrMvOption1Weight majObjDeriv 4 0 η K ω := by rfl
theorem ssvrMvPathWeight_nonneg (η : ℝ) (K : ℕ) (ω : SsvrMvPathSpace K) :
    0 ≤ ssvrMvPathWeight η K ω :=
  ssvrMvOption1Weight_nonneg (by norm_num) (fun j x ↦ (abs_majObjDeriv_le_one j x).trans
    (by norm_num)) K ω
@[simp, grind =] theorem sum_ssvrMvPathWeight (η : ℝ) (K : ℕ) :
    ∑ ω : SsvrMvPathSpace K, ssvrMvPathWeight η K ω = 1 :=
  sum_ssvrMvOption1Weight majObjDeriv 4 0 η K
theorem sum_ennreal_ssvrMvPathWeight (η : ℝ) (K : ℕ) :
    ∑ ω : SsvrMvPathSpace K, ENNReal.ofReal (ssvrMvPathWeight η K ω) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ ssvrMvPathWeight_nonneg η K ω),
    sum_ssvrMvPathWeight η K, ENNReal.ofReal_one]

/-- Exact probability mass function of a horizon-`K` sample path under SSVR-MV Option 1 on the
Proposition 1 counterexample objectives. -/
def ssvrMvPathPMF (η : ℝ) (K : ℕ) : PMF (SsvrMvPathSpace K) :=
  PMF.ofFintype (fun ω ↦ ENNReal.ofReal (ssvrMvPathWeight η K ω))
    (sum_ennreal_ssvrMvPathWeight η K)

/-- Probability measure on `SsvrMvPathSpace K` induced by `ssvrMvPathPMF η K`. -/
def ssvrMvPathMeasure (η : ℝ) (K : ℕ) : Measure (SsvrMvPathSpace K) :=
  (ssvrMvPathPMF η K).toMeasure

instance instIsProbabilityMeasureSsvrMvPathMeasure (η : ℝ) (K : ℕ) :
    IsProbabilityMeasure (ssvrMvPathMeasure η K) :=
  PMF.toMeasure.isProbabilityMeasure (ssvrMvPathPMF η K)

theorem ssvrMvPathMeasure_eq_option1 (η : ℝ) (K : ℕ) :
    ssvrMvPathMeasure η K = ssvrMvOption1Measure majObjDeriv 4 0 η K := by
  refine Measure.ext_of_singleton fun ω ↦ ?_
  rw [ssvrMvOption1Measure_singleton, ssvrMvPathMeasure,
    PMF.toMeasure_apply_singleton (ssvrMvPathPMF η K) ω (MeasurableSet.singleton ω),
    ssvrMvPathPMF, PMF.ofFintype_apply, ssvrMvPathWeight_eq_option1]

/-- Integration against `ssvrMvPathMeasure η K` equals the finite path-weighted sum. -/
theorem integral_ssvrMvPathMeasure (η : ℝ) (K : ℕ) (g : SsvrMvPathSpace K → ℝ) :
    ∫ ω, g ω ∂(ssvrMvPathMeasure η K) =
      ∑ ω : SsvrMvPathSpace K, ssvrMvPathWeight η K ω * g ω := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [smul_eq_mul, Measure.real, ssvrMvPathMeasure,
    PMF.toMeasure_apply_singleton (ssvrMvPathPMF η K) ω (MeasurableSet.singleton ω),
    ssvrMvPathPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (ssvrMvPathWeight_nonneg η K ω)]

private lemma sum_majStepProb_mul_vote (x : ℝ) :
    ∑ q : Fin 3 → Bool, ssvrMvOption1StepProb majObjDeriv 4 x q * ssvrMvStepVote q =
      majExpectedVote x := by
  simp_rw [ssvrMvOption1StepProb_def, ssvrMvStepVote_def]; exact majExpectedVote_eq_sum_fin3 x

private lemma sum_majStepProb_mul_const (a x c : ℝ) :
    (∑ q : Fin 3 → Bool, (a * ssvrMvOption1StepProb majObjDeriv 4 x q) * c) = a * c := by
  have h : (∑ q : Fin 3 → Bool, (a * ssvrMvOption1StepProb majObjDeriv 4 x q) * c) =
      (a * c) * ∑ q : Fin 3 → Bool, ssvrMvOption1StepProb majObjDeriv 4 x q := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h, sum_ssvrMvOption1StepProb, mul_one]

/-- Tower identity on `SsvrMvPathSpace K`: for any `φ : ℝ → ℝ` and `t < K`, the path-weighted
expectation of `φ(x_t) s_t` equals that of `φ(x_t) M(x_t)`. -/
theorem sum_ssvrMvPathWeight_mul_vote (η : ℝ) (φ : ℝ → ℝ) :
    ∀ (K : ℕ) {t : ℕ}, t < K →
      (∑ ω : SsvrMvPathSpace K,
        ssvrMvPathWeight η K ω * (φ (ssvrMvPathX η K t ω) * ssvrMvPathS K t ω)) =
      ∑ ω : SsvrMvPathSpace K,
        ssvrMvPathWeight η K ω * (φ (ssvrMvPathX η K t ω) * majExpectedVote (ssvrMvPathX η K t ω))
  | 0, _, ht => absurd ht (Nat.not_lt_zero _)
  | K + 1, t, ht => by
    rw [← Fintype.sum_equiv (splitPathEquiv K) (fun p ↦
      ssvrMvPathWeight η (K + 1) (Fin.snoc p.1 p.2) *
        (φ (ssvrMvPathX η (K + 1) t (Fin.snoc p.1 p.2)) *
          ssvrMvPathS (K + 1) t (Fin.snoc p.1 p.2))) _ (fun _ ↦ rfl)]
    rw [← Fintype.sum_equiv (splitPathEquiv K) (fun p ↦
      ssvrMvPathWeight η (K + 1) (Fin.snoc p.1 p.2) *
        (φ (ssvrMvPathX η (K + 1) t (Fin.snoc p.1 p.2)) *
          majExpectedVote (ssvrMvPathX η (K + 1) t (Fin.snoc p.1 p.2)))) _ (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [ssvrMvPathWeight_eq_option1, ssvrMvOption1Weight_snoc, ← ssvrMvPathWeight_eq_option1,
      ssvrMvPathX_def]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | hteq
    · simp_rw [ssvrMvOption1X_snoc_of_le 0 η (Nat.le_of_lt hlt), ssvrMvPathS_snoc_of_lt hlt,
        sum_majStepProb_mul_const]
      exact sum_ssvrMvPathWeight_mul_vote η φ K hlt
    · subst t
      simp_rw [ssvrMvOption1X_snoc_of_le 0 η le_rfl, ssvrMvPathS_snoc_self,
        sum_majStepProb_mul_const]
      refine Finset.sum_congr rfl fun ω₀ _ ↦ ?_
      rw [← ssvrMvPathX_def, ← mul_assoc, ← sum_majStepProb_mul_vote, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Tower identity $\mathbb{E}[s_t] = \mathbb{E}[M(x_t)]$ on `ssvrMvPathMeasure η K`. -/
theorem integral_ssvrMvPathS_eq (η : ℝ) {K t : ℕ} (ht : t < K) :
    ∫ ω, ssvrMvPathS K t ω ∂(ssvrMvPathMeasure η K) =
      ∫ ω, majExpectedVote (ssvrMvPathX η K t ω) ∂(ssvrMvPathMeasure η K) := by
  rw [integral_ssvrMvPathMeasure, integral_ssvrMvPathMeasure]
  simpa using sum_ssvrMvPathWeight_mul_vote η (fun _ ↦ 1) K ht

/-- Tower identity $\mathbb{E}[x_t s_t] = \mathbb{E}[x_t M(x_t)]$ on `ssvrMvPathMeasure η K`. -/
theorem integral_ssvrMvPathX_mul_S_eq (η : ℝ) {K t : ℕ} (ht : t < K) :
    ∫ ω, ssvrMvPathX η K t ω * ssvrMvPathS K t ω ∂(ssvrMvPathMeasure η K) =
      ∫ ω, ssvrMvPathX η K t ω * majExpectedVote (ssvrMvPathX η K t ω)
        ∂(ssvrMvPathMeasure η K) := by
  rw [integral_ssvrMvPathMeasure, integral_ssvrMvPathMeasure]
  exact sum_ssvrMvPathWeight_mul_vote η id K ht

/-! ### 3. Iterate Second-Moment Bound, Average Vote Bound & Finite-Horizon Floor -/

/-- One-step expected second-moment recursion
$\mathbb{E}[x_{t+1}^2] = \mathbb{E}[x_t^2] - 2\eta\mathbb{E}[x_t M(x_t)] + \eta^2$. -/
theorem integral_ssvrMvPathX_succ_sq (η : ℝ) {K t : ℕ} (ht : t < K) :
    ∫ ω, (ssvrMvPathX η K (t + 1) ω) ^ 2 ∂(ssvrMvPathMeasure η K) =
      (∫ ω, (ssvrMvPathX η K t ω) ^ 2 ∂(ssvrMvPathMeasure η K)) +
        (-2 * η * ∫ ω, ssvrMvPathX η K t ω * majExpectedVote (ssvrMvPathX η K t ω)
          ∂(ssvrMvPathMeasure η K) + η ^ 2) := by
  have hfun : (fun ω ↦ (ssvrMvPathX η K (t + 1) ω) ^ 2) =
      fun ω ↦ ((ssvrMvPathX η K t ω) ^ 2 -
        2 * η * (ssvrMvPathX η K t ω * ssvrMvPathS K t ω)) + η ^ 2 := by
    funext ω; rw [ssvrMvPathX_succ]
    have hsq := ssvrMvPathS_sq K t ω
    linear_combination η ^ 2 * hsq
  rw [hfun, integral_add Integrable.of_finite (integrable_const _),
    integral_sub Integrable.of_finite (Integrable.of_finite.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_ssvrMvPathX_mul_S_eq η ht]; ring

private lemma integral_ssvrMvPathX_sq_eq_sum_of_le (η : ℝ) {K m : ℕ} (hm : m ≤ K) :
    ∫ ω, (ssvrMvPathX η K m ω) ^ 2 ∂(ssvrMvPathMeasure η K) =
      ∑ t ∈ Finset.range m,
        (-2 * η * ∫ ω, ssvrMvPathX η K t ω * majExpectedVote (ssvrMvPathX η K t ω)
          ∂(ssvrMvPathMeasure η K) + η ^ 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm),
      integral_ssvrMvPathX_succ_sq η (Nat.lt_of_succ_le hm)]

/-- Telescoped second-moment identity
$\mathbb{E}[x_{K+1}^2] = \sum_{t=0}^{K-1} (-2\eta\mathbb{E}[x_t M(x_t)] + \eta^2)$. -/
theorem integral_ssvrMvPathX_sq_eq_sum (η : ℝ) (K : ℕ) :
    ∫ ω, (ssvrMvPathX η K K ω) ^ 2 ∂(ssvrMvPathMeasure η K) =
      ∑ t ∈ Finset.range K,
        (-2 * η * ∫ ω, ssvrMvPathX η K t ω * majExpectedVote (ssvrMvPathX η K t ω)
          ∂(ssvrMvPathMeasure η K) + η ^ 2) :=
  integral_ssvrMvPathX_sq_eq_sum_of_le η le_rfl

/-- Second-moment upper bound $\mathbb{E}[x_{K+1}^2] \le 2\eta K + \eta^2 K$ for $\eta \ge 0$. -/
theorem integral_ssvrMvPathX_sq_le {η : ℝ} (hη : 0 ≤ η) (K : ℕ) :
    ∫ ω, (ssvrMvPathX η K K ω) ^ 2 ∂(ssvrMvPathMeasure η K) ≤
      2 * η * (K : ℝ) + η ^ 2 * (K : ℝ) := by
  rw [integral_ssvrMvPathX_sq_eq_sum]
  calc
    ∑ t ∈ Finset.range K,
        (-2 * η * ∫ ω, ssvrMvPathX η K t ω * majExpectedVote (ssvrMvPathX η K t ω)
          ∂(ssvrMvPathMeasure η K) + η ^ 2)
      ≤ ∑ _t ∈ Finset.range K, (2 * η + η ^ 2) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have hvote : -1 ≤ ∫ ω, ssvrMvPathX η K t ω * majExpectedVote (ssvrMvPathX η K t ω)
            ∂(ssvrMvPathMeasure η K) := by
          simpa using integral_mono (μ := ssvrMvPathMeasure η K)
            (integrable_const (-1 : ℝ)) Integrable.of_finite
            (fun ω ↦ neg_one_le_mul_majExpectedVote (ssvrMvPathX η K t ω))
        nlinarith
    _ = 2 * η * (K : ℝ) + η ^ 2 * (K : ℝ) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem integral_ssvrMvPathX_succ (η : ℝ) {K t : ℕ} (ht : t < K) :
    ∫ ω, ssvrMvPathX η K (t + 1) ω ∂(ssvrMvPathMeasure η K) =
      (∫ ω, ssvrMvPathX η K t ω ∂(ssvrMvPathMeasure η K)) -
        η * ∫ ω, majExpectedVote (ssvrMvPathX η K t ω) ∂(ssvrMvPathMeasure η K) := by
  have hfun : ssvrMvPathX η K (t + 1) = fun ω ↦ ssvrMvPathX η K t ω - η * ssvrMvPathS K t ω :=
    funext fun ω ↦ ssvrMvPathX_succ η K t ω
  rw [hfun, integral_sub Integrable.of_finite (Integrable.of_finite.const_mul _),
    integral_const_mul, integral_ssvrMvPathS_eq η ht]

private lemma integral_ssvrMvPathX_eq_neg_eta_sum_of_le (η : ℝ) {K m : ℕ} (hm : m ≤ K) :
    ∫ ω, ssvrMvPathX η K m ω ∂(ssvrMvPathMeasure η K) =
      -η * ∑ t ∈ Finset.range m,
        ∫ ω, majExpectedVote (ssvrMvPathX η K t ω) ∂(ssvrMvPathMeasure η K) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, integral_ssvrMvPathX_succ η (Nat.lt_of_succ_le hm),
      ih (Nat.le_of_succ_le hm)]; ring

/-- Average expected vote identity
$\frac{1}{K}\sum_{t=0}^{K-1} \mathbb{E}[M(x_t)] = -\frac{\mathbb{E}[x_{K+1}]}{\eta K}$. -/
theorem avg_majExpectedVote_eq {η : ℝ} (hη : η ≠ 0) (K : ℕ) :
    (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K,
        ∫ ω, majExpectedVote (ssvrMvPathX η K t ω) ∂(ssvrMvPathMeasure η K) =
      -(∫ ω, ssvrMvPathX η K K ω ∂(ssvrMvPathMeasure η K)) / (η * (K : ℝ)) := by
  rw [integral_ssvrMvPathX_eq_neg_eta_sum_of_le η le_rfl]; field_simp [hη]

private lemma sq_integral_ssvrMvPathX_le (η : ℝ) (K t : ℕ) :
    (∫ ω, ssvrMvPathX η K t ω ∂(ssvrMvPathMeasure η K)) ^ 2 ≤
      ∫ ω, (ssvrMvPathX η K t ω) ^ 2 ∂(ssvrMvPathMeasure η K) := by
  set m := ∫ ω, ssvrMvPathX η K t ω ∂(ssvrMvPathMeasure η K)
  have hnonneg : 0 ≤ ∫ ω, (ssvrMvPathX η K t ω - m) ^ 2 ∂(ssvrMvPathMeasure η K) :=
    integral_nonneg fun ω ↦ sq_nonneg _
  have hexpand : (fun ω ↦ (ssvrMvPathX η K t ω - m) ^ 2) =
      fun ω ↦ ((ssvrMvPathX η K t ω) ^ 2 - 2 * m * ssvrMvPathX η K t ω) + m ^ 2 := by
    ext ω; ring
  rw [hexpand, integral_add Integrable.of_finite (integrable_const _),
    integral_sub Integrable.of_finite (Integrable.of_finite.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnonneg
  linarith

/-- Average expected vote bound:
$\left|\frac{1}{K}\sum_{t=0}^{K-1} \mathbb{E}[M(x_t)]\right| \le
\sqrt{\frac{2}{\eta K} + \frac{1}{K}}$. -/
theorem abs_avg_majExpectedVote_le {η : ℝ} (hη : 0 < η) {K : ℕ} (hK : 1 ≤ K) :
    |(K : ℝ)⁻¹ * ∑ t ∈ Finset.range K,
        ∫ ω, majExpectedVote (ssvrMvPathX η K t ω) ∂(ssvrMvPathMeasure η K)| ≤
      Real.sqrt (2 / (η * (K : ℝ)) + 1 / (K : ℝ)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hηK : 0 < η * (K : ℝ) := mul_pos hη hKpos
  have habs : |∫ ω, ssvrMvPathX η K K ω ∂(ssvrMvPathMeasure η K)| ≤
      Real.sqrt (∫ ω, (ssvrMvPathX η K K ω) ^ 2 ∂(ssvrMvPathMeasure η K)) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (sq_integral_ssvrMvPathX_le η K K)
  rw [avg_majExpectedVote_eq hη.ne' K, abs_div, abs_neg, abs_of_pos hηK]
  calc
    |∫ ω, ssvrMvPathX η K K ω ∂(ssvrMvPathMeasure η K)| / (η * (K : ℝ))
      ≤ Real.sqrt (∫ ω, (ssvrMvPathX η K K ω) ^ 2 ∂(ssvrMvPathMeasure η K)) / (η * (K : ℝ)) :=
        div_le_div_of_nonneg_right habs hηK.le
    _ ≤ Real.sqrt (2 * η * (K : ℝ) + η ^ 2 * (K : ℝ)) / (η * (K : ℝ)) :=
        div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (integral_ssvrMvPathX_sq_le hη.le K)) hηK.le
    _ = Real.sqrt ((2 * η * (K : ℝ) + η ^ 2 * (K : ℝ)) / (η * (K : ℝ)) ^ 2) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq hηK.le]
    _ = Real.sqrt (2 / (η * (K : ℝ)) + 1 / (K : ℝ)) := by congr 1; field_simp [hη.ne', hKpos.ne']

/-- Expected gradient magnitude $\mathbb{E}[|f'(x_\tau)|]$ at an independent uniform output index
$\tau \sim \mathrm{Unif}(\mathrm{Fin}\,K)$ (totalized to `0` at `K = 0`), defined directly via
`uniformOutputExpectation`. -/
def ssvrMvUniformGradAbs (η : ℝ) (K : ℕ) : ℝ :=
  if hK : K = 0 then 0
  else
    have : NeZero K := ⟨hK⟩
    uniformOutputExpectation K (ssvrMvPathMeasure η K)
      (fun t ω ↦ |majAvgDeriv (ssvrMvPathX η K t.1 ω)|)

theorem ssvrMvUniformGradAbs_eq (η : ℝ) (K : ℕ) [NeZero K] :
    ssvrMvUniformGradAbs η K =
      uniformOutputExpectation K (ssvrMvPathMeasure η K)
        (fun t ω ↦ |majAvgDeriv (ssvrMvPathX η K t.1 ω)|) := by
  simp [ssvrMvUniformGradAbs, NeZero.ne K]

theorem ssvrMvUniformGradAbs_eq_avg (η : ℝ) (K : ℕ) [NeZero K] :
    ssvrMvUniformGradAbs η K =
      (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K,
        ∫ ω, |majAvgDeriv (ssvrMvPathX η K t ω)| ∂(ssvrMvPathMeasure η K) := by
  rw [ssvrMvUniformGradAbs_eq,
    uniformOutputExpectation_eq_range_avg (F := fun t ω ↦ |majAvgDeriv (ssvrMvPathX η K t ω)|)
      (fun _ _ ↦ Integrable.of_finite)]

theorem ssvrMvUniformGradAbs_le_half (η : ℝ) (K : ℕ) : ssvrMvUniformGradAbs η K ≤ 1 / 2 := by
  by_cases hK : K = 0
  · subst hK; simp [ssvrMvUniformGradAbs]
  · have : NeZero K := ⟨hK⟩
    rw [ssvrMvUniformGradAbs_eq_avg]
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hK)
    have hsum : ∑ t ∈ Finset.range K,
          ∫ ω, |majAvgDeriv (ssvrMvPathX η K t ω)| ∂(ssvrMvPathMeasure η K) ≤
        ∑ _t ∈ Finset.range K, (1 / 2 : ℝ) := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      simpa [integral_const] using integral_mono (μ := ssvrMvPathMeasure η K)
        Integrable.of_finite (integrable_const (1 / 2 : ℝ))
        (fun ω ↦ abs_majAvgDeriv_le_half (ssvrMvPathX η K t ω))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    rw [inv_mul_le_iff₀ hKpos]; linarith

/-- Finite-horizon gradient floor lower bound
$\frac{2048}{771}\left[\frac{1}{4096} - \sqrt{\frac{2}{\eta K} + \frac{1}{K}}\right]$. -/
def ssvrMvFloorLowerBound (η : ℝ) (K : ℕ) : ℝ :=
  (2048 / 771 : ℝ) * (1 / 4096 - Real.sqrt (2 / (η * (K : ℝ)) + 1 / (K : ℝ)))

theorem ssvrMvFloorLowerBound_def (η : ℝ) (K : ℕ) :
    ssvrMvFloorLowerBound η K =
      (2048 / 771 : ℝ) * (1 / 4096 - Real.sqrt (2 / (η * (K : ℝ)) + 1 / (K : ℝ))) := by rfl

theorem abs_bias_sub_avg_majExpectedVote_le (η : ℝ) (K : ℕ) [NeZero K] :
    |1 / 4096 - (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K,
        ∫ ω, majExpectedVote (ssvrMvPathX η K t ω) ∂(ssvrMvPathMeasure η K)| ≤
      (771 / 2048 : ℝ) * ssvrMvUniformGradAbs η K := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne K))
  have hKinv : 0 ≤ (K : ℝ)⁻¹ := inv_nonneg.mpr hKpos.le
  have hconst_sum : (K : ℝ)⁻¹ * ∑ _t ∈ Finset.range K, (1 / 4096 : ℝ) = 1 / 4096 := by
    simp [hKpos.ne']
  have hdiff :
      1 / 4096 - (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K,
          ∫ ω, majExpectedVote (ssvrMvPathX η K t ω) ∂(ssvrMvPathMeasure η K) =
        (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K,
          ∫ ω, (1 / 4096 - majExpectedVote (ssvrMvPathX η K t ω)) ∂(ssvrMvPathMeasure η K) := by
    conv_lhs => rw [← hconst_sum]
    rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [integral_sub (integrable_const (1 / 4096 : ℝ)) Integrable.of_finite,
      integral_const, probReal_univ, one_smul]
  rw [hdiff, abs_mul, abs_of_nonneg hKinv]
  calc
    (K : ℝ)⁻¹ * |∑ t ∈ Finset.range K,
        ∫ ω, (1 / 4096 - majExpectedVote (ssvrMvPathX η K t ω)) ∂(ssvrMvPathMeasure η K)|
      ≤ (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K,
          |∫ ω, (1 / 4096 - majExpectedVote (ssvrMvPathX η K t ω)) ∂(ssvrMvPathMeasure η K)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hKinv
    _ ≤ (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K,
          ∫ ω, |1 / 4096 - majExpectedVote (ssvrMvPathX η K t ω)| ∂(ssvrMvPathMeasure η K) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ abs_integral_le_integral_abs) hKinv
    _ ≤ (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K,
          ∫ ω, (771 / 2048 : ℝ) * |majAvgDeriv (ssvrMvPathX η K t ω)| ∂(ssvrMvPathMeasure η K) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦
          integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦
            abs_zero_sub_majExpectedVote_le _) hKinv
    _ = (771 / 2048 : ℝ) * ssvrMvUniformGradAbs η K := by
        simp_rw [integral_const_mul, ← Finset.mul_sum, ssvrMvUniformGradAbs_eq_avg]; ring

/-- Finite-horizon gradient floor expressed directly via `uniformOutputExpectation` (Eq. (A.7),
`additional_results.tex` lines 123–127): $\mathbb{E}[|f'(x_\tau)|] \ge
\frac{2048}{771}\left[\frac{1}{4096} - \sqrt{\frac{2}{\eta K} + \frac{1}{K}}\right]$. -/
theorem finite_horizon_gradient_floor_uniformOutputExpectation {η : ℝ} (hη : 0 < η)
    (K : ℕ) [NeZero K] :
    ssvrMvFloorLowerBound η K ≤
      uniformOutputExpectation K (ssvrMvPathMeasure η K)
        (fun t ω ↦ |majAvgDeriv (ssvrMvPathX η K t.1 ω)|) := by
  rw [← ssvrMvUniformGradAbs_eq, ssvrMvFloorLowerBound_def]
  have hK : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (NeZero.ne K)
  set avg := (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K,
    ∫ ω, majExpectedVote (ssvrMvPathX η K t ω) ∂(ssvrMvPathMeasure η K)
  have htri : (1 / 4096 : ℝ) ≤ |avg| + |1 / 4096 - avg| := by
    linarith [le_abs_self avg, le_abs_self (1 / 4096 - avg)]
  linarith [abs_avg_majExpectedVote_le hη hK, abs_bias_sub_avg_majExpectedVote_le η K]

theorem finite_horizon_gradient_floor {η : ℝ} (hη : 0 < η) {K : ℕ} (hK : 1 ≤ K) :
    ssvrMvFloorLowerBound η K ≤ ssvrMvUniformGradAbs η K := by
  have : NeZero K := ⟨by omega⟩
  rw [ssvrMvUniformGradAbs_eq]
  exact finite_horizon_gradient_floor_uniformOutputExpectation hη K

/-! ### 4. Asymptotic Limit and Proposition 1 -/

/-- Convergence of `ssvrMvFloorLowerBound (η K) K` to $1 / 1542$ whenever $\eta_K K \to \infty$. -/
theorem tendsto_ssvrMvFloorLowerBound {η : ℕ → ℝ}
    (hηK : Tendsto (fun K : ℕ ↦ η K * (K : ℝ)) atTop atTop) :
    Tendsto (fun K : ℕ ↦ ssvrMvFloorLowerBound (η K) K) atTop (𝓝 (1 / 1542 : ℝ)) := by
  have hsum : Tendsto (fun K : ℕ ↦ 2 / (η K * (K : ℝ)) + 1 / (K : ℝ)) atTop (𝓝 0) := by
    simpa only [add_zero] using (tendsto_const_nhds.div_atTop hηK).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hsqrt : Tendsto (fun K : ℕ ↦ Real.sqrt (2 / (η K * (K : ℝ)) + 1 / (K : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsum
  have hmain := (tendsto_const_nhds (x := (2048 / 771 : ℝ))).mul
    ((tendsto_const_nhds (x := (1 / 4096 : ℝ))).sub hsqrt)
  have hnum : (2048 / 771 : ℝ) * (1 / 4096 - 0) = 1 / 1542 := by norm_num
  rw [hnum] at hmain; simpa only [ssvrMvFloorLowerBound_def] using hmain

/-- Any step-size schedule satisfying $\eta_K \ge c_1 K^{-1/2}$ eventually with $c_1 > 0$ has
$\eta_K > 0$ eventually and $\eta_K K \to \infty$. -/
theorem tendsto_eta_mul_natCast_atTop_of_theta_inv_sqrt {η : ℕ → ℝ} {c₁ : ℝ}
    (hc₁ : 0 < c₁) (hlow : ∀ᶠ K : ℕ in atTop, c₁ * (K : ℝ) ^ (-1 / 2 : ℝ) ≤ η K) :
    (∀ᶠ K : ℕ in atTop, 0 < η K) ∧ Tendsto (fun K : ℕ ↦ η K * (K : ℝ)) atTop atTop := by
  have hK1 : ∀ᶠ K : ℕ in atTop, 1 ≤ K := eventually_ge_atTop 1
  have hpos : ∀ᶠ K : ℕ in atTop, 0 < η K := by
    filter_upwards [hlow, hK1] with K hK hKge1
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKge1
    linarith [mul_pos hc₁ (Real.rpow_pos_of_pos hKpos (-1 / 2 : ℝ))]
  refine ⟨hpos, tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop hc₁
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop))⟩
  filter_upwards [hlow, hK1] with K hK hKge1
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKge1
  calc
    c₁ * (K : ℝ) ^ (1 / 2 : ℝ)
      = c₁ * ((K : ℝ) ^ (-1 / 2 : ℝ) * (K : ℝ) ^ (1 : ℝ)) := by
        rw [← Real.rpow_add hKpos]; norm_num
    _ = (c₁ * (K : ℝ) ^ (-1 / 2 : ℝ)) * (K : ℝ) := by rw [Real.rpow_one]; ring
    _ ≤ η K * (K : ℝ) := mul_le_mul_of_nonneg_right hK hKpos.le

theorem eventually_one_div_1542_sub_le_ssvrMvUniformGradAbs {η : ℕ → ℝ}
    (hη_pos : ∀ᶠ K : ℕ in atTop, 0 < η K)
    (hηK : Tendsto (fun K : ℕ ↦ η K * (K : ℝ)) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, (1 / 1542 : ℝ) - ε ≤ ssvrMvUniformGradAbs (η K) K := by
  have hnhds : ∀ᶠ K : ℕ in atTop, (1 / 1542 : ℝ) - ε < ssvrMvFloorLowerBound (η K) K :=
    (tendsto_ssvrMvFloorLowerBound hηK).eventually (eventually_gt_nhds (by linarith))
  filter_upwards [hnhds, hη_pos, eventually_ge_atTop 1] with K hlow hη hK
  exact le_trans hlow.le (finite_horizon_gradient_floor hη hK)

theorem one_div_1542_le_liminf_ssvrMvUniformGradAbs {η : ℕ → ℝ}
    (hη_pos : ∀ᶠ K : ℕ in atTop, 0 < η K)
    (hηK : Tendsto (fun K : ℕ ↦ η K * (K : ℝ)) atTop atTop) :
    (1 / 1542 : ℝ) ≤ liminf (fun K : ℕ ↦ ssvrMvUniformGradAbs (η K) K) atTop := by
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun K : ℕ ↦ ssvrMvUniformGradAbs (η K) K) :=
    isCoboundedUnder_ge_of_le atTop (fun K ↦ ssvrMvUniformGradAbs_le_half (η K) K)
  by_contra hlt
  push Not at hlt
  set L := liminf (fun K : ℕ ↦ ssvrMvUniformGradAbs (η K) K) atTop
  have hle : (1 / 1542 : ℝ) - ((1 / 1542 : ℝ) - L) / 2 ≤ L :=
    le_liminf_of_le hcobdd
      (eventually_one_div_1542_sub_le_ssvrMvUniformGradAbs hη_pos hηK (by linarith))
  linarith

/-- Concrete SSVR-MV Option 1 gradient floor under $\eta_K = \Theta(K^{-1/2})$:
$\liminf_{K \to \infty} \mathbb{E}[|f'(x_\tau)|] \ge \frac{1}{1542} > 0$. -/
theorem ssvrMvConcreteFloorRun_liminf_ge {η : ℕ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hθ : ∀ᶠ K : ℕ in atTop,
      c₁ * (K : ℝ) ^ (-1 / 2 : ℝ) ≤ η K ∧ η K ≤ c₂ * (K : ℝ) ^ (-1 / 2 : ℝ)) :
    (1 / 1542 : ℝ) ≤ liminf (fun K : ℕ ↦ ssvrMvUniformGradAbs (η K) K) atTop ∧
      (0 : ℝ) < 1 / 1542 := by
  obtain ⟨hη_pos, hηK⟩ :=
    tendsto_eta_mul_natCast_atTop_of_theta_inv_sqrt hc₁ (hθ.mono fun _ h ↦ h.1)
  exact ⟨one_div_1542_le_liminf_ssvrMvUniformGradAbs hη_pos hηK, by norm_num⟩

/-- Unified existential gradient floor for SSVR-MV Option 1 (Proposition 1, Eq. (15)
`\label{eq:majority-floor-main}`): there exist three
lower-bounded $1/2$-smooth one-dimensional local objectives with gradients bounded by $G = 1$, whose
average attains its global minimum at $x_1 = 0$, such that for every $\beta \in (0, 1]$ the
exact-gradient local STORM estimator equals the exact local gradient along every path (so
`ssvrMvStormOption1Measure` equals `ssvrMvOption1Measure`), and for every step-size schedule
$\eta = \Theta(K^{-1/2})$ the concrete SSVR-MV Option 1 run ($R = 4$, initialized at $x_1$) with
independent uniform output $\tau$ satisfies
$\liminf_{K \to \infty} \mathbb{E}|f'(x_\tau)| \ge \frac{1}{1542} > 0$ under both
`ssvrMvStormOption1Measure` and `ssvrMvOption1Measure`. -/
theorem prop_majority_floor :
    ∃ (f f' : Fin 3 → ℝ → ℝ) (fAvg fAvg' : ℝ → ℝ) (x₁ B : ℝ),
      (∀ j x, B ≤ f j x) ∧
      (∀ j x, HasDerivAt (f j) (f' j x) x) ∧
      (∀ j x, |f' j x| ≤ 1) ∧
      (∀ j x y, |f' j x - f' j y| ≤ (1 / 2 : ℝ) * |x - y|) ∧
      (∀ x, fAvg x = (3 : ℝ)⁻¹ * ∑ j : Fin 3, f j x) ∧
      (∀ x, HasDerivAt fAvg (fAvg' x) x) ∧
      IsMinOn fAvg Set.univ x₁ ∧
      (∀ β ∈ Set.Ioc (0 : ℝ) 1,
        (∀ (j : Fin 3) (x : ℕ → ℝ) (t : ℕ),
          ssvrMvStormTrace β (f' j (x 0))
            (fun s ↦ f' j (x (s + 1))) (fun s ↦ f' j (x s)) t = f' j (x t)) ∧
        (∀ (η : ℝ) (K t : ℕ) (ω : SsvrMvPathSpace K) (j : Fin 3),
          ssvrMvStormOption1V β f' x₁ η K t ω j = f' j (ssvrMvOption1X x₁ η K t ω)) ∧
        (∀ (η : ℝ) (K : ℕ),
          ssvrMvStormOption1Measure β f' 4 x₁ η K = ssvrMvOption1Measure f' 4 x₁ η K)) ∧
      (∀ (η : ℕ → ℝ),
        (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ᶠ K : ℕ in atTop,
          c₁ * (K : ℝ) ^ (-1 / 2 : ℝ) ≤ η K ∧ η K ≤ c₂ * (K : ℝ) ^ (-1 / 2 : ℝ)) →
        (∀ β ∈ Set.Ioc (0 : ℝ) 1,
          (1 / 1542 : ℝ) ≤ liminf (fun K : ℕ ↦
            if hK : K = 0 then 0
            else
              have : NeZero K := ⟨hK⟩
              uniformOutputExpectation K (ssvrMvStormOption1Measure β f' 4 x₁ (η K) K)
                (fun t ω ↦ |fAvg' (ssvrMvOption1X x₁ (η K) K t.1 ω)|)) atTop) ∧
        (1 / 1542 : ℝ) ≤ liminf (fun K : ℕ ↦
          if hK : K = 0 then 0
          else
            have : NeZero K := ⟨hK⟩
            uniformOutputExpectation K (ssvrMvOption1Measure f' 4 x₁ (η K) K)
              (fun t ω ↦ |fAvg' (ssvrMvOption1X x₁ (η K) K t.1 ω)|)) atTop ∧
        (0 : ℝ) < 1 / 1542) := by
  refine ⟨majObj, majObjDeriv, majAvgObj, majAvgDeriv, 0, -(Real.log 2 / 2),
    neg_log_two_div_two_le_majObj, hasDerivAt_majObj, abs_majObjDeriv_le_one,
    abs_majObjDeriv_sub_le, fun x ↦ (majAvgObj_eq_fin3_avg x).symm, hasDerivAt_majAvgObj,
    isMinOn_majAvgObj_zero, fun β _ ↦
      ⟨fun j x t ↦ ssvrMvStormTrace_eq_exact β (majObjDeriv j) x t,
        fun η K t ω j ↦ ssvrMvStormOption1V_eq_exact β majObjDeriv 0 η K t ω j,
        fun η K ↦ ssvrMvStormOption1Measure_eq β majObjDeriv 4 0 η K⟩, ?_⟩
  rintro η ⟨c₁, c₂, hc₁, hθ⟩
  have heqStorm : ∀ β : ℝ, (fun K : ℕ ↦
      if hK : K = 0 then 0
      else
        have : NeZero K := ⟨hK⟩
        uniformOutputExpectation K (ssvrMvStormOption1Measure β majObjDeriv 4 0 (η K) K)
          (fun t ω ↦ |majAvgDeriv (ssvrMvOption1X 0 (η K) K t.1 ω)|)) =
      fun K : ℕ ↦ ssvrMvUniformGradAbs (η K) K := by
    intro β
    funext K
    by_cases hK : K = 0
    · simp [hK, ssvrMvUniformGradAbs]
    · have : NeZero K := ⟨hK⟩
      simp only [hK, ↓reduceDIte, ssvrMvUniformGradAbs_eq, ssvrMvStormOption1Measure_eq,
        ssvrMvPathMeasure_eq_option1]
      rfl
  have heq : (fun K : ℕ ↦
      if hK : K = 0 then 0
      else
        have : NeZero K := ⟨hK⟩
        uniformOutputExpectation K (ssvrMvOption1Measure majObjDeriv 4 0 (η K) K)
          (fun t ω ↦ |majAvgDeriv (ssvrMvOption1X 0 (η K) K t.1 ω)|)) =
      fun K : ℕ ↦ ssvrMvUniformGradAbs (η K) K := by
    funext K
    by_cases hK : K = 0
    · simp [hK, ssvrMvUniformGradAbs]
    · have : NeZero K := ⟨hK⟩
      simp only [hK, ↓reduceDIte, ssvrMvUniformGradAbs_eq, ssvrMvPathMeasure_eq_option1]
      rfl
  have hfloor := ssvrMvConcreteFloorRun_liminf_ge hc₁ hθ
  refine ⟨fun β _ ↦ ?_, ?_, hfloor.2⟩
  · rw [heqStorm β]
    exact hfloor.1
  · rw [heq]
    exact hfloor.1

end Papers.arxiv_2609_18656

end
