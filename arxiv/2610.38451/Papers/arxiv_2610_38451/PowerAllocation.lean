module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinya Shen, Zheng Chu, David Chieng, Chiew
   Foong Kwong, Qihao Peng, Pei Xiao, Theodoros Tsiftsis, Jianyue Zhu, "Rydberg Atomic Quantum
   Receiver Empowered Hybrid Non-orthogonal Multiple Access", arXiv:2610.38451 (v1),
   https://arxiv.org/abs/2610.38451. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Papers.arxiv_2610_38451.SystemModel

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Middle-Layer Power Allocation for Hybrid NOMA

Formalizes the middle-layer convex power-allocation optimization given phase-calibrated effective
channel gains $G_{1,1}, G_{1,2}, G_{2,2}$: strict convexity of the logarithmic rate constraint
via positive second derivatives, non-convexity of the coupled two-user rate constraint, exact
reduction to optimal User-2 power $P_{2,2}^*$, strict convexity and KKT optimality of the reduced
User-1 problem, the full three-regime clamped global optimum across all nonnegative allocations,
boundary counterexamples to the unclamped KKT formulas, and strict Hybrid NOMA power dominance
over the orthogonal multiple access (TDMA) baseline.

## Main declarations

- `Papers.«arxiv-2610.38451».negLogRate`, `fC2`, `fC1`: logarithmic rate constraint functions.
- `Papers.«arxiv-2610.38451».strictConvexOn_negLogRate`, `strictConvexOn_fC2`: strict convexity via
  `strictConvexOn_of_deriv2_pos`.
- `Papers.«arxiv-2610.38451».not_convexOn_fC1`: non-convexity of the coupled constraint.
- `Papers.«arxiv-2610.38451».optP22`, `exists_optP22_le_totalPower_of_isPowerFeasible`: optimal
  User-2 power and feasible problem reduction.
- `Papers.«arxiv-2610.38451».fC1Reduced`, `strictConvexOn_fC1Reduced`: reduced User-1 constraint
  and its strict convexity on $[0, \infty)^2$.
- `Papers.«arxiv-2610.38451».lagrangianU1`, `optLambda`, `optP11Unclamped`, `optP12Unclamped`,
  `kkt_optUnclamped`: Lagrangian stationarity, multiplier, and closed-form solution.
- `Papers.«arxiv-2610.38451».optP11Clamped`, `optP12Clamped`, `optHybridTotalPower`,
  `optClamped_global_optimal`: complete three-regime global optimality and uniqueness.
- `Papers.«arxiv-2610.38451».counterexample_optP12Unclamped_neg`,
  `counterexample_optP11Unclamped_neg`: explicit infeasibility witnesses for unclamped formulas.
- `Papers.«arxiv-2610.38451».optHybridTotalPower_le_omaTotalPower`,
  `optHybridTotalPower_lt_omaTotalPower`, `exists_nontrivial_hybrid_noma_power_savings`:
  Hybrid NOMA vs. OMA total-power dominance and nontrivial numerical witness.

## Source correspondence

- `Paper_draft.tex`, Section III-B
  (`\label{subsec:Power Allocation}`, `\label{eq:outer_opt_problem}`, `\label{eq:f_{C2}}`,
  `\label{eq:convexity_proof}`, `\label{eq:f_{C1}}`, `\label{eq:p22_opt}`,
  `\label{eq:stationarity_condition}`, `\label{eq:lambda}`, `\label{eq:power_closed_form}`),
  `arXiv:2610.38451v1`.

## Formalization notes

The closed-form expressions for $P_{1,1}^*$ and $P_{1,2}^*$ in `\label{eq:power_closed_form}`
are derived without nonnegativity or upper-bound multipliers, so $P_{1,2}^* < 0$ whenever
$G_{1,2} < G_{1,1}$ and $P_{1,1}^* < 0$ whenever $G_{1,2} > 2^{2R} G_{1,1}$. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2610_38451

/-! ### Convexity of the User-2 Rate Constraint -/

/-- Negative base-2 logarithmic rate function $g(P) = -\log_2(1 + aP)$. -/
noncomputable def negLogRate (a P : ℝ) : ℝ :=
  -Real.logb 2 (1 + a * P)

theorem negLogRate_def (a P : ℝ) :
    negLogRate a P = -Real.logb 2 (1 + a * P) := by
  unfold negLogRate; rfl

/-- User-2 rate constraint residual $f_{C2}(\mathbf{P}) = R^{\mathrm{target}} - R_{2,2}(P_{2,2})$.
-/
noncomputable def fC2 (Rtarget G₂₂ σSq P₂₂ : ℝ) : ℝ :=
  Rtarget - rateU2Slot2 P₂₂ G₂₂ σSq

theorem fC2_def (Rtarget G₂₂ σSq P₂₂ : ℝ) :
    fC2 Rtarget G₂₂ σSq P₂₂ = Rtarget - rateU2Slot2 P₂₂ G₂₂ σSq := by
  unfold fC2; rfl

theorem fC2_eq_add_negLogRate (Rtarget G₂₂ σSq P₂₂ : ℝ) :
    fC2 Rtarget G₂₂ σSq P₂₂ = Rtarget + negLogRate (G₂₂ / σSq) P₂₂ := by
  rw [fC2_def, rateU2Slot2_def, negLogRate_def]
  rw [show P₂₂ * G₂₂ / σSq = G₂₂ / σSq * P₂₂ by ring, sub_eq_add_neg]

/-- Exact first derivative of $g(P) = -\log_2(1 + aP)$ when $1 + aP \neq 0$:
$g'(P) = -\frac{a}{\ln(2)(1 + aP)}$. -/
theorem hasDerivAt_negLogRate {a P : ℝ} (hpos : 1 + a * P ≠ 0) :
    HasDerivAt (negLogRate a) (-a / (Real.log 2 * (1 + a * P))) P := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 + a * x) a P := by
    simpa using (hasDerivAt_id P |>.const_mul a).const_add 1
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlog := (((hlin.log hpos).div_const (Real.log 2)).neg).congr_deriv
    (show -(a / (1 + a * P) / Real.log 2) = -a / (Real.log 2 * (1 + a * P)) by
      field_simp [hpos, hlog2_ne])
  refine hlog.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.neg_apply]
  rw [negLogRate_def, Real.logb]

theorem deriv_negLogRate_eq {a P : ℝ} (hpos : 1 + a * P ≠ 0) :
    deriv (negLogRate a) P = -a / (Real.log 2 * (1 + a * P)) :=
  (hasDerivAt_negLogRate hpos).deriv

/-- Exact second derivative of $g(P) = -\log_2(1 + aP)$ on the domain $1 + aP > 0$:
$g''(P) = \frac{a^2}{\ln(2)(1 + aP)^2}$. -/
theorem hasDerivAt_negLogRate_deriv {a P : ℝ} (hpos : 0 < 1 + a * P) :
    HasDerivAt (deriv (negLogRate a)) (a ^ 2 / (Real.log 2 * (1 + a * P) ^ 2)) P := by
  have hopen : IsOpen {x : ℝ | 0 < 1 + a * x} :=
    isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))
  have hev : deriv (negLogRate a) =ᶠ[nhds P] fun x ↦ -a / (Real.log 2 * (1 + a * x)) := by
    filter_upwards [hopen.mem_nhds hpos] with x hx
    exact deriv_negLogRate_eq hx.ne'
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hpos_ne : 1 + a * P ≠ 0 := hpos.ne'
  have hden : Real.log 2 * (1 + a * P) ≠ 0 := mul_ne_zero hlog2_ne hpos_ne
  have hlin : HasDerivAt (fun x : ℝ ↦ Real.log 2 * (1 + a * x)) (Real.log 2 * a) P := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + a * x) a P := by
      simpa using (hasDerivAt_id P |>.const_mul a).const_add 1
    exact h1.const_mul (Real.log 2)
  have hinv := ((hlin.inv hden).const_mul (-a)).congr_deriv
    (show -a * (-(Real.log 2 * a) / (Real.log 2 * (1 + a * P)) ^ 2) =
      a ^ 2 / (Real.log 2 * (1 + a * P) ^ 2) by field_simp [hlog2_ne, hpos_ne])
  have hev' : (fun y ↦ -a * (fun x ↦ Real.log 2 * (1 + a * x))⁻¹ y) =ᶠ[nhds P]
      deriv (negLogRate a) := by
    filter_upwards [hev] with x hx
    rw [hx, Pi.inv_apply, div_eq_mul_inv]
  exact hinv.congr_of_eventuallyEq hev'.symm

theorem deriv2_negLogRate_eq {a P : ℝ} (hpos : 0 < 1 + a * P) :
    (deriv^[2] (negLogRate a)) P = a ^ 2 / (Real.log 2 * (1 + a * P) ^ 2) :=
  (hasDerivAt_negLogRate_deriv hpos).deriv

theorem deriv2_negLogRate_pos {a P : ℝ} (ha : a ≠ 0) (hpos : 0 < 1 + a * P) :
    0 < (deriv^[2] (negLogRate a)) P := by
  rw [deriv2_negLogRate_eq hpos]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  positivity

theorem continuousOn_negLogRate {a : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (negLogRate a) (Set.Ici 0) := by
  intro P hP
  have hmem : 0 ≤ P := hP
  exact (hasDerivAt_negLogRate (by linarith [mul_nonneg ha hmem])).continuousAt.continuousWithinAt

/-- Strict convexity of $g(P) = -\log_2(1 + aP)$ on $[0, \infty)$ for $a > 0$, proved from
$g''(P) > 0$. -/
theorem strictConvexOn_negLogRate {a : ℝ} (ha : 0 < a) :
    StrictConvexOn ℝ (Set.Ici 0) (negLogRate a) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ici 0) (continuousOn_negLogRate ha.le) ?_
  intro x hx
  rw [interior_Ici] at hx
  have hx_pos : 0 < x := hx
  exact deriv2_negLogRate_pos ha.ne' (by nlinarith)

/-- Strict convexity of $f_{C2}$ on $[0, \infty)$ whenever $G_{2,2} > 0$ and $\sigma^2 > 0$. -/
theorem strictConvexOn_fC2 {Rtarget G₂₂ σSq : ℝ} (hG₂₂ : 0 < G₂₂) (hσ : 0 < σSq) :
    StrictConvexOn ℝ (Set.Ici 0) (fC2 Rtarget G₂₂ σSq) := by
  have hfun : fC2 Rtarget G₂₂ σSq = fun P ↦ negLogRate (G₂₂ / σSq) P + Rtarget := by
    ext P; rw [fC2_eq_add_negLogRate, add_comm]
  rw [hfun]
  exact (strictConvexOn_negLogRate (div_pos hG₂₂ hσ)).add_const Rtarget

theorem convexOn_fC2 {Rtarget G₂₂ σSq : ℝ} (hG₂₂ : 0 < G₂₂) (hσ : 0 < σSq) :
    ConvexOn ℝ (Set.Ici 0) (fC2 Rtarget G₂₂ σSq) :=
  (strictConvexOn_fC2 hG₂₂ hσ).convexOn

/-! ### Non-Convexity of the Coupled User-1 Rate Constraint -/

/-- Coupled User-1 rate constraint residual $f_{C1}(\mathbf{P}) = R^{\mathrm{target}} - R_1$
viewed as a function of $(P_{1,1}, P_{1,2}, P_{2,2})$. -/
noncomputable def fC1 (Rtarget G₁₁ G₁₂ G₂₂ σSq : ℝ) (P : ℝ × ℝ × ℝ) : ℝ :=
  Rtarget - totalRateU1 P.1 P.2.1 P.2.2 G₁₁ G₁₂ G₂₂ σSq

theorem fC1_def (Rtarget G₁₁ G₁₂ G₂₂ σSq : ℝ) (P : ℝ × ℝ × ℝ) :
    fC1 Rtarget G₁₁ G₁₂ G₂₂ σSq P =
      Rtarget - totalRateU1 P.1 P.2.1 P.2.2 G₁₁ G₁₂ G₂₂ σSq := by
  unfold fC1; rfl

/-- The coupled rate constraint residual $f_{C1}$ is non-convex on $[0, \infty)^3$ whenever
$G_{1,2} > 0$, $G_{2,2} > 0$, and $\sigma^2 > 0$. -/
theorem not_convexOn_fC1 {Rtarget G₁₁ G₁₂ G₂₂ σSq : ℝ}
    (hG₁₂ : 0 < G₁₂) (hG₂₂ : 0 < G₂₂) (hσ : 0 < σSq) :
    ¬ ConvexOn ℝ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
      (fC1 Rtarget G₁₁ G₁₂ G₂₂ σSq) := by
  intro hconv
  let pA : ℝ × ℝ × ℝ := (0, σSq / G₁₂, 0)
  let pB : ℝ × ℝ × ℝ := (0, σSq / G₁₂, 2 * σSq / G₂₂)
  have hpA : pA ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) :=
    ⟨le_rfl, (div_pos hσ hG₁₂).le, le_rfl⟩
  have hpB : pB ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) :=
    ⟨le_rfl, (div_pos hσ hG₁₂).le, (div_pos (by linarith) hG₂₂).le⟩
  have hineq := hconv.2 hpA hpB (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid : (1 / 2 : ℝ) • pA + (1 / 2 : ℝ) • pB = (0, σSq / G₁₂, σSq / G₂₂) := by
    ext <;> simp [pA, pB] <;> ring
  have hG₁₂_ne : G₁₂ ≠ 0 := hG₁₂.ne'
  have hG₂₂_ne : G₂₂ ≠ 0 := hG₂₂.ne'
  have hσ_ne : σSq ≠ 0 := hσ.ne'
  have hfA : fC1 Rtarget G₁₁ G₁₂ G₂₂ σSq pA = Rtarget - Real.logb 2 2 := by
    rw [fC1_def, totalRateU1_def, rateU1Slot1_def, rateU1Slot2_def]
    simp only [pA, zero_mul, zero_div, add_zero, zero_add, Real.logb_one]
    rw [show 1 + σSq / G₁₂ * G₁₂ / σSq = 2 by field_simp [hG₁₂_ne, hσ_ne]; ring]
  have hfB : fC1 Rtarget G₁₁ G₁₂ G₂₂ σSq pB = Rtarget - Real.logb 2 (4 / 3) := by
    rw [fC1_def, totalRateU1_def, rateU1Slot1_def, rateU1Slot2_def]
    simp only [pB, zero_mul, zero_div, add_zero, zero_add, Real.logb_one]
    rw [show 1 + σSq / G₁₂ * G₁₂ / (2 * σSq / G₂₂ * G₂₂ + σSq) = 4 / 3 by
      field_simp [hG₁₂_ne, hG₂₂_ne, hσ_ne]; ring]
  have hfM : fC1 Rtarget G₁₁ G₁₂ G₂₂ σSq ((1 / 2 : ℝ) • pA + (1 / 2 : ℝ) • pB) =
      Rtarget - Real.logb 2 (3 / 2) := by
    rw [hmid, fC1_def, totalRateU1_def, rateU1Slot1_def, rateU1Slot2_def]
    simp only [zero_mul, zero_div, add_zero, zero_add, Real.logb_one]
    rw [show 1 + σSq / G₁₂ * G₁₂ / (σSq / G₂₂ * G₂₂ + σSq) = 3 / 2 by
      field_simp [hG₁₂_ne, hG₂₂_ne, hσ_ne]; ring]
  rw [hfM, hfA, hfB] at hineq
  simp only [smul_eq_mul] at hineq
  have hlog : Real.logb 2 2 + Real.logb 2 (4 / 3) ≤ 2 * Real.logb 2 (3 / 2) := by linarith
  have hmul1 : Real.logb 2 2 + Real.logb 2 (4 / 3) = Real.logb 2 (8 / 3) := by
    rw [← Real.logb_mul (by norm_num) (by norm_num)]; norm_num
  have hmul2 : 2 * Real.logb 2 (3 / 2) = Real.logb 2 (9 / 4) := by
    rw [show (2 : ℝ) * Real.logb 2 (3 / 2) = Real.logb 2 (3 / 2) + Real.logb 2 (3 / 2) by ring,
      ← Real.logb_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hmul1, hmul2, Real.logb_le_logb one_lt_two (by norm_num) (by norm_num)] at hlog
  norm_num at hlog

/-! ### Optimal User-2 Power and Exact Problem Reduction -/

/-- Closed-form optimal transmit power $P_{2,2}^* = \frac{\sigma^2(2^{R^{\mathrm{target}}} - 1)}
{G_{2,2}}$ for user $U_2$ in time slot $T_2$. -/
noncomputable def optP22 (Rtarget G₂₂ σSq : ℝ) : ℝ :=
  σSq * ((2 : ℝ) ^ Rtarget - 1) / G₂₂

theorem optP22_def (Rtarget G₂₂ σSq : ℝ) :
    optP22 Rtarget G₂₂ σSq = σSq * ((2 : ℝ) ^ Rtarget - 1) / G₂₂ := by
  unfold optP22; rfl

theorem optP22_eq_omaPowerU2 (Rtarget G₂₂ σSq : ℝ) :
    optP22 Rtarget G₂₂ σSq = omaPowerU2 Rtarget G₂₂ σSq := by
  rw [optP22_def, omaPowerU2_def]

theorem optP22_nonneg {Rtarget G₂₂ σSq : ℝ} (hR : 0 ≤ Rtarget) (hG₂₂ : 0 < G₂₂) (hσ : 0 < σSq) :
    0 ≤ optP22 Rtarget G₂₂ σSq := by
  rw [optP22_def]
  exact div_nonneg (mul_nonneg hσ.le (sub_nonneg.mpr (Real.one_le_rpow one_le_two hR))) hG₂₂.le

theorem optP22_pos {Rtarget G₂₂ σSq : ℝ} (hR : 0 < Rtarget) (hG₂₂ : 0 < G₂₂) (hσ : 0 < σSq) :
    0 < optP22 Rtarget G₂₂ σSq := by
  rw [optP22_def]
  exact div_pos (mul_pos hσ (sub_pos.mpr (Real.one_lt_rpow one_lt_two hR))) hG₂₂

theorem rateU2Slot2_optP22 (Rtarget : ℝ) {G₂₂ σSq : ℝ} (hG₂₂ : G₂₂ ≠ 0) (hσ : σSq ≠ 0) :
    rateU2Slot2 (optP22 Rtarget G₂₂ σSq) G₂₂ σSq = Rtarget := by
  rw [rateU2Slot2_def, optP22_def]
  rw [show 1 + σSq * ((2 : ℝ) ^ Rtarget - 1) / G₂₂ * G₂₂ / σSq = (2 : ℝ) ^ Rtarget by
    field_simp [hG₂₂, hσ]; ring, Real.logb_rpow zero_lt_two (by norm_num)]

theorem rateU2Slot2_eq_target_iff {Rtarget P₂₂ G₂₂ σSq : ℝ}
    (hP₂₂ : 0 ≤ P₂₂) (hG₂₂ : 0 < G₂₂) (hσ : 0 < σSq) :
    rateU2Slot2 P₂₂ G₂₂ σSq = Rtarget ↔ P₂₂ = optP22 Rtarget G₂₂ σSq := by
  have harg_pos : 0 < 1 + P₂₂ * G₂₂ / σSq := by positivity
  rw [rateU2Slot2_def, Real.logb_eq_iff_rpow_eq zero_lt_two (by norm_num) harg_pos, optP22_def]
  constructor
  · intro heq
    have hmul : P₂₂ * G₂₂ = σSq * ((2 : ℝ) ^ Rtarget - 1) := by
      have h1 : 1 + P₂₂ * G₂₂ / σSq = (2 : ℝ) ^ Rtarget := heq.symm
      field_simp [hσ.ne'] at h1
      linarith
    field_simp [hG₂₂.ne']; linarith
  · intro heq
    rw [heq]; field_simp [hG₂₂.ne', hσ.ne']; ring

theorem optP22_le_iff_rateU2_ge {Rtarget P₂₂ G₂₂ σSq : ℝ}
    (hP₂₂ : 0 ≤ P₂₂) (hG₂₂ : 0 < G₂₂) (hσ : 0 < σSq) :
    optP22 Rtarget G₂₂ σSq ≤ P₂₂ ↔ Rtarget ≤ rateU2Slot2 P₂₂ G₂₂ σSq := by
  have harg_pos : 0 < 1 + P₂₂ * G₂₂ / σSq := by positivity
  rw [rateU2Slot2_def, Real.le_logb_iff_rpow_le one_lt_two harg_pos, optP22_def,
    div_le_iff₀ hG₂₂]
  constructor <;> intro h
  · have h2 : (2 : ℝ) ^ Rtarget - 1 ≤ P₂₂ * G₂₂ / σSq :=
      (le_div_iff₀ hσ).mpr (by linarith)
    linarith
  · have h2 : ((2 : ℝ) ^ Rtarget - 1) * σSq ≤ P₂₂ * G₂₂ :=
      (le_div_iff₀ hσ).mp (by linarith)
    linarith

theorem optP22_le_of_rateU2_ge {Rtarget P₂₂ G₂₂ σSq : ℝ}
    (hP₂₂ : 0 ≤ P₂₂) (hG₂₂ : 0 < G₂₂) (hσ : 0 < σSq)
    (hrate : Rtarget ≤ rateU2Slot2 P₂₂ G₂₂ σSq) :
    optP22 Rtarget G₂₂ σSq ≤ P₂₂ :=
  (optP22_le_iff_rateU2_ge hP₂₂ hG₂₂ hσ).mpr hrate

/-- Antitonicity of $R_{1,2}$ in User-2 power $P_{2,2}$: lowering $P_{2,2}$ reduces multi-user
interference in slot $T_2$ and never decreases User-1's second-slot rate. -/
theorem rateU1Slot2_antitone_P22 {P₁₂ G₁₂ G₂₂ σSq P₂₂ P₂₂' : ℝ}
    (hP₁₂ : 0 ≤ P₁₂) (hG₁₂ : 0 ≤ G₁₂) (hG₂₂ : 0 < G₂₂) (hσ : 0 < σSq)
    (hP₂₂' : 0 ≤ P₂₂') (hle : P₂₂' ≤ P₂₂) :
    rateU1Slot2 P₁₂ P₂₂ G₁₂ G₂₂ σSq ≤ rateU1Slot2 P₁₂ P₂₂' G₁₂ G₂₂ σSq := by
  rw [rateU1Slot2_def, rateU1Slot2_def]
  have hP₂₂ : 0 ≤ P₂₂ := hP₂₂'.trans hle
  have hden' : 0 < P₂₂' * G₂₂ + σSq := by positivity
  have harg : 0 < 1 + P₁₂ * G₁₂ / (P₂₂ * G₂₂ + σSq) := by positivity
  refine Real.logb_le_logb_of_le one_lt_two harg ?_
  have hdiv_le : P₁₂ * G₁₂ / (P₂₂ * G₂₂ + σSq) ≤ P₁₂ * G₁₂ / (P₂₂' * G₂₂ + σSq) :=
    div_le_div_of_nonneg_left (mul_nonneg hP₁₂ hG₁₂) hden' (by nlinarith)
  linarith

theorem rateU1Slot2_strictAnti_P22 {P₁₂ G₁₂ G₂₂ σSq P₂₂ P₂₂' : ℝ}
    (hP₁₂ : 0 < P₁₂) (hG₁₂ : 0 < G₁₂) (hG₂₂ : 0 < G₂₂) (hσ : 0 < σSq)
    (hP₂₂' : 0 ≤ P₂₂') (hlt : P₂₂' < P₂₂) :
    rateU1Slot2 P₁₂ P₂₂ G₁₂ G₂₂ σSq < rateU1Slot2 P₁₂ P₂₂' G₁₂ G₂₂ σSq := by
  rw [rateU1Slot2_def, rateU1Slot2_def]
  have hP₂₂ : 0 ≤ P₂₂ := hP₂₂'.trans hlt.le
  have hden' : 0 < P₂₂' * G₂₂ + σSq := by positivity
  have harg : 0 < 1 + P₁₂ * G₁₂ / (P₂₂ * G₂₂ + σSq) := by positivity
  refine Real.logb_lt_logb one_lt_two harg ?_
  have hdiv_lt : P₁₂ * G₁₂ / (P₂₂ * G₂₂ + σSq) < P₁₂ * G₁₂ / (P₂₂' * G₂₂ + σSq) :=
    div_lt_div_of_pos_left (mul_pos hP₁₂ hG₁₂) hden' (by nlinarith)
  linarith

/-- Replacing $P_{2,2}$ by $P_{2,2}^*$ in any feasible power allocation preserves feasibility
under all rate and box constraints while achieving strictly lower total power whenever
$P_{2,2} > P_{2,2}^*$. -/
theorem exists_optP22_le_totalPower_of_isPowerFeasible
    {Rtarget G₁₁ G₁₂ G₂₂ σSq P₁max P₂max P₁₁ P₁₂ P₂₂ : ℝ}
    (hR : 0 ≤ Rtarget) (hG₁₂ : 0 ≤ G₁₂) (hG₂₂ : 0 < G₂₂) (hσ : 0 < σSq)
    (hfeas : IsPowerFeasible Rtarget G₁₁ G₁₂ G₂₂ σSq P₁max P₂max P₁₁ P₁₂ P₂₂) :
    optP22 Rtarget G₂₂ σSq ≤ P₂₂ ∧
      IsPowerFeasible Rtarget G₁₁ G₁₂ G₂₂ σSq P₁max P₂max P₁₁ P₁₂ (optP22 Rtarget G₂₂ σSq) ∧
      hybridTotalPower P₁₁ P₁₂ (optP22 Rtarget G₂₂ σSq) ≤ hybridTotalPower P₁₁ P₁₂ P₂₂ ∧
      (optP22 Rtarget G₂₂ σSq < P₂₂ →
        hybridTotalPower P₁₁ P₁₂ (optP22 Rtarget G₂₂ σSq) < hybridTotalPower P₁₁ P₁₂ P₂₂) := by
  rw [isPowerFeasible_iff] at hfeas
  rcases hfeas with ⟨hP₁₁_nn, hP₁₁_max, hP₁₂_nn, hP₁₂_max, hP₂₂_nn, hP₂₂_max, hr1, hr2⟩
  rw [totalRateU2_def] at hr2
  have hopt_nn : 0 ≤ optP22 Rtarget G₂₂ σSq := optP22_nonneg hR hG₂₂ hσ
  have hopt_le : optP22 Rtarget G₂₂ σSq ≤ P₂₂ := optP22_le_of_rateU2_ge hP₂₂_nn hG₂₂ hσ hr2
  have hr1_opt : Rtarget ≤ totalRateU1 P₁₁ P₁₂ (optP22 Rtarget G₂₂ σSq) G₁₁ G₁₂ G₂₂ σSq := by
    rw [totalRateU1_def] at hr1 ⊢
    linarith [rateU1Slot2_antitone_P22 hP₁₂_nn hG₁₂ hG₂₂ hσ hopt_nn hopt_le]
  have hr2_opt : Rtarget ≤ totalRateU2 (optP22 Rtarget G₂₂ σSq) G₂₂ σSq := by
    rw [totalRateU2_def, rateU2Slot2_optP22 Rtarget hG₂₂.ne' hσ.ne']
  have hfeas_opt :
      IsPowerFeasible Rtarget G₁₁ G₁₂ G₂₂ σSq P₁max P₂max P₁₁ P₁₂ (optP22 Rtarget G₂₂ σSq) := by
    rw [isPowerFeasible_iff]
    exact ⟨hP₁₁_nn, hP₁₁_max, hP₁₂_nn, hP₁₂_max, hopt_nn, hopt_le.trans hP₂₂_max, hr1_opt, hr2_opt⟩
  refine ⟨hopt_le, hfeas_opt, ?_, ?_⟩
  · rw [hybridTotalPower_def, hybridTotalPower_def]; linarith
  · intro hlt; rw [hybridTotalPower_def, hybridTotalPower_def]; linarith

theorem not_isPowerFeasible_of_lt_optP22
    {Rtarget G₁₁ G₁₂ G₂₂ σSq P₁max P₂max P₁₁ P₁₂ P₂₂ : ℝ}
    (hG₂₂ : 0 < G₂₂) (hσ : 0 < σSq) (hP₂max : P₂max < optP22 Rtarget G₂₂ σSq) :
    ¬ IsPowerFeasible Rtarget G₁₁ G₁₂ G₂₂ σSq P₁max P₂max P₁₁ P₁₂ P₂₂ := by
  rw [isPowerFeasible_iff]
  rintro ⟨_, _, _, _, hP₂₂_nn, hP₂₂_max, _, hr2⟩
  rw [totalRateU2_def] at hr2
  linarith [optP22_le_of_rateU2_ge hP₂₂_nn hG₂₂ hσ hr2]

/-! ### Reduced User-1 Problem, Strict Convexity, and KKT Solution -/

/-- Aggregate noise-plus-interference term $I = P_{2,2}^* G_{2,2} + \sigma^2 = \sigma^2
2^{R^{\mathrm{target}}}$ in slot $T_2$ at optimal User-2 power. -/
noncomputable def interferenceTerm (Rtarget σSq : ℝ) : ℝ :=
  σSq * (2 : ℝ) ^ Rtarget

theorem interferenceTerm_def (Rtarget σSq : ℝ) :
    interferenceTerm Rtarget σSq = σSq * (2 : ℝ) ^ Rtarget := by
  unfold interferenceTerm; rfl

theorem interferenceTerm_pos (Rtarget : ℝ) {σSq : ℝ} (hσ : 0 < σSq) :
    0 < interferenceTerm Rtarget σSq := by
  rw [interferenceTerm_def]
  exact mul_pos hσ (Real.rpow_pos_of_pos zero_lt_two Rtarget)

theorem optP22_mul_add_eq_interferenceTerm (Rtarget : ℝ) {G₂₂ σSq : ℝ} (hG₂₂ : G₂₂ ≠ 0) :
    optP22 Rtarget G₂₂ σSq * G₂₂ + σSq = interferenceTerm Rtarget σSq := by
  rw [optP22_def, interferenceTerm_def]
  field_simp [hG₂₂]; ring

theorem rateU1Slot2_at_optP22 (Rtarget P₁₂ G₁₂ : ℝ) {G₂₂ σSq : ℝ} (hG₂₂ : G₂₂ ≠ 0) :
    rateU1Slot2 P₁₂ (optP22 Rtarget G₂₂ σSq) G₁₂ G₂₂ σSq =
      Real.logb 2 (1 + P₁₂ * G₁₂ / interferenceTerm Rtarget σSq) := by
  rw [rateU1Slot2_def, optP22_mul_add_eq_interferenceTerm Rtarget hG₂₂]

/-- Reduced User-1 rate constraint residual after substituting $P_{2,2} = P_{2,2}^*$. -/
noncomputable def fC1Reduced (Rtarget G₁₁ G₁₂ σSq : ℝ) (P : ℝ × ℝ) : ℝ :=
  Rtarget - (Real.logb 2 (1 + P.1 * G₁₁ / σSq) +
    Real.logb 2 (1 + P.2 * G₁₂ / interferenceTerm Rtarget σSq))

theorem fC1Reduced_def (Rtarget G₁₁ G₁₂ σSq : ℝ) (P : ℝ × ℝ) :
    fC1Reduced Rtarget G₁₁ G₁₂ σSq P =
      Rtarget - (Real.logb 2 (1 + P.1 * G₁₁ / σSq) +
        Real.logb 2 (1 + P.2 * G₁₂ / interferenceTerm Rtarget σSq)) := by
  unfold fC1Reduced; rfl

theorem fC1Reduced_eq_fC1 (Rtarget G₁₁ G₁₂ σSq P₁₁ P₁₂ : ℝ) {G₂₂ : ℝ} (hG₂₂ : G₂₂ ≠ 0) :
    fC1Reduced Rtarget G₁₁ G₁₂ σSq (P₁₁, P₁₂) =
      fC1 Rtarget G₁₁ G₁₂ G₂₂ σSq (P₁₁, P₁₂, optP22 Rtarget G₂₂ σSq) := by
  rw [fC1Reduced_def, fC1_def, totalRateU1_def, rateU1Slot1_def, rateU1Slot2_at_optP22 _ _ _ hG₂₂]

/-- Strict convexity of the reduced User-1 rate constraint $f_{C1,\mathrm{red}}(P_{1,1}, P_{1,2})$
on $[0, \infty) \times [0, \infty)$. -/
theorem strictConvexOn_fC1Reduced {Rtarget G₁₁ G₁₂ σSq : ℝ}
    (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hσ : 0 < σSq) :
    StrictConvexOn ℝ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
      (fC1Reduced Rtarget G₁₁ G₁₂ σSq) := by
  have hs : Convex ℝ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) := (convex_Ici 0).prod (convex_Ici 0)
  have hf1 := strictConvexOn_negLogRate (div_pos hG₁₁ hσ)
  have hf2 := strictConvexOn_negLogRate (div_pos hG₁₂ (interferenceTerm_pos Rtarget hσ))
  have hrew : ∀ P : ℝ × ℝ, fC1Reduced Rtarget G₁₁ G₁₂ σSq P =
      Rtarget + negLogRate (G₁₁ / σSq) P.1 +
        negLogRate (G₁₂ / interferenceTerm Rtarget σSq) P.2 := by
    intro P
    rw [fC1Reduced_def, negLogRate_def, negLogRate_def,
      show P.1 * G₁₁ / σSq = G₁₁ / σSq * P.1 by ring,
      show P.2 * G₁₂ / interferenceTerm Rtarget σSq =
        G₁₂ / interferenceTerm Rtarget σSq * P.2 by ring]
    ring
  refine ⟨hs, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  rw [hrew, hrew, hrew]
  simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
  have hRsum : a * Rtarget + b * Rtarget = Rtarget := by
    calc a * Rtarget + b * Rtarget = (a + b) * Rtarget := by ring
      _ = Rtarget := by rw [hab, one_mul]
  by_cases h1 : x.1 = y.1
  · have h2 : x.2 ≠ y.2 := fun h2eq ↦ hxy (Prod.ext h1 h2eq)
    have hle1 := hf1.convexOn.2 hx.1 hy.1 ha.le hb.le hab
    have hlt2 := hf2.2 hx.2 hy.2 h2 ha hb hab
    simp only [smul_eq_mul] at hle1 hlt2
    linarith
  · have hlt1 := hf1.2 hx.1 hy.1 h1 ha hb hab
    have hle2 := hf2.convexOn.2 hx.2 hy.2 ha.le hb.le hab
    simp only [smul_eq_mul] at hlt1 hle2
    linarith

theorem convexOn_fC1Reduced {Rtarget G₁₁ G₁₂ σSq : ℝ}
    (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hσ : 0 < σSq) :
    ConvexOn ℝ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
      (fC1Reduced Rtarget G₁₁ G₁₂ σSq) :=
  (strictConvexOn_fC1Reduced hG₁₁ hG₁₂ hσ).convexOn

/-- Lagrangian $\mathcal{L}(P_{1,1}, P_{1,2}, \lambda)$ for the reduced User-1 power
minimization problem. -/
noncomputable def lagrangianU1 (Rtarget G₁₁ G₁₂ σSq lam P₁₁ P₁₂ : ℝ) : ℝ :=
  P₁₁ + P₁₂ - lam * (Real.logb 2 (1 + P₁₁ * G₁₁ / σSq) +
    Real.logb 2 (1 + P₁₂ * G₁₂ / interferenceTerm Rtarget σSq) - Rtarget)

theorem lagrangianU1_def (Rtarget G₁₁ G₁₂ σSq lam P₁₁ P₁₂ : ℝ) :
    lagrangianU1 Rtarget G₁₁ G₁₂ σSq lam P₁₁ P₁₂ =
      P₁₁ + P₁₂ - lam * (Real.logb 2 (1 + P₁₁ * G₁₁ / σSq) +
        Real.logb 2 (1 + P₁₂ * G₁₂ / interferenceTerm Rtarget σSq) - Rtarget) := by
  unfold lagrangianU1; rfl

theorem lagrangianU1_eq_add_mul_fC1Reduced (Rtarget G₁₁ G₁₂ σSq lam P₁₁ P₁₂ : ℝ) :
    lagrangianU1 Rtarget G₁₁ G₁₂ σSq lam P₁₁ P₁₂ =
      P₁₁ + P₁₂ + lam * fC1Reduced Rtarget G₁₁ G₁₂ σSq (P₁₁, P₁₂) := by
  rw [lagrangianU1_def, fC1Reduced_def]; ring

theorem hasDerivAt_lagrangianU1_left (Rtarget G₁₁ G₁₂ σSq lam P₁₁ P₁₂ : ℝ)
    (hσ : σSq ≠ 0) (hpos : 1 + P₁₁ * G₁₁ / σSq ≠ 0) :
    HasDerivAt (fun x ↦ lagrangianU1 Rtarget G₁₁ G₁₂ σSq lam x P₁₂)
      (1 - lam / Real.log 2 * (G₁₁ / (σSq + P₁₁ * G₁₁))) P₁₁ := by
  have hmul_ne : 1 + G₁₁ / σSq * P₁₁ ≠ 0 := by
    rwa [show G₁₁ / σSq * P₁₁ = P₁₁ * G₁₁ / σSq by ring]
  have h1 : HasDerivAt (fun x : ℝ ↦ x + P₁₂) 1 P₁₁ := (hasDerivAt_id P₁₁).add_const P₁₂
  have h2 := hasDerivAt_negLogRate hmul_ne
  have h3 := h1.add ((h2.add_const
    (Rtarget - Real.logb 2 (1 + P₁₂ * G₁₂ / interferenceTerm Rtarget σSq))).const_mul lam)
  have hden_ne : σSq + P₁₁ * G₁₁ ≠ 0 := by
    intro hzero
    apply hpos
    rw [show 1 + P₁₁ * G₁₁ / σSq = (σSq + P₁₁ * G₁₁) / σSq by field_simp [hσ], hzero, zero_div]
  have hlog_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hval : 1 + lam * (-(G₁₁ / σSq) / (Real.log 2 * (1 + G₁₁ / σSq * P₁₁))) =
      1 - lam / Real.log 2 * (G₁₁ / (σSq + P₁₁ * G₁₁)) := by
    field_simp [hσ, hlog_ne, hden_ne, hmul_ne]; ring
  refine (h3.congr_deriv hval).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [lagrangianU1_def, negLogRate_def, show x * G₁₁ / σSq = G₁₁ / σSq * x by ring]
  ring

theorem hasDerivAt_lagrangianU1_right (Rtarget G₁₁ G₁₂ σSq lam P₁₁ P₁₂ : ℝ)
    (hσ : 0 < σSq) (hpos : 1 + P₁₂ * G₁₂ / interferenceTerm Rtarget σSq ≠ 0) :
    HasDerivAt (fun y ↦ lagrangianU1 Rtarget G₁₁ G₁₂ σSq lam P₁₁ y)
      (1 - lam / Real.log 2 * (G₁₂ / (interferenceTerm Rtarget σSq + P₁₂ * G₁₂))) P₁₂ := by
  have hI_ne : interferenceTerm Rtarget σSq ≠ 0 := (interferenceTerm_pos Rtarget hσ).ne'
  have hmul_ne : 1 + G₁₂ / interferenceTerm Rtarget σSq * P₁₂ ≠ 0 := by
    rwa [show G₁₂ / interferenceTerm Rtarget σSq * P₁₂ =
      P₁₂ * G₁₂ / interferenceTerm Rtarget σSq by ring]
  have h1 : HasDerivAt (fun y : ℝ ↦ P₁₁ + y) 1 P₁₂ := (hasDerivAt_id P₁₂).const_add P₁₁
  have h2 := hasDerivAt_negLogRate hmul_ne
  have h3 := h1.add ((h2.add_const
    (Rtarget - Real.logb 2 (1 + P₁₁ * G₁₁ / σSq))).const_mul lam)
  have hden_ne : interferenceTerm Rtarget σSq + P₁₂ * G₁₂ ≠ 0 := by
    intro hzero
    apply hpos
    rw [show 1 + P₁₂ * G₁₂ / interferenceTerm Rtarget σSq =
      (interferenceTerm Rtarget σSq + P₁₂ * G₁₂) / interferenceTerm Rtarget σSq by
      field_simp [hI_ne], hzero, zero_div]
  have hlog_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hval : 1 + lam * (-(G₁₂ / interferenceTerm Rtarget σSq) /
        (Real.log 2 * (1 + G₁₂ / interferenceTerm Rtarget σSq * P₁₂))) =
      1 - lam / Real.log 2 * (G₁₂ / (interferenceTerm Rtarget σSq + P₁₂ * G₁₂)) := by
    field_simp [hI_ne, hlog_ne, hden_ne, hmul_ne]; ring
  refine (h3.congr_deriv hval).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [lagrangianU1_def, negLogRate_def,
    show y * G₁₂ / interferenceTerm Rtarget σSq =
      G₁₂ / interferenceTerm Rtarget σSq * y by ring]
  ring

theorem lagrangianU1_stationarity_left_iff {G₁₁ σSq lam P₁₁ : ℝ}
    (hG₁₁ : G₁₁ ≠ 0) (hden : σSq + P₁₁ * G₁₁ ≠ 0) :
    1 - lam / Real.log 2 * (G₁₁ / (σSq + P₁₁ * G₁₁)) = 0 ↔
      P₁₁ = lam / Real.log 2 - σSq / G₁₁ := by
  have hlog_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  constructor
  · intro h
    have h1 : lam * G₁₁ / (Real.log 2 * (σSq + P₁₁ * G₁₁)) = 1 := by
      rw [← div_mul_div_comm]; linarith
    have h2 : lam * G₁₁ = Real.log 2 * (σSq + P₁₁ * G₁₁) := by
      rwa [div_eq_one_iff_eq (mul_ne_zero hlog_ne hden)] at h1
    field_simp [hG₁₁, hlog_ne]
    linarith
  · intro h
    have hnum : σSq + (lam / Real.log 2 - σSq / G₁₁) * G₁₁ = lam / Real.log 2 * G₁₁ := by
      field_simp [hG₁₁]; ring
    have hmul_ne : lam / Real.log 2 * G₁₁ ≠ 0 := by rw [← hnum, ← h]; exact hden
    have hlam_ne : lam ≠ 0 := by rintro rfl; simp at hmul_ne
    rw [h, hnum]
    field_simp [hmul_ne, hlam_ne]
    exact sub_self 1

theorem lagrangianU1_stationarity_right_iff {Rtarget G₁₂ σSq lam P₁₂ : ℝ}
    (hG₁₂ : G₁₂ ≠ 0) (hden : interferenceTerm Rtarget σSq + P₁₂ * G₁₂ ≠ 0) :
    1 - lam / Real.log 2 * (G₁₂ / (interferenceTerm Rtarget σSq + P₁₂ * G₁₂)) = 0 ↔
      P₁₂ = lam / Real.log 2 - interferenceTerm Rtarget σSq / G₁₂ := by
  have hlog_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  constructor
  · intro h
    have h1 : lam * G₁₂ / (Real.log 2 * (interferenceTerm Rtarget σSq + P₁₂ * G₁₂)) = 1 := by
      rw [← div_mul_div_comm]; linarith
    have h2 : lam * G₁₂ = Real.log 2 * (interferenceTerm Rtarget σSq + P₁₂ * G₁₂) := by
      rwa [div_eq_one_iff_eq (mul_ne_zero hlog_ne hden)] at h1
    field_simp [hG₁₂, hlog_ne]
    linarith
  · intro h
    have hnum : interferenceTerm Rtarget σSq +
        (lam / Real.log 2 - interferenceTerm Rtarget σSq / G₁₂) * G₁₂ =
        lam / Real.log 2 * G₁₂ := by
      field_simp [hG₁₂]; ring
    have hmul_ne : lam / Real.log 2 * G₁₂ ≠ 0 := by rw [← hnum, ← h]; exact hden
    have hlam_ne : lam ≠ 0 := by rintro rfl; simp at hmul_ne
    rw [h, hnum]
    field_simp [hmul_ne, hlam_ne]
    exact sub_self 1

/-- Optimal KKT Lagrange multiplier
$\lambda^* = \ln 2 \cdot 2^{R^{\mathrm{target}}/2} \sqrt{\frac{\sigma^2 I}{G_{1,1} G_{1,2}}}$. -/
noncomputable def optLambda (Rtarget G₁₁ G₁₂ σSq : ℝ) : ℝ :=
  Real.log 2 * (2 : ℝ) ^ (Rtarget / 2) *
    Real.sqrt (σSq * interferenceTerm Rtarget σSq / (G₁₁ * G₁₂))

theorem optLambda_def (Rtarget G₁₁ G₁₂ σSq : ℝ) :
    optLambda Rtarget G₁₁ G₁₂ σSq =
      Real.log 2 * (2 : ℝ) ^ (Rtarget / 2) *
        Real.sqrt (σSq * interferenceTerm Rtarget σSq / (G₁₁ * G₁₂)) := by
  unfold optLambda; rfl

/-- Unclamped closed-form User-1 slot-1 power $P_{1,1}^*$. -/
noncomputable def optP11Unclamped (Rtarget G₁₁ G₁₂ σSq : ℝ) : ℝ :=
  σSq * ((2 : ℝ) ^ Rtarget / Real.sqrt (G₁₁ * G₁₂) - 1 / G₁₁)

theorem optP11Unclamped_def (Rtarget G₁₁ G₁₂ σSq : ℝ) :
    optP11Unclamped Rtarget G₁₁ G₁₂ σSq =
      σSq * ((2 : ℝ) ^ Rtarget / Real.sqrt (G₁₁ * G₁₂) - 1 / G₁₁) := by
  unfold optP11Unclamped; rfl

/-- Unclamped closed-form User-1 slot-2 power $P_{1,2}^*$. -/
noncomputable def optP12Unclamped (Rtarget G₁₁ G₁₂ σSq : ℝ) : ℝ :=
  σSq * ((2 : ℝ) ^ Rtarget / Real.sqrt (G₁₁ * G₁₂) - (2 : ℝ) ^ Rtarget / G₁₂)

theorem optP12Unclamped_def (Rtarget G₁₁ G₁₂ σSq : ℝ) :
    optP12Unclamped Rtarget G₁₁ G₁₂ σSq =
      σSq * ((2 : ℝ) ^ Rtarget / Real.sqrt (G₁₁ * G₁₂) - (2 : ℝ) ^ Rtarget / G₁₂) := by
  unfold optP12Unclamped; rfl

theorem optLambda_pos (Rtarget : ℝ) {G₁₁ G₁₂ σSq : ℝ}
    (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hσ : 0 < σSq) :
    0 < optLambda Rtarget G₁₁ G₁₂ σSq := by
  rw [optLambda_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow : 0 < (2 : ℝ) ^ (Rtarget / 2) := Real.rpow_pos_of_pos zero_lt_two _
  have hI : 0 < interferenceTerm Rtarget σSq := interferenceTerm_pos Rtarget hσ
  exact mul_pos (mul_pos hlog2 hpow) (Real.sqrt_pos.mpr (by positivity))

theorem optLambda_div_log_two (Rtarget : ℝ) {G₁₁ G₁₂ σSq : ℝ}
    (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hσ : 0 < σSq) :
    optLambda Rtarget G₁₁ G₁₂ σSq / Real.log 2 =
      σSq * (2 : ℝ) ^ Rtarget / Real.sqrt (G₁₁ * G₁₂) := by
  rw [optLambda_def, interferenceTerm_def]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hhalf_pos : 0 < (2 : ℝ) ^ (Rtarget / 2) := Real.rpow_pos_of_pos zero_lt_two _
  have hpow_split : (2 : ℝ) ^ Rtarget = (2 : ℝ) ^ (Rtarget / 2) * (2 : ℝ) ^ (Rtarget / 2) := by
    rw [← Real.rpow_add zero_lt_two]; ring_nf
  have hsqrt_eq : Real.sqrt (σSq * (σSq * (2 : ℝ) ^ Rtarget) / (G₁₁ * G₁₂)) =
      σSq * (2 : ℝ) ^ (Rtarget / 2) / Real.sqrt (G₁₁ * G₁₂) := by
    rw [show σSq * (σSq * (2 : ℝ) ^ Rtarget) / (G₁₁ * G₁₂) =
        (σSq * (2 : ℝ) ^ (Rtarget / 2)) ^ 2 / (G₁₁ * G₁₂) by rw [hpow_split]; ring,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (mul_pos hσ hhalf_pos).le]
  rw [hsqrt_eq]
  field_simp [hlog2]; rw [hpow_split]; ring

theorem optP11Unclamped_eq_stationarity (Rtarget : ℝ) {G₁₁ G₁₂ σSq : ℝ}
    (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hσ : 0 < σSq) :
    optP11Unclamped Rtarget G₁₁ G₁₂ σSq =
      optLambda Rtarget G₁₁ G₁₂ σSq / Real.log 2 - σSq / G₁₁ := by
  rw [optP11Unclamped_def, optLambda_div_log_two Rtarget hG₁₁ hG₁₂ hσ]; ring

theorem optP12Unclamped_eq_stationarity (Rtarget : ℝ) {G₁₁ G₁₂ σSq : ℝ}
    (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hσ : 0 < σSq) :
    optP12Unclamped Rtarget G₁₁ G₁₂ σSq =
      optLambda Rtarget G₁₁ G₁₂ σSq / Real.log 2 - interferenceTerm Rtarget σSq / G₁₂ := by
  rw [optP12Unclamped_def, optLambda_div_log_two Rtarget hG₁₁ hG₁₂ hσ, interferenceTerm_def]; ring

theorem optP11Unclamped_nonneg_iff (Rtarget : ℝ) {G₁₁ G₁₂ σSq : ℝ}
    (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hσ : 0 < σSq) :
    0 ≤ optP11Unclamped Rtarget G₁₁ G₁₂ σSq ↔ G₁₂ ≤ (2 : ℝ) ^ (2 * Rtarget) * G₁₁ := by
  rw [optP11Unclamped_def]
  have hsqrt_pos : 0 < Real.sqrt (G₁₁ * G₁₂) := Real.sqrt_pos.mpr (mul_pos hG₁₁ hG₁₂)
  have hpow_pos : 0 < (2 : ℝ) ^ Rtarget := Real.rpow_pos_of_pos zero_lt_two _
  have hpow2 : (2 : ℝ) ^ (2 * Rtarget) = ((2 : ℝ) ^ Rtarget) ^ 2 := by
    rw [mul_comm, Real.rpow_mul (by norm_num)]; norm_num
  rw [mul_nonneg_iff_of_pos_left hσ, sub_nonneg, div_le_div_iff₀ hG₁₁ hsqrt_pos, one_mul]
  constructor
  · intro h
    have hsq : G₁₁ * G₁₂ ≤ ((2 : ℝ) ^ Rtarget * G₁₁) ^ 2 := by
      calc G₁₁ * G₁₂ = Real.sqrt (G₁₁ * G₁₂) ^ 2 := (Real.sq_sqrt (mul_pos hG₁₁ hG₁₂).le).symm
        _ ≤ ((2 : ℝ) ^ Rtarget * G₁₁) ^ 2 := pow_le_pow_left₀ hsqrt_pos.le h 2
    have hmul : G₁₁ * G₁₂ ≤ G₁₁ * ((2 : ℝ) ^ (2 * Rtarget) * G₁₁) := by
      calc G₁₁ * G₁₂ ≤ ((2 : ℝ) ^ Rtarget * G₁₁) ^ 2 := hsq
        _ = G₁₁ * ((2 : ℝ) ^ (2 * Rtarget) * G₁₁) := by rw [hpow2]; ring
    exact le_of_mul_le_mul_left hmul hG₁₁
  · intro h
    have hsq : Real.sqrt (G₁₁ * G₁₂) ^ 2 ≤ ((2 : ℝ) ^ Rtarget * G₁₁) ^ 2 := by
      rw [Real.sq_sqrt (mul_pos hG₁₁ hG₁₂).le]
      calc G₁₁ * G₁₂ ≤ G₁₁ * ((2 : ℝ) ^ (2 * Rtarget) * G₁₁) :=
            mul_le_mul_of_nonneg_left h hG₁₁.le
        _ = ((2 : ℝ) ^ Rtarget * G₁₁) ^ 2 := by rw [hpow2]; ring
    exact le_of_sq_le_sq hsq (mul_pos hpow_pos hG₁₁).le

theorem optP11Unclamped_pos_iff (Rtarget : ℝ) {G₁₁ G₁₂ σSq : ℝ}
    (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hσ : 0 < σSq) :
    0 < optP11Unclamped Rtarget G₁₁ G₁₂ σSq ↔ G₁₂ < (2 : ℝ) ^ (2 * Rtarget) * G₁₁ := by
  rw [optP11Unclamped_def]
  have hsqrt_pos : 0 < Real.sqrt (G₁₁ * G₁₂) := Real.sqrt_pos.mpr (mul_pos hG₁₁ hG₁₂)
  have hpow_pos : 0 < (2 : ℝ) ^ Rtarget := Real.rpow_pos_of_pos zero_lt_two _
  have hpow2 : (2 : ℝ) ^ (2 * Rtarget) = ((2 : ℝ) ^ Rtarget) ^ 2 := by
    rw [mul_comm, Real.rpow_mul (by norm_num)]; norm_num
  rw [mul_pos_iff_of_pos_left hσ, sub_pos, div_lt_div_iff₀ hG₁₁ hsqrt_pos, one_mul]
  constructor
  · intro h
    have hsq : G₁₁ * G₁₂ < ((2 : ℝ) ^ Rtarget * G₁₁) ^ 2 := by
      calc G₁₁ * G₁₂ = Real.sqrt (G₁₁ * G₁₂) ^ 2 := (Real.sq_sqrt (mul_pos hG₁₁ hG₁₂).le).symm
        _ < ((2 : ℝ) ^ Rtarget * G₁₁) ^ 2 := pow_lt_pow_left₀ h hsqrt_pos.le (by norm_num)
    have hmul : G₁₁ * G₁₂ < G₁₁ * ((2 : ℝ) ^ (2 * Rtarget) * G₁₁) := by
      calc G₁₁ * G₁₂ < ((2 : ℝ) ^ Rtarget * G₁₁) ^ 2 := hsq
        _ = G₁₁ * ((2 : ℝ) ^ (2 * Rtarget) * G₁₁) := by rw [hpow2]; ring
    exact lt_of_mul_lt_mul_left hmul hG₁₁.le
  · intro h
    have hsq : Real.sqrt (G₁₁ * G₁₂) ^ 2 < ((2 : ℝ) ^ Rtarget * G₁₁) ^ 2 := by
      rw [Real.sq_sqrt (mul_pos hG₁₁ hG₁₂).le]
      calc G₁₁ * G₁₂ < G₁₁ * ((2 : ℝ) ^ (2 * Rtarget) * G₁₁) := mul_lt_mul_of_pos_left h hG₁₁
        _ = ((2 : ℝ) ^ Rtarget * G₁₁) ^ 2 := by rw [hpow2]; ring
    exact lt_of_pow_lt_pow_left₀ 2 (mul_pos hpow_pos hG₁₁).le hsq

theorem optP12Unclamped_nonneg_iff (Rtarget : ℝ) {G₁₁ G₁₂ σSq : ℝ}
    (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hσ : 0 < σSq) :
    0 ≤ optP12Unclamped Rtarget G₁₁ G₁₂ σSq ↔ G₁₁ ≤ G₁₂ := by
  rw [optP12Unclamped_def]
  have hsqrt_pos : 0 < Real.sqrt (G₁₁ * G₁₂) := Real.sqrt_pos.mpr (mul_pos hG₁₁ hG₁₂)
  have hpow_pos : 0 < (2 : ℝ) ^ Rtarget := Real.rpow_pos_of_pos zero_lt_two _
  rw [mul_nonneg_iff_of_pos_left hσ, sub_nonneg, div_le_div_iff₀ hG₁₂ hsqrt_pos]
  constructor
  · intro h
    have h1 : Real.sqrt (G₁₁ * G₁₂) ≤ G₁₂ := by nlinarith
    have hsq : Real.sqrt (G₁₁ * G₁₂) ^ 2 ≤ G₁₂ ^ 2 := pow_le_pow_left₀ hsqrt_pos.le h1 2
    rw [Real.sq_sqrt (mul_pos hG₁₁ hG₁₂).le] at hsq
    nlinarith
  · intro h
    have hsq : Real.sqrt (G₁₁ * G₁₂) ^ 2 ≤ G₁₂ ^ 2 := by
      rw [Real.sq_sqrt (mul_pos hG₁₁ hG₁₂).le]; nlinarith
    nlinarith [le_of_sq_le_sq hsq hG₁₂.le]

theorem optP12Unclamped_pos_iff (Rtarget : ℝ) {G₁₁ G₁₂ σSq : ℝ}
    (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hσ : 0 < σSq) :
    0 < optP12Unclamped Rtarget G₁₁ G₁₂ σSq ↔ G₁₁ < G₁₂ := by
  rw [optP12Unclamped_def]
  have hsqrt_pos : 0 < Real.sqrt (G₁₁ * G₁₂) := Real.sqrt_pos.mpr (mul_pos hG₁₁ hG₁₂)
  have hpow_pos : 0 < (2 : ℝ) ^ Rtarget := Real.rpow_pos_of_pos zero_lt_two _
  rw [mul_pos_iff_of_pos_left hσ, sub_pos, div_lt_div_iff₀ hG₁₂ hsqrt_pos]
  constructor
  · intro h
    have h1 : Real.sqrt (G₁₁ * G₁₂) < G₁₂ := by nlinarith
    have hsq : Real.sqrt (G₁₁ * G₁₂) ^ 2 < G₁₂ ^ 2 :=
      pow_lt_pow_left₀ h1 hsqrt_pos.le (by norm_num)
    rw [Real.sq_sqrt (mul_pos hG₁₁ hG₁₂).le] at hsq
    nlinarith
  · intro h
    have hsq : Real.sqrt (G₁₁ * G₁₂) ^ 2 < G₁₂ ^ 2 := by
      rw [Real.sq_sqrt (mul_pos hG₁₁ hG₁₂).le]; nlinarith
    nlinarith [lt_of_pow_lt_pow_left₀ 2 hG₁₂.le hsq]

theorem fC1Reduced_optUnclamped_eq_zero (Rtarget : ℝ) {G₁₁ G₁₂ σSq : ℝ}
    (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hσ : 0 < σSq) :
    fC1Reduced Rtarget G₁₁ G₁₂ σSq
      (optP11Unclamped Rtarget G₁₁ G₁₂ σSq, optP12Unclamped Rtarget G₁₁ G₁₂ σSq) = 0 := by
  rw [fC1Reduced_def, optP11Unclamped_def, optP12Unclamped_def, interferenceTerm_def]
  have hpow_pos : 0 < (2 : ℝ) ^ Rtarget := Real.rpow_pos_of_pos zero_lt_two _
  have hsqrt_pos : 0 < Real.sqrt (G₁₁ * G₁₂) := Real.sqrt_pos.mpr (mul_pos hG₁₁ hG₁₂)
  have h1 : 1 + σSq * ((2 : ℝ) ^ Rtarget / Real.sqrt (G₁₁ * G₁₂) - 1 / G₁₁) * G₁₁ / σSq =
      (2 : ℝ) ^ Rtarget * G₁₁ / Real.sqrt (G₁₁ * G₁₂) := by
    field_simp [hG₁₁.ne', hσ.ne', hsqrt_pos.ne']; ring
  have h2 : 1 + σSq * ((2 : ℝ) ^ Rtarget / Real.sqrt (G₁₁ * G₁₂) - (2 : ℝ) ^ Rtarget / G₁₂) *
      G₁₂ / (σSq * (2 : ℝ) ^ Rtarget) = G₁₂ / Real.sqrt (G₁₁ * G₁₂) := by
    field_simp [hG₁₂.ne', hσ.ne', hpow_pos.ne', hsqrt_pos.ne']; ring
  have h1_pos : 0 < (2 : ℝ) ^ Rtarget * G₁₁ / Real.sqrt (G₁₁ * G₁₂) := by positivity
  have h2_pos : 0 < G₁₂ / Real.sqrt (G₁₁ * G₁₂) := by positivity
  have hprod : ((2 : ℝ) ^ Rtarget * G₁₁ / Real.sqrt (G₁₁ * G₁₂)) * (G₁₂ / Real.sqrt (G₁₁ * G₁₂)) =
      (2 : ℝ) ^ Rtarget := by
    have hsq : Real.sqrt (G₁₁ * G₁₂) * Real.sqrt (G₁₁ * G₁₂) = G₁₁ * G₁₂ :=
      Real.mul_self_sqrt (mul_pos hG₁₁ hG₁₂).le
    field_simp [hsqrt_pos.ne']
    nlinarith [hsq]
  rw [h1, h2, ← Real.logb_mul h1_pos.ne' h2_pos.ne', hprod,
    Real.logb_rpow zero_lt_two (by norm_num), sub_self]

theorem totalRateU1_optUnclamped (Rtarget : ℝ) {G₁₁ G₁₂ G₂₂ σSq : ℝ}
    (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hG₂₂ : G₂₂ ≠ 0) (hσ : 0 < σSq) :
    totalRateU1 (optP11Unclamped Rtarget G₁₁ G₁₂ σSq) (optP12Unclamped Rtarget G₁₁ G₁₂ σSq)
      (optP22 Rtarget G₂₂ σSq) G₁₁ G₁₂ G₂₂ σSq = Rtarget := by
  have h0 := fC1Reduced_optUnclamped_eq_zero Rtarget hG₁₁ hG₁₂ hσ
  rw [fC1Reduced_eq_fC1 _ _ _ _ _ _ hG₂₂, fC1_def] at h0
  linarith

/-- Complete KKT verification for the interior solution $(\lambda^*, P_{1,1}^*, P_{1,2}^*)$:
strict positivity of $\lambda^*$, strict positivity of $(P_{1,1}^*, P_{1,2}^*)$ when
$G_{1,1} < G_{1,2} < 2^{2R} G_{1,1}$, exact stationarity of both partial derivatives of the
Lagrangian, active rate constraint $f_{C1,\mathrm{red}} = 0$, and complementary slackness. -/
theorem kkt_optUnclamped (Rtarget : ℝ) {G₁₁ G₁₂ σSq : ℝ}
    (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hσ : 0 < σSq)
    (hlow : G₁₁ < G₁₂) (hhigh : G₁₂ < (2 : ℝ) ^ (2 * Rtarget) * G₁₁) :
    0 < optLambda Rtarget G₁₁ G₁₂ σSq ∧
      0 < optP11Unclamped Rtarget G₁₁ G₁₂ σSq ∧
      0 < optP12Unclamped Rtarget G₁₁ G₁₂ σSq ∧
      HasDerivAt (fun x ↦ lagrangianU1 Rtarget G₁₁ G₁₂ σSq
          (optLambda Rtarget G₁₁ G₁₂ σSq) x (optP12Unclamped Rtarget G₁₁ G₁₂ σSq))
        0 (optP11Unclamped Rtarget G₁₁ G₁₂ σSq) ∧
      HasDerivAt (fun y ↦ lagrangianU1 Rtarget G₁₁ G₁₂ σSq
          (optLambda Rtarget G₁₁ G₁₂ σSq) (optP11Unclamped Rtarget G₁₁ G₁₂ σSq) y)
        0 (optP12Unclamped Rtarget G₁₁ G₁₂ σSq) ∧
      fC1Reduced Rtarget G₁₁ G₁₂ σSq
        (optP11Unclamped Rtarget G₁₁ G₁₂ σSq, optP12Unclamped Rtarget G₁₁ G₁₂ σSq) = 0 ∧
      optLambda Rtarget G₁₁ G₁₂ σSq * fC1Reduced Rtarget G₁₁ G₁₂ σSq
        (optP11Unclamped Rtarget G₁₁ G₁₂ σSq, optP12Unclamped Rtarget G₁₁ G₁₂ σSq) = 0 := by
  have hP₁₁_pos := (optP11Unclamped_pos_iff Rtarget hG₁₁ hG₁₂ hσ).mpr hhigh
  have hP₁₂_pos := (optP12Unclamped_pos_iff Rtarget hG₁₁ hG₁₂ hσ).mpr hlow
  have hlam_pos := optLambda_pos Rtarget hG₁₁ hG₁₂ hσ
  have hI_pos := interferenceTerm_pos Rtarget hσ
  have h1_pos : 0 < 1 + optP11Unclamped Rtarget G₁₁ G₁₂ σSq * G₁₁ / σSq := by positivity
  have h2_pos : 0 <
      1 + optP12Unclamped Rtarget G₁₁ G₁₂ σSq * G₁₂ / interferenceTerm Rtarget σSq := by
    positivity
  have hd1 := hasDerivAt_lagrangianU1_left Rtarget G₁₁ G₁₂ σSq
    (optLambda Rtarget G₁₁ G₁₂ σSq) (optP11Unclamped Rtarget G₁₁ G₁₂ σSq)
    (optP12Unclamped Rtarget G₁₁ G₁₂ σSq) hσ.ne' h1_pos.ne'
  have hd2 := hasDerivAt_lagrangianU1_right Rtarget G₁₁ G₁₂ σSq
    (optLambda Rtarget G₁₁ G₁₂ σSq) (optP11Unclamped Rtarget G₁₁ G₁₂ σSq)
    (optP12Unclamped Rtarget G₁₁ G₁₂ σSq) hσ h2_pos.ne'
  have hden1 : σSq + optP11Unclamped Rtarget G₁₁ G₁₂ σSq * G₁₁ ≠ 0 := by positivity
  have hden2 :
      interferenceTerm Rtarget σSq + optP12Unclamped Rtarget G₁₁ G₁₂ σSq * G₁₂ ≠ 0 := by
    positivity
  rw [(lagrangianU1_stationarity_left_iff hG₁₁.ne' hden1).mpr
    (optP11Unclamped_eq_stationarity Rtarget hG₁₁ hG₁₂ hσ)] at hd1
  rw [(lagrangianU1_stationarity_right_iff hG₁₂.ne' hden2).mpr
    (optP12Unclamped_eq_stationarity Rtarget hG₁₁ hG₁₂ hσ)] at hd2
  have hactive := fC1Reduced_optUnclamped_eq_zero Rtarget hG₁₁ hG₁₂ hσ
  refine ⟨hlam_pos, hP₁₁_pos, hP₁₂_pos, hd1, hd2, hactive, by rw [hactive, mul_zero]⟩

/-! ### Clamped Optimal Powers and Full Three-Regime Global Optimality -/

/-- True nonnegative optimal User-1 slot-1 power across all three channel regimes:
TDMA ($G_{1,2} \le G_{1,1}$), interior Hybrid NOMA ($G_{1,1} < G_{1,2} \le 2^{2R} G_{1,1}$),
and pure slot-2 NOMA ($2^{2R} G_{1,1} < G_{1,2}$). -/
noncomputable def optP11Clamped (Rtarget G₁₁ G₁₂ σSq : ℝ) : ℝ :=
  if G₁₂ ≤ G₁₁ then omaPowerU1 Rtarget G₁₁ σSq
  else if G₁₂ ≤ (2 : ℝ) ^ (2 * Rtarget) * G₁₁ then optP11Unclamped Rtarget G₁₁ G₁₂ σSq
  else 0

theorem optP11Clamped_def (Rtarget G₁₁ G₁₂ σSq : ℝ) :
    optP11Clamped Rtarget G₁₁ G₁₂ σSq =
      if G₁₂ ≤ G₁₁ then omaPowerU1 Rtarget G₁₁ σSq
      else if G₁₂ ≤ (2 : ℝ) ^ (2 * Rtarget) * G₁₁ then optP11Unclamped Rtarget G₁₁ G₁₂ σSq
      else 0 := by
  unfold optP11Clamped; rfl

/-- True nonnegative optimal User-1 slot-2 power across all three channel regimes. -/
noncomputable def optP12Clamped (Rtarget G₁₁ G₁₂ σSq : ℝ) : ℝ :=
  if G₁₂ ≤ G₁₁ then 0
  else if G₁₂ ≤ (2 : ℝ) ^ (2 * Rtarget) * G₁₁ then optP12Unclamped Rtarget G₁₁ G₁₂ σSq
  else σSq * (2 : ℝ) ^ Rtarget * ((2 : ℝ) ^ Rtarget - 1) / G₁₂

theorem optP12Clamped_def (Rtarget G₁₁ G₁₂ σSq : ℝ) :
    optP12Clamped Rtarget G₁₁ G₁₂ σSq =
      if G₁₂ ≤ G₁₁ then 0
      else if G₁₂ ≤ (2 : ℝ) ^ (2 * Rtarget) * G₁₁ then optP12Unclamped Rtarget G₁₁ G₁₂ σSq
      else σSq * (2 : ℝ) ^ Rtarget * ((2 : ℝ) ^ Rtarget - 1) / G₁₂ := by
  unfold optP12Clamped; rfl

/-- Total Hybrid NOMA transmit power under the true nonnegative clamped optimum. -/
noncomputable def optHybridTotalPower (Rtarget G₁₁ G₁₂ G₂₂ σSq : ℝ) : ℝ :=
  hybridTotalPower (optP11Clamped Rtarget G₁₁ G₁₂ σSq) (optP12Clamped Rtarget G₁₁ G₁₂ σSq)
    (optP22 Rtarget G₂₂ σSq)

theorem optHybridTotalPower_def (Rtarget G₁₁ G₁₂ G₂₂ σSq : ℝ) :
    optHybridTotalPower Rtarget G₁₁ G₁₂ G₂₂ σSq =
      hybridTotalPower (optP11Clamped Rtarget G₁₁ G₁₂ σSq) (optP12Clamped Rtarget G₁₁ G₁₂ σSq)
        (optP22 Rtarget G₂₂ σSq) := by
  unfold optHybridTotalPower; rfl

/-- Total transmit power evaluated at the unclamped closed-form expressions. -/
noncomputable def optHybridTotalPowerUnclamped (Rtarget G₁₁ G₁₂ G₂₂ σSq : ℝ) : ℝ :=
  hybridTotalPower (optP11Unclamped Rtarget G₁₁ G₁₂ σSq) (optP12Unclamped Rtarget G₁₁ G₁₂ σSq)
    (optP22 Rtarget G₂₂ σSq)

theorem optHybridTotalPowerUnclamped_def (Rtarget G₁₁ G₁₂ G₂₂ σSq : ℝ) :
    optHybridTotalPowerUnclamped Rtarget G₁₁ G₁₂ G₂₂ σSq =
      hybridTotalPower (optP11Unclamped Rtarget G₁₁ G₁₂ σSq)
        (optP12Unclamped Rtarget G₁₁ G₁₂ σSq) (optP22 Rtarget G₂₂ σSq) := by
  unfold optHybridTotalPowerUnclamped; rfl

theorem optP11Clamped_of_le (Rtarget G₁₁ G₁₂ σSq : ℝ) (hle : G₁₂ ≤ G₁₁) :
    optP11Clamped Rtarget G₁₁ G₁₂ σSq = omaPowerU1 Rtarget G₁₁ σSq := by
  rw [optP11Clamped_def, ite_eq_left_iff]; exact fun h ↦ (h hle).elim

theorem optP12Clamped_of_le (Rtarget G₁₁ G₁₂ σSq : ℝ) (hle : G₁₂ ≤ G₁₁) :
    optP12Clamped Rtarget G₁₁ G₁₂ σSq = 0 := by
  rw [optP12Clamped_def, ite_eq_left_iff]; exact fun h ↦ (h hle).elim

theorem optP11Clamped_of_interior (Rtarget : ℝ) {G₁₁ G₁₂ : ℝ} (σSq : ℝ)
    (hG₁₁ : 0 < G₁₁) (hlow : G₁₁ ≤ G₁₂) (hhigh : G₁₂ ≤ (2 : ℝ) ^ (2 * Rtarget) * G₁₁) :
    optP11Clamped Rtarget G₁₁ G₁₂ σSq = optP11Unclamped Rtarget G₁₁ G₁₂ σSq := by
  rw [optP11Clamped_def]
  by_cases h1 : G₁₂ ≤ G₁₁
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim), le_antisymm h1 hlow, omaPowerU1_def,
      optP11Unclamped_def, Real.sqrt_mul_self hG₁₁.le]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim), ite_eq_left_iff.mpr (fun h ↦ (h hhigh).elim)]

theorem optP12Clamped_of_interior (Rtarget : ℝ) {G₁₁ G₁₂ : ℝ} (σSq : ℝ)
    (hG₁₁ : 0 < G₁₁) (hlow : G₁₁ ≤ G₁₂) (hhigh : G₁₂ ≤ (2 : ℝ) ^ (2 * Rtarget) * G₁₁) :
    optP12Clamped Rtarget G₁₁ G₁₂ σSq = optP12Unclamped Rtarget G₁₁ G₁₂ σSq := by
  rw [optP12Clamped_def]
  by_cases h1 : G₁₂ ≤ G₁₁
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim), le_antisymm h1 hlow, optP12Unclamped_def,
      Real.sqrt_mul_self hG₁₁.le]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim), ite_eq_left_iff.mpr (fun h ↦ (h hhigh).elim)]

private lemma sqrt_rpow_two_mul_self {Rtarget G₁₁ : ℝ} (hG₁₁ : 0 < G₁₁) :
    Real.sqrt (G₁₁ * ((2 : ℝ) ^ (2 * Rtarget) * G₁₁)) = (2 : ℝ) ^ Rtarget * G₁₁ := by
  have hpow_nn : 0 ≤ (2 : ℝ) ^ Rtarget := (Real.rpow_pos_of_pos zero_lt_two _).le
  have hpow_sq : (2 : ℝ) ^ (2 * Rtarget) = ((2 : ℝ) ^ Rtarget) ^ 2 := by
    rw [mul_comm, Real.rpow_mul (by norm_num)]; norm_num
  rw [hpow_sq, show G₁₁ * (((2 : ℝ) ^ Rtarget) ^ 2 * G₁₁) = ((2 : ℝ) ^ Rtarget * G₁₁) ^ 2 by ring,
    Real.sqrt_sq (mul_nonneg hpow_nn hG₁₁.le)]

private lemma eq_zero_of_rpow_two_mul_le_one {Rtarget : ℝ} (hR : 0 ≤ Rtarget)
    (hle : (2 : ℝ) ^ (2 * Rtarget) ≤ 1) : Rtarget = 0 := by
  by_contra hne
  have hz : 0 < 2 * Rtarget := by linarith [lt_of_le_of_ne hR (Ne.symm hne)]
  have hlt := Real.one_lt_rpow one_lt_two hz
  linarith

theorem optP11Clamped_of_gt (Rtarget : ℝ) {G₁₁ G₁₂ : ℝ} (σSq : ℝ)
    (hR : 0 ≤ Rtarget) (hG₁₁ : 0 < G₁₁) (hhigh : (2 : ℝ) ^ (2 * Rtarget) * G₁₁ ≤ G₁₂) :
    optP11Clamped Rtarget G₁₁ G₁₂ σSq = 0 := by
  rw [optP11Clamped_def]
  split_ifs with h1 h2
  · have hpow_le : (2 : ℝ) ^ (2 * Rtarget) * G₁₁ ≤ G₁₁ := hhigh.trans h1
    have hpow_one : (2 : ℝ) ^ (2 * Rtarget) ≤ 1 := by nlinarith
    rw [omaPowerU1_def, eq_zero_of_rpow_two_mul_le_one hR hpow_one]
    simp
  · rw [optP11Unclamped_def, le_antisymm h2 hhigh, sqrt_rpow_two_mul_self hG₁₁]
    field_simp [(Real.rpow_pos_of_pos zero_lt_two Rtarget).ne', hG₁₁.ne']; ring
  · rfl

theorem optP12Clamped_of_gt (Rtarget : ℝ) {G₁₁ G₁₂ : ℝ} (σSq : ℝ)
    (hR : 0 ≤ Rtarget) (hG₁₁ : 0 < G₁₁) (hhigh : (2 : ℝ) ^ (2 * Rtarget) * G₁₁ ≤ G₁₂) :
    optP12Clamped Rtarget G₁₁ G₁₂ σSq =
      σSq * (2 : ℝ) ^ Rtarget * ((2 : ℝ) ^ Rtarget - 1) / G₁₂ := by
  rw [optP12Clamped_def]
  split_ifs with h1 h2
  · have hpow_le : (2 : ℝ) ^ (2 * Rtarget) * G₁₁ ≤ G₁₁ := hhigh.trans h1
    have hpow_one : (2 : ℝ) ^ (2 * Rtarget) ≤ 1 := by nlinarith
    rw [eq_zero_of_rpow_two_mul_le_one hR hpow_one]
    simp
  · rw [optP12Unclamped_def, le_antisymm h2 hhigh, sqrt_rpow_two_mul_self hG₁₁]
    have hpow_sq : (2 : ℝ) ^ (2 * Rtarget) = ((2 : ℝ) ^ Rtarget) ^ 2 := by
      rw [mul_comm, Real.rpow_mul (by norm_num)]; norm_num
    rw [hpow_sq]
    field_simp [(Real.rpow_pos_of_pos zero_lt_two Rtarget).ne', hG₁₁.ne']
  · rfl

theorem optP11Clamped_nonneg (Rtarget : ℝ) {G₁₁ G₁₂ σSq : ℝ}
    (hR : 0 ≤ Rtarget) (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hσ : 0 < σSq) :
    0 ≤ optP11Clamped Rtarget G₁₁ G₁₂ σSq := by
  rw [optP11Clamped_def]
  split_ifs with h1 h2
  · rw [omaPowerU1_def]
    exact div_nonneg (mul_nonneg hσ.le (sub_nonneg.mpr (Real.one_le_rpow one_le_two hR))) hG₁₁.le
  · exact (optP11Unclamped_nonneg_iff Rtarget hG₁₁ hG₁₂ hσ).mpr h2
  · exact le_rfl

theorem optP12Clamped_nonneg (Rtarget : ℝ) {G₁₁ G₁₂ σSq : ℝ}
    (hR : 0 ≤ Rtarget) (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hσ : 0 < σSq) :
    0 ≤ optP12Clamped Rtarget G₁₁ G₁₂ σSq := by
  rw [optP12Clamped_def]
  split_ifs with h1 h2
  · exact le_rfl
  · exact (optP12Unclamped_nonneg_iff Rtarget hG₁₁ hG₁₂ hσ).mpr (le_of_not_ge h1)
  · have hpow := Real.one_le_rpow one_le_two hR
    have hpow_pos : 0 < (2 : ℝ) ^ Rtarget := Real.rpow_pos_of_pos zero_lt_two _
    exact div_nonneg (mul_nonneg (mul_nonneg hσ.le hpow_pos.le) (sub_nonneg.mpr hpow)) hG₁₂.le

theorem totalRateU1_optClamped (Rtarget : ℝ) {G₁₁ G₁₂ G₂₂ σSq : ℝ}
    (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hG₂₂ : 0 < G₂₂) (hσ : 0 < σSq) :
    totalRateU1 (optP11Clamped Rtarget G₁₁ G₁₂ σSq) (optP12Clamped Rtarget G₁₁ G₁₂ σSq)
      (optP22 Rtarget G₂₂ σSq) G₁₁ G₁₂ G₂₂ σSq = Rtarget := by
  rw [optP11Clamped_def, optP12Clamped_def]
  split_ifs with h1 h2
  · rw [optP22_eq_omaPowerU2]
    exact (tdma_specialization_of_hybrid_noma hG₁₁ hG₂₂ hσ).1
  · exact totalRateU1_optUnclamped Rtarget hG₁₁ hG₁₂ hG₂₂.ne' hσ
  · rw [totalRateU1_def, rateU1Slot1_def, rateU1Slot2_at_optP22 Rtarget _ _ hG₂₂.ne',
      interferenceTerm_def]
    simp only [zero_mul, zero_div, add_zero, zero_add, Real.logb_one]
    have hpow_pos : 0 < (2 : ℝ) ^ Rtarget := Real.rpow_pos_of_pos zero_lt_two _
    rw [show 1 + σSq * (2 : ℝ) ^ Rtarget * ((2 : ℝ) ^ Rtarget - 1) / G₁₂ * G₁₂ /
        (σSq * (2 : ℝ) ^ Rtarget) = (2 : ℝ) ^ Rtarget by
      field_simp [hG₁₂.ne', hσ.ne', hpow_pos.ne']; ring,
      Real.logb_rpow zero_lt_two (by norm_num)]

theorem totalRateU2_optP22 (Rtarget : ℝ) {G₂₂ σSq : ℝ} (hG₂₂ : 0 < G₂₂) (hσ : 0 < σSq) :
    totalRateU2 (optP22 Rtarget G₂₂ σSq) G₂₂ σSq = Rtarget := by
  rw [totalRateU2_def, rateU2Slot2_optP22 Rtarget hG₂₂.ne' hσ.ne']

private theorem user1_regime1_optimal {Rtarget G₁₁ G₁₂ σSq x y : ℝ}
    (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hσ : 0 < σSq) (hle : G₁₂ ≤ G₁₁)
    (_hx : 0 ≤ x) (hy : 0 ≤ y)
    (hprod : (2 : ℝ) ^ Rtarget ≤ (1 + x * G₁₁ / σSq) *
      (1 + y * G₁₂ / interferenceTerm Rtarget σSq)) :
    omaPowerU1 Rtarget G₁₁ σSq ≤ x + y ∧
      (x + y = omaPowerU1 Rtarget G₁₁ σSq → x = omaPowerU1 Rtarget G₁₁ σSq ∧ y = 0) := by
  set S := omaPowerU1 Rtarget G₁₁ σSq
  have hI_pos : 0 < interferenceTerm Rtarget σSq := interferenceTerm_pos Rtarget hσ
  have hpow_pos : 0 < (2 : ℝ) ^ Rtarget := Real.rpow_pos_of_pos zero_lt_two _
  have hS_eq : 1 + S * G₁₁ / σSq = (2 : ℝ) ^ Rtarget := by
    simp only [S, omaPowerU1_def]; field_simp [hG₁₁.ne', hσ.ne']; ring
  have hno_le : ∀ hle_sum : x + y ≤ S, x = S ∧ y = 0 := by
    intro hle_sum
    rcases hy.eq_or_lt with hy0 | hy_pos
    · rw [← hy0] at hprod hle_sum
      simp only [zero_mul, zero_div, add_zero, mul_one] at hprod
      have hdiff : 0 ≤ (x - S) * G₁₁ / σSq := by
        rw [← hS_eq] at hprod
        rw [show (x - S) * G₁₁ / σSq = (1 + x * G₁₁ / σSq) - (1 + S * G₁₁ / σSq) by ring]
        linarith
      have hx_ge : S ≤ x := by
        by_contra hlt
        have hneg : (x - S) * G₁₁ / σSq < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [not_le.mp hlt]) hG₁₁) hσ
        linarith
      exact ⟨le_antisymm (by linarith) hx_ge, hy0.symm⟩
    · exfalso
      have hx_le : x ≤ S - y := by linarith
      have hfac1 : 1 + x * G₁₁ / σSq ≤ (2 : ℝ) ^ Rtarget - y * G₁₁ / σSq := by
        have h1 : x * G₁₁ / σSq ≤ (S - y) * G₁₁ / σSq :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx_le hG₁₁.le) hσ.le
        have h2 : 1 + (S - y) * G₁₁ / σSq = (2 : ℝ) ^ Rtarget - y * G₁₁ / σSq := by
          rw [← hS_eq]; ring
        linarith
      have hfac2_pos : 0 < 1 + y * G₁₂ / interferenceTerm Rtarget σSq := by positivity
      have hbound := mul_le_mul_of_nonneg_right hfac1 hfac2_pos.le
      have hexp : ((2 : ℝ) ^ Rtarget - y * G₁₁ / σSq) *
            (1 + y * G₁₂ / interferenceTerm Rtarget σSq) =
          (2 : ℝ) ^ Rtarget + y * (G₁₂ - G₁₁) / σSq -
            y ^ 2 * G₁₁ * G₁₂ / (σSq * interferenceTerm Rtarget σSq) := by
        rw [interferenceTerm_def]; field_simp [hσ.ne', hpow_pos.ne']; ring
      have hnonpos : y * (G₁₂ - G₁₁) / σSq ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hy (sub_nonpos.mpr hle))
          hσ.le
      have hquad_pos : 0 < y ^ 2 * G₁₁ * G₁₂ / (σSq * interferenceTerm Rtarget σSq) := by
        positivity
      linarith
  refine ⟨?_, fun heq ↦ hno_le heq.le⟩
  by_contra hlt
  have hxy := hno_le (not_le.mp hlt).le
  linarith

private theorem user1_regime2_optimal {Rtarget G₁₁ G₁₂ σSq x y : ℝ}
    (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hσ : 0 < σSq)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hprod : (2 : ℝ) ^ Rtarget ≤ (1 + x * G₁₁ / σSq) *
      (1 + y * G₁₂ / interferenceTerm Rtarget σSq)) :
    optP11Unclamped Rtarget G₁₁ G₁₂ σSq + optP12Unclamped Rtarget G₁₁ G₁₂ σSq ≤ x + y ∧
      (x + y = optP11Unclamped Rtarget G₁₁ G₁₂ σSq + optP12Unclamped Rtarget G₁₁ G₁₂ σSq →
        x = optP11Unclamped Rtarget G₁₁ G₁₂ σSq ∧ y = optP12Unclamped Rtarget G₁₁ G₁₂ σSq) := by
  have hI_pos : 0 < interferenceTerm Rtarget σSq := interferenceTerm_pos Rtarget hσ
  have hpow_pos : 0 < (2 : ℝ) ^ Rtarget := Real.rpow_pos_of_pos zero_lt_two _
  have hsqrt_pos : 0 < Real.sqrt (G₁₁ * G₁₂) := Real.sqrt_pos.mpr (mul_pos hG₁₁ hG₁₂)
  set u := σSq / G₁₁ + x
  set v := interferenceTerm Rtarget σSq / G₁₂ + y
  set C := σSq * (2 : ℝ) ^ Rtarget / Real.sqrt (G₁₁ * G₁₂)
  have hu_pos : 0 < u := by positivity
  have hv_pos : 0 < v := by positivity
  have hC_pos : 0 < C := by positivity
  have hu_eq : u = (1 + x * G₁₁ / σSq) * (σSq / G₁₁) := by
    simp only [u]; field_simp [hG₁₁.ne', hσ.ne']
  have hv_eq : v = (1 + y * G₁₂ / interferenceTerm Rtarget σSq) *
      (interferenceTerm Rtarget σSq / G₁₂) := by
    simp only [v]; field_simp [hG₁₂.ne', hI_pos.ne']
  have hC_sq : C ^ 2 = (2 : ℝ) ^ Rtarget * (σSq / G₁₁ * (interferenceTerm Rtarget σSq / G₁₂)) := by
    simp only [C, interferenceTerm_def]
    have hsq := Real.sq_sqrt (mul_pos hG₁₁ hG₁₂).le
    field_simp [hsqrt_pos.ne', hG₁₁.ne', hG₁₂.ne']; rw [hsq]
  have huv_ge : C ^ 2 ≤ u * v := by
    rw [hC_sq, hu_eq, hv_eq]
    calc (2 : ℝ) ^ Rtarget * (σSq / G₁₁ * (interferenceTerm Rtarget σSq / G₁₂)) ≤
          (1 + x * G₁₁ / σSq) * (1 + y * G₁₂ / interferenceTerm Rtarget σSq) *
            (σSq / G₁₁ * (interferenceTerm Rtarget σSq / G₁₂)) :=
        mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = _ := by ring
  have hsum_ge : 2 * C ≤ u + v :=
    le_of_sq_le_sq (by nlinarith [sq_nonneg (u - v)]) (add_pos hu_pos hv_pos).le
  have hp11_eq : optP11Unclamped Rtarget G₁₁ G₁₂ σSq = C - σSq / G₁₁ := by
    rw [optP11Unclamped_def]; simp only [C]; ring
  have hp12_eq : optP12Unclamped Rtarget G₁₁ G₁₂ σSq =
      C - interferenceTerm Rtarget σSq / G₁₂ := by
    rw [optP12Unclamped_def, interferenceTerm_def]; simp only [C]; ring
  have htot_eq : u + v - 2 * C =
      (x + y) - (optP11Unclamped Rtarget G₁₁ G₁₂ σSq + optP12Unclamped Rtarget G₁₁ G₁₂ σSq) := by
    rw [hp11_eq, hp12_eq]; simp only [u, v]; ring
  refine ⟨by linarith, fun heq ↦ ?_⟩
  have hsum_eq : u + v = 2 * C := by linarith
  have hzero : (u - v) ^ 2 + 4 * (u * v - C ^ 2) = 0 := by
    calc (u - v) ^ 2 + 4 * (u * v - C ^ 2) = (u + v) ^ 2 - (2 * C) ^ 2 := by ring
      _ = 0 := by rw [hsum_eq, sub_self]
  have huv_eq : u = v :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg (u - v)]))
  rw [hp11_eq, hp12_eq]
  simp only [u, v] at hsum_eq huv_eq
  exact ⟨by linarith, by linarith⟩

private theorem user1_regime3_optimal {Rtarget G₁₁ G₁₂ σSq x y : ℝ}
    (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hσ : 0 < σSq)
    (hhigh : (2 : ℝ) ^ (2 * Rtarget) * G₁₁ ≤ G₁₂) (hx : 0 ≤ x) (_hy : 0 ≤ y)
    (hprod : (2 : ℝ) ^ Rtarget ≤ (1 + x * G₁₁ / σSq) *
      (1 + y * G₁₂ / interferenceTerm Rtarget σSq)) :
    σSq * (2 : ℝ) ^ Rtarget * ((2 : ℝ) ^ Rtarget - 1) / G₁₂ ≤ x + y ∧
      (x + y = σSq * (2 : ℝ) ^ Rtarget * ((2 : ℝ) ^ Rtarget - 1) / G₁₂ →
        x = 0 ∧ y = σSq * (2 : ℝ) ^ Rtarget * ((2 : ℝ) ^ Rtarget - 1) / G₁₂) := by
  set S := σSq * (2 : ℝ) ^ Rtarget * ((2 : ℝ) ^ Rtarget - 1) / G₁₂
  have hI_pos : 0 < interferenceTerm Rtarget σSq := interferenceTerm_pos Rtarget hσ
  have hpow_pos : 0 < (2 : ℝ) ^ Rtarget := Real.rpow_pos_of_pos zero_lt_two _
  have hpow2 : (2 : ℝ) ^ (2 * Rtarget) = (2 : ℝ) ^ Rtarget * (2 : ℝ) ^ Rtarget := by
    rw [two_mul, Real.rpow_add zero_lt_two]
  have hS_eq : 1 + S * G₁₂ / interferenceTerm Rtarget σSq = (2 : ℝ) ^ Rtarget := by
    simp only [S, interferenceTerm_def]; field_simp [hG₁₂.ne', hσ.ne', hpow_pos.ne']; ring
  have hno_le : ∀ hle_sum : x + y ≤ S, x = 0 ∧ y = S := by
    intro hle_sum
    rcases hx.eq_or_lt with hx0 | hx_pos
    · rw [← hx0] at hprod hle_sum
      simp only [zero_mul, zero_div, add_zero, one_mul] at hprod
      have hdiff : 0 ≤ (y - S) * G₁₂ / interferenceTerm Rtarget σSq := by
        rw [← hS_eq] at hprod
        rw [show (y - S) * G₁₂ / interferenceTerm Rtarget σSq =
          (1 + y * G₁₂ / interferenceTerm Rtarget σSq) -
            (1 + S * G₁₂ / interferenceTerm Rtarget σSq) by ring]
        linarith
      have hy_ge : S ≤ y := by
        by_contra hlt
        have hneg : (y - S) * G₁₂ / interferenceTerm Rtarget σSq < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [not_le.mp hlt]) hG₁₂) hI_pos
        linarith
      exact ⟨hx0.symm, le_antisymm (by linarith) hy_ge⟩
    · exfalso
      have hy_le : y ≤ S - x := by linarith
      have hfac2 : 1 + y * G₁₂ / interferenceTerm Rtarget σSq ≤
          (2 : ℝ) ^ Rtarget - x * G₁₂ / interferenceTerm Rtarget σSq := by
        have h1 : y * G₁₂ / interferenceTerm Rtarget σSq ≤
            (S - x) * G₁₂ / interferenceTerm Rtarget σSq :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hy_le hG₁₂.le) hI_pos.le
        have h2 : 1 + (S - x) * G₁₂ / interferenceTerm Rtarget σSq =
            (2 : ℝ) ^ Rtarget - x * G₁₂ / interferenceTerm Rtarget σSq := by
          rw [← hS_eq]; ring
        linarith
      have hfac1_pos : 0 < 1 + x * G₁₁ / σSq := by positivity
      have hbound := mul_le_mul_of_nonneg_left hfac2 hfac1_pos.le
      have hexp : (1 + x * G₁₁ / σSq) *
            ((2 : ℝ) ^ Rtarget - x * G₁₂ / interferenceTerm Rtarget σSq) =
          (2 : ℝ) ^ Rtarget + x * ((2 : ℝ) ^ (2 * Rtarget) * G₁₁ - G₁₂) /
              interferenceTerm Rtarget σSq -
            x ^ 2 * G₁₁ * G₁₂ / (σSq * interferenceTerm Rtarget σSq) := by
        rw [interferenceTerm_def, hpow2]; field_simp [hσ.ne', hpow_pos.ne']; ring
      have hnonpos : x * ((2 : ℝ) ^ (2 * Rtarget) * G₁₁ - G₁₂) /
          interferenceTerm Rtarget σSq ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr hhigh))
          hI_pos.le
      have hquad_pos : 0 < x ^ 2 * G₁₁ * G₁₂ / (σSq * interferenceTerm Rtarget σSq) := by
        positivity
      linarith
  refine ⟨?_, fun heq ↦ hno_le heq.le⟩
  by_contra hlt
  have hxy := hno_le (not_le.mp hlt).le
  linarith

/-- Global optimality and uniqueness of the clamped power allocation across all nonnegative
allocations satisfying the target rate constraints in all three channel regimes. -/
theorem optClamped_global_optimal {Rtarget G₁₁ G₁₂ G₂₂ σSq P₁₁ P₁₂ P₂₂ : ℝ}
    (hR : 0 ≤ Rtarget) (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hG₂₂ : 0 < G₂₂) (hσ : 0 < σSq)
    (hP₁₁ : 0 ≤ P₁₁) (hP₁₂ : 0 ≤ P₁₂) (hP₂₂ : 0 ≤ P₂₂)
    (hr1 : Rtarget ≤ totalRateU1 P₁₁ P₁₂ P₂₂ G₁₁ G₁₂ G₂₂ σSq)
    (hr2 : Rtarget ≤ totalRateU2 P₂₂ G₂₂ σSq) :
    optHybridTotalPower Rtarget G₁₁ G₁₂ G₂₂ σSq ≤ hybridTotalPower P₁₁ P₁₂ P₂₂ ∧
      (hybridTotalPower P₁₁ P₁₂ P₂₂ = optHybridTotalPower Rtarget G₁₁ G₁₂ G₂₂ σSq ↔
        P₁₁ = optP11Clamped Rtarget G₁₁ G₁₂ σSq ∧
        P₁₂ = optP12Clamped Rtarget G₁₁ G₁₂ σSq ∧
        P₂₂ = optP22 Rtarget G₂₂ σSq) := by
  rw [totalRateU2_def] at hr2
  have hopt22_nn := optP22_nonneg hR hG₂₂ hσ
  have hopt22_le := optP22_le_of_rateU2_ge hP₂₂ hG₂₂ hσ hr2
  have hr1_at_opt :
      Rtarget ≤ totalRateU1 P₁₁ P₁₂ (optP22 Rtarget G₂₂ σSq) G₁₁ G₁₂ G₂₂ σSq := by
    rw [totalRateU1_def] at hr1 ⊢
    linarith [rateU1Slot2_antitone_P22 hP₁₂ hG₁₂.le hG₂₂ hσ hopt22_nn hopt22_le]
  have hI_pos := interferenceTerm_pos Rtarget hσ
  have hprod : (2 : ℝ) ^ Rtarget ≤ (1 + P₁₁ * G₁₁ / σSq) *
      (1 + P₁₂ * G₁₂ / interferenceTerm Rtarget σSq) := by
    rw [totalRateU1_def, rateU1Slot1_def, rateU1Slot2_at_optP22 _ _ _ hG₂₂.ne'] at hr1_at_opt
    have h1_pos : 0 < 1 + P₁₁ * G₁₁ / σSq := by positivity
    have h2_pos : 0 < 1 + P₁₂ * G₁₂ / interferenceTerm Rtarget σSq := by positivity
    rw [← Real.logb_mul h1_pos.ne' h2_pos.ne'] at hr1_at_opt
    exact (Real.le_logb_iff_rpow_le one_lt_two (mul_pos h1_pos h2_pos)).mp hr1_at_opt
  have hu1_opt : optP11Clamped Rtarget G₁₁ G₁₂ σSq + optP12Clamped Rtarget G₁₁ G₁₂ σSq ≤
      P₁₁ + P₁₂ ∧
      (P₁₁ + P₁₂ = optP11Clamped Rtarget G₁₁ G₁₂ σSq + optP12Clamped Rtarget G₁₁ G₁₂ σSq →
        P₁₁ = optP11Clamped Rtarget G₁₁ G₁₂ σSq ∧
        P₁₂ = optP12Clamped Rtarget G₁₁ G₁₂ σSq) := by
    by_cases h1 : G₁₂ ≤ G₁₁
    · rw [optP11Clamped_of_le _ _ _ _ h1, optP12Clamped_of_le _ _ _ _ h1, add_zero]
      exact user1_regime1_optimal hG₁₁ hG₁₂ hσ h1 hP₁₁ hP₁₂ hprod
    · have h1_gt : G₁₁ ≤ G₁₂ := (not_le.mp h1).le
      by_cases h2 : G₁₂ ≤ (2 : ℝ) ^ (2 * Rtarget) * G₁₁
      · rw [optP11Clamped_of_interior Rtarget σSq hG₁₁ h1_gt h2,
          optP12Clamped_of_interior Rtarget σSq hG₁₁ h1_gt h2]
        exact user1_regime2_optimal hG₁₁ hG₁₂ hσ hP₁₁ hP₁₂ hprod
      · have h2_gt : (2 : ℝ) ^ (2 * Rtarget) * G₁₁ ≤ G₁₂ := (not_le.mp h2).le
        rw [optP11Clamped_of_gt Rtarget σSq hR hG₁₁ h2_gt,
          optP12Clamped_of_gt Rtarget σSq hR hG₁₁ h2_gt, zero_add]
        exact user1_regime3_optimal hG₁₁ hG₁₂ hσ h2_gt hP₁₁ hP₁₂ hprod
  rw [optHybridTotalPower_def, hybridTotalPower_def, hybridTotalPower_def]
  refine ⟨by linarith [hu1_opt.1, hopt22_le], ?_⟩
  constructor
  · intro heq
    have hsum12 : P₁₁ + P₁₂ =
        optP11Clamped Rtarget G₁₁ G₁₂ σSq + optP12Clamped Rtarget G₁₁ G₁₂ σSq := by
      linarith [hu1_opt.1, hopt22_le]
    exact ⟨(hu1_opt.2 hsum12).1, (hu1_opt.2 hsum12).2, by linarith [hu1_opt.1, hopt22_le]⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- In the interior regime $G_{1,1} \le G_{1,2} \le 2^{2R} G_{1,1}$, the closed-form solution
$(P_{1,1}^*, P_{1,2}^*, P_{2,2}^*)$ is nonnegative, achieves the exact target rates, and is the
unique global minimizer of total power over all nonnegative rate-feasible allocations. -/
theorem optUnclamped_global_optimal_interior {Rtarget G₁₁ G₁₂ G₂₂ σSq P₁₁ P₁₂ P₂₂ : ℝ}
    (hR : 0 ≤ Rtarget) (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hG₂₂ : 0 < G₂₂) (hσ : 0 < σSq)
    (hlow : G₁₁ ≤ G₁₂) (hhigh : G₁₂ ≤ (2 : ℝ) ^ (2 * Rtarget) * G₁₁)
    (hP₁₁ : 0 ≤ P₁₁) (hP₁₂ : 0 ≤ P₁₂) (hP₂₂ : 0 ≤ P₂₂)
    (hr1 : Rtarget ≤ totalRateU1 P₁₁ P₁₂ P₂₂ G₁₁ G₁₂ G₂₂ σSq)
    (hr2 : Rtarget ≤ totalRateU2 P₂₂ G₂₂ σSq) :
    0 ≤ optP11Unclamped Rtarget G₁₁ G₁₂ σSq ∧
      0 ≤ optP12Unclamped Rtarget G₁₁ G₁₂ σSq ∧
      0 ≤ optP22 Rtarget G₂₂ σSq ∧
      totalRateU1 (optP11Unclamped Rtarget G₁₁ G₁₂ σSq)
        (optP12Unclamped Rtarget G₁₁ G₁₂ σSq) (optP22 Rtarget G₂₂ σSq) G₁₁ G₁₂ G₂₂ σSq = Rtarget ∧
      totalRateU2 (optP22 Rtarget G₂₂ σSq) G₂₂ σSq = Rtarget ∧
      optHybridTotalPowerUnclamped Rtarget G₁₁ G₁₂ G₂₂ σSq ≤ hybridTotalPower P₁₁ P₁₂ P₂₂ ∧
      (hybridTotalPower P₁₁ P₁₂ P₂₂ = optHybridTotalPowerUnclamped Rtarget G₁₁ G₁₂ G₂₂ σSq ↔
        P₁₁ = optP11Unclamped Rtarget G₁₁ G₁₂ σSq ∧
        P₁₂ = optP12Unclamped Rtarget G₁₁ G₁₂ σSq ∧
        P₂₂ = optP22 Rtarget G₂₂ σSq) := by
  have hopt := optClamped_global_optimal hR hG₁₁ hG₁₂ hG₂₂ hσ hP₁₁ hP₁₂ hP₂₂ hr1 hr2
  have hp11_eq := optP11Clamped_of_interior Rtarget σSq hG₁₁ hlow hhigh
  have hp12_eq := optP12Clamped_of_interior Rtarget σSq hG₁₁ hlow hhigh
  have htot_eq : optHybridTotalPower Rtarget G₁₁ G₁₂ G₂₂ σSq =
      optHybridTotalPowerUnclamped Rtarget G₁₁ G₁₂ G₂₂ σSq := by
    rw [optHybridTotalPower_def, optHybridTotalPowerUnclamped_def, hp11_eq, hp12_eq]
  rw [hp11_eq, hp12_eq, htot_eq] at hopt
  exact ⟨(optP11Unclamped_nonneg_iff Rtarget hG₁₁ hG₁₂ hσ).mpr hhigh,
    (optP12Unclamped_nonneg_iff Rtarget hG₁₁ hG₁₂ hσ).mpr hlow,
    optP22_nonneg hR hG₂₂ hσ,
    totalRateU1_optUnclamped Rtarget hG₁₁ hG₁₂ hG₂₂.ne' hσ,
    totalRateU2_optP22 Rtarget hG₂₂ hσ, hopt.1, hopt.2⟩

theorem optClamped_isPowerFeasible {Rtarget G₁₁ G₁₂ G₂₂ σSq P₁max P₂max : ℝ}
    (hR : 0 ≤ Rtarget) (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hG₂₂ : 0 < G₂₂) (hσ : 0 < σSq)
    (h11max : optP11Clamped Rtarget G₁₁ G₁₂ σSq ≤ P₁max)
    (h12max : optP12Clamped Rtarget G₁₁ G₁₂ σSq ≤ P₁max)
    (h22max : optP22 Rtarget G₂₂ σSq ≤ P₂max) :
    IsPowerFeasible Rtarget G₁₁ G₁₂ G₂₂ σSq P₁max P₂max
      (optP11Clamped Rtarget G₁₁ G₁₂ σSq)
      (optP12Clamped Rtarget G₁₁ G₁₂ σSq)
      (optP22 Rtarget G₂₂ σSq) := by
  rw [isPowerFeasible_iff]
  refine ⟨optP11Clamped_nonneg Rtarget hR hG₁₁ hG₁₂ hσ, h11max,
    optP12Clamped_nonneg Rtarget hR hG₁₁ hG₁₂ hσ, h12max,
    optP22_nonneg hR hG₂₂ hσ, h22max, ?_, ?_⟩
  · rw [totalRateU1_optClamped Rtarget hG₁₁ hG₁₂ hG₂₂ hσ]
  · rw [totalRateU2_optP22 Rtarget hG₂₂ hσ]

theorem optClamped_global_optimal_isPowerFeasible
    {Rtarget G₁₁ G₁₂ G₂₂ σSq P₁max P₂max P₁₁ P₁₂ P₂₂ : ℝ}
    (hR : 0 ≤ Rtarget) (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hG₂₂ : 0 < G₂₂) (hσ : 0 < σSq)
    (hfeas : IsPowerFeasible Rtarget G₁₁ G₁₂ G₂₂ σSq P₁max P₂max P₁₁ P₁₂ P₂₂) :
    optHybridTotalPower Rtarget G₁₁ G₁₂ G₂₂ σSq ≤ hybridTotalPower P₁₁ P₁₂ P₂₂ ∧
      (hybridTotalPower P₁₁ P₁₂ P₂₂ = optHybridTotalPower Rtarget G₁₁ G₁₂ G₂₂ σSq ↔
        P₁₁ = optP11Clamped Rtarget G₁₁ G₁₂ σSq ∧
        P₁₂ = optP12Clamped Rtarget G₁₁ G₁₂ σSq ∧
        P₂₂ = optP22 Rtarget G₂₂ σSq) := by
  rw [isPowerFeasible_iff] at hfeas
  rcases hfeas with ⟨hP₁₁, _, hP₁₂, _, hP₂₂, _, hr1, hr2⟩
  exact optClamped_global_optimal hR hG₁₁ hG₁₂ hG₂₂ hσ hP₁₁ hP₁₂ hP₂₂ hr1 hr2

theorem optUnclamped_global_optimal_isPowerFeasible_interior
    {Rtarget G₁₁ G₁₂ G₂₂ σSq P₁max P₂max P₁₁ P₁₂ P₂₂ : ℝ}
    (hR : 0 ≤ Rtarget) (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hG₂₂ : 0 < G₂₂) (hσ : 0 < σSq)
    (hlow : G₁₁ ≤ G₁₂) (hhigh : G₁₂ ≤ (2 : ℝ) ^ (2 * Rtarget) * G₁₁)
    (h11max : optP11Unclamped Rtarget G₁₁ G₁₂ σSq ≤ P₁max)
    (h12max : optP12Unclamped Rtarget G₁₁ G₁₂ σSq ≤ P₁max)
    (h22max : optP22 Rtarget G₂₂ σSq ≤ P₂max)
    (hfeas : IsPowerFeasible Rtarget G₁₁ G₁₂ G₂₂ σSq P₁max P₂max P₁₁ P₁₂ P₂₂) :
    IsPowerFeasible Rtarget G₁₁ G₁₂ G₂₂ σSq P₁max P₂max
      (optP11Unclamped Rtarget G₁₁ G₁₂ σSq)
      (optP12Unclamped Rtarget G₁₁ G₁₂ σSq)
      (optP22 Rtarget G₂₂ σSq) ∧
      optHybridTotalPowerUnclamped Rtarget G₁₁ G₁₂ G₂₂ σSq ≤ hybridTotalPower P₁₁ P₁₂ P₂₂ ∧
      (hybridTotalPower P₁₁ P₁₂ P₂₂ = optHybridTotalPowerUnclamped Rtarget G₁₁ G₁₂ G₂₂ σSq ↔
        P₁₁ = optP11Unclamped Rtarget G₁₁ G₁₂ σSq ∧
        P₁₂ = optP12Unclamped Rtarget G₁₁ G₁₂ σSq ∧
        P₂₂ = optP22 Rtarget G₂₂ σSq) := by
  have hcl : IsPowerFeasible Rtarget G₁₁ G₁₂ G₂₂ σSq P₁max P₂max
      (optP11Clamped Rtarget G₁₁ G₁₂ σSq)
      (optP12Clamped Rtarget G₁₁ G₁₂ σSq)
      (optP22 Rtarget G₂₂ σSq) :=
    optClamped_isPowerFeasible hR hG₁₁ hG₁₂ hG₂₂ hσ
      (by rw [optP11Clamped_of_interior Rtarget σSq hG₁₁ hlow hhigh]; exact h11max)
      (by rw [optP12Clamped_of_interior Rtarget σSq hG₁₁ hlow hhigh]; exact h12max)
      h22max
  rw [optP11Clamped_of_interior Rtarget σSq hG₁₁ hlow hhigh,
    optP12Clamped_of_interior Rtarget σSq hG₁₁ hlow hhigh] at hcl
  rw [isPowerFeasible_iff] at hfeas
  rcases hfeas with ⟨hP₁₁, _, hP₁₂, _, hP₂₂, _, hr1, hr2⟩
  have hopt := optUnclamped_global_optimal_interior hR hG₁₁ hG₁₂ hG₂₂ hσ hlow hhigh
    hP₁₁ hP₁₂ hP₂₂ hr1 hr2
  exact ⟨hcl, hopt.2.2.2.2.2⟩

/-! ### Boundary Counterexamples for Unclamped Closed-Form Formulas -/

theorem optP12Unclamped_neg_of_lt (Rtarget : ℝ) {G₁₁ G₁₂ σSq : ℝ}
    (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hσ : 0 < σSq) (hlt : G₁₂ < G₁₁) :
    optP12Unclamped Rtarget G₁₁ G₁₂ σSq < 0 := by
  by_contra hle
  linarith [(optP12Unclamped_nonneg_iff Rtarget hG₁₁ hG₁₂ hσ).mp (not_lt.mp hle)]

theorem optP11Unclamped_neg_of_gt (Rtarget : ℝ) {G₁₁ G₁₂ σSq : ℝ}
    (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hσ : 0 < σSq)
    (hgt : (2 : ℝ) ^ (2 * Rtarget) * G₁₁ < G₁₂) :
    optP11Unclamped Rtarget G₁₁ G₁₂ σSq < 0 := by
  by_contra hle
  linarith [(optP11Unclamped_nonneg_iff Rtarget hG₁₁ hG₁₂ hσ).mp (not_lt.mp hle)]

/-- Explicit counterexample showing that when $G_{1,2} < G_{1,1}$, the unclamped closed-form
expression for $P_{1,2}^*$ is strictly negative and therefore violates nonnegativity feasibility,
whereas the clamped solution remains feasible and strictly optimal. -/
theorem counterexample_optP12Unclamped_neg :
    optP12Unclamped 1 4 1 1 = -1 ∧
      optP12Unclamped 1 4 1 1 < 0 ∧
      ¬ IsPowerFeasible 1 4 1 1 1 10 10
        (optP11Unclamped 1 4 1 1) (optP12Unclamped 1 4 1 1) (optP22 1 1 1) ∧
      IsPowerFeasible 1 4 1 1 1 10 10
        (optP11Clamped 1 4 1 1) (optP12Clamped 1 4 1 1) (optP22 1 1 1) := by
  have hp12 : optP12Unclamped 1 4 1 1 = -1 := by
    rw [optP12Unclamped_def,
      show Real.sqrt (4 * 1 : ℝ) = 2 by
        rw [mul_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    norm_num
  have hfeas : IsPowerFeasible 1 4 1 1 1 10 10
      (optP11Clamped 1 4 1 1) (optP12Clamped 1 4 1 1) (optP22 1 1 1) := by
    refine optClamped_isPowerFeasible (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ ?_ ?_
    · rw [optP11Clamped_of_le _ _ _ _ (by norm_num), omaPowerU1_def]; norm_num
    · rw [optP12Clamped_of_le _ _ _ _ (by norm_num)]; norm_num
    · rw [optP22_def]; norm_num
  refine ⟨hp12, by linarith, ?_, hfeas⟩
  rw [isPowerFeasible_iff]
  intro hbad; linarith [hbad.2.2.1]

/-- Explicit counterexample showing that when $G_{1,2} > 2^{2R} G_{1,1}$, the unclamped closed-form
expression for $P_{1,1}^*$ is strictly negative and violates nonnegativity feasibility, whereas
the clamped solution remains feasible and strictly optimal. -/
theorem counterexample_optP11Unclamped_neg :
    optP11Unclamped 1 1 9 1 = -(1 / 3) ∧
      optP11Unclamped 1 1 9 1 < 0 ∧
      ¬ IsPowerFeasible 1 1 9 1 1 10 10
        (optP11Unclamped 1 1 9 1) (optP12Unclamped 1 1 9 1) (optP22 1 1 1) ∧
      IsPowerFeasible 1 1 9 1 1 10 10
        (optP11Clamped 1 1 9 1) (optP12Clamped 1 1 9 1) (optP22 1 1 1) := by
  have hp11 : optP11Unclamped 1 1 9 1 = -(1 / 3) := by
    rw [optP11Unclamped_def,
      show Real.sqrt (1 * 9 : ℝ) = 3 by
        rw [one_mul, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    norm_num
  have hfeas : IsPowerFeasible 1 1 9 1 1 10 10
      (optP11Clamped 1 1 9 1) (optP12Clamped 1 1 9 1) (optP22 1 1 1) := by
    have hgt : (2 : ℝ) ^ (2 * (1 : ℝ)) * 1 ≤ 9 := by norm_num
    refine optClamped_isPowerFeasible (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ ?_ ?_
    · rw [optP11Clamped_of_gt 1 1 (by norm_num) (by norm_num) hgt]; norm_num
    · rw [optP12Clamped_of_gt 1 1 (by norm_num) (by norm_num) hgt]; norm_num
    · rw [optP22_def]; norm_num
  refine ⟨hp11, by linarith, ?_, hfeas⟩
  rw [isPowerFeasible_iff]
  intro hbad; linarith [hbad.1]

/-! ### Hybrid NOMA vs. OMA Total-Power Dominance -/

/-- Exact power-saving identity of the unclamped solution relative to OMA:
$P^{\mathrm{OMA}} - P_{\mathrm{unclamped}}^{\mathrm{Hybrid}} =
\sigma^2 2^R \left(\frac{1}{\sqrt{G_{1,1}}} - \frac{1}{\sqrt{G_{1,2}}}\right)^2$. -/
theorem omaTotalPower_sub_optHybridTotalPowerUnclamped_eq (Rtarget : ℝ)
    {G₁₁ G₁₂ G₂₂ σSq : ℝ} (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hG₂₂ : 0 < G₂₂) :
    omaTotalPower Rtarget G₁₁ G₂₂ σSq -
        optHybridTotalPowerUnclamped Rtarget G₁₁ G₁₂ G₂₂ σSq =
      σSq * (2 : ℝ) ^ Rtarget * (1 / Real.sqrt G₁₁ - 1 / Real.sqrt G₁₂) ^ 2 := by
  rw [omaTotalPower_def, omaPowerU1_def, omaPowerU2_def, optHybridTotalPowerUnclamped_def,
    hybridTotalPower_def, optP11Unclamped_def, optP12Unclamped_def, optP22_def,
    Real.sqrt_mul hG₁₁.le G₁₂]
  obtain ⟨s₁, hs₁_pos, hG₁₁_eq, hs₁_eq⟩ :
      ∃ s > 0, G₁₁ = s ^ 2 ∧ Real.sqrt G₁₁ = s :=
    ⟨Real.sqrt G₁₁, Real.sqrt_pos.mpr hG₁₁, (Real.sq_sqrt hG₁₁.le).symm, rfl⟩
  obtain ⟨s₂, hs₂_pos, hG₁₂_eq, hs₂_eq⟩ :
      ∃ s > 0, G₁₂ = s ^ 2 ∧ Real.sqrt G₁₂ = s :=
    ⟨Real.sqrt G₁₂, Real.sqrt_pos.mpr hG₁₂, (Real.sq_sqrt hG₁₂.le).symm, rfl⟩
  rw [hs₁_eq, hs₂_eq, hG₁₁_eq, hG₁₂_eq]
  field_simp [hs₁_pos.ne', hs₂_pos.ne', hG₂₂.ne']
  ring

theorem optHybridTotalPower_eq_omaTotalPower_of_le (Rtarget G₁₁ G₁₂ G₂₂ σSq : ℝ)
    (hle : G₁₂ ≤ G₁₁) :
    optHybridTotalPower Rtarget G₁₁ G₁₂ G₂₂ σSq = omaTotalPower Rtarget G₁₁ G₂₂ σSq := by
  rw [optHybridTotalPower_def, hybridTotalPower_def, optP11Clamped_of_le _ _ _ _ hle,
    optP12Clamped_of_le _ _ _ _ hle, optP22_eq_omaPowerU2, omaTotalPower_def]
  ring

/-- Hybrid NOMA never requires more total transmit power than the OMA baseline. -/
theorem optHybridTotalPower_le_omaTotalPower {Rtarget G₁₁ G₁₂ G₂₂ σSq : ℝ}
    (hR : 0 ≤ Rtarget) (hG₁₁ : 0 < G₁₁) (hG₁₂ : 0 < G₁₂) (hG₂₂ : 0 < G₂₂) (hσ : 0 < σSq) :
    optHybridTotalPower Rtarget G₁₁ G₁₂ G₂₂ σSq ≤ omaTotalPower Rtarget G₁₁ G₂₂ σSq := by
  have htdma := tdma_specialization_of_hybrid_noma (Rtarget := Rtarget) (G₁₂ := G₁₂) hG₁₁ hG₂₂ hσ
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ Rtarget := Real.one_le_rpow one_le_two hR
  have homa1_nn : 0 ≤ omaPowerU1 Rtarget G₁₁ σSq := by
    rw [omaPowerU1_def]; exact div_nonneg (mul_nonneg hσ.le (sub_nonneg.mpr hpow)) hG₁₁.le
  have homa2_nn : 0 ≤ omaPowerU2 Rtarget G₂₂ σSq := by
    rw [omaPowerU2_def]; exact div_nonneg (mul_nonneg hσ.le (sub_nonneg.mpr hpow)) hG₂₂.le
  have hopt := optClamped_global_optimal hR hG₁₁ hG₁₂ hG₂₂ hσ homa1_nn le_rfl homa2_nn
    (by rw [htdma.1]) (by rw [htdma.2])
  rw [← show hybridTotalPower (omaPowerU1 Rtarget G₁₁ σSq) 0 (omaPowerU2 Rtarget G₂₂ σSq) =
    omaTotalPower Rtarget G₁₁ G₂₂ σSq by rw [hybridTotalPower_def, omaTotalPower_def]; ring]
  exact hopt.1

/-- Strict Hybrid NOMA power dominance over OMA whenever $R > 0$ and User 1 enjoys a strictly
stronger channel in slot $T_2$ than in slot $T_1$ ($G_{1,1} < G_{1,2}$). -/
theorem optHybridTotalPower_lt_omaTotalPower {Rtarget G₁₁ G₁₂ G₂₂ σSq : ℝ}
    (hR : 0 < Rtarget) (hG₁₁ : 0 < G₁₁) (hG₂₂ : 0 < G₂₂) (hσ : 0 < σSq)
    (hlt : G₁₁ < G₁₂) :
    optHybridTotalPower Rtarget G₁₁ G₁₂ G₂₂ σSq < omaTotalPower Rtarget G₁₁ G₂₂ σSq := by
  have hG₁₂ : 0 < G₁₂ := hG₁₁.trans hlt
  refine lt_of_le_of_ne (optHybridTotalPower_le_omaTotalPower hR.le hG₁₁ hG₁₂ hG₂₂ hσ) ?_
  intro heq
  have htdma := tdma_specialization_of_hybrid_noma (Rtarget := Rtarget) (G₁₂ := G₁₂) hG₁₁ hG₂₂ hσ
  have hpow : (1 : ℝ) < (2 : ℝ) ^ Rtarget := Real.one_lt_rpow one_lt_two hR
  have homa1_nn : 0 ≤ omaPowerU1 Rtarget G₁₁ σSq := by
    rw [omaPowerU1_def]; exact div_nonneg (mul_nonneg hσ.le (sub_nonneg.mpr hpow.le)) hG₁₁.le
  have homa2_nn : 0 ≤ omaPowerU2 Rtarget G₂₂ σSq := by
    rw [omaPowerU2_def]; exact div_nonneg (mul_nonneg hσ.le (sub_nonneg.mpr hpow.le)) hG₂₂.le
  have hopt := optClamped_global_optimal hR.le hG₁₁ hG₁₂ hG₂₂ hσ homa1_nn le_rfl homa2_nn
    (by rw [htdma.1]) (by rw [htdma.2])
  have htot_eq : hybridTotalPower (omaPowerU1 Rtarget G₁₁ σSq) 0 (omaPowerU2 Rtarget G₂₂ σSq) =
      optHybridTotalPower Rtarget G₁₁ G₁₂ G₂₂ σSq := by
    rw [hybridTotalPower_def, omaTotalPower_def] at *; linarith
  have huniq := (hopt.2.mp htot_eq).2.1
  have hp12_pos : 0 < optP12Clamped Rtarget G₁₁ G₁₂ σSq := by
    by_cases hhigh : G₁₂ ≤ (2 : ℝ) ^ (2 * Rtarget) * G₁₁
    · rw [optP12Clamped_of_interior Rtarget σSq hG₁₁ hlt.le hhigh]
      exact (optP12Unclamped_pos_iff Rtarget hG₁₁ hG₁₂ hσ).mpr hlt
    · rw [optP12Clamped_of_gt Rtarget σSq hR.le hG₁₁ (not_le.mp hhigh).le]
      have hpow_pos : 0 < (2 : ℝ) ^ Rtarget := Real.rpow_pos_of_pos zero_lt_two _
      exact div_pos (mul_pos (mul_pos hσ hpow_pos) (sub_pos.mpr hpow)) hG₁₂
  linarith

/-- Explicit nontrivial interior channel witness demonstrating feasible Hybrid NOMA power
allocation with strictly positive powers in both slots and strict total-power savings over
OMA ($43/36 < 5/4$, saving $1/18$). -/
theorem exists_nontrivial_hybrid_noma_power_savings :
    ∃ (R G₁₁ G₁₂ G₂₂ σSq P₁max P₂max P₁₁ P₁₂ P₂₂ : ℝ),
      0 < R ∧ 0 < G₁₁ ∧ 0 < G₁₂ ∧ 0 < G₂₂ ∧ 0 < σSq ∧
      G₁₁ < G₁₂ ∧ G₁₂ < (2 : ℝ) ^ (2 * R) * G₁₁ ∧
      0 < P₁₁ ∧ 0 < P₁₂ ∧ 0 < P₂₂ ∧
      P₁₁ = optP11Unclamped R G₁₁ G₁₂ σSq ∧
      P₁₂ = optP12Unclamped R G₁₁ G₁₂ σSq ∧
      P₂₂ = optP22 R G₂₂ σSq ∧
      IsPowerFeasible R G₁₁ G₁₂ G₂₂ σSq P₁max P₂max P₁₁ P₁₂ P₂₂ ∧
      totalRateU1 P₁₁ P₁₂ P₂₂ G₁₁ G₁₂ G₂₂ σSq = R ∧
      totalRateU2 P₂₂ G₂₂ σSq = R ∧
      optHybridTotalPower R G₁₁ G₁₂ G₂₂ σSq = 43 / 36 ∧
      omaTotalPower R G₁₁ G₂₂ σSq = 5 / 4 ∧
      optHybridTotalPower R G₁₁ G₁₂ G₂₂ σSq < omaTotalPower R G₁₁ G₂₂ σSq := by
  refine ⟨1, 4, 9, 1, 1, 2, 2, 1 / 12, 1 / 9, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hsqrt : Real.sqrt (4 * 9 : ℝ) = 6 := by
    rw [show (4 * 9 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp11 : (1 / 12 : ℝ) = optP11Unclamped 1 4 9 1 := by
    rw [optP11Unclamped_def, hsqrt]; norm_num
  have hp12 : (1 / 9 : ℝ) = optP12Unclamped 1 4 9 1 := by
    rw [optP12Unclamped_def, hsqrt]; norm_num
  have hp22 : (1 : ℝ) = optP22 1 1 1 := by rw [optP22_def]; norm_num
  have hp11_cl : optP11Clamped 1 4 9 1 = 1 / 12 := by
    rw [optP11Clamped_of_interior 1 1 (by norm_num) (by norm_num) (by norm_num), ← hp11]
  have hp12_cl : optP12Clamped 1 4 9 1 = 1 / 9 := by
    rw [optP12Clamped_of_interior 1 1 (by norm_num) (by norm_num) (by norm_num), ← hp12]
  have hr1 : totalRateU1 (1 / 12) (1 / 9) 1 4 9 1 1 = 1 := by
    have h := totalRateU1_optUnclamped 1 (G₁₁ := 4) (G₁₂ := 9) (G₂₂ := 1) (σSq := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rwa [← hp11, ← hp12, ← hp22] at h
  have hr2 : totalRateU2 1 1 1 = 1 := by
    have h := totalRateU2_optP22 1 (G₂₂ := 1) (σSq := 1) (by norm_num) (by norm_num)
    rwa [← hp22] at h
  have hfeas : IsPowerFeasible 1 4 9 1 1 2 2 (1 / 12) (1 / 9) 1 := by
    rw [isPowerFeasible_iff]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      hr1.ge, hr2.ge⟩
  have hhyb : optHybridTotalPower 1 4 9 1 1 = 43 / 36 := by
    rw [optHybridTotalPower_def, hybridTotalPower_def, hp11_cl, hp12_cl, ← hp22]; norm_num
  have homa : omaTotalPower 1 4 1 1 = 5 / 4 := by
    rw [omaTotalPower_def, omaPowerU1_def, omaPowerU2_def]; norm_num
  exact ⟨hp11, hp12, hp22, hfeas, hr1, hr2, hhyb, homa, by linarith⟩

end Papers.arxiv_2610_38451
