module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarui Zhang, Wei Feng, Chao Dong, Ning Ge,
   Qihui Wu, "Mission Efficiency Optimization in Low-Altitude Economy: Adaptive Power Allocation
   for Coordinating Heterogeneous Aircraft Swarms", arXiv:2609.39776 (v1),
   https://arxiv.org/abs/2609.39776. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.Optimization.Control.Riccati.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# System Model and Problem Formulation for Mission-Oriented Power Allocation

Compiled definitions, channel-rate approximations, linear quadratic regulator (LQR) rate-cost
lower bounds, and optimization problem formulations (P1) and (P2) from Section II and Section III
of Jiarui Zhang, Wei Feng, Chao Dong, Ning Ge, and Qihui Wu,
*"Mission Efficiency Optimization in Low-Altitude Economy: Adaptive Power Allocation for
Coordinating Heterogeneous Aircraft Swarms"* (`arXiv:2609.39776v1`), proved under standard Lean
axioms.

## Main declarations

- **Channel model and ergodic capacity**:
  `Papers.arxiv_2609_39776.largeScaleGain`, `Papers.arxiv_2609_39776.channelGain`,
  `Papers.arxiv_2609_39776.ergodicCapacity`, `Papers.arxiv_2609_39776.approxCapacityTerm`,
  `Papers.arxiv_2609_39776.approxErgodicCapacity`.
- **Discrete LTI control, Riccati equations, and LQR rate-cost lower bound**:
  `Papers.arxiv_2609_39776.swarmControlAction`, `Papers.arxiv_2609_39776.swarmLtiStep`,
  `Papers.arxiv_2609_39776.lqrFiniteAvgCost`, `Papers.arxiv_2609_39776.lqrAsymptoticCost`,
  `Papers.arxiv_2609_39776.intrinsicEntropyRate`, `Papers.arxiv_2609_39776.noiseEntropyPower`,
  `Papers.arxiv_2609_39776.riccatiGainTerm`, `Papers.arxiv_2609_39776.IsSwarmRiccatiPair`,
  `Papers.arxiv_2609_39776.isSwarmRiccatiPair_iff_riccatiStep`,
  `Papers.arxiv_2609_39776.lqrCostLowerBound`,
  `Papers.arxiv_2609_39776.strictAntiOn_lqrCostLowerBound`.
- **Mission-oriented adaptive power allocation problems (P1) and (P2)**:
  `Papers.arxiv_2609_39776.SwarmDownlink`, `Papers.arxiv_2609_39776.subchannelRate`,
  `Papers.arxiv_2609_39776.totalSubchannelRate`, `Papers.arxiv_2609_39776.IsFeasibleP1`,
  `Papers.arxiv_2609_39776.IsFeasibleP2`,
  `Papers.arxiv_2609_39776.subchannelRate_eq_mul_approx`,
  `Papers.arxiv_2609_39776.lqrCostLowerBound_le_of_rate_le`.

## Source correspondence

Read against `Manuscript.tex` (`arXiv:2609.39776v1`), Section II and the
opening reduction of Section III.

## Formalization Notes

None in Section II; see `README.md#formalization-notes` for Section III formalization notes.
-/

public section

namespace Papers.arxiv_2609_39776

open Filter Matrix MeasureTheory Real Set
open scoped BigOperators Topology

section ChannelModel

/-- Large-scale channel gain `l_k = √(d_k ^ (-γ) * F_k)` from distance `d`, path-loss exponent
`γ`, and shadow fading `F`. -/
noncomputable def largeScaleGain (d γ F : ℝ) : ℝ :=
  Real.sqrt (d ^ (-γ) * F)

lemma largeScaleGain_def (d γ F : ℝ) :
    largeScaleGain d γ F = Real.sqrt (d ^ (-γ) * F) := by
  rfl

@[simp, grind =]
lemma largeScaleGain_apply (d γ F : ℝ) :
    largeScaleGain d γ F = Real.sqrt (d ^ (-γ) * F) := by
  rfl

/-- Squared large-scale gain `(largeScaleGain d γ F) ^ 2 = d ^ (-γ) * F` for positive distance
`0 < d` and nonnegative shadow fading `0 ≤ F`. -/
theorem sq_largeScaleGain {d γ F : ℝ} (hd : 0 < d) (hF : 0 ≤ F) :
    (largeScaleGain d γ F) ^ 2 = d ^ (-γ) * F := by
  rw [largeScaleGain_def]
  exact Real.sq_sqrt (mul_nonneg (Real.rpow_nonneg hd.le _) hF)

/-- Strict positivity of `largeScaleGain d γ F` when `0 < d` and `0 < F`. -/
theorem largeScaleGain_pos {d γ F : ℝ} (hd : 0 < d) (hF : 0 < F) :
    0 < largeScaleGain d γ F := by
  rw [largeScaleGain_def]
  exact Real.sqrt_pos.mpr (mul_pos (Real.rpow_pos_of_pos hd _) hF)

/-- Composite complex channel gain `h_k = s_k * l_k` combining small-scale complex fading `s` and
real large-scale gain `l`. -/
noncomputable def channelGain (s : ℂ) (l : ℝ) : ℂ :=
  s * (l : ℂ)

lemma channelGain_def (s : ℂ) (l : ℝ) :
    channelGain s l = s * (l : ℂ) := by
  rfl

@[simp, grind =]
lemma channelGain_apply (s : ℂ) (l : ℝ) :
    channelGain s l = s * (l : ℂ) := by
  rfl

/-- Squared magnitude `‖channelGain s l‖ ^ 2 = ‖s‖ ^ 2 * l ^ 2`. -/
theorem norm_sq_channelGain (s : ℂ) (l : ℝ) :
    ‖channelGain s l‖ ^ 2 = ‖s‖ ^ 2 * l ^ 2 := by
  rw [channelGain_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Ergodic capacity `C_k = 𝔼[log_2(1 + p_k ‖h_k‖^2 / σ^2)]` with respect to a measure `μ` on the
sample space `Ω`. -/
noncomputable def ergodicCapacity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (h : Ω → ℂ) (σSq p : ℝ) : ℝ :=
  ∫ ω, Real.logb 2 (1 + p * ‖h ω‖ ^ 2 / σSq) ∂μ

lemma ergodicCapacity_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (h : Ω → ℂ) (σSq p : ℝ) :
    ergodicCapacity μ h σSq p = ∫ ω, Real.logb 2 (1 + p * ‖h ω‖ ^ 2 / σSq) ∂μ := by
  rfl

@[simp, grind =]
lemma ergodicCapacity_zero_power {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (h : Ω → ℂ) (σSq : ℝ) :
    ergodicCapacity μ h σSq 0 = 0 := by
  simp [ergodicCapacity_def]

/-- Nonnegativity of `ergodicCapacity μ h σSq p` for positive noise variance `0 < σSq` and
nonnegative transmit power `0 ≤ p`. -/
theorem ergodicCapacity_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (h : Ω → ℂ) {σSq p : ℝ} (hσ : 0 < σSq) (hp : 0 ≤ p) :
    0 ≤ ergodicCapacity μ h σSq p := by
  rw [ergodicCapacity_def]
  refine integral_nonneg fun ω ↦ ?_
  rw [Real.logb]
  refine div_nonneg (Real.log_nonneg ?_) (Real.log_pos one_lt_two).le
  have hfrac : 0 ≤ p * ‖h ω‖ ^ 2 / σSq :=
    div_nonneg (mul_nonneg hp (sq_nonneg _)) hσ.le
  linarith

/-- Auxiliary objective inside the closed-form ergodic-capacity approximation:
`log_2(1 + p_k l_k^2 / (e^{w_k} σ^2)) + (w_k + e^{-w_k} - 1) log_2 e`. -/
noncomputable def approxCapacityTerm (l σSq p w : ℝ) : ℝ :=
  Real.logb 2 (1 + p * l ^ 2 / (Real.exp w * σSq)) +
    (w + Real.exp (-w) - 1) * Real.logb 2 (Real.exp 1)

lemma approxCapacityTerm_def (l σSq p w : ℝ) :
    approxCapacityTerm l σSq p w =
      Real.logb 2 (1 + p * l ^ 2 / (Real.exp w * σSq)) +
        (w + Real.exp (-w) - 1) * Real.logb 2 (Real.exp 1) := by
  rfl

/-- Natural-logarithm representation of `approxCapacityTerm`:
`approxCapacityTerm l σSq p w = (ln(1 + p l^2 / (e^w σ^2)) + (w + e^{-w} - 1)) / ln 2`. -/
theorem approxCapacityTerm_eq_div_log_two (l σSq p w : ℝ) :
    approxCapacityTerm l σSq p w =
      (Real.log (1 + p * l ^ 2 / (Real.exp w * σSq)) + (w + Real.exp (-w) - 1)) /
        Real.log 2 := by
  rw [approxCapacityTerm_def, Real.logb, Real.logb, Real.log_exp]
  ring

/-- Closed-form ergodic-capacity approximation
`C_{k,ap} = inf_{w_k ≥ 0} approxCapacityTerm l_k (σ^2) p_k w_k`. -/
noncomputable def approxErgodicCapacity (l σSq p : ℝ) : ℝ :=
  sInf (approxCapacityTerm l σSq p '' Ici 0)

lemma approxErgodicCapacity_def (l σSq p : ℝ) :
    approxErgodicCapacity l σSq p = sInf (approxCapacityTerm l σSq p '' Ici 0) := by
  rfl

private lemma nonneg_add_exp_neg_sub_one (w : ℝ) :
    0 ≤ w + Real.exp (-w) - 1 := by
  have h := Real.add_one_le_exp (-w)
  linarith

/-- Nonnegativity of `approxCapacityTerm l σSq p w` for nonnegative power `0 ≤ p` and positive
noise variance `0 < σSq`. -/
theorem approxCapacityTerm_nonneg {l σSq p : ℝ} (hσ : 0 < σSq) (hp : 0 ≤ p) (w : ℝ) :
    0 ≤ approxCapacityTerm l σSq p w := by
  rw [approxCapacityTerm_eq_div_log_two]
  refine div_nonneg ?_ (Real.log_pos one_lt_two).le
  have hfrac : 0 ≤ p * l ^ 2 / (Real.exp w * σSq) :=
    div_nonneg (mul_nonneg hp (sq_nonneg l)) (mul_pos (Real.exp_pos w) hσ).le
  have hlog : 0 ≤ Real.log (1 + p * l ^ 2 / (Real.exp w * σSq)) :=
    Real.log_nonneg (by linarith)
  linarith [nonneg_add_exp_neg_sub_one w]

/-- Lower-boundedness of `{approxCapacityTerm l σSq p w | w ≥ 0}` when `0 ≤ p` and `0 < σSq`. -/
theorem bddBelow_approxCapacityTerm {l σSq p : ℝ} (hσ : 0 < σSq) (hp : 0 ≤ p) :
    BddBelow (approxCapacityTerm l σSq p '' Ici 0) :=
  ⟨0, by rintro _ ⟨w, _, rfl⟩; exact approxCapacityTerm_nonneg hσ hp w⟩

/-- For every `w ≥ 0`, `approxErgodicCapacity l σSq p ≤ approxCapacityTerm l σSq p w` when `0 ≤ p`
and `0 < σSq`. -/
theorem approxErgodicCapacity_le {l σSq p w : ℝ} (hσ : 0 < σSq) (hp : 0 ≤ p) (hw : 0 ≤ w) :
    approxErgodicCapacity l σSq p ≤ approxCapacityTerm l σSq p w := by
  rw [approxErgodicCapacity_def]
  exact csInf_le (bddBelow_approxCapacityTerm hσ hp) ⟨w, hw, rfl⟩

end ChannelModel

section ControlAndLQR

/-- Total swarm control action `u = ∑ k, u_k` across orthogonal subchannels. -/
def swarmControlAction {K m : Type*} [Fintype K] (u : K → m → ℝ) : m → ℝ :=
  ∑ k, u k

lemma swarmControlAction_def {K m : Type*} [Fintype K] (u : K → m → ℝ) :
    swarmControlAction u = ∑ k, u k := by
  rfl

@[simp, grind =]
lemma swarmControlAction_apply {K m : Type*} [Fintype K] (u : K → m → ℝ) (j : m) :
    swarmControlAction u j = ∑ k, u k j := by
  rw [swarmControlAction_def]
  exact Finset.sum_apply j Finset.univ u

/-- Single-step discrete linear time-invariant state evolution `x_{i+1} = A x_i + B u_i + v_i`. -/
def swarmLtiStep {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ) (u : m → ℝ) (v : n → ℝ) : n → ℝ :=
  A *ᵥ x + B *ᵥ u + v

lemma swarmLtiStep_def {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ) (u : m → ℝ) (v : n → ℝ) :
    swarmLtiStep A B x u v = A *ᵥ x + B *ᵥ u + v := by
  rfl

@[simp, grind =]
lemma swarmLtiStep_zero_noise {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ) (u : m → ℝ) :
    swarmLtiStep A B x u 0 = A *ᵥ x + B *ᵥ u := by
  simp [swarmLtiStep_def]

/-- Finite-horizon expected average quadratic LQR stage cost
`𝔼[(1 / N) ∑_{i=1}^N (x_i^T Q x_i + u_i^T R u_i)]`. -/
noncomputable def lqrFiniteAvgCost {Ω n m : Type*} [MeasurableSpace Ω] [Fintype n] [Fintype m]
    (μ : Measure Ω) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (x : ℕ → Ω → n → ℝ) (u : ℕ → Ω → m → ℝ) (N : ℕ) : ℝ :=
  ∫ ω, (1 / (N : ℝ)) * ∑ i ∈ Finset.Icc 1 N,
    (x i ω ⬝ᵥ (Q *ᵥ x i ω) + u i ω ⬝ᵥ (R *ᵥ u i ω)) ∂μ

lemma lqrFiniteAvgCost_def {Ω n m : Type*} [MeasurableSpace Ω] [Fintype n] [Fintype m]
    (μ : Measure Ω) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (x : ℕ → Ω → n → ℝ) (u : ℕ → Ω → m → ℝ) (N : ℕ) :
    lqrFiniteAvgCost μ Q R x u N =
      ∫ ω, (1 / (N : ℝ)) * ∑ i ∈ Finset.Icc 1 N,
        (x i ω ⬝ᵥ (Q *ᵥ x i ω) + u i ω ⬝ᵥ (R *ᵥ u i ω)) ∂μ := by
  rfl

/-- Nonnegativity of `lqrFiniteAvgCost` for positive semidefinite state and input weight matrices
`Q` and `R`. -/
theorem lqrFiniteAvgCost_nonneg {Ω n m : Type*} [MeasurableSpace Ω] [Fintype n] [Fintype m]
    (μ : Measure Ω) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (x : ℕ → Ω → n → ℝ) (u : ℕ → Ω → m → ℝ) (N : ℕ) :
    0 ≤ lqrFiniteAvgCost μ Q R x u N := by
  rw [lqrFiniteAvgCost_def]
  refine integral_nonneg fun ω ↦ mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg N)) ?_
  refine Finset.sum_nonneg fun i _ ↦ add_nonneg ?_ ?_
  · simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (x i ω)
  · simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg (u i ω)

/-- Infinite-horizon expected average quadratic LQR cost
`l = limsup_{N → ∞} 𝔼[(1 / N) ∑_{i=1}^N (x_i^T Q x_i + u_i^T R u_i)]`, valued in
`EReal` so unstabilized trajectories with unbounded average cost evaluate to `⊤` (`+∞`). -/
noncomputable def lqrAsymptoticCost {Ω n m : Type*} [MeasurableSpace Ω] [Fintype n] [Fintype m]
    (μ : Measure Ω) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (x : ℕ → Ω → n → ℝ) (u : ℕ → Ω → m → ℝ) : EReal :=
  Filter.limsup (fun N : ℕ ↦ (lqrFiniteAvgCost μ Q R x u N : EReal)) atTop

lemma lqrAsymptoticCost_def {Ω n m : Type*} [MeasurableSpace Ω] [Fintype n] [Fintype m]
    (μ : Measure Ω) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (x : ℕ → Ω → n → ℝ) (u : ℕ → Ω → m → ℝ) :
    lqrAsymptoticCost μ Q R x u =
      Filter.limsup (fun N : ℕ ↦ (lqrFiniteAvgCost μ Q R x u N : EReal)) atTop := by
  rfl

/-- Nonnegativity `0 ≤ lqrAsymptoticCost` when `Q` and `R` are positive semidefinite. -/
theorem lqrAsymptoticCost_nonneg {Ω n m : Type*} [MeasurableSpace Ω] [Fintype n] [Fintype m]
    (μ : Measure Ω) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (x : ℕ → Ω → n → ℝ) (u : ℕ → Ω → m → ℝ) :
    0 ≤ lqrAsymptoticCost μ Q R x u := by
  rw [lqrAsymptoticCost_def]
  exact le_limsup_of_frequently_le <| Filter.Eventually.frequently <|
    Filter.Eventually.of_forall fun N ↦ EReal.coe_nonneg.mpr (lqrFiniteAvgCost_nonneg μ hQ hR x u N)

/-- Intrinsic entropy rate `log_2 |det A|` of a nonsingular state matrix `A`. -/
noncomputable def intrinsicEntropyRate {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : ℝ :=
  Real.logb 2 |A.det|

lemma intrinsicEntropyRate_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    intrinsicEntropyRate A = Real.logb 2 |A.det| := by
  rfl

@[simp, grind =]
lemma intrinsicEntropyRate_one {n : Type*} [Fintype n] [DecidableEq n] :
    intrinsicEntropyRate (1 : Matrix n n ℝ) = 0 := by
  simp [intrinsicEntropyRate_def]

/-- Normalized entropy power `N(v) = (1 / (2 π e)) exp((2 / n) h(v))` for a noise density `f` on a
finite-dimensional Euclidean state space `E`, bridged directly to
`InformationTheory.shannonEntropyPower`. -/
noncomputable def noiseEntropyPower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : E → ℝ) : ℝ :=
  InformationTheory.shannonEntropyPower f / (2 * π * Real.exp 1)

lemma noiseEntropyPower_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : E → ℝ) :
    noiseEntropyPower f = InformationTheory.shannonEntropyPower f / (2 * π * Real.exp 1) := by
  rfl

/-- Explicit differential-entropy formula `N(v) = (1 / (2 π e)) exp((2 / dim E) h(v))` when
`0 < finrank ℝ E`. -/
theorem noiseEntropyPower_eq_exp_shannonDiffEntropy {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 0 < Module.finrank ℝ E) (f : E → ℝ) :
    noiseEntropyPower f =
      (1 / (2 * π * Real.exp 1)) *
        Real.exp (2 / (Module.finrank ℝ E : ℝ) * InformationTheory.shannonDiffEntropy f) := by
  rw [noiseEntropyPower_def, InformationTheory.shannonEntropyPower_of_finrank_pos hdim]
  ring

/-- For an isotropic Gaussian noise density of variance `σ > 0` on a positive-dimensional Euclidean
space, `noiseEntropyPower (isotropicGaussianPDF σ) = σ`. -/
theorem noiseEntropyPower_isotropicGaussianPDF {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {σ : ℝ} (hσ : 0 < σ) (hdim : 0 < Module.finrank ℝ E) :
    noiseEntropyPower (InformationTheory.isotropicGaussianPDF σ : E → ℝ) = σ := by
  rw [noiseEntropyPower_def, InformationTheory.shannonEntropyPower_isotropicGaussianPDF hσ hdim]
  have hpi : (2 * π * Real.exp 1 : ℝ) ≠ 0 := by positivity
  field_simp [hpi]

/-- Riccati gain-Gramian matrix `M = S^T B (R + B^T S B)^{-1} B^T S` appearing in equation
`\label{fangcheng}`. -/
noncomputable def riccatiGainTerm {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (S : Matrix n n ℝ) : Matrix n n ℝ :=
  Sᵀ * B * (Matrix.lqrControlHessian B R S)⁻¹ * Bᵀ * S

lemma riccatiGainTerm_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (S : Matrix n n ℝ) :
    riccatiGainTerm B R S = Sᵀ * B * (Matrix.lqrControlHessian B R S)⁻¹ * Bᵀ * S := by
  rfl

/-- Coupled discrete algebraic Riccati equations: nonsingularity of the
control Hessian `R + B^T S B` together with `S = Q + A^T (S - M) A` and
`M = S^T B (R + B^T S B)^{-1} B^T S`. -/
def IsSwarmRiccatiPair {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (S M : Matrix n n ℝ) : Prop :=
  IsUnit (Matrix.lqrControlHessian B R S) ∧
    S = Q + Aᵀ * (S - M) * A ∧ M = riccatiGainTerm B R S

lemma isSwarmRiccatiPair_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (S M : Matrix n n ℝ) :
    IsSwarmRiccatiPair A B Q R S M ↔
      IsUnit (Matrix.lqrControlHessian B R S) ∧
        S = Q + Aᵀ * (S - M) * A ∧ M = riccatiGainTerm B R S := by
  rfl

@[simp, grind =]
lemma isSwarmRiccatiPair_iff {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {S M : Matrix n n ℝ} :
    IsSwarmRiccatiPair A B Q R S M ↔
      IsUnit (Matrix.lqrControlHessian B R S) ∧
        S = Q + Aᵀ * (S - M) * A ∧ M = riccatiGainTerm B R S := by
  rfl

/-- For symmetric `S`, the coupled Riccati pair `(S, M)` in `\label{fangcheng}` is equivalent to
invertibility of `Matrix.lqrControlHessian B R S` together with the canonical discrete algebraic
Riccati fixed-point equation `Matrix.riccatiStep A B Q R S = S` from
`PaperLib.Optimization.Control.Riccati.Basic`. -/
theorem isSwarmRiccatiPair_iff_riccatiStep {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {S M : Matrix n n ℝ} (hS : S.IsSymm) :
    IsSwarmRiccatiPair A B Q R S M ↔
      IsUnit (Matrix.lqrControlHessian B R S) ∧
        Matrix.riccatiStep A B Q R S = S ∧ M = riccatiGainTerm B R S := by
  have hmul :
      Aᵀ * (S - S * B * (Matrix.lqrControlHessian B R S)⁻¹ * Bᵀ * S) * A =
        Aᵀ * S * A - Aᵀ * S * B * (Matrix.lqrControlHessian B R S)⁻¹ * (Bᵀ * S * A) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  rw [isSwarmRiccatiPair_iff, Matrix.riccatiStep_def]
  constructor
  · rintro ⟨hunit, hS_eq, rfl⟩
    refine ⟨hunit, ?_, rfl⟩
    rw [riccatiGainTerm_def, hS.eq, hmul] at hS_eq
    simpa [add_sub_assoc] using hS_eq.symm
  · rintro ⟨hunit, hstep, rfl⟩
    refine ⟨hunit, ?_, rfl⟩
    rw [riccatiGainTerm_def, hS.eq, hmul, ← add_sub_assoc, hstep]

/-- Kostina–Hassibi rate-constrained LQR cost lower bound:
`n N(v) |det M|^{1/n} / (2^{(2/n)(R - log_2 |det A|)} - 1) + tr(Σ_v S)`. -/
noncomputable def lqrCostLowerBound {n : Type*} [Fintype n] [DecidableEq n]
    (A M CovV S : Matrix n n ℝ) (Nv rate : ℝ) : ℝ :=
  let dim : ℝ := Fintype.card n
  dim * Nv * |M.det| ^ (1 / dim) /
      ((2 : ℝ) ^ ((2 / dim) * (rate - intrinsicEntropyRate A)) - 1) +
    (CovV * S).trace

lemma lqrCostLowerBound_def {n : Type*} [Fintype n] [DecidableEq n]
    (A M CovV S : Matrix n n ℝ) (Nv rate : ℝ) :
    lqrCostLowerBound A M CovV S Nv rate =
      (Fintype.card n : ℝ) * Nv * |M.det| ^ (1 / (Fintype.card n : ℝ)) /
          ((2 : ℝ) ^ ((2 / (Fintype.card n : ℝ)) * (rate - intrinsicEntropyRate A)) - 1) +
        (CovV * S).trace := by
  rfl

/-- Monotone nonincreasing dependence of `lqrCostLowerBound` on the data rate `R` in the
stabilizable rate region `R > log_2 |det A|` for nonsingular `A`. -/
theorem antitoneOn_lqrCostLowerBound {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (M CovV S : Matrix n n ℝ) {Nv : ℝ} (hA : A.det ≠ 0) (hNv : 0 ≤ Nv) :
    AntitoneOn (lqrCostLowerBound A M CovV S Nv) (Ioi (intrinsicEntropyRate A)) := by
  have hdet : 0 < |A.det| := abs_pos.mpr hA
  have hpowA : (2 : ℝ) ^ intrinsicEntropyRate A = |A.det| :=
    Real.rpow_logb two_pos one_lt_two.ne' hdet
  intro r₁ hr₁ r₂ hr₂ hrle
  rw [lqrCostLowerBound_def, lqrCostLowerBound_def]
  have hdim : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnum_nonneg :
      0 ≤ (Fintype.card n : ℝ) * Nv * |M.det| ^ (1 / (Fintype.card n : ℝ)) :=
    mul_nonneg (mul_nonneg hdim.le hNv) (Real.rpow_nonneg (abs_nonneg _) _)
  have hpow₁_gt :
      1 < (2 : ℝ) ^ ((2 / (Fintype.card n : ℝ)) * (r₁ - intrinsicEntropyRate A)) := by
    rw [mul_comm, Real.rpow_mul two_pos.le, Real.rpow_sub two_pos, hpowA]
    exact Real.one_lt_rpow
      ((one_lt_div hdet).mpr (hpowA ▸ Real.rpow_lt_rpow_of_exponent_lt one_lt_two hr₁))
      (div_pos two_pos hdim)
  have hexp_le :
      (2 / (Fintype.card n : ℝ)) * (r₁ - intrinsicEntropyRate A) ≤
        (2 / (Fintype.card n : ℝ)) * (r₂ - intrinsicEntropyRate A) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hrle _) (div_pos two_pos hdim).le
  have hpow_le :
      (2 : ℝ) ^ ((2 / (Fintype.card n : ℝ)) * (r₁ - intrinsicEntropyRate A)) ≤
        (2 : ℝ) ^ ((2 / (Fintype.card n : ℝ)) * (r₂ - intrinsicEntropyRate A)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
  have hden₁_pos :
      0 < (2 : ℝ) ^ ((2 / (Fintype.card n : ℝ)) * (r₁ - intrinsicEntropyRate A)) - 1 :=
    sub_pos.mpr hpow₁_gt
  have hdiv_le :=
    div_le_div_of_nonneg_left hnum_nonneg hden₁_pos (sub_le_sub_right hpow_le 1)
  linarith

/-- Strict decreasing property of `lqrCostLowerBound` on `Ioi (intrinsicEntropyRate A)` whenever
`det A ≠ 0`, `Nv > 0`, and `det M ≠ 0` (`\label{P1b}` → Section III equivalence). -/
theorem strictAntiOn_lqrCostLowerBound {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (M CovV S : Matrix n n ℝ) {Nv : ℝ}
    (hA : A.det ≠ 0) (hNv : 0 < Nv) (hM : M.det ≠ 0) :
    StrictAntiOn (lqrCostLowerBound A M CovV S Nv) (Ioi (intrinsicEntropyRate A)) := by
  have hdet : 0 < |A.det| := abs_pos.mpr hA
  have hpowA : (2 : ℝ) ^ intrinsicEntropyRate A = |A.det| :=
    Real.rpow_logb two_pos one_lt_two.ne' hdet
  intro r₁ hr₁ r₂ hr₂ hrlt
  rw [lqrCostLowerBound_def, lqrCostLowerBound_def]
  have hdim : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnum_pos :
      0 < (Fintype.card n : ℝ) * Nv * |M.det| ^ (1 / (Fintype.card n : ℝ)) :=
    mul_pos (mul_pos hdim hNv) (Real.rpow_pos_of_pos (abs_pos.mpr hM) _)
  have hpow₁_gt :
      1 < (2 : ℝ) ^ ((2 / (Fintype.card n : ℝ)) * (r₁ - intrinsicEntropyRate A)) := by
    rw [mul_comm, Real.rpow_mul two_pos.le, Real.rpow_sub two_pos, hpowA]
    exact Real.one_lt_rpow
      ((one_lt_div hdet).mpr (hpowA ▸ Real.rpow_lt_rpow_of_exponent_lt one_lt_two hr₁))
      (div_pos two_pos hdim)
  have hexp_lt :
      (2 / (Fintype.card n : ℝ)) * (r₁ - intrinsicEntropyRate A) <
        (2 / (Fintype.card n : ℝ)) * (r₂ - intrinsicEntropyRate A) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_right hrlt _) (div_pos two_pos hdim)
  have hpow_lt :
      (2 : ℝ) ^ ((2 / (Fintype.card n : ℝ)) * (r₁ - intrinsicEntropyRate A)) <
        (2 : ℝ) ^ ((2 / (Fintype.card n : ℝ)) * (r₂ - intrinsicEntropyRate A)) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp_lt
  have hden₁_pos :
      0 < (2 : ℝ) ^ ((2 / (Fintype.card n : ℝ)) * (r₁ - intrinsicEntropyRate A)) - 1 :=
    sub_pos.mpr hpow₁_gt
  have hdiv_lt :=
    div_lt_div_of_pos_left hnum_pos hden₁_pos (sub_lt_sub_right hpow_lt 1)
  linarith

end ControlAndLQR

section ProblemFormulations

/-- Orthogonal `K`-subchannel EIH-to-LAA downlink with per-aircraft operational-capability entropy
(OCE) bounds and total EIH transmit-power budget in the `\textbf{SC}^3` closed loop. -/
@[ext]
structure SwarmDownlink (K : Type*) where
  /-- Subchannel bandwidth `B_k > 0`. -/
  B : K → ℝ
  /-- Available downlink command transmission time `T > 0` per `\textbf{SC}^3` cycle. -/
  T : ℝ
  /-- Large-scale channel gain `l_k > 0`. -/
  l : K → ℝ
  /-- Receiver noise variance `σ^2 > 0`. -/
  σSq : ℝ
  /-- Operational-capability entropy (OCE) bound `E_k ≥ 0` (bits per `\textbf{SC}^3` cycle). -/
  E : K → ℝ
  /-- Maximum total transmit power budget `P_{\max} ≥ 0` at the EIH. -/
  Pmax : ℝ
  hB_pos : ∀ k, 0 < B k
  hT_pos : 0 < T
  hl_pos : ∀ k, 0 < l k
  hσSq_pos : 0 < σSq
  hE_nonneg : ∀ k, 0 ≤ E k
  hPmax_nonneg : 0 ≤ Pmax

/-- Subchannel rate surrogate `R_k(w_k, p_k)` defined in `\label{Rk}`:
`(B_k T / ln 2) * (ln(1 + p_k l_k^2 / (e^{w_k} σ^2)) + (w_k + e^{-w_k} - 1))`. -/
noncomputable def subchannelRate {K : Type*} (C : SwarmDownlink K) (k : K) (w p : ℝ) : ℝ :=
  (C.B k * C.T / Real.log 2) *
    (Real.log (1 + p * (C.l k) ^ 2 / (Real.exp w * C.σSq)) + (w + Real.exp (-w) - 1))

lemma subchannelRate_def {K : Type*} (C : SwarmDownlink K) (k : K) (w p : ℝ) :
    subchannelRate C k w p =
      (C.B k * C.T / Real.log 2) *
        (Real.log (1 + p * (C.l k) ^ 2 / (Real.exp w * C.σSq)) + (w + Real.exp (-w) - 1)) := by
  rfl

/-- Exact bridge between `subchannelRate` and `B_k T * approxCapacityTerm`. -/
theorem subchannelRate_eq_mul_approx {K : Type*} (C : SwarmDownlink K) (k : K) (w p : ℝ) :
    subchannelRate C k w p = C.B k * C.T * approxCapacityTerm (C.l k) C.σSq p w := by
  rw [subchannelRate_def, approxCapacityTerm_eq_div_log_two]
  ring

/-- Nonnegativity of `subchannelRate C k w p` for nonnegative transmit power `0 ≤ p`. -/
theorem subchannelRate_nonneg {K : Type*} (C : SwarmDownlink K) (k : K) {w p : ℝ}
    (hp : 0 ≤ p) :
    0 ≤ subchannelRate C k w p := by
  rw [subchannelRate_eq_mul_approx]
  exact mul_nonneg (mul_pos (C.hB_pos k) C.hT_pos).le
    (approxCapacityTerm_nonneg C.hσSq_pos hp w)

@[simp, grind =]
lemma subchannelRate_zero_zero {K : Type*} (C : SwarmDownlink K) (k : K) :
    subchannelRate C k 0 0 = 0 := by
  simp [subchannelRate_def]

/-- Total mission-related data rate `R(w, p) = ∑_{k=1}^K R_k(w_k, p_k)` across the `K` LAAs. -/
noncomputable def totalSubchannelRate {K : Type*} [Fintype K] (C : SwarmDownlink K)
    (w p : K → ℝ) : ℝ :=
  ∑ k, subchannelRate C k (w k) (p k)

lemma totalSubchannelRate_def {K : Type*} [Fintype K] (C : SwarmDownlink K)
    (w p : K → ℝ) :
    totalSubchannelRate C w p = ∑ k, subchannelRate C k (w k) (p k) := by
  rfl

@[simp, grind =]
lemma totalSubchannelRate_zero_zero {K : Type*} [Fintype K] (C : SwarmDownlink K) :
    totalSubchannelRate C 0 0 = 0 := by
  simp [totalSubchannelRate_def]

/-- Feasibility predicate for problem (P1) (`\label{P1a}`–`\label{P1i}`). -/
def IsFeasibleP1 {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n]
    (C : SwarmDownlink K) (A M CovV S : Matrix n n ℝ) (Nv : ℝ)
    (p w Rvec : K → ℝ) (Rrate lcost : ℝ) : Prop :=
  lqrCostLowerBound A M CovV S Nv Rrate ≤ lcost ∧
    intrinsicEntropyRate A < Rrate ∧
    Rrate ≤ ∑ k, Rvec k ∧
    (∑ k, p k ≤ C.Pmax) ∧
    (∀ k, Rvec k ≤ C.B k * C.T * approxErgodicCapacity (C.l k) C.σSq (p k)) ∧
    (∀ k, Rvec k ≤ C.E k) ∧
    (∀ k, 0 ≤ p k) ∧
    (∀ k, 0 ≤ w k)

lemma isFeasibleP1_def {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n]
    (C : SwarmDownlink K) (A M CovV S : Matrix n n ℝ) (Nv : ℝ)
    (p w Rvec : K → ℝ) (Rrate lcost : ℝ) :
    IsFeasibleP1 C A M CovV S Nv p w Rvec Rrate lcost ↔
      lqrCostLowerBound A M CovV S Nv Rrate ≤ lcost ∧
        intrinsicEntropyRate A < Rrate ∧
        Rrate ≤ ∑ k, Rvec k ∧
        (∑ k, p k ≤ C.Pmax) ∧
        (∀ k, Rvec k ≤ C.B k * C.T * approxErgodicCapacity (C.l k) C.σSq (p k)) ∧
        (∀ k, Rvec k ≤ C.E k) ∧
        (∀ k, 0 ≤ p k) ∧
        (∀ k, 0 ≤ w k) := by
  rfl

@[simp, grind =]
lemma isFeasibleP1_iff {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n]
    {C : SwarmDownlink K} {A M CovV S : Matrix n n ℝ} {Nv : ℝ}
    {p w Rvec : K → ℝ} {Rrate lcost : ℝ} :
    IsFeasibleP1 C A M CovV S Nv p w Rvec Rrate lcost ↔
      lqrCostLowerBound A M CovV S Nv Rrate ≤ lcost ∧
        intrinsicEntropyRate A < Rrate ∧
        Rrate ≤ ∑ k, Rvec k ∧
        (∑ k, p k ≤ C.Pmax) ∧
        (∀ k, Rvec k ≤ C.B k * C.T * approxErgodicCapacity (C.l k) C.σSq (p k)) ∧
        (∀ k, Rvec k ≤ C.E k) ∧
        (∀ k, 0 ≤ p k) ∧
        (∀ k, 0 ≤ w k) := by
  rfl

/-- Joint feasible region of problem (P2): `R_k(w_k, p_k) ≤ E_k`, `∑_k p_k ≤ P_{\max}`, `p_k ≥
0`, and `w_k ≥ 0`. -/
def IsFeasibleP2 {K : Type*} [Fintype K] (C : SwarmDownlink K) (w p : K → ℝ) : Prop :=
  (∀ k, subchannelRate C k (w k) (p k) ≤ C.E k) ∧
    (∑ k, p k ≤ C.Pmax) ∧
    (∀ k, 0 ≤ p k) ∧
    (∀ k, 0 ≤ w k)

lemma isFeasibleP2_def {K : Type*} [Fintype K] (C : SwarmDownlink K) (w p : K → ℝ) :
    IsFeasibleP2 C w p ↔
      (∀ k, subchannelRate C k (w k) (p k) ≤ C.E k) ∧
        (∑ k, p k ≤ C.Pmax) ∧
        (∀ k, 0 ≤ p k) ∧
        (∀ k, 0 ≤ w k) := by
  rfl

@[simp, grind =]
lemma isFeasibleP2_iff {K : Type*} [Fintype K] {C : SwarmDownlink K} {w p : K → ℝ} :
    IsFeasibleP2 C w p ↔
      (∀ k, subchannelRate C k (w k) (p k) ≤ C.E k) ∧
        (∑ k, p k ≤ C.Pmax) ∧
        (∀ k, 0 ≤ p k) ∧
        (∀ k, 0 ≤ w k) := by
  rfl

/-- Zero power and zero auxiliary vector `(w, p) = (0, 0)` always lie in the feasible region of
(P2), matching the initialization remark after Algorithm 1. -/
theorem isFeasibleP2_zero_zero {K : Type*} [Fintype K] (C : SwarmDownlink K) :
    IsFeasibleP2 C 0 0 := by
  refine ⟨fun k ↦ ?_, by simp [C.hPmax_nonneg], fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  simpa using C.hE_nonneg k

/-- Every (P1)-feasible tuple satisfies `Rrate ≤ ∑_k min(E_k, B_k T C_{k,ap}(p_k))` and hence
`lqrCostLowerBound A M CovV S Nv (∑_k min(E_k, B_k T C_{k,ap}(p_k))) ≤ lcost`, formalizing the
epigraph and rate-saturation reduction from (P1) to maximizing total rate. -/
theorem lqrCostLowerBound_le_of_rate_le {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n]
    [Nonempty n] (C : SwarmDownlink K) {A : Matrix n n ℝ} (M CovV S : Matrix n n ℝ) {Nv : ℝ}
    (hA : A.det ≠ 0) (hNv : 0 ≤ Nv)
    {p w Rvec : K → ℝ} {Rrate lcost : ℝ}
    (hfeas : IsFeasibleP1 C A M CovV S Nv p w Rvec Rrate lcost) :
    Rrate ≤ ∑ k, min (C.E k) (C.B k * C.T * approxErgodicCapacity (C.l k) C.σSq (p k)) ∧
      lqrCostLowerBound A M CovV S Nv
        (∑ k, min (C.E k) (C.B k * C.T * approxErgodicCapacity (C.l k) C.σSq (p k))) ≤ lcost := by
  rcases hfeas with ⟨hl, hstab, hsum, _, hcap, hoce, _, _⟩
  have hrmax :
      Rrate ≤ ∑ k, min (C.E k) (C.B k * C.T * approxErgodicCapacity (C.l k) C.σSq (p k)) :=
    hsum.trans (Finset.sum_le_sum fun k _ ↦ le_min (hoce k) (hcap k))
  have hanti := antitoneOn_lqrCostLowerBound M CovV S hA hNv
    hstab (lt_of_lt_of_le hstab hrmax) hrmax
  exact ⟨hrmax, hanti.trans hl⟩

end ProblemFormulations

end Papers.arxiv_2609_39776
