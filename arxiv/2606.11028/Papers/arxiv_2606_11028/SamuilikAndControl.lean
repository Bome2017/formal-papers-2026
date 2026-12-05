module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Belgacem, "Logistic Gene Regulatory
   Networks: A Modelling Framework Beyond Hill Functions", arXiv:2606.11028,
   https://arxiv.org/abs/2606.11028. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11028.LogisticDefs
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Samuilik Weighted-Sum Comparison and Control Advantages of Logistic GRNs

This module formalizes Section 6 ("Comparison with the Samuilik Weighted-Sum Formulation"),
Section 7 ("Control Advantages of Logistic Functions in Gene Regulatory Networks", including
Proposition 7.1 `prop:tracking`), and the scaled repression normalisation $f^-_{\mathrm{scaled}}$
from the Conclusion of Ismail Belgacem, *Logistic Gene Regulatory Networks: A Modelling Framework
Beyond Hill Functions* (`arXiv:2606.11028`). All proofs use standard Lean axioms only.

## Main contents

* **Samuilik weighted-sum model and midpoint pathology** (Sections 6.1–6.3):
  `samuilikWeightedSum`, `samuilikPrescribedTheta`, `weightedLogisticPos`, `weightedLogisticNeg`,
  `samuilikRepression`, the negative-weight equivalence, the positive vs. negative midpoint
  characterisations, the uniform upper bound on $[0, \infty)$, the concrete parameter benchmarks
  (including Remark `rem:samuilik_collapse`), and mixed activation–repression regulation.
* **OR and NOR gate comparisons** (Sections 6.4–6.5):
  `wsOr`, `dmOr`, `dmNor`, exact first and mixed second partial derivatives, sign analysis of the
  cross-input interaction (sign-changing for `wsOr` vs. strictly negative everywhere for `dmOr`),
  threshold semantics and three-regime scaling, single-activator sufficiency, basal expression at
  $x = 0$, OR–NOR duality, and the NOR sign-flip pathology.
* **Control advantages and exact exponential tracking** (Section 7 & Conclusion):
  basal positivity, tunable repression baseline, decoupled maximum slope, scaled repression
  normalisation `logisticNegScaled`, exact feedback linearisation `feedbackLinearLaw`, uniform
  actuator bounds on compact subintervals $[\eta, 1 - \eta] \subset (0, 1)$, Proposition 7.1
  (`proposition_tracking`) with a dynamic non-vacuity witness (`proposition_tracking_nonvacuous`),
  multi-dimensional modulated production positivity vs. Hill vanishing, and the continuous
  boundary-layer saturation function `satBoundary`.
-/

public section

namespace Papers.arxiv_2606_11028

open Real Filter Set
open scoped Topology

/-! ### Private Algebraic and Analytical Helpers -/

private theorem sigmoid_eq_half_iff {z : ℝ} : Real.sigmoid z = 1 / 2 ↔ z = 0 := by
  rw [show (1 / 2 : ℝ) = Real.sigmoid 0 by rw [Real.sigmoid_zero, one_div], Real.sigmoid_inj]

private theorem sigmoid_lt_half_iff {z : ℝ} : Real.sigmoid z < 1 / 2 ↔ z < 0 := by
  rw [show (1 / 2 : ℝ) = Real.sigmoid 0 by rw [Real.sigmoid_zero, one_div]]
  exact Real.sigmoid_strictMono.lt_iff_lt

private theorem half_lt_sigmoid_iff {z : ℝ} : 1 / 2 < Real.sigmoid z ↔ 0 < z := by
  rw [show (1 / 2 : ℝ) = Real.sigmoid 0 by rw [Real.sigmoid_zero, one_div]]
  exact Real.sigmoid_strictMono.lt_iff_lt

private theorem sum_update_mul {m : ℕ} (w x : Fin m → ℝ) (a : Fin m) (u : ℝ) :
    ∑ j : Fin m, w j * Function.update x a u j =
      w a * u + ∑ j ∈ Finset.univ.erase a, w j * x j := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ w j * Function.update x a u j)
    (Finset.mem_univ a)]
  simp only [Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem prod_update_apply {m : ℕ} (f : Fin m → ℝ → ℝ) (x : Fin m → ℝ) (a : Fin m) (u : ℝ) :
    ∏ j : Fin m, f j (Function.update x a u j) =
      f a u * ∏ j ∈ Finset.univ.erase a, f j (x j) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ f j (Function.update x a u j))
    (Finset.mem_univ a)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem prod_lt_one_of_mem_Ioo {α : Type*} {s : Finset α} {f : α → ℝ}
    (hs : s.Nonempty) (hpos : ∀ a ∈ s, 0 < f a) (hlt : ∀ a ∈ s, f a < 1) :
    ∏ a ∈ s, f a < 1 := by
  classical
  rcases hs with ⟨a₀, ha₀⟩
  rw [← Finset.mul_prod_erase s f ha₀]
  have hrest : ∏ a ∈ s.erase a₀, f a ≤ 1 :=
    Finset.prod_le_one₀ (fun a ha ↦ le_of_lt (hpos a (Finset.mem_of_mem_erase ha)))
      (fun a ha ↦ le_of_lt (hlt a (Finset.mem_of_mem_erase ha)))
  calc f a₀ * ∏ a ∈ s.erase a₀, f a
      ≤ f a₀ * 1 := mul_le_mul_of_nonneg_left hrest (le_of_lt (hpos a₀ ha₀))
    _ = f a₀ := mul_one _
    _ < 1 := hlt a₀ ha₀

/-! ### Section 6.1–6.3: Samuilik Weighted-Sum Model, Midpoint Pathology, and Mixed Regulation -/

/-- Samuilik weighted-sum regulatory activation function
$\sigma\!\bigl(\mu(\sum_j w_j x_j - \theta)\bigr)$. -/
noncomputable def samuilikWeightedSum {m : ℕ} (w x : Fin m → ℝ) (θ μ : ℝ) : ℝ :=
  Real.sigmoid (μ * (∑ j, w j * x j - θ))

/-- Standard Samuilik shared-threshold prescription $\theta = \frac{1}{2}\sum_j w_j$. -/
noncomputable def samuilikPrescribedTheta {m : ℕ} (w : Fin m → ℝ) : ℝ :=
  (∑ j, w j) / 2

/-- Weighted increasing logistic activation function $f^+(wx, \theta, \lambda)$. -/
noncomputable def weightedLogisticPos (x w θ lam : ℝ) : ℝ :=
  logisticPos (w * x) θ lam

/-- Weighted decreasing logistic repression function $f^-(wx, \theta, \lambda)$. -/
noncomputable def weightedLogisticNeg (x w θ lam : ℝ) : ℝ :=
  logisticNeg (w * x) θ lam

/-- Single-repressor Samuilik response $\sigma(\mu(wx - \theta))$ with signed weight $w$. -/
noncomputable def samuilikRepression (x w θ μ : ℝ) : ℝ :=
  Real.sigmoid (μ * (w * x - θ))

theorem samuilikWeightedSum_def {m : ℕ} (w x : Fin m → ℝ) (θ μ : ℝ) :
    samuilikWeightedSum w x θ μ = Real.sigmoid (μ * (∑ j, w j * x j - θ)) := by rfl

theorem samuilikPrescribedTheta_def {m : ℕ} (w : Fin m → ℝ) :
    samuilikPrescribedTheta w = (∑ j, w j) / 2 := by rfl

theorem weightedLogisticPos_def (x w θ lam : ℝ) :
    weightedLogisticPos x w θ lam = logisticPos (w * x) θ lam := by rfl

theorem weightedLogisticNeg_def (x w θ lam : ℝ) :
    weightedLogisticNeg x w θ lam = logisticNeg (w * x) θ lam := by rfl

theorem samuilikRepression_def (x w θ μ : ℝ) :
    samuilikRepression x w θ μ = Real.sigmoid (μ * (w * x - θ)) := by rfl

@[simp]
theorem weightedLogisticNeg_eq_one_sub_weightedLogisticPos (x w θ lam : ℝ) :
    weightedLogisticNeg x w θ lam = 1 - weightedLogisticPos x w θ lam := by
  rw [weightedLogisticNeg_def, weightedLogisticPos_def, logisticNeg_eq_one_sub_logisticPos]

theorem one_sub_weightedLogisticNeg (x w θ lam : ℝ) :
    1 - weightedLogisticNeg x w θ lam = weightedLogisticPos x w θ lam := by
  rw [weightedLogisticNeg_eq_one_sub_weightedLogisticPos]
  ring

theorem weightedLogisticPos_pos (x w θ lam : ℝ) : 0 < weightedLogisticPos x w θ lam :=
  logisticPos_pos _ _ _

theorem weightedLogisticPos_lt_one (x w θ lam : ℝ) : weightedLogisticPos x w θ lam < 1 :=
  logisticPos_lt_one _ _ _

theorem weightedLogisticNeg_pos (x w θ lam : ℝ) : 0 < weightedLogisticNeg x w θ lam :=
  logisticNeg_pos _ _ _

theorem weightedLogisticNeg_lt_one (x w θ lam : ℝ) : weightedLogisticNeg x w θ lam < 1 :=
  logisticNeg_lt_one _ _ _

theorem samuilikWeightedSum_pos {m : ℕ} (w x : Fin m → ℝ) (θ μ : ℝ) :
    0 < samuilikWeightedSum w x θ μ :=
  Real.sigmoid_pos _

theorem samuilikWeightedSum_lt_one {m : ℕ} (w x : Fin m → ℝ) (θ μ : ℝ) :
    samuilikWeightedSum w x θ μ < 1 :=
  Real.sigmoid_lt_one _

/-- Negative-weight rewrite equivalence for a decreasing logistic factor:
$\sigma(\lambda((-w)x + \theta)) = f^-(wx, \theta, \lambda)$. -/
theorem sigmoid_neg_weight_add_eq_weightedLogisticNeg (x w θ lam : ℝ) :
    Real.sigmoid (lam * ((-w) * x + θ)) = weightedLogisticNeg x w θ lam := by
  rw [weightedLogisticNeg_def, logisticNeg_def]
  congr 1
  ring

/-- Midpoint characterisation for `weightedLogisticPos`: $f^+(wx, \theta, \lambda) = 1/2$ if and
only if $x = \theta / w$. -/
theorem weightedLogisticPos_eq_half_iff {x w θ lam : ℝ} (hw : w ≠ 0) (hlam : lam ≠ 0) :
    weightedLogisticPos x w θ lam = 1 / 2 ↔ x = θ / w := by
  rw [weightedLogisticPos_def, logisticPos_eq_half_iff hlam, eq_div_iff hw, mul_comm]

/-- Midpoint characterisation for `weightedLogisticNeg`: with positive weight and threshold,
$f^-(wx, \theta, \lambda) = 1/2$ iff $x = \theta / w$, and the midpoint $\theta / w$ is strictly
positive. -/
theorem weightedLogisticNeg_midpoint_pos {x w θ lam : ℝ}
    (hw : 0 < w) (hθ : 0 < θ) (hlam : lam ≠ 0) :
    (weightedLogisticNeg x w θ lam = 1 / 2 ↔ x = θ / w) ∧ 0 < θ / w := by
  refine ⟨?_, div_pos hθ hw⟩
  rw [weightedLogisticNeg_def, logisticNeg_eq_half_iff hlam, eq_div_iff (ne_of_gt hw), mul_comm]

/-- Midpoint pathology for `samuilikRepression`: with $w < 0$ and $\theta > 0$, the half-maximal
point satisfies $x = \theta / w < 0$, outside the physical domain $[0, \infty)$. -/
theorem samuilikRepression_midpoint_neg {x w θ μ : ℝ}
    (hw : w < 0) (hθ : 0 < θ) (hμ : μ ≠ 0) :
    (samuilikRepression x w θ μ = 1 / 2 ↔ x = θ / w) ∧ θ / w < 0 := by
  refine ⟨?_, div_neg_of_pos_of_neg hθ hw⟩
  rw [samuilikRepression_def, sigmoid_eq_half_iff]
  constructor
  · intro h
    have hsub : w * x - θ = 0 := (mul_eq_zero.mp h).resolve_left hμ
    rw [eq_div_iff (ne_of_lt hw)]
    linarith
  · intro hx
    rw [hx, mul_div_cancel₀ _ (ne_of_lt hw), sub_self, mul_zero]

/-- Uniform upper bound for the Samuilik negative-weight repression on the non-negative half-line:
for $w < 0$, $\mu > 0$, and $x \ge 0$, $f_2^-(x, \theta, \mu) \le (1 + e^{\mu\theta})^{-1}$. -/
theorem samuilikRepression_le_of_nonneg {x w θ μ : ℝ}
    (hw : w < 0) (hμ : 0 < μ) (hx : 0 ≤ x) :
    samuilikRepression x w θ μ ≤ 1 / (1 + Real.exp (μ * θ)) := by
  rw [samuilikRepression_def]
  have hwx : w * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hw) hx
  have hle : μ * (w * x - θ) ≤ -(μ * θ) := by nlinarith
  calc Real.sigmoid (μ * (w * x - θ))
      ≤ Real.sigmoid (-(μ * θ)) := Real.sigmoid_strictMono.monotone hle
    _ = 1 / (1 + Real.exp (μ * θ)) := by rw [Real.sigmoid_def, neg_neg, one_div]

/-- Strict sub-half upper bound for the Samuilik negative-weight repression on $[0, \infty)$ when
$w < 0$, $\theta > 0$, and $\mu > 0$. -/
theorem samuilikRepression_lt_half_of_nonneg {x w θ μ : ℝ}
    (hw : w < 0) (hθ : 0 < θ) (hμ : 0 < μ) (hx : 0 ≤ x) :
    samuilikRepression x w θ μ < 1 / 2 := by
  have h1 := samuilikRepression_le_of_nonneg (θ := θ) hw hμ hx
  have hexp : 1 < Real.exp (μ * θ) := Real.one_lt_exp_iff.mpr (mul_pos hμ hθ)
  have h2 : 1 / (1 + Real.exp (μ * θ)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact lt_of_le_of_lt h1 h2

/-- Concrete midpoint-pathology benchmark with $w = -1$, $\theta = 3$, $\mu = 4/3$: for all
$x \ge 0$, $f_2^-(x, 3, 4/3) \le (1 + e^4)^{-1} < 1/50$. -/
theorem samuilikRepression_benchmark_single {x : ℝ} (hx : 0 ≤ x) :
    samuilikRepression x (-1) 3 (4 / 3) ≤ 1 / (1 + Real.exp 4) ∧
    samuilikRepression x (-1) 3 (4 / 3) < 1 / 50 := by
  have hle : samuilikRepression x (-1) 3 (4 / 3) ≤ 1 / (1 + Real.exp 4) := by
    have h := samuilikRepression_le_of_nonneg (x := x) (w := -1) (θ := 3) (μ := 4 / 3)
      (by norm_num) (by norm_num) hx
    rw [show (4 / 3 : ℝ) * 3 = 4 by norm_num] at h
    exact h
  refine ⟨hle, lt_of_le_of_lt hle ?_⟩
  have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he4 : (49 : ℝ) < Real.exp 4 := by
    have hpow : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by gcongr
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Two-gene oscillator collapse benchmark with measured threshold $\theta_{12} = 3$, weight
$w_{12} = -1$, and steepness $\mu = 3$: for all $x \ge 0$,
$f_2^-(x, 3, 3) \le (1 + e^9)^{-1} < 2 \times 10^{-4}$. -/
theorem samuilikRepression_benchmark_oscillator_collapse {x : ℝ} (hx : 0 ≤ x) :
    samuilikRepression x (-1) 3 3 ≤ 1 / (1 + Real.exp 9) ∧
    samuilikRepression x (-1) 3 3 < 2 / 10000 := by
  have hle : samuilikRepression x (-1) 3 3 ≤ 1 / (1 + Real.exp 9) := by
    have h := samuilikRepression_le_of_nonneg (x := x) (w := -1) (θ := 3) (μ := 3)
      (by norm_num) (by norm_num) hx
    rw [show (3 : ℝ) * 3 = 9 by norm_num] at h
    exact h
  refine ⟨hle, lt_of_le_of_lt hle ?_⟩
  have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he9 : (5000 : ℝ) < Real.exp 9 := by
    have hpow : (2.7 : ℝ) ^ 9 < (Real.exp 1) ^ 9 := by gcongr
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Under the Samuilik prescribed shared thresholds for the two-gene oscillator ($w_{12} = -1$,
$w_{21} = 1$), $\theta_{12} = -1/2$ and $\theta_{21} = 1/2$, placing both sigmoid midpoints at
$x_c = 1/2$. -/
theorem samuilik_oscillator_prescribed_midpoints {μ : ℝ} (hμ : μ ≠ 0) :
    samuilikPrescribedTheta ![-1] = -(1 / 2 : ℝ) ∧
    samuilikPrescribedTheta ![1] = 1 / 2 ∧
    (∀ x : ℝ, samuilikRepression x (-1) (-(1 / 2)) μ = 1 / 2 ↔ x = 1 / 2) ∧
    (∀ x : ℝ, samuilikRepression x 1 (1 / 2) μ = 1 / 2 ↔ x = 1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [samuilikPrescribedTheta_def]; simp; ring
  · rw [samuilikPrescribedTheta_def]; simp
  · intro x
    rw [samuilikRepression_def, sigmoid_eq_half_iff]
    constructor
    · intro h
      have hsub := (mul_eq_zero.mp h).resolve_left hμ
      linarith
    · rintro rfl; ring
  · intro x
    rw [samuilikRepression_def, sigmoid_eq_half_iff]
    constructor
    · intro h
      have hsub := (mul_eq_zero.mp h).resolve_left hμ
      linarith
    · rintro rfl; ring

/-- For canonical mixed activation and repression weights $w = (1, -1)$, the Samuilik prescribed
threshold vanishes identically, and the weighted-sum response hits $1/2$ iff $x_1 = x_2$. -/
theorem samuilik_mixed_canonical_zero_threshold {μ : ℝ} (hμ : μ ≠ 0) (x₁ x₂ : ℝ) :
    samuilikPrescribedTheta ![1, -1] = 0 ∧
    (samuilikWeightedSum ![1, -1] ![x₁, x₂] 0 μ = 1 / 2 ↔ x₁ = x₂) := by
  refine ⟨?_, ?_⟩
  · rw [samuilikPrescribedTheta_def, Fin.sum_univ_two]
    simp
  · rw [samuilikWeightedSum_def, sigmoid_eq_half_iff, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul, sub_zero]
    constructor
    · intro h
      have hsub := (mul_eq_zero.mp h).resolve_left hμ
      linarith
    · rintro rfl; ring

/-- In the weighted product-of-logistics mixed gate $f^+(w_1 x_1, \theta_1, \lambda) \cdot
f^-(w_2 x_2, \theta_2, \lambda)$, the activator and repressor each retain positive independent
effective thresholds $\theta_1 / w_1 > 0$ and $\theta_2 / w_2 > 0$. -/
theorem weighted_mixed_independent_thresholds {x₁ x₂ w₁ w₂ θ₁ θ₂ lam : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hlam : lam ≠ 0) :
    0 < θ₁ / w₁ ∧ 0 < θ₂ / w₂ ∧
    (weightedLogisticPos x₁ w₁ θ₁ lam = 1 / 2 ↔ x₁ = θ₁ / w₁) ∧
    (weightedLogisticNeg x₂ w₂ θ₂ lam = 1 / 2 ↔ x₂ = θ₂ / w₂) :=
  ⟨div_pos hθ₁ hw₁, div_pos hθ₂ hw₂,
    weightedLogisticPos_eq_half_iff (ne_of_gt hw₁) hlam,
    (weightedLogisticNeg_midpoint_pos hw₂ hθ₂ hlam).1⟩

/-! ### Section 6.4: OR Gate Comparison -/

/-- Weighted-sum Samuilik OR gate $\Phi_{\mathrm{WS}}^{\mathrm{OR}}(x)
= \sigma(\mu(\sum_j w_j x_j - \theta))$. -/
noncomputable def wsOr {m : ℕ} (w : Fin m → ℝ) (θ μ : ℝ) (x : Fin m → ℝ) : ℝ :=
  samuilikWeightedSum w x θ μ

/-- Weighted De Morgan product OR gate $\Phi_{\mathrm{DM}}^{\mathrm{OR}}(x)
= 1 - \prod_j f^-(w_j x_j, \theta_j, \lambda)$. -/
noncomputable def dmOr {m : ℕ} (w θ : Fin m → ℝ) (lam : ℝ) (x : Fin m → ℝ) : ℝ :=
  1 - ∏ j, weightedLogisticNeg (x j) (w j) (θ j) lam

theorem wsOr_def {m : ℕ} (w : Fin m → ℝ) (θ μ : ℝ) (x : Fin m → ℝ) :
    wsOr w θ μ x = samuilikWeightedSum w x θ μ := by rfl

theorem dmOr_def {m : ℕ} (w θ : Fin m → ℝ) (lam : ℝ) (x : Fin m → ℝ) :
    dmOr w θ lam x = 1 - ∏ j, weightedLogisticNeg (x j) (w j) (θ j) lam := by rfl

/-- Equivalent form of the De Morgan OR gate in terms of increasing activation factors. -/
theorem dmOr_eq_one_sub_prod_one_sub {m : ℕ} (w θ : Fin m → ℝ) (lam : ℝ) (x : Fin m → ℝ) :
    dmOr w θ lam x = 1 - ∏ j, (1 - weightedLogisticPos (x j) (w j) (θ j) lam) := by
  rw [dmOr_def]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact weightedLogisticNeg_eq_one_sub_weightedLogisticPos _ _ _ _

/-- First coordinate derivative of `wsOr` along an arbitrary coordinate update. -/
theorem hasDerivAt_wsOr_update {m : ℕ} (w : Fin m → ℝ) (θ μ : ℝ) (x : Fin m → ℝ)
    (a : Fin m) (u : ℝ) :
    HasDerivAt (fun t ↦ wsOr w θ μ (Function.update x a t))
      (μ * w a * wsOr w θ μ (Function.update x a u) *
        (1 - wsOr w θ μ (Function.update x a u))) u := by
  have hfun : (fun t ↦ wsOr w θ μ (Function.update x a t)) =
      Real.sigmoid ∘ fun t ↦ μ * (w a * t + ∑ j ∈ Finset.univ.erase a, w j * x j - θ) := by
    ext t
    rw [wsOr_def, samuilikWeightedSum_def, Function.comp_apply, sum_update_mul]
  rw [hfun]
  have hlin : HasDerivAt
      (fun t : ℝ ↦ μ * (w a * t + ∑ j ∈ Finset.univ.erase a, w j * x j - θ))
      (μ * w a) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ w a * t) (w a) u := by
      simpa using (hasDerivAt_id u).const_mul (w a)
    have h2 : HasDerivAt (fun t : ℝ ↦ w a * t + ∑ j ∈ Finset.univ.erase a, w j * x j - θ)
        (w a) u :=
      (h1.add_const _).sub_const _
    exact h2.const_mul μ
  have hcomp := (Real.hasDerivAt_sigmoid
    (μ * (w a * u + ∑ j ∈ Finset.univ.erase a, w j * x j - θ))).comp u hlin
  convert hcomp using 1
  rw [wsOr_def, samuilikWeightedSum_def, sum_update_mul]
  ring

/-- First partial derivative of the weighted-sum OR gate:
$\partial \Phi_{\mathrm{WS}}^{\mathrm{OR}} / \partial x_a = \mu w_a \sigma (1 - \sigma)$. -/
theorem deriv_wsOr_coord {m : ℕ} (w : Fin m → ℝ) (θ μ : ℝ) (x : Fin m → ℝ) (a : Fin m) :
    deriv (fun u ↦ wsOr w θ μ (Function.update x a u)) (x a) =
      μ * w a * wsOr w θ μ x * (1 - wsOr w θ μ x) := by
  have h := (hasDerivAt_wsOr_update w θ μ x a (x a)).deriv
  simpa [Function.update_eq_self] using h

/-- Mixed second partial derivative of the weighted-sum OR gate for distinct coordinates $a \neq b$:
$\partial^2 \Phi_{\mathrm{WS}}^{\mathrm{OR}} / (\partial x_b \partial x_a) =
\mu^2 w_a w_b \sigma(1 - \sigma)(1 - 2\sigma)$. -/
theorem deriv_mixed_wsOr {m : ℕ} (w : Fin m → ℝ) (θ μ : ℝ) (x : Fin m → ℝ)
    {a b : Fin m} (hab : a ≠ b) :
    deriv (fun v ↦ deriv (fun u ↦ wsOr w θ μ (Function.update (Function.update x b v) a u))
        (x a)) (x b) =
      μ ^ 2 * w a * w b * wsOr w θ μ x * (1 - wsOr w θ μ x) * (1 - 2 * wsOr w θ μ x) := by
  have hinner : (fun v ↦ deriv (fun u ↦
      wsOr w θ μ (Function.update (Function.update x b v) a u)) (x a)) =
      fun v ↦ μ * w a * wsOr w θ μ (Function.update x b v) *
        (1 - wsOr w θ μ (Function.update x b v)) := by
    ext v
    have hupd : Function.update (Function.update x b v) a (x a) = Function.update x b v := by
      ext j
      by_cases hja : j = a
      · subst hja
        rw [Function.update_self, Function.update_of_ne hab]
      · rw [Function.update_of_ne hja]
    have hd := (hasDerivAt_wsOr_update w θ μ (Function.update x b v) a (x a)).deriv
    rw [hupd] at hd
    exact hd
  rw [hinner]
  have hg := hasDerivAt_wsOr_update w θ μ x b (x b)
  have hprod : HasDerivAt
      (fun v ↦ μ * w a * wsOr w θ μ (Function.update x b v) *
        (1 - wsOr w θ μ (Function.update x b v)))
      ((μ * w a * (μ * w b * wsOr w θ μ x * (1 - wsOr w θ μ x))) * (1 - wsOr w θ μ x) +
        (μ * w a * wsOr w θ μ x) * -(μ * w b * wsOr w θ μ x * (1 - wsOr w θ μ x))) (x b) := by
    have h := (hg.const_mul (μ * w a)).fun_mul (hg.const_sub 1)
    rw [Function.update_eq_self] at h
    exact h
  rw [hprod.deriv]
  ring

/-- The mixed second partial derivative of `wsOr` has the exact sign of
$-(\sum_j w_j x_j - \theta)$: positive below the hyperplane, zero on it, and negative above it. -/
theorem sign_deriv_mixed_wsOr {m : ℕ} {w : Fin m → ℝ} {θ μ : ℝ} {x : Fin m → ℝ}
    {a b : Fin m} (hab : a ≠ b) (hμ : 0 < μ) (hwa : 0 < w a) (hwb : 0 < w b) :
    let d := deriv (fun v ↦ deriv (fun u ↦
      wsOr w θ μ (Function.update (Function.update x b v) a u)) (x a)) (x b)
    (0 < d ↔ ∑ j, w j * x j < θ) ∧
    (d = 0 ↔ ∑ j, w j * x j = θ) ∧
    (d < 0 ↔ θ < ∑ j, w j * x j) ∧
    Real.sign d = Real.sign (-(∑ j, w j * x j - θ)) := by
  dsimp only
  rw [deriv_mixed_wsOr w θ μ x hab]
  set σ := wsOr w θ μ x
  have hσ0 : 0 < σ := samuilikWeightedSum_pos w x θ μ
  have hσ1 : 0 < 1 - σ := sub_pos.mpr (samuilikWeightedSum_lt_one w x θ μ)
  have hpref : 0 < μ ^ 2 * w a * w b * σ * (1 - σ) := by positivity
  have hmul_neg : ∀ {p q : ℝ}, 0 < p → (p * q < 0 ↔ q < 0) :=
    fun hp ↦ ⟨fun h ↦ by nlinarith, fun hq ↦ mul_neg_of_pos_of_neg hp hq⟩
  have hlt : 0 < μ ^ 2 * w a * w b * σ * (1 - σ) * (1 - 2 * σ) ↔ ∑ j, w j * x j < θ := by
    rw [mul_pos_iff_of_pos_left hpref]
    have h1 : 0 < 1 - 2 * σ ↔ σ < 1 / 2 := by constructor <;> intro h <;> linarith
    rw [h1, show σ = Real.sigmoid (μ * (∑ j, w j * x j - θ)) from rfl, sigmoid_lt_half_iff,
      hmul_neg hμ]
    constructor <;> intro h <;> linarith
  have heq : μ ^ 2 * w a * w b * σ * (1 - σ) * (1 - 2 * σ) = 0 ↔ ∑ j, w j * x j = θ := by
    rw [mul_eq_zero, or_iff_right (ne_of_gt hpref)]
    have h1 : 1 - 2 * σ = 0 ↔ σ = 1 / 2 := by constructor <;> intro h <;> linarith
    rw [h1, show σ = Real.sigmoid (μ * (∑ j, w j * x j - θ)) from rfl, sigmoid_eq_half_iff,
      mul_eq_zero, or_iff_right (ne_of_gt hμ), sub_eq_zero]
  have hgt : μ ^ 2 * w a * w b * σ * (1 - σ) * (1 - 2 * σ) < 0 ↔ θ < ∑ j, w j * x j := by
    rw [hmul_neg hpref]
    have h1 : 1 - 2 * σ < 0 ↔ 1 / 2 < σ := by constructor <;> intro h <;> linarith
    rw [h1, show σ = Real.sigmoid (μ * (∑ j, w j * x j - θ)) from rfl, half_lt_sigmoid_iff,
      mul_pos_iff_of_pos_left hμ]
    constructor <;> intro h <;> linarith
  refine ⟨hlt, heq, hgt, ?_⟩
  rcases lt_trichotomy (∑ j, w j * x j) θ with h | h | h
  · rw [Real.sign_of_pos (hlt.mpr h), Real.sign_of_pos (by linarith)]
  · rw [Real.sign_eq_zero_iff.mpr (heq.mpr h), Real.sign_eq_zero_iff.mpr (by linarith)]
  · rw [Real.sign_of_neg (hgt.mpr h), Real.sign_of_neg (by linarith)]

private theorem hasDerivAt_weightedLogisticPos (u w θ lam : ℝ) :
    HasDerivAt (fun t ↦ weightedLogisticPos t w θ lam)
      (lam * w * weightedLogisticPos u w θ lam * (1 - weightedLogisticPos u w θ lam)) u := by
  have hfun : (fun t ↦ weightedLogisticPos t w θ lam) =
      (fun z ↦ logisticPos z θ lam) ∘ fun t ↦ w * t := by
    ext t; exact weightedLogisticPos_def t w θ lam
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ ↦ w * t) w u := by
    simpa using (hasDerivAt_id u).const_mul w
  have hcomp := (hasDerivAt_logisticPos (w * u) θ lam).comp u hlin
  convert hcomp using 1
  rw [weightedLogisticPos_def]
  ring

private theorem hasDerivAt_weightedLogisticNeg (u w θ lam : ℝ) :
    HasDerivAt (fun t ↦ weightedLogisticNeg t w θ lam)
      (-(lam * w * weightedLogisticPos u w θ lam * (1 - weightedLogisticPos u w θ lam))) u := by
  have hfun : (fun t ↦ weightedLogisticNeg t w θ lam) =
      fun t ↦ 1 - weightedLogisticPos t w θ lam := by
    ext t; exact weightedLogisticNeg_eq_one_sub_weightedLogisticPos t w θ lam
  rw [hfun]
  exact (hasDerivAt_weightedLogisticPos u w θ lam).const_sub 1

/-- First coordinate derivative of the De Morgan OR gate along an arbitrary coordinate update. -/
theorem hasDerivAt_dmOr_update {m : ℕ} (w θ : Fin m → ℝ) (lam : ℝ) (x : Fin m → ℝ)
    (a : Fin m) (u : ℝ) :
    HasDerivAt (fun t ↦ dmOr w θ lam (Function.update x a t))
      (lam * w a * weightedLogisticPos u (w a) (θ a) lam *
        (1 - weightedLogisticPos u (w a) (θ a) lam) *
        ∏ j ∈ Finset.univ.erase a, weightedLogisticNeg (x j) (w j) (θ j) lam) u := by
  have hfun : (fun t ↦ dmOr w θ lam (Function.update x a t)) =
      fun t ↦ 1 - weightedLogisticNeg t (w a) (θ a) lam *
        ∏ j ∈ Finset.univ.erase a, weightedLogisticNeg (x j) (w j) (θ j) lam := by
    ext t
    rw [dmOr_def]
    congr 1
    exact prod_update_apply (fun j r ↦ weightedLogisticNeg r (w j) (θ j) lam) x a t
  rw [hfun]
  have hd := ((hasDerivAt_weightedLogisticNeg u (w a) (θ a) lam).mul_const
    (∏ j ∈ Finset.univ.erase a, weightedLogisticNeg (x j) (w j) (θ j) lam)).const_sub 1
  convert hd using 1
  ring

/-- First partial derivative of the De Morgan OR gate:
$\partial \Phi_{\mathrm{DM}}^{\mathrm{OR}} / \partial x_a =
\lambda w_a p_a (1 - p_a) \prod_{j \neq a} q_j$. -/
theorem deriv_dmOr_coord {m : ℕ} (w θ : Fin m → ℝ) (lam : ℝ) (x : Fin m → ℝ) (a : Fin m) :
    deriv (fun u ↦ dmOr w θ lam (Function.update x a u)) (x a) =
      lam * w a * weightedLogisticPos (x a) (w a) (θ a) lam *
        (1 - weightedLogisticPos (x a) (w a) (θ a) lam) *
        ∏ j ∈ Finset.univ.erase a, weightedLogisticNeg (x j) (w j) (θ j) lam :=
  (hasDerivAt_dmOr_update w θ lam x a (x a)).deriv

/-- Mixed second partial derivative of the De Morgan OR gate for distinct coordinates $a \neq b$:
$\partial^2 \Phi_{\mathrm{DM}}^{\mathrm{OR}} / (\partial x_b \partial x_a) =
-\lambda^2 w_a w_b p_a (1 - p_a) p_b (1 - p_b) \prod_{j \neq a, b} q_j$. -/
theorem deriv_mixed_dmOr {m : ℕ} (w θ : Fin m → ℝ) (lam : ℝ) (x : Fin m → ℝ)
    {a b : Fin m} (hab : a ≠ b) :
    deriv (fun v ↦ deriv (fun u ↦ dmOr w θ lam (Function.update (Function.update x b v) a u))
        (x a)) (x b) =
      -(lam ^ 2 * w a * w b *
        weightedLogisticPos (x a) (w a) (θ a) lam *
        (1 - weightedLogisticPos (x a) (w a) (θ a) lam) *
        weightedLogisticPos (x b) (w b) (θ b) lam *
        (1 - weightedLogisticPos (x b) (w b) (θ b) lam) *
        ∏ j ∈ (Finset.univ.erase a).erase b, weightedLogisticNeg (x j) (w j) (θ j) lam) := by
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  set C : ℝ := lam * w a * weightedLogisticPos (x a) (w a) (θ a) lam *
    (1 - weightedLogisticPos (x a) (w a) (θ a) lam) *
    ∏ j ∈ (Finset.univ.erase a).erase b, weightedLogisticNeg (x j) (w j) (θ j) lam
  have hinner : (fun v ↦ deriv (fun u ↦
      dmOr w θ lam (Function.update (Function.update x b v) a u)) (x a)) =
      fun v ↦ C * weightedLogisticNeg v (w b) (θ b) lam := by
    ext v
    rw [(hasDerivAt_dmOr_update w θ lam (Function.update x b v) a (x a)).deriv]
    rw [← Finset.mul_prod_erase (Finset.univ.erase a)
      (fun j ↦ weightedLogisticNeg (Function.update x b v j) (w j) (θ j) lam) hb_mem]
    simp only [Function.update_self]
    have hprod : ∏ j ∈ (Finset.univ.erase a).erase b,
        weightedLogisticNeg (Function.update x b v j) (w j) (θ j) lam =
        ∏ j ∈ (Finset.univ.erase a).erase b, weightedLogisticNeg (x j) (w j) (θ j) lam := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hprod]
    dsimp only [C]
    ring
  rw [hinner]
  have hd := (hasDerivAt_weightedLogisticNeg (x b) (w b) (θ b) lam).const_mul C
  rw [hd.deriv]
  dsimp only [C]
  ring

/-- The mixed second partial derivative of the De Morgan OR gate is strictly negative everywhere
when $\lambda > 0$ and $w_a, w_b > 0$. -/
theorem deriv_mixed_dmOr_neg {m : ℕ} {w θ : Fin m → ℝ} {lam : ℝ} {x : Fin m → ℝ}
    {a b : Fin m} (hab : a ≠ b) (hlam : 0 < lam) (hwa : 0 < w a) (hwb : 0 < w b) :
    deriv (fun v ↦ deriv (fun u ↦ dmOr w θ lam (Function.update (Function.update x b v) a u))
        (x a)) (x b) < 0 := by
  rw [deriv_mixed_dmOr w θ lam x hab]
  have hpa := weightedLogisticPos_pos (x a) (w a) (θ a) lam
  have h1pa := sub_pos.mpr (weightedLogisticPos_lt_one (x a) (w a) (θ a) lam)
  have hpb := weightedLogisticPos_pos (x b) (w b) (θ b) lam
  have h1pb := sub_pos.mpr (weightedLogisticPos_lt_one (x b) (w b) (θ b) lam)
  have hprod : 0 < ∏ j ∈ (Finset.univ.erase a).erase b,
      weightedLogisticNeg (x j) (w j) (θ j) lam :=
    Finset.prod_pos fun j _ ↦ weightedLogisticNeg_pos _ _ _ _
  have hpos : 0 < lam ^ 2 * w a * w b *
      weightedLogisticPos (x a) (w a) (θ a) lam *
      (1 - weightedLogisticPos (x a) (w a) (θ a) lam) *
      weightedLogisticPos (x b) (w b) (θ b) lam *
      (1 - weightedLogisticPos (x b) (w b) (θ b) lam) *
      ∏ j ∈ (Finset.univ.erase a).erase b, weightedLogisticNeg (x j) (w j) (θ j) lam := by
    positivity
  linarith

/-- Threshold semantics for the weighted-sum OR gate: fixing all coordinates except $a$,
$\Phi_{\mathrm{WS}}^{\mathrm{OR}}$ reaches $1/2$ at
$x_a^* = (\theta - \sum_{j \neq a} w_j x_j) / w_a$. -/
theorem wsOr_update_eq_half_iff {m : ℕ} {w : Fin m → ℝ} {θ μ : ℝ} {x : Fin m → ℝ}
    {a : Fin m} {u : ℝ} (hμ : μ ≠ 0) (hwa : w a ≠ 0) :
    wsOr w θ μ (Function.update x a u) = 1 / 2 ↔
      u = (θ - ∑ j ∈ Finset.univ.erase a, w j * x j) / w a := by
  rw [wsOr_def, samuilikWeightedSum_def, sum_update_mul, sigmoid_eq_half_iff]
  constructor
  · intro h
    have hsub := (mul_eq_zero.mp h).resolve_left hμ
    rw [eq_div_iff hwa]
    linarith
  · intro hu
    rw [hu, mul_div_cancel₀ _ hwa]
    ring

/-- Equal-weight specialisation of the weighted-sum OR threshold ($w_j = 1$, $\theta = m/2$):
$x_a^* = m/2 - \sum_{j \neq a} x_j$, exhibiting the three sign regimes (positive, zero,
negative). -/
theorem wsOr_equal_weight_threshold_regimes {m : ℕ} {μ : ℝ} (hμ : μ ≠ 0)
    (x : Fin m → ℝ) (a : Fin m) :
    samuilikPrescribedTheta (fun _ : Fin m ↦ (1 : ℝ)) = (m : ℝ) / 2 ∧
    (∀ u : ℝ, wsOr (fun _ : Fin m ↦ 1) ((m : ℝ) / 2) μ (Function.update x a u) = 1 / 2 ↔
      u = (m : ℝ) / 2 - ∑ j ∈ Finset.univ.erase a, x j) ∧
    (∑ j ∈ Finset.univ.erase a, x j < (m : ℝ) / 2 →
      0 < (m : ℝ) / 2 - ∑ j ∈ Finset.univ.erase a, x j) ∧
    (∑ j ∈ Finset.univ.erase a, x j = (m : ℝ) / 2 →
      (m : ℝ) / 2 - ∑ j ∈ Finset.univ.erase a, x j = 0) ∧
    ((m : ℝ) / 2 < ∑ j ∈ Finset.univ.erase a, x j →
      (m : ℝ) / 2 - ∑ j ∈ Finset.univ.erase a, x j < 0) := by
  refine ⟨?_, ?_, fun h ↦ by linarith, fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [samuilikPrescribedTheta_def]
    simp
  · intro u
    have h := wsOr_update_eq_half_iff (w := fun _ : Fin m ↦ (1 : ℝ)) (θ := (m : ℝ) / 2)
      (x := x) (a := a) (u := u) hμ one_ne_zero
    simpa only [one_mul, div_one] using h

/-- Per-variable inflection characterisation for the De Morgan OR gate: fixing all coordinates
except $a$, the second derivative with respect to $x_a$ vanishes iff $x_a = \theta_a / w_a$,
independently of all other inputs and of the network size $m$. -/
theorem dmOr_second_deriv_eq_zero_iff {m : ℕ} {w θ : Fin m → ℝ} {lam : ℝ} {x : Fin m → ℝ}
    {a : Fin m} {u : ℝ} (hlam : lam ≠ 0) (hwa : w a ≠ 0) :
    deriv (fun s ↦ deriv (fun t ↦ dmOr w θ lam (Function.update x a t)) s) u = 0 ↔
      u = θ a / w a := by
  set Q : ℝ := ∏ j ∈ Finset.univ.erase a, weightedLogisticNeg (x j) (w j) (θ j) lam
  have hQ : 0 < Q := Finset.prod_pos fun j _ ↦ weightedLogisticNeg_pos _ _ _ _
  have h1 : (fun s ↦ deriv (fun t ↦ dmOr w θ lam (Function.update x a t)) s) =
      fun s ↦ (lam * w a * Q) *
        (weightedLogisticPos s (w a) (θ a) lam * (1 - weightedLogisticPos s (w a) (θ a) lam)) := by
    ext s
    rw [(hasDerivAt_dmOr_update w θ lam x a s).deriv]
    ring
  rw [h1]
  have hp := hasDerivAt_weightedLogisticPos u (w a) (θ a) lam
  have hd : HasDerivAt
      (fun s ↦ (lam * w a * Q) *
        (weightedLogisticPos s (w a) (θ a) lam * (1 - weightedLogisticPos s (w a) (θ a) lam)))
      ((lam * w a * Q) *
        ((lam * w a * weightedLogisticPos u (w a) (θ a) lam *
          (1 - weightedLogisticPos u (w a) (θ a) lam)) *
            (1 - weightedLogisticPos u (w a) (θ a) lam) +
          weightedLogisticPos u (w a) (θ a) lam *
            -(lam * w a * weightedLogisticPos u (w a) (θ a) lam *
              (1 - weightedLogisticPos u (w a) (θ a) lam)))) u :=
    (hp.mul (hp.const_sub 1)).const_mul (lam * w a * Q)
  rw [hd.deriv]
  set p := weightedLogisticPos u (w a) (θ a) lam
  have hfact : (lam * w a * Q) *
      ((lam * w a * p * (1 - p)) * (1 - p) + p * -(lam * w a * p * (1 - p))) =
      (lam ^ 2 * w a ^ 2 * Q * p * (1 - p)) * (1 - 2 * p) := by ring
  rw [hfact]
  have hpref : lam ^ 2 * w a ^ 2 * Q * p * (1 - p) ≠ 0 := by
    have hp0 : 0 < p := weightedLogisticPos_pos _ _ _ _
    have hp1 : 0 < 1 - p := sub_pos.mpr (weightedLogisticPos_lt_one _ _ _ _)
    have hlam2 : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam
    have hwa2 : 0 < w a ^ 2 := sq_pos_of_ne_zero hwa
    exact ne_of_gt (by positivity)
  rw [mul_eq_zero, or_iff_right hpref]
  have h2 : 1 - 2 * p = 0 ↔ p = 1 / 2 := by constructor <;> intro h <;> linarith
  rw [h2]
  exact weightedLogisticPos_eq_half_iff hwa hlam

/-- Single-activator sufficiency for the weighted-sum OR gate: with all other activators at $0$,
sending $x_a \to +\infty$ drives $\Phi_{\mathrm{WS}}^{\mathrm{OR}}$ to $1$. -/
theorem tendsto_wsOr_single_activator {m : ℕ} {w : Fin m → ℝ} {θ μ : ℝ} {a : Fin m}
    (hwa : 0 < w a) (hμ : 0 < μ) :
    Tendsto (fun u ↦ wsOr w θ μ (Function.update 0 a u)) atTop (𝓝 1) := by
  have hfun : (fun u ↦ wsOr w θ μ (Function.update 0 a u)) =
      Real.sigmoid ∘ fun u ↦ μ * (w a * u - θ) := by
    ext u
    rw [wsOr_def, samuilikWeightedSum_def, sum_update_mul, Function.comp_apply]
    simp
  rw [hfun]
  have hlin : Tendsto (fun u : ℝ ↦ μ * (w a * u - θ)) atTop atTop :=
    ((tendsto_id.const_mul_atTop hwa).atTop_add tendsto_const_nhds).const_mul_atTop hμ
  exact Real.tendsto_sigmoid_atTop.comp hlin

/-- Single-activator sufficiency for the De Morgan OR gate: with all other activators at $0$,
sending $x_a \to +\infty$ drives $\Phi_{\mathrm{DM}}^{\mathrm{OR}}$ to $1$. -/
theorem tendsto_dmOr_single_activator {m : ℕ} {w θ : Fin m → ℝ} {lam : ℝ} {a : Fin m}
    (hwa : 0 < w a) (hlam : 0 < lam) :
    Tendsto (fun u ↦ dmOr w θ lam (Function.update 0 a u)) atTop (𝓝 1) := by
  set C : ℝ := ∏ j ∈ Finset.univ.erase a, weightedLogisticNeg 0 (w j) (θ j) lam
  have hfun : (fun u ↦ dmOr w θ lam (Function.update 0 a u)) =
      fun u ↦ 1 - weightedLogisticNeg u (w a) (θ a) lam * C := by
    ext u
    rw [dmOr_def]
    congr 1
    exact prod_update_apply (fun j r ↦ weightedLogisticNeg r (w j) (θ j) lam) 0 a u
  rw [hfun]
  have hq : Tendsto (fun u ↦ weightedLogisticNeg u (w a) (θ a) lam) atTop (𝓝 0) := by
    have hrew : (fun u ↦ weightedLogisticNeg u (w a) (θ a) lam) =
        (fun z ↦ logisticNeg z (θ a) lam) ∘ fun u ↦ w a * u := by
      ext u; exact weightedLogisticNeg_def u (w a) (θ a) lam
    rw [hrew]
    exact (tendsto_logisticNeg_atTop hlam).comp (tendsto_id.const_mul_atTop hwa)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hq.mul_const C)

/-- Basal expression of the weighted-sum OR gate at $x = 0$:
$\Phi_{\mathrm{WS}}^{\mathrm{OR}}(0) = (1 + e^{\mu\theta})^{-1}$. -/
theorem wsOr_zero {m : ℕ} (w : Fin m → ℝ) (θ μ : ℝ) :
    wsOr w θ μ 0 = 1 / (1 + Real.exp (μ * θ)) := by
  rw [wsOr_def, samuilikWeightedSum_def, Real.sigmoid_def, one_div]
  simp

/-- When $\mu \theta > 0$, the basal expression of `wsOr` at $x = 0$ is strictly below $1/2$. -/
theorem wsOr_zero_lt_half {m : ℕ} (w : Fin m → ℝ) {θ μ : ℝ} (hμθ : 0 < μ * θ) :
    wsOr w θ μ 0 < 1 / 2 := by
  rw [wsOr_zero]
  have hexp : 1 < Real.exp (μ * θ) := Real.one_lt_exp_iff.mpr hμθ
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Under equal weights ($w_j = 1$) and the prescribed threshold $\theta = m/2$, the basal
weighted-sum OR output decays to $0$ as the number of activators $m \to \infty$. -/
theorem tendsto_wsOr_zero_equal_weight {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun m : ℕ ↦ wsOr (fun _ : Fin m ↦ (1 : ℝ)) ((m : ℝ) / 2) μ 0) atTop (𝓝 0) := by
  have hfun : (fun m : ℕ ↦ wsOr (fun _ : Fin m ↦ (1 : ℝ)) ((m : ℝ) / 2) μ 0) =
      fun m : ℕ ↦ (1 + Real.exp (μ * ((m : ℝ) / 2)))⁻¹ := by
    ext m
    rw [wsOr_zero, one_div]
  rw [hfun]
  have harg : Tendsto (fun m : ℕ ↦ μ * ((m : ℝ) / 2)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2)).const_mul_atTop hμ
  have hden : Tendsto (fun m : ℕ ↦ 1 + Real.exp (μ * ((m : ℝ) / 2))) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (Real.tendsto_exp_atTop.comp harg)
  exact tendsto_inv_atTop_zero.comp hden

/-- Basal expression of the De Morgan OR gate at $x = 0$:
$\Phi_{\mathrm{DM}}^{\mathrm{OR}}(0) = 1 - \prod_j (1 + e^{-\lambda \theta_j})^{-1}$. -/
theorem dmOr_zero {m : ℕ} (w θ : Fin m → ℝ) (lam : ℝ) :
    dmOr w θ lam 0 = 1 - ∏ j, 1 / (1 + Real.exp (-(lam * θ j))) := by
  rw [dmOr_def]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Pi.zero_apply, weightedLogisticNeg_def, mul_zero, logisticNeg_zero]

/-- For $m \ge 1$, the basal expression of the De Morgan OR gate at $x = 0$ lies strictly in
$(0, 1)$. -/
theorem dmOr_zero_mem_Ioo {m : ℕ} (hm : 1 ≤ m) (w θ : Fin m → ℝ) (lam : ℝ) :
    dmOr w θ lam 0 ∈ Ioo (0 : ℝ) 1 := by
  rw [dmOr_def]
  simp only [Pi.zero_apply]
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hpos : 0 < ∏ j : Fin m, weightedLogisticNeg (0 : ℝ) (w j) (θ j) lam :=
    Finset.prod_pos fun j _ ↦ weightedLogisticNeg_pos _ _ _ _
  have hlt : ∏ j : Fin m, weightedLogisticNeg (0 : ℝ) (w j) (θ j) lam < 1 :=
    prod_lt_one_of_mem_Ioo Finset.univ_nonempty
      (fun j _ ↦ weightedLogisticNeg_pos _ _ _ _)
      (fun j _ ↦ weightedLogisticNeg_lt_one _ _ _ _)
  exact ⟨by linarith, by linarith⟩

/-- Adding an activator strictly increases the basal output of the De Morgan OR gate at $x = 0$. -/
theorem dmOr_zero_strict_increase_add_activator {m : ℕ} (w θ : Fin (m + 1) → ℝ) (lam : ℝ) :
    dmOr (fun j : Fin m ↦ w j.castSucc) (fun j : Fin m ↦ θ j.castSucc) lam 0 <
      dmOr w θ lam 0 := by
  rw [dmOr_def, dmOr_def, Fin.prod_univ_castSucc]
  simp only [Pi.zero_apply]
  set P : ℝ := ∏ j : Fin m, weightedLogisticNeg (0 : ℝ) (w j.castSucc) (θ j.castSucc) lam
  have hP : 0 < P := Finset.prod_pos fun j _ ↦ weightedLogisticNeg_pos _ _ _ _
  have hlast : weightedLogisticNeg (0 : ℝ) (w (Fin.last m)) (θ (Fin.last m)) lam < 1 :=
    weightedLogisticNeg_lt_one _ _ _ _
  have hmul : P * weightedLogisticNeg (0 : ℝ) (w (Fin.last m)) (θ (Fin.last m)) lam < P := by
    nlinarith
  linarith

/-! ### Section 6.5: NOR Gate Comparison and Sign-Flip Pathology -/

/-- Weighted De Morgan product NOR gate $\Phi_{\mathrm{DM}}^{\mathrm{NOR}}(x)
= \prod_j f^-(w_j x_j, \theta_j, \lambda)$. -/
noncomputable def dmNor {m : ℕ} (w θ : Fin m → ℝ) (lam : ℝ) (x : Fin m → ℝ) : ℝ :=
  ∏ j, weightedLogisticNeg (x j) (w j) (θ j) lam

theorem dmNor_def {m : ℕ} (w θ : Fin m → ℝ) (lam : ℝ) (x : Fin m → ℝ) :
    dmNor w θ lam x = ∏ j, weightedLogisticNeg (x j) (w j) (θ j) lam := by rfl

/-- Explicit exponential form of the weighted De Morgan NOR gate. -/
theorem dmNor_eq_prod_inv {m : ℕ} (w θ : Fin m → ℝ) (lam : ℝ) (x : Fin m → ℝ) :
    dmNor w θ lam x = ∏ j, 1 / (1 + Real.exp (lam * (w j * x j - θ j))) := by
  rw [dmNor_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [weightedLogisticNeg_def, logisticNeg_eq_inv]

/-- Exact complement duality between the De Morgan OR and NOR gates:
$\Phi_{\mathrm{DM}}^{\mathrm{NOR}} = 1 - \Phi_{\mathrm{DM}}^{\mathrm{OR}}$. -/
theorem dmNor_eq_one_sub_dmOr {m : ℕ} (w θ : Fin m → ℝ) (lam : ℝ) (x : Fin m → ℝ) :
    dmNor w θ lam x = 1 - dmOr w θ lam x := by
  rw [dmNor_def, dmOr_def]
  ring

/-- Sign-flip pathology for a pure-inhibitor Samuilik NOR gate: whenever $m \ge 1$ and all weights
are negative, the prescribed shared threshold $\theta = \frac{1}{2} \sum_j w_j$ is strictly
negative. -/
theorem samuilikPrescribedTheta_neg_of_neg_weights {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : ∀ j, w j < 0) :
    samuilikPrescribedTheta w < 0 := by
  rw [samuilikPrescribedTheta_def]
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hsum : ∑ j : Fin m, w j < 0 :=
    Finset.sum_neg (fun j _ ↦ hw j) Finset.univ_nonempty
  linarith

/-- For $m$ unit-weight repressors ($w_j = -1$), the Samuilik prescribed shared threshold equals
$-m/2$. -/
theorem samuilikPrescribedTheta_all_neg_one (m : ℕ) :
    samuilikPrescribedTheta (fun _ : Fin m ↦ (-1 : ℝ)) = -(m : ℝ) / 2 := by
  rw [samuilikPrescribedTheta_def]
  simp [neg_div]

/-- For $m$ unit-weight repressors ($w_j = -1$), the Samuilik prescribed shared threshold diverges
to $-\infty$ as $m \to \infty$. -/
theorem tendsto_samuilikPrescribedTheta_all_neg_one :
    Tendsto (fun m : ℕ ↦ samuilikPrescribedTheta (fun _ : Fin m ↦ (-1 : ℝ))) atTop atBot := by
  have hfun : (fun m : ℕ ↦ samuilikPrescribedTheta (fun _ : Fin m ↦ (-1 : ℝ))) =
      fun m : ℕ ↦ -((m : ℝ) / 2) := by
    ext m
    rw [samuilikPrescribedTheta_all_neg_one, neg_div]
  rw [hfun]
  exact tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))

/-! ### Section 7: Control Advantages, Feedback Linearisation, and Exact Tracking -/

/-- Basal activation positivity of the logistic kernel versus vanishing of the Hill kernel at
$x = 0$. -/
theorem basal_activation_logistic_pos_vs_hill {θ lam n : ℝ} (hn : 0 < n) :
    logisticPos 0 θ lam = 1 / (1 + Real.exp (lam * θ)) ∧
    0 < logisticPos 0 θ lam ∧
    hillPos 0 θ n = 0 :=
  ⟨logisticPos_zero θ lam, logisticPos_pos 0 θ lam, hillPos_zero hn⟩

/-- Tunable logistic repression baseline in $(1/2, 1)$ at $x = 0$ versus rigidly fixed Hill
baseline $h^-(0) = 1$. -/
theorem basal_repression_logistic_tunable_vs_hill {θ lam n : ℝ}
    (hθ : 0 < θ) (hlam : 0 < lam) (hn : 0 < n) :
    logisticNeg 0 θ lam = 1 / (1 + Real.exp (-(lam * θ))) ∧
    logisticNeg 0 θ lam ∈ Ioo (1 / 2 : ℝ) 1 ∧
    hillNeg 0 θ n = 1 :=
  ⟨logisticNeg_zero θ lam, ⟨logisticNeg_zero_gt_half hθ hlam, logisticNeg_lt_one 0 θ lam⟩,
    hillNeg_zero hθ hn⟩

/-- Decoupled maximum slope $\lambda/4$ of the logistic activation at $x = \theta$ (independent of
$\theta$) versus the coupled Hill slope $n/(4\theta)$. -/
theorem max_slope_logistic_decoupled_vs_hill {θ lam n : ℝ} (hθ : 0 < θ) :
    deriv (fun x ↦ logisticPos x θ lam) θ = lam / 4 ∧
    deriv (fun x ↦ hillPos x θ n) θ = n / (4 * θ) :=
  ⟨deriv_logisticPos_self θ lam, (hasDerivAt_hillPos_self hθ).deriv⟩

/-- Scaled repression normalisation $f^-_{\mathrm{scaled}}(x, \theta, \lambda) =
(1 + e^{-\lambda\theta}) f^-(x, \theta, \lambda)$ restoring unit value at $x = 0$. -/
noncomputable def logisticNegScaled (x θ lam : ℝ) : ℝ :=
  (1 + Real.exp (-(lam * θ))) * logisticNeg x θ lam

theorem logisticNegScaled_def (x θ lam : ℝ) :
    logisticNegScaled x θ lam = (1 + Real.exp (-(lam * θ))) * logisticNeg x θ lam := by rfl

@[simp]
theorem logisticNegScaled_zero (θ lam : ℝ) : logisticNegScaled 0 θ lam = 1 := by
  rw [logisticNegScaled_def, logisticNeg_zero]
  have hpos : 1 + Real.exp (-(lam * θ)) ≠ 0 := by positivity
  field_simp [hpos]

theorem logisticNegScaled_pos (x θ lam : ℝ) : 0 < logisticNegScaled x θ lam := by
  rw [logisticNegScaled_def]
  have h1 : 0 < 1 + Real.exp (-(lam * θ)) := by positivity
  exact mul_pos h1 (logisticNeg_pos x θ lam)

theorem logisticNegScaled_le_one_of_nonneg {x θ lam : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x) :
    logisticNegScaled x θ lam ≤ 1 := by
  rw [← logisticNegScaled_zero θ lam, logisticNegScaled_def, logisticNegScaled_def]
  have h1 : 0 ≤ 1 + Real.exp (-(lam * θ)) := by positivity
  exact mul_le_mul_of_nonneg_left ((logisticNeg_strictAnti hlam).antitone hx) h1

/-- Exact feedback-linearisation control law
$u(y, v) = \frac{1}{\kappa y}\bigl(\gamma f^{-1}(y) + \frac{v}{\lambda y(1 - y)}\bigr)$. -/
noncomputable def feedbackLinearLaw (κ γ lam θ y v : ℝ) : ℝ :=
  (1 / (κ * y)) * (γ * logitInv y θ lam + v / (lam * y * (1 - y)))

theorem feedbackLinearLaw_def (κ γ lam θ y v : ℝ) :
    feedbackLinearLaw κ γ lam θ y v =
      (1 / (κ * y)) * (γ * logitInv y θ lam + v / (lam * y * (1 - y))) := by rfl

/-- Exact closed-loop integrator reduction: applying `feedbackLinearLaw` to the controlled scalar
gene $\dot{x} = u \kappa f^+(x, \theta, \lambda) - \gamma x$ cancels the sigmoid nonlinearity and
reduces the normalised output $y = f^+(x, \theta, \lambda)$ to the integrator $\dot{y} = v$. -/
theorem hasDerivWithinAt_feedback_linearised {x u v : ℝ → ℝ} {κ γ lam θ t : ℝ}
    (hκ : κ ≠ 0) (hlam : lam ≠ 0)
    (hx : HasDerivWithinAt x (u t * κ * logisticPos (x t) θ lam - γ * x t) (Ici 0) t)
    (hu : u t = feedbackLinearLaw κ γ lam θ (logisticPos (x t) θ lam) (v t)) :
    HasDerivWithinAt (fun s ↦ logisticPos (x s) θ lam) (v t) (Ici 0) t := by
  have hcomp : HasDerivWithinAt (fun s ↦ logisticPos (x s) θ lam)
      (lam * logisticPos (x t) θ lam * (1 - logisticPos (x t) θ lam) *
        (u t * κ * logisticPos (x t) θ lam - γ * x t)) (Ici 0) t :=
    (hasDerivAt_logisticPos (x t) θ lam).comp_hasDerivWithinAt t hx
  convert hcomp using 1
  set y := logisticPos (x t) θ lam
  have hy0 : y ≠ 0 := ne_of_gt (logisticPos_pos (x t) θ lam)
  have hy1 : 1 - y ≠ 0 := ne_of_gt (sub_pos.mpr (logisticPos_lt_one (x t) θ lam))
  rw [hu, feedbackLinearLaw_def, logitInv_logisticPos hlam]
  field_simp [hκ, hlam, hy0, hy1]
  ring

/-- Uniform boundedness of the feedback-linearisation control law on every compact subinterval
$[\eta, 1 - \eta] \subset (0, 1)$ for bounded auxiliary inputs $|v| \le M$. -/
theorem feedbackLinearLaw_bounded_on_Icc {κ γ lam θ η M : ℝ}
    (hκ : κ ≠ 0) (hlam : lam ≠ 0) (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∃ U > 0, ∀ y ∈ Icc η (1 - η), ∀ v : ℝ, |v| ≤ M →
      |feedbackLinearLaw κ γ lam θ y v| ≤ U := by
  have h1η : 0 < 1 - η := by linarith
  have hratio_gt : 1 < (1 - η) / η := by
    rw [one_lt_div hη0]
    linarith
  have hlog_nonneg : 0 ≤ Real.log ((1 - η) / η) := Real.log_nonneg (le_of_lt hratio_gt)
  set U : ℝ := (1 / (|κ| * η)) *
    (|γ| * (|θ| + |lam|⁻¹ * Real.log ((1 - η) / η)) + max M 0 / (|lam| * η ^ 2)) + 1
  have hκ_pos : 0 < |κ| := abs_pos.mpr hκ
  have hlam_pos : 0 < |lam| := abs_pos.mpr hlam
  have hU_pos : 0 < U := by positivity
  refine ⟨U, hU_pos, fun y hy v hv ↦ ?_⟩
  have hy_pos : 0 < y := lt_of_lt_of_le hη0 hy.1
  have h1y_pos : 0 < 1 - y := by linarith [hy.2]
  have h1y_ge : η ≤ 1 - y := by linarith [hy.2]
  have h1y_le : 1 - y ≤ 1 - η := by linarith [hy.1]
  have hpref_le : |1 / (κ * y)| ≤ 1 / (|κ| * η) := by
    rw [abs_div, abs_one, abs_mul, abs_of_pos hy_pos]
    exact one_div_le_one_div_of_le (mul_pos hκ_pos hη0)
      (mul_le_mul_of_nonneg_left hy.1 (le_of_lt hκ_pos))
  have hlog_le : |Real.log (y / (1 - y))| ≤ Real.log ((1 - η) / η) := by
    have hhi : y / (1 - y) ≤ (1 - η) / η :=
      div_le_div₀ (le_of_lt h1η) hy.2 hη0 h1y_ge
    have hlo : η / (1 - η) ≤ y / (1 - y) :=
      div_le_div₀ (le_of_lt hy_pos) hy.1 h1y_pos h1y_le
    rw [abs_le]
    refine ⟨?_, Real.log_le_log (div_pos hy_pos h1y_pos) hhi⟩
    have hneg : -Real.log ((1 - η) / η) = Real.log (η / (1 - η)) := by
      rw [← Real.log_inv, inv_div]
    rw [hneg]
    exact Real.log_le_log (div_pos hη0 h1η) hlo
  have hlogit_le : |logitInv y θ lam| ≤ |θ| + |lam|⁻¹ * Real.log ((1 - η) / η) := by
    rw [logitInv_def]
    calc |θ + lam⁻¹ * Real.log (y / (1 - y))|
        ≤ |θ| + |lam⁻¹ * Real.log (y / (1 - y))| := abs_add_le _ _
      _ = |θ| + |lam|⁻¹ * |Real.log (y / (1 - y))| := by rw [abs_mul, abs_inv]
      _ ≤ |θ| + |lam|⁻¹ * Real.log ((1 - η) / η) := by gcongr
  have hprod_ge : η ^ 2 ≤ y * (1 - y) := by
    rw [sq]
    exact mul_le_mul hy.1 h1y_ge (le_of_lt hη0) (le_of_lt hy_pos)
  have hden_ge : |lam| * η ^ 2 ≤ |lam * y * (1 - y)| := by
    rw [abs_mul, abs_mul, abs_of_pos hy_pos, abs_of_pos h1y_pos, mul_assoc]
    exact mul_le_mul_of_nonneg_left hprod_ge (le_of_lt hlam_pos)
  have hv_le : |v / (lam * y * (1 - y))| ≤ max M 0 / (|lam| * η ^ 2) := by
    rw [abs_div]
    exact div_le_div₀ (le_max_right M 0) (le_trans hv (le_max_left M 0)) (by positivity) hden_ge
  have hsum_le : |γ * logitInv y θ lam + v / (lam * y * (1 - y))| ≤
      |γ| * (|θ| + |lam|⁻¹ * Real.log ((1 - η) / η)) + max M 0 / (|lam| * η ^ 2) := by
    calc |γ * logitInv y θ lam + v / (lam * y * (1 - y))|
        ≤ |γ * logitInv y θ lam| + |v / (lam * y * (1 - y))| := abs_add_le _ _
      _ = |γ| * |logitInv y θ lam| + |v / (lam * y * (1 - y))| := by rw [abs_mul]
      _ ≤ |γ| * (|θ| + |lam|⁻¹ * Real.log ((1 - η) / η)) + max M 0 / (|lam| * η ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hlogit_le (abs_nonneg γ)) hv_le
  rw [feedbackLinearLaw_def, abs_mul]
  have hmul_le := mul_le_mul hpref_le hsum_le (abs_nonneg _) (by positivity)
  linarith

/-- Exact exponential tracking via feedback linearisation: under the closed-loop feedback law
with auxiliary linear error feedback
$v(t) = \dot{y}_{\mathrm{ref}}(t) - K(y(t) - y_{\mathrm{ref}}(t))$,
the tracking error $e(t) = f^+(x(t), \theta, \lambda) - y_{\mathrm{ref}}(t)$ satisfies
$\dot{e} = -Ke$, $e(t) = e(0)e^{-Kt}$, $|e(t)| = |e(0)|e^{-Kt}$, and $|e(t)| \to 0$ as
$t \to \infty$. -/
theorem proposition_tracking {κ γ lam θ K η u_min u_max : ℝ}
    {y_ref y_ref' x u v : ℝ → ℝ}
    (hκ : 0 < κ) (_hγ : 0 < γ) (hlam : 0 < lam) (_hθ : 0 < θ) (hK : 0 < K)
    (_hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (_humin : 0 < u_min)
    (hyref : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y_ref (y_ref' t) (Ici 0) t)
    (_hyref_range : ∀ t ≥ 0, y_ref t ∈ Icc η (1 - η))
    (hx : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x (u t * κ * logisticPos (x t) θ lam - γ * x t) (Ici 0) t)
    (hu : ∀ t ≥ 0, u t = feedbackLinearLaw κ γ lam θ (logisticPos (x t) θ lam) (v t))
    (hv : ∀ t ≥ 0, v t = y_ref' t - K * (logisticPos (x t) θ lam - y_ref t))
    (_hu_sat : ∀ t ≥ 0, u t ∈ Icc u_min u_max) :
    let e : ℝ → ℝ := fun t ↦ logisticPos (x t) θ lam - y_ref t
    (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt e (-K * e t) (Ici 0) t) ∧
    (∀ t ≥ 0, e t = e 0 * Real.exp (-K * t)) ∧
    (∀ t ≥ 0, |e t| = |e 0| * Real.exp (-K * t)) ∧
    Tendsto (fun t ↦ |e t|) atTop (𝓝 0) := by
  intro e
  have he_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt e (-K * e t) (Ici 0) t := by
    intro t ht
    have hy : HasDerivWithinAt (fun s ↦ logisticPos (x s) θ lam) (v t) (Ici 0) t :=
      hasDerivWithinAt_feedback_linearised (ne_of_gt hκ) (ne_of_gt hlam) (hx t ht) (hu t ht)
    have hsub := hy.sub (hyref t ht)
    convert hsub using 1
    rw [hv t ht]
    dsimp only [e]
    ring
  have he_sol : ∀ t ≥ 0, e t = e 0 * Real.exp (-K * t) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · let g : ℝ → ℝ := fun s ↦ Real.exp (K * s) * e s
      have hg_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) s := by
        intro s hs
        have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (K * r)) (Real.exp (K * s) * K) s := by
          have h1 : HasDerivAt (fun r : ℝ ↦ K * r) K s := by
            simpa using (hasDerivAt_id s).const_mul K
          exact h1.exp
        have hmul := hexp.hasDerivWithinAt.mul (he_deriv s hs)
        convert hmul using 1
        ring
      have hg_cont : ContinuousOn g (Icc 0 t) := fun s hs ↦
        (hg_deriv s hs.1).continuousWithinAt.mono fun r hr ↦ hr.1
      have hg_ioo : ∀ s ∈ Ioo 0 t, HasDerivAt g 0 s := fun s hs ↦
        (hg_deriv s (le_of_lt hs.1)).hasDerivAt (Ici_mem_nhds hs.1)
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) ht_pos hg_cont hg_ioo
      have hgt_eq : g t = g 0 := by
        have hsub : g t - g 0 = 0 := by
          have hne : t - 0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht_pos)
          exact (div_eq_zero_iff.mp hc.symm).resolve_right hne
        linarith
      have hgt0 : Real.exp (K * t) * e t = e 0 := by simpa [g] using hgt_eq
      have hmul := congrArg (fun r ↦ Real.exp (-K * t) * r) hgt0
      rw [← mul_assoc, ← Real.exp_add, show -K * t + K * t = 0 by ring, Real.exp_zero, one_mul,
        mul_comm] at hmul
      exact hmul
  have he_abs : ∀ t ≥ 0, |e t| = |e 0| * Real.exp (-K * t) := by
    intro t ht
    rw [he_sol t ht, abs_mul, abs_of_pos (Real.exp_pos _)]
  have he_lim : Tendsto (fun t ↦ |e t|) atTop (𝓝 0) := by
    have hlim_rhs : Tendsto (fun t ↦ |e 0| * Real.exp (-K * t)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-K * t)) atTop (𝓝 0) := by
        have harg : Tendsto (fun t : ℝ ↦ -K * t) atTop atBot := by
          have h1 : Tendsto (fun t : ℝ ↦ K * t) atTop atTop :=
            tendsto_id.const_mul_atTop hK
          have h2 : Tendsto (fun t : ℝ ↦ -(K * t)) atTop atBot :=
            tendsto_neg_atTop_atBot.comp h1
          simpa only [neg_mul] using h2
        exact Real.tendsto_exp_atBot.comp harg
      simpa using hexp.const_mul |e 0|
    refine hlim_rhs.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (he_abs t ht).symm
  exact ⟨he_deriv, he_sol, he_abs, he_lim⟩

/-- Dynamic non-vacuity witness for `proposition_tracking` with strictly non-zero initial error
$e(0) = 1/8$: all hypotheses hold simultaneously on $[0, \infty)$ with strictly positive bounded
actuator command $u(t) \in [1/2, 5]$. -/
theorem proposition_tracking_nonvacuous :
    ∃ (κ γ lam θ K η u_min u_max : ℝ) (y_ref y_ref' x u v : ℝ → ℝ),
      0 < κ ∧ 0 < γ ∧ 0 < lam ∧ 0 < θ ∧ 0 < K ∧
      η ∈ Ioo (0 : ℝ) (1 / 2) ∧ 0 < u_min ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y_ref (y_ref' t) (Ici 0) t) ∧
      (∀ t ≥ 0, y_ref t ∈ Icc η (1 - η)) ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt x (u t * κ * logisticPos (x t) θ lam - γ * x t) (Ici 0) t) ∧
      (∀ t ≥ 0, u t = feedbackLinearLaw κ γ lam θ (logisticPos (x t) θ lam) (v t)) ∧
      (∀ t ≥ 0, v t = y_ref' t - K * (logisticPos (x t) θ lam - y_ref t)) ∧
      (∀ t ≥ 0, u t ∈ Icc u_min u_max) ∧
      logisticPos (x 0) θ lam - y_ref 0 ≠ 0 := by
  let y : ℝ → ℝ := fun t ↦ 1 / 2 + (1 / 8) * Real.exp (-t)
  let x : ℝ → ℝ := fun t ↦ logitInv (y t) 1 1
  let v : ℝ → ℝ := fun t ↦ -(1 / 8) * Real.exp (-t)
  let u : ℝ → ℝ := fun t ↦ feedbackLinearLaw 1 1 1 1 (y t) (v t)
  have hy_bounds : ∀ t ≥ 0, 1 / 2 < y t ∧ y t ≤ 5 / 8 := by
    intro t ht
    have he_pos : 0 < Real.exp (-t) := Real.exp_pos _
    have he_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  have hlog_eq : ∀ t ≥ 0, logisticPos (x t) 1 1 = y t := by
    intro t ht
    have hb := hy_bounds t ht
    exact logisticPos_logitInv (by linarith) (by linarith) one_ne_zero
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (v t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
    have h2 := (h1.exp.const_mul (1 / 8 : ℝ)).const_add (1 / 2 : ℝ)
    convert h2 using 1
    dsimp [v]
    ring
  have hx_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x (u t * 1 * logisticPos (x t) 1 1 - 1 * x t) (Ici 0) t := by
    intro t ht
    have hb := hy_bounds t ht
    have hy0 : 0 < y t := by linarith
    have hy1 : 0 < 1 - y t := by linarith
    have hratio : HasDerivAt (fun r : ℝ ↦ r / (1 - r)) (1 / (1 - y t) ^ 2) (y t) := by
      have hd := (hasDerivAt_id' (y t)).fun_div
        ((hasDerivAt_id' (y t)).const_sub 1) (ne_of_gt hy1)
      convert hd using 1
      field_simp [ne_of_gt hy1]
      ring
    have hlogit : HasDerivAt (fun r : ℝ ↦ logitInv r 1 1) (1 / (y t * (1 - y t))) (y t) := by
      have hfun : (fun r : ℝ ↦ logitInv r 1 1) = fun r ↦ 1 + Real.log (r / (1 - r)) := by
        ext r; rw [logitInv_def]; simp
      rw [hfun]
      have hlog := (hratio.log (ne_of_gt (div_pos hy0 hy1))).const_add 1
      convert hlog using 1
      field_simp [ne_of_gt hy0, ne_of_gt hy1]
    have hcomp : HasDerivWithinAt x (1 / (y t * (1 - y t)) * v t) (Ici 0) t :=
      (hlogit.comp t (hy_deriv t)).hasDerivWithinAt (s := Ici 0)
    convert hcomp using 1
    rw [hlog_eq t ht]
    dsimp only [u, x]
    rw [feedbackLinearLaw_def]
    field_simp [ne_of_gt hy0, ne_of_gt hy1]
    ring
  have hu_bounds : ∀ t ≥ 0, u t ∈ Icc (1 / 2 : ℝ) 5 := by
    intro t ht
    have hb := hy_bounds t ht
    have hy0 : 0 < y t := by linarith
    have h1y0 : 0 < 1 - y t := by linarith
    have hratio_ge : 1 ≤ y t / (1 - y t) := by
      rw [one_le_div h1y0]
      linarith
    have hratio_le : y t / (1 - y t) ≤ 5 / 3 := by
      rw [div_le_div_iff₀ h1y0 (by norm_num)]
      linarith
    have hlog_ge : 0 ≤ Real.log (y t / (1 - y t)) := Real.log_nonneg hratio_ge
    have hlog_le : Real.log (y t / (1 - y t)) ≤ 1 := by
      have h53 : (5 / 3 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      calc Real.log (y t / (1 - y t))
          ≤ Real.log (5 / 3) := Real.log_le_log (div_pos hy0 h1y0) hratio_le
        _ ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) (le_of_lt h53)
        _ = 1 := Real.log_exp 1
    have hlogit_ge : 1 ≤ logitInv (y t) 1 1 := by
      rw [logitInv_def]; simp; linarith
    have hlogit_le : logitInv (y t) 1 1 ≤ 2 := by
      rw [logitInv_def]; simp; linarith
    have hv_nonpos : v t ≤ 0 := by
      dsimp [v]
      have : 0 < Real.exp (-t) := Real.exp_pos _
      linarith
    have hv_ge : -(1 / 8 : ℝ) ≤ v t := by
      dsimp [v]
      have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hprod_ge : 15 / 64 ≤ y t * (1 - y t) := by nlinarith
    have hv_div_le : v t / (y t * (1 - y t)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hv_nonpos (mul_nonneg (le_of_lt hy0) (le_of_lt h1y0))
    have hv_div_ge : -(2 / 3 : ℝ) ≤ v t / (y t * (1 - y t)) := by
      rw [le_div_iff₀ (mul_pos hy0 h1y0)]
      nlinarith
    have hbr_ge : 1 / 3 ≤ 1 * logitInv (y t) 1 1 + v t / (1 * y t * (1 - y t)) := by
      simp only [one_mul]; linarith
    have hbr_le : 1 * logitInv (y t) 1 1 + v t / (1 * y t * (1 - y t)) ≤ 2 := by
      simp only [one_mul]; linarith
    dsimp only [u]
    rw [feedbackLinearLaw_def, one_mul]
    have hinv_ge : 8 / 5 ≤ 1 / y t := by
      rw [div_le_div_iff₀ (by norm_num) hy0]; linarith
    have hinv_le : 1 / y t ≤ 2 := by
      rw [div_le_iff₀ hy0]; linarith
    exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨1, 1, 1, 1, 1, 1 / 4, 1 / 2, 5, fun _ ↦ 1 / 2, fun _ ↦ 0, x, u, v,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, by norm_num,
    fun t _ ↦ hasDerivWithinAt_const t (Ici 0) (1 / 2 : ℝ),
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩,
    hx_deriv,
    fun t ht ↦ by rw [hlog_eq t ht],
    fun t ht ↦ by rw [hlog_eq t ht]; dsimp [y, v]; ring,
    hu_bounds,
    ?_⟩
  rw [hlog_eq 0 le_rfl]
  dsimp [y]
  norm_num

/-! ### Sections 7.3–7.4: Multi-Dimensional Controlled Production and Boundary-Layer Saturation -/

/-- Multi-dimensional steepness-modulated product-of-logistics production function
$\prod_{j \in A} f^+(x_j, \theta_j, u_j \lambda) \cdot
\prod_{k \in R} f^-(x_k, \theta_k, u_k \lambda)$. -/
noncomputable def steepnessModulatedProd {ι : Type*} (A R : Finset ι)
    (uA uR θA θR : ι → ℝ) (lam : ℝ) (x : ι → ℝ) : ℝ :=
  (∏ j ∈ A, logisticPos (x j) (θA j) (uA j * lam)) *
    (∏ k ∈ R, logisticNeg (x k) (θR k) (uR k * lam))

/-- Multi-dimensional weight-modulated product-of-logistics production function
$\prod_{j \in A} f^+(u_j x_j, \theta_j, \lambda) \cdot
\prod_{k \in R} f^-(u_k x_k, \theta_k, \lambda)$. -/
noncomputable def weightModulatedProd {ι : Type*} (A R : Finset ι)
    (uA uR θA θR : ι → ℝ) (lam : ℝ) (x : ι → ℝ) : ℝ :=
  (∏ j ∈ A, weightedLogisticPos (x j) (uA j) (θA j) lam) *
    (∏ k ∈ R, weightedLogisticNeg (x k) (uR k) (θR k) lam)

/-- Multi-dimensional product-of-Hill regulatory function
$\prod_{j \in A} h^+(x_j, \theta_j, n) \cdot \prod_{k \in R} h^-(x_k, \theta_k, n)$. -/
noncomputable def hillRegProd {ι : Type*} (A R : Finset ι)
    (θA θR : ι → ℝ) (n : ℝ) (x : ι → ℝ) : ℝ :=
  (∏ j ∈ A, hillPos (x j) (θA j) n) * (∏ k ∈ R, hillNeg (x k) (θR k) n)

theorem steepnessModulatedProd_def {ι : Type*} (A R : Finset ι)
    (uA uR θA θR : ι → ℝ) (lam : ℝ) (x : ι → ℝ) :
    steepnessModulatedProd A R uA uR θA θR lam x =
      (∏ j ∈ A, logisticPos (x j) (θA j) (uA j * lam)) *
        (∏ k ∈ R, logisticNeg (x k) (θR k) (uR k * lam)) := by rfl

theorem weightModulatedProd_def {ι : Type*} (A R : Finset ι)
    (uA uR θA θR : ι → ℝ) (lam : ℝ) (x : ι → ℝ) :
    weightModulatedProd A R uA uR θA θR lam x =
      (∏ j ∈ A, weightedLogisticPos (x j) (uA j) (θA j) lam) *
        (∏ k ∈ R, weightedLogisticNeg (x k) (uR k) (θR k) lam) := by rfl

theorem hillRegProd_def {ι : Type*} (A R : Finset ι)
    (θA θR : ι → ℝ) (n : ℝ) (x : ι → ℝ) :
    hillRegProd A R θA θR n x =
      (∏ j ∈ A, hillPos (x j) (θA j) n) * (∏ k ∈ R, hillNeg (x k) (θR k) n) := by rfl

/-- Steepness-modulated logistic production remains strictly positive at $x = 0$. -/
theorem steepnessModulatedProd_zero_pos {ι : Type*} (A R : Finset ι)
    (uA uR θA θR : ι → ℝ) (lam : ℝ) :
    0 < steepnessModulatedProd A R uA uR θA θR lam 0 := by
  rw [steepnessModulatedProd_def]
  exact mul_pos (Finset.prod_pos fun j _ ↦ logisticPos_pos _ _ _)
    (Finset.prod_pos fun k _ ↦ logisticNeg_pos _ _ _)

/-- Weight-modulated logistic production remains strictly positive at $x = 0$. -/
theorem weightModulatedProd_zero_pos {ι : Type*} (A R : Finset ι)
    (uA uR θA θR : ι → ℝ) (lam : ℝ) :
    0 < weightModulatedProd A R uA uR θA θR lam 0 := by
  rw [weightModulatedProd_def]
  exact mul_pos (Finset.prod_pos fun j _ ↦ weightedLogisticPos_pos _ _ _ _)
    (Finset.prod_pos fun k _ ↦ weightedLogisticNeg_pos _ _ _ _)

/-- By contrast, the Hill regulatory product vanishes identically whenever any activator
concentration reaches zero. -/
theorem hillRegProd_eq_zero_of_activator_zero {ι : Type*} {A R : Finset ι}
    {θA θR : ι → ℝ} {n : ℝ} {x : ι → ℝ} (hn : 0 < n) (hzero : ∃ j ∈ A, x j = 0) :
    hillRegProd A R θA θR n x = 0 := by
  rcases hzero with ⟨j, hj, hxj⟩
  rw [hillRegProd_def]
  have hprod : ∏ i ∈ A, hillPos (x i) (θA i) n = 0 :=
    Finset.prod_eq_zero hj (by rw [hxj, hillPos_zero hn])
  rw [hprod, zero_mul]

/-- Boundary-layer saturation function replacing the discontinuous sign function in sliding-mode
control: $\mathrm{sat}(s, \varepsilon) = s / \varepsilon$ for $|s| \le \varepsilon$ and
$\mathrm{sign}(s)$ for $|s| > \varepsilon$. -/
noncomputable def satBoundary (s ε : ℝ) : ℝ :=
  if |s| ≤ ε then s / ε else Real.sign s

theorem satBoundary_def (s ε : ℝ) :
    satBoundary s ε = if |s| ≤ ε then s / ε else Real.sign s := by rfl

theorem satBoundary_of_abs_le {s ε : ℝ} (h : |s| ≤ ε) :
    satBoundary s ε = s / ε := by
  rw [satBoundary_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

theorem satBoundary_of_abs_gt {s ε : ℝ} (h : ε < |s|) :
    satBoundary s ε = Real.sign s := by
  rw [satBoundary_def]
  exact ite_eq_right_iff.mpr fun hle ↦ absurd h (not_lt.mpr hle)

/-- For $\varepsilon > 0$, `satBoundary s ε` coincides with the clamped linear ramp
$\max(-1, \min(1, s / \varepsilon))$. -/
theorem satBoundary_eq_max_min {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    satBoundary s ε = max (-1 : ℝ) (min 1 (s / ε)) := by
  by_cases hle : |s| ≤ ε
  · rw [satBoundary_of_abs_le hle]
    have hbounds := abs_le.mp hle
    have hhi : s / ε ≤ 1 := (div_le_one hε).mpr hbounds.2
    have hlo : -1 ≤ s / ε := by rw [le_div_iff₀ hε]; linarith [hbounds.1]
    rw [min_eq_right hhi, max_eq_right hlo]
  · have hgt : ε < |s| := lt_of_not_ge hle
    rw [satBoundary_of_abs_gt hgt]
    rcases lt_or_gt_of_ne (show s ≠ 0 by
      intro hs; rw [hs, abs_zero] at hgt; linarith) with hneg | hpos
    · have hs : s < -ε := by rw [abs_of_neg hneg] at hgt; linarith
      have hdiv : s / ε < -1 := by rw [div_lt_iff₀ hε]; linarith
      rw [Real.sign_of_neg hneg, min_eq_right (by linarith), max_eq_left (le_of_lt hdiv)]
    · have hs : ε < s := by rw [abs_of_pos hpos] at hgt; exact hgt
      have hdiv : 1 < s / ε := (one_lt_div hε).mpr hs
      rw [Real.sign_of_pos hpos, min_eq_left (le_of_lt hdiv), max_eq_right (by norm_num)]

/-- The boundary-layer saturation function is uniformly bounded by $1$ whenever
$\varepsilon > 0$. -/
theorem abs_satBoundary_le_one {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    |satBoundary s ε| ≤ 1 := by
  rw [satBoundary_eq_max_min hε s, abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The boundary-layer saturation function is continuous on $\mathbb{R}$ whenever
$\varepsilon > 0$. -/
theorem continuous_satBoundary {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun s ↦ satBoundary s ε) := by
  have hfun : (fun s ↦ satBoundary s ε) = fun s ↦ max (-1 : ℝ) (min 1 (s / ε)) :=
    funext (satBoundary_eq_max_min hε)
  rw [hfun]
  exact continuous_const.max (continuous_const.min (continuous_id.div_const ε))

end Papers.arxiv_2606_11028
