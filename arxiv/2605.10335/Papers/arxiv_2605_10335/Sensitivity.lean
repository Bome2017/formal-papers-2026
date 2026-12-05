module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Lu, Dengdong Fan, Shixun Zhang,
   Yonghong Tian, "PowerStep: Memory-Efficient Adaptive Optimization via $\ell_p$-Norm Steepest
   Descent", arXiv:2605.10335 (v2), https://arxiv.org/abs/2605.10335v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2605_10335.SignedPower

/-!
# Step-Size Sensitivity, Scalar Quadratic Overshoot, and Momentum Variance Reduction

Formalization of Appendix `app:sign-sensitivity`, the constant-gradient momentum scaling factor
from Section 2.2, and the heavy-ball vs. EMA and normalized-momentum variance bounds from
Appendix `sec:hybrids` of `arXiv:2605.10335v2` on canonical carriers under standard Lean axioms.

## Main declarations

* **Zero-crossing jump sensitivity**:
  `Papers.arxiv_2605_10335.sign_zero_crossing_jump`,
  `Papers.arxiv_2605_10335.signedPower_zero_crossing_jump`,
  `Papers.arxiv_2605_10335.ten_neg_six_rpow_point_one_bounds`,
  `Papers.arxiv_2605_10335.tendsto_scalarSignedPower_zero`,
  `Papers.arxiv_2605_10335.not_continuousAt_scalarSignedPower_zero`.
* **Scalar quadratic overshoot**:
  `Papers.arxiv_2605_10335.scalarQuad`,
  `Papers.arxiv_2605_10335.scalarQuad_signStep_sub`,
  `Papers.arxiv_2605_10335.scalarQuad_signStep_lt_iff`,
  `Papers.arxiv_2605_10335.signStep_two_cycle`,
  `Papers.arxiv_2605_10335.scalarQuad_signedPowerStep_sub`,
  `Papers.arxiv_2605_10335.scalarQuad_signedPowerStep_lt_iff`,
  `Papers.arxiv_2605_10335.scalarQuad_signedPowerStep_overshoot_near_zero`.
* **Heavy-ball vs. EMA momentum and constant-gradient scaling**:
  `Papers.arxiv_2605_10335.heavyBallUnroll`,
  `Papers.arxiv_2605_10335.heavyBallUnroll_smul`,
  `Papers.arxiv_2605_10335.powerStepRollout_momentum_smul`,
  `Papers.arxiv_2605_10335.emaMomentumStep`,
  `Papers.arxiv_2605_10335.heavyBall_gradient_increment`,
  `Papers.arxiv_2605_10335.ema_gradient_increment`,
  `Papers.arxiv_2605_10335.norm_heavyBall_increment_eq_inv_one_sub_mul_ema`,
  `Papers.arxiv_2605_10335.heavyBall_increment_eq_ten_smul_ema_of_point_nine`,
  `Papers.arxiv_2605_10335.norm_heavyBall_increment_eq_ten_mul_ema_of_point_nine`,
  `Papers.arxiv_2605_10335.signedPower_constGrad_momentum`,
  `Papers.arxiv_2605_10335.one_sub_point_nine_rpow_neg_point_one_bounds`.
* **Normalized-momentum mean and variance reduction**:
  `Papers.arxiv_2605_10335.one_sub_sq_mul_sum_geom_sq_eq`,
  `Papers.arxiv_2605_10335.one_sub_sq_mul_sum_geom_sq_le`,
  `Papers.arxiv_2605_10335.normalized_momentum_variance_factor_point_nine`,
  `Papers.arxiv_2605_10335.integral_normalized_constGrad_momentum`,
  `Papers.arxiv_2605_10335.expected_normalized_constGrad_momentum_noise_norm_sq_le`.
-/

public section

open Filter MeasureTheory Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2605_10335

/-! ### Section 1: Zero-Crossing Jump Sensitivity -/

/-- Changing a scalar momentum from $+\delta$ to $-\delta$ ($\delta > 0$) changes the sign
update direction $\phi_0$ by $2$. -/
theorem sign_zero_crossing_jump {δ : ℝ} (hδ : 0 < δ) :
    |scalarSignedPower 0 δ - scalarSignedPower 0 (-δ)| = 2 := by
  rw [scalarSignedPower_beta_zero, scalarSignedPower_beta_zero,
    Real.sign_of_pos hδ, Real.sign_of_neg (neg_lt_zero.mpr hδ)]
  norm_num

/-- Changing a scalar momentum from $+\delta$ to $-\delta$ ($\delta > 0$) changes the signed
power update direction $\phi_\beta$ ($\beta > 0$) by $2 \delta^\beta$. -/
theorem signedPower_zero_crossing_jump {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 < β) :
    |scalarSignedPower β δ - scalarSignedPower β (-δ)| = 2 * δ ^ β := by
  rw [scalarSignedPower_of_nonneg hβ hδ.le, scalarSignedPower_of_neg (neg_lt_zero.mpr hδ), neg_neg,
    sub_neg_eq_add, ← two_mul, abs_of_pos (mul_pos two_pos (Real.rpow_pos_of_pos hδ β))]

/-- Attenuation of the zero-crossing jump at $\beta = 0.1$ and $\delta = 10^{-6}$:
$(10^{-6})^{0.1} \in (0.251, 0.252)$. -/
theorem ten_neg_six_rpow_point_one_bounds :
    (0.251 : ℝ) < (1e-6 : ℝ) ^ (0.1 : ℝ) ∧ (1e-6 : ℝ) ^ (0.1 : ℝ) < 0.252 := by
  have h251 : (0.251 : ℝ) = ((0.251 : ℝ) ^ (10 : ℕ)) ^ (0.1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h252 : (0.252 : ℝ) = ((0.252 : ℝ) ^ (10 : ℕ)) ^ (0.1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  constructor
  · rw [h251]
    exact Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
  · rw [h252]
    exact Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)

/-- For every $\beta > 0$, $\phi_\beta(m) \to 0$ as $m \to 0$. -/
theorem tendsto_scalarSignedPower_zero {β : ℝ} (hβ : 0 < β) :
    Tendsto (scalarSignedPower β) (nhds 0) (nhds 0) := by
  have h := (continuous_scalarSignedPower hβ).continuousAt (x := 0)
  simpa [scalarSignedPower_zero] using h.tendsto

/-- Unlike $\phi_\beta$ for $\beta > 0$, the sign update $\phi_0 = \mathrm{sign}$ is
discontinuous at $0$. -/
theorem not_continuousAt_scalarSignedPower_zero :
    ¬ ContinuousAt (scalarSignedPower 0) (0 : ℝ) := by
  intro hcont
  have hlim : Tendsto (scalarSignedPower 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [scalarSignedPower_zero] using hcont.continuousWithinAt.tendsto
  have hconst : (scalarSignedPower 0) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [scalarSignedPower_beta_zero, Real.sign_of_pos hx]
  have h1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    hlim.congr' hconst
  have h01 : (1 : ℝ) = 0 := tendsto_const_nhds_iff.mp h1
  norm_num at h01

/-! ### Section 2: Scalar Quadratic Overshoot Mechanism -/

/-- One-dimensional quadratic objective $f(x) = a x^2 / 2$. -/
noncomputable def scalarQuad (a x : ℝ) : ℝ :=
  a * x ^ 2 / 2

theorem scalarQuad_def (a x : ℝ) : scalarQuad a x = a * x ^ 2 / 2 := by rfl

@[simp, grind =]
theorem scalarQuad_zero (a : ℝ) : scalarQuad a 0 = 0 := by simp [scalarQuad]

theorem scalarQuad_nonneg {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : 0 ≤ scalarQuad a x := by
  rw [scalarQuad_def]
  exact div_nonneg (mul_nonneg ha (sq_nonneg x)) zero_le_two

private theorem sign_mul_self_eq_abs (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx, one_mul]

private theorem sign_sq_of_ne_zero' {x : ℝ} (hx : x ≠ 0) : Real.sign x ^ 2 = 1 := by
  rcases lt_or_gt_of_ne hx with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]

private theorem mul_sub_lt_zero_iff {u M : ℝ} (hM : 0 < M) :
    u * (u - M) < 0 ↔ 0 < u ∧ u < M := by
  constructor
  · intro h
    rcases mul_neg_iff.mp h with ⟨hu, huM⟩ | ⟨hu, huM⟩
    · exact ⟨hu, sub_lt_zero.mp huM⟩
    · exfalso; linarith
  · rintro ⟨hu, huM⟩
    exact mul_neg_of_pos_of_neg hu (sub_neg.mpr huM)

/-- Objective change for one sign-descent step $x_{t+1} = x_t - \eta \mathrm{sign}(x_t)$ on
$f(x) = a x^2 / 2$ ($x \ne 0$). -/
theorem scalarQuad_signStep_sub (a η : ℝ) {x : ℝ} (hx : x ≠ 0) :
    scalarQuad a (x - η * Real.sign x) - scalarQuad a x =
      -(a * η * |x|) + (1 / 2) * a * η ^ 2 := by
  rw [scalarQuad_def, scalarQuad_def]
  have h1 : Real.sign x * x = |x| := sign_mul_self_eq_abs x
  have h2 : Real.sign x ^ 2 = 1 := sign_sq_of_ne_zero' hx
  calc
    a * (x - η * Real.sign x) ^ 2 / 2 - a * x ^ 2 / 2
        = -(a * η * (Real.sign x * x)) + (1 / 2) * a * η ^ 2 * Real.sign x ^ 2 := by ring
    _ = -(a * η * |x|) + (1 / 2) * a * η ^ 2 := by rw [h1, h2, mul_one]

/-- Exact descent threshold for sign descent on the scalar quadratic ($a > 0$, $x \ne 0$):
$f(x - \eta \mathrm{sign}(x)) < f(x) \iff 0 < \eta < 2 |x|$. -/
theorem scalarQuad_signStep_lt_iff {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ≠ 0) (η : ℝ) :
    scalarQuad a (x - η * Real.sign x) < scalarQuad a x ↔ 0 < η ∧ η < 2 * |x| := by
  rw [← sub_lt_zero, scalarQuad_signStep_sub a η hx]
  have hfact : -(a * η * |x|) + (1 / 2) * a * η ^ 2 = (a / 2) * (η * (η - 2 * |x|)) := by ring
  rw [hfact, mul_neg_iff]
  have ha2 : 0 < a / 2 := div_pos ha two_pos
  constructor
  · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
    · exact (mul_sub_lt_zero_iff (mul_pos two_pos (abs_pos.mpr hx))).mp hneg
    · exfalso; linarith
  · intro h
    exact Or.inl ⟨ha2, (mul_sub_lt_zero_iff (mul_pos two_pos (abs_pos.mpr hx))).mpr h⟩

/-- With a constant step size $\eta > 0$, sign descent on any nonzero scalar $x$ with
$|x| < \eta$ enters a strict two-point cycle $(x, x - \eta \mathrm{sign}(x))$ around zero. -/
theorem signStep_two_cycle {η x : ℝ} (hx0 : x ≠ 0) (hxη : |x| < η) :
    let x₁ := x - η * Real.sign x
    x₁ ≠ x ∧ x₁ - η * Real.sign x₁ = x := by
  intro x₁
  have hη : 0 < η := lt_of_le_of_lt (abs_nonneg x) hxη
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · have hx₁_pos : 0 < x₁ := by
      dsimp [x₁]
      rw [Real.sign_of_neg hneg]
      rw [abs_of_neg hneg] at hxη
      linarith
    refine ⟨by linarith, ?_⟩
    rw [Real.sign_of_pos hx₁_pos]
    dsimp [x₁]
    rw [Real.sign_of_neg hneg]
    ring
  · have hx₁_neg : x₁ < 0 := by
      dsimp [x₁]
      rw [Real.sign_of_pos hpos]
      rw [abs_of_pos hpos] at hxη
      linarith
    refine ⟨by linarith, ?_⟩
    rw [Real.sign_of_neg hx₁_neg]
    dsimp [x₁]
    rw [Real.sign_of_pos hpos]
    ring

/-- Objective change for one signed-power descent step
$x_{t+1} = x_t - \eta \phi_\beta(a x_t)$ on $f(x) = a x^2 / 2$ ($a > 0$, $x \ne 0$, $\beta > 0$). -/
theorem scalarQuad_signedPowerStep_sub {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ≠ 0)
    {β : ℝ} (hβ : 0 < β) (η : ℝ) :
    scalarQuad a (x - η * scalarSignedPower β (a * x)) - scalarQuad a x =
      -(η * a ^ (1 + β) * |x| ^ (1 + β)) + (1 / 2) * η ^ 2 * a ^ (1 + 2 * β) * |x| ^ (2 * β) := by
  set s : ℝ := scalarSignedPower β (a * x)
  have hmul : a * x * s = a ^ (1 + β) * |x| ^ (1 + β) := by
    dsimp [s]
    rw [mul_scalarSignedPower hβ (a * x), abs_mul, abs_of_pos ha,
      Real.mul_rpow ha.le (abs_nonneg x)]
  have hsq : s ^ 2 = a ^ (2 * β) * |x| ^ (2 * β) := by
    dsimp [s]
    rw [scalarSignedPower_def, mul_pow, sign_sq_of_ne_zero' (mul_ne_zero ha.ne' hx), one_mul,
      ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _), mul_comm β 2, abs_mul, abs_of_pos ha,
      Real.mul_rpow ha.le (abs_nonneg x)]
  have ha12 : a * a ^ (2 * β) = a ^ (1 + 2 * β) := by
    calc
      a * a ^ (2 * β) = a ^ (1 : ℝ) * a ^ (2 * β) := by rw [Real.rpow_one]
      _ = a ^ (1 + 2 * β) := by rw [← Real.rpow_add ha]
  rw [scalarQuad_def, scalarQuad_def]
  calc
    a * (x - η * s) ^ 2 / 2 - a * x ^ 2 / 2
        = -(η * (a * x * s)) + (1 / 2) * η ^ 2 * (a * s ^ 2) := by ring
    _ = -(η * a ^ (1 + β) * |x| ^ (1 + β)) +
          (1 / 2) * η ^ 2 * (a * a ^ (2 * β)) * |x| ^ (2 * β) := by rw [hmul, hsq]; ring
    _ = -(η * a ^ (1 + β) * |x| ^ (1 + β)) +
          (1 / 2) * η ^ 2 * a ^ (1 + 2 * β) * |x| ^ (2 * β) := by rw [ha12]

/-- Exact descent threshold for signed-power descent on the scalar quadratic
($a > 0$, $x \ne 0$, $\beta > 0$):
$f(x - \eta \phi_\beta(a x)) < f(x) \iff 0 < \eta a^\beta < 2 |x|^{1 - \beta}$. -/
theorem scalarQuad_signedPowerStep_lt_iff {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ≠ 0)
    {β : ℝ} (hβ : 0 < β) (η : ℝ) :
    scalarQuad a (x - η * scalarSignedPower β (a * x)) < scalarQuad a x ↔
      0 < η * a ^ β ∧ η * a ^ β < 2 * |x| ^ (1 - β) := by
  rw [← sub_lt_zero, scalarQuad_signedPowerStep_sub ha hx hβ η]
  have hax : 0 < |x| := abs_pos.mpr hx
  have ha1 : a ^ (1 + β) = a * a ^ β := by
    rw [Real.rpow_add ha, Real.rpow_one]
  have ha2 : a ^ (1 + 2 * β) = a * (a ^ β * a ^ β) := by
    rw [two_mul, ← add_assoc, Real.rpow_add ha, Real.rpow_add ha, Real.rpow_one, mul_assoc]
  have hx1 : |x| ^ (1 + β) = |x| ^ (2 * β) * |x| ^ (1 - β) := by
    rw [← Real.rpow_add hax]
    congr 1
    ring
  let K : ℝ := (1 / 2) * a * |x| ^ (2 * β)
  have hK : 0 < K := mul_pos (mul_pos (by norm_num) ha) (Real.rpow_pos_of_pos hax _)
  have hfact : -(η * a ^ (1 + β) * |x| ^ (1 + β)) +
        (1 / 2) * η ^ 2 * a ^ (1 + 2 * β) * |x| ^ (2 * β) =
      K * (η * a ^ β * (η * a ^ β - 2 * |x| ^ (1 - β))) := by
    dsimp [K]
    rw [ha1, ha2, hx1]
    ring
  rw [hfact, mul_neg_iff]
  have hM : 0 < 2 * |x| ^ (1 - β) := mul_pos two_pos (Real.rpow_pos_of_pos hax _)
  constructor
  · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
    · exact (mul_sub_lt_zero_iff hM).mp hneg
    · exfalso; linarith
  · intro h
    exact Or.inl ⟨hK, (mul_sub_lt_zero_iff hM).mpr h⟩

/-- For $0 < \beta < 1$ and fixed $\eta > 0$, signed-power descent still overshoots the scalar
quadratic ($f(x_{t+1}) > f(x_t)$) for all nonzero $x$ sufficiently close to zero. -/
theorem scalarQuad_signedPowerStep_overshoot_near_zero {a η β : ℝ} (ha : 0 < a) (hη : 0 < η)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ δ > 0, ∀ x ≠ 0, |x| < δ →
      scalarQuad a x < scalarQuad a (x - η * scalarSignedPower β (a * x)) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hu : 0 < η * a ^ β := mul_pos hη (Real.rpow_pos_of_pos ha β)
  refine ⟨(η * a ^ β / 2) ^ (1 / (1 - β)), Real.rpow_pos_of_pos (div_pos hu two_pos) _, ?_⟩
  intro x hx hxd
  have hlt : 2 * |x| ^ (1 - β) < η * a ^ β := by
    have hr := Real.rpow_lt_rpow (abs_nonneg x) hxd h1β
    rw [← Real.rpow_mul (div_pos hu two_pos).le, one_div_mul_cancel h1β.ne', Real.rpow_one] at hr
    linarith
  have hnot : ¬ scalarQuad a (x - η * scalarSignedPower β (a * x)) < scalarQuad a x := by
    rw [scalarQuad_signedPowerStep_lt_iff ha hx hβ0 η]
    rintro ⟨_, hlt'⟩
    linarith
  have hne : scalarQuad a (x - η * scalarSignedPower β (a * x)) ≠ scalarQuad a x := by
    intro heq
    have hsub : scalarQuad a (x - η * scalarSignedPower β (a * x)) - scalarQuad a x = 0 :=
      sub_eq_zero.mpr heq
    rw [scalarQuad_signedPowerStep_sub ha hx hβ0 η] at hsub
    have hax : 0 < |x| := abs_pos.mpr hx
    have hfact : -(η * a ^ (1 + β) * |x| ^ (1 + β)) +
          (1 / 2) * η ^ 2 * a ^ (1 + 2 * β) * |x| ^ (2 * β) =
        ((1 / 2) * a * |x| ^ (2 * β)) * (η * a ^ β * (η * a ^ β - 2 * |x| ^ (1 - β))) := by
      have ha1 : a ^ (1 + β) = a * a ^ β := by rw [Real.rpow_add ha, Real.rpow_one]
      have ha2 : a ^ (1 + 2 * β) = a * (a ^ β * a ^ β) := by
        rw [two_mul, ← add_assoc, Real.rpow_add ha, Real.rpow_add ha, Real.rpow_one, mul_assoc]
      have hx1 : |x| ^ (1 + β) = |x| ^ (2 * β) * |x| ^ (1 - β) := by
        rw [← Real.rpow_add hax]; congr 1; ring
      rw [ha1, ha2, hx1]; ring
    rw [hfact] at hsub
    have hpos_prod :
        0 < ((1 / 2) * a * |x| ^ (2 * β)) * (η * a ^ β * (η * a ^ β - 2 * |x| ^ (1 - β))) :=
      mul_pos (mul_pos (mul_pos (by norm_num) ha) (Real.rpow_pos_of_pos hax _))
        (mul_pos hu (sub_pos.mpr hlt))
    linarith
  exact lt_of_le_of_ne (not_lt.mp hnot) hne.symm

/-! ### Section 3: Heavy-Ball vs. EMA Momentum and Constant-Gradient Scaling -/

/-- Unrolled heavy-ball momentum accumulator $\sum_{k=0}^{t-1} \gamma^k \mathbf{g}_{t-k}$. -/
noncomputable def heavyBallUnroll {d : ℕ} (γ : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  ∑ k ∈ Finset.range t, (γ ^ k) • g (t - k)

theorem heavyBallUnroll_def {d : ℕ} (γ : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    heavyBallUnroll γ g t = ∑ k ∈ Finset.range t, (γ ^ k) • g (t - k) := by
  rfl

@[simp, grind =]
theorem heavyBallUnroll_zero {d : ℕ} (γ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    heavyBallUnroll γ g 0 = 0 := by
  simp [heavyBallUnroll]

@[simp, grind =]
theorem heavyBallUnroll_succ {d : ℕ} (γ : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    heavyBallUnroll γ g (t + 1) = γ • heavyBallUnroll γ g t + g (t + 1) := by
  rw [heavyBallUnroll_def, heavyBallUnroll_def, Finset.sum_range_succ', pow_zero, one_smul,
    Nat.sub_zero, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, ← pow_succ', Nat.succ_sub_succ]

/-- Heavy-ball momentum accumulation is linearly equivariant under gradient scaling by $c$:
scaling all gradients by $c$ scales $\mathbf{m}_t$ linearly by $c$. -/
theorem heavyBallUnroll_smul {d : ℕ} (γ c : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    heavyBallUnroll γ (fun s ↦ c • g s) t = c • heavyBallUnroll γ g t := by
  rw [heavyBallUnroll_def, heavyBallUnroll_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_comm]

/-- Linear scaling equivariance of the PowerStep rollout momentum buffer under uniform gradient
scaling. -/
theorem powerStepRollout_momentum_smul {d : ℕ} (γ β lam : ℝ) (eta : ℕ → ℝ) (c : ℝ)
    (grad : ℕ → EuclideanSpace ℝ (Fin d)) (theta0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (powerStepRollout γ β lam eta (fun s ↦ c • grad s) theta0 t).2 =
      c • (powerStepRollout γ β lam eta grad theta0 t).2 := by
  rw [powerStepRollout_momentum_unroll, powerStepRollout_momentum_unroll]
  exact heavyBallUnroll_smul γ c grad t

/-- Exponential moving average (EMA) first-moment update:
$\mathbf{m}_t = \beta_1 \mathbf{m}_{t-1} + (1 - \beta_1) \mathbf{g}_t$. -/
noncomputable def emaMomentumStep {d : ℕ} (β₁ : ℝ)
    (m g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  β₁ • m + (1 - β₁) • g

theorem emaMomentumStep_def {d : ℕ} (β₁ : ℝ)
    (m g : EuclideanSpace ℝ (Fin d)) :
    emaMomentumStep β₁ m g = β₁ • m + (1 - β₁) • g := by
  rfl

@[simp, grind =]
theorem emaMomentumStep_apply {d : ℕ} (β₁ : ℝ)
    (m g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    emaMomentumStep β₁ m g i = β₁ * m i + (1 - β₁) * g i := by
  rfl

/-- In PowerStep's heavy-ball momentum update, the incoming gradient increment added to the
decayed state $\gamma \mathbf{m}_{t-1}$ has full weight $1$:
$\mathbf{m}_t - \gamma \mathbf{m}_{t-1} = \mathbf{g}_t$. -/
theorem heavyBall_gradient_increment {d : ℕ} (γ β lam η : ℝ)
    (state : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) :
    (powerStepStep γ β lam η state g).2 - γ • state.2 = g := by
  rw [powerStepStep_snd, add_sub_cancel_left]

/-- In EMA momentum, the incoming gradient increment added to the decayed state
$\beta_1 \mathbf{m}_{t-1}$ is damped by $1 - \beta_1$:
$\mathbf{m}_t^{\mathrm{EMA}} - \beta_1 \mathbf{m}_{t-1} = (1 - \beta_1) \mathbf{g}_t$. -/
@[simp, grind =]
theorem ema_gradient_increment {d : ℕ} (β₁ : ℝ)
    (m g : EuclideanSpace ℝ (Fin d)) :
    emaMomentumStep β₁ m g - β₁ • m = (1 - β₁) • g := by
  simp [emaMomentumStep]

/-- For $\beta_1 < 1$, the $\ell_2$ norm of PowerStep's heavy-ball per-step gradient
increment is $(1 - \beta_1)^{-1}$ times the $\ell_2$ norm of the EMA gradient increment. -/
theorem norm_heavyBall_increment_eq_inv_one_sub_mul_ema {d : ℕ} {β₁ : ℝ}
    (hβ₁ : β₁ < 1) (γ β lam η : ℝ)
    (state : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) :
    ‖(powerStepStep γ β lam η state g).2 - γ • state.2‖ =
      (1 / (1 - β₁)) * ‖emaMomentumStep β₁ state.2 g - β₁ • state.2‖ := by
  have hpos : 0 < 1 - β₁ := sub_pos.mpr hβ₁
  rw [heavyBall_gradient_increment, ema_gradient_increment, norm_smul, Real.norm_eq_abs,
    abs_of_pos hpos, ← mul_assoc, one_div_mul_cancel hpos.ne', one_mul]

/-- At $\beta_1 = 0.9$, PowerStep's heavy-ball gradient increment is identically $10$ times the
EMA gradient increment. -/
theorem heavyBall_increment_eq_ten_smul_ema_of_point_nine {d : ℕ} (γ β lam η : ℝ)
    (state : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) :
    (powerStepStep γ β lam η state g).2 - γ • state.2 =
      (10 : ℝ) • (emaMomentumStep (0.9 : ℝ) state.2 g - (0.9 : ℝ) • state.2) := by
  rw [heavyBall_gradient_increment, ema_gradient_increment, smul_smul]
  norm_num

/-- At $\beta_1 = 0.9$, the $\ell_2$ norm of PowerStep's heavy-ball gradient increment is
$10$ times the $\ell_2$ norm of the EMA gradient increment. -/
theorem norm_heavyBall_increment_eq_ten_mul_ema_of_point_nine {d : ℕ} (γ β lam η : ℝ)
    (state : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) :
    ‖(powerStepStep γ β lam η state g).2 - γ • state.2‖ =
      10 * ‖emaMomentumStep (0.9 : ℝ) state.2 g - (0.9 : ℝ) • state.2‖ := by
  have h := norm_heavyBall_increment_eq_inv_one_sub_mul_ema (by norm_num : (0.9 : ℝ) < 1)
    γ β lam η state g
  linarith

private theorem scalarSignedPower_mul_nonneg {β c : ℝ} (hβ : 0 < β) (hc : 0 ≤ c) (x : ℝ) :
    scalarSignedPower β (c * x) = c ^ β * scalarSignedPower β x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [Real.zero_rpow hβ.ne']
  · have hsign : Real.sign (c * x) = Real.sign x := by
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · rw [Real.sign_of_neg hx, Real.sign_of_neg (mul_neg_of_pos_of_neg hc_pos hx)]
      · simp
      · rw [Real.sign_of_pos hx, Real.sign_of_pos (mul_pos hc_pos hx)]
    rw [scalarSignedPower_def, scalarSignedPower_def, hsign, abs_mul, abs_of_pos hc_pos,
      Real.mul_rpow hc_pos.le (abs_nonneg x)]
    ring

private theorem signedPower_smul_nonneg {d : ℕ} {β c : ℝ} (hβ : 0 < β) (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ (Fin d)) :
    signedPower β (c • x) = c ^ β • signedPower β x := by
  ext i
  rw [signedPower_apply, PiLp.smul_apply, smul_eq_mul, PiLp.smul_apply, signedPower_apply,
    smul_eq_mul]
  exact scalarSignedPower_mul_nonneg hβ hc (x i)

/-- Under a constant gradient $\mathbf{g}$, the signed-power heavy-ball update scales
$\Phi_\beta(\mathbf{g})$ by $((1 - \gamma^t) / (1 - \gamma))^\beta$. -/
theorem signedPower_constGrad_momentum {d : ℕ} {γ β : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hβ : 0 < β) (lam : ℝ) (eta : ℕ → ℝ) (g theta0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    signedPower β (powerStepRollout γ β lam eta (fun _ ↦ g) theta0 t).2 =
      ((1 - γ ^ t) / (1 - γ)) ^ β • signedPower β g := by
  rw [powerStepRollout_constGrad_momentum hγ1.ne]
  have hnonneg : 0 ≤ (1 - γ ^ t) / (1 - γ) :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ hγ0 hγ1.le)) (sub_pos.mpr hγ1).le
  exact signedPower_smul_nonneg hβ hnonneg g

/-- Numerical scale factor $(1 - \gamma)^{-\beta}$ at $(\gamma, \beta) = (0.9, 0.1)$:
$(1 - 0.9)^{-0.1} \in (1.25, 1.26)$. -/
theorem one_sub_point_nine_rpow_neg_point_one_bounds :
    (1.25 : ℝ) < (1 - (0.9 : ℝ)) ^ (-(0.1 : ℝ)) ∧
      (1 - (0.9 : ℝ)) ^ (-(0.1 : ℝ)) < 1.26 := by
  have hpow : (1 - (0.9 : ℝ)) ^ (-(0.1 : ℝ)) = (10 : ℝ) ^ (0.1 : ℝ) := by
    rw [show (1 - (0.9 : ℝ)) = (10 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
    norm_num
  have h125 : (1.25 : ℝ) = ((1.25 : ℝ) ^ (10 : ℕ)) ^ (0.1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h126 : (1.26 : ℝ) = ((1.26 : ℝ) ^ (10 : ℕ)) ^ (0.1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hpow]
  constructor
  · rw [h125]
    exact Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
  · rw [h126]
    exact Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)

/-! ### Section 4: Normalized-Momentum Variance Reduction under Constant Gradient -/

/-- Closed form for the finite normalized-momentum variance factor
$(1 - \gamma)^2 \sum_{k=0}^{t-1} \gamma^{2k} = (1 - \gamma^{2t}) \frac{1 - \gamma}{1 + \gamma}$. -/
theorem one_sub_sq_mul_sum_geom_sq_eq {γ : ℝ} (hγ1 : γ ≠ 1) (hγneg1 : γ ≠ -1) (t : ℕ) :
    (1 - γ) ^ 2 * ∑ k ∈ Finset.range t, γ ^ (2 * k) =
      (1 - γ ^ (2 * t)) * ((1 - γ) / (1 + γ)) := by
  have hsq : γ ^ 2 ≠ 1 := by
    intro h
    rcases sq_eq_one_iff.mp h with rfl | rfl <;> contradiction
  have hsum : ∑ k ∈ Finset.range t, γ ^ (2 * k) = ((γ ^ 2) ^ t - 1) / (γ ^ 2 - 1) := by
    simp only [pow_mul]
    exact geom_sum_eq hsq t
  rw [hsum]
  have h1p : 1 + γ ≠ 0 := by intro h; apply hγneg1; linarith
  have hsq1 : γ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hsq
  rw [← pow_mul]
  field_simp [hsq1, h1p]
  ring

/-- Upper bound $(1 - \gamma)^2 \sum_{k=0}^{t-1} \gamma^{2k} \le \frac{1 - \gamma}{1 + \gamma}$
for $0 \le \gamma < 1$. -/
theorem one_sub_sq_mul_sum_geom_sq_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (t : ℕ) :
    (1 - γ) ^ 2 * ∑ k ∈ Finset.range t, γ ^ (2 * k) ≤ (1 - γ) / (1 + γ) := by
  have hne1 : γ ≠ 1 := hγ1.ne
  have hnen1 : γ ≠ -1 := by linarith
  rw [one_sub_sq_mul_sum_geom_sq_eq hne1 hnen1 t]
  have hle1 : 1 - γ ^ (2 * t) ≤ 1 := sub_le_self 1 (pow_nonneg hγ0 _)
  have hfac : 0 ≤ (1 - γ) / (1 + γ) := div_nonneg (sub_pos.mpr hγ1).le (by linarith)
  simpa [one_mul] using mul_le_mul_of_nonneg_right hle1 hfac

/-- Asymptotic convergence of the normalized-momentum variance factor to
$(1 - \gamma)/(1 + \gamma)$ for $0 \le \gamma < 1$. -/
theorem tendsto_one_sub_sq_mul_sum_geom_sq {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Tendsto (fun t : ℕ ↦ (1 - γ) ^ 2 * ∑ k ∈ Finset.range t, γ ^ (2 * k))
      atTop (nhds ((1 - γ) / (1 + γ))) := by
  have hne1 : γ ≠ 1 := hγ1.ne
  have hnen1 : γ ≠ -1 := by linarith
  simp_rw [one_sub_sq_mul_sum_geom_sq_eq hne1 hnen1]
  have hsq0 : 0 ≤ γ ^ 2 := sq_nonneg γ
  have hsq1 : γ ^ 2 < 1 := by
    nlinarith [mul_self_nonneg γ]
  have hpow : Tendsto (fun t : ℕ ↦ γ ^ (2 * t)) atTop (nhds 0) := by
    simpa [pow_mul] using tendsto_pow_atTop_nhds_zero_of_lt_one hsq0 hsq1
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).mul
    (tendsto_const_nhds (x := (1 - γ) / (1 + γ)))

/-- At $\gamma = 0.9$, the normalized-momentum variance reduction factor is
$(1 - 0.9)/(1 + 0.9) = 1/19$. -/
theorem normalized_momentum_variance_factor_point_nine :
    (1 - (0.9 : ℝ)) / (1 + 0.9) = 1 / 19 := by
  norm_num

private theorem heavyBallUnroll_add_noise {d : ℕ} {γ : ℝ} (hγ : γ ≠ 1)
    (g : EuclideanSpace ℝ (Fin d)) (gProc ξ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (hgProc : ∀ s, 1 ≤ s → s ≤ t → gProc s = g + ξ s) :
    (1 - γ) • heavyBallUnroll γ gProc t =
      (1 - γ ^ t) • g + (1 - γ) • heavyBallUnroll γ ξ t := by
  have hsum : heavyBallUnroll γ gProc t =
      ((1 - γ ^ t) / (1 - γ)) • g + heavyBallUnroll γ ξ t := by
    rw [heavyBallUnroll_def, heavyBallUnroll_def]
    calc
      ∑ k ∈ Finset.range t, (γ ^ k) • gProc (t - k)
          = ∑ k ∈ Finset.range t, (γ ^ k) • (g + ξ (t - k)) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkt : k < t := Finset.mem_range.mp hk
            rw [hgProc (t - k) (by omega) (by omega)]
      _ = ∑ k ∈ Finset.range t, ((γ ^ k) • g + (γ ^ k) • ξ (t - k)) := by
            refine Finset.sum_congr rfl fun k _ ↦ smul_add _ _ _
      _ = (∑ k ∈ Finset.range t, (γ ^ k) • g) + ∑ k ∈ Finset.range t, (γ ^ k) • ξ (t - k) :=
            Finset.sum_add_distrib
      _ = ((1 - γ ^ t) / (1 - γ)) • g + ∑ k ∈ Finset.range t, (γ ^ k) • ξ (t - k) := by
            rw [← Finset.sum_smul, geom_sum_eq hγ]
            congr 2
            have h1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
            have h2 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
            field_simp [h1, h2]
            ring
  rw [hsum, smul_add, smul_smul, mul_div_cancel₀ _ (sub_ne_zero.mpr hγ.symm)]

/-- Expectation of normalized momentum $(1 - \gamma) \mathbf{m}_t$ under a constant gradient
$\mathbf{g}$ plus zero-mean noise $\boldsymbol{\xi}_s$:
$\mathbb{E}[(1 - \gamma) \mathbf{m}_t] = (1 - \gamma^t) \mathbf{g}$. -/
theorem integral_normalized_constGrad_momentum
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {γ : ℝ} (hγ : γ ≠ 1) (g : EuclideanSpace ℝ (Fin d))
    (gProc ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (hgProc : ∀ s, 1 ≤ s → s ≤ t → ∀ ω, gProc s ω = g + ξ s ω)
    (hInt : ∀ s, 1 ≤ s → s ≤ t → Integrable (ξ s) μ)
    (hZero : ∀ s, 1 ≤ s → s ≤ t → ∫ ω, ξ s ω ∂μ = 0) :
    ∫ ω, (1 - γ) • heavyBallUnroll γ (fun s ↦ gProc s ω) t ∂μ = (1 - γ ^ t) • g := by
  have hEq : (fun ω ↦ (1 - γ) • heavyBallUnroll γ (fun s ↦ gProc s ω) t) =
      fun ω ↦ (1 - γ ^ t) • g + (1 - γ) • heavyBallUnroll γ (fun s ↦ ξ s ω) t := by
    ext1 ω
    exact heavyBallUnroll_add_noise hγ g (fun s ↦ gProc s ω) (fun s ↦ ξ s ω) t
      fun s hs1 hst ↦ hgProc s hs1 hst ω
  rw [hEq]
  have hIntNoise : Integrable (fun ω ↦ (1 - γ) • heavyBallUnroll γ (fun s ↦ ξ s ω) t) μ := by
    simp only [heavyBallUnroll_def]
    refine Integrable.smul (1 - γ) (integrable_finsetSum _ fun k hk ↦ ?_)
    have hkt : k < t := Finset.mem_range.mp hk
    exact (hInt (t - k) (by omega) (by omega)).smul (γ ^ k)
  rw [integral_add (integrable_const _) hIntNoise, integral_const]
  have hNoiseZero :
      ∫ ω, (1 - γ) • heavyBallUnroll γ (fun s ↦ ξ s ω) t ∂μ = 0 := by
    rw [integral_smul]
    simp only [heavyBallUnroll_def]
    rw [integral_finsetSum _ fun k hk ↦ by
      have hkt : k < t := Finset.mem_range.mp hk
      exact (hInt (t - k) (by omega) (by omega)).smul (γ ^ k)]
    have hsumZero : ∑ k ∈ Finset.range t, ∫ ω, (γ ^ k) • ξ (t - k) ω ∂μ = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkt : k < t := Finset.mem_range.mp hk
      rw [integral_smul, hZero (t - k) (by omega) (by omega), smul_zero]
    rw [hsumZero, smul_zero]
  rw [hNoiseZero, add_zero, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

/-- Exact second-moment identity for the centered normalized momentum error
$(1 - \gamma) \mathbf{m}_t - (1 - \gamma^t) \mathbf{g}$ under pairwise orthogonal
zero-mean noise increments. -/
theorem expected_normalized_constGrad_momentum_noise_norm_sq_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {γ : ℝ} (hγ : γ ≠ 1) (g : EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (hIntSq : ∀ s, 1 ≤ s → s ≤ t → Integrable (fun ω ↦ ‖ξ s ω‖ ^ 2) μ)
    (hIntInner : ∀ s r, 1 ≤ s → s ≤ t → 1 ≤ r → r ≤ t → s ≠ r →
      Integrable (fun ω ↦ ⟪ξ s ω, ξ r ω⟫_ℝ) μ)
    (hOrth : ∀ s r, 1 ≤ s → s ≤ t → 1 ≤ r → r ≤ t → s ≠ r →
      ∫ ω, ⟪ξ s ω, ξ r ω⟫_ℝ ∂μ = 0) :
    ∫ ω, ‖(1 - γ) • heavyBallUnroll γ (fun s ↦ g + ξ s ω) t - (1 - γ ^ t) • g‖ ^ 2 ∂μ =
      (1 - γ) ^ 2 * ∑ k ∈ Finset.range t, γ ^ (2 * k) * ∫ ω, ‖ξ (t - k) ω‖ ^ 2 ∂μ := by
  have hDiff : ∀ ω,
      (1 - γ) • heavyBallUnroll γ (fun s ↦ g + ξ s ω) t - (1 - γ ^ t) • g =
        (1 - γ) • heavyBallUnroll γ (fun s ↦ ξ s ω) t := by
    intro ω
    rw [heavyBallUnroll_add_noise hγ g (fun s ↦ g + ξ s ω) (fun s ↦ ξ s ω) t (fun _ _ _ ↦ rfl),
      add_sub_cancel_left]
  simp_rw [hDiff]
  have hNormSq : ∀ ω,
      ‖(1 - γ) • heavyBallUnroll γ (fun s ↦ ξ s ω) t‖ ^ 2 =
        (1 - γ) ^ 2 * ∑ k ∈ Finset.range t, ∑ j ∈ Finset.range t,
          (γ ^ k * γ ^ j) * ⟪ξ (t - k) ω, ξ (t - j) ω⟫_ℝ := by
    intro ω
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← real_inner_self_eq_norm_sq,
      heavyBallUnroll_def, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  simp_rw [hNormSq, integral_const_mul]
  congr 1
  have hIntTerm : ∀ k ∈ Finset.range t, ∀ j ∈ Finset.range t,
      Integrable (fun ω ↦ (γ ^ k * γ ^ j) * ⟪ξ (t - k) ω, ξ (t - j) ω⟫_ℝ) μ := by
    intro k hk j hj
    have hkt : k < t := Finset.mem_range.mp hk
    have hjt : j < t := Finset.mem_range.mp hj
    by_cases hkj : k = j
    · subst hkj
      simp_rw [real_inner_self_eq_norm_sq]
      exact (hIntSq (t - k) (by omega) (by omega)).const_mul _
    · have hne : t - k ≠ t - j := by omega
      exact (hIntInner (t - k) (t - j) (by omega) (by omega) (by omega) (by omega) hne).const_mul _
  rw [integral_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun j hj ↦ hIntTerm k hk j hj]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkt : k < t := Finset.mem_range.mp hk
  rw [integral_finsetSum _ fun j hj ↦ hIntTerm k hk j hj, Finset.sum_eq_single k]
  · rw [integral_const_mul]
    congr 1
    · rw [← sq, ← pow_mul, mul_comm k 2]
    · exact integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_self_eq_norm_sq _)
  · intro j hj hjk
    have hjt : j < t := Finset.mem_range.mp hj
    have hne : t - k ≠ t - j := by omega
    rw [integral_const_mul,
      hOrth (t - k) (t - j) (by omega) (by omega) (by omega) (by omega) hne, mul_zero]
  · intro hmem
    exact absurd hk hmem

/-- Variance-reduction bound for normalized heavy-ball momentum under constant gradient $\mathbf{g}$
and pairwise orthogonal noise increments with variance bound `vSq`:
$\mathbb{E}\|(1 - \gamma)\mathbf{m}_t - (1 - \gamma^t)\mathbf{g}\|^2 \le
\frac{1 - \gamma}{1 + \gamma} v_{\mathrm{sq}}$. -/
theorem expected_normalized_constGrad_momentum_noise_norm_sq_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (g : EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) {vSq : ℝ} (hvSq : 0 ≤ vSq)
    (hIntSq : ∀ s, 1 ≤ s → s ≤ t → Integrable (fun ω ↦ ‖ξ s ω‖ ^ 2) μ)
    (hIntInner : ∀ s r, 1 ≤ s → s ≤ t → 1 ≤ r → r ≤ t → s ≠ r →
      Integrable (fun ω ↦ ⟪ξ s ω, ξ r ω⟫_ℝ) μ)
    (hOrth : ∀ s r, 1 ≤ s → s ≤ t → 1 ≤ r → r ≤ t → s ≠ r →
      ∫ ω, ⟪ξ s ω, ξ r ω⟫_ℝ ∂μ = 0)
    (hVar : ∀ s, 1 ≤ s → s ≤ t → ∫ ω, ‖ξ s ω‖ ^ 2 ∂μ ≤ vSq) :
    ∫ ω, ‖(1 - γ) • heavyBallUnroll γ (fun s ↦ g + ξ s ω) t - (1 - γ ^ t) • g‖ ^ 2 ∂μ ≤
      ((1 - γ) / (1 + γ)) * vSq := by
  rw [expected_normalized_constGrad_momentum_noise_norm_sq_eq hγ1.ne g ξ t hIntSq hIntInner hOrth]
  have hsum : ∑ k ∈ Finset.range t, γ ^ (2 * k) * ∫ ω, ‖ξ (t - k) ω‖ ^ 2 ∂μ ≤
      (∑ k ∈ Finset.range t, γ ^ (2 * k)) * vSq := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkt : k < t := Finset.mem_range.mp hk
    exact mul_le_mul_of_nonneg_left (hVar (t - k) (by omega) (by omega)) (pow_nonneg hγ0 _)
  calc
    (1 - γ) ^ 2 * ∑ k ∈ Finset.range t, γ ^ (2 * k) * ∫ ω, ‖ξ (t - k) ω‖ ^ 2 ∂μ
        ≤ (1 - γ) ^ 2 * ((∑ k ∈ Finset.range t, γ ^ (2 * k)) * vSq) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = ((1 - γ) ^ 2 * ∑ k ∈ Finset.range t, γ ^ (2 * k)) * vSq := by ring
    _ ≤ ((1 - γ) / (1 + γ)) * vSq :=
      mul_le_mul_of_nonneg_right (one_sub_sq_mul_sum_geom_sq_le hγ0 hγ1 t) hvSq

end Papers.arxiv_2605_10335
