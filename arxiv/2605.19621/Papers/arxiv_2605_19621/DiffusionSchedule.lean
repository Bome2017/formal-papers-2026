module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni S. Alberti, Damiana Lazzaro,
   Serena Morigi, Matteo Santacesaria, Shibo Wang, "Diffusion Graph Posterior Sampling for
   Nonlinear Inverse Problems with Application to Electrical Impedance Tomography",
   arXiv:2605.19621 (v1), https://arxiv.org/abs/2605.19621v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Score-Based Diffusion Noise Schedules, Tweedie Estimator, and Reverse Samplers

This module formalizes the forward diffusion variance schedule, the unconditional Tweedie
estimator, and the DDPM and DDIM reverse transition operators from Section 3 and Section 4.2
of Alberti, Lazzaro, Morigi, Santacesaria, and Wang (`arXiv:2605.19621v1`).

## Main declarations

- `Papers.arxiv_2605_19621.NoiseSchedule`: variance schedule $\{\beta_t\}_{t=1}^T \subset (0, 1)$,
  with $\alpha_t = 1 - \beta_t$ and cumulative products $\bar{\alpha}_t = \prod_{s=1}^t \alpha_s$.
- `Papers.arxiv_2605_19621.uncondTweedieMean`, `Papers.arxiv_2605_19621.tweedieEstimator`:
  Bayes-optimal unconditional Tweedie posterior mean and noise-prediction Tweedie estimator
  $\hat{x}_0(x_t)$.
- `Papers.arxiv_2605_19621.ddpmPosteriorMean`, `Papers.arxiv_2605_19621.ddpmPosteriorVar`,
  `Papers.arxiv_2605_19621.ddpmStep`, `Papers.arxiv_2605_19621.ddimStep`,
  `Papers.arxiv_2605_19621.linearReverseStep`: DDPM and DDIM reverse updates and their unified
  linear decomposition $x_{t-1} = A_t \hat{x}_0(x_t) + B_t x_t + C_t$.
- `Papers.arxiv_2605_19621.ddimStep_eq_noise_form`: algebraic equivalence between the DDIM
  reverse update and the predicted-noise transition used in Algorithm 1.

## Source correspondence

From `arxiv.tex`:

- `\label{sec:fd}` / `\label{eq:forward_diffusion_closed}`: `NoiseSchedule`,
  `NoiseSchedule.alpha`, `NoiseSchedule.alphaBar`.
- `\label{eq:twed_diff}`, `\label{eq:tweedie_estimator}`:
  `uncondTweedieMean`, `tweedieEstimator`, `tweedieEstimator_eq_uncondTweedieMean`.
- `\label{eq:ddpm_mean}`,
  `\label{eq:linear}`: `ddpmPosteriorMean`, `ddpmPosteriorVar`, `ddpmStep`, `ddimStep`,
  `linearReverseStep`, `ddpmStep_eq_linearReverseStep`, `ddimStep_eq_linearReverseStep`.
- Remark 1 (`arxiv.tex:563-565`): `ddimStep_eq_noise_form`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_19621

/-! ### 1. Forward Diffusion Variance Schedule -/

section Schedule

/-- Variance schedule $\{\beta_t\}_{t=1}^T$ over $T$ discrete diffusion steps, indexed by
`Fin T` (representing steps $t = 1, \dots, T$), satisfying $0 < \beta_t < 1$ for every step. -/
@[ext]
structure NoiseSchedule (T : ℕ) where
  /-- Per-step forward Gaussian noise variance $\beta_t \in (0, 1)$. -/
  beta : Fin T → ℝ
  /-- Positivity $\beta_t > 0$ at every step. -/
  beta_pos : ∀ t : Fin T, 0 < beta t
  /-- Upper bound $\beta_t < 1$ at every step. -/
  beta_lt_one : ∀ t : Fin T, beta t < 1

namespace NoiseSchedule

/-- Constant variance schedule $\beta_t = \beta_0$ for $\beta_0 \in (0, 1)$, witnessing
non-vacuity of `NoiseSchedule` for every horizon $T$. -/
def uniform (T : ℕ) {β₀ : ℝ} (hpos : 0 < β₀) (hlt : β₀ < 1) : NoiseSchedule T where
  beta := fun _ ↦ β₀
  beta_pos := fun _ ↦ hpos
  beta_lt_one := fun _ ↦ hlt

/-- Signal retention factor $\alpha_t := 1 - \beta_t$ at step $t \in \mathrm{Fin}\ T$. -/
def alpha {T : ℕ} (S : NoiseSchedule T) (t : Fin T) : ℝ :=
  1 - S.beta t

lemma alpha_def {T : ℕ} (S : NoiseSchedule T) :
    S.alpha = fun t ↦ 1 - S.beta t := rfl

@[simp, grind =]
lemma alpha_apply {T : ℕ} (S : NoiseSchedule T) (t : Fin T) :
    S.alpha t = 1 - S.beta t := rfl

lemma alpha_pos {T : ℕ} (S : NoiseSchedule T) (t : Fin T) : 0 < S.alpha t := by
  rw [alpha_apply]; linarith [S.beta_lt_one t]

lemma alpha_lt_one {T : ℕ} (S : NoiseSchedule T) (t : Fin T) : S.alpha t < 1 := by
  rw [alpha_apply]; linarith [S.beta_pos t]

/-- Cumulative signal retention product $\bar{\alpha}_k := \prod_{s < k} \alpha_s$ for
$0 \le k \le T$, with $\bar{\alpha}_0 = 1$ and $\bar{\alpha}_t = \prod_{s=1}^t \alpha_s$ for
$1 \le t \le T$. -/
def alphaBar {T : ℕ} (S : NoiseSchedule T) (k : ℕ) : ℝ :=
  ∏ s ∈ Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < k), S.alpha s

lemma alphaBar_def {T : ℕ} (S : NoiseSchedule T) :
    S.alphaBar = fun k ↦ ∏ s ∈ Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < k), S.alpha s := rfl

@[simp, grind =]
lemma alphaBar_apply {T : ℕ} (S : NoiseSchedule T) (k : ℕ) :
    S.alphaBar k = ∏ s ∈ Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < k), S.alpha s := rfl

lemma alphaBar_zero {T : ℕ} (S : NoiseSchedule T) : S.alphaBar 0 = 1 := by
  simp [alphaBar_apply]

lemma alphaBar_pos {T : ℕ} (S : NoiseSchedule T) (k : ℕ) : 0 < S.alphaBar k := by
  rw [alphaBar_apply]
  exact Finset.prod_pos fun s _ ↦ S.alpha_pos s

lemma alphaBar_succ {T : ℕ} (S : NoiseSchedule T) (t : Fin T) :
    S.alphaBar (t + 1) = S.alphaBar t * S.alpha t := by
  rw [alphaBar_apply, alphaBar_apply]
  have hsplit : (Finset.univ.filter fun s : Fin T ↦ (s : ℕ) < (t : ℕ) + 1) =
      insert t (Finset.univ.filter fun s : Fin T ↦ (s : ℕ) < (t : ℕ)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : t ∉ (Finset.univ.filter fun s : Fin T ↦ (s : ℕ) < (t : ℕ)) := by
    simp
  rw [hsplit, Finset.prod_insert hnotmem, mul_comm]

lemma alphaBar_lt_one {T : ℕ} (S : NoiseSchedule T) {k : ℕ} (hk1 : 1 ≤ k) (hkT : k ≤ T) :
    S.alphaBar k < 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    have hmT : m < T := Nat.lt_of_succ_le hkT
    let t : Fin T := ⟨m, hmT⟩
    have hstep : S.alphaBar (m + 1) = S.alphaBar m * S.alpha t := S.alphaBar_succ t
    rw [hstep]
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · rw [S.alphaBar_zero, one_mul]
      exact S.alpha_lt_one t
    · have ihm : S.alphaBar m < 1 := ih hmpos (Nat.le_of_lt hmT)
      have ha : S.alpha t < 1 := S.alpha_lt_one t
      have ha_pos : 0 < S.alpha t := S.alpha_pos t
      nlinarith [S.alphaBar_pos m]

lemma one_sub_alphaBar_pos {T : ℕ} (S : NoiseSchedule T) {k : ℕ} (hk1 : 1 ≤ k) (hkT : k ≤ T) :
    0 < 1 - S.alphaBar k := by
  linarith [S.alphaBar_lt_one hk1 hkT]

lemma alphaBar_anti_step {T : ℕ} (S : NoiseSchedule T) (t : Fin T) :
    S.alphaBar (t + 1) < S.alphaBar t := by
  rw [S.alphaBar_succ t]
  have hp : 0 < S.alphaBar t := S.alphaBar_pos t
  have ha : S.alpha t < 1 := S.alpha_lt_one t
  nlinarith

lemma alpha_eq_alphaBar_div {T : ℕ} (S : NoiseSchedule T) (t : Fin T) :
    S.alpha t = S.alphaBar (t + 1) / S.alphaBar t := by
  rw [S.alphaBar_succ t, mul_div_cancel_left₀ _ (S.alphaBar_pos t).ne']

end NoiseSchedule

end Schedule

/-! ### 2. Unconditional Tweedie Formula and Computable Noise-Prediction Estimator -/

section TweedieEstimator

variable {N : ℕ}

/-- Bayes-optimal unconditional Tweedie posterior mean formula
$\mathbb{E}[x_0 \mid x_t] = \bar{\alpha}_t^{-1/2}(x_t + (1 - \bar{\alpha}_t) s_t(x_t))$
given cumulative signal retention $\bar{\alpha}_t$ and score vector $s_t(x_t)$. -/
noncomputable def uncondTweedieMean (alphaBar : ℝ) (x score : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  (Real.sqrt alphaBar)⁻¹ • (x + (1 - alphaBar) • score)

lemma uncondTweedieMean_def (alphaBar : ℝ) :
    uncondTweedieMean (N := N) alphaBar =
      fun x score ↦ (Real.sqrt alphaBar)⁻¹ • (x + (1 - alphaBar) • score) := rfl

@[simp, grind =]
lemma uncondTweedieMean_apply (alphaBar : ℝ) (x score : EuclideanSpace ℝ (Fin N)) :
    uncondTweedieMean alphaBar x score =
      (Real.sqrt alphaBar)⁻¹ • (x + (1 - alphaBar) • score) := rfl

/-- Computable Tweedie clean-signal estimator
$\hat{x}_0(x_t) = \bar{\alpha}_t^{-1/2}(x_t - \sqrt{1 - \bar{\alpha}_t}\,\varepsilon_\theta)$
expressed in terms of the predicted noise $\varepsilon_\theta = \varepsilon_\theta(x_t, t)$. -/
noncomputable def tweedieEstimator (alphaBar : ℝ) (x epsPred : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  (Real.sqrt alphaBar)⁻¹ • (x - Real.sqrt (1 - alphaBar) • epsPred)

lemma tweedieEstimator_def (alphaBar : ℝ) :
    tweedieEstimator (N := N) alphaBar =
      fun x epsPred ↦ (Real.sqrt alphaBar)⁻¹ • (x - Real.sqrt (1 - alphaBar) • epsPred) := rfl

@[simp, grind =]
lemma tweedieEstimator_apply (alphaBar : ℝ) (x epsPred : EuclideanSpace ℝ (Fin N)) :
    tweedieEstimator alphaBar x epsPred =
      (Real.sqrt alphaBar)⁻¹ • (x - Real.sqrt (1 - alphaBar) • epsPred) := rfl

/-- Substituting the score-to-noise relation
$\nabla_{x_t}\log p_t(x_t) = -(1 - \bar{\alpha}_t)^{-1/2}\varepsilon_\theta(x_t, t)$
into `uncondTweedieMean` recovers `tweedieEstimator` identically when $1 - \bar{\alpha}_t > 0$. -/
theorem tweedieEstimator_eq_uncondTweedieMean {alphaBar : ℝ} (h1 : 0 < 1 - alphaBar)
    (x epsPred : EuclideanSpace ℝ (Fin N)) :
    tweedieEstimator alphaBar x epsPred =
      uncondTweedieMean alphaBar x (-(Real.sqrt (1 - alphaBar))⁻¹ • epsPred) := by
  have hsq_pos : 0 < Real.sqrt (1 - alphaBar) := Real.sqrt_pos.mpr h1
  have hcoeff : (1 - alphaBar) * (-(Real.sqrt (1 - alphaBar))⁻¹) = -Real.sqrt (1 - alphaBar) := by
    calc
      (1 - alphaBar) * (-(Real.sqrt (1 - alphaBar))⁻¹)
        = -(Real.sqrt (1 - alphaBar) * Real.sqrt (1 - alphaBar) *
            (Real.sqrt (1 - alphaBar))⁻¹) := by
          rw [Real.mul_self_sqrt h1.le]; ring
      _ = -Real.sqrt (1 - alphaBar) := by
          rw [mul_assoc, mul_inv_cancel₀ hsq_pos.ne', mul_one]
  rw [tweedieEstimator_apply, uncondTweedieMean_apply]
  congr 1
  rw [smul_smul, hcoeff, neg_smul, sub_eq_add_neg]

/-- Rearranging `tweedieEstimator` isolates the predicted noise
$\varepsilon_\theta(x_t, t) = (1 - \bar{\alpha}_t)^{-1/2}(x_t - \sqrt{\bar{\alpha}_t}\,\hat{x}_0)$
whenever $\bar{\alpha}_t > 0$ and $1 - \bar{\alpha}_t > 0$. -/
theorem noisePred_eq_of_tweedieEstimator {alphaBar : ℝ} (h0 : 0 < alphaBar) (h1 : 0 < 1 - alphaBar)
    (x epsPred : EuclideanSpace ℝ (Fin N)) :
    epsPred =
      (Real.sqrt (1 - alphaBar))⁻¹ •
        (x - Real.sqrt alphaBar • tweedieEstimator alphaBar x epsPred) := by
  have ha_pos : 0 < Real.sqrt alphaBar := Real.sqrt_pos.mpr h0
  have hb_pos : 0 < Real.sqrt (1 - alphaBar) := Real.sqrt_pos.mpr h1
  rw [tweedieEstimator_apply, smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul,
    sub_sub_cancel, smul_smul, inv_mul_cancel₀ hb_pos.ne', one_smul]

end TweedieEstimator

/-! ### 3. DDPM, DDIM, and Unified Linear Reverse Transition Steps -/

section ReverseSamplers

variable {N : ℕ}

/-- DDPM reverse posterior mean $\tilde{\mu}_t(x_t, x_0)$ given $\bar{\alpha}_{t-1}$ and
$\bar{\alpha}_t$, with $\alpha_t = \bar{\alpha}_t / \bar{\alpha}_{t-1}$ and
$\beta_t = 1 - \alpha_t$. -/
noncomputable def ddpmPosteriorMean (alphaBarPrev alphaBar : ℝ)
    (x x0 : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  ((Real.sqrt alphaBarPrev * (1 - alphaBar / alphaBarPrev)) / (1 - alphaBar)) • x0 +
    ((Real.sqrt (alphaBar / alphaBarPrev) * (1 - alphaBarPrev)) / (1 - alphaBar)) • x

lemma ddpmPosteriorMean_def (alphaBarPrev alphaBar : ℝ) :
    ddpmPosteriorMean (N := N) alphaBarPrev alphaBar = fun x x0 ↦
      ((Real.sqrt alphaBarPrev * (1 - alphaBar / alphaBarPrev)) / (1 - alphaBar)) • x0 +
        ((Real.sqrt (alphaBar / alphaBarPrev) * (1 - alphaBarPrev)) / (1 - alphaBar)) • x := rfl

@[simp, grind =]
lemma ddpmPosteriorMean_apply (alphaBarPrev alphaBar : ℝ)
    (x x0 : EuclideanSpace ℝ (Fin N)) :
    ddpmPosteriorMean alphaBarPrev alphaBar x x0 =
      ((Real.sqrt alphaBarPrev * (1 - alphaBar / alphaBarPrev)) / (1 - alphaBar)) • x0 +
        ((Real.sqrt (alphaBar / alphaBarPrev) * (1 - alphaBarPrev)) / (1 - alphaBar)) • x := rfl

/-- DDPM reverse posterior variance
$\tilde{\beta}_t = \frac{1 - \bar{\alpha}_{t-1}}{1 - \bar{\alpha}_t}\beta_t$. -/
noncomputable def ddpmPosteriorVar (alphaBarPrev alphaBar : ℝ) : ℝ :=
  ((1 - alphaBarPrev) / (1 - alphaBar)) * (1 - alphaBar / alphaBarPrev)

lemma ddpmPosteriorVar_def (alphaBarPrev alphaBar : ℝ) :
    ddpmPosteriorVar alphaBarPrev alphaBar =
      ((1 - alphaBarPrev) / (1 - alphaBar)) * (1 - alphaBar / alphaBarPrev) := rfl

@[simp, grind =]
lemma ddpmPosteriorVar_apply (alphaBarPrev alphaBar : ℝ) :
    ddpmPosteriorVar alphaBarPrev alphaBar =
      ((1 - alphaBarPrev) / (1 - alphaBar)) * (1 - alphaBar / alphaBarPrev) := rfl

/-- Full stochastic DDPM reverse transition
$x_{t-1}^{\mathrm{DDPM}} = \tilde{\mu}_t(x_t, \hat{x}_0) + \sqrt{\tilde{\beta}_t}\,z$. -/
noncomputable def ddpmStep (alphaBarPrev alphaBar : ℝ)
    (x x0Hat z : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  ddpmPosteriorMean alphaBarPrev alphaBar x x0Hat +
    Real.sqrt (ddpmPosteriorVar alphaBarPrev alphaBar) • z

lemma ddpmStep_def (alphaBarPrev alphaBar : ℝ) :
    ddpmStep (N := N) alphaBarPrev alphaBar = fun x x0Hat z ↦
      ddpmPosteriorMean alphaBarPrev alphaBar x x0Hat +
        Real.sqrt (ddpmPosteriorVar alphaBarPrev alphaBar) • z := rfl

@[simp, grind =]
lemma ddpmStep_apply (alphaBarPrev alphaBar : ℝ)
    (x x0Hat z : EuclideanSpace ℝ (Fin N)) :
    ddpmStep alphaBarPrev alphaBar x x0Hat z =
      ddpmPosteriorMean alphaBarPrev alphaBar x x0Hat +
        Real.sqrt (ddpmPosteriorVar alphaBarPrev alphaBar) • z := rfl

/-- Deterministic DDIM reverse transition
$x_{t-1}^{\mathrm{DDIM}} = \sqrt{\bar{\alpha}_{t-1}}\,\hat{x}_0 +
\sqrt{(1 - \bar{\alpha}_{t-1})/(1 - \bar{\alpha}_t)}(x_t - \sqrt{\bar{\alpha}_t}\,\hat{x}_0)$. -/
noncomputable def ddimStep (alphaBarPrev alphaBar : ℝ)
    (x x0Hat : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  Real.sqrt alphaBarPrev • x0Hat +
    (Real.sqrt (1 - alphaBarPrev) / Real.sqrt (1 - alphaBar)) • (x - Real.sqrt alphaBar • x0Hat)

lemma ddimStep_def (alphaBarPrev alphaBar : ℝ) :
    ddimStep (N := N) alphaBarPrev alphaBar = fun x x0Hat ↦
      Real.sqrt alphaBarPrev • x0Hat +
        (Real.sqrt (1 - alphaBarPrev) / Real.sqrt (1 - alphaBar)) •
          (x - Real.sqrt alphaBar • x0Hat) := rfl

@[simp, grind =]
lemma ddimStep_apply (alphaBarPrev alphaBar : ℝ)
    (x x0Hat : EuclideanSpace ℝ (Fin N)) :
    ddimStep alphaBarPrev alphaBar x x0Hat =
      Real.sqrt alphaBarPrev • x0Hat +
        (Real.sqrt (1 - alphaBarPrev) / Real.sqrt (1 - alphaBar)) •
          (x - Real.sqrt alphaBar • x0Hat) := rfl

/-- Unified linear reverse transition $x_{t-1} = A_t \hat{x}_0 + B_t x_t + C_t$. -/
def linearReverseStep (A B : ℝ) (C x x0Hat : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  A • x0Hat + B • x + C

lemma linearReverseStep_def (A B : ℝ) (C : EuclideanSpace ℝ (Fin N)) :
    linearReverseStep A B C = fun x x0Hat ↦ A • x0Hat + B • x + C := rfl

@[simp, grind =]
lemma linearReverseStep_apply (A B : ℝ) (C x x0Hat : EuclideanSpace ℝ (Fin N)) :
    linearReverseStep A B C x x0Hat = A • x0Hat + B • x + C := rfl

/-- DDPM reverse transition coefficient $A_t^{\mathrm{DDPM}}$ multiplying $\hat{x}_0$. -/
noncomputable def ddpmCoeffA (alphaBarPrev alphaBar : ℝ) : ℝ :=
  (Real.sqrt alphaBarPrev * (1 - alphaBar / alphaBarPrev)) / (1 - alphaBar)

/-- DDPM reverse transition coefficient $B_t^{\mathrm{DDPM}}$ multiplying $x_t$. -/
noncomputable def ddpmCoeffB (alphaBarPrev alphaBar : ℝ) : ℝ :=
  (Real.sqrt (alphaBar / alphaBarPrev) * (1 - alphaBarPrev)) / (1 - alphaBar)

/-- DDPM reverse transition additive noise term $C_t^{\mathrm{DDPM}}$. -/
noncomputable def ddpmTermC (alphaBarPrev alphaBar : ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  Real.sqrt (ddpmPosteriorVar alphaBarPrev alphaBar) • z

/-- DDIM reverse transition coefficient $A_t^{\mathrm{DDIM}}$ multiplying $\hat{x}_0$. -/
noncomputable def ddimCoeffA (alphaBarPrev alphaBar : ℝ) : ℝ :=
  Real.sqrt alphaBarPrev -
    Real.sqrt (1 - alphaBarPrev) * (Real.sqrt alphaBar / Real.sqrt (1 - alphaBar))

/-- DDIM reverse transition coefficient $B_t^{\mathrm{DDIM}}$ multiplying $x_t$. -/
noncomputable def ddimCoeffB (alphaBarPrev alphaBar : ℝ) : ℝ :=
  Real.sqrt (1 - alphaBarPrev) / Real.sqrt (1 - alphaBar)

/-- `ddpmStep` matches `linearReverseStep` with coefficients
$(A_t^{\mathrm{DDPM}}, B_t^{\mathrm{DDPM}}, C_t^{\mathrm{DDPM}})$. -/
theorem ddpmStep_eq_linearReverseStep (alphaBarPrev alphaBar : ℝ)
    (x x0Hat z : EuclideanSpace ℝ (Fin N)) :
    ddpmStep alphaBarPrev alphaBar x x0Hat z =
      linearReverseStep (ddpmCoeffA alphaBarPrev alphaBar) (ddpmCoeffB alphaBarPrev alphaBar)
        (ddpmTermC alphaBarPrev alphaBar z) x x0Hat := by
  rfl

/-- `ddimStep` matches `linearReverseStep` with coefficients
$(A_t^{\mathrm{DDIM}}, B_t^{\mathrm{DDIM}}, 0)$. -/
theorem ddimStep_eq_linearReverseStep (alphaBarPrev alphaBar : ℝ)
    (x x0Hat : EuclideanSpace ℝ (Fin N)) :
    ddimStep alphaBarPrev alphaBar x x0Hat =
      linearReverseStep (ddimCoeffA alphaBarPrev alphaBar) (ddimCoeffB alphaBarPrev alphaBar)
        0 x x0Hat := by
  rw [ddimStep_apply, linearReverseStep_apply, ddimCoeffA, ddimCoeffB, add_zero,
    smul_sub, sub_smul, smul_smul]
  have hscalar : (Real.sqrt (1 - alphaBarPrev) / Real.sqrt (1 - alphaBar)) * Real.sqrt alphaBar =
      Real.sqrt (1 - alphaBarPrev) * (Real.sqrt alphaBar / Real.sqrt (1 - alphaBar)) := by ring
  rw [hscalar]
  abel

/-- Positivity of $A_t^{\mathrm{DDPM}}$ for any step $t$ of a `NoiseSchedule`. -/
theorem ddpmCoeffA_pos {T : ℕ} (S : NoiseSchedule T) (t : Fin T) :
    0 < ddpmCoeffA (S.alphaBar t) (S.alphaBar (t + 1)) := by
  rw [ddpmCoeffA, ← S.alpha_eq_alphaBar_div t]
  have h1 : 0 < Real.sqrt (S.alphaBar t) := Real.sqrt_pos.mpr (S.alphaBar_pos t)
  have h2 : 0 < 1 - S.alpha t := by rw [S.alpha_apply]; linarith [S.beta_pos t]
  have h3 : 0 < 1 - S.alphaBar (t + 1) :=
    S.one_sub_alphaBar_pos (Nat.succ_pos _) (Nat.succ_le_of_lt t.isLt)
  exact div_pos (mul_pos h1 h2) h3

/-- Positivity of $A_t^{\mathrm{DDIM}}$ for any step $t$ of a `NoiseSchedule`. -/
theorem ddimCoeffA_pos {T : ℕ} (S : NoiseSchedule T) (t : Fin T) :
    0 < ddimCoeffA (S.alphaBar t) (S.alphaBar (t + 1)) := by
  rw [ddimCoeffA, sub_pos]
  have ha0 : 0 < S.alphaBar (t + 1) := S.alphaBar_pos (t + 1)
  have ha1 : S.alphaBar (t + 1) < S.alphaBar t := S.alphaBar_anti_step t
  have hb_prev : 0 ≤ 1 - S.alphaBar t := by
    rcases Nat.eq_zero_or_pos (t : ℕ) with ht0 | htpos
    · rw [ht0, S.alphaBar_zero, sub_self]
    · exact (S.one_sub_alphaBar_pos htpos (Nat.le_of_lt t.isLt)).le
  have hb_curr : 0 < 1 - S.alphaBar (t + 1) :=
    S.one_sub_alphaBar_pos (Nat.succ_pos _) (Nat.succ_le_of_lt t.isLt)
  have hb_lt : 1 - S.alphaBar t < 1 - S.alphaBar (t + 1) := by linarith
  have hsqrt_a : Real.sqrt (S.alphaBar (t + 1)) < Real.sqrt (S.alphaBar t) :=
    Real.sqrt_lt_sqrt ha0.le ha1
  have hsqrt_b : Real.sqrt (1 - S.alphaBar t) / Real.sqrt (1 - S.alphaBar (t + 1)) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr hb_curr)]
    exact Real.sqrt_lt_sqrt hb_prev hb_lt
  calc
    Real.sqrt (1 - S.alphaBar t) *
        (Real.sqrt (S.alphaBar (t + 1)) / Real.sqrt (1 - S.alphaBar (t + 1)))
      = (Real.sqrt (1 - S.alphaBar t) / Real.sqrt (1 - S.alphaBar (t + 1))) *
          Real.sqrt (S.alphaBar (t + 1)) := by ring
    _ ≤ 1 * Real.sqrt (S.alphaBar (t + 1)) :=
        mul_le_mul_of_nonneg_right hsqrt_b.le (Real.sqrt_pos.mpr ha0).le
    _ = Real.sqrt (S.alphaBar (t + 1)) := one_mul _
    _ < Real.sqrt (S.alphaBar t) := hsqrt_a

/-- **Remark 1**: For $\hat{x}_0 = \mathrm{tweedieEstimator}\ \bar{\alpha}_t\ x_t\ \varepsilon$,
the deterministic DDIM update `ddimStep` equals
$\sqrt{\bar{\alpha}_{t-1}}\,\hat{x}_0 + \sqrt{1 - \bar{\alpha}_{t-1}}\,\varepsilon$
used in line 5 of Algorithm 1 (`DDIM-RDPS`). -/
theorem ddimStep_eq_noise_form (alphaBarPrev : ℝ) {alphaBar : ℝ}
    (h0 : 0 < alphaBar) (h1 : 0 < 1 - alphaBar)
    (x epsPred : EuclideanSpace ℝ (Fin N)) :
    ddimStep alphaBarPrev alphaBar x (tweedieEstimator alphaBar x epsPred) =
      Real.sqrt alphaBarPrev • tweedieEstimator alphaBar x epsPred +
        Real.sqrt (1 - alphaBarPrev) • epsPred := by
  have ha_pos : 0 < Real.sqrt alphaBar := Real.sqrt_pos.mpr h0
  have hb_pos : 0 < Real.sqrt (1 - alphaBar) := Real.sqrt_pos.mpr h1
  rw [ddimStep_apply]
  congr 1
  have hdiff : x - Real.sqrt alphaBar • tweedieEstimator alphaBar x epsPred =
      Real.sqrt (1 - alphaBar) • epsPred := by
    rw [tweedieEstimator_apply, smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul, sub_sub_cancel]
  rw [hdiff, smul_smul, div_mul_cancel₀ _ hb_pos.ne']

end ReverseSamplers

end Papers.arxiv_2605_19621
