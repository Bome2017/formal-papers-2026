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

public import Papers.arxiv_2605_19621.DiffusionSchedule
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Regularized Diffusion Posterior Sampling (RDPS), Algorithm DDIM-RDPS, and Graph Regularizers

Formalization of Section 4 of Alberti, Lazzaro, Morigi, Santacesaria, and Wang
(`arXiv:2605.19621v1`), covering:

1. Conditional guidance correction $\Delta_t$, step scale $\eta_t$, linear reverse transition
   decomposition, and gradient-based RDPS step (`arxiv.tex:451-531`).
2. Algorithm 1 (`DDIM-RDPS`, `arxiv.tex:536-553`): adaptive step size `adaptiveStepSize`,
   coordinatewise positivity projection `positivityProject`, single step `ddimRdpsStep`,
   multi-step loop `ddimRdpsRun`, and positivity preservation `ddimRdpsStep_coord_ge_eps`.
3. Explicit graph regularizers (`arxiv.tex:566-590`, Section 4.1.1): Tikhonov (`tikhonovReg`),
   Generalized Tikhonov (`genTikhonovReg`, `incidenceTikhonovReg`), anisotropic graph Total
   Variation (`graphTVReg`), and its smooth approximation (`smoothGraphTVReg`).

## Source correspondence

From `arxiv.tex`:

- `\label{eq:delta}` (`arxiv.tex:455`): `guidanceCorrection`.
- `\label{eq:step1}`, `\label{eq:step2}` (`arxiv.tex:476-498`):
  `rdpsStepScale`, `linearReverseStep_add_guidanceCorrection`, `rdpsStepScale_pos`.
- `\label{eq:rdps_2}` (`arxiv.tex:523`): `rdpsObjective`, `rdpsGradientStep`.
- Algorithm 1 (`\label{algorithm_reg}`, `arxiv.tex:536-553`): `adaptiveStepSize`,
  `adaptiveStepSize_nonneg`, `adaptiveStepSize_le`, `positivityProject`,
  `le_positivityProject_apply`, `positivityProject_idempotent`, `ddimRdpsStep`, `ddimRdpsRun`,
  `ddimRdpsStep_coord_ge_eps`, `ddimRdpsRun_coord_ge_eps`.
- Section 4.1.1 (`\label{eq:regT}`, `arxiv.tex:566-590`):
  `tikhonovReg`, `tikhonovReg_nonneg`, `tikhonovReg_eq_zero_iff`, `gradient_tikhonovReg`,
  `genTikhonovReg`, `incidenceTikhonovReg`, `incidenceTikhonovReg_eq_dotProduct`, `graphTVReg`,
  `graphTVReg_add_le`, `graphTVReg_smul`, `smoothGraphTVReg`, `smoothGraphTVReg_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2605_19621

/-! ### 1. Conditional Guidance Correction and Gradient-Based RDPS Step -/

section ConditionalGuidance

variable {N M : ℕ}

/-- Guidance correction vector
$\Delta_t := \frac{1 - \bar{\alpha}_t}{\sqrt{\bar{\alpha}_t}}
(\nabla_{x_t}\log p_t(y \mid x_t) + \nabla_{x_t}\log p_R(x_t))$
from `\label{eq:delta}`. -/
noncomputable def guidanceCorrection (alphaBar : ℝ)
    (likScore regScore : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  ((1 - alphaBar) / Real.sqrt alphaBar) • (likScore + regScore)

lemma guidanceCorrection_def (alphaBar : ℝ) :
    guidanceCorrection (N := N) alphaBar = fun likScore regScore ↦
      ((1 - alphaBar) / Real.sqrt alphaBar) • (likScore + regScore) := rfl

@[simp, grind =]
lemma guidanceCorrection_apply (alphaBar : ℝ)
    (likScore regScore : EuclideanSpace ℝ (Fin N)) :
    guidanceCorrection alphaBar likScore regScore =
      ((1 - alphaBar) / Real.sqrt alphaBar) • (likScore + regScore) := rfl

/-- Regularized conditional posterior mean decomposition. -/
theorem uncondTweedieMean_add_scores (alphaBar : ℝ)
    (x uncScore likScore regScore : EuclideanSpace ℝ (Fin N)) :
    uncondTweedieMean alphaBar x (uncScore + likScore + regScore) =
      uncondTweedieMean alphaBar x uncScore +
        guidanceCorrection alphaBar likScore regScore := by
  rw [uncondTweedieMean_apply, uncondTweedieMean_apply, guidanceCorrection_apply]
  have h1 : x + (1 - alphaBar) • (uncScore + likScore + regScore) =
      (x + (1 - alphaBar) • uncScore) + (1 - alphaBar) • (likScore + regScore) := by
    rw [add_assoc uncScore likScore regScore, smul_add, add_assoc]
  rw [h1, smul_add, smul_smul, div_eq_inv_mul]

/-- Conditional guidance step scale
$\eta_t := A_t \frac{1 - \bar{\alpha}_t}{\sqrt{\bar{\alpha}_t}}$. -/
noncomputable def rdpsStepScale (A alphaBar : ℝ) : ℝ :=
  A * ((1 - alphaBar) / Real.sqrt alphaBar)

lemma rdpsStepScale_def (A alphaBar : ℝ) :
    rdpsStepScale A alphaBar = A * ((1 - alphaBar) / Real.sqrt alphaBar) := rfl

@[simp, grind =]
lemma rdpsStepScale_apply (A alphaBar : ℝ) :
    rdpsStepScale A alphaBar = A * ((1 - alphaBar) / Real.sqrt alphaBar) := rfl

/-- Linear conditional reverse transition decomposition: substituting $\hat{x}_0 + \Delta_t$
into `linearReverseStep` shifts the
unconditional reverse step by $\eta_t (\nabla_{x_t}\log p_t(y \mid x_t) +
\nabla_{x_t}\log p_R(x_t))$. -/
theorem linearReverseStep_add_guidanceCorrection (A B alphaBar : ℝ)
    (C x x0Hat likScore regScore : EuclideanSpace ℝ (Fin N)) :
    linearReverseStep A B C x (x0Hat + guidanceCorrection alphaBar likScore regScore) =
      linearReverseStep A B C x x0Hat +
        rdpsStepScale A alphaBar • (likScore + regScore) := by
  rw [linearReverseStep_apply, linearReverseStep_apply, guidanceCorrection_apply,
    rdpsStepScale_apply, smul_add, smul_smul]
  abel

/-- Positivity $\eta_t > 0$ when $A_t > 0$ and $0 < \bar{\alpha}_t < 1$ (`arxiv.tex:499`). -/
theorem rdpsStepScale_pos {A alphaBar : ℝ} (hA : 0 < A) (h0 : 0 < alphaBar) (h1 : alphaBar < 1) :
    0 < rdpsStepScale A alphaBar := by
  rw [rdpsStepScale_apply]
  exact mul_pos hA (div_pos (sub_pos.mpr h1) (Real.sqrt_pos.mpr h0))

/-- Positivity of `rdpsStepScale` for the DDPM coefficient $A_t^{\mathrm{DDPM}}$. -/
theorem rdpsStepScale_ddpm_pos {T : ℕ} (S : NoiseSchedule T) (t : Fin T) :
    0 < rdpsStepScale (ddpmCoeffA (S.alphaBar t) (S.alphaBar (t + 1))) (S.alphaBar (t + 1)) :=
  rdpsStepScale_pos (ddpmCoeffA_pos S t) (S.alphaBar_pos (t + 1))
    (S.alphaBar_lt_one (Nat.succ_pos _) (Nat.succ_le_of_lt t.isLt))

/-- Positivity of `rdpsStepScale` for the DDIM coefficient $A_t^{\mathrm{DDIM}}$. -/
theorem rdpsStepScale_ddim_pos {T : ℕ} (S : NoiseSchedule T) (t : Fin T) :
    0 < rdpsStepScale (ddimCoeffA (S.alphaBar t) (S.alphaBar (t + 1))) (S.alphaBar (t + 1)) :=
  rdpsStepScale_pos (ddimCoeffA_pos S t) (S.alphaBar_pos (t + 1))
    (S.alphaBar_lt_one (Nat.succ_pos _) (Nat.succ_le_of_lt t.isLt))

/-- Regularized variational objective
$\frac{1}{2\sigma_y^2}\|y - \mathcal{F}(\hat{x}_0(z))\|_2^2 + \lambda R(\hat{x}_0(z))$
appearing in `\label{eq:rdps_2}`. -/
noncomputable def rdpsObjective (alphaBar sigmaY lam : ℝ)
    (epsNet : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (forwardOp : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (reg : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin M)) (z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 / (2 * sigmaY ^ 2)) * ‖y - forwardOp (tweedieEstimator alphaBar z (epsNet z))‖ ^ 2 +
    lam * reg (tweedieEstimator alphaBar z (epsNet z))

lemma rdpsObjective_def (alphaBar sigmaY lam : ℝ)
    (epsNet : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (forwardOp : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (reg : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin M)) :
    rdpsObjective alphaBar sigmaY lam epsNet forwardOp reg y = fun z ↦
      (1 / (2 * sigmaY ^ 2)) * ‖y - forwardOp (tweedieEstimator alphaBar z (epsNet z))‖ ^ 2 +
        lam * reg (tweedieEstimator alphaBar z (epsNet z)) := rfl

@[simp, grind =]
lemma rdpsObjective_apply (alphaBar sigmaY lam : ℝ)
    (epsNet : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (forwardOp : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (reg : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin M)) (z : EuclideanSpace ℝ (Fin N)) :
    rdpsObjective alphaBar sigmaY lam epsNet forwardOp reg y z =
      (1 / (2 * sigmaY ^ 2)) * ‖y - forwardOp (tweedieEstimator alphaBar z (epsNet z))‖ ^ 2 +
        lam * reg (tweedieEstimator alphaBar z (epsNet z)) := rfl

/-- Gradient-based RDPS reverse update:
$x_{t-1} = x_{t-1}^{\mathrm{DD}} - \eta_t \nabla_{x_t}\!\left[
\frac{1}{2\sigma_y^2}\|y - \mathcal{F}(\hat{x}_0(x_t))\|_2^2 + \lambda R(\hat{x}_0(x_t))\right]$. -/
noncomputable def rdpsGradientStep (alphaBar etaT sigmaY lam : ℝ)
    (epsNet : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (forwardOp : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (reg : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin M)) (xDD x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  xDD - etaT • gradient (rdpsObjective alphaBar sigmaY lam epsNet forwardOp reg y) x

lemma rdpsGradientStep_def (alphaBar etaT sigmaY lam : ℝ)
    (epsNet : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (forwardOp : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (reg : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin M)) :
    rdpsGradientStep alphaBar etaT sigmaY lam epsNet forwardOp reg y = fun xDD x ↦
      xDD - etaT • gradient (rdpsObjective alphaBar sigmaY lam epsNet forwardOp reg y) x := rfl

@[simp, grind =]
lemma rdpsGradientStep_apply (alphaBar etaT sigmaY lam : ℝ)
    (epsNet : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (forwardOp : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (reg : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin M)) (xDD x : EuclideanSpace ℝ (Fin N)) :
    rdpsGradientStep alphaBar etaT sigmaY lam epsNet forwardOp reg y xDD x =
      xDD - etaT • gradient (rdpsObjective alphaBar sigmaY lam epsNet forwardOp reg y) x := rfl

end ConditionalGuidance

/-! ### 2. Algorithm 1: DDIM-RDPS -/

section AlgorithmDDIMRDPS

variable {N M : ℕ}

/-- Residual-normalized adaptive step size
$\eta_t := \frac{\eta}{\|y - y_0\|_2 + \epsilon}$ (line 7 of Algorithm 1). -/
noncomputable def adaptiveStepSize (η ε : ℝ) (y y0 : EuclideanSpace ℝ (Fin M)) : ℝ :=
  η / (‖y - y0‖ + ε)

lemma adaptiveStepSize_def (η ε : ℝ) :
    adaptiveStepSize (M := M) η ε = fun y y0 ↦ η / (‖y - y0‖ + ε) := rfl

@[simp, grind =]
lemma adaptiveStepSize_apply (η ε : ℝ) (y y0 : EuclideanSpace ℝ (Fin M)) :
    adaptiveStepSize η ε y y0 = η / (‖y - y0‖ + ε) := rfl

/-- Nonnegativity $\eta_t \ge 0$ when $\eta \ge 0$ and $\epsilon > 0$. -/
theorem adaptiveStepSize_nonneg {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 < ε)
    (y y0 : EuclideanSpace ℝ (Fin M)) :
    0 ≤ adaptiveStepSize η ε y y0 := by
  rw [adaptiveStepSize_apply]
  exact div_nonneg hη (by linarith [norm_nonneg (y - y0)])

/-- Upper bound $\eta_t \le \eta / \epsilon$ when $\eta \ge 0$ and $\epsilon > 0$. -/
theorem adaptiveStepSize_le {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 < ε)
    (y y0 : EuclideanSpace ℝ (Fin M)) :
    adaptiveStepSize η ε y y0 ≤ η / ε := by
  rw [adaptiveStepSize_apply]
  exact div_le_div_of_nonneg_left hη hε (le_add_of_nonneg_left (norm_nonneg (y - y0)))

/-- Coordinatewise positivity projection $x \mapsto \max(x, \epsilon)$ (line 9 of Algorithm 1). -/
def positivityProject (ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ max (x i) ε)

lemma positivityProject_def (ε : ℝ) :
    positivityProject (N := N) ε = fun x ↦ WithLp.toLp 2 (fun i ↦ max (x i) ε) := rfl

@[simp, grind =]
lemma positivityProject_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    positivityProject ε x i = max (x i) ε := rfl

/-- Coordinatewise lower bound $\epsilon \le (\max(x, \epsilon))_i$. -/
theorem le_positivityProject_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    ε ≤ positivityProject ε x i :=
  le_max_right (x i) ε

/-- Idempotence of `positivityProject ε`. -/
theorem positivityProject_idempotent (ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    positivityProject ε (positivityProject ε x) = positivityProject ε x := by
  ext i
  simp

/-- Single reverse iteration (lines 3–9) of Algorithm 1 (`DDIM-RDPS`). -/
noncomputable def ddimRdpsStep (alphaBarPrev alphaBar η ε lam : ℝ)
    (epsNet : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (forwardOp : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (reg : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  let epsPred := epsNet x
  let x0Hat := tweedieEstimator alphaBar x epsPred
  let xTilde := ddimStep alphaBarPrev alphaBar x x0Hat
  let y0 := forwardOp x0Hat
  let etaT := adaptiveStepSize η ε y y0
  let gradObj := gradient
    (fun z ↦ ‖y - forwardOp (tweedieEstimator alphaBar z (epsNet z))‖ ^ 2 +
      lam * reg (tweedieEstimator alphaBar z (epsNet z))) x
  positivityProject ε (xTilde - etaT • gradObj)

/-- Equivalence of the DDIM predictor inside `ddimRdpsStep` with the explicit predicted-noise
formula $\sqrt{\bar{\alpha}_{t-1}}\,\hat{x}_0 + \sqrt{1 - \bar{\alpha}_{t-1}}\,\varepsilon_\theta$
in line 5 of Algorithm 1. -/
theorem ddimRdpsStep_eq_noise_form (alphaBarPrev : ℝ) {alphaBar : ℝ}
    (h0 : 0 < alphaBar) (h1 : 0 < 1 - alphaBar) (η ε lam : ℝ)
    (epsNet : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (forwardOp : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (reg : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) :
    ddimRdpsStep alphaBarPrev alphaBar η ε lam epsNet forwardOp reg y x =
      positivityProject ε
        ((Real.sqrt alphaBarPrev • tweedieEstimator alphaBar x (epsNet x) +
            Real.sqrt (1 - alphaBarPrev) • epsNet x) -
          adaptiveStepSize η ε y (forwardOp (tweedieEstimator alphaBar x (epsNet x))) •
            gradient
              (fun z ↦ ‖y - forwardOp (tweedieEstimator alphaBar z (epsNet z))‖ ^ 2 +
                lam * reg (tweedieEstimator alphaBar z (epsNet z))) x) := by
  dsimp only [ddimRdpsStep]
  rw [ddimStep_eq_noise_form alphaBarPrev h0 h1 x (epsNet x)]

/-- Every output coordinate of `ddimRdpsStep` satisfies $\epsilon \le (x_{t-1})_i$. -/
theorem ddimRdpsStep_coord_ge_eps (alphaBarPrev alphaBar η ε lam : ℝ)
    (epsNet : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (forwardOp : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (reg : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    ε ≤ ddimRdpsStep alphaBarPrev alphaBar η ε lam epsNet forwardOp reg y x i :=
  le_positivityProject_apply ε _ i

/-- Full reverse diffusion loop of Algorithm 1 (`DDIM-RDPS`),
running $k$ steps down from $x_k$ to $x_0^*$. -/
noncomputable def ddimRdpsRun {T : ℕ} (S : NoiseSchedule T) (η ε lam : ℝ)
    (epsNet : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (forwardOp : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (reg : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin M)) :
    ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)
  | 0, x => x
  | k + 1, x =>
      ddimRdpsRun S η ε lam epsNet forwardOp reg y k
        (ddimRdpsStep (S.alphaBar k) (S.alphaBar (k + 1)) η ε lam (epsNet k) forwardOp reg y x)

@[simp]
lemma ddimRdpsRun_zero {T : ℕ} (S : NoiseSchedule T) (η ε lam : ℝ)
    (epsNet : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (forwardOp : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (reg : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) :
    ddimRdpsRun S η ε lam epsNet forwardOp reg y 0 x = x := rfl

lemma ddimRdpsRun_succ {T : ℕ} (S : NoiseSchedule T) (η ε lam : ℝ)
    (epsNet : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (forwardOp : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (reg : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin M)) (k : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    ddimRdpsRun S η ε lam epsNet forwardOp reg y (k + 1) x =
      ddimRdpsRun S η ε lam epsNet forwardOp reg y k
        (ddimRdpsStep (S.alphaBar k) (S.alphaBar (k + 1)) η ε lam (epsNet k) forwardOp reg y x) :=
  rfl

/-- For any $k \ge 1$, every coordinate of `ddimRdpsRun` satisfies $\epsilon \le (x_0^*)_i$. -/
theorem ddimRdpsRun_coord_ge_eps {T : ℕ} (S : NoiseSchedule T) (η ε lam : ℝ)
    (epsNet : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (forwardOp : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (reg : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin M)) {k : ℕ} (hk : 1 ≤ k)
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    ε ≤ ddimRdpsRun S η ε lam epsNet forwardOp reg y k x i := by
  induction k generalizing x with
  | zero => omega
  | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [ddimRdpsRun_succ, ddimRdpsRun_zero]
        exact ddimRdpsStep_coord_ge_eps _ _ _ _ _ _ _ _ _ _ i
      · rw [ddimRdpsRun_succ]
        exact ih hm _

end AlgorithmDDIMRDPS

/-! ### 3. Explicit Graph Regularizers (Section 4.1.1) -/

section ExplicitRegularizers

/-- Zeroth-order Tikhonov regularizer $R_{\mathrm{Tik}}(x) = \sum_{i \in \mathcal{V}} x_i^2$
(`\label{eq:regT}`, `arxiv.tex:571-574`). -/
def tikhonovReg {V : Type*} [Fintype V] (x : V → ℝ) : ℝ :=
  ∑ i : V, x i ^ 2

lemma tikhonovReg_def {V : Type*} [Fintype V] :
    tikhonovReg (V := V) = fun x ↦ ∑ i : V, x i ^ 2 := rfl

@[simp, grind =]
lemma tikhonovReg_apply {V : Type*} [Fintype V] (x : V → ℝ) :
    tikhonovReg x = ∑ i : V, x i ^ 2 := rfl

/-- Nonnegativity $0 \le R_{\mathrm{Tik}}(x)$. -/
theorem tikhonovReg_nonneg {V : Type*} [Fintype V] (x : V → ℝ) :
    0 ≤ tikhonovReg x :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)

/-- Strict definiteness $R_{\mathrm{Tik}}(x) = 0 \iff x = 0$. -/
theorem tikhonovReg_eq_zero_iff {V : Type*} [Fintype V] (x : V → ℝ) :
    tikhonovReg x = 0 ↔ x = 0 := by
  rw [tikhonovReg_apply, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (x i)]
  simp [funext_iff]

/-- Equivalence of `tikhonovReg` on `EuclideanSpace ℝ (Fin N)` with $\|x\|_2^2$. -/
theorem tikhonovReg_eq_norm_sq {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    tikhonovReg x = ‖x‖ ^ 2 := by
  rw [tikhonovReg_apply, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Fréchet gradient characterization of `tikhonovReg` on `EuclideanSpace ℝ (Fin N)`. -/
theorem hasGradientAt_tikhonovReg {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin N) ↦ tikhonovReg z) ((2 : ℝ) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ ∑ i : Fin N, z i ^ 2)
      (∑ i : Fin N, ((2 : ℕ) • (EuclideanSpace.proj i x) ^ 1) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.pow 2)
  refine hsum.congr_fderiv ?_
  ext v
  simp only [sum_apply, smul_apply, EuclideanSpace.proj, PiLp.proj_apply, pow_one,
    nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    inner_smul_left, RCLike.conj_to_real]
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  ring

/-- Exact gradient $\nabla \bigl(\|x\|_2^2\bigr) = 2x$ on `EuclideanSpace ℝ (Fin N)`. -/
theorem gradient_tikhonovReg {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    gradient (fun z : EuclideanSpace ℝ (Fin N) ↦ tikhonovReg z) x = (2 : ℝ) • x :=
  (hasGradientAt_tikhonovReg x).gradient

/-- Graph-neighbor Generalized Tikhonov regularizer
$R_{\mathrm{GTik}}(x) = \frac{1}{2} \sum_{i \in \mathcal{V}}
\sum_{j \in \mathfrak{N}(i)} (x_j - x_i)^2$ (`arxiv.tex:578-583`). -/
noncomputable def genTikhonovReg {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (x : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, ∑ j ∈ G.neighborFinset i, (x j - x i) ^ 2

lemma genTikhonovReg_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    genTikhonovReg G = fun x ↦ (1 / 2 : ℝ) * ∑ i : V, ∑ j ∈ G.neighborFinset i, (x j - x i) ^ 2 :=
  rfl

@[simp, grind =]
lemma genTikhonovReg_apply {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (x : V → ℝ) :
    genTikhonovReg G x = (1 / 2 : ℝ) * ∑ i : V, ∑ j ∈ G.neighborFinset i, (x j - x i) ^ 2 :=
  rfl

/-- Nonnegativity $0 \le R_{\mathrm{GTik}}(x)$. -/
theorem genTikhonovReg_nonneg {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (x : V → ℝ) :
    0 ≤ genTikhonovReg G x := by
  rw [genTikhonovReg_apply]
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (x j - x i))

/-- Vanishing of `genTikhonovReg` on constant node signals $x \equiv c$. -/
theorem genTikhonovReg_const {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (c : ℝ) :
    genTikhonovReg G (fun _ ↦ c) = 0 := by
  simp [genTikhonovReg_apply]

/-- Oriented incidence-matrix Generalized Tikhonov regularizer
$R_{\mathrm{GTik}}(x) = \|D x\|_2^2 = \sum_{e \in \mathcal{E}} (D x)_e^2$
(`\label{eq:regGT}`, `arxiv.tex:580`). -/
def incidenceTikhonovReg {E V : Type*} [Fintype E] [Fintype V]
    (D : Matrix E V ℝ) (x : V → ℝ) : ℝ :=
  ∑ e : E, (Matrix.mulVec D x e) ^ 2

lemma incidenceTikhonovReg_def {E V : Type*} [Fintype E] [Fintype V] (D : Matrix E V ℝ) :
    incidenceTikhonovReg D = fun x ↦ ∑ e : E, (Matrix.mulVec D x e) ^ 2 := rfl

@[simp, grind =]
lemma incidenceTikhonovReg_apply {E V : Type*} [Fintype E] [Fintype V]
    (D : Matrix E V ℝ) (x : V → ℝ) :
    incidenceTikhonovReg D x = ∑ e : E, (Matrix.mulVec D x e) ^ 2 := rfl

/-- Quadratic form identity $\|D x\|_2^2 = x^\top (D^\top D) x$. -/
theorem incidenceTikhonovReg_eq_dotProduct {E V : Type*} [Fintype E] [Fintype V]
    (D : Matrix E V ℝ) (x : V → ℝ) :
    incidenceTikhonovReg D x = dotProduct x (Matrix.mulVec (Dᵀ * D) x) := by
  rw [incidenceTikhonovReg_apply, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  simp [dotProduct, sq]

/-- Nonnegativity $0 \le \|D x\|_2^2$. -/
theorem incidenceTikhonovReg_nonneg {E V : Type*} [Fintype E] [Fintype V]
    (D : Matrix E V ℝ) (x : V → ℝ) :
    0 ≤ incidenceTikhonovReg D x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Vanishing of `incidenceTikhonovReg D` on constants when each row of $D$ sums to zero. -/
theorem incidenceTikhonovReg_const_of_rowSum_zero {E V : Type*} [Fintype E] [Fintype V]
    {D : Matrix E V ℝ} (hD : ∀ e : E, ∑ i : V, D e i = 0) (c : ℝ) :
    incidenceTikhonovReg D (fun _ ↦ c) = 0 := by
  rw [incidenceTikhonovReg_apply]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  have hrow : Matrix.mulVec D (fun _ ↦ c) e = 0 := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hD e, zero_mul]
  rw [hrow, sq, zero_mul]

/-- Anisotropic graph Total Variation regularizer
$R_{\mathrm{TV}}(x) = \sum_{i \in \mathcal{V}} \sum_{j \in \mathfrak{N}(i)} |x_j - x_i|$
(`\label{eq:regTV}`, `arxiv.tex:587-588`). -/
def graphTVReg {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (x : V → ℝ) : ℝ :=
  ∑ i : V, ∑ j ∈ G.neighborFinset i, |x j - x i|

lemma graphTVReg_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    graphTVReg G = fun x ↦ ∑ i : V, ∑ j ∈ G.neighborFinset i, |x j - x i| := rfl

@[simp, grind =]
lemma graphTVReg_apply {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (x : V → ℝ) :
    graphTVReg G x = ∑ i : V, ∑ j ∈ G.neighborFinset i, |x j - x i| := rfl

/-- Nonnegativity $0 \le R_{\mathrm{TV}}(x)$. -/
theorem graphTVReg_nonneg {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (x : V → ℝ) :
    0 ≤ graphTVReg G x := by
  rw [graphTVReg_apply]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _

/-- Triangle inequality $R_{\mathrm{TV}}(x + y) \le R_{\mathrm{TV}}(x) + R_{\mathrm{TV}}(y)$. -/
theorem graphTVReg_add_le {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (x y : V → ℝ) :
    graphTVReg G (x + y) ≤ graphTVReg G x + graphTVReg G y := by
  rw [graphTVReg_apply, graphTVReg_apply, graphTVReg_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hdiff : (x + y) j - (x + y) i = (x j - x i) + (y j - y i) := by
    simp only [Pi.add_apply]
    ring
  rw [hdiff]
  exact abs_add_le (x j - x i) (y j - y i)

/-- Absolute homogeneity $R_{\mathrm{TV}}(c \cdot x) = |c|\,R_{\mathrm{TV}}(x)$. -/
theorem graphTVReg_smul {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (c : ℝ) (x : V → ℝ) :
    graphTVReg G (c • x) = |c| * graphTVReg G x := by
  rw [graphTVReg_apply, graphTVReg_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdiff : (c • x) j - (c • x) i = c * (x j - x i) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hdiff, abs_mul]

/-- Vanishing of `graphTVReg` on constant node signals $x \equiv c$. -/
theorem graphTVReg_const {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (c : ℝ) :
    graphTVReg G (fun _ ↦ c) = 0 := by
  simp [graphTVReg_apply]

/-- Smooth graph Total Variation approximation
$R_{\mathrm{TV},\delta}(x) = \sum_{i \in \mathcal{V}} \sum_{j \in \mathfrak{N}(i)}
\sqrt{(x_j - x_i)^2 + \delta^2}$ used for automatic differentiation (`arxiv.tex:589`). -/
noncomputable def smoothGraphTVReg {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (δ : ℝ) (x : V → ℝ) : ℝ :=
  ∑ i : V, ∑ j ∈ G.neighborFinset i, Real.sqrt ((x j - x i) ^ 2 + δ ^ 2)

lemma smoothGraphTVReg_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (δ : ℝ) :
    smoothGraphTVReg G δ = fun x ↦
      ∑ i : V, ∑ j ∈ G.neighborFinset i, Real.sqrt ((x j - x i) ^ 2 + δ ^ 2) := rfl

@[simp, grind =]
lemma smoothGraphTVReg_apply {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (δ : ℝ) (x : V → ℝ) :
    smoothGraphTVReg G δ x =
      ∑ i : V, ∑ j ∈ G.neighborFinset i, Real.sqrt ((x j - x i) ^ 2 + δ ^ 2) := rfl

/-- Nonnegativity $0 \le R_{\mathrm{TV},\delta}(x)$. -/
theorem smoothGraphTVReg_nonneg {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (δ : ℝ) (x : V → ℝ) :
    0 ≤ smoothGraphTVReg G δ x := by
  rw [smoothGraphTVReg_apply]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Real.sqrt_nonneg _

/-- Domination $R_{\mathrm{TV}}(x) \le R_{\mathrm{TV},\delta}(x)$ by the smooth approximation. -/
theorem graphTVReg_le_smoothGraphTVReg {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (δ : ℝ) (x : V → ℝ) :
    graphTVReg G x ≤ smoothGraphTVReg G δ x := by
  rw [graphTVReg_apply, smoothGraphTVReg_apply]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))

/-- Exact recovery $R_{\mathrm{TV},0}(x) = R_{\mathrm{TV}}(x)$ at $\delta = 0$. -/
theorem smoothGraphTVReg_zero {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (x : V → ℝ) :
    smoothGraphTVReg G 0 x = graphTVReg G x := by
  simp [smoothGraphTVReg_apply, graphTVReg_apply, Real.sqrt_sq_eq_abs]

end ExplicitRegularizers

end Papers.arxiv_2605_19621
