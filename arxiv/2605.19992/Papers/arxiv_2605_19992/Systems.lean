module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchun Bi, Jun Zheng, Guchuan Zhu, Jiye
   Zhang, "Robust synchronization for multi-agent systems governed by PDEs with observable and
   unobservable disturbances", arXiv:2605.19992 (v1), https://arxiv.org/abs/2605.19992. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2605_19992.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Disturbance Aggregations, Parabolic Regularity, Control Laws, and Compatibility Conditions

This module formalizes the disturbance aggregations, classical partial derivative predicates,
distributed control laws, error definitions, and initial-boundary compatibility conditions from
Sections 2 and 3 of Yongchun Bi, Jun Zheng, Guchuan Zhu, and Jiye Zhang, *Robust synchronization for
multi-agent systems governed by PDEs with observable and unobservable disturbances*
(`arXiv:2605.19992v1`):

1. **Disturbance aggregations and exponential unweighting**: $\mathcal{D}(t)$ (`calD`),
   $\mathcal{E}(T)$ (`calE`), pairwise differences `signalDiff`, `fieldDiff`,
   $\widetilde{\mathcal{D}}(t)$ (`tildeCalD`), $\widetilde{\mathcal{E}}(T)$ (`tildeCalE`), and
   `exp_neg_sigma_mul_cancel` / `normC01_le_of_exp_weighted_le`.
2. **Parabolic regularity and classical differential operators**: `partialX`, `partialXX`,
   `partialT`, and `IsClassicalParabolicField` (closed under negation, addition, and subtraction).
3. **Outputs, control laws, error fields, and compatibility**: outputs (`agentOutputY`,
   `agentOutputZ`, `refOutputZ`, `auxVOutputY`), ideal and perturbed control laws (`idealControlU0`,
   `idealControlU1`, `controlU0`, `controlU1`), tracking/synchronization/decoupled/observer error
   definitions, and `SatisfiesCompatibilityConditions` (Equations (11a)--(11d)).

## Main declarations

* `Papers.arxiv_2605_19992.calD`, `Papers.arxiv_2605_19992.calE`,
  `Papers.arxiv_2605_19992.signalDiff`, `Papers.arxiv_2605_19992.fieldDiff`,
  `Papers.arxiv_2605_19992.tildeCalD`, `Papers.arxiv_2605_19992.tildeCalE`
* `Papers.arxiv_2605_19992.partialX`, `Papers.arxiv_2605_19992.partialXX`,
  `Papers.arxiv_2605_19992.partialT`, `Papers.arxiv_2605_19992.IsClassicalParabolicField`
* `Papers.arxiv_2605_19992.agentOutputY`, `Papers.arxiv_2605_19992.controlU0`,
  `Papers.arxiv_2605_19992.controlU1`, `Papers.arxiv_2605_19992.trackingError`,
  `Papers.arxiv_2605_19992.syncError`, `Papers.arxiv_2605_19992.decoupledW`,
  `Papers.arxiv_2605_19992.observerErrorField`,
  `Papers.arxiv_2605_19992.SatisfiesCompatibilityConditions`

## Source correspondence

* `MAS_arxive_0515.tex`, Section 2 and Section 3.

## Formalization Notes

None in this module (see `Papers.arxiv_2605_19992.ExamplesAndErrata` and
`README.md#formalization-notes`).
-/

@[expose] public section

noncomputable section

open Set

namespace Papers.arxiv_2605_19992

/-! ### Section 1: Disturbance aggregations and exponential weight removal -/

/-- The unweighted unobservable disturbance term
$\mathcal{D}(t) := \frac{2}{\lambda - \sigma} \max_i \|f^{(i)}\|_{C(\overline{Q}_t)} +
\max_i \|d_0^{(i)}\|_{C([0,t])} + \frac{1}{l} \max_i \|d_1^{(i)}\|_{C([0,t])}$
from Theorem 3.2. -/
def calD {N : ℕ} [NeZero N] (P : MASParams N) (σ : ℝ)
    (f : Fin N → ℝ → ℝ → ℝ) (d₀ d₁ : Fin N → ℝ → ℝ) (t : ℝ) : ℝ :=
  (2 / (P.lam - σ)) * maxAgent (fun i ↦ normCQt t (f i)) +
    maxAgent (fun i ↦ normC0T t (d₀ i)) +
    (1 / P.l) * maxAgent (fun i ↦ normC0T t (d₁ i))

/-- The exponentially weighted unobservable disturbance term
$\mathcal{E}(T) :=
\frac{2}{\lambda - \sigma} \max_i \|e^{\sigma \cdot} f^{(i)}\|_{C(\overline{Q}_T)} +
\frac{1}{l} \max_i \|e^{\sigma \cdot} d_1^{(i)}\|_{C([0,T])} +
\max_i \|e^{\sigma \cdot} d_0^{(i)}\|_{C([0,T])}$
from Equation (34). -/
def calE {N : ℕ} [NeZero N] (P : MASParams N) (σ : ℝ)
    (f : Fin N → ℝ → ℝ → ℝ) (d₀ d₁ : Fin N → ℝ → ℝ) (T : ℝ) : ℝ :=
  (2 / (P.lam - σ)) * maxAgent (fun i ↦ normCQt T (fun x s ↦ Real.exp (σ * s) * f i x s)) +
    (1 / P.l) * maxAgent (fun i ↦ normC0T T (fun s ↦ Real.exp (σ * s) * d₁ i s)) +
    maxAgent (fun i ↦ normC0T T (fun s ↦ Real.exp (σ * s) * d₀ i s))

/-- The pairwise difference $h^{(i,j)} := h^{(i)} - h^{(j)}$ for single-variable signals. -/
def signalDiff {N : ℕ} (d : Fin N → ℝ → ℝ) (i j : Fin N) (t : ℝ) : ℝ := d i t - d j t

/-- The pairwise difference $f^{(i,j)}(x, t) := f^{(i)}(x, t) - f^{(j)}(x, t)$ for space-time
fields. -/
def fieldDiff {N : ℕ} (f : Fin N → ℝ → ℝ → ℝ) (i j : Fin N) (x t : ℝ) : ℝ := f i x t - f j x t

/-- The unweighted pairwise disturbance difference term
$\widetilde{\mathcal{D}}(t) :=
\frac{2}{\lambda - \sigma} \max_{i,j} \|f^{(i,j)}\|_{C(\overline{Q}_t)} +
\max_{i,j} \|d_0^{(i,j)}\|_{C([0,t])} +
\frac{1}{l} \max_{i,j} \|d_1^{(i,j)}\|_{C([0,t])}$
from Theorem 3.3. -/
def tildeCalD {N : ℕ} [NeZero N] (P : MASParams N) (σ : ℝ)
    (f : Fin N → ℝ → ℝ → ℝ) (d₀ d₁ : Fin N → ℝ → ℝ) (t : ℝ) : ℝ :=
  (2 / (P.lam - σ)) * maxAgentPair (fun i j ↦ normCQt t (fieldDiff f i j)) +
    maxAgentPair (fun i j ↦ normC0T t (signalDiff d₀ i j)) +
    (1 / P.l) * maxAgentPair (fun i j ↦ normC0T t (signalDiff d₁ i j))

/-- The exponentially weighted pairwise disturbance difference term
$\widetilde{\mathcal{E}}(T)$ from the proof of Theorem 3.3. -/
def tildeCalE {N : ℕ} [NeZero N] (P : MASParams N) (σ : ℝ)
    (f : Fin N → ℝ → ℝ → ℝ) (d₀ d₁ : Fin N → ℝ → ℝ) (T : ℝ) : ℝ :=
  (2 / (P.lam - σ)) *
      maxAgentPair (fun i j ↦ normCQt T (fun x s ↦ Real.exp (σ * s) * fieldDiff f i j x s)) +
    (1 / P.l) *
      maxAgentPair (fun i j ↦ normC0T T (fun s ↦ Real.exp (σ * s) * signalDiff d₁ i j s)) +
    maxAgentPair (fun i j ↦ normC0T T (fun s ↦ Real.exp (σ * s) * signalDiff d₀ i j s))

theorem calD_def {N : ℕ} [NeZero N] (P : MASParams N) (σ : ℝ)
    (f : Fin N → ℝ → ℝ → ℝ) (d₀ d₁ : Fin N → ℝ → ℝ) (t : ℝ) :
    calD P σ f d₀ d₁ t =
      (2 / (P.lam - σ)) * maxAgent (fun i ↦ normCQt t (f i)) +
        maxAgent (fun i ↦ normC0T t (d₀ i)) +
        (1 / P.l) * maxAgent (fun i ↦ normC0T t (d₁ i)) := rfl

theorem calE_def {N : ℕ} [NeZero N] (P : MASParams N) (σ : ℝ)
    (f : Fin N → ℝ → ℝ → ℝ) (d₀ d₁ : Fin N → ℝ → ℝ) (T : ℝ) :
    calE P σ f d₀ d₁ T =
      (2 / (P.lam - σ)) * maxAgent (fun i ↦ normCQt T (fun x s ↦ Real.exp (σ * s) * f i x s)) +
        (1 / P.l) * maxAgent (fun i ↦ normC0T T (fun s ↦ Real.exp (σ * s) * d₁ i s)) +
        maxAgent (fun i ↦ normC0T T (fun s ↦ Real.exp (σ * s) * d₀ i s)) := rfl

theorem signalDiff_def {N : ℕ} (d : Fin N → ℝ → ℝ) (i j : Fin N) (t : ℝ) :
    signalDiff d i j t = d i t - d j t := rfl

theorem fieldDiff_def {N : ℕ} (f : Fin N → ℝ → ℝ → ℝ) (i j : Fin N) (x t : ℝ) :
    fieldDiff f i j x t = f i x t - f j x t := rfl

theorem tildeCalD_def {N : ℕ} [NeZero N] (P : MASParams N) (σ : ℝ)
    (f : Fin N → ℝ → ℝ → ℝ) (d₀ d₁ : Fin N → ℝ → ℝ) (t : ℝ) :
    tildeCalD P σ f d₀ d₁ t =
      (2 / (P.lam - σ)) * maxAgentPair (fun i j ↦ normCQt t (fieldDiff f i j)) +
        maxAgentPair (fun i j ↦ normC0T t (signalDiff d₀ i j)) +
        (1 / P.l) * maxAgentPair (fun i j ↦ normC0T t (signalDiff d₁ i j)) := rfl

theorem tildeCalE_def {N : ℕ} [NeZero N] (P : MASParams N) (σ : ℝ)
    (f : Fin N → ℝ → ℝ → ℝ) (d₀ d₁ : Fin N → ℝ → ℝ) (T : ℝ) :
    tildeCalE P σ f d₀ d₁ T =
      (2 / (P.lam - σ)) *
          maxAgentPair (fun i j ↦ normCQt T (fun x s ↦ Real.exp (σ * s) * fieldDiff f i j x s)) +
        (1 / P.l) *
          maxAgentPair (fun i j ↦ normC0T T (fun s ↦ Real.exp (σ * s) * signalDiff d₁ i j s)) +
        maxAgentPair (fun i j ↦ normC0T T (fun s ↦ Real.exp (σ * s) * signalDiff d₀ i j s)) := rfl

theorem calD_nonneg {N : ℕ} [NeZero N] (P : MASParams N) {σ : ℝ} (hσ : σ < P.lam)
    (f : Fin N → ℝ → ℝ → ℝ) (d₀ d₁ : Fin N → ℝ → ℝ) (t : ℝ) :
    0 ≤ calD P σ f d₀ d₁ t :=
  add_nonneg
    (add_nonneg
      (mul_nonneg (div_nonneg zero_le_two (sub_pos.mpr hσ).le)
        (maxAgent_nonneg fun _ ↦ normCQt_nonneg _ _))
      (maxAgent_nonneg fun _ ↦ normC0T_nonneg _ _))
    (mul_nonneg (div_nonneg zero_le_one P.l_pos.le) (maxAgent_nonneg fun _ ↦ normC0T_nonneg _ _))

theorem calE_nonneg {N : ℕ} [NeZero N] (P : MASParams N) {σ : ℝ} (hσ : σ < P.lam)
    (f : Fin N → ℝ → ℝ → ℝ) (d₀ d₁ : Fin N → ℝ → ℝ) (T : ℝ) :
    0 ≤ calE P σ f d₀ d₁ T :=
  add_nonneg
    (add_nonneg
      (mul_nonneg (div_nonneg zero_le_two (sub_pos.mpr hσ).le)
        (maxAgent_nonneg fun _ ↦ normCQt_nonneg _ _))
      (mul_nonneg (div_nonneg zero_le_one P.l_pos.le) (maxAgent_nonneg fun _ ↦ normC0T_nonneg _ _)))
    (maxAgent_nonneg fun _ ↦ normC0T_nonneg _ _)

theorem tildeCalD_nonneg {N : ℕ} [NeZero N] (P : MASParams N) {σ : ℝ} (hσ : σ < P.lam)
    (f : Fin N → ℝ → ℝ → ℝ) (d₀ d₁ : Fin N → ℝ → ℝ) (t : ℝ) :
    0 ≤ tildeCalD P σ f d₀ d₁ t :=
  add_nonneg
    (add_nonneg
      (mul_nonneg (div_nonneg zero_le_two (sub_pos.mpr hσ).le)
        (maxAgentPair_nonneg fun _ _ ↦ normCQt_nonneg _ _))
      (maxAgentPair_nonneg fun _ _ ↦ normC0T_nonneg _ _))
    (mul_nonneg (div_nonneg zero_le_one P.l_pos.le)
      (maxAgentPair_nonneg fun _ _ ↦ normC0T_nonneg _ _))

theorem tildeCalE_nonneg {N : ℕ} [NeZero N] (P : MASParams N) {σ : ℝ} (hσ : σ < P.lam)
    (f : Fin N → ℝ → ℝ → ℝ) (d₀ d₁ : Fin N → ℝ → ℝ) (T : ℝ) :
    0 ≤ tildeCalE P σ f d₀ d₁ T :=
  add_nonneg
    (add_nonneg
      (mul_nonneg (div_nonneg zero_le_two (sub_pos.mpr hσ).le)
        (maxAgentPair_nonneg fun _ _ ↦ normCQt_nonneg _ _))
      (mul_nonneg (div_nonneg zero_le_one P.l_pos.le)
        (maxAgentPair_nonneg fun _ _ ↦ normC0T_nonneg _ _)))
    (maxAgentPair_nonneg fun _ _ ↦ normC0T_nonneg _ _)

theorem exp_neg_sigma_mul_cancel (σ t a : ℝ) :
    Real.exp (-σ * t) * (Real.exp (σ * t) * a) = a := by
  rw [← mul_assoc, ← Real.exp_add, show -σ * t + σ * t = 0 by ring, Real.exp_zero, one_mul]

theorem normC01_le_of_exp_weighted_le {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1))
    (σ t M : ℝ) (hle : normC01 (fun x ↦ Real.exp (σ * t) * u x) ≤ M) :
    normC01 u ≤ Real.exp (-σ * t) * M := by
  rw [normC01_const_mul hu (Real.exp_pos _).le] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-σ * t)).le
  rwa [exp_neg_sigma_mul_cancel] at hmul

theorem exp_neg_mul_calE_le_calD {N : ℕ} [NeZero N] (P : MASParams N) {σ T : ℝ}
    (hT : 0 ≤ T) (hσ0 : 0 ≤ σ) (hσlam : σ < P.lam)
    {f : Fin N → ℝ → ℝ → ℝ} {d₀ d₁ : Fin N → ℝ → ℝ}
    (hf : ∀ i, ContinuousOn (Function.uncurry (f i)) (qBarTau T))
    (hd₀ : ∀ i, ContinuousOn (d₀ i) (Icc 0 T))
    (hd₁ : ∀ i, ContinuousOn (d₁ i) (Icc 0 T)) :
    Real.exp (-σ * T) * calE P σ f d₀ d₁ T ≤ calD P σ f d₀ d₁ T := by
  rw [calE_def, calD_def]
  have hexp : 0 < Real.exp (-σ * T) := Real.exp_pos _
  have h1 : 0 ≤ 2 / (P.lam - σ) := div_nonneg zero_le_two (sub_pos.mpr hσlam).le
  have h2 : 0 ≤ 1 / P.l := div_nonneg zero_le_one P.l_pos.le
  have hF : Real.exp (-σ * T) *
      maxAgent (fun i ↦ normCQt T (fun x s ↦ Real.exp (σ * s) * f i x s)) ≤
      maxAgent (fun i ↦ normCQt T (f i)) :=
    (le_div_iff₀' hexp).mp <| maxAgent_le fun i ↦ (le_div_iff₀' hexp).mpr <|
      (exp_neg_mul_normCQt_exp_mul_le hT hσ0 (hf i)).trans
        (le_maxAgent (fun j ↦ normCQt T (f j)) i)
  have hD0 : Real.exp (-σ * T) *
      maxAgent (fun i ↦ normC0T T (fun s ↦ Real.exp (σ * s) * d₀ i s)) ≤
      maxAgent (fun i ↦ normC0T T (d₀ i)) :=
    (le_div_iff₀' hexp).mp <| maxAgent_le fun i ↦ (le_div_iff₀' hexp).mpr <|
      (exp_neg_mul_normC0T_exp_mul_le hT hσ0 (hd₀ i)).trans
        (le_maxAgent (fun j ↦ normC0T T (d₀ j)) i)
  have hD1 : Real.exp (-σ * T) *
      maxAgent (fun i ↦ normC0T T (fun s ↦ Real.exp (σ * s) * d₁ i s)) ≤
      maxAgent (fun i ↦ normC0T T (d₁ i)) :=
    (le_div_iff₀' hexp).mp <| maxAgent_le fun i ↦ (le_div_iff₀' hexp).mpr <|
      (exp_neg_mul_normC0T_exp_mul_le hT hσ0 (hd₁ i)).trans
        (le_maxAgent (fun j ↦ normC0T T (d₁ j)) i)
  nlinarith

theorem exp_neg_mul_tildeCalE_le_tildeCalD {N : ℕ} [NeZero N] (P : MASParams N) {σ T : ℝ}
    (hT : 0 ≤ T) (hσ0 : 0 ≤ σ) (hσlam : σ < P.lam)
    {f : Fin N → ℝ → ℝ → ℝ} {d₀ d₁ : Fin N → ℝ → ℝ}
    (hf : ∀ i, ContinuousOn (Function.uncurry (f i)) (qBarTau T))
    (hd₀ : ∀ i, ContinuousOn (d₀ i) (Icc 0 T))
    (hd₁ : ∀ i, ContinuousOn (d₁ i) (Icc 0 T)) :
    Real.exp (-σ * T) * tildeCalE P σ f d₀ d₁ T ≤ tildeCalD P σ f d₀ d₁ T := by
  rw [tildeCalE_def, tildeCalD_def]
  have hexp : 0 < Real.exp (-σ * T) := Real.exp_pos _
  have h1 : 0 ≤ 2 / (P.lam - σ) := div_nonneg zero_le_two (sub_pos.mpr hσlam).le
  have h2 : 0 ≤ 1 / P.l := div_nonneg zero_le_one P.l_pos.le
  have hF : Real.exp (-σ * T) *
      maxAgentPair (fun i j ↦ normCQt T (fun x s ↦ Real.exp (σ * s) * fieldDiff f i j x s)) ≤
      maxAgentPair (fun i j ↦ normCQt T (fieldDiff f i j)) :=
    (le_div_iff₀' hexp).mp <| maxAgentPair_le fun i j ↦ (le_div_iff₀' hexp).mpr <| by
      have hsub : ContinuousOn (Function.uncurry (fieldDiff f i j)) (qBarTau T) := (hf i).sub (hf j)
      exact (exp_neg_mul_normCQt_exp_mul_le hT hσ0 hsub).trans
        (le_maxAgentPair (fun i' j' ↦ normCQt T (fieldDiff f i' j')) i j)
  have hD0 : Real.exp (-σ * T) *
      maxAgentPair (fun i j ↦ normC0T T (fun s ↦ Real.exp (σ * s) * signalDiff d₀ i j s)) ≤
      maxAgentPair (fun i j ↦ normC0T T (signalDiff d₀ i j)) :=
    (le_div_iff₀' hexp).mp <| maxAgentPair_le fun i j ↦ (le_div_iff₀' hexp).mpr <| by
      have hsub : ContinuousOn (signalDiff d₀ i j) (Icc 0 T) := (hd₀ i).sub (hd₀ j)
      exact (exp_neg_mul_normC0T_exp_mul_le hT hσ0 hsub).trans
        (le_maxAgentPair (fun i' j' ↦ normC0T T (signalDiff d₀ i' j')) i j)
  have hD1 : Real.exp (-σ * T) *
      maxAgentPair (fun i j ↦ normC0T T (fun s ↦ Real.exp (σ * s) * signalDiff d₁ i j s)) ≤
      maxAgentPair (fun i j ↦ normC0T T (signalDiff d₁ i j)) :=
    (le_div_iff₀' hexp).mp <| maxAgentPair_le fun i j ↦ (le_div_iff₀' hexp).mpr <| by
      have hsub : ContinuousOn (signalDiff d₁ i j) (Icc 0 T) := (hd₁ i).sub (hd₁ j)
      exact (exp_neg_mul_normC0T_exp_mul_le hT hσ0 hsub).trans
        (le_maxAgentPair (fun i' j' ↦ normC0T T (signalDiff d₁ i' j')) i j)
  nlinarith

/-! ### Section 2: Partial derivatives and classical parabolic fields -/

/-- First spatial partial derivative $u_x(x, t) = \partial_x u(x, t)$. -/
def partialX (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun y ↦ u y t) x

/-- Second spatial partial derivative $u_{xx}(x, t) = \partial_{xx} u(x, t)$. -/
def partialXX (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (deriv (fun y ↦ u y t)) x

/-- First temporal partial derivative $u_t(x, t) = \partial_t u(x, t)$. -/
def partialT (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun s ↦ u x s) t

theorem partialX_def (u : ℝ → ℝ → ℝ) (x t : ℝ) : partialX u x t = deriv (fun y ↦ u y t) x := rfl
theorem partialXX_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialXX u x t = deriv (deriv (fun y ↦ u y t)) x := rfl
theorem partialT_def (u : ℝ → ℝ → ℝ) (x t : ℝ) : partialT u x t = deriv (fun s ↦ u x s) t := rfl

/-- Regularity predicate for classical parabolic PDE solutions on $\overline{Q}_\infty$:
continuous on $\overline{Q}_\infty = [0, 1] \times [0, \infty)$, twice spatially differentiable and
temporally differentiable, with continuous partial derivatives $\partial_x u$, $\partial_{xx} u$,
and $\partial_t u$ on $\overline{Q}_\infty$. -/
structure IsClassicalParabolicField (u : ℝ → ℝ → ℝ) : Prop where
  /-- Joint continuity of $u$ on $\overline{Q}_\infty = [0, 1] \times [0, \infty)$. -/
  continuousOn : ContinuousOn (Function.uncurry u) qBarInfty
  /-- Spatial differentiability of $x \mapsto u(x, t)$. -/
  differentiable_x : ∀ t : ℝ, Differentiable ℝ (fun y ↦ u y t)
  /-- Second-order spatial differentiability of $x \mapsto u(x, t)$. -/
  differentiable_xx : ∀ t : ℝ, Differentiable ℝ (deriv (fun y ↦ u y t))
  /-- Temporal differentiability of $t \mapsto u(x, t)$. -/
  differentiable_t : ∀ x : ℝ, Differentiable ℝ (fun s ↦ u x s)
  /-- Joint continuity of $\partial_x u$ on $\overline{Q}_\infty$. -/
  continuousOn_partialX : ContinuousOn (Function.uncurry (partialX u)) qBarInfty
  /-- Joint continuity of $\partial_{xx} u$ on $\overline{Q}_\infty$. -/
  continuousOn_partialXX : ContinuousOn (Function.uncurry (partialXX u)) qBarInfty
  /-- Joint continuity of $\partial_t u$ on $\overline{Q}_\infty$. -/
  continuousOn_partialT : ContinuousOn (Function.uncurry (partialT u)) qBarInfty

theorem partialX_add {u₁ u₂ : ℝ → ℝ → ℝ} (hu₁ : ∀ t, Differentiable ℝ (fun y ↦ u₁ y t))
    (hu₂ : ∀ t, Differentiable ℝ (fun y ↦ u₂ y t)) (x t : ℝ) :
    partialX (fun y s ↦ u₁ y s + u₂ y s) x t = partialX u₁ x t + partialX u₂ x t :=
  deriv_add (hu₁ t x) (hu₂ t x)

theorem partialX_sub {u₁ u₂ : ℝ → ℝ → ℝ} (hu₁ : ∀ t, Differentiable ℝ (fun y ↦ u₁ y t))
    (hu₂ : ∀ t, Differentiable ℝ (fun y ↦ u₂ y t)) (x t : ℝ) :
    partialX (fun y s ↦ u₁ y s - u₂ y s) x t = partialX u₁ x t - partialX u₂ x t :=
  deriv_sub (hu₁ t x) (hu₂ t x)

theorem partialX_neg (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialX (fun y s ↦ -u y s) x t = -partialX u x t := deriv.neg

theorem partialXX_add {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsClassicalParabolicField u₁) (hu₂ : IsClassicalParabolicField u₂) (x t : ℝ) :
    partialXX (fun y s ↦ u₁ y s + u₂ y s) x t = partialXX u₁ x t + partialXX u₂ x t := by
  have h1 : deriv (fun y ↦ u₁ y t + u₂ y t) =
      fun y ↦ deriv (fun z ↦ u₁ z t) y + deriv (fun z ↦ u₂ z t) y :=
    funext fun y ↦ deriv_add (hu₁.differentiable_x t y) (hu₂.differentiable_x t y)
  dsimp [partialXX]; rw [h1]
  exact deriv_add (hu₁.differentiable_xx t x) (hu₂.differentiable_xx t x)

theorem partialXX_sub {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsClassicalParabolicField u₁) (hu₂ : IsClassicalParabolicField u₂) (x t : ℝ) :
    partialXX (fun y s ↦ u₁ y s - u₂ y s) x t = partialXX u₁ x t - partialXX u₂ x t := by
  have h1 : deriv (fun y ↦ u₁ y t - u₂ y t) =
      fun y ↦ deriv (fun z ↦ u₁ z t) y - deriv (fun z ↦ u₂ z t) y :=
    funext fun y ↦ deriv_sub (hu₁.differentiable_x t y) (hu₂.differentiable_x t y)
  dsimp [partialXX]; rw [h1]
  exact deriv_sub (hu₁.differentiable_xx t x) (hu₂.differentiable_xx t x)

theorem partialXX_neg (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialXX (fun y s ↦ -u y s) x t = -partialXX u x t := by
  have h1 : deriv (fun y ↦ -u y t) = fun y ↦ -deriv (fun z ↦ u z t) y :=
    funext fun _ ↦ deriv.neg
  dsimp [partialXX]; rw [h1]; exact deriv.neg

theorem partialT_add {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsClassicalParabolicField u₁) (hu₂ : IsClassicalParabolicField u₂) (x t : ℝ) :
    partialT (fun y s ↦ u₁ y s + u₂ y s) x t = partialT u₁ x t + partialT u₂ x t :=
  deriv_add (hu₁.differentiable_t x t) (hu₂.differentiable_t x t)

theorem partialT_sub {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsClassicalParabolicField u₁) (hu₂ : IsClassicalParabolicField u₂) (x t : ℝ) :
    partialT (fun y s ↦ u₁ y s - u₂ y s) x t = partialT u₁ x t - partialT u₂ x t :=
  deriv_sub (hu₁.differentiable_t x t) (hu₂.differentiable_t x t)

theorem partialT_neg (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialT (fun y s ↦ -u y s) x t = -partialT u x t := deriv.neg

namespace IsClassicalParabolicField

theorem continuousOn_slice {u : ℝ → ℝ → ℝ} (hu : IsClassicalParabolicField u) {t : ℝ}
    (ht : 0 ≤ t) : ContinuousOn (fun x ↦ u x t) (Icc 0 1) :=
  hu.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, ht⟩

theorem continuousOn_time {u : ℝ → ℝ → ℝ} (hu : IsClassicalParabolicField u) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (T : ℝ) : ContinuousOn (fun t ↦ u x t) (Icc 0 T) :=
  hu.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦ ⟨hx, ht.1⟩

theorem continuousOn_qBarTau {u : ℝ → ℝ → ℝ} (hu : IsClassicalParabolicField u) (T : ℝ) :
    ContinuousOn (Function.uncurry u) (qBarTau T) :=
  hu.continuousOn.mono fun _ hp ↦ ⟨hp.1, hp.2.1⟩

theorem neg {u : ℝ → ℝ → ℝ} (hu : IsClassicalParabolicField u) :
    IsClassicalParabolicField (fun x t ↦ -u x t) where
  continuousOn := hu.continuousOn.neg
  differentiable_x t := (hu.differentiable_x t).neg
  differentiable_xx t := by
    have h1 : deriv (fun y ↦ -u y t) = fun y ↦ -deriv (fun z ↦ u z t) y :=
      funext fun _ ↦ deriv.neg
    rw [h1]; exact (hu.differentiable_xx t).neg
  differentiable_t x := (hu.differentiable_t x).neg
  continuousOn_partialX := by
    have h : Function.uncurry (partialX (fun x t ↦ -u x t)) =
        fun p ↦ -Function.uncurry (partialX u) p := funext fun ⟨x, t⟩ ↦ partialX_neg u x t
    rw [h]; exact hu.continuousOn_partialX.neg
  continuousOn_partialXX := by
    have h : Function.uncurry (partialXX (fun x t ↦ -u x t)) =
        fun p ↦ -Function.uncurry (partialXX u) p := funext fun ⟨x, t⟩ ↦ partialXX_neg u x t
    rw [h]; exact hu.continuousOn_partialXX.neg
  continuousOn_partialT := by
    have h : Function.uncurry (partialT (fun x t ↦ -u x t)) =
        fun p ↦ -Function.uncurry (partialT u) p := funext fun ⟨x, t⟩ ↦ partialT_neg u x t
    rw [h]; exact hu.continuousOn_partialT.neg

theorem add {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsClassicalParabolicField u₁) (hu₂ : IsClassicalParabolicField u₂) :
    IsClassicalParabolicField (fun x t ↦ u₁ x t + u₂ x t) where
  continuousOn := hu₁.continuousOn.add hu₂.continuousOn
  differentiable_x t := (hu₁.differentiable_x t).add (hu₂.differentiable_x t)
  differentiable_xx t := by
    have h1 : deriv (fun y ↦ u₁ y t + u₂ y t) =
        fun y ↦ deriv (fun z ↦ u₁ z t) y + deriv (fun z ↦ u₂ z t) y :=
      funext fun y ↦ deriv_add (hu₁.differentiable_x t y) (hu₂.differentiable_x t y)
    rw [h1]; exact (hu₁.differentiable_xx t).add (hu₂.differentiable_xx t)
  differentiable_t x := (hu₁.differentiable_t x).add (hu₂.differentiable_t x)
  continuousOn_partialX := by
    have h : Function.uncurry (partialX (fun x t ↦ u₁ x t + u₂ x t)) =
        fun p ↦ Function.uncurry (partialX u₁) p + Function.uncurry (partialX u₂) p :=
      funext fun ⟨x, t⟩ ↦ partialX_add hu₁.differentiable_x hu₂.differentiable_x x t
    rw [h]; exact hu₁.continuousOn_partialX.add hu₂.continuousOn_partialX
  continuousOn_partialXX := by
    have h : Function.uncurry (partialXX (fun x t ↦ u₁ x t + u₂ x t)) =
        fun p ↦ Function.uncurry (partialXX u₁) p + Function.uncurry (partialXX u₂) p :=
      funext fun ⟨x, t⟩ ↦ partialXX_add hu₁ hu₂ x t
    rw [h]; exact hu₁.continuousOn_partialXX.add hu₂.continuousOn_partialXX
  continuousOn_partialT := by
    have h : Function.uncurry (partialT (fun x t ↦ u₁ x t + u₂ x t)) =
        fun p ↦ Function.uncurry (partialT u₁) p + Function.uncurry (partialT u₂) p :=
      funext fun ⟨x, t⟩ ↦ partialT_add hu₁ hu₂ x t
    rw [h]; exact hu₁.continuousOn_partialT.add hu₂.continuousOn_partialT

theorem sub {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsClassicalParabolicField u₁) (hu₂ : IsClassicalParabolicField u₂) :
    IsClassicalParabolicField (fun x t ↦ u₁ x t - u₂ x t) where
  continuousOn := hu₁.continuousOn.sub hu₂.continuousOn
  differentiable_x t := (hu₁.differentiable_x t).sub (hu₂.differentiable_x t)
  differentiable_xx t := by
    have h1 : deriv (fun y ↦ u₁ y t - u₂ y t) =
        fun y ↦ deriv (fun z ↦ u₁ z t) y - deriv (fun z ↦ u₂ z t) y :=
      funext fun y ↦ deriv_sub (hu₁.differentiable_x t y) (hu₂.differentiable_x t y)
    rw [h1]; exact (hu₁.differentiable_xx t).sub (hu₂.differentiable_xx t)
  differentiable_t x := (hu₁.differentiable_t x).sub (hu₂.differentiable_t x)
  continuousOn_partialX := by
    have h : Function.uncurry (partialX (fun x t ↦ u₁ x t - u₂ x t)) =
        fun p ↦ Function.uncurry (partialX u₁) p - Function.uncurry (partialX u₂) p :=
      funext fun ⟨x, t⟩ ↦ partialX_sub hu₁.differentiable_x hu₂.differentiable_x x t
    rw [h]; exact hu₁.continuousOn_partialX.sub hu₂.continuousOn_partialX
  continuousOn_partialXX := by
    have h : Function.uncurry (partialXX (fun x t ↦ u₁ x t - u₂ x t)) =
        fun p ↦ Function.uncurry (partialXX u₁) p - Function.uncurry (partialXX u₂) p :=
      funext fun ⟨x, t⟩ ↦ partialXX_sub hu₁ hu₂ x t
    rw [h]; exact hu₁.continuousOn_partialXX.sub hu₂.continuousOn_partialXX
  continuousOn_partialT := by
    have h : Function.uncurry (partialT (fun x t ↦ u₁ x t - u₂ x t)) =
        fun p ↦ Function.uncurry (partialT u₁) p - Function.uncurry (partialT u₂) p :=
      funext fun ⟨x, t⟩ ↦ partialT_sub hu₁ hu₂ x t
    rw [h]; exact hu₁.continuousOn_partialT.sub hu₂.continuousOn_partialT

end IsClassicalParabolicField

/-! ### Section 3: Outputs, distributed control laws, error definitions, and compatibility -/

/-- Left-boundary flux output $y^{(i)}(t) := u_x^{(i)}(0, t)$ of the $i$-th agent
(Equation (1e)). -/
def agentOutputY (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := partialX u 0 t

/-- Right-boundary trace output $z^{(i)}(t) := u^{(i)}(1, t)$ of the $i$-th agent
(Equation (1e)). -/
def agentOutputZ (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := u 1 t

/-- Right-boundary trace output $z^{\mathrm{ref}}(t) := u^{\mathrm{ref}}(1, t)$ of the reference
system (Equation (2e)). -/
def refOutputZ (uRef : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := uRef 1 t

/-- Left-boundary flux output $y_v^{(i)}(t) := v_x^{(i)}(0, t)$ of the $i$-th auxiliary
$v^{(i)}$-system (Equation (3e)). -/
def auxVOutputY (v : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := partialX v 0 t

/-- Ideal left-boundary Dirichlet control input $U_0^{(i)}(t) := r(t) - \hat{q}^{(i)}(0, t)$
without implementation disturbances (Equation (5a)). -/
def idealControlU0 {N : ℕ} (r : ℝ → ℝ) (qHat : Fin N → ℝ → ℝ → ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  r t - qHat i 0 t

/-- Ideal right-boundary Robin synchronization control input
$U_1^{(i)}(t) := k_i (u^{(i-1)}(1, t) - u^{\mathrm{ref}}(1, t))$ without implementation
disturbances (Equations (5b)--(5c)). -/
def idealControlU1 {N : ℕ} [NeZero N] (P : MASParams N)
    (u : Fin N → ℝ → ℝ → ℝ) (uRef : ℝ → ℝ → ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  P.k i * (u (prevAgent i) 1 t - uRef 1 t)

/-- Actual left-boundary Dirichlet control law
$U_0^{(i)}(t) := r(t) - \hat{q}^{(i)}(0, t) + d_0^{(i)}(t)$ with unobservable implementation
disturbance $d_0^{(i)}$ (Equation (6a)). -/
def controlU0 {N : ℕ} (r : ℝ → ℝ) (qHat : Fin N → ℝ → ℝ → ℝ) (d₀ : Fin N → ℝ → ℝ)
    (i : Fin N) (t : ℝ) : ℝ :=
  r t - qHat i 0 t + d₀ i t

/-- Actual right-boundary Robin control law
$U_1^{(i)}(t) := k_i (u^{(i-1)}(1, t) - u^{\mathrm{ref}}(1, t)) + d_1^{(i)}(t)$ with unobservable
implementation disturbance $d_1^{(i)}$ (Equations (6b)--(6c)). -/
def controlU1 {N : ℕ} [NeZero N] (P : MASParams N)
    (u : Fin N → ℝ → ℝ → ℝ) (uRef : ℝ → ℝ → ℝ) (d₁ : Fin N → ℝ → ℝ)
    (i : Fin N) (t : ℝ) : ℝ :=
  P.k i * (u (prevAgent i) 1 t - uRef 1 t) + d₁ i t

theorem agentOutputY_def (u : ℝ → ℝ → ℝ) (t : ℝ) : agentOutputY u t = partialX u 0 t := rfl
theorem agentOutputZ_def (u : ℝ → ℝ → ℝ) (t : ℝ) : agentOutputZ u t = u 1 t := rfl
theorem refOutputZ_def (uRef : ℝ → ℝ → ℝ) (t : ℝ) : refOutputZ uRef t = uRef 1 t := rfl
theorem auxVOutputY_def (v : ℝ → ℝ → ℝ) (t : ℝ) : auxVOutputY v t = partialX v 0 t := rfl
theorem idealControlU0_def {N : ℕ} (r : ℝ → ℝ) (qHat : Fin N → ℝ → ℝ → ℝ) (i : Fin N) (t : ℝ) :
    idealControlU0 r qHat i t = r t - qHat i 0 t := rfl
theorem idealControlU1_def {N : ℕ} [NeZero N] (P : MASParams N)
    (u : Fin N → ℝ → ℝ → ℝ) (uRef : ℝ → ℝ → ℝ) (i : Fin N) (t : ℝ) :
    idealControlU1 P u uRef i t = P.k i * (u (prevAgent i) 1 t - uRef 1 t) := rfl
theorem controlU0_def {N : ℕ} (r : ℝ → ℝ) (qHat : Fin N → ℝ → ℝ → ℝ) (d₀ : Fin N → ℝ → ℝ)
    (i : Fin N) (t : ℝ) : controlU0 r qHat d₀ i t = r t - qHat i 0 t + d₀ i t := rfl
theorem controlU1_def {N : ℕ} [NeZero N] (P : MASParams N)
    (u : Fin N → ℝ → ℝ → ℝ) (uRef : ℝ → ℝ → ℝ) (d₁ : Fin N → ℝ → ℝ)
    (i : Fin N) (t : ℝ) :
    controlU1 P u uRef d₁ i t = P.k i * (u (prevAgent i) 1 t - uRef 1 t) + d₁ i t := rfl

/-- Tracking error $\widetilde{u}^{(i)}(x, t) := u^{(i)}(x, t) - u^{\mathrm{ref}}(x, t)$
(Equation (7)). -/
def trackingError {N : ℕ} (u : Fin N → ℝ → ℝ → ℝ) (uRef : ℝ → ℝ → ℝ)
    (i : Fin N) (x t : ℝ) : ℝ := u i x t - uRef x t

/-- Initial tracking error $\widetilde{u}_0^{(i)}(x) := u_0^{(i)}(x) - u_0^{\mathrm{ref}}(x)$
(Equation (8d)). -/
def trackingErrorInit {N : ℕ} (u₀ : Fin N → ℝ → ℝ) (uRef₀ : ℝ → ℝ)
    (i : Fin N) (x : ℝ) : ℝ := u₀ i x - uRef₀ x

/-- Pairwise synchronization error $\widetilde{u}^{(i,j)}(x, t) := u^{(i)}(x, t) - u^{(j)}(x, t)$
between agents $i$ and $j$. -/
def syncError {N : ℕ} (u : Fin N → ℝ → ℝ → ℝ) (i j : Fin N) (x t : ℝ) : ℝ := u i x t - u j x t

/-- Initial synchronization error $\widetilde{u}_0^{(i,j)}(x) := u_0^{(i)}(x) - u_0^{(j)}(x)$. -/
def syncErrorInit {N : ℕ} (u₀ : Fin N → ℝ → ℝ) (i j : Fin N) (x : ℝ) : ℝ := u₀ i x - u₀ j x

/-- Decoupled state $w^{(i)}(x, t) := u^{(i)}(x, t) - v^{(i)}(x, t)$ (Equation (17)). -/
def decoupledW {N : ℕ} (u v : Fin N → ℝ → ℝ → ℝ) (i : Fin N) (x t : ℝ) : ℝ := u i x t - v i x t

/-- Initial decoupled state $w_0^{(i)}(x) := u_0^{(i)}(x) - v_0^{(i)}(x)$ (Equation (18d)). -/
def decoupledWInit {N : ℕ} (u₀ v₀ : Fin N → ℝ → ℝ) (i : Fin N) (x : ℝ) : ℝ := u₀ i x - v₀ i x

/-- Observer estimation error field
$\widetilde{q}^{(i)}(x, t) := u^{(i)}(x, t) - v^{(i)}(x, t) - \hat{q}^{(i)}(x, t)$
(Equation (20)). -/
def observerErrorField {N : ℕ} (u v qHat : Fin N → ℝ → ℝ → ℝ)
    (i : Fin N) (x t : ℝ) : ℝ := u i x t - v i x t - qHat i x t

/-- Initial observer estimation error
$\widetilde{q}_0^{(i)}(x) := u_0^{(i)}(x) - v_0^{(i)}(x) - \hat{q}_0^{(i)}(x)$. -/
def observerErrorInit {N : ℕ} (u₀ v₀ qHat₀ : Fin N → ℝ → ℝ)
    (i : Fin N) (x : ℝ) : ℝ := u₀ i x - v₀ i x - qHat₀ i x

theorem trackingError_def {N : ℕ} (u : Fin N → ℝ → ℝ → ℝ) (uRef : ℝ → ℝ → ℝ)
    (i : Fin N) (x t : ℝ) : trackingError u uRef i x t = u i x t - uRef x t := rfl
theorem trackingErrorInit_def {N : ℕ} (u₀ : Fin N → ℝ → ℝ) (uRef₀ : ℝ → ℝ)
    (i : Fin N) (x : ℝ) : trackingErrorInit u₀ uRef₀ i x = u₀ i x - uRef₀ x := rfl
theorem syncError_def {N : ℕ} (u : Fin N → ℝ → ℝ → ℝ) (i j : Fin N) (x t : ℝ) :
    syncError u i j x t = u i x t - u j x t := rfl
theorem syncErrorInit_def {N : ℕ} (u₀ : Fin N → ℝ → ℝ) (i j : Fin N) (x : ℝ) :
    syncErrorInit u₀ i j x = u₀ i x - u₀ j x := rfl
theorem decoupledW_def {N : ℕ} (u v : Fin N → ℝ → ℝ → ℝ) (i : Fin N) (x t : ℝ) :
    decoupledW u v i x t = u i x t - v i x t := rfl
theorem decoupledWInit_def {N : ℕ} (u₀ v₀ : Fin N → ℝ → ℝ) (i : Fin N) (x : ℝ) :
    decoupledWInit u₀ v₀ i x = u₀ i x - v₀ i x := rfl
theorem observerErrorField_def {N : ℕ} (u v qHat : Fin N → ℝ → ℝ → ℝ)
    (i : Fin N) (x t : ℝ) : observerErrorField u v qHat i x t = u i x t - v i x t - qHat i x t :=
  rfl
theorem observerErrorInit_def {N : ℕ} (u₀ v₀ qHat₀ : Fin N → ℝ → ℝ)
    (i : Fin N) (x : ℝ) : observerErrorInit u₀ v₀ qHat₀ i x = u₀ i x - v₀ i x - qHat₀ i x := rfl

theorem syncError_eq_trackingError_sub {N : ℕ} (u : Fin N → ℝ → ℝ → ℝ) (uRef : ℝ → ℝ → ℝ)
    (i j : Fin N) (x t : ℝ) :
    syncError u i j x t = trackingError u uRef i x t - trackingError u uRef j x t := by
  rw [syncError_def, trackingError_def, trackingError_def]; ring

theorem syncErrorInit_eq_trackingErrorInit_sub {N : ℕ} (u₀ : Fin N → ℝ → ℝ) (uRef₀ : ℝ → ℝ)
    (i j : Fin N) (x : ℝ) :
    syncErrorInit u₀ i j x =
      trackingErrorInit u₀ uRef₀ i x - trackingErrorInit u₀ uRef₀ j x := by
  rw [syncErrorInit_def, trackingErrorInit_def, trackingErrorInit_def]; ring

theorem qHat_eq_decoupledW_sub_observerErrorField {N : ℕ} (u v qHat : Fin N → ℝ → ℝ → ℝ)
    (i : Fin N) (x t : ℝ) :
    qHat i x t = decoupledW u v i x t - observerErrorField u v qHat i x t := by
  rw [decoupledW_def, observerErrorField_def]; ring

/-- Compatibility conditions at $t = 0$ for classical solutions of the closed-loop system
(Equations (11a)--(11d)). -/
structure SatisfiesCompatibilityConditions {N : ℕ} [NeZero N] (P : MASParams N)
    (u₀ v₀ qHat₀ : Fin N → ℝ → ℝ) (uRef₀ : ℝ → ℝ)
    (q d₀ d₁ : Fin N → ℝ → ℝ) (r : ℝ → ℝ) : Prop where
  /-- Left compatibility condition $\widetilde{u}_0^{(i)}(0) = q^{(i)}(0) + d_0^{(i)}(0) -
  \hat{q}_0^{(i)}(0)$ (Equation (11a)). -/
  cc_tracking_left : ∀ i : Fin N,
    trackingErrorInit u₀ uRef₀ i 0 = q i 0 + d₀ i 0 - qHat₀ i 0
  /-- Right compatibility condition $(\widetilde{u}_0^{(i)})_x(1) = -l \widetilde{u}_0^{(i)}(1) +
  k_i \widetilde{u}_0^{(i-1)}(1) + d_1^{(i)}(0)$ (Equation (11b)). -/
  cc_tracking_right : ∀ i : Fin N,
    deriv (trackingErrorInit u₀ uRef₀ i) 1 =
      -P.l * trackingErrorInit u₀ uRef₀ i 1 +
        P.k i * trackingErrorInit u₀ uRef₀ (prevAgent i) 1 + d₁ i 0
  /-- Left reference compatibility condition $u_0^{\mathrm{ref}}(0) = r(0)$ (Equation (11c)). -/
  cc_ref_left : uRef₀ 0 = r 0
  /-- Right reference compatibility condition $(u_0^{\mathrm{ref}})_x(1) = -l u_0^{\mathrm{ref}}(1)$
  (Equation (11c)). -/
  cc_ref_right : deriv uRef₀ 1 = -P.l * uRef₀ 1
  /-- Left auxiliary compatibility condition $v_0^{(i)}(0) = r(0) - \hat{q}_0^{(i)}(0) +
  d_0^{(i)}(0)$ (Equation (11d)). -/
  cc_aux_left : ∀ i : Fin N, v₀ i 0 = r 0 - qHat₀ i 0 + d₀ i 0
  /-- Right auxiliary compatibility condition $(v_0^{(i)})_x(1) = -l v_0^{(i)}(1) +
  k_i (u_0^{(i-1)}(1) - u_0^{\mathrm{ref}}(1)) + d_1^{(i)}(0)$ (Equation (11d)). -/
  cc_aux_right : ∀ i : Fin N,
    deriv (v₀ i) 1 =
      -P.l * v₀ i 1 + P.k i * (u₀ (prevAgent i) 1 - uRef₀ 1) + d₁ i 0

end Papers.arxiv_2605_19992

end
