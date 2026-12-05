module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, Anton V. Proskurnikov,
"Solvability of the Output Corridor Control Problem by Pulse-Modulated Feedback",
arXiv:2601.12210 (v2), https://arxiv.org/abs/2601.12210.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2601_12210/README.md.
-/

public import Papers.arxiv_2601_12210.Asymptotics
public import Papers.arxiv_2601_12210.Monotonicity
public import Papers.arxiv_2601_12210.Pkpd

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Solvability of the Output Corridor Control Problem and PKPD Feasibility Analysis

This module formalizes the main theoretical and applied results of `arXiv:2601.12210v2`
(`solvability-arxiv.tex`):
* **Section 4, Theorem 4.1 (`\label{th:solvability}`) and Section 6.2 (Proof of Theorem 4.1)**:
  the design function $\Psi(T) = \frac{z_{\max}(T)}{z_{\max}(T) - z_{\min}(T)}$
  (`\label{eq:design_T}`), its continuity, differentiability, strict decrease on $(0, \infty)$,
  and asymptotic limits $\lim_{T \to \infty} \Psi(T) = 1$ and $\lim_{T \to 0^+} \Psi(T) = +\infty$;
  existence and uniqueness of the design period $T^* > 0$ solving
  $\Psi(T^*) = \frac{y_{\max}^*}{y_{\max}^* - y_{\min}^*}$ for any target output corridor
  $0 < y_{\min}^* < y_{\max}^*$ (where strict decrease of $\Psi$ and uniqueness of $T^*$
  strengthen v2 by resolving Remark 4.2); the design impulse weight
  $\lambda^* = \frac{y_{\max}^*}{z_{\max}(T^*)}$ (`\label{eq:lambda}`); tightness of both corridor
  bounds $y_{\min}(\lambda^*, T^*) = y_{\min}^*$ and $y_{\max}(\lambda^*, T^*) = y_{\max}^*$;
  and closed-loop pulse-modulated feedback realization of the 1-cycle (`oneCycleMap`,
  `fixedPointVec`, `interSampleState`).
* **Section 5.2, PKPD Wiener Model Feasibility Evaluation Procedure (Steps 1–5)**:
  inversion of the clinical train-of-four neuromuscular blockade corridor
  $[y_{\min}^*, y_{\max}^*] = [2, 10]$ through the Hill pharmacodynamic nonlinearity to the
  atracurium serum concentration corridor $[\bar{y}_{\min}^*, \bar{y}_{\max}^*]$; unique calculation
  of patient-specific dosing parameters $(T^*(\alpha, \gamma), \lambda^*(\alpha, \gamma))$; tight
  maintenance of the Wiener PKPD 1-cycle output trajectory within $[2, 10]$; the clinical
  feasibility criterion $T^* \le T_{\max} = 45$ and $\lambda^* \le \lambda_{\max} = 600$; and the
  low-$\gamma$ infeasibility theorem showing that for every pharmacokinetic rate $\alpha > 0$,
  $T^*(\alpha, \gamma) \to +\infty$ as $\gamma \to 0^+$ and thus low Hill slopes $\gamma$ render the
  patient model clinically infeasible regardless of $\alpha$.

## Main declarations

* `Papers.arxiv_2601_12210.CascadeSystem.psiDesign`: the 1-cycle design function
  $\Psi(T) = \frac{z_{\max}(T)}{z_{\max}(T) - z_{\min}(T)}$ (`\label{eq:design_T}`).
* `Papers.arxiv_2601_12210.CascadeSystem.strictAntiOn_psiDesign`,
  `Papers.arxiv_2601_12210.CascadeSystem.tendsto_psiDesign_atTop`,
  `Papers.arxiv_2601_12210.CascadeSystem.tendsto_psiDesign_nhdsWithin_zero`,
  `Papers.arxiv_2601_12210.CascadeSystem.existsUnique_psiDesign_eq`: analytical properties and
  bijectivity of $\Psi : (0, \infty) \to (1, \infty)$ (Section 6.2, resolving Remark 4.2).
* `Papers.arxiv_2601_12210.CascadeSystem.designPeriod`,
  `Papers.arxiv_2601_12210.CascadeSystem.designImpulseWeight`: the unique 1-cycle design period
  $T^*$ (`\label{eq:design_T}`) and impulse weight $\lambda^*$ (`\label{eq:lambda}`) for a target
  corridor $[y_{\min}^*, y_{\max}^*]$.
* `Papers.arxiv_2601_12210.CascadeSystem.yMin_design`,
  `Papers.arxiv_2601_12210.CascadeSystem.yMax_design`,
  `Papers.arxiv_2601_12210.CascadeSystem.yOneCycle_design_mem_Icc`,
  `Papers.arxiv_2601_12210.CascadeSystem.closedLoop_design_solvability`: Theorem 4.1
  (`\label{th:solvability}`).
* `Papers.arxiv_2601_12210.nmbCorridorBarMin`, `Papers.arxiv_2601_12210.nmbCorridorBarMax`,
  `Papers.arxiv_2601_12210.nmbDesignPeriod`, `Papers.arxiv_2601_12210.nmbDesignDose`,
  `Papers.arxiv_2601_12210.IsClinicallyFeasibleNmb`, `Papers.arxiv_2601_12210.nmbWienerOutput`:
  Section 5.2 PKPD feasibility evaluation procedure (Steps 1–5).
* `Papers.arxiv_2601_12210.nmbWienerOutput_design_mem_Icc`,
  `Papers.arxiv_2601_12210.nmbWienerOutput_design_tau1`,
  `Papers.arxiv_2601_12210.nmbWienerOutput_design_tau2`: tight clinical corridor maintenance
  $[2, 10]$ for the Wiener PKPD model.
* `Papers.arxiv_2601_12210.tendsto_nmbDesignPeriod_nhdsWithin_zero`,
  `Papers.arxiv_2601_12210.eventually_not_isClinicallyFeasibleNmb_nhdsWithin_zero`: low-$\gamma$
  clinical infeasibility regardless of $\alpha$ (Section 5.2).

## Source correspondence

* `\label{eq:design_T}`, Section 6.2 ->
  `Papers.arxiv_2601_12210.CascadeSystem.psiDesign`,
  `Papers.arxiv_2601_12210.CascadeSystem.one_lt_psiDesign`,
  `Papers.arxiv_2601_12210.CascadeSystem.continuousOn_psiDesign`,
  `Papers.arxiv_2601_12210.CascadeSystem.hasDerivAt_psiDesign`,
  `Papers.arxiv_2601_12210.CascadeSystem.deriv_psiDesign_neg`,
  `Papers.arxiv_2601_12210.CascadeSystem.strictAntiOn_psiDesign`,
  `Papers.arxiv_2601_12210.CascadeSystem.tendsto_psiDesign_atTop`,
  `Papers.arxiv_2601_12210.CascadeSystem.tendsto_psiDesign_nhdsWithin_zero`,
  `Papers.arxiv_2601_12210.CascadeSystem.existsUnique_psiDesign_eq`,
  `Papers.arxiv_2601_12210.CascadeSystem.image_psiDesign_Ioi`
* Theorem 4.1 (`\label{th:solvability}`, `\label{eq:lambda}`) ->
  `Papers.arxiv_2601_12210.CascadeSystem.existsUnique_designPeriod`,
  `Papers.arxiv_2601_12210.CascadeSystem.designPeriod`,
  `Papers.arxiv_2601_12210.CascadeSystem.designImpulseWeight`,
  `Papers.arxiv_2601_12210.CascadeSystem.yMax_design`,
  `Papers.arxiv_2601_12210.CascadeSystem.yMin_design`,
  `Papers.arxiv_2601_12210.CascadeSystem.yOneCycle_design_mem_Icc`,
  `Papers.arxiv_2601_12210.CascadeSystem.yOneCycle_design_tau1`,
  `Papers.arxiv_2601_12210.CascadeSystem.yOneCycle_design_tau2`,
  `Papers.arxiv_2601_12210.CascadeSystem.closedLoop_design_solvability`
* Section 5.2 PKPD Feasibility Evaluation Procedure (Steps 1–5) ->
  `Papers.arxiv_2601_12210.nmbCorridorBarMin`,
  `Papers.arxiv_2601_12210.nmbCorridorBarMax`,
  `Papers.arxiv_2601_12210.nmbDesignPeriod`,
  `Papers.arxiv_2601_12210.nmbDesignDose`,
  `Papers.arxiv_2601_12210.IsClinicallyFeasibleNmb`,
  `Papers.arxiv_2601_12210.nmbWienerOutput`,
  `Papers.arxiv_2601_12210.nmbWienerOutput_design_mem_Icc`,
  `Papers.arxiv_2601_12210.nmbWienerOutput_design_tau1`,
  `Papers.arxiv_2601_12210.nmbWienerOutput_design_tau2`,
  `Papers.arxiv_2601_12210.tendsto_nmbDesignPeriod_nhdsWithin_zero`,
  `Papers.arxiv_2601_12210.eventually_not_isClinicallyFeasibleNmb_nhdsWithin_zero`
-/

public section

noncomputable section

namespace Papers.arxiv_2601_12210

open Filter Topology

namespace CascadeSystem

variable (sys : CascadeSystem)

/-! ### Section 4 & 6.2: The Design Function $\Psi(T)$ (`\label{eq:design_T}`) -/

/-- The 1-cycle period design function
$$\Psi(T) = \frac{z_{\max}(T)}{z_{\max}(T) - z_{\min}(T)}$$
from equation (9) (`\label{eq:design_T}`, line 212). -/
def psiDesign (T : ℝ) : ℝ :=
  sys.zMax T / (sys.zMax T - sys.zMin T)

theorem psiDesign_def (T : ℝ) :
    sys.psiDesign T = sys.zMax T / (sys.zMax T - sys.zMin T) := by rfl

@[simp, grind =]
theorem psiDesign_apply (T : ℝ) :
    sys.psiDesign T = sys.zMax T / (sys.zMax T - sys.zMin T) := by rfl

/-- For every period $T > 0$, the denominator $z_{\max}(T) - z_{\min}(T)$ of $\Psi(T)$ is strictly
positive. -/
theorem zMax_sub_zMin_pos {T : ℝ} (hT : 0 < T) :
    0 < sys.zMax T - sys.zMin T :=
  sub_pos.mpr (sys.zMin_lt_zMax hT)

/-- For every period $T > 0$, $z_{\max}(T) - z_{\min}(T) \ne 0$. -/
theorem zMax_sub_zMin_ne_zero {T : ℝ} (hT : 0 < T) :
    sys.zMax T - sys.zMin T ≠ 0 :=
  (sys.zMax_sub_zMin_pos hT).ne'

/-- Algebraic identity $\Psi(T) - 1 = \frac{z_{\min}(T)}{z_{\max}(T) - z_{\min}(T)}$ for $T > 0$. -/
theorem psiDesign_sub_one {T : ℝ} (hT : 0 < T) :
    sys.psiDesign T - 1 = sys.zMin T / (sys.zMax T - sys.zMin T) := by
  have hne : sys.zMax T - sys.zMin T ≠ 0 := sys.zMax_sub_zMin_ne_zero hT
  rw [psiDesign_def, div_sub_one hne]
  ring

/-- For every period $T > 0$, $\Psi(T) > 1$. -/
theorem one_lt_psiDesign {T : ℝ} (hT : 0 < T) :
    1 < sys.psiDesign T := by
  rw [← sub_pos, sys.psiDesign_sub_one hT]
  exact div_pos (sys.zMin_pos hT) (sys.zMax_sub_zMin_pos hT)

/-- For every period $T > 0$, $\Psi(T) > 0$. -/
theorem psiDesign_pos {T : ℝ} (hT : 0 < T) :
    0 < sys.psiDesign T :=
  zero_lt_one.trans (sys.one_lt_psiDesign hT)

/-- **Section 6.2 (line 428)**: the design function $\Psi$ is continuous at every $T > 0$. -/
theorem continuousAt_psiDesign {T : ℝ} (hT : 0 < T) :
    ContinuousAt sys.psiDesign T :=
  (sys.continuousAt_zMax hT).div
    ((sys.continuousAt_zMax hT).sub (sys.continuousAt_zMin hT))
    (sys.zMax_sub_zMin_ne_zero hT)

/-- **Section 6.2 (line 428)**: the design function $\Psi$ is continuous on $(0, \infty)$. -/
theorem continuousOn_psiDesign :
    ContinuousOn sys.psiDesign (Set.Ioi 0) :=
  fun _ hT ↦ (sys.continuousAt_psiDesign hT).continuousWithinAt

/-- Derivative of the design function $\Psi(T)$ at $T > 0$:
$$\dot{\Psi}(T) = \frac{\dot{z}_{\min}(T) z_{\max}(T) - \dot{z}_{\max}(T) z_{\min}(T)}
{(z_{\max}(T) - z_{\min}(T))^2}.$$ -/
theorem hasDerivAt_psiDesign {T : ℝ} (hT : 0 < T) :
    HasDerivAt sys.psiDesign
      ((sys.zDerivT (sys.tau1 T) T * sys.zMax T -
          sys.zDerivT (sys.tau2 T) T * sys.zMin T) /
        (sys.zMax T - sys.zMin T) ^ 2) T := by
  have hd := (sys.hasDerivAt_zMax hT).div (sys.hasDerivAt_zMax_sub_zMin hT)
    (sys.zMax_sub_zMin_ne_zero hT)
  exact hd.congr_deriv (by ring)

/-- Explicit formula for $\mathrm{d}\Psi / \mathrm{d}T$ at $T > 0$. -/
theorem deriv_psiDesign {T : ℝ} (hT : 0 < T) :
    deriv sys.psiDesign T =
      (sys.zDerivT (sys.tau1 T) T * sys.zMax T -
          sys.zDerivT (sys.tau2 T) T * sys.zMin T) /
        (sys.zMax T - sys.zMin T) ^ 2 :=
  (sys.hasDerivAt_psiDesign hT).deriv

/-- For every $T > 0$, the design function has strictly negative derivative: $\dot{\Psi}(T) < 0$. -/
theorem deriv_psiDesign_neg {T : ℝ} (hT : 0 < T) :
    deriv sys.psiDesign T < 0 := by
  rw [sys.deriv_psiDesign hT]
  have hnum_eq :
      sys.zDerivT (sys.tau1 T) T * sys.zMax T - sys.zDerivT (sys.tau2 T) T * sys.zMin T =
        sys.zDerivT (sys.tau2 T) T * (sys.zMax T - sys.zMin T) -
          (sys.zDerivT (sys.tau2 T) T - sys.zDerivT (sys.tau1 T) T) * sys.zMax T := by
    ring
  have h1 : sys.zDerivT (sys.tau2 T) T * (sys.zMax T - sys.zMin T) < 0 :=
    mul_neg_of_neg_of_pos (sys.zDerivT_tau2_neg hT) (sys.zMax_sub_zMin_pos hT)
  have h2 : 0 < (sys.zDerivT (sys.tau2 T) T - sys.zDerivT (sys.tau1 T) T) * sys.zMax T :=
    mul_pos (sys.zDerivT_tau2_sub_zDerivT_tau1_pos hT) (sys.zMax_pos hT)
  exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (sys.zMax_sub_zMin_pos hT))

/-- **Section 6.2 (line 429)**: the design function $\Psi$ is strictly decreasing on $(0, \infty)$
because $z_{\max}$ is strictly decreasing and $z_{\max} - z_{\min}$ is strictly increasing
(Proposition 8). -/
theorem strictAntiOn_psiDesign :
    StrictAntiOn sys.psiDesign (Set.Ioi 0) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  calc
    sys.psiDesign T₂ < sys.zMax T₁ / (sys.zMax T₂ - sys.zMin T₂) :=
      div_lt_div_of_pos_right (sys.strictAntiOn_zMax hT₁ hT₂ hlt) (sys.zMax_sub_zMin_pos hT₂)
    _ < sys.psiDesign T₁ :=
      div_lt_div_of_pos_left (sys.zMax_pos hT₁) (sys.zMax_sub_zMin_pos hT₁)
        (sys.strictMonoOn_zMax_sub_zMin hT₁ hT₂ hlt)

/-- **Section 4 & 6.2 (Fig. 1, lines 225, 428)**: as $T \to \infty$, $\Psi(T) \to 1$. -/
theorem tendsto_psiDesign_atTop :
    Tendsto sys.psiDesign atTop (nhds 1) := by
  have hg_pos : 0 < sys.impulseResponse sys.tStar := sys.impulseResponse_pos sys.tStar_pos
  have hsub :
      Tendsto (fun T ↦ sys.zMax T - sys.zMin T) atTop
        (nhds (sys.impulseResponse sys.tStar - 0)) :=
    sys.tendsto_zMax_atTop.sub sys.tendsto_zMin_atTop
  have hdiv :
      Tendsto sys.psiDesign atTop
        (nhds (sys.impulseResponse sys.tStar / (sys.impulseResponse sys.tStar - 0))) :=
    sys.tendsto_zMax_atTop.div hsub (by linarith)
  rwa [sub_zero, div_self hg_pos.ne'] at hdiv

/-- **Section 4 & 6.2 (Fig. 1, lines 225, 428)**: as $T \to 0^+$, $\Psi(T) \to +\infty$. -/
theorem tendsto_psiDesign_nhdsWithin_zero :
    Tendsto sys.psiDesign (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  refine tendsto_atTop_mono' _ ?_ sys.tendsto_zMax_nhdsWithin_zero
  filter_upwards [self_mem_nhdsWithin,
    sys.tendsto_zMax_sub_zMin_nhdsWithin_zero.eventually (ge_mem_nhds zero_lt_one)] with T hT hle
  exact le_div_self (sys.zMax_pos hT).le (sys.zMax_sub_zMin_pos hT) hle

/-- **Section 6.2 (lines 428–429)**: for every target value $r > 1$, the design equation
$\Psi(T) = r$ has a unique solution $T > 0$. -/
theorem existsUnique_psiDesign_eq {r : ℝ} (hr : 1 < r) :
    ∃! T : ℝ, 0 < T ∧ sys.psiDesign T = r := by
  have h1 : ∀ᶠ T in nhdsWithin 0 (Set.Ioi 0), r ≤ sys.psiDesign T ∧ 0 < T :=
    (sys.tendsto_psiDesign_nhdsWithin_zero.eventually (eventually_ge_atTop r)).and
      self_mem_nhdsWithin
  obtain ⟨T₁, hrT₁, hT₁_pos⟩ := h1.exists
  have h2 : ∀ᶠ T in atTop, sys.psiDesign T < r ∧ T₁ ≤ T :=
    (sys.tendsto_psiDesign_atTop.eventually (gt_mem_nhds hr)).and (eventually_ge_atTop T₁)
  obtain ⟨T₂, hrT₂, hT₁₂⟩ := h2.exists
  have hcont : ContinuousOn sys.psiDesign (Set.Icc T₁ T₂) :=
    sys.continuousOn_psiDesign.mono fun T hT ↦ hT₁_pos.trans_le hT.1
  obtain ⟨T, hT_mem, hTr⟩ := intermediate_value_Icc' hT₁₂ hcont ⟨hrT₂.le, hrT₁⟩
  have hT_pos : 0 < T := hT₁_pos.trans_le hT_mem.1
  refine ⟨T, ⟨hT_pos, hTr⟩, fun T' ⟨hT'_pos, hT'r⟩ ↦ ?_⟩
  exact sys.strictAntiOn_psiDesign.injOn hT'_pos hT_pos (hT'r.trans hTr.symm)

/-- **Section 6.2 (line 428)**: the image of $(0, \infty)$ under the design function $\Psi$ is
precisely $(1, \infty)$. -/
theorem image_psiDesign_Ioi :
    sys.psiDesign '' Set.Ioi 0 = Set.Ioi 1 := by
  ext r
  simp only [Set.mem_image, Set.mem_Ioi]
  refine ⟨?_, fun hr ↦ ?_⟩
  · rintro ⟨T, hT, rfl⟩
    exact sys.one_lt_psiDesign hT
  · obtain ⟨T, ⟨hT, hTr⟩, _⟩ := sys.existsUnique_psiDesign_eq hr
    exact ⟨T, hT, hTr⟩

/-! ### Section 4: Theorem 3 (`\label{th:solvability}`) — Output Corridor Design -/

/-- For any target output corridor $0 < y_{\min}^* < y_{\max}^*$, the corridor design ratio
$\frac{y_{\max}^*}{y_{\max}^* - y_{\min}^*}$ is strictly greater than $1$. -/
theorem one_lt_corridor_ratio {yMinStar yMaxStar : ℝ}
    (hmin : 0 < yMinStar) (hlt : yMinStar < yMaxStar) :
    1 < yMaxStar / (yMaxStar - yMinStar) := by
  rw [one_lt_div (sub_pos.mpr hlt)]
  linarith

/-- **Theorem 3 (`\label{th:solvability}`, `\label{eq:design_T}`, lines 210–214)**:
given any output corridor $0 < y_{\min}^* < y_{\max}^*$, the design equation
$$\Psi(T) = \frac{z_{\max}(T)}{z_{\max}(T) - z_{\min}(T)} =
  \frac{y_{\max}^*}{y_{\max}^* - y_{\min}^*}$$
has a unique solution $T^* > 0$. -/
theorem existsUnique_designPeriod {yMinStar yMaxStar : ℝ}
    (hmin : 0 < yMinStar) (hlt : yMinStar < yMaxStar) :
    ∃! T : ℝ, 0 < T ∧ sys.psiDesign T = yMaxStar / (yMaxStar - yMinStar) :=
  sys.existsUnique_psiDesign_eq (one_lt_corridor_ratio hmin hlt)

/-- The unique 1-cycle design period $T^* > 0$ solving equation (9)
$$\Psi(T^*) = \frac{y_{\max}^*}{y_{\max}^* - y_{\min}^*}$$
(`\label{eq:design_T}`, Theorem 3) for a target output corridor $0 < y_{\min}^* < y_{\max}^*$,
guarded to $0$ outside the valid corridor domain. -/
def designPeriod (yMinStar yMaxStar : ℝ) : ℝ :=
  if h : 0 < yMinStar ∧ yMinStar < yMaxStar then
    (sys.existsUnique_designPeriod h.1 h.2).choose
  else 0

theorem designPeriod_def (yMinStar yMaxStar : ℝ) :
    sys.designPeriod yMinStar yMaxStar =
      if h : 0 < yMinStar ∧ yMinStar < yMaxStar then
        (sys.existsUnique_designPeriod h.1 h.2).choose
      else 0 := by rfl

/-- The 1-cycle design impulse weight
$$\lambda^* = \frac{y_{\max}^*}{z_{\max}(T^*)}$$
from equation (10) (`\label{eq:lambda}`, Theorem 3) associated with the target output corridor
$[y_{\min}^*, y_{\max}^*]$. -/
def designImpulseWeight (yMinStar yMaxStar : ℝ) : ℝ :=
  yMaxStar / sys.zMax (sys.designPeriod yMinStar yMaxStar)

theorem designImpulseWeight_def (yMinStar yMaxStar : ℝ) :
    sys.designImpulseWeight yMinStar yMaxStar =
      yMaxStar / sys.zMax (sys.designPeriod yMinStar yMaxStar) := by rfl

@[simp, grind =]
theorem designImpulseWeight_apply (yMinStar yMaxStar : ℝ) :
    sys.designImpulseWeight yMinStar yMaxStar =
      yMaxStar / sys.zMax (sys.designPeriod yMinStar yMaxStar) := by rfl

/-- The 1-cycle fixed point $X^* = \lambda^* (\mathrm{e}^{-T^* A} - I)^{-1} B$ corresponding to the
design parameters $(\lambda^*, T^*)$ of Theorem 3. -/
def designFixedPoint (yMinStar yMaxStar : ℝ) : Fin 3 → ℝ :=
  sys.fixedPointVec (sys.designImpulseWeight yMinStar yMaxStar)
    (sys.designPeriod yMinStar yMaxStar)

theorem designFixedPoint_def (yMinStar yMaxStar : ℝ) :
    sys.designFixedPoint yMinStar yMaxStar =
      sys.fixedPointVec (sys.designImpulseWeight yMinStar yMaxStar)
        (sys.designPeriod yMinStar yMaxStar) := by rfl

@[simp, grind =]
theorem designFixedPoint_apply (yMinStar yMaxStar : ℝ) (i : Fin 3) :
    sys.designFixedPoint yMinStar yMaxStar i =
      sys.designImpulseWeight yMinStar yMaxStar *
        sys.fixedPointUnit (sys.designPeriod yMinStar yMaxStar) i := by
  rw [designFixedPoint_def, fixedPointVec_apply]

/-- **Theorem 3 (`\label{th:solvability}`)**: for $0 < y_{\min}^* < y_{\max}^*$, the design period
$T^*$ is strictly positive. -/
theorem designPeriod_pos {yMinStar yMaxStar : ℝ}
    (hmin : 0 < yMinStar) (hlt : yMinStar < yMaxStar) :
    0 < sys.designPeriod yMinStar yMaxStar := by
  have h : 0 < yMinStar ∧ yMinStar < yMaxStar := ⟨hmin, hlt⟩
  simp only [designPeriod_def, h]
  exact (sys.existsUnique_designPeriod hmin hlt).choose_spec.1.1

/-- **Theorem 3 (`\label{eq:design_T}`)**: for $0 < y_{\min}^* < y_{\max}^*$, $T^*$ satisfies the
design equation $\Psi(T^*) = \frac{y_{\max}^*}{y_{\max}^* - y_{\min}^*}$. -/
theorem psiDesign_designPeriod {yMinStar yMaxStar : ℝ}
    (hmin : 0 < yMinStar) (hlt : yMinStar < yMaxStar) :
    sys.psiDesign (sys.designPeriod yMinStar yMaxStar) =
      yMaxStar / (yMaxStar - yMinStar) := by
  have h : 0 < yMinStar ∧ yMinStar < yMaxStar := ⟨hmin, hlt⟩
  simp only [designPeriod_def, h]
  exact (sys.existsUnique_designPeriod hmin hlt).choose_spec.1.2

/-- **Theorem 3 (uniqueness of $T^*$)**: any $T > 0$ solving
$\Psi(T) = \frac{y_{\max}^*}{y_{\max}^* - y_{\min}^*}$ equals `sys.designPeriod yMinStar yMaxStar`.
-/
theorem eq_designPeriod_of_psiDesign_eq {yMinStar yMaxStar T : ℝ}
    (hmin : 0 < yMinStar) (hlt : yMinStar < yMaxStar)
    (hT : 0 < T) (heq : sys.psiDesign T = yMaxStar / (yMaxStar - yMinStar)) :
    T = sys.designPeriod yMinStar yMaxStar := by
  have h : 0 < yMinStar ∧ yMinStar < yMaxStar := ⟨hmin, hlt⟩
  simp only [designPeriod_def, h]
  exact (sys.existsUnique_designPeriod hmin hlt).choose_spec.2 T ⟨hT, heq⟩

/-- For $0 < y_{\min}^* < y_{\max}^*$ and $T > 0$,
$\Psi(T) = \frac{y_{\max}^*}{y_{\max}^* - y_{\min}^*} \leftrightarrow T = T^*$. -/
theorem psiDesign_eq_iff_eq_designPeriod {yMinStar yMaxStar T : ℝ}
    (hmin : 0 < yMinStar) (hlt : yMinStar < yMaxStar) (hT : 0 < T) :
    sys.psiDesign T = yMaxStar / (yMaxStar - yMinStar) ↔
      T = sys.designPeriod yMinStar yMaxStar :=
  ⟨sys.eq_designPeriod_of_psiDesign_eq hmin hlt hT,
    fun h ↦ h ▸ sys.psiDesign_designPeriod hmin hlt⟩

/-- **Theorem 3 (`\label{eq:lambda}`)**: for $0 < y_{\min}^* < y_{\max}^*$, the design impulse
weight $\lambda^* = \frac{y_{\max}^*}{z_{\max}(T^*)}$ is strictly positive. -/
theorem designImpulseWeight_pos {yMinStar yMaxStar : ℝ}
    (hmin : 0 < yMinStar) (hlt : yMinStar < yMaxStar) :
    0 < sys.designImpulseWeight yMinStar yMaxStar :=
  div_pos (hmin.trans hlt) (sys.zMax_pos (sys.designPeriod_pos hmin hlt))

/-- Cross-ratio identity at the design period $T^*$:
$y_{\max}^* z_{\min}(T^*) = y_{\min}^* z_{\max}(T^*)$. -/
theorem mul_zMin_designPeriod_eq_mul_zMax_designPeriod {yMinStar yMaxStar : ℝ}
    (hmin : 0 < yMinStar) (hlt : yMinStar < yMaxStar) :
    yMaxStar * sys.zMin (sys.designPeriod yMinStar yMaxStar) =
      yMinStar * sys.zMax (sys.designPeriod yMinStar yMaxStar) := by
  have hT : 0 < sys.designPeriod yMinStar yMaxStar := sys.designPeriod_pos hmin hlt
  have hpsi := sys.psiDesign_designPeriod hmin hlt
  rw [psiDesign_def, div_eq_div_iff (sys.zMax_sub_zMin_ne_zero hT) (sub_pos.mpr hlt).ne'] at hpsi
  linarith

/-- Symmetric formula for the design impulse weight:
$\lambda^* = \frac{y_{\max}^*}{z_{\max}(T^*)} = \frac{y_{\min}^*}{z_{\min}(T^*)}$. -/
theorem designImpulseWeight_eq_yMinStar_div_zMin {yMinStar yMaxStar : ℝ}
    (hmin : 0 < yMinStar) (hlt : yMinStar < yMaxStar) :
    sys.designImpulseWeight yMinStar yMaxStar =
      yMinStar / sys.zMin (sys.designPeriod yMinStar yMaxStar) := by
  have hT : 0 < sys.designPeriod yMinStar yMaxStar := sys.designPeriod_pos hmin hlt
  rw [designImpulseWeight_def,
    div_eq_div_iff (sys.zMax_pos hT).ne' (sys.zMin_pos hT).ne']
  exact sys.mul_zMin_designPeriod_eq_mul_zMax_designPeriod hmin hlt

/-- **Theorem 3 (tightness of upper bound, line 220)**:
$y_{\max}(\lambda^*, T^*) = y_{\max}^*$. -/
theorem yMax_design {yMinStar yMaxStar : ℝ}
    (hmin : 0 < yMinStar) (hlt : yMinStar < yMaxStar) :
    sys.yMax (sys.designImpulseWeight yMinStar yMaxStar)
      (sys.designPeriod yMinStar yMaxStar) = yMaxStar := by
  have hT : 0 < sys.designPeriod yMinStar yMaxStar := sys.designPeriod_pos hmin hlt
  rw [yMax_def, designImpulseWeight_def, div_mul_cancel₀ _ (sys.zMax_pos hT).ne']

/-- **Theorem 3 (tightness of lower bound, line 220)**:
$y_{\min}(\lambda^*, T^*) = y_{\min}^*$. -/
theorem yMin_design {yMinStar yMaxStar : ℝ}
    (hmin : 0 < yMinStar) (hlt : yMinStar < yMaxStar) :
    sys.yMin (sys.designImpulseWeight yMinStar yMaxStar)
      (sys.designPeriod yMinStar yMaxStar) = yMinStar := by
  have hT : 0 < sys.designPeriod yMinStar yMaxStar := sys.designPeriod_pos hmin hlt
  rw [yMin_def, sys.designImpulseWeight_eq_yMinStar_div_zMin hmin hlt,
    div_mul_cancel₀ _ (sys.zMin_pos hT).ne']

/-- **Theorem 3 (`\label{eq:corridor}`, line 218)**: for all $\tau \in [0, T^*]$, the 1-cycle output
$y(\tau) = \lambda^* z(\tau, T^*)$ lies in the prescribed output corridor
$[y_{\min}^*, y_{\max}^*]$. -/
theorem yOneCycle_design_mem_Icc {yMinStar yMaxStar τ : ℝ}
    (hmin : 0 < yMinStar) (hlt : yMinStar < yMaxStar)
    (hτ : τ ∈ Set.Icc 0 (sys.designPeriod yMinStar yMaxStar)) :
    sys.yOneCycle (sys.designImpulseWeight yMinStar yMaxStar) τ
      (sys.designPeriod yMinStar yMaxStar) ∈ Set.Icc yMinStar yMaxStar := by
  have hT : 0 < sys.designPeriod yMinStar yMaxStar := sys.designPeriod_pos hmin hlt
  have hlam : 0 < sys.designImpulseWeight yMinStar yMaxStar :=
    sys.designImpulseWeight_pos hmin hlt
  have hbd := sys.yMin_le_yOneCycle_and_le_yMax hlam hT hτ
  rwa [sys.yMin_design hmin hlt, sys.yMax_design hmin hlt] at hbd

/-- **Theorem 3 (attainment of lower corridor bound at $\tau_1(T^*)$)**:
$y(\tau_1(T^*)) = y_{\min}^*$. -/
theorem yOneCycle_design_tau1 {yMinStar yMaxStar : ℝ}
    (hmin : 0 < yMinStar) (hlt : yMinStar < yMaxStar) :
    sys.yOneCycle (sys.designImpulseWeight yMinStar yMaxStar)
      (sys.tau1 (sys.designPeriod yMinStar yMaxStar))
      (sys.designPeriod yMinStar yMaxStar) = yMinStar := by
  rw [yOneCycle_def, ← zMin_def, ← yMin_def, sys.yMin_design hmin hlt]

/-- **Theorem 3 (attainment of upper corridor bound at $\tau_2(T^*)$)**:
$y(\tau_2(T^*)) = y_{\max}^*$. -/
theorem yOneCycle_design_tau2 {yMinStar yMaxStar : ℝ}
    (hmin : 0 < yMinStar) (hlt : yMinStar < yMaxStar) :
    sys.yOneCycle (sys.designImpulseWeight yMinStar yMaxStar)
      (sys.tau2 (sys.designPeriod yMinStar yMaxStar))
      (sys.designPeriod yMinStar yMaxStar) = yMaxStar := by
  rw [yOneCycle_def, ← zMax_def, ← yMax_def, sys.yMax_design hmin hlt]

/-- All coordinates of the 1-cycle design fixed point $X^*$ are strictly positive. -/
theorem designFixedPoint_pos {yMinStar yMaxStar : ℝ}
    (hmin : 0 < yMinStar) (hlt : yMinStar < yMaxStar) (i : Fin 3) :
    0 < sys.designFixedPoint yMinStar yMaxStar i :=
  sys.fixedPointVec_pos (sys.designImpulseWeight_pos hmin hlt)
    (sys.designPeriod_pos hmin hlt) i

/-- At the impulse firing instants ($\tau = 0$ and $\tau = T^*$), the output $C X^* = X_3^*$ of the
design 1-cycle fixed point lies strictly inside the open corridor $(y_{\min}^*, y_{\max}^*)$
(Proposition 2, `\eqref{eq:y_max}`–`\eqref{eq:y_min}`). -/
theorem output_designFixedPoint_mem_Ioo {yMinStar yMaxStar : ℝ}
    (hmin : 0 < yMinStar) (hlt : yMinStar < yMaxStar) :
    sys.output (sys.designFixedPoint yMinStar yMaxStar) ∈ Set.Ioo yMinStar yMaxStar := by
  have hT : 0 < sys.designPeriod yMinStar yMaxStar := sys.designPeriod_pos hmin hlt
  have hlam : 0 < sys.designImpulseWeight yMinStar yMaxStar :=
    sys.designImpulseWeight_pos hmin hlt
  have h1 := sys.yMin_lt_fixedPointVec_two hlam hT
  have h2 := sys.fixedPointVec_two_lt_yMax hlam hT
  rw [sys.yMin_design hmin hlt] at h1
  rw [sys.yMax_design hmin hlt] at h2
  rw [output_apply, designFixedPoint_def]
  exact ⟨h1, h2⟩

/-- For any frequency modulation function $\Phi : \mathbb{R} \to \mathbb{R}$ and amplitude
modulation function $F : \mathbb{R} \to \mathbb{R}$ calibrated at $C X^*$ so that
$\Phi(C X^*) = T^*$ and $F(C X^*) = \lambda^*$, the design fixed point $X^*$ is a fixed point of the
closed-loop 1-cycle Poincaré map $Q$ (`\eqref{eq:1-cycle}`). -/
theorem oneCycleMap_designFixedPoint {yMinStar yMaxStar : ℝ} {Φ F : ℝ → ℝ}
    (hmin : 0 < yMinStar) (hlt : yMinStar < yMaxStar)
    (hΦ : Φ (sys.output (sys.designFixedPoint yMinStar yMaxStar)) =
      sys.designPeriod yMinStar yMaxStar)
    (hF : F (sys.output (sys.designFixedPoint yMinStar yMaxStar)) =
      sys.designImpulseWeight yMinStar yMaxStar) :
    sys.oneCycleMap Φ F (sys.designFixedPoint yMinStar yMaxStar) =
      sys.designFixedPoint yMinStar yMaxStar :=
  (sys.oneCycleMap_eq_self_iff hF hΦ (sys.designPeriod_pos hmin hlt)).mpr rfl

/-- For all $\tau \in [0, T^*]$, the continuous inter-sample state trajectory
$x(\tau) = \mathrm{e}^{\tau A} (X^* + \lambda^* B)$ (`\eqref{eq:1d}`) starting from the design fixed
point $X^*$ has output $y(\tau) = C x(\tau) \in [y_{\min}^*, y_{\max}^*]$. -/
theorem output_interSampleState_designFixedPoint_mem_Icc {yMinStar yMaxStar τ : ℝ}
    (hmin : 0 < yMinStar) (hlt : yMinStar < yMaxStar)
    (hτ : τ ∈ Set.Icc 0 (sys.designPeriod yMinStar yMaxStar)) :
    sys.output
      (sys.interSampleState (sys.designFixedPoint yMinStar yMaxStar)
        (sys.designImpulseWeight yMinStar yMaxStar) τ) ∈
      Set.Icc yMinStar yMaxStar := by
  rw [designFixedPoint_def,
    sys.output_interSampleState_fixedPointVec _ τ (sys.designPeriod_pos hmin hlt)]
  exact sys.yOneCycle_design_mem_Icc hmin hlt hτ

/-- Complete closed-loop pulse-modulated feedback realization of Theorem 3
(`\label{th:solvability}`, lines 102–123, 138–150, 209–222): for any target corridor
$0 < y_{\min}^* < y_{\max}^*$ and any pulse-modulated feedback laws
$\Phi, F : \mathbb{R} \to \mathbb{R}$ calibrated at the positive fixed point
$X^* = \lambda^* (\mathrm{e}^{-T^* A} - I)^{-1} B$ via $\Phi(C X^*) = T^*$ and
$F(C X^*) = \lambda^*$, $X^*$ is a 1-cycle fixed point of $Q$ (`oneCycleMap Φ F XStar = XStar`), its
continuous inter-sample output $C x(\tau)$ stays within $[y_{\min}^*, y_{\max}^*]$ throughout the
period $[0, T^*]$, and it attains the tight lower bound $y_{\min}^*$ at $\tau_1(T^*)$ and the tight
upper bound $y_{\max}^*$ at $\tau_2(T^*)$. -/
theorem closedLoop_design_solvability {yMinStar yMaxStar : ℝ} {Φ F : ℝ → ℝ}
    (hmin : 0 < yMinStar) (hlt : yMinStar < yMaxStar)
    (hΦ : Φ (sys.output (sys.designFixedPoint yMinStar yMaxStar)) =
      sys.designPeriod yMinStar yMaxStar)
    (hF : F (sys.output (sys.designFixedPoint yMinStar yMaxStar)) =
      sys.designImpulseWeight yMinStar yMaxStar) :
    (∀ i : Fin 3, 0 < sys.designFixedPoint yMinStar yMaxStar i) ∧
    sys.output (sys.designFixedPoint yMinStar yMaxStar) ∈ Set.Ioo yMinStar yMaxStar ∧
    sys.oneCycleMap Φ F (sys.designFixedPoint yMinStar yMaxStar) =
      sys.designFixedPoint yMinStar yMaxStar ∧
    (∀ τ ∈ Set.Icc 0 (sys.designPeriod yMinStar yMaxStar),
      sys.output
        (sys.interSampleState (sys.designFixedPoint yMinStar yMaxStar)
          (sys.designImpulseWeight yMinStar yMaxStar) τ) ∈
        Set.Icc yMinStar yMaxStar) ∧
    sys.output
      (sys.interSampleState (sys.designFixedPoint yMinStar yMaxStar)
        (sys.designImpulseWeight yMinStar yMaxStar)
        (sys.tau1 (sys.designPeriod yMinStar yMaxStar))) = yMinStar ∧
    sys.output
      (sys.interSampleState (sys.designFixedPoint yMinStar yMaxStar)
        (sys.designImpulseWeight yMinStar yMaxStar)
        (sys.tau2 (sys.designPeriod yMinStar yMaxStar))) = yMaxStar := by
  have hT : 0 < sys.designPeriod yMinStar yMaxStar := sys.designPeriod_pos hmin hlt
  refine ⟨sys.designFixedPoint_pos hmin hlt,
    sys.output_designFixedPoint_mem_Ioo hmin hlt,
    sys.oneCycleMap_designFixedPoint hmin hlt hΦ hF,
    fun _ hτ ↦ sys.output_interSampleState_designFixedPoint_mem_Icc hmin hlt hτ, ?_, ?_⟩
  · rw [designFixedPoint_def, sys.output_interSampleState_fixedPointVec _ _ hT,
      sys.yOneCycle_design_tau1 hmin hlt]
  · rw [designFixedPoint_def, sys.output_interSampleState_fixedPointVec _ _ hT,
      sys.yOneCycle_design_tau2 hmin hlt]

/-- Existence of bounded pulse-modulated feedback laws $\Phi, F : \mathbb{R} \to \mathbb{R}$
satisfying the positive boundedness condition `\eqref{eq:2a}` ($0 < \Phi_1 \le \Phi(y) \le \Phi_2$,
$0 < F_1 \le F(y) \le F_2$) and the Goodwin oscillator monotonicity condition (line 143, $\Phi$
nondecreasing and $F$ nonincreasing) that realize the tight 1-cycle solution of the output corridor
control problem (`\label{th:solvability}`). -/
theorem exists_bounded_feedback_design_solvability {yMinStar yMaxStar : ℝ}
    (hmin : 0 < yMinStar) (hlt : yMinStar < yMaxStar) :
    ∃ (Φ F : ℝ → ℝ) (Φ₁ Φ₂ F₁ F₂ : ℝ),
      0 < Φ₁ ∧ 0 < F₁ ∧
      Monotone Φ ∧ Antitone F ∧
      (∀ y : ℝ, Φ₁ ≤ Φ y ∧ Φ y ≤ Φ₂) ∧
      (∀ y : ℝ, F₁ ≤ F y ∧ F y ≤ F₂) ∧
      sys.oneCycleMap Φ F (sys.designFixedPoint yMinStar yMaxStar) =
        sys.designFixedPoint yMinStar yMaxStar ∧
      (∀ τ ∈ Set.Icc 0 (sys.designPeriod yMinStar yMaxStar),
        sys.output
          (sys.interSampleState (sys.designFixedPoint yMinStar yMaxStar)
            (sys.designImpulseWeight yMinStar yMaxStar) τ) ∈
          Set.Icc yMinStar yMaxStar) ∧
      sys.output
        (sys.interSampleState (sys.designFixedPoint yMinStar yMaxStar)
          (sys.designImpulseWeight yMinStar yMaxStar)
          (sys.tau1 (sys.designPeriod yMinStar yMaxStar))) = yMinStar ∧
      sys.output
        (sys.interSampleState (sys.designFixedPoint yMinStar yMaxStar)
          (sys.designImpulseWeight yMinStar yMaxStar)
          (sys.tau2 (sys.designPeriod yMinStar yMaxStar))) = yMaxStar := by
  let TStar := sys.designPeriod yMinStar yMaxStar
  let lamStar := sys.designImpulseWeight yMinStar yMaxStar
  have hsol := sys.closedLoop_design_solvability (Φ := fun _ ↦ TStar) (F := fun _ ↦ lamStar)
    hmin hlt rfl rfl
  exact ⟨fun _ ↦ TStar, fun _ ↦ lamStar, TStar, TStar, lamStar, lamStar,
    sys.designPeriod_pos hmin hlt, sys.designImpulseWeight_pos hmin hlt,
    monotone_const, antitone_const, fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ ⟨le_rfl, le_rfl⟩,
    hsol.2.2.1, hsol.2.2.2.1, hsol.2.2.2.2.1, hsol.2.2.2.2.2⟩

end CascadeSystem

/-! ### Section 5.2: PKPD Wiener Model Feasibility Evaluation Procedure (Steps 1–5) -/

/-- **Step 2 (lower serum concentration limit, Section 5.2, line 273)**:
$\bar{y}_{\min}^*(\gamma) = \varphi^{-1}(y_{\max}^*) = \varphi^{-1}(10)$, obtained by inverting the
atracurium Hill function at the upper clinical ToF limit $y_{\max}^* = 10\%$. -/
def nmbCorridorBarMin (γ : ℝ) : ℝ :=
  nmbInvHill γ clinicalYMax

theorem nmbCorridorBarMin_def (γ : ℝ) :
    nmbCorridorBarMin γ = nmbInvHill γ clinicalYMax := by rfl

@[simp, grind =]
theorem nmbCorridorBarMin_apply (γ : ℝ) :
    nmbCorridorBarMin γ = nmbInvHill γ clinicalYMax := by rfl

/-- **Step 2 (upper serum concentration limit, Section 5.2, line 273)**:
$\bar{y}_{\max}^*(\gamma) = \varphi^{-1}(y_{\min}^*) = \varphi^{-1}(2)$, obtained by inverting the
atracurium Hill function at the lower clinical ToF limit $y_{\min}^* = 2\%$. -/
def nmbCorridorBarMax (γ : ℝ) : ℝ :=
  nmbInvHill γ clinicalYMin

theorem nmbCorridorBarMax_def (γ : ℝ) :
    nmbCorridorBarMax γ = nmbInvHill γ clinicalYMin := by rfl

@[simp, grind =]
theorem nmbCorridorBarMax_apply (γ : ℝ) :
    nmbCorridorBarMax γ = nmbInvHill γ clinicalYMin := by rfl

/-- Positivity of the lower inverted atracurium serum concentration bound
$\bar{y}_{\min}^*(\gamma) > 0$. -/
theorem nmbCorridorBarMin_pos (γ : ℝ) :
    0 < nmbCorridorBarMin γ := by
  rw [nmbCorridorBarMin_def, nmbInvHill_def]
  exact invHillFunction_pos nmbC50_pos clinicalYMax_pos clinicalYMax_lt_hundred

/-- Positivity of the upper inverted atracurium serum concentration bound
$\bar{y}_{\max}^*(\gamma) > 0$. -/
theorem nmbCorridorBarMax_pos (γ : ℝ) :
    0 < nmbCorridorBarMax γ := by
  rw [nmbCorridorBarMax_def, nmbInvHill_def]
  exact invHillFunction_pos nmbC50_pos clinicalYMin_pos
    (clinicalYMin_lt_clinicalYMax.trans clinicalYMax_lt_hundred)

/-- For $\gamma > 0$, the inverted serum concentration bounds satisfy
$0 < \bar{y}_{\min}^*(\gamma) < \bar{y}_{\max}^*(\gamma)$ (Step 2). -/
theorem nmbCorridorBarMin_lt_nmbCorridorBarMax {γ : ℝ} (hγ : 0 < γ) :
    nmbCorridorBarMin γ < nmbCorridorBarMax γ := by
  rw [nmbCorridorBarMin_def, nmbCorridorBarMax_def, nmbInvHill_def, nmbInvHill_def]
  exact invHillFunction_lt_invHillFunction nmbC50_pos hγ
    clinicalYMin_pos clinicalYMin_lt_clinicalYMax clinicalYMax_lt_hundred

/-- Evaluating the atracurium Hill function at $\bar{y}_{\min}^*(\gamma)$ recovers the upper
clinical ToF bound $y_{\max}^* = 10\%$ for $\gamma > 0$. -/
theorem nmbHill_nmbCorridorBarMin {γ : ℝ} (hγ : 0 < γ) :
    nmbHill γ (nmbCorridorBarMin γ) = clinicalYMax :=
  nmbHill_nmbInvHill hγ clinicalYMax_pos clinicalYMax_lt_hundred

/-- Evaluating the atracurium Hill function at $\bar{y}_{\max}^*(\gamma)$ recovers the lower
clinical ToF bound $y_{\min}^* = 2\%$ for $\gamma > 0$. -/
theorem nmbHill_nmbCorridorBarMax {γ : ℝ} (hγ : 0 < γ) :
    nmbHill γ (nmbCorridorBarMax γ) = clinicalYMin :=
  nmbHill_nmbInvHill hγ clinicalYMin_pos
    (clinicalYMin_lt_clinicalYMax.trans clinicalYMax_lt_hundred)

/-- **Step 3 (dosing period $T^*(\alpha, \gamma)$, Section 5.2, lines 274–278)**:
the unique inter-bolus dosing period $T^* > 0$ solving the design equation
$$\frac{z_{\max}(T)}{z_{\max}(T) - z_{\min}(T)} =
  \frac{\bar{y}_{\max}^*(\gamma)}{\bar{y}_{\max}^*(\gamma) - \bar{y}_{\min}^*(\gamma)}$$
for the patient-specific atracurium pharmacokinetic model `nmbCascadeSystem α hα`. -/
def nmbDesignPeriod (α : ℝ) (hα : 0 < α) (γ : ℝ) : ℝ :=
  (nmbCascadeSystem α hα).designPeriod (nmbCorridorBarMin γ) (nmbCorridorBarMax γ)

theorem nmbDesignPeriod_def (α : ℝ) (hα : 0 < α) (γ : ℝ) :
    nmbDesignPeriod α hα γ =
      (nmbCascadeSystem α hα).designPeriod (nmbCorridorBarMin γ) (nmbCorridorBarMax γ) := by rfl

@[simp, grind =]
theorem nmbDesignPeriod_apply (α : ℝ) (hα : 0 < α) (γ : ℝ) :
    nmbDesignPeriod α hα γ =
      (nmbCascadeSystem α hα).designPeriod (nmbCorridorBarMin γ) (nmbCorridorBarMax γ) := by rfl

/-- **Step 4 (bolus dose $\lambda^*(\alpha, \gamma)$, Section 5.2, lines 279–282)**:
the patient-specific maintenance bolus dose
$$\lambda^* = \frac{\bar{y}_{\max}^*(\gamma)}{z_{\max}(T^*(\alpha, \gamma))}.$$ -/
def nmbDesignDose (α : ℝ) (hα : 0 < α) (γ : ℝ) : ℝ :=
  (nmbCascadeSystem α hα).designImpulseWeight (nmbCorridorBarMin γ) (nmbCorridorBarMax γ)

theorem nmbDesignDose_def (α : ℝ) (hα : 0 < α) (γ : ℝ) :
    nmbDesignDose α hα γ =
      (nmbCascadeSystem α hα).designImpulseWeight
        (nmbCorridorBarMin γ) (nmbCorridorBarMax γ) := by rfl

@[simp, grind =]
theorem nmbDesignDose_apply (α : ℝ) (hα : 0 < α) (γ : ℝ) :
    nmbDesignDose α hα γ =
      (nmbCascadeSystem α hα).designImpulseWeight
        (nmbCorridorBarMin γ) (nmbCorridorBarMax γ) := by rfl

/-- **Step 5 (clinical feasibility criterion, Section 5.2, line 283 & Fig. 3 caption, line 293)**:
a patient model $(\alpha, \gamma)$ is clinically feasible under sequential bolus dosing if its
required dosing interval $T^*(\alpha, \gamma)$ and bolus dose $\lambda^*(\alpha, \gamma)$ do not
exceed the clinical limits $T_{\max} = 45\;\mathrm{min}$ and
$\lambda_{\max} = 600\;\mu\mathrm{g}/\mathrm{kg}$. -/
def IsClinicallyFeasibleNmb (α : ℝ) (hα : 0 < α) (γ : ℝ) : Prop :=
  nmbDesignPeriod α hα γ ≤ clinicalTMax ∧ nmbDesignDose α hα γ ≤ clinicalLambdaMax

theorem isClinicallyFeasibleNmb_def (α : ℝ) (hα : 0 < α) (γ : ℝ) :
    IsClinicallyFeasibleNmb α hα γ =
      (nmbDesignPeriod α hα γ ≤ clinicalTMax ∧ nmbDesignDose α hα γ ≤ clinicalLambdaMax) := by rfl

@[simp, grind =]
theorem isClinicallyFeasibleNmb_iff (α : ℝ) (hα : 0 < α) (γ : ℝ) :
    IsClinicallyFeasibleNmb α hα γ ↔
      nmbDesignPeriod α hα γ ≤ clinicalTMax ∧ nmbDesignDose α hα γ ≤ clinicalLambdaMax :=
  Iff.rfl

/-- The 1-cycle neuromuscular blockade output trajectory $y(\tau) = \varphi(\bar{y}(\tau))$
($\%$ train-of-four response) of the atracurium Wiener PKPD model under periodic bolus dosing with
dose $\lambda$ and period $T$. -/
def nmbWienerOutput (α : ℝ) (hα : 0 < α) (γ lam τ T : ℝ) : ℝ :=
  nmbHill γ ((nmbCascadeSystem α hα).yOneCycle lam τ T)

theorem nmbWienerOutput_def (α : ℝ) (hα : 0 < α) (γ lam τ T : ℝ) :
    nmbWienerOutput α hα γ lam τ T =
      nmbHill γ ((nmbCascadeSystem α hα).yOneCycle lam τ T) := by rfl

@[simp, grind =]
theorem nmbWienerOutput_apply (α : ℝ) (hα : 0 < α) (γ lam τ T : ℝ) :
    nmbWienerOutput α hα γ lam τ T =
      nmbHill γ ((nmbCascadeSystem α hα).yOneCycle lam τ T) := by rfl

/-- For $\alpha > 0$ and $\gamma > 0$, the Step 3 dosing period $T^*(\alpha, \gamma)$ is strictly
positive. -/
theorem nmbDesignPeriod_pos (α : ℝ) (hα : 0 < α) {γ : ℝ} (hγ : 0 < γ) :
    0 < nmbDesignPeriod α hα γ :=
  (nmbCascadeSystem α hα).designPeriod_pos (nmbCorridorBarMin_pos γ)
    (nmbCorridorBarMin_lt_nmbCorridorBarMax hγ)

/-- For $\alpha > 0$ and $\gamma > 0$, the Step 3 dosing period $T^*(\alpha, \gamma)$ satisfies the
PKPD design equation (Section 5.2, line 276). -/
theorem psiDesign_nmbDesignPeriod (α : ℝ) (hα : 0 < α) {γ : ℝ} (hγ : 0 < γ) :
    (nmbCascadeSystem α hα).psiDesign (nmbDesignPeriod α hα γ) =
      nmbCorridorBarMax γ / (nmbCorridorBarMax γ - nmbCorridorBarMin γ) :=
  (nmbCascadeSystem α hα).psiDesign_designPeriod (nmbCorridorBarMin_pos γ)
    (nmbCorridorBarMin_lt_nmbCorridorBarMax hγ)

/-- Explicit $C_{50}$-independent right-hand side of the Step 3 design equation at the clinical
corridor $[2, 10]$:
$$\Psi(T^*(\alpha, \gamma)) = \left(1 - (9 / 49)^{1 / \gamma}\right)^{-1}.$$ -/
theorem psiDesign_nmbDesignPeriod_eq_closed_form (α : ℝ) (hα : 0 < α) {γ : ℝ} (hγ : 0 < γ) :
    (nmbCascadeSystem α hα).psiDesign (nmbDesignPeriod α hα γ) =
      (1 - (9 / 49 : ℝ) ^ (1 / γ))⁻¹ := by
  rw [psiDesign_nmbDesignPeriod α hα hγ, nmbCorridorBarMax_def, nmbCorridorBarMin_def,
    nmbInvHill_clinical_design_ratio]

/-- For $\alpha > 0$ and $\gamma > 0$, the Step 4 bolus dose $\lambda^*(\alpha, \gamma)$ is strictly
positive. -/
theorem nmbDesignDose_pos (α : ℝ) (hα : 0 < α) {γ : ℝ} (hγ : 0 < γ) :
    0 < nmbDesignDose α hα γ :=
  (nmbCascadeSystem α hα).designImpulseWeight_pos (nmbCorridorBarMin_pos γ)
    (nmbCorridorBarMin_lt_nmbCorridorBarMax hγ)

/-- For $\alpha > 0$ and $\gamma > 0$, the 1-cycle serum concentration trajectory
$\bar{y}(\tau)$ under $(\lambda^*(\alpha, \gamma), T^*(\alpha, \gamma))$ lies in the inverted
concentration corridor $[\bar{y}_{\min}^*(\gamma), \bar{y}_{\max}^*(\gamma)]$ for all
$\tau \in [0, T^*(\alpha, \gamma)]$. -/
theorem nmbSerumConcentration_design_mem_Icc (α : ℝ) (hα : 0 < α) {γ τ : ℝ} (hγ : 0 < γ)
    (hτ : τ ∈ Set.Icc 0 (nmbDesignPeriod α hα γ)) :
    (nmbCascadeSystem α hα).yOneCycle (nmbDesignDose α hα γ) τ (nmbDesignPeriod α hα γ) ∈
      Set.Icc (nmbCorridorBarMin γ) (nmbCorridorBarMax γ) :=
  (nmbCascadeSystem α hα).yOneCycle_design_mem_Icc (nmbCorridorBarMin_pos γ)
    (nmbCorridorBarMin_lt_nmbCorridorBarMax hγ) hτ

/-- **Section 5.2 (Steps 1–4 correctness)**: for any patient parameters $\alpha > 0$ and
$\gamma > 0$, the Wiener PKPD 1-cycle output trajectory $y(\tau) = \varphi(\bar{y}(\tau))$ under the
dosing parameters $(\lambda^*(\alpha, \gamma), T^*(\alpha, \gamma))$ remains within the prescribed
clinical train-of-four corridor $[y_{\min}^*, y_{\max}^*] = [2, 10]$ for all
$\tau \in [0, T^*(\alpha, \gamma)]$. -/
theorem nmbWienerOutput_design_mem_Icc (α : ℝ) (hα : 0 < α) {γ τ : ℝ} (hγ : 0 < γ)
    (hτ : τ ∈ Set.Icc 0 (nmbDesignPeriod α hα γ)) :
    nmbWienerOutput α hα γ (nmbDesignDose α hα γ) τ (nmbDesignPeriod α hα γ) ∈
      Set.Icc clinicalYMin clinicalYMax := by
  have hbar := nmbSerumConcentration_design_mem_Icc α hα hγ hτ
  have hnonneg : 0 ≤
      (nmbCascadeSystem α hα).yOneCycle (nmbDesignDose α hα γ) τ (nmbDesignPeriod α hα γ) :=
    (nmbCorridorBarMin_pos γ).le.trans hbar.1
  exact (mem_Icc_nmbInvHill_clinical_iff hγ hnonneg).mp hbar

/-- **Section 5.2 (tightness of upper clinical ToF bound $y_{\max}^* = 10$ at $\tau_1(T^*)$)**:
at the minimum serum concentration time $\tau_1(T^*(\alpha, \gamma))$, the Wiener PKPD output
attains the upper clinical train-of-four bound $y_{\max}^* = 10\%$. -/
theorem nmbWienerOutput_design_tau1 (α : ℝ) (hα : 0 < α) {γ : ℝ} (hγ : 0 < γ) :
    nmbWienerOutput α hα γ (nmbDesignDose α hα γ)
      ((nmbCascadeSystem α hα).tau1 (nmbDesignPeriod α hα γ))
      (nmbDesignPeriod α hα γ) = clinicalYMax := by
  rw [nmbWienerOutput_def, nmbDesignDose_def, nmbDesignPeriod_def,
    (nmbCascadeSystem α hα).yOneCycle_design_tau1 (nmbCorridorBarMin_pos γ)
      (nmbCorridorBarMin_lt_nmbCorridorBarMax hγ),
    nmbHill_nmbCorridorBarMin hγ]

/-- **Section 5.2 (tightness of lower clinical ToF bound $y_{\min}^* = 2$ at $\tau_2(T^*)$)**:
at the peak serum concentration time $\tau_2(T^*(\alpha, \gamma))$, the Wiener PKPD output attains
the lower clinical train-of-four bound $y_{\min}^* = 2\%$. -/
theorem nmbWienerOutput_design_tau2 (α : ℝ) (hα : 0 < α) {γ : ℝ} (hγ : 0 < γ) :
    nmbWienerOutput α hα γ (nmbDesignDose α hα γ)
      ((nmbCascadeSystem α hα).tau2 (nmbDesignPeriod α hα γ))
      (nmbDesignPeriod α hα γ) = clinicalYMin := by
  rw [nmbWienerOutput_def, nmbDesignDose_def, nmbDesignPeriod_def,
    (nmbCascadeSystem α hα).yOneCycle_design_tau2 (nmbCorridorBarMin_pos γ)
      (nmbCorridorBarMin_lt_nmbCorridorBarMax hγ),
    nmbHill_nmbCorridorBarMax hγ]

/-- **Section 5.2 (Low-$\gamma$ divergence of the required dosing interval, line 288)**:
for every pharmacokinetic parameter $\alpha > 0$, as the Hill slope exponent $\gamma \to 0^+$, the
required inter-bolus dosing period $T^*(\alpha, \gamma)$ diverges to $+\infty$. -/
theorem tendsto_nmbDesignPeriod_nhdsWithin_zero (α : ℝ) (hα : 0 < α) :
    Tendsto (nmbDesignPeriod α hα) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  rw [tendsto_atTop]
  intro M
  let T_M : ℝ := max M 1
  have hTM_pos : 0 < T_M := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hM_le : M ≤ T_M := le_max_left M 1
  have hpsi_gt : 1 < (nmbCascadeSystem α hα).psiDesign T_M :=
    (nmbCascadeSystem α hα).one_lt_psiDesign hTM_pos
  have hlim := tendsto_invHillFunction_design_ratio nmbC50_pos
    clinicalYMin_pos clinicalYMin_lt_clinicalYMax clinicalYMax_lt_hundred
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds hpsi_gt)] with γ hγ hratio_lt
  have hT_pos : 0 < nmbDesignPeriod α hα γ := nmbDesignPeriod_pos α hα hγ
  have hpsi_eq :
      (nmbCascadeSystem α hα).psiDesign (nmbDesignPeriod α hα γ) =
        invHillFunction nmbC50 γ clinicalYMin /
          (invHillFunction nmbC50 γ clinicalYMin - invHillFunction nmbC50 γ clinicalYMax) := by
    rw [psiDesign_nmbDesignPeriod α hα hγ, nmbCorridorBarMax_def, nmbCorridorBarMin_def,
      nmbInvHill_def, nmbInvHill_def]
  rw [← hpsi_eq] at hratio_lt
  have hTM_lt : T_M < nmbDesignPeriod α hα γ := by
    by_contra hle
    exact not_le_of_gt hratio_lt
      ((nmbCascadeSystem α hα).strictAntiOn_psiDesign.antitoneOn hT_pos hTM_pos (not_lt.mp hle))
  exact hM_le.trans hTM_lt.le

/-- **Section 5.2 (Low-$\gamma$ clinical infeasibility theorem, line 288)**:
*"A common property of all the infeasible models is low values of $\gamma$, i.e. the slope of the
Hill function in (14). Apparently, a low value of $\gamma$ makes the model infeasible regardless of
the value of $\alpha$."*
For every pharmacokinetic parameter $\alpha > 0$, all sufficiently small positive Hill exponents
$\gamma > 0$ yield a clinically infeasible model (`¬ IsClinicallyFeasibleNmb α hα γ`). -/
theorem eventually_not_isClinicallyFeasibleNmb_nhdsWithin_zero (α : ℝ) (hα : 0 < α) :
    ∀ᶠ γ in nhdsWithin 0 (Set.Ioi 0), ¬ IsClinicallyFeasibleNmb α hα γ := by
  filter_upwards [(tendsto_nmbDesignPeriod_nhdsWithin_zero α hα).eventually
    (eventually_gt_atTop clinicalTMax)] with γ hγ hfeas
  exact not_le_of_gt hγ hfeas.1

end Papers.arxiv_2601_12210

end
