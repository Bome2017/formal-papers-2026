module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oluwatosin Babasola, Olayemi Adeyemi,
   Ron Buckmire, Daozhou Gao, Maila Hallare, Olaniyi Iyiola, Deanna Needell, Chad M. Topaz,
   Andrés R. Vindas-Meléndez, "A Discrete-Time Model of the Academic Pipeline in Mathematical
   Sciences with Constrained Hiring in the United States", arXiv:2602.12188 (v1),
   https://arxiv.org/abs/2602.12188v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Dynamics.Nonautonomous.Compartmental.Saturation

/-!
# Discrete-Time Academic Pipeline Model: States, Parameters, and Unconstrained Dynamics

This module formalizes the four-stage state space, transition parameter structures,
capacity-constrained transition responses, unconstrained discrete-time stock–flow recurrence, and
baseline parameter calibration for the mathematical sciences academic pipeline model of Babasola et
al. (`arXiv:2602.12188v1`).

1. **Four-stage state space and feasible orthant**: `Papers.arxiv_2602_12188.PipelineState`
   records the annual stocks $(U_t, G_t, P_t, F_t)$ of undergraduate students, graduate students,
   postdoctoral researchers, and faculty members, equipped with total stock
   `PipelineState.totalStock` and the nonnegative feasible region
   `Papers.arxiv_2602_12188.feasibleRegion`.
2. **Stage transition parameters and capacity-constrained responses**:
   `Papers.arxiv_2602_12188.PipelineRates` packages the fixed annual completion, attrition, and
   graduate placement probabilities, while `Papers.arxiv_2602_12188.CapacityScales` packages the
   graduate and faculty capacity scales and defines the Beverton–Holt postdoctoral-to-faculty
   transition intensity `CapacityScales.pPF` and the piecewise-linear undergraduate-to-graduate
   transition probability `CapacityScales.pUG`.
3. **Unconstrained stock–flow dynamics**: `Papers.arxiv_2602_12188.unconstrainedStep` and
   `Papers.arxiv_2602_12188.unconstrainedTrajectory` formalize the four-compartment recurrence in
   the unconstrained hiring regime, together with the one-step stock–flow accounting identity
   `Papers.arxiv_2602_12188.totalStock_unconstrainedStep_sub`.
4. **Empirical baseline calibration**: `Papers.arxiv_2602_12188.baselineRates`,
   `Papers.arxiv_2602_12188.baselineCapacity`, and
   `Papers.arxiv_2602_12188.defaultBaselineCapacity` record the calibrated national baseline
   parameter values.

## Main declarations

- `Papers.arxiv_2602_12188.PipelineState`, `Papers.arxiv_2602_12188.PipelineState.totalStock`,
  `Papers.arxiv_2602_12188.feasibleRegion`: four-stage stock vector and nonnegative feasible
  region $\Omega$.
- `Papers.arxiv_2602_12188.PipelineRates`, `Papers.arxiv_2602_12188.CapacityScales`,
  `Papers.arxiv_2602_12188.CapacityScales.pPF`,
  `Papers.arxiv_2602_12188.CapacityScales.pUG`: transition probability parameters and
  capacity-inhibited progression responses.
- `Papers.arxiv_2602_12188.unconstrainedStep`,
  `Papers.arxiv_2602_12188.unconstrainedTrajectory`,
  `Papers.arxiv_2602_12188.totalStock_unconstrainedStep_sub`: unconstrained four-stage recurrence
  and one-step stock–flow conservation identity.
- `Papers.arxiv_2602_12188.baselineRates`, `Papers.arxiv_2602_12188.baselineCapacity`,
  `Papers.arxiv_2602_12188.defaultBaselineCapacity`: baseline empirical parameter calibration.

## Source correspondence

Corresponds to `arXiv:2602.12188v1` (`main.tex`):
- `\label{sec2}` (Method — state vectors, feasible region $\Omega$, and capacity-inhibited
  progression responses): `PipelineState`, `PipelineState.totalStock`, `feasibleRegion`,
  `PipelineRates`, `CapacityScales`, `CapacityScales.pPF`, `CapacityScales.pUG`.
- `\label{model}` (Unconstrained four-stage stock–flow recurrence): `unconstrainedStep`,
  `unconstrainedTrajectory`, `totalStock_unconstrainedStep_sub`.
- `\label{tab:baseline-params}` (Baseline model parameters): `baselineRates`, `baselineCapacity`,
  `defaultBaselineCapacity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_12188

open PaperLib

/-! ### Four-Stage State Space and Feasible Region -/

/-- Four-stage population stock vector $(U, G, P, F) \in \mathbb{R}^4$ representing active
undergraduate students, graduate students, postdoctoral researchers, and faculty members. -/
@[ext]
structure PipelineState where
  /-- Active undergraduate student stock $U$. -/
  undergrad : ℝ
  /-- Active graduate student stock $G$. -/
  grad : ℝ
  /-- Active postdoctoral researcher stock $P$. -/
  postdoc : ℝ
  /-- Active faculty workforce stock $F$. -/
  faculty : ℝ

namespace PipelineState

/-- Total active academic population stock $U + G + P + F$ across all four pipeline stages. -/
def totalStock (s : PipelineState) : ℝ :=
  s.undergrad + s.grad + s.postdoc + s.faculty

/-- Unfolding equation for `PipelineState.totalStock`. -/
theorem totalStock_def (s : PipelineState) :
    s.totalStock = s.undergrad + s.grad + s.postdoc + s.faculty := rfl

end PipelineState

/-- The nonnegative feasible region
$\Omega = \{(U, G, P, F) \in \mathbb{R}^4 : U \ge 0,\; G \ge 0,\; P \ge 0,\; F \ge 0\}$ of
`PipelineState`. -/
def feasibleRegion : Set PipelineState :=
  {s | 0 ≤ s.undergrad ∧ 0 ≤ s.grad ∧ 0 ≤ s.postdoc ∧ 0 ≤ s.faculty}

/-- Unfolding equation for `feasibleRegion`. -/
theorem feasibleRegion_def :
    feasibleRegion = {s | 0 ≤ s.undergrad ∧ 0 ≤ s.grad ∧ 0 ≤ s.postdoc ∧ 0 ≤ s.faculty} := rfl

/-- Coordinatewise membership characterization for `feasibleRegion`. -/
@[simp, grind =]
theorem mem_feasibleRegion_iff {s : PipelineState} :
    s ∈ feasibleRegion ↔ 0 ≤ s.undergrad ∧ 0 ≤ s.grad ∧ 0 ≤ s.postdoc ∧ 0 ≤ s.faculty :=
  Iff.rfl

/-! ### Pipeline Probability Parameters and Capacity Scales -/

/-- Fixed annual degree-completion, attrition, and graduate-placement probability parameters of the
four-stage academic pipeline, together with their standing probability bounds. -/
@[ext]
structure PipelineRates where
  /-- Annual undergraduate degree completion probability $g^U$. -/
  gU : ℝ
  /-- Annual undergraduate exit probability without completion $a^U$. -/
  aU : ℝ
  /-- Annual graduate degree completion probability $g^G$. -/
  gG : ℝ
  /-- Annual graduate exit probability without completion $a^G$. -/
  aG : ℝ
  /-- Fraction of graduate completers entering postdoctoral appointments $p^{GP}$. -/
  pGP : ℝ
  /-- Fraction of graduate completers transitioning directly to faculty positions $p^{GF}$. -/
  pGF : ℝ
  /-- Annual postdoctoral exit probability $a^P$. -/
  aP : ℝ
  /-- Annual faculty exit probability $a^F$. -/
  aF : ℝ
  /-- Nonnegativity of undergraduate completion probability $g^U \ge 0$. -/
  gU_nonneg : 0 ≤ gU
  /-- Upper probability bound $g^U \le 1$. -/
  gU_le_one : gU ≤ 1
  /-- Nonnegativity of undergraduate exit probability $a^U \ge 0$. -/
  aU_nonneg : 0 ≤ aU
  /-- Upper probability bound $a^U \le 1$. -/
  aU_le_one : aU ≤ 1
  /-- Nonnegativity of graduate completion probability $g^G \ge 0$. -/
  gG_nonneg : 0 ≤ gG
  /-- Upper probability bound $g^G \le 1$. -/
  gG_le_one : gG ≤ 1
  /-- Nonnegativity of graduate exit probability $a^G \ge 0$. -/
  aG_nonneg : 0 ≤ aG
  /-- Upper probability bound $a^G \le 1$. -/
  aG_le_one : aG ≤ 1
  /-- Nonnegativity of graduate-to-postdoc placement fraction $p^{GP} \ge 0$. -/
  pGP_nonneg : 0 ≤ pGP
  /-- Nonnegativity of graduate-to-faculty placement fraction $p^{GF} \ge 0$. -/
  pGF_nonneg : 0 ≤ pGF
  /-- Combined academic placement bound $p^{GP} + p^{GF} \le 1$ for graduate completers. -/
  pGP_add_pGF_le_one : pGP + pGF ≤ 1
  /-- Nonnegativity of postdoctoral exit probability $a^P \ge 0$. -/
  aP_nonneg : 0 ≤ aP
  /-- Upper probability bound $a^P \le 1$. -/
  aP_le_one : aP ≤ 1
  /-- Nonnegativity of faculty exit probability $a^F \ge 0$. -/
  aF_nonneg : 0 ≤ aF
  /-- Upper probability bound $a^F \le 1$. -/
  aF_le_one : aF ≤ 1

namespace PipelineRates

/-- The graduate-to-postdoc placement fraction satisfies $p^{GP} \le 1$. -/
theorem pGP_le_one (r : PipelineRates) : r.pGP ≤ 1 :=
  (le_add_of_nonneg_right r.pGF_nonneg).trans r.pGP_add_pGF_le_one

/-- The direct graduate-to-faculty placement fraction satisfies $p^{GF} \le 1$. -/
theorem pGF_le_one (r : PipelineRates) : r.pGF ≤ 1 :=
  (le_add_of_nonneg_left r.pGP_nonneg).trans r.pGP_add_pGF_le_one

end PipelineRates

/-- Capacity scales, maximum transition probabilities, and faculty competition intensity governing
state-dependent progression in the academic pipeline. -/
@[ext]
structure CapacityScales where
  /-- Maximum undergraduate-to-graduate transition probability $p^{UG}_{\max}$. -/
  pUGMax : ℝ
  /-- Graduate program capacity scale $K_G > 0$. -/
  KG : ℝ
  /-- Maximum postdoctoral-to-faculty transition intensity $p^{PF}_{\max}$. -/
  pPFMax : ℝ
  /-- Faculty competition strength $\alpha^F \ge 0$. -/
  αF : ℝ
  /-- Faculty workforce capacity scale $K_F > 0$. -/
  KF : ℝ
  /-- Nonnegativity $0 \le p^{UG}_{\max}$. -/
  pUGMax_nonneg : 0 ≤ pUGMax
  /-- Probability upper bound $p^{UG}_{\max} \le 1$. -/
  pUGMax_le_one : pUGMax ≤ 1
  /-- Positivity of the graduate capacity scale $K_G > 0$. -/
  KG_pos : 0 < KG
  /-- Nonnegativity $0 \le p^{PF}_{\max}$. -/
  pPFMax_nonneg : 0 ≤ pPFMax
  /-- Probability upper bound $p^{PF}_{\max} \le 1$. -/
  pPFMax_le_one : pPFMax ≤ 1
  /-- Nonnegativity of faculty competition intensity $\alpha^F \ge 0$. -/
  αF_nonneg : 0 ≤ αF
  /-- Positivity of the faculty capacity scale $K_F > 0$. -/
  KF_pos : 0 < KF

namespace CapacityScales

/-- State-dependent postdoctoral-to-faculty transition intensity
$p^{PF}(F) = \frac{p^{PF}_{\max}}{1 + \alpha^F F / K_F}$ modeled as a Beverton–Holt rational
saturation response. -/
noncomputable def pPF (c : CapacityScales) (F : ℝ) : ℝ :=
  Dynamics.Compartmental.bevertonHolt c.pPFMax c.αF c.KF F

/-- Unfolding equation for `CapacityScales.pPF` in terms of
`Dynamics.Compartmental.bevertonHolt`. -/
theorem pPF_def (c : CapacityScales) (F : ℝ) :
    c.pPF F = Dynamics.Compartmental.bevertonHolt c.pPFMax c.αF c.KF F := rfl

/-- Explicit rational formula $p^{PF}(F) = p^{PF}_{\max} / (1 + \alpha^F F / K_F)$. -/
theorem pPF_eq (c : CapacityScales) (F : ℝ) :
    c.pPF F = c.pPFMax / (1 + c.αF * F / c.KF) := by
  rw [pPF_def, Dynamics.Compartmental.bevertonHolt_def]

/-- At zero faculty stock $F = 0$, `CapacityScales.pPF` equals $p^{PF}_{\max}$. -/
@[simp, grind =]
theorem pPF_zero (c : CapacityScales) : c.pPF 0 = c.pPFMax := by
  rw [pPF_def, Dynamics.Compartmental.bevertonHolt_zero_state]

/-- For $F \ge 0$, the postdoctoral-to-faculty transition intensity `c.pPF F` is nonnegative. -/
theorem pPF_nonneg (c : CapacityScales) {F : ℝ} (hF : 0 ≤ F) : 0 ≤ c.pPF F :=
  Dynamics.Compartmental.bevertonHolt_nonneg c.pPFMax_nonneg c.αF_nonneg c.KF_pos hF

/-- For $p^{PF}_{\max} > 0$ and $F \ge 0$, `c.pPF F` is strictly positive. -/
theorem pPF_pos (c : CapacityScales) (hp : 0 < c.pPFMax) {F : ℝ} (hF : 0 ≤ F) :
    0 < c.pPF F :=
  Dynamics.Compartmental.bevertonHolt_pos hp c.αF_nonneg c.KF_pos hF

/-- For $F \ge 0$, `c.pPF F` does not exceed $p^{PF}_{\max}$. -/
theorem pPF_le_pPFMax (c : CapacityScales) {F : ℝ} (hF : 0 ≤ F) :
    c.pPF F ≤ c.pPFMax :=
  Dynamics.Compartmental.bevertonHolt_le_max c.pPFMax_nonneg c.αF_nonneg c.KF_pos hF

/-- For $F \ge 0$, `c.pPF F` does not exceed $1$. -/
theorem pPF_le_one (c : CapacityScales) {F : ℝ} (hF : 0 ≤ F) : c.pPF F ≤ 1 :=
  (c.pPF_le_pPFMax hF).trans c.pPFMax_le_one

/-- `c.pPF` is antitone on $[0, \infty)$. -/
theorem pPF_antitoneOn (c : CapacityScales) : AntitoneOn c.pPF (Set.Ici 0) :=
  Dynamics.Compartmental.bevertonHolt_antitoneOn_state c.pPFMax_nonneg c.αF_nonneg c.KF_pos

/-- When $p^{PF}_{\max} > 0$ and $\alpha^F > 0$, `c.pPF` is strictly decreasing on $[0, \infty)$. -/
theorem pPF_strictAntiOn (c : CapacityScales) (hp : 0 < c.pPFMax) (hα : 0 < c.αF) :
    StrictAntiOn c.pPF (Set.Ici 0) :=
  Dynamics.Compartmental.bevertonHolt_strictAntiOn_state hp hα c.KF_pos

/-- When $\alpha^F > 0$, `c.pPF F` tends to $0$ as $F \to +\infty$. -/
theorem tendsto_pPF_atTop (c : CapacityScales) (hα : 0 < c.αF) :
    Filter.Tendsto c.pPF Filter.atTop (nhds 0) :=
  Dynamics.Compartmental.tendsto_bevertonHolt_atTop c.pPFMax hα c.KF_pos

/-- State-dependent undergraduate-to-graduate transition probability
$p^{UG}(G) = p^{UG}_{\max} \max(1 - G / K_G, 0)$ modeled via piecewise-linear capacity
truncation. -/
noncomputable def pUG (c : CapacityScales) (G : ℝ) : ℝ :=
  Dynamics.Compartmental.linearCap c.pUGMax c.KG G

/-- Unfolding equation for `CapacityScales.pUG` in terms of
`Dynamics.Compartmental.linearCap`. -/
theorem pUG_def (c : CapacityScales) (G : ℝ) :
    c.pUG G = Dynamics.Compartmental.linearCap c.pUGMax c.KG G := rfl

/-- Explicit formula $p^{UG}(G) = p^{UG}_{\max} \max(1 - G / K_G, 0)$. -/
theorem pUG_eq (c : CapacityScales) (G : ℝ) :
    c.pUG G = c.pUGMax * max (1 - G / c.KG) 0 := by
  rw [pUG_def, Dynamics.Compartmental.linearCap_def]

/-- At zero graduate stock $G = 0$, `CapacityScales.pUG` equals $p^{UG}_{\max}$. -/
@[simp, grind =]
theorem pUG_zero (c : CapacityScales) : c.pUG 0 = c.pUGMax := by
  rw [pUG_def, Dynamics.Compartmental.linearCap_zero_state]

/-- `c.pUG G` is nonnegative for all $G \in \mathbb{R}$. -/
theorem pUG_nonneg (c : CapacityScales) (G : ℝ) : 0 ≤ c.pUG G :=
  Dynamics.Compartmental.linearCap_nonneg c.pUGMax_nonneg c.KG G

/-- For $G \ge 0$, `c.pUG G` does not exceed $p^{UG}_{\max}$. -/
theorem pUG_le_pUGMax (c : CapacityScales) {G : ℝ} (hG : 0 ≤ G) :
    c.pUG G ≤ c.pUGMax :=
  Dynamics.Compartmental.linearCap_le_max c.pUGMax_nonneg c.KG_pos hG

/-- For $G \ge 0$, `c.pUG G` does not exceed $1$. -/
theorem pUG_le_one (c : CapacityScales) {G : ℝ} (hG : 0 ≤ G) : c.pUG G ≤ 1 :=
  (c.pUG_le_pUGMax hG).trans c.pUGMax_le_one

/-- Below graduate capacity ($G \le K_G$), `c.pUG G` equals $p^{UG}_{\max} (1 - G / K_G)$. -/
theorem pUG_eq_of_le (c : CapacityScales) {G : ℝ} (hG : G ≤ c.KG) :
    c.pUG G = c.pUGMax * (1 - G / c.KG) :=
  Dynamics.Compartmental.linearCap_eq_of_le c.pUGMax c.KG_pos hG

/-- At or above graduate capacity ($K_G \le G$), `c.pUG G` vanishes. -/
theorem pUG_eq_zero_of_ge (c : CapacityScales) {G : ℝ} (hG : c.KG ≤ G) : c.pUG G = 0 :=
  Dynamics.Compartmental.linearCap_eq_zero_of_ge c.pUGMax c.KG_pos hG

/-- `c.pUG` is antitone on $\mathbb{R}$. -/
theorem pUG_antitone (c : CapacityScales) : Antitone c.pUG :=
  Dynamics.Compartmental.linearCap_antitone_state c.pUGMax_nonneg c.KG_pos

end CapacityScales

/-! ### Unconstrained Four-Stage Stock–Flow Recurrence -/

/-- One-step update map for the unconstrained four-stage academic pipeline model with annual
undergraduate entrant inflow `Bt` and state-dependent transition functions `pUG` and `pPF`. -/
def unconstrainedStep (r : PipelineRates) (pUG pPF : ℝ → ℝ) (Bt : ℝ)
    (s : PipelineState) : PipelineState where
  undergrad := (1 - r.gU - r.aU) * s.undergrad + Bt
  grad := (1 - r.gG - r.aG) * s.grad + pUG s.grad * r.gU * s.undergrad
  postdoc := (1 - pPF s.faculty - r.aP) * s.postdoc + r.pGP * r.gG * s.grad
  faculty := (1 - r.aF) * s.faculty + r.pGF * r.gG * s.grad + pPF s.faculty * s.postdoc

/-- Unfolding equation for `unconstrainedStep`. -/
theorem unconstrainedStep_def (r : PipelineRates) (pUG pPF : ℝ → ℝ) (Bt : ℝ)
    (s : PipelineState) :
    unconstrainedStep r pUG pPF Bt s =
      { undergrad := (1 - r.gU - r.aU) * s.undergrad + Bt
        grad := (1 - r.gG - r.aG) * s.grad + pUG s.grad * r.gU * s.undergrad
        postdoc := (1 - pPF s.faculty - r.aP) * s.postdoc + r.pGP * r.gG * s.grad
        faculty := (1 - r.aF) * s.faculty + r.pGF * r.gG * s.grad +
          pPF s.faculty * s.postdoc } := rfl

/-- Undergraduate stock after one `unconstrainedStep` update. -/
@[simp, grind =]
theorem unconstrainedStep_undergrad (r : PipelineRates) (pUG pPF : ℝ → ℝ) (Bt : ℝ)
    (s : PipelineState) :
    (unconstrainedStep r pUG pPF Bt s).undergrad = (1 - r.gU - r.aU) * s.undergrad + Bt := rfl

/-- Graduate stock after one `unconstrainedStep` update. -/
@[simp, grind =]
theorem unconstrainedStep_grad (r : PipelineRates) (pUG pPF : ℝ → ℝ) (Bt : ℝ)
    (s : PipelineState) :
    (unconstrainedStep r pUG pPF Bt s).grad =
      (1 - r.gG - r.aG) * s.grad + pUG s.grad * r.gU * s.undergrad := rfl

/-- Postdoctoral stock after one `unconstrainedStep` update. -/
@[simp, grind =]
theorem unconstrainedStep_postdoc (r : PipelineRates) (pUG pPF : ℝ → ℝ) (Bt : ℝ)
    (s : PipelineState) :
    (unconstrainedStep r pUG pPF Bt s).postdoc =
      (1 - pPF s.faculty - r.aP) * s.postdoc + r.pGP * r.gG * s.grad := rfl

/-- Faculty stock after one `unconstrainedStep` update. -/
@[simp, grind =]
theorem unconstrainedStep_faculty (r : PipelineRates) (pUG pPF : ℝ → ℝ) (Bt : ℝ)
    (s : PipelineState) :
    (unconstrainedStep r pUG pPF Bt s).faculty =
      (1 - r.aF) * s.faculty + r.pGF * r.gG * s.grad + pPF s.faculty * s.postdoc := rfl

/-- Discrete-time trajectory `ℕ → PipelineState` of the unconstrained academic pipeline recurrence
with external undergraduate entrant sequence `B` and initial stock vector `x₀`. -/
def unconstrainedTrajectory (r : PipelineRates) (pUG pPF : ℝ → ℝ) (B : ℕ → ℝ)
    (x₀ : PipelineState) : ℕ → PipelineState
  | 0 => x₀
  | t + 1 => unconstrainedStep r pUG pPF (B t) (unconstrainedTrajectory r pUG pPF B x₀ t)

/-- Recursive defining equation for `unconstrainedTrajectory`. -/
theorem unconstrainedTrajectory_def (r : PipelineRates) (pUG pPF : ℝ → ℝ) (B : ℕ → ℝ)
    (x₀ : PipelineState) :
    unconstrainedTrajectory r pUG pPF B x₀ = fun
      | 0 => x₀
      | t + 1 =>
          unconstrainedStep r pUG pPF (B t) (unconstrainedTrajectory r pUG pPF B x₀ t) := by
  ext (_ | t) <;> rfl

/-- Initial state of `unconstrainedTrajectory` at $t = 0$. -/
@[simp, grind =]
theorem unconstrainedTrajectory_zero (r : PipelineRates) (pUG pPF : ℝ → ℝ) (B : ℕ → ℝ)
    (x₀ : PipelineState) :
    unconstrainedTrajectory r pUG pPF B x₀ 0 = x₀ := rfl

/-- One-step recurrence for `unconstrainedTrajectory` at $t + 1$. -/
@[simp, grind =]
theorem unconstrainedTrajectory_succ (r : PipelineRates) (pUG pPF : ℝ → ℝ) (B : ℕ → ℝ)
    (x₀ : PipelineState) (t : ℕ) :
    unconstrainedTrajectory r pUG pPF B x₀ (t + 1) =
      unconstrainedStep r pUG pPF (B t) (unconstrainedTrajectory r pUG pPF B x₀ t) := rfl

/-- Undergraduate stock recurrence along `unconstrainedTrajectory`. -/
@[grind =]
theorem unconstrainedTrajectory_succ_undergrad (r : PipelineRates) (pUG pPF : ℝ → ℝ)
    (B : ℕ → ℝ) (x₀ : PipelineState) (t : ℕ) :
    (unconstrainedTrajectory r pUG pPF B x₀ (t + 1)).undergrad =
      (1 - r.gU - r.aU) * (unconstrainedTrajectory r pUG pPF B x₀ t).undergrad + B t := rfl

/-- Graduate stock recurrence along `unconstrainedTrajectory`. -/
@[grind =]
theorem unconstrainedTrajectory_succ_grad (r : PipelineRates) (pUG pPF : ℝ → ℝ)
    (B : ℕ → ℝ) (x₀ : PipelineState) (t : ℕ) :
    (unconstrainedTrajectory r pUG pPF B x₀ (t + 1)).grad =
      (1 - r.gG - r.aG) * (unconstrainedTrajectory r pUG pPF B x₀ t).grad +
        pUG (unconstrainedTrajectory r pUG pPF B x₀ t).grad * r.gU *
          (unconstrainedTrajectory r pUG pPF B x₀ t).undergrad := rfl

/-- Postdoctoral stock recurrence along `unconstrainedTrajectory`. -/
@[grind =]
theorem unconstrainedTrajectory_succ_postdoc (r : PipelineRates) (pUG pPF : ℝ → ℝ)
    (B : ℕ → ℝ) (x₀ : PipelineState) (t : ℕ) :
    (unconstrainedTrajectory r pUG pPF B x₀ (t + 1)).postdoc =
      (1 - pPF (unconstrainedTrajectory r pUG pPF B x₀ t).faculty - r.aP) *
        (unconstrainedTrajectory r pUG pPF B x₀ t).postdoc +
        r.pGP * r.gG * (unconstrainedTrajectory r pUG pPF B x₀ t).grad := rfl

/-- Faculty stock recurrence along `unconstrainedTrajectory`. -/
@[grind =]
theorem unconstrainedTrajectory_succ_faculty (r : PipelineRates) (pUG pPF : ℝ → ℝ)
    (B : ℕ → ℝ) (x₀ : PipelineState) (t : ℕ) :
    (unconstrainedTrajectory r pUG pPF B x₀ (t + 1)).faculty =
      (1 - r.aF) * (unconstrainedTrajectory r pUG pPF B x₀ t).faculty +
        r.pGF * r.gG * (unconstrainedTrajectory r pUG pPF B x₀ t).grad +
        pPF (unconstrainedTrajectory r pUG pPF B x₀ t).faculty *
          (unconstrainedTrajectory r pUG pPF B x₀ t).postdoc := rfl

/-- One-step stock–flow conservation identity for `unconstrainedStep`: net change in total academic
stock equals external undergraduate inflow minus attrition and non-continuing degree completions
across all four stages. -/
theorem totalStock_unconstrainedStep_sub (r : PipelineRates) (pUG pPF : ℝ → ℝ) (Bt : ℝ)
    (s : PipelineState) :
    (unconstrainedStep r pUG pPF Bt s).totalStock - s.totalStock =
      Bt - (r.aU * s.undergrad + (1 - pUG s.grad) * r.gU * s.undergrad +
        r.aG * s.grad + (1 - r.pGP - r.pGF) * r.gG * s.grad +
        r.aP * s.postdoc + r.aF * s.faculty) := by
  simp only [PipelineState.totalStock_def, unconstrainedStep_undergrad, unconstrainedStep_grad,
    unconstrainedStep_postdoc, unconstrainedStep_faculty]
  ring

/-! ### Empirical Baseline Parameter Calibration -/

/-- Baseline annual completion, exit, and graduate placement probabilities calibrated to national
higher-education and mathematical sciences workforce statistics: $g^U = 0.14$, $a^U = 0.12$,
$g^G = 0.17$, $a^G = 0.08$, $p^{GP} = 0.45$, $p^{GF} = 0.08$, $a^P = 0.25$, and $a^F = 0.03$. -/
noncomputable def baselineRates : PipelineRates where
  gU := 14 / 100
  aU := 12 / 100
  gG := 17 / 100
  aG := 8 / 100
  pGP := 45 / 100
  pGF := 8 / 100
  aP := 25 / 100
  aF := 3 / 100
  gU_nonneg := by norm_num
  gU_le_one := by norm_num
  aU_nonneg := by norm_num
  aU_le_one := by norm_num
  gG_nonneg := by norm_num
  gG_le_one := by norm_num
  aG_nonneg := by norm_num
  aG_le_one := by norm_num
  pGP_nonneg := by norm_num
  pGF_nonneg := by norm_num
  pGP_add_pGF_le_one := by norm_num
  aP_nonneg := by norm_num
  aP_le_one := by norm_num
  aF_nonneg := by norm_num
  aF_le_one := by norm_num

/-- Baseline undergraduate completion probability `baselineRates.gU = 14 / 100`. -/
@[simp, grind =] theorem baselineRates_gU : baselineRates.gU = 14 / 100 := rfl
/-- Baseline undergraduate exit probability `baselineRates.aU = 12 / 100`. -/
@[simp, grind =] theorem baselineRates_aU : baselineRates.aU = 12 / 100 := rfl
/-- Baseline graduate completion probability `baselineRates.gG = 17 / 100`. -/
@[simp, grind =] theorem baselineRates_gG : baselineRates.gG = 17 / 100 := rfl
/-- Baseline graduate exit probability `baselineRates.aG = 8 / 100`. -/
@[simp, grind =] theorem baselineRates_aG : baselineRates.aG = 8 / 100 := rfl
/-- Baseline graduate-to-postdoc placement fraction `baselineRates.pGP = 45 / 100`. -/
@[simp, grind =] theorem baselineRates_pGP : baselineRates.pGP = 45 / 100 := rfl
/-- Baseline direct graduate-to-faculty placement fraction `baselineRates.pGF = 8 / 100`. -/
@[simp, grind =] theorem baselineRates_pGF : baselineRates.pGF = 8 / 100 := rfl
/-- Baseline postdoctoral exit probability `baselineRates.aP = 25 / 100`. -/
@[simp, grind =] theorem baselineRates_aP : baselineRates.aP = 25 / 100 := rfl
/-- Baseline faculty exit probability `baselineRates.aF = 3 / 100`. -/
@[simp, grind =] theorem baselineRates_aF : baselineRates.aF = 3 / 100 := rfl

/-- Baseline capacity and competition scales ($K_G = 25000$, $p^{PF}_{\max} = 0.18$,
$\alpha^F = 1$, $K_F = 4000$) parameterized by a valid maximum undergraduate-to-graduate
transition probability $p^{UG}_{\max} \in [0, 1]$. -/
noncomputable def baselineCapacity (pUGMax : ℝ) (hp0 : 0 ≤ pUGMax)
    (hp1 : pUGMax ≤ 1) : CapacityScales where
  pUGMax := pUGMax
  KG := 25000
  pPFMax := 18 / 100
  αF := 1
  KF := 4000
  pUGMax_nonneg := hp0
  pUGMax_le_one := hp1
  KG_pos := by norm_num
  pPFMax_nonneg := by norm_num
  pPFMax_le_one := by norm_num
  αF_nonneg := by norm_num
  KF_pos := by norm_num

/-- Maximum undergraduate-to-graduate transition rate of `baselineCapacity`. -/
@[simp, grind =]
theorem baselineCapacity_pUGMax (pUGMax : ℝ) (hp0 : 0 ≤ pUGMax) (hp1 : pUGMax ≤ 1) :
    (baselineCapacity pUGMax hp0 hp1).pUGMax = pUGMax := rfl

/-- Graduate program capacity scale `25000` of `baselineCapacity`. -/
@[simp, grind =]
theorem baselineCapacity_KG (pUGMax : ℝ) (hp0 : 0 ≤ pUGMax) (hp1 : pUGMax ≤ 1) :
    (baselineCapacity pUGMax hp0 hp1).KG = 25000 := rfl

/-- Maximum postdoctoral-to-faculty transition intensity `18 / 100` of `baselineCapacity`. -/
@[simp, grind =]
theorem baselineCapacity_pPFMax (pUGMax : ℝ) (hp0 : 0 ≤ pUGMax) (hp1 : pUGMax ≤ 1) :
    (baselineCapacity pUGMax hp0 hp1).pPFMax = 18 / 100 := rfl

/-- Faculty competition strength `1` of `baselineCapacity`. -/
@[simp, grind =]
theorem baselineCapacity_αF (pUGMax : ℝ) (hp0 : 0 ≤ pUGMax) (hp1 : pUGMax ≤ 1) :
    (baselineCapacity pUGMax hp0 hp1).αF = 1 := rfl

/-- Faculty workforce capacity scale `4000` of `baselineCapacity`. -/
@[simp, grind =]
theorem baselineCapacity_KF (pUGMax : ℝ) (hp0 : 0 ≤ pUGMax) (hp1 : pUGMax ≤ 1) :
    (baselineCapacity pUGMax hp0 hp1).KF = 4000 := rfl

/-- Concrete baseline `CapacityScales` instance instantiating `baselineCapacity` at
$p^{UG}_{\max} = 1 / 5$. -/
noncomputable def defaultBaselineCapacity : CapacityScales :=
  baselineCapacity (1 / 5) (by norm_num) (by norm_num)

/-- Unfolding equation for `defaultBaselineCapacity`. -/
theorem defaultBaselineCapacity_def :
    defaultBaselineCapacity = baselineCapacity (1 / 5) (by norm_num) (by norm_num) := rfl

/-- Maximum undergraduate-to-graduate transition rate `1 / 5` of `defaultBaselineCapacity`. -/
@[simp, grind =]
theorem defaultBaselineCapacity_pUGMax : defaultBaselineCapacity.pUGMax = 1 / 5 := rfl
/-- Graduate program capacity scale `25000` of `defaultBaselineCapacity`. -/
@[simp, grind =] theorem defaultBaselineCapacity_KG : defaultBaselineCapacity.KG = 25000 := rfl
/-- Maximum postdoctoral-to-faculty transition intensity `18 / 100` of `defaultBaselineCapacity`. -/
@[simp, grind =]
theorem defaultBaselineCapacity_pPFMax : defaultBaselineCapacity.pPFMax = 18 / 100 := rfl
/-- Faculty competition strength `1` of `defaultBaselineCapacity`. -/
@[simp, grind =] theorem defaultBaselineCapacity_αF : defaultBaselineCapacity.αF = 1 := rfl
/-- Faculty workforce capacity scale `4000` of `defaultBaselineCapacity`. -/
@[simp, grind =] theorem defaultBaselineCapacity_KF : defaultBaselineCapacity.KF = 4000 := rfl

end Papers.arxiv_2602_12188
