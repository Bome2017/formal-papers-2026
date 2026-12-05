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

public import Papers.arxiv_2602_12188.Defs
public import Papers.arxiv_2602_12188.StateSpace

import PaperLib.Dynamics.Nonautonomous.Compartmental.Comparison

/-!
# Positivity, Boundedness, and Accumulation Analysis for the Academic Pipeline

This module formalizes the mathematical well-posedness and qualitative stage-accumulation analysis
for the discrete-time four-stage academic pipeline model of Babasola et al. (`arXiv:2602.12188v1`,
Section 2.6):

1. **Positivity and forward invariance of the feasible region**:
   `unconstrainedStep_mem_feasibleRegion` and `unconstrainedTrajectory_mem_feasibleRegion`
   establish that trajectories starting in the
   nonnegative orthant $\Omega$ remain in $\Omega$ for all $t \ge 0$ under nonnegative entrant
   inflow and sub-unit combined stage exit probabilities, together with state-space and
   `CapacityScales` specializations (`unconstrainedTrajectory_mem_feasibleRegion_of_on_Ici`,
   `CapacityScales.unconstrainedTrajectory_mem_feasibleRegion_of_traj`,
   `CapacityScales.unconstrainedTrajectory_mem_feasibleRegion`, and
   `CapacityScales.unconstrainedTrajectory_toEuclidean_mem_nonnegOrthant`).
2. **Trajectory boundedness under bounded inflow and positive exit**:
   `unconstrainedTrajectory_undergrad_le` derives the explicit undergraduate ceiling
   $U_t \le U_0 + B_{\max} / (g^U + a^U)$, while `exists_nonneg_bounds_unconstrainedTrajectory`,
   `isBounded_range_unconstrainedTrajectory`,
   `CapacityScales.isBounded_range_unconstrainedTrajectory`, and
   `CapacityScales.isBounded_range_unconstrainedTrajectory_of_pPFMax` propagate dissipative cascade
   bounds through graduate, postdoctoral, and faculty stocks to prove norm-boundedness of the orbit
   in `EuclideanSpace ℝ (Fin 4)`.
3. **One-step postdoctoral and faculty accumulation conditions**: `postdocIncrement` ($\Delta P_t$)
   and `facultyIncrement` ($\Delta F_t$), together with `postdocIncrement_pos_iff`,
   `facultyIncrement_pos_iff`, their one-step `unconstrainedStep` versions, and their equilibrium
   ($= 0$) and contraction ($< 0$) counterparts, characterize exactly when incoming pipeline supply
   exceeds, balances, or falls below stage outflow.
4. **Empirical baseline well-posedness and boundary sharpness**: `baselineInitialState`,
   `baselineInflow`, and `baseline_joint_wellPosed` verify that the calibrated national baseline
   satisfies all positivity and boundedness hypotheses simultaneously while exhibiting strict
   first-step postdoctoral and faculty growth;
   `not_bddAbove_range_unconstrainedTrajectory_undergrad_of_zero_exit`,
   `unconstrainedStep_postdoc_neg_of_gt_one`, and
   `unconstrainedStep_notMem_feasibleRegion_of_gt_one` witness the necessity of positive stage exit
   and sub-unit combined outflow rates.

## Main declarations

- `Papers.arxiv_2602_12188.unconstrainedStep_mem_feasibleRegion`,
  `Papers.arxiv_2602_12188.unconstrainedTrajectory_mem_feasibleRegion`,
  `Papers.arxiv_2602_12188.unconstrainedTrajectory_mem_feasibleRegion_of_on_Ici`,
  `Papers.arxiv_2602_12188.CapacityScales.unconstrainedTrajectory_mem_feasibleRegion_of_traj`,
  `Papers.arxiv_2602_12188.CapacityScales.unconstrainedTrajectory_mem_feasibleRegion`,
  `Papers.arxiv_2602_12188.CapacityScales.unconstrainedTrajectory_toEuclidean_mem_nonnegOrthant`:
  forward invariance of `feasibleRegion` and `ODE.nonnegOrthant (Fin 4)`.
- `Papers.arxiv_2602_12188.unconstrainedTrajectory_undergrad_le`,
  `Papers.arxiv_2602_12188.exists_nonneg_bounds_unconstrainedTrajectory`,
  `Papers.arxiv_2602_12188.isBounded_range_unconstrainedTrajectory`,
  `Papers.arxiv_2602_12188.CapacityScales.isBounded_range_unconstrainedTrajectory`,
  `Papers.arxiv_2602_12188.CapacityScales.isBounded_range_unconstrainedTrajectory_of_pPFMax`:
  undergraduate comparison bound, four-stage coordinate ceilings, and `EuclideanSpace ℝ (Fin 4)`
  trajectory boundedness.
- `Papers.arxiv_2602_12188.postdocIncrement`, `Papers.arxiv_2602_12188.facultyIncrement`,
  `Papers.arxiv_2602_12188.postdocIncrement_pos_iff`,
  `Papers.arxiv_2602_12188.facultyIncrement_pos_iff`,
  `Papers.arxiv_2602_12188.unconstrainedStep_postdoc_sub_pos_iff`,
  `Papers.arxiv_2602_12188.unconstrainedStep_faculty_sub_pos_iff`: one-step stock increments and
  exact accumulation, equilibrium, and contraction characterizations.
- `Papers.arxiv_2602_12188.baselineInitialState`, `Papers.arxiv_2602_12188.baselineInflow`,
  `Papers.arxiv_2602_12188.baseline_joint_wellPosed`,
  `Papers.arxiv_2602_12188.not_bddAbove_range_unconstrainedTrajectory_undergrad_of_zero_exit`,
  `Papers.arxiv_2602_12188.unconstrainedStep_postdoc_neg_of_gt_one`,
  `Papers.arxiv_2602_12188.unconstrainedStep_notMem_feasibleRegion_of_gt_one`:
  calibrated baseline well-posedness and hypothesis-sharpness witnesses.

## Source correspondence

Corresponds to `arXiv:2602.12188v1` (`main.tex`, Section 2.6):
- `\label{thm:positivity}` (Positivity and feasibility of trajectories in $\Omega$):
  `unconstrainedStep_mem_feasibleRegion`, `unconstrainedTrajectory_mem_feasibleRegion`,
  `unconstrainedTrajectory_mem_feasibleRegion_of_on_Ici`,
  `CapacityScales.unconstrainedTrajectory_mem_feasibleRegion_of_traj`,
  `CapacityScales.unconstrainedTrajectory_mem_feasibleRegion`,
  `CapacityScales.unconstrainedTrajectory_toEuclidean_mem_nonnegOrthant`.
- `\label{thm:boundedness}` (Boundedness under bounded inflow and positive exit):
  `unconstrainedTrajectory_undergrad_le`, `exists_nonneg_bounds_unconstrainedTrajectory`,
  `isBounded_range_unconstrainedTrajectory`,
  `CapacityScales.isBounded_range_unconstrainedTrajectory`,
  `CapacityScales.isBounded_range_unconstrainedTrajectory_of_pPFMax`.
- `\label{thm:accumulation}` (One-step postdoctoral and faculty accumulation conditions):
  `postdocIncrement`, `facultyIncrement`, `postdocIncrement_eq`, `facultyIncrement_eq`,
  `postdocIncrement_pos_iff`, `facultyIncrement_pos_iff`,
  `unconstrainedStep_postdoc_sub_pos_iff`, `unconstrainedStep_faculty_sub_pos_iff`.
- `\label{tab:baseline-params}` (Empirical baseline well-posedness and boundary sharpness):
  `baselineInitialState`, `baselineInflow`, `baseline_joint_wellPosed`,
  `not_bddAbove_range_unconstrainedTrajectory_undergrad_of_zero_exit`,
  `unconstrainedStep_postdoc_neg_of_gt_one`, `unconstrainedStep_notMem_feasibleRegion_of_gt_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_12188

open PaperLib

/-! ### Positivity and Forward Invariance of the Feasible Region -/

/-- One-step forward invariance of `feasibleRegion` for `unconstrainedStep`: if
`s ∈ feasibleRegion`, entrant inflow `Bt` is nonnegative, combined stage outflows satisfy
$g^U + a^U \le 1$, $g^G + a^G \le 1$, and $p^{PF}(F) + a^P \le 1$, and both state-dependent
transition probabilities $p^{UG}(G)$ and $p^{PF}(F)$ are nonnegative at `s`, then
`unconstrainedStep r pUG pPF Bt s` lies in `feasibleRegion`. -/
theorem unconstrainedStep_mem_feasibleRegion (r : PipelineRates) {pUG pPF : ℝ → ℝ}
    {Bt : ℝ} {s : PipelineState} (hs : s ∈ feasibleRegion) (hBt : 0 ≤ Bt)
    (hgUaU : r.gU + r.aU ≤ 1) (hgGaG : r.gG + r.aG ≤ 1)
    (hpPF_aP : pPF s.faculty + r.aP ≤ 1)
    (hpUG : 0 ≤ pUG s.grad) (hpPF : 0 ≤ pPF s.faculty) :
    unconstrainedStep r pUG pPF Bt s ∈ feasibleRegion := by
  rw [mem_feasibleRegion_iff] at hs ⊢
  rcases hs with ⟨hU, hG, hP, hF⟩
  rw [unconstrainedStep_undergrad, unconstrainedStep_grad, unconstrainedStep_postdoc,
    unconstrainedStep_faculty]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : 0 ≤ 1 - r.gU - r.aU := by linarith
    exact add_nonneg (mul_nonneg h1 hU) hBt
  · have h1 : 0 ≤ 1 - r.gG - r.aG := by linarith
    exact add_nonneg (mul_nonneg h1 hG) (mul_nonneg (mul_nonneg hpUG r.gU_nonneg) hU)
  · have h1 : 0 ≤ 1 - pPF s.faculty - r.aP := by linarith
    exact add_nonneg (mul_nonneg h1 hP) (mul_nonneg (mul_nonneg r.pGP_nonneg r.gG_nonneg) hG)
  · have h1 : 0 ≤ 1 - r.aF := sub_nonneg.mpr r.aF_le_one
    exact add_nonneg
      (add_nonneg (mul_nonneg h1 hF) (mul_nonneg (mul_nonneg r.pGF_nonneg r.gG_nonneg) hG))
      (mul_nonneg hpPF hP)

/-- Positivity and feasibility of `unconstrainedTrajectory`: if `x₀ ∈ feasibleRegion`, external
inflow satisfies $B(t) \ge 0$ for all $t$, stage exit sums satisfy $g^U + a^U \le 1$,
$g^G + a^G \le 1$, and $p^{PF}(F_t) + a^P \le 1$ along the trajectory, and the transition values
$p^{UG}(G_t)$ and $p^{PF}(F_t)$ are nonnegative for all $t$, then the state vector lies in
`feasibleRegion` for every time step $t \ge 0$. -/
theorem unconstrainedTrajectory_mem_feasibleRegion (r : PipelineRates) {pUG pPF : ℝ → ℝ}
    {B : ℕ → ℝ} {x₀ : PipelineState} (hx₀ : x₀ ∈ feasibleRegion)
    (hB : ∀ t, 0 ≤ B t) (hgUaU : r.gU + r.aU ≤ 1) (hgGaG : r.gG + r.aG ≤ 1)
    (hpPF_aP : ∀ t, pPF (unconstrainedTrajectory r pUG pPF B x₀ t).faculty + r.aP ≤ 1)
    (hpUG : ∀ t, 0 ≤ pUG (unconstrainedTrajectory r pUG pPF B x₀ t).grad)
    (hpPF : ∀ t, 0 ≤ pPF (unconstrainedTrajectory r pUG pPF B x₀ t).faculty) (t : ℕ) :
    unconstrainedTrajectory r pUG pPF B x₀ t ∈ feasibleRegion := by
  induction t with
  | zero => rwa [unconstrainedTrajectory_zero]
  | succ t ih =>
    rw [unconstrainedTrajectory_succ]
    exact unconstrainedStep_mem_feasibleRegion r ih (hB t) hgUaU hgGaG
      (hpPF_aP t) (hpUG t) (hpPF t)

/-- State-space positivity and feasibility criterion for `unconstrainedTrajectory` when the
transition bounds $0 \le p^{UG}(G)$, $0 \le p^{PF}(F)$, and $p^{PF}(F) + a^P \le 1$ hold uniformly
for all nonnegative stocks $G, F \ge 0$. -/
theorem unconstrainedTrajectory_mem_feasibleRegion_of_on_Ici (r : PipelineRates)
    {pUG pPF : ℝ → ℝ} {B : ℕ → ℝ} {x₀ : PipelineState} (hx₀ : x₀ ∈ feasibleRegion)
    (hB : ∀ t, 0 ≤ B t) (hgUaU : r.gU + r.aU ≤ 1) (hgGaG : r.gG + r.aG ≤ 1)
    (hpPF_aP : ∀ F, 0 ≤ F → pPF F + r.aP ≤ 1)
    (hpUG : ∀ G, 0 ≤ G → 0 ≤ pUG G) (hpPF : ∀ F, 0 ≤ F → 0 ≤ pPF F) (t : ℕ) :
    unconstrainedTrajectory r pUG pPF B x₀ t ∈ feasibleRegion := by
  induction t with
  | zero => rwa [unconstrainedTrajectory_zero]
  | succ t ih =>
    rcases mem_feasibleRegion_iff.mp ih with ⟨_, hG, _, hF⟩
    rw [unconstrainedTrajectory_succ]
    exact unconstrainedStep_mem_feasibleRegion r ih (hB t) hgUaU hgGaG
      (hpPF_aP _ hF) (hpUG _ hG) (hpPF _ hF)

/-- Positivity and feasibility of `unconstrainedTrajectory` for the canonical `CapacityScales`
transition responses `c.pUG` and `c.pPF` under trajectory-wise postdoctoral sub-unit outflow
`c.pPF F_t + r.aP ≤ 1`, discharging nonnegativity of `c.pUG G_t` and `c.pPF F_t` automatically by
induction on $t$. -/
theorem CapacityScales.unconstrainedTrajectory_mem_feasibleRegion_of_traj (r : PipelineRates)
    (c : CapacityScales) {B : ℕ → ℝ} {x₀ : PipelineState} (hx₀ : x₀ ∈ feasibleRegion)
    (hB : ∀ t, 0 ≤ B t) (hgUaU : r.gU + r.aU ≤ 1) (hgGaG : r.gG + r.aG ≤ 1)
    (hpPF_aP : ∀ t, c.pPF (unconstrainedTrajectory r c.pUG c.pPF B x₀ t).faculty + r.aP ≤ 1)
    (t : ℕ) :
    unconstrainedTrajectory r c.pUG c.pPF B x₀ t ∈ feasibleRegion := by
  induction t with
  | zero => rwa [unconstrainedTrajectory_zero]
  | succ t ih =>
    rcases mem_feasibleRegion_iff.mp ih with ⟨_, _, _, hF⟩
    rw [unconstrainedTrajectory_succ]
    exact unconstrainedStep_mem_feasibleRegion r ih (hB t) hgUaU hgGaG
      (hpPF_aP t) (c.pUG_nonneg _) (c.pPF_nonneg hF)

/-- Parameter-level positivity and feasibility of `unconstrainedTrajectory` for `CapacityScales`
when $p^{PF}_{\max} + a^P \le 1$, $g^U + a^U \le 1$, $g^G + a^G \le 1$, $B(t) \ge 0$, and
`x₀ ∈ feasibleRegion`. -/
theorem CapacityScales.unconstrainedTrajectory_mem_feasibleRegion (r : PipelineRates)
    (c : CapacityScales) {B : ℕ → ℝ} {x₀ : PipelineState} (hx₀ : x₀ ∈ feasibleRegion)
    (hB : ∀ t, 0 ≤ B t) (hgUaU : r.gU + r.aU ≤ 1) (hgGaG : r.gG + r.aG ≤ 1)
    (hpPFMax_aP : c.pPFMax + r.aP ≤ 1) (t : ℕ) :
    unconstrainedTrajectory r c.pUG c.pPF B x₀ t ∈ feasibleRegion :=
  unconstrainedTrajectory_mem_feasibleRegion_of_on_Ici r hx₀ hB hgUaU hgGaG
    (fun _ hF ↦ (add_le_add (c.pPF_le_pPFMax hF) le_rfl).trans hpPFMax_aP)
    (fun G _ ↦ c.pUG_nonneg G) (fun _ hF ↦ c.pPF_nonneg hF) t

/-- Under the parameter-level positivity hypotheses for `CapacityScales`, the Euclidean coordinate
image `(unconstrainedTrajectory r c.pUG c.pPF B x₀ t).toEuclidean` remains in
`ODE.nonnegOrthant (Fin 4)` for every $t \ge 0$. -/
theorem CapacityScales.unconstrainedTrajectory_toEuclidean_mem_nonnegOrthant (r : PipelineRates)
    (c : CapacityScales) {B : ℕ → ℝ} {x₀ : PipelineState} (hx₀ : x₀ ∈ feasibleRegion)
    (hB : ∀ t, 0 ≤ B t) (hgUaU : r.gU + r.aU ≤ 1) (hgGaG : r.gG + r.aG ≤ 1)
    (hpPFMax_aP : c.pPFMax + r.aP ≤ 1) (t : ℕ) :
    (unconstrainedTrajectory r c.pUG c.pPF B x₀ t).toEuclidean ∈ ODE.nonnegOrthant (Fin 4) :=
  PipelineState.toEuclidean_mem_nonnegOrthant_iff.mpr
    (CapacityScales.unconstrainedTrajectory_mem_feasibleRegion r c hx₀ hB hgUaU hgGaG hpPFMax_aP t)

/-! ### Boundedness under Bounded Inflow and Positive Exit -/

/-- Explicit dissipative comparison upper bound for undergraduate stock along
`unconstrainedTrajectory`: if $U_0 \ge 0$, $0 \le B_{\max}$, $B(t) \le B_{\max}$ for all $t$, and
$0 < g^U + a^U \le 1$, then $U_t \le U_0 + B_{\max} / (g^U + a^U)$ for all $t \ge 0$. -/
theorem unconstrainedTrajectory_undergrad_le (r : PipelineRates) (pUG pPF : ℝ → ℝ)
    {B : ℕ → ℝ} {Bmax : ℝ} {x₀ : PipelineState} (hU₀ : 0 ≤ x₀.undergrad)
    (hBmax : 0 ≤ Bmax) (hB_le : ∀ t, B t ≤ Bmax)
    (hgUaU_pos : 0 < r.gU + r.aU) (hgUaU_le : r.gU + r.aU ≤ 1) (t : ℕ) :
    (unconstrainedTrajectory r pUG pPF B x₀ t).undergrad ≤
      x₀.undergrad + Bmax / (r.gU + r.aU) := by
  have h0 : 0 ≤ (unconstrainedTrajectory r pUG pPF B x₀ 0).undergrad := by
    rwa [unconstrainedTrajectory_zero]
  have hstep : ∀ n, (unconstrainedTrajectory r pUG pPF B x₀ (n + 1)).undergrad ≤
      (1 - (r.gU + r.aU)) * (unconstrainedTrajectory r pUG pPF B x₀ n).undergrad + Bmax := by
    intro n
    rw [unconstrainedTrajectory_succ_undergrad, sub_sub]
    exact add_le_add le_rfl (hB_le n)
  simpa only [unconstrainedTrajectory_zero] using
    Dynamics.Compartmental.dissipative_le_add_div
      (x := fun n ↦ (unconstrainedTrajectory r pUG pPF B x₀ n).undergrad)
      h0 hBmax hgUaU_pos hgUaU_le hstep t

/-- Existence of uniform nonnegative coordinatewise upper bounds $(M_U, M_G, M_P, M_F)$ for all
four stages of `unconstrainedTrajectory` under bounded nonnegative inflow $0 \le B(t) \le B_{\max}$,
positive stage exit rates ($g^U + a^U > 0$, $g^G + a^G > 0$, $a^P > 0$, $a^F > 0$), feasibility
hypotheses, and $p^{UG}(G_t) \le 1$. -/
theorem exists_nonneg_bounds_unconstrainedTrajectory (r : PipelineRates)
    {pUG pPF : ℝ → ℝ} {B : ℕ → ℝ} {Bmax : ℝ} {x₀ : PipelineState}
    (hx₀ : x₀ ∈ feasibleRegion)
    (hB_nonneg : ∀ t, 0 ≤ B t) (hB_le : ∀ t, B t ≤ Bmax)
    (hgUaU_le : r.gU + r.aU ≤ 1) (hgGaG_le : r.gG + r.aG ≤ 1)
    (hpPF_aP : ∀ t, pPF (unconstrainedTrajectory r pUG pPF B x₀ t).faculty + r.aP ≤ 1)
    (hpUG_nonneg : ∀ t, 0 ≤ pUG (unconstrainedTrajectory r pUG pPF B x₀ t).grad)
    (hpUG_le_one : ∀ t, pUG (unconstrainedTrajectory r pUG pPF B x₀ t).grad ≤ 1)
    (hpPF_nonneg : ∀ t, 0 ≤ pPF (unconstrainedTrajectory r pUG pPF B x₀ t).faculty)
    (hgUaU_pos : 0 < r.gU + r.aU) (hgGaG_pos : 0 < r.gG + r.aG)
    (haP_pos : 0 < r.aP) (haF_pos : 0 < r.aF) :
    ∃ MU MG MP MF : ℝ, ∀ t,
      0 ≤ (unconstrainedTrajectory r pUG pPF B x₀ t).undergrad ∧
        (unconstrainedTrajectory r pUG pPF B x₀ t).undergrad ≤ MU ∧
        0 ≤ (unconstrainedTrajectory r pUG pPF B x₀ t).grad ∧
        (unconstrainedTrajectory r pUG pPF B x₀ t).grad ≤ MG ∧
        0 ≤ (unconstrainedTrajectory r pUG pPF B x₀ t).postdoc ∧
        (unconstrainedTrajectory r pUG pPF B x₀ t).postdoc ≤ MP ∧
        0 ≤ (unconstrainedTrajectory r pUG pPF B x₀ t).faculty ∧
        (unconstrainedTrajectory r pUG pPF B x₀ t).faculty ≤ MF := by
  have hfeas : ∀ t, unconstrainedTrajectory r pUG pPF B x₀ t ∈ feasibleRegion :=
    unconstrainedTrajectory_mem_feasibleRegion r hx₀ hB_nonneg hgUaU_le hgGaG_le
      hpPF_aP hpUG_nonneg hpPF_nonneg
  have hBmax : 0 ≤ Bmax := (hB_nonneg 0).trans (hB_le 0)
  have hU₀ : 0 ≤ x₀.undergrad := (mem_feasibleRegion_iff.mp hx₀).1
  let X := unconstrainedTrajectory r pUG pPF B x₀
  have hU_bdd : BddAbove (Set.range fun t ↦ (X t).undergrad) :=
    ⟨x₀.undergrad + Bmax / (r.gU + r.aU), Set.forall_mem_range.mpr fun t ↦
      unconstrainedTrajectory_undergrad_le r pUG pPF hU₀ hBmax hB_le hgUaU_pos hgUaU_le t⟩
  have hG_bdd : BddAbove (Set.range fun t ↦ (X t).grad) := by
    refine Dynamics.Compartmental.dissipative_cascade_bddAbove hgGaG_pos hgGaG_le r.gU_nonneg
      hU_bdd (β := 0) fun t ↦ ?_
    rcases mem_feasibleRegion_iff.mp (hfeas t) with ⟨hUt, _, _, _⟩
    rw [unconstrainedTrajectory_succ_grad, sub_sub, add_zero]
    have hmul : pUG (X t).grad * r.gU * (X t).undergrad ≤ r.gU * (X t).undergrad := by
      calc pUG (X t).grad * r.gU * (X t).undergrad
        _ = pUG (X t).grad * (r.gU * (X t).undergrad) := mul_assoc _ _ _
        _ ≤ 1 * (r.gU * (X t).undergrad) :=
          mul_le_mul_of_nonneg_right (hpUG_le_one t) (mul_nonneg r.gU_nonneg hUt)
        _ = r.gU * (X t).undergrad := one_mul _
    exact add_le_add le_rfl hmul
  have hP_bdd : BddAbove (Set.range fun t ↦ (X t).postdoc) := by
    refine Dynamics.Compartmental.dissipative_cascade_bddAbove haP_pos r.aP_le_one
      (mul_nonneg r.pGP_nonneg r.gG_nonneg) hG_bdd (β := 0) fun t ↦ ?_
    rcases mem_feasibleRegion_iff.mp (hfeas t) with ⟨_, _, hPt, _⟩
    rw [unconstrainedTrajectory_succ_postdoc, add_zero]
    have hcoef : 1 - pPF (X t).faculty - r.aP ≤ 1 - r.aP := by linarith [hpPF_nonneg t]
    exact add_le_add (mul_le_mul_of_nonneg_right hcoef hPt) le_rfl
  obtain ⟨MG, hMG⟩ := hG_bdd
  have hF_bdd : BddAbove (Set.range fun t ↦ (X t).faculty) := by
    refine Dynamics.Compartmental.dissipative_cascade_bddAbove haF_pos r.aF_le_one zero_le_one
      hP_bdd (β := r.pGF * r.gG * MG) fun t ↦ ?_
    rcases mem_feasibleRegion_iff.mp (hfeas t) with ⟨_, _, hPt, _⟩
    rw [unconstrainedTrajectory_succ_faculty, one_mul]
    have hpPF_le_one : pPF (X t).faculty ≤ 1 := by linarith [hpPF_aP t, r.aP_nonneg]
    have hGt_le : r.pGF * r.gG * (X t).grad ≤ r.pGF * r.gG * MG :=
      mul_le_mul_of_nonneg_left (hMG (Set.mem_range_self t))
        (mul_nonneg r.pGF_nonneg r.gG_nonneg)
    have hPt_le : pPF (X t).faculty * (X t).postdoc ≤ (X t).postdoc := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hpPF_le_one hPt
    linarith
  obtain ⟨MU, hMU⟩ := hU_bdd
  obtain ⟨MP, hMP⟩ := hP_bdd
  obtain ⟨MF, hMF⟩ := hF_bdd
  refine ⟨MU, MG, MP, MF, fun t ↦ ?_⟩
  rcases mem_feasibleRegion_iff.mp (hfeas t) with ⟨hUt, hGt, hPt, hFt⟩
  exact ⟨hUt, hMU (Set.mem_range_self t), hGt, hMG (Set.mem_range_self t),
    hPt, hMP (Set.mem_range_self t), hFt, hMF (Set.mem_range_self t)⟩

/-- Norm-boundedness in `EuclideanSpace ℝ (Fin 4)` of `unconstrainedTrajectory` for general
state-dependent transition probabilities satisfying $0 \le p^{UG}(G_t) \le 1$,
$0 \le p^{PF}(F_t)$, and $p^{PF}(F_t) + a^P \le 1$ under bounded nonnegative inflow and strictly
positive stage exit rates. -/
theorem isBounded_range_unconstrainedTrajectory (r : PipelineRates)
    {pUG pPF : ℝ → ℝ} {B : ℕ → ℝ} {Bmax : ℝ} {x₀ : PipelineState}
    (hx₀ : x₀ ∈ feasibleRegion)
    (hB_nonneg : ∀ t, 0 ≤ B t) (hB_le : ∀ t, B t ≤ Bmax)
    (hgUaU_le : r.gU + r.aU ≤ 1) (hgGaG_le : r.gG + r.aG ≤ 1)
    (hpPF_aP : ∀ t, pPF (unconstrainedTrajectory r pUG pPF B x₀ t).faculty + r.aP ≤ 1)
    (hpUG_nonneg : ∀ t, 0 ≤ pUG (unconstrainedTrajectory r pUG pPF B x₀ t).grad)
    (hpUG_le_one : ∀ t, pUG (unconstrainedTrajectory r pUG pPF B x₀ t).grad ≤ 1)
    (hpPF_nonneg : ∀ t, 0 ≤ pPF (unconstrainedTrajectory r pUG pPF B x₀ t).faculty)
    (hgUaU_pos : 0 < r.gU + r.aU) (hgGaG_pos : 0 < r.gG + r.aG)
    (haP_pos : 0 < r.aP) (haF_pos : 0 < r.aF) :
    Bornology.IsBounded
      (Set.range fun t ↦ (unconstrainedTrajectory r pUG pPF B x₀ t).toEuclidean) := by
  obtain ⟨MU, MG, MP, MF, hM⟩ := exists_nonneg_bounds_unconstrainedTrajectory r hx₀ hB_nonneg hB_le
    hgUaU_le hgGaG_le hpPF_aP hpUG_nonneg hpUG_le_one hpPF_nonneg
    hgUaU_pos hgGaG_pos haP_pos haF_pos
  rcases hM 0 with ⟨hU0, hU0_le, hG0, hG0_le, hP0, hP0_le, hF0, hF0_le⟩
  have hMU : 0 ≤ MU := hU0.trans hU0_le
  have hMG : 0 ≤ MG := hG0.trans hG0_le
  have hMP : 0 ≤ MP := hP0.trans hP0_le
  have hMF : 0 ≤ MF := hF0.trans hF0_le
  have hsum_nonneg : 0 ≤ MU + MG + MP + MF := by linarith
  refine isBounded_iff_forall_norm_le.mpr ⟨MU + MG + MP + MF, ?_⟩
  rintro _ ⟨t, rfl⟩
  rcases hM t with ⟨hUt, hUt_le, hGt, hGt_le, hPt, hPt_le, hFt, hFt_le⟩
  rw [← sq_le_sq₀ (norm_nonneg _) hsum_nonneg, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four,
    PipelineState.toEuclidean_apply_zero, PipelineState.toEuclidean_apply_one,
    PipelineState.toEuclidean_apply_two, PipelineState.toEuclidean_apply_three]
  have hUsq : (unconstrainedTrajectory r pUG pPF B x₀ t).undergrad ^ 2 ≤ MU ^ 2 :=
    (sq_le_sq₀ hUt hMU).mpr hUt_le
  have hGsq : (unconstrainedTrajectory r pUG pPF B x₀ t).grad ^ 2 ≤ MG ^ 2 :=
    (sq_le_sq₀ hGt hMG).mpr hGt_le
  have hPsq : (unconstrainedTrajectory r pUG pPF B x₀ t).postdoc ^ 2 ≤ MP ^ 2 :=
    (sq_le_sq₀ hPt hMP).mpr hPt_le
  have hFsq : (unconstrainedTrajectory r pUG pPF B x₀ t).faculty ^ 2 ≤ MF ^ 2 :=
    (sq_le_sq₀ hFt hMF).mpr hFt_le
  nlinarith [mul_nonneg hMU hMG, mul_nonneg hMU hMP, mul_nonneg hMU hMF,
    mul_nonneg hMG hMP, mul_nonneg hMG hMF, mul_nonneg hMP hMF]

/-- Boundedness of `unconstrainedTrajectory` in `EuclideanSpace ℝ (Fin 4)` for the canonical
`CapacityScales` transition functions `c.pUG` and `c.pPF` under bounded nonnegative entrant inflow
$0 \le B(t) \le B_{\max}$, feasibility constraints, and positive stage exit rates. -/
theorem CapacityScales.isBounded_range_unconstrainedTrajectory (r : PipelineRates)
    (c : CapacityScales) {B : ℕ → ℝ} {Bmax : ℝ} {x₀ : PipelineState}
    (hx₀ : x₀ ∈ feasibleRegion)
    (hB_nonneg : ∀ t, 0 ≤ B t) (hB_le : ∀ t, B t ≤ Bmax)
    (hgUaU_le : r.gU + r.aU ≤ 1) (hgGaG_le : r.gG + r.aG ≤ 1)
    (hpPF_aP : ∀ t, c.pPF (unconstrainedTrajectory r c.pUG c.pPF B x₀ t).faculty + r.aP ≤ 1)
    (hgUaU_pos : 0 < r.gU + r.aU) (hgGaG_pos : 0 < r.gG + r.aG)
    (haP_pos : 0 < r.aP) (haF_pos : 0 < r.aF) :
    Bornology.IsBounded
      (Set.range fun t ↦ (unconstrainedTrajectory r c.pUG c.pPF B x₀ t).toEuclidean) := by
  have hfeas := CapacityScales.unconstrainedTrajectory_mem_feasibleRegion_of_traj r c hx₀
    hB_nonneg hgUaU_le hgGaG_le hpPF_aP
  exact Papers.arxiv_2602_12188.isBounded_range_unconstrainedTrajectory r hx₀ hB_nonneg hB_le
    hgUaU_le hgGaG_le hpPF_aP (fun _ ↦ c.pUG_nonneg _)
    (fun t ↦ c.pUG_le_one (mem_feasibleRegion_iff.mp (hfeas t)).2.1)
    (fun t ↦ c.pPF_nonneg (mem_feasibleRegion_iff.mp (hfeas t)).2.2.2)
    hgUaU_pos hgGaG_pos haP_pos haF_pos

/-- Parameter-level boundedness of `unconstrainedTrajectory` in `EuclideanSpace ℝ (Fin 4)` for
`CapacityScales` when $p^{PF}_{\max} + a^P \le 1$, $0 \le B(t) \le B_{\max}$, `x₀ ∈ feasibleRegion`,
and all four stages have strictly positive exit rates. -/
theorem CapacityScales.isBounded_range_unconstrainedTrajectory_of_pPFMax (r : PipelineRates)
    (c : CapacityScales) {B : ℕ → ℝ} {Bmax : ℝ} {x₀ : PipelineState}
    (hx₀ : x₀ ∈ feasibleRegion)
    (hB_nonneg : ∀ t, 0 ≤ B t) (hB_le : ∀ t, B t ≤ Bmax)
    (hgUaU_le : r.gU + r.aU ≤ 1) (hgGaG_le : r.gG + r.aG ≤ 1)
    (hpPFMax_aP : c.pPFMax + r.aP ≤ 1)
    (hgUaU_pos : 0 < r.gU + r.aU) (hgGaG_pos : 0 < r.gG + r.aG)
    (haP_pos : 0 < r.aP) (haF_pos : 0 < r.aF) :
    Bornology.IsBounded
      (Set.range fun t ↦ (unconstrainedTrajectory r c.pUG c.pPF B x₀ t).toEuclidean) := by
  have hfeas := CapacityScales.unconstrainedTrajectory_mem_feasibleRegion r c hx₀
    hB_nonneg hgUaU_le hgGaG_le hpPFMax_aP
  exact CapacityScales.isBounded_range_unconstrainedTrajectory r c hx₀ hB_nonneg hB_le
    hgUaU_le hgGaG_le
    (fun t ↦ (add_le_add (c.pPF_le_pPFMax (mem_feasibleRegion_iff.mp (hfeas t)).2.2.2)
      le_rfl).trans hpPFMax_aP)
    hgUaU_pos hgGaG_pos haP_pos haF_pos

/-! ### One-Step Postdoctoral and Faculty Accumulation Conditions -/

/-- Net one-step postdoctoral stock change across `unconstrainedStep`:
$P' - P = -(p^{PF}(F) + a^P) P + p^{GP} g^G G$. -/
theorem unconstrainedStep_postdoc_sub (r : PipelineRates) (pUG pPF : ℝ → ℝ) (Bt : ℝ)
    (s : PipelineState) :
    (unconstrainedStep r pUG pPF Bt s).postdoc - s.postdoc =
      -(pPF s.faculty + r.aP) * s.postdoc + r.pGP * r.gG * s.grad := by
  rw [unconstrainedStep_postdoc]
  ring

/-- Net one-step faculty stock change across `unconstrainedStep`:
$F' - F = -a^F F + p^{GF} g^G G + p^{PF}(F) P$. -/
theorem unconstrainedStep_faculty_sub (r : PipelineRates) (pUG pPF : ℝ → ℝ) (Bt : ℝ)
    (s : PipelineState) :
    (unconstrainedStep r pUG pPF Bt s).faculty - s.faculty =
      -r.aF * s.faculty + r.pGF * r.gG * s.grad + pPF s.faculty * s.postdoc := by
  rw [unconstrainedStep_faculty]
  ring

/-- One-step postdoctoral accumulation condition for `unconstrainedStep`: postdoctoral stock
strictly increases if and only if graduate-to-postdoc inflow exceeds combined postdoctoral hiring
and exit outflow. -/
theorem unconstrainedStep_postdoc_sub_pos_iff (r : PipelineRates) (pUG pPF : ℝ → ℝ) (Bt : ℝ)
    (s : PipelineState) :
    0 < (unconstrainedStep r pUG pPF Bt s).postdoc - s.postdoc ↔
      (pPF s.faculty + r.aP) * s.postdoc < r.pGP * r.gG * s.grad := by
  rw [unconstrainedStep_postdoc_sub]
  constructor <;> intro h <;> linarith

/-- One-step postdoctoral equilibrium condition for `unconstrainedStep`. -/
theorem unconstrainedStep_postdoc_sub_eq_zero_iff (r : PipelineRates) (pUG pPF : ℝ → ℝ) (Bt : ℝ)
    (s : PipelineState) :
    (unconstrainedStep r pUG pPF Bt s).postdoc - s.postdoc = 0 ↔
      (pPF s.faculty + r.aP) * s.postdoc = r.pGP * r.gG * s.grad := by
  rw [unconstrainedStep_postdoc_sub]
  constructor <;> intro h <;> linarith

/-- One-step postdoctoral contraction condition for `unconstrainedStep`. -/
theorem unconstrainedStep_postdoc_sub_neg_iff (r : PipelineRates) (pUG pPF : ℝ → ℝ) (Bt : ℝ)
    (s : PipelineState) :
    (unconstrainedStep r pUG pPF Bt s).postdoc - s.postdoc < 0 ↔
      r.pGP * r.gG * s.grad < (pPF s.faculty + r.aP) * s.postdoc := by
  rw [unconstrainedStep_postdoc_sub]
  constructor <;> intro h <;> linarith

/-- One-step faculty accumulation condition for `unconstrainedStep`: faculty stock strictly
increases if and only if combined direct-graduate and postdoctoral hiring inflows exceed faculty
attrition outflow. -/
theorem unconstrainedStep_faculty_sub_pos_iff (r : PipelineRates) (pUG pPF : ℝ → ℝ) (Bt : ℝ)
    (s : PipelineState) :
    0 < (unconstrainedStep r pUG pPF Bt s).faculty - s.faculty ↔
      r.aF * s.faculty < r.pGF * r.gG * s.grad + pPF s.faculty * s.postdoc := by
  rw [unconstrainedStep_faculty_sub]
  constructor <;> intro h <;> linarith

/-- One-step faculty equilibrium condition for `unconstrainedStep`. -/
theorem unconstrainedStep_faculty_sub_eq_zero_iff (r : PipelineRates) (pUG pPF : ℝ → ℝ) (Bt : ℝ)
    (s : PipelineState) :
    (unconstrainedStep r pUG pPF Bt s).faculty - s.faculty = 0 ↔
      r.aF * s.faculty = r.pGF * r.gG * s.grad + pPF s.faculty * s.postdoc := by
  rw [unconstrainedStep_faculty_sub]
  constructor <;> intro h <;> linarith

/-- One-step faculty contraction condition for `unconstrainedStep`. -/
theorem unconstrainedStep_faculty_sub_neg_iff (r : PipelineRates) (pUG pPF : ℝ → ℝ) (Bt : ℝ)
    (s : PipelineState) :
    (unconstrainedStep r pUG pPF Bt s).faculty - s.faculty < 0 ↔
      r.pGF * r.gG * s.grad + pPF s.faculty * s.postdoc < r.aF * s.faculty := by
  rw [unconstrainedStep_faculty_sub]
  constructor <;> intro h <;> linarith

/-- One-step postdoctoral population increment $\Delta P_t = P_{t+1} - P_t$ along
`unconstrainedTrajectory`. -/
def postdocIncrement (r : PipelineRates) (pUG pPF : ℝ → ℝ) (B : ℕ → ℝ)
    (x₀ : PipelineState) (t : ℕ) : ℝ :=
  (unconstrainedTrajectory r pUG pPF B x₀ (t + 1)).postdoc -
    (unconstrainedTrajectory r pUG pPF B x₀ t).postdoc

/-- Unfolding equation for `postdocIncrement`. -/
theorem postdocIncrement_def (r : PipelineRates) (pUG pPF : ℝ → ℝ) (B : ℕ → ℝ)
    (x₀ : PipelineState) (t : ℕ) :
    postdocIncrement r pUG pPF B x₀ t =
      (unconstrainedTrajectory r pUG pPF B x₀ (t + 1)).postdoc -
        (unconstrainedTrajectory r pUG pPF B x₀ t).postdoc := rfl

/-- Net flow formula $\Delta P_t = -(p^{PF}(F_t) + a^P) P_t + p^{GP} g^G G_t$ for
`postdocIncrement`. -/
theorem postdocIncrement_eq (r : PipelineRates) (pUG pPF : ℝ → ℝ) (B : ℕ → ℝ)
    (x₀ : PipelineState) (t : ℕ) :
    postdocIncrement r pUG pPF B x₀ t =
      -(pPF (unconstrainedTrajectory r pUG pPF B x₀ t).faculty + r.aP) *
          (unconstrainedTrajectory r pUG pPF B x₀ t).postdoc +
        r.pGP * r.gG * (unconstrainedTrajectory r pUG pPF B x₀ t).grad := by
  rw [postdocIncrement_def, unconstrainedTrajectory_succ, unconstrainedStep_postdoc_sub]

/-- Necessary and sufficient condition for one-step postdoctoral accumulation ($\Delta P_t > 0$)
along `unconstrainedTrajectory`:
$(p^{PF}(F_t) + a^P) P_t < p^{GP} g^G G_t$. -/
theorem postdocIncrement_pos_iff (r : PipelineRates) (pUG pPF : ℝ → ℝ) (B : ℕ → ℝ)
    (x₀ : PipelineState) (t : ℕ) :
    0 < postdocIncrement r pUG pPF B x₀ t ↔
      (pPF (unconstrainedTrajectory r pUG pPF B x₀ t).faculty + r.aP) *
          (unconstrainedTrajectory r pUG pPF B x₀ t).postdoc <
        r.pGP * r.gG * (unconstrainedTrajectory r pUG pPF B x₀ t).grad := by
  rw [postdocIncrement_def, unconstrainedTrajectory_succ, unconstrainedStep_postdoc_sub_pos_iff]

/-- Necessary and sufficient condition for one-step postdoctoral stationarity ($\Delta P_t = 0$)
along `unconstrainedTrajectory`. -/
theorem postdocIncrement_eq_zero_iff (r : PipelineRates) (pUG pPF : ℝ → ℝ) (B : ℕ → ℝ)
    (x₀ : PipelineState) (t : ℕ) :
    postdocIncrement r pUG pPF B x₀ t = 0 ↔
      (pPF (unconstrainedTrajectory r pUG pPF B x₀ t).faculty + r.aP) *
          (unconstrainedTrajectory r pUG pPF B x₀ t).postdoc =
        r.pGP * r.gG * (unconstrainedTrajectory r pUG pPF B x₀ t).grad := by
  rw [postdocIncrement_def, unconstrainedTrajectory_succ, unconstrainedStep_postdoc_sub_eq_zero_iff]

/-- Necessary and sufficient condition for one-step postdoctoral contraction ($\Delta P_t < 0$)
along `unconstrainedTrajectory`. -/
theorem postdocIncrement_neg_iff (r : PipelineRates) (pUG pPF : ℝ → ℝ) (B : ℕ → ℝ)
    (x₀ : PipelineState) (t : ℕ) :
    postdocIncrement r pUG pPF B x₀ t < 0 ↔
      r.pGP * r.gG * (unconstrainedTrajectory r pUG pPF B x₀ t).grad <
        (pPF (unconstrainedTrajectory r pUG pPF B x₀ t).faculty + r.aP) *
          (unconstrainedTrajectory r pUG pPF B x₀ t).postdoc := by
  rw [postdocIncrement_def, unconstrainedTrajectory_succ, unconstrainedStep_postdoc_sub_neg_iff]

/-- One-step faculty population increment $\Delta F_t = F_{t+1} - F_t$ along
`unconstrainedTrajectory`. -/
def facultyIncrement (r : PipelineRates) (pUG pPF : ℝ → ℝ) (B : ℕ → ℝ)
    (x₀ : PipelineState) (t : ℕ) : ℝ :=
  (unconstrainedTrajectory r pUG pPF B x₀ (t + 1)).faculty -
    (unconstrainedTrajectory r pUG pPF B x₀ t).faculty

/-- Unfolding equation for `facultyIncrement`. -/
theorem facultyIncrement_def (r : PipelineRates) (pUG pPF : ℝ → ℝ) (B : ℕ → ℝ)
    (x₀ : PipelineState) (t : ℕ) :
    facultyIncrement r pUG pPF B x₀ t =
      (unconstrainedTrajectory r pUG pPF B x₀ (t + 1)).faculty -
        (unconstrainedTrajectory r pUG pPF B x₀ t).faculty := rfl

/-- Net flow formula $\Delta F_t = -a^F F_t + p^{GF} g^G G_t + p^{PF}(F_t) P_t$ for
`facultyIncrement`. -/
theorem facultyIncrement_eq (r : PipelineRates) (pUG pPF : ℝ → ℝ) (B : ℕ → ℝ)
    (x₀ : PipelineState) (t : ℕ) :
    facultyIncrement r pUG pPF B x₀ t =
      -r.aF * (unconstrainedTrajectory r pUG pPF B x₀ t).faculty +
        r.pGF * r.gG * (unconstrainedTrajectory r pUG pPF B x₀ t).grad +
        pPF (unconstrainedTrajectory r pUG pPF B x₀ t).faculty *
          (unconstrainedTrajectory r pUG pPF B x₀ t).postdoc := by
  rw [facultyIncrement_def, unconstrainedTrajectory_succ, unconstrainedStep_faculty_sub]

/-- Necessary and sufficient condition for one-step faculty accumulation ($\Delta F_t > 0$) along
`unconstrainedTrajectory`:
$a^F F_t < p^{GF} g^G G_t + p^{PF}(F_t) P_t$. -/
theorem facultyIncrement_pos_iff (r : PipelineRates) (pUG pPF : ℝ → ℝ) (B : ℕ → ℝ)
    (x₀ : PipelineState) (t : ℕ) :
    0 < facultyIncrement r pUG pPF B x₀ t ↔
      r.aF * (unconstrainedTrajectory r pUG pPF B x₀ t).faculty <
        r.pGF * r.gG * (unconstrainedTrajectory r pUG pPF B x₀ t).grad +
          pPF (unconstrainedTrajectory r pUG pPF B x₀ t).faculty *
            (unconstrainedTrajectory r pUG pPF B x₀ t).postdoc := by
  rw [facultyIncrement_def, unconstrainedTrajectory_succ, unconstrainedStep_faculty_sub_pos_iff]

/-- Necessary and sufficient condition for one-step faculty stationarity ($\Delta F_t = 0$) along
`unconstrainedTrajectory`. -/
theorem facultyIncrement_eq_zero_iff (r : PipelineRates) (pUG pPF : ℝ → ℝ) (B : ℕ → ℝ)
    (x₀ : PipelineState) (t : ℕ) :
    facultyIncrement r pUG pPF B x₀ t = 0 ↔
      r.aF * (unconstrainedTrajectory r pUG pPF B x₀ t).faculty =
        r.pGF * r.gG * (unconstrainedTrajectory r pUG pPF B x₀ t).grad +
          pPF (unconstrainedTrajectory r pUG pPF B x₀ t).faculty *
            (unconstrainedTrajectory r pUG pPF B x₀ t).postdoc := by
  rw [facultyIncrement_def, unconstrainedTrajectory_succ, unconstrainedStep_faculty_sub_eq_zero_iff]

/-- Necessary and sufficient condition for one-step faculty contraction ($\Delta F_t < 0$) along
`unconstrainedTrajectory`. -/
theorem facultyIncrement_neg_iff (r : PipelineRates) (pUG pPF : ℝ → ℝ) (B : ℕ → ℝ)
    (x₀ : PipelineState) (t : ℕ) :
    facultyIncrement r pUG pPF B x₀ t < 0 ↔
      r.pGF * r.gG * (unconstrainedTrajectory r pUG pPF B x₀ t).grad +
          pPF (unconstrainedTrajectory r pUG pPF B x₀ t).faculty *
            (unconstrainedTrajectory r pUG pPF B x₀ t).postdoc <
        r.aF * (unconstrainedTrajectory r pUG pPF B x₀ t).faculty := by
  rw [facultyIncrement_def, unconstrainedTrajectory_succ, unconstrainedStep_faculty_sub_neg_iff]

/-! ### Empirical Baseline Well-Posedness and Hypothesis-Sharpness Witnesses -/

/-- Representative national-scale initial population stock vector
$(U_0, G_0, P_0, F_0) = (100000, 15000, 2000, 4000)$ matched to the empirical capacity magnitudes
of the mathematical sciences pipeline. -/
def baselineInitialState : PipelineState :=
  ⟨100000, 15000, 2000, 4000⟩

/-- Unfolding equation for `baselineInitialState`. -/
theorem baselineInitialState_def :
    baselineInitialState = ⟨100000, 15000, 2000, 4000⟩ := rfl

/-- Undergraduate stock `100000` of `baselineInitialState`. -/
@[simp, grind =]
theorem baselineInitialState_undergrad : baselineInitialState.undergrad = 100000 := rfl

/-- Graduate stock `15000` of `baselineInitialState`. -/
@[simp, grind =]
theorem baselineInitialState_grad : baselineInitialState.grad = 15000 := rfl

/-- Postdoctoral stock `2000` of `baselineInitialState`. -/
@[simp, grind =]
theorem baselineInitialState_postdoc : baselineInitialState.postdoc = 2000 := rfl

/-- Faculty stock `4000` of `baselineInitialState`. -/
@[simp, grind =]
theorem baselineInitialState_faculty : baselineInitialState.faculty = 4000 := rfl

/-- Constant annual undergraduate entrant inflow $B(t) = 25000$ at national baseline scale. -/
def baselineInflow : ℕ → ℝ :=
  fun _ ↦ 25000

/-- Unfolding equation for `baselineInflow`. -/
theorem baselineInflow_def : baselineInflow = fun _ ↦ 25000 := rfl

/-- Evaluation of `baselineInflow` at year `t`. -/
@[simp, grind =]
theorem baselineInflow_apply (t : ℕ) : baselineInflow t = 25000 := rfl

/-- Joint empirical well-posedness and accumulation verification on
`(baselineRates, defaultBaselineCapacity, baselineInflow, baselineInitialState)`: every hypothesis
of positivity and boundedness holds simultaneously, the unconstrained trajectory stays in
`feasibleRegion` for all $t \ge 0$ and is norm-bounded in `EuclideanSpace ℝ (Fin 4)`, and both
postdoctoral and faculty stocks strictly accumulate at $t = 0$. -/
theorem baseline_joint_wellPosed :
    baselineInitialState ∈ feasibleRegion ∧
      (∀ t, 0 ≤ baselineInflow t) ∧
      (∀ t, baselineInflow t ≤ 25000) ∧
      baselineRates.gU + baselineRates.aU ≤ 1 ∧
      baselineRates.gG + baselineRates.aG ≤ 1 ∧
      defaultBaselineCapacity.pPFMax + baselineRates.aP ≤ 1 ∧
      (∀ t, defaultBaselineCapacity.pPF
        (unconstrainedTrajectory baselineRates defaultBaselineCapacity.pUG
          defaultBaselineCapacity.pPF baselineInflow baselineInitialState t).faculty +
          baselineRates.aP ≤ 1) ∧
      0 < baselineRates.gU + baselineRates.aU ∧
      0 < baselineRates.gG + baselineRates.aG ∧
      0 < baselineRates.aP ∧
      0 < baselineRates.aF ∧
      (∀ t, unconstrainedTrajectory baselineRates defaultBaselineCapacity.pUG
        defaultBaselineCapacity.pPF baselineInflow baselineInitialState t ∈ feasibleRegion) ∧
      Bornology.IsBounded
        (Set.range fun t ↦
          (unconstrainedTrajectory baselineRates defaultBaselineCapacity.pUG
            defaultBaselineCapacity.pPF baselineInflow baselineInitialState t).toEuclidean) ∧
      0 < postdocIncrement baselineRates defaultBaselineCapacity.pUG
        defaultBaselineCapacity.pPF baselineInflow baselineInitialState 0 ∧
      0 < facultyIncrement baselineRates defaultBaselineCapacity.pUG
        defaultBaselineCapacity.pPF baselineInflow baselineInitialState 0 := by
  have hx₀ : baselineInitialState ∈ feasibleRegion := by
    rw [mem_feasibleRegion_iff]
    norm_num
  have hB_nonneg : ∀ t, 0 ≤ baselineInflow t := fun t ↦ by
    rw [baselineInflow_apply]
    norm_num
  have hB_le : ∀ t, baselineInflow t ≤ 25000 := fun t ↦ by
    rw [baselineInflow_apply]
  have hgUaU_le : baselineRates.gU + baselineRates.aU ≤ 1 := by
    rw [baselineRates_gU, baselineRates_aU]
    norm_num
  have hgGaG_le : baselineRates.gG + baselineRates.aG ≤ 1 := by
    rw [baselineRates_gG, baselineRates_aG]
    norm_num
  have hpPFMax_aP : defaultBaselineCapacity.pPFMax + baselineRates.aP ≤ 1 := by
    rw [defaultBaselineCapacity_pPFMax, baselineRates_aP]
    norm_num
  have hgUaU_pos : 0 < baselineRates.gU + baselineRates.aU := by
    rw [baselineRates_gU, baselineRates_aU]
    norm_num
  have hgGaG_pos : 0 < baselineRates.gG + baselineRates.aG := by
    rw [baselineRates_gG, baselineRates_aG]
    norm_num
  have haP_pos : 0 < baselineRates.aP := by
    rw [baselineRates_aP]
    norm_num
  have haF_pos : 0 < baselineRates.aF := by
    rw [baselineRates_aF]
    norm_num
  have hfeas : ∀ t, unconstrainedTrajectory baselineRates defaultBaselineCapacity.pUG
      defaultBaselineCapacity.pPF baselineInflow baselineInitialState t ∈ feasibleRegion :=
    CapacityScales.unconstrainedTrajectory_mem_feasibleRegion baselineRates
      defaultBaselineCapacity hx₀ hB_nonneg hgUaU_le hgGaG_le hpPFMax_aP
  have hpPF_aP : ∀ t, defaultBaselineCapacity.pPF
      (unconstrainedTrajectory baselineRates defaultBaselineCapacity.pUG
        defaultBaselineCapacity.pPF baselineInflow baselineInitialState t).faculty +
        baselineRates.aP ≤ 1 :=
    fun t ↦ (add_le_add (defaultBaselineCapacity.pPF_le_pPFMax
      (mem_feasibleRegion_iff.mp (hfeas t)).2.2.2) le_rfl).trans hpPFMax_aP
  have hbdd : Bornology.IsBounded
      (Set.range fun t ↦
        (unconstrainedTrajectory baselineRates defaultBaselineCapacity.pUG
          defaultBaselineCapacity.pPF baselineInflow baselineInitialState t).toEuclidean) :=
    CapacityScales.isBounded_range_unconstrainedTrajectory baselineRates defaultBaselineCapacity
      hx₀ hB_nonneg hB_le hgUaU_le hgGaG_le hpPF_aP hgUaU_pos hgGaG_pos haP_pos haF_pos
  have hΔP : 0 < postdocIncrement baselineRates defaultBaselineCapacity.pUG
      defaultBaselineCapacity.pPF baselineInflow baselineInitialState 0 := by
    rw [postdocIncrement_pos_iff, unconstrainedTrajectory_zero, baselineInitialState_faculty,
      baselineInitialState_postdoc, baselineInitialState_grad, CapacityScales.pPF_eq,
      defaultBaselineCapacity_pPFMax, defaultBaselineCapacity_αF, defaultBaselineCapacity_KF,
      baselineRates_aP, baselineRates_pGP, baselineRates_gG]
    norm_num
  have hΔF : 0 < facultyIncrement baselineRates defaultBaselineCapacity.pUG
      defaultBaselineCapacity.pPF baselineInflow baselineInitialState 0 := by
    rw [facultyIncrement_pos_iff, unconstrainedTrajectory_zero, baselineInitialState_faculty,
      baselineInitialState_postdoc, baselineInitialState_grad, CapacityScales.pPF_eq,
      defaultBaselineCapacity_pPFMax, defaultBaselineCapacity_αF, defaultBaselineCapacity_KF,
      baselineRates_aF, baselineRates_pGF, baselineRates_gG]
    norm_num
  exact ⟨hx₀, hB_nonneg, hB_le, hgUaU_le, hgGaG_le, hpPFMax_aP, hpPF_aP,
    hgUaU_pos, hgGaG_pos, haP_pos, haF_pos, hfeas, hbdd, hΔP, hΔF⟩

/-- Sharpness of the positive undergraduate exit hypothesis $g^U + a^U > 0$ for boundedness: when
$g^U = 0$ and $a^U = 0$, any constant positive entrant inflow $B(t) = b > 0$ drives the
undergraduate stock sequence unboundedly above. -/
theorem not_bddAbove_range_unconstrainedTrajectory_undergrad_of_zero_exit
    (r : PipelineRates) (pUG pPF : ℝ → ℝ) {b : ℝ} (x₀ : PipelineState)
    (hgU : r.gU = 0) (haU : r.aU = 0) (hb : 0 < b) :
    ¬ BddAbove
      (Set.range fun t ↦ (unconstrainedTrajectory r pUG pPF (fun _ ↦ b) x₀ t).undergrad) := by
  have heq : (fun t ↦ (unconstrainedTrajectory r pUG pPF (fun _ ↦ b) x₀ t).undergrad) =
      Dynamics.Compartmental.affineIterate 1 b x₀.undergrad := by
    ext t
    induction t with
    | zero => rw [unconstrainedTrajectory_zero, Dynamics.Compartmental.affineIterate_zero]
    | succ t ih =>
      rw [unconstrainedTrajectory_succ_undergrad, hgU, haU, ih,
        Dynamics.Compartmental.affineIterate_succ]
      ring
  rw [heq]
  exact Dynamics.Compartmental.not_bddAbove_range_affineIterate_one_of_pos hb x₀.undergrad

/-- Sharpness of the sub-unit postdoctoral outflow hypothesis $p^{PF}(F) + a^P \le 1$ for
positivity: when $1 < p^{PF}(F) + a^P$, $G = 0$, and $P > 0$, a single `unconstrainedStep` sends
the postdoctoral stock strictly below zero. -/
theorem unconstrainedStep_postdoc_neg_of_gt_one (r : PipelineRates) (pUG : ℝ → ℝ)
    {pPF : ℝ → ℝ} (Bt : ℝ) {s : PipelineState}
    (hpPF_aP : 1 < pPF s.faculty + r.aP) (hG : s.grad = 0) (hP : 0 < s.postdoc) :
    (unconstrainedStep r pUG pPF Bt s).postdoc < 0 := by
  rw [unconstrainedStep_postdoc, hG, mul_zero, add_zero]
  have hneg : 1 - pPF s.faculty - r.aP < 0 := by linarith
  exact mul_neg_of_neg_of_pos hneg hP

/-- Under $1 < p^{PF}(F) + a^P$, $G = 0$, and $P > 0$, `unconstrainedStep` leaves `feasibleRegion`
in a single time step. -/
theorem unconstrainedStep_notMem_feasibleRegion_of_gt_one (r : PipelineRates) (pUG : ℝ → ℝ)
    {pPF : ℝ → ℝ} (Bt : ℝ) {s : PipelineState}
    (hpPF_aP : 1 < pPF s.faculty + r.aP) (hG : s.grad = 0) (hP : 0 < s.postdoc) :
    unconstrainedStep r pUG pPF Bt s ∉ feasibleRegion := by
  rw [mem_feasibleRegion_iff]
  rintro ⟨_, _, hP', _⟩
  exact (unconstrainedStep_postdoc_neg_of_gt_one r pUG Bt hpPF_aP hG hP).not_ge hP'

end Papers.arxiv_2602_12188
