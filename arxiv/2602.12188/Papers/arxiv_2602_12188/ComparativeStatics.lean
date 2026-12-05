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
public import Papers.arxiv_2602_12188.VacancyDefs
public import Papers.arxiv_2602_12188.VacancyDynamics

/-!
# Parameter Comparative Statics and Calibrated Baseline Congestion

This module formalizes the parameter sensitivity comparative statics (Subsection 2.5 and
Section 3) and the calibrated baseline congestion benchmark for the discrete-time mathematical
sciences academic pipeline model of Babasola et al. (`arXiv:2602.12188v1`):

1. **Beverton–Holt transition intensity comparative statics**:
   `Papers.arxiv_2602_12188.CapacityScales.pPF_le_pPF` establishes joint monotonicity of the
   postdoctoral-to-faculty transition intensity $p^{PF}(F)$ with respect to the maximum transition
   probability $p^{PF}_{\max}$, inverse competition intensity $\alpha^F$, and faculty capacity
   scale $K_F$, specialized to individual parameter variations in `CapacityScales.pPF_le_of_αF_le`,
   `CapacityScales.pPF_le_of_pPFMax_le`, and `CapacityScales.pPF_le_of_KF_le`.
2. **State monotonicity of candidate supplies and market pressure**:
   `Papers.arxiv_2602_12188.directCandidates_monotone`,
   `Papers.arxiv_2602_12188.postdocCandidates_monotone`,
   `Papers.arxiv_2602_12188.totalCandidates_monotone_grad`,
   `Papers.arxiv_2602_12188.totalCandidates_monotone_postdoc`,
   `Papers.arxiv_2602_12188.marketPressure_monotone_grad`, and
   `Papers.arxiv_2602_12188.marketPressure_monotone_postdoc` show that direct, postdoctoral, and
   combined candidate supplies as well as candidate-to-vacancy market pressure increase
   monotonically
   with upstream graduate and postdoctoral stocks.
3. **Structural, attrition, and graduate-placement comparative statics**:
   `Papers.arxiv_2602_12188.marketPressure_le_of_aF_le` and
   `Papers.arxiv_2602_12188.totalHires_le_of_aF_le` capture the effect of faculty exit rate $a^F$;
   `Papers.arxiv_2602_12188.marketPressure_le_of_αF_le`,
   `Papers.arxiv_2602_12188.marketPressure_le_of_pPFMax_le`, and
   `Papers.arxiv_2602_12188.marketPressure_le_of_KF_le` propagate hiring-throughput parameters to
   market pressure; `Papers.arxiv_2602_12188.vacancyLimitedStep_postdoc_le_of_aP_le` and
   `Papers.arxiv_2602_12188.vacancyLimitedStep_postdoc_le_of_pGP_le` characterize one-step
   postdoctoral stock sensitivity to postdoctoral attrition $a^P$ and graduate-to-postdoc placement
   $p^{GP}$; and `Papers.arxiv_2602_12188.directCandidates_le_of_pGF_le`,
   `Papers.arxiv_2602_12188.totalCandidates_le_of_pGF_le`,
   `Papers.arxiv_2602_12188.marketPressure_le_of_pGF_le`, and
   `Papers.arxiv_2602_12188.totalHires_le_of_pGF_le` characterize sensitivity to direct
   graduate-to-faculty placement $p^{GF}$.
4. **Calibrated baseline boundedness and congestion benchmark**:
   `Papers.arxiv_2602_12188.isBounded_range_baseline_vacancyLimitedTrajectory` proves global
   Euclidean boundedness of every baseline downstream trajectory under bounded graduate inflows,
   and `Papers.arxiv_2602_12188.baseline_vacancy_congestion` verifies oversubscribed market
   pressure ($3.2$ candidates per opening), frozen faculty replacement, strict postdoctoral
   rationing, and strict postdoctoral accumulation at the calibrated baseline parameters.

## Main declarations

- `Papers.arxiv_2602_12188.CapacityScales.pPF_le_pPF`,
  `Papers.arxiv_2602_12188.CapacityScales.pPF_le_of_αF_le`,
  `Papers.arxiv_2602_12188.CapacityScales.pPF_le_of_pPFMax_le`,
  `Papers.arxiv_2602_12188.CapacityScales.pPF_le_of_KF_le`: comparative statics of `pPF`.
- `Papers.arxiv_2602_12188.directCandidates_monotone`,
  `Papers.arxiv_2602_12188.postdocCandidates_monotone`,
  `Papers.arxiv_2602_12188.totalCandidates_monotone_grad`,
  `Papers.arxiv_2602_12188.totalCandidates_monotone_postdoc`,
  `Papers.arxiv_2602_12188.marketPressure_monotone_grad`,
  `Papers.arxiv_2602_12188.marketPressure_monotone_postdoc`: state-stock monotonicity of
  candidate supplies and market pressure.
- `Papers.arxiv_2602_12188.marketPressure_le_of_aF_le`,
  `Papers.arxiv_2602_12188.totalHires_le_of_aF_le`,
  `Papers.arxiv_2602_12188.marketPressure_le_of_αF_le`,
  `Papers.arxiv_2602_12188.marketPressure_le_of_pPFMax_le`,
  `Papers.arxiv_2602_12188.marketPressure_le_of_KF_le`,
  `Papers.arxiv_2602_12188.vacancyLimitedStep_postdoc_le_of_aP_le`,
  `Papers.arxiv_2602_12188.vacancyLimitedStep_postdoc_le_of_pGP_le`,
  `Papers.arxiv_2602_12188.directCandidates_le_of_pGF_le`,
  `Papers.arxiv_2602_12188.totalCandidates_le_of_pGF_le`,
  `Papers.arxiv_2602_12188.marketPressure_le_of_pGF_le`,
  `Papers.arxiv_2602_12188.totalHires_le_of_pGF_le`: parameter comparative statics.
- `Papers.arxiv_2602_12188.isBounded_range_baseline_vacancyLimitedTrajectory`,
  `Papers.arxiv_2602_12188.baseline_vacancy_congestion`: calibrated baseline trajectory
  boundedness and concrete vacancy-congestion benchmark.

## Source correspondence

Corresponds to `arXiv:2602.12188v1` (`main.tex`):
- `\label{sec2}` (Subsection 2.5 — parameter sensitivity and comparative statics):
  `CapacityScales.pPF_le_pPF`, `CapacityScales.pPF_le_of_αF_le`,
  `CapacityScales.pPF_le_of_pPFMax_le`, `CapacityScales.pPF_le_of_KF_le`,
  `directCandidates_monotone`, `postdocCandidates_monotone`, `totalCandidates_monotone_grad`,
  `totalCandidates_monotone_postdoc`, `marketPressure_monotone_grad`,
  `marketPressure_monotone_postdoc`.
- `\label{sec3}`, `\label{tab:baseline-params}` (Results — local sensitivity to
  $\alpha^F$, $a^P$, $a^F$, $p^{PF}_{\max}$, $K_F$, $p^{GF}$, $p^{GP}$, and baseline calibration):
  `marketPressure_le_of_aF_le`, `totalHires_le_of_aF_le`, `marketPressure_le_of_αF_le`,
  `marketPressure_le_of_pPFMax_le`, `marketPressure_le_of_KF_le`,
  `vacancyLimitedStep_postdoc_le_of_aP_le`, `vacancyLimitedStep_postdoc_le_of_pGP_le`,
  `directCandidates_le_of_pGF_le`, `totalCandidates_le_of_pGF_le`,
  `marketPressure_le_of_pGF_le`, `totalHires_le_of_pGF_le`,
  `isBounded_range_baseline_vacancyLimitedTrajectory`, `baseline_vacancy_congestion`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_12188

open PaperLib

/-! ### Beverton–Holt Transition Intensity Comparative Statics -/

/-- Joint comparative statics for `CapacityScales.pPF`: for $F \ge 0$, larger maximum transition
intensity $p^{PF}_{\max}$, weaker competition $\alpha^F$, and larger faculty capacity scale $K_F$
each increase `pPF F`. -/
theorem CapacityScales.pPF_le_pPF {c₁ c₂ : CapacityScales} {F : ℝ}
    (hpPFMax : c₁.pPFMax ≤ c₂.pPFMax) (hαF : c₂.αF ≤ c₁.αF) (hKF : c₁.KF ≤ c₂.KF)
    (hF : 0 ≤ F) :
    c₁.pPF F ≤ c₂.pPF F := by
  rw [c₁.pPF_def, c₂.pPF_def]
  have h1 : Dynamics.Compartmental.bevertonHolt c₁.pPFMax c₁.αF c₁.KF F ≤
      Dynamics.Compartmental.bevertonHolt c₂.pPFMax c₁.αF c₁.KF F :=
    Dynamics.Compartmental.bevertonHolt_monotone_rate c₁.αF_nonneg c₁.KF_pos hF hpPFMax
  have h2 : Dynamics.Compartmental.bevertonHolt c₂.pPFMax c₁.αF c₁.KF F ≤
      Dynamics.Compartmental.bevertonHolt c₂.pPFMax c₂.αF c₁.KF F :=
    Dynamics.Compartmental.bevertonHolt_antitoneOn_competition
      c₂.pPFMax_nonneg c₁.KF_pos hF c₂.αF_nonneg c₁.αF_nonneg hαF
  have h3 : Dynamics.Compartmental.bevertonHolt c₂.pPFMax c₂.αF c₁.KF F ≤
      Dynamics.Compartmental.bevertonHolt c₂.pPFMax c₂.αF c₂.KF F :=
    Dynamics.Compartmental.bevertonHolt_monotoneOn_capacity
      c₂.pPFMax_nonneg c₂.αF_nonneg hF c₁.KF_pos c₂.KF_pos hKF
  exact (h1.trans h2).trans h3

/-- Comparative statics in competition strength $\alpha^F$: holding $p^{PF}_{\max}$ and $K_F$
fixed, stronger faculty competition ($\alpha^F_1 \le \alpha^F_2$) reduces `pPF F` for $F \ge 0$. -/
theorem CapacityScales.pPF_le_of_αF_le {c₁ c₂ : CapacityScales} {F : ℝ}
    (hpPFMax : c₁.pPFMax = c₂.pPFMax) (hKF : c₁.KF = c₂.KF) (hαF : c₁.αF ≤ c₂.αF)
    (hF : 0 ≤ F) :
    c₂.pPF F ≤ c₁.pPF F :=
  CapacityScales.pPF_le_pPF hpPFMax.symm.le hαF hKF.symm.le hF

/-- Comparative statics in maximum transition intensity $p^{PF}_{\max}$: holding $\alpha^F$ and
$K_F$ fixed, higher $p^{PF}_{\max}$ increases `pPF F` for $F \ge 0$. -/
theorem CapacityScales.pPF_le_of_pPFMax_le {c₁ c₂ : CapacityScales} {F : ℝ}
    (hαF : c₁.αF = c₂.αF) (hKF : c₁.KF = c₂.KF) (hpPFMax : c₁.pPFMax ≤ c₂.pPFMax)
    (hF : 0 ≤ F) :
    c₁.pPF F ≤ c₂.pPF F :=
  CapacityScales.pPF_le_pPF hpPFMax hαF.symm.le hKF.le hF

/-- Comparative statics in faculty capacity scale $K_F$: holding $p^{PF}_{\max}$ and $\alpha^F$
fixed, a larger faculty capacity scale ($K_{F,1} \le K_{F,2}$) increases `pPF F` for $F \ge 0$. -/
theorem CapacityScales.pPF_le_of_KF_le {c₁ c₂ : CapacityScales} {F : ℝ}
    (hpPFMax : c₁.pPFMax = c₂.pPFMax) (hαF : c₁.αF = c₂.αF) (hKF : c₁.KF ≤ c₂.KF)
    (hF : 0 ≤ F) :
    c₁.pPF F ≤ c₂.pPF F :=
  CapacityScales.pPF_le_pPF hpPFMax.le hαF.symm.le hKF hF

/-! ### State Monotonicity of Candidate Supplies and Market Pressure -/

/-- Direct graduate faculty candidate supply `directCandidates r` is monotone in graduate stock. -/
theorem directCandidates_monotone (r : PipelineRates) : Monotone (directCandidates r) := by
  intro G₁ G₂ hG
  rw [directCandidates_def, directCandidates_def]
  exact mul_le_mul_of_nonneg_left hG (mul_nonneg r.pGF_nonneg r.gG_nonneg)

/-- When `0 ≤ pPF F`, postdoctoral faculty candidate supply `postdocCandidates pPF F` is monotone
in postdoctoral stock. -/
theorem postdocCandidates_monotone {pPF : ℝ → ℝ} {F : ℝ} (hpPF : 0 ≤ pPF F) :
    Monotone (postdocCandidates pPF F) := by
  intro P₁ P₂ hP
  rw [postdocCandidates_def, postdocCandidates_def]
  exact mul_le_mul_of_nonneg_left hP hpPF

/-- Combined faculty candidate supply `totalCandidates` is monotone with respect to graduate stock
`G`. -/
theorem totalCandidates_monotone_grad (r : PipelineRates) (pPF : ℝ → ℝ) (P F : ℝ) :
    Monotone fun G ↦ totalCandidates r pPF G P F := by
  intro G₁ G₂ hG
  dsimp only
  rw [totalCandidates_def, totalCandidates_def]
  exact add_le_add_left (directCandidates_monotone r hG) (postdocCandidates pPF F P)

/-- When `0 ≤ pPF F`, combined faculty candidate supply `totalCandidates` is monotone with respect
to postdoctoral stock `P`. -/
theorem totalCandidates_monotone_postdoc (r : PipelineRates) {pPF : ℝ → ℝ} (G : ℝ) {F : ℝ}
    (hpPF : 0 ≤ pPF F) :
    Monotone fun P ↦ totalCandidates r pPF G P F := by
  intro P₁ P₂ hP
  dsimp only
  rw [totalCandidates_def, totalCandidates_def]
  exact add_le_add_right (postdocCandidates_monotone hpPF hP) (directCandidates r G)

/-- Under positive faculty vacancies ($V_t > 0$), `marketPressure` is monotone with respect to
graduate stock `G`. -/
theorem marketPressure_monotone_grad {r : PipelineRates} (pPF : ℝ → ℝ) (P : ℝ) {F : ℝ}
    (hV : 0 < vacancies r F) :
    Monotone fun G ↦ marketPressure r pPF G P F := by
  intro G₁ G₂ hG
  dsimp only
  rw [marketPressure_def, marketPressure_def]
  exact div_le_div_of_nonneg_right (totalCandidates_monotone_grad r pPF P F hG) hV.le

/-- Under positive faculty vacancies ($V_t > 0$) and `0 ≤ pPF F`, `marketPressure` is monotone
with respect to postdoctoral stock `P`. -/
theorem marketPressure_monotone_postdoc {r : PipelineRates} {pPF : ℝ → ℝ} (G : ℝ) {F : ℝ}
    (hV : 0 < vacancies r F) (hpPF : 0 ≤ pPF F) :
    Monotone fun P ↦ marketPressure r pPF G P F := by
  intro P₁ P₂ hP
  dsimp only
  rw [marketPressure_def, marketPressure_def]
  exact div_le_div_of_nonneg_right (totalCandidates_monotone_postdoc r G hpPF hP) hV.le

/-! ### Structural, Attrition, and Graduate-Placement Comparative Statics -/

/-- Comparative statics in faculty exit probability $a^F$: holding graduate completion and direct
placement probabilities fixed on a feasible state with $F > 0$ and $a^F_1 > 0$, slower faculty
turnover ($a^F_1 \le a^F_2$) yields higher market pressure. -/
theorem marketPressure_le_of_aF_le {r₁ r₂ : PipelineRates} {pPF : ℝ → ℝ} {G P F : ℝ}
    (hpGF : r₁.pGF = r₂.pGF) (hgG : r₁.gG = r₂.gG) (haF_pos : 0 < r₁.aF)
    (haF : r₁.aF ≤ r₂.aF) (hG : 0 ≤ G) (hP : 0 ≤ P) (hF : 0 < F) (hpPF : 0 ≤ pPF F) :
    marketPressure r₂ pPF G P F ≤ marketPressure r₁ pPF G P F := by
  have hC_eq : totalCandidates r₁ pPF G P F = totalCandidates r₂ pPF G P F := by
    rw [totalCandidates_def, totalCandidates_def, directCandidates_def, directCandidates_def,
      hpGF, hgG]
  have hC_nonneg : 0 ≤ totalCandidates r₁ pPF G P F :=
    totalCandidates_nonneg r₁ F hG hP hpPF
  have hV₁_pos : 0 < vacancies r₁ F := vacancies_pos haF_pos hF
  have hV_le : vacancies r₁ F ≤ vacancies r₂ F := by
    rw [vacancies_def, vacancies_def]
    exact mul_le_mul_of_nonneg_right haF hF.le
  rw [marketPressure_def, marketPressure_def, ← hC_eq]
  exact div_le_div_of_nonneg_left hC_nonneg hV₁_pos hV_le

/-- Comparative statics in faculty exit probability $a^F$ for realized hires: holding graduate
completion and direct placement probabilities fixed with $F \ge 0$, higher faculty turnover
($a^F_1 \le a^F_2$) increases realized faculty hires `totalHires`. -/
theorem totalHires_le_of_aF_le {r₁ r₂ : PipelineRates} {pPF : ℝ → ℝ} {G P F : ℝ}
    (hpGF : r₁.pGF = r₂.pGF) (hgG : r₁.gG = r₂.gG) (haF : r₁.aF ≤ r₂.aF) (hF : 0 ≤ F) :
    totalHires r₁ pPF G P F ≤ totalHires r₂ pPF G P F := by
  have hC_eq : directCandidates r₁ G + postdocCandidates pPF F P =
      directCandidates r₂ G + postdocCandidates pPF F P := by
    rw [directCandidates_def, directCandidates_def, hpGF, hgG]
  have hV_le : vacancies r₁ F ≤ vacancies r₂ F := by
    rw [vacancies_def, vacancies_def]
    exact mul_le_mul_of_nonneg_right haF hF
  rw [totalHires_eq, totalHires_eq, hC_eq]
  exact min_le_min_right _ hV_le

/-- Comparative statics of `marketPressure` in competition strength $\alpha^F$: holding
$p^{PF}_{\max}$ and $K_F$ fixed with $P \ge 0$ and $F \ge 0$, stronger faculty competition
($\alpha^F_1 \le \alpha^F_2$) reduces candidate-to-vacancy market pressure. -/
theorem marketPressure_le_of_αF_le (r : PipelineRates) {c₁ c₂ : CapacityScales} (G : ℝ)
    {P F : ℝ} (hpPFMax : c₁.pPFMax = c₂.pPFMax) (hKF : c₁.KF = c₂.KF) (hαF : c₁.αF ≤ c₂.αF)
    (hP : 0 ≤ P) (hF : 0 ≤ F) :
    marketPressure r c₂.pPF G P F ≤ marketPressure r c₁.pPF G P F := by
  have hpPF_le : c₂.pPF F ≤ c₁.pPF F :=
    CapacityScales.pPF_le_of_αF_le hpPFMax hKF hαF hF
  have hC_le : totalCandidates r c₂.pPF G P F ≤ totalCandidates r c₁.pPF G P F := by
    rw [totalCandidates_def, totalCandidates_def, postdocCandidates_def, postdocCandidates_def]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hpPF_le hP) (directCandidates r G)
  rw [marketPressure_def, marketPressure_def]
  exact div_le_div_of_nonneg_right hC_le (vacancies_nonneg r hF)

/-- Comparative statics of `marketPressure` in maximum transition intensity $p^{PF}_{\max}$:
holding $\alpha^F$ and $K_F$ fixed with $P \ge 0$ and $F \ge 0$, higher $p^{PF}_{\max}$ increases
candidate-to-vacancy market pressure. -/
theorem marketPressure_le_of_pPFMax_le (r : PipelineRates) {c₁ c₂ : CapacityScales} (G : ℝ)
    {P F : ℝ} (hαF : c₁.αF = c₂.αF) (hKF : c₁.KF = c₂.KF) (hpPFMax : c₁.pPFMax ≤ c₂.pPFMax)
    (hP : 0 ≤ P) (hF : 0 ≤ F) :
    marketPressure r c₁.pPF G P F ≤ marketPressure r c₂.pPF G P F := by
  have hpPF_le : c₁.pPF F ≤ c₂.pPF F :=
    CapacityScales.pPF_le_of_pPFMax_le hαF hKF hpPFMax hF
  have hC_le : totalCandidates r c₁.pPF G P F ≤ totalCandidates r c₂.pPF G P F := by
    rw [totalCandidates_def, totalCandidates_def, postdocCandidates_def, postdocCandidates_def]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hpPF_le hP) (directCandidates r G)
  rw [marketPressure_def, marketPressure_def]
  exact div_le_div_of_nonneg_right hC_le (vacancies_nonneg r hF)

/-- Comparative statics of `marketPressure` in faculty capacity scale $K_F$: holding
$p^{PF}_{\max}$ and $\alpha^F$ fixed with $P \ge 0$ and $F \ge 0$, a larger faculty capacity scale
($K_{F,1} \le K_{F,2}$) increases candidate-to-vacancy market pressure. -/
theorem marketPressure_le_of_KF_le (r : PipelineRates) {c₁ c₂ : CapacityScales} (G : ℝ)
    {P F : ℝ} (hpPFMax : c₁.pPFMax = c₂.pPFMax) (hαF : c₁.αF = c₂.αF) (hKF : c₁.KF ≤ c₂.KF)
    (hP : 0 ≤ P) (hF : 0 ≤ F) :
    marketPressure r c₁.pPF G P F ≤ marketPressure r c₂.pPF G P F := by
  have hpPF_le : c₁.pPF F ≤ c₂.pPF F :=
    CapacityScales.pPF_le_of_KF_le hpPFMax hαF hKF hF
  have hC_le : totalCandidates r c₁.pPF G P F ≤ totalCandidates r c₂.pPF G P F := by
    rw [totalCandidates_def, totalCandidates_def, postdocCandidates_def, postdocCandidates_def]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hpPF_le hP) (directCandidates r G)
  rw [marketPressure_def, marketPressure_def]
  exact div_le_div_of_nonneg_right hC_le (vacancies_nonneg r hF)

/-- Comparative statics of one-step postdoctoral stock in postdoctoral exit probability $a^P$:
holding graduate placement, completion, and faculty exit rates fixed on a state with $P \ge 0$,
a higher postdoctoral exit probability ($a^P_1 \le a^P_2$) lowers next-step postdoctoral stock. -/
theorem vacancyLimitedStep_postdoc_le_of_aP_le {r₁ r₂ : PipelineRates} (pPF : ℝ → ℝ) (Gt : ℝ)
    {d : DownstreamState} (hpGP : r₁.pGP = r₂.pGP) (hpGF : r₁.pGF = r₂.pGF)
    (hgG : r₁.gG = r₂.gG) (haF : r₁.aF = r₂.aF) (haP : r₁.aP ≤ r₂.aP) (hdP : 0 ≤ d.postdoc) :
    (vacancyLimitedStep r₂ pPF Gt d).postdoc ≤ (vacancyLimitedStep r₁ pPF Gt d).postdoc := by
  have hhires_eq : postdocHires r₁ pPF Gt d.postdoc d.faculty =
      postdocHires r₂ pPF Gt d.postdoc d.faculty := by
    rw [postdocHires_def, postdocHires_def, vacancies_def, vacancies_def, directCandidates_def,
      directCandidates_def, haF, hpGF, hgG]
  have haP_mul : r₁.aP * d.postdoc ≤ r₂.aP * d.postdoc :=
    mul_le_mul_of_nonneg_right haP hdP
  rw [vacancyLimitedStep_postdoc, vacancyLimitedStep_postdoc, ← hhires_eq, hpGP, hgG]
  linarith

/-- Comparative statics of one-step postdoctoral stock in graduate-to-postdoc placement fraction
$p^{GP}$: holding completion, direct placement, and exit probabilities fixed with $G_t \ge 0$, a
larger graduate-to-postdoc placement fraction ($p^{GP}_1 \le p^{GP}_2$) increases next-step
postdoctoral stock. -/
theorem vacancyLimitedStep_postdoc_le_of_pGP_le {r₁ r₂ : PipelineRates} (pPF : ℝ → ℝ)
    {Gt : ℝ} (d : DownstreamState) (hpGF : r₁.pGF = r₂.pGF) (hgG : r₁.gG = r₂.gG)
    (haP : r₁.aP = r₂.aP) (haF : r₁.aF = r₂.aF) (hpGP : r₁.pGP ≤ r₂.pGP) (hGt : 0 ≤ Gt) :
    (vacancyLimitedStep r₁ pPF Gt d).postdoc ≤ (vacancyLimitedStep r₂ pPF Gt d).postdoc := by
  have hhires_eq : postdocHires r₁ pPF Gt d.postdoc d.faculty =
      postdocHires r₂ pPF Gt d.postdoc d.faculty := by
    rw [postdocHires_def, postdocHires_def, vacancies_def, vacancies_def, directCandidates_def,
      directCandidates_def, haF, hpGF, hgG]
  have hinflow_le : r₁.pGP * r₂.gG * Gt ≤ r₂.pGP * r₂.gG * Gt :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpGP r₂.gG_nonneg) hGt
  rw [vacancyLimitedStep_postdoc, vacancyLimitedStep_postdoc, ← hhires_eq, hgG, haP]
  linarith

/-- Comparative statics of `directCandidates` in direct graduate-to-faculty placement fraction
$p^{GF}$: holding $g^G$ fixed with $G \ge 0$, larger $p^{GF}$ ($p^{GF}_1 \le p^{GF}_2$) increases
direct faculty candidate supply. -/
theorem directCandidates_le_of_pGF_le {r₁ r₂ : PipelineRates} {G : ℝ}
    (hgG : r₁.gG = r₂.gG) (hpGF : r₁.pGF ≤ r₂.pGF) (hG : 0 ≤ G) :
    directCandidates r₁ G ≤ directCandidates r₂ G := by
  rw [directCandidates_def, directCandidates_def, hgG]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpGF r₂.gG_nonneg) hG

/-- Comparative statics of `totalCandidates` in direct graduate-to-faculty placement fraction
$p^{GF}$: holding $g^G$ fixed with $G \ge 0$, larger $p^{GF}$ ($p^{GF}_1 \le p^{GF}_2$) increases
combined faculty candidate supply. -/
theorem totalCandidates_le_of_pGF_le {r₁ r₂ : PipelineRates} (pPF : ℝ → ℝ) {G : ℝ} (P F : ℝ)
    (hgG : r₁.gG = r₂.gG) (hpGF : r₁.pGF ≤ r₂.pGF) (hG : 0 ≤ G) :
    totalCandidates r₁ pPF G P F ≤ totalCandidates r₂ pPF G P F := by
  rw [totalCandidates_def, totalCandidates_def]
  exact add_le_add_left (directCandidates_le_of_pGF_le hgG hpGF hG) (postdocCandidates pPF F P)

/-- Comparative statics of `marketPressure` in direct graduate-to-faculty placement fraction
$p^{GF}$: holding $g^G$ and $a^F$ fixed with $G \ge 0$ and $F \ge 0$, larger $p^{GF}$
($p^{GF}_1 \le p^{GF}_2$) increases candidate-to-vacancy market pressure. -/
theorem marketPressure_le_of_pGF_le {r₁ r₂ : PipelineRates} (pPF : ℝ → ℝ) {G : ℝ} (P : ℝ)
    {F : ℝ} (hgG : r₁.gG = r₂.gG) (haF : r₁.aF = r₂.aF) (hpGF : r₁.pGF ≤ r₂.pGF)
    (hG : 0 ≤ G) (hF : 0 ≤ F) :
    marketPressure r₁ pPF G P F ≤ marketPressure r₂ pPF G P F := by
  have hV_eq : vacancies r₁ F = vacancies r₂ F := by
    rw [vacancies_def, vacancies_def, haF]
  rw [marketPressure_def, marketPressure_def, hV_eq]
  exact div_le_div_of_nonneg_right
    (totalCandidates_le_of_pGF_le pPF P F hgG hpGF hG) (vacancies_nonneg r₂ hF)

/-- Comparative statics of realized hires `totalHires` in direct graduate-to-faculty placement
fraction $p^{GF}$: holding $g^G$ and $a^F$ fixed with $G \ge 0$, larger $p^{GF}$
($p^{GF}_1 \le p^{GF}_2$) increases realized faculty hires. -/
theorem totalHires_le_of_pGF_le {r₁ r₂ : PipelineRates} (pPF : ℝ → ℝ) {G : ℝ} (P F : ℝ)
    (hgG : r₁.gG = r₂.gG) (haF : r₁.aF = r₂.aF) (hpGF : r₁.pGF ≤ r₂.pGF) (hG : 0 ≤ G) :
    totalHires r₁ pPF G P F ≤ totalHires r₂ pPF G P F := by
  have hV_eq : vacancies r₁ F = vacancies r₂ F := by
    rw [vacancies_def, vacancies_def, haF]
  have hC_le : directCandidates r₁ G + postdocCandidates pPF F P ≤
      directCandidates r₂ G + postdocCandidates pPF F P :=
    add_le_add_left (directCandidates_le_of_pGF_le hgG hpGF hG) (postdocCandidates pPF F P)
  rw [totalHires_eq, totalHires_eq, hV_eq]
  exact min_le_min_left _ hC_le

/-! ### Calibrated Baseline Trajectory Boundedness and Congestion Benchmark -/

/-- Global boundedness of every calibrated baseline downstream trajectory: for any nonnegative
bounded graduate stock sequence `0 ≤ G t ≤ Gmax` and feasible initial state
`d₀ ∈ downstreamFeasible`, the trajectory under `(baselineRates, defaultBaselineCapacity)` has
bounded range in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_range_baseline_vacancyLimitedTrajectory {G : ℕ → ℝ} {Gmax : ℝ}
    {d₀ : DownstreamState} (hd₀ : d₀ ∈ downstreamFeasible) (hG_nonneg : ∀ t, 0 ≤ G t)
    (hG_le : ∀ t, G t ≤ Gmax) :
    Bornology.IsBounded
      (Set.range fun t ↦
        (vacancyLimitedTrajectory baselineRates defaultBaselineCapacity.pPF G d₀ t).toEuclidean) :=
  defaultBaselineCapacity.isBounded_range_vacancyLimitedTrajectory hd₀ hG_nonneg hG_le
    (by rw [defaultBaselineCapacity_pPFMax, baselineRates_aP]; norm_num)
    (by rw [baselineRates_aP]; norm_num)

/-- Concrete baseline congestion benchmark on `(baselineRates, defaultBaselineCapacity)` at
$G_0 = 15000$, $P_0 = 2000$, and $F_0 = 4000$:
1. Market pressure equals $16 / 5$ ($3.2$ faculty candidates per opening).
2. One-step vacancy-limited faculty stock remains frozen at $4000$.
3. Realized postdoctoral hires are strictly rationed below postdoctoral candidate supply.
4. One-step vacancy-limited postdoctoral stock strictly accumulates ($\Delta P_0 > 0$).
5. For every upstream configuration $(p^{UG}, B_0, U_0)$, one-step postdoctoral accumulation is
   strictly larger under `vacancyLimitedStep` than under `unconstrainedStep`. -/
theorem baseline_vacancy_congestion :
    marketPressure baselineRates defaultBaselineCapacity.pPF 15000 2000 4000 = 16 / 5 ∧
      (vacancyLimitedStep baselineRates defaultBaselineCapacity.pPF 15000
        ⟨2000, 4000⟩).faculty = 4000 ∧
      postdocHires baselineRates defaultBaselineCapacity.pPF 15000 2000 4000 <
        postdocCandidates defaultBaselineCapacity.pPF 4000 2000 ∧
      0 < (vacancyLimitedStep baselineRates defaultBaselineCapacity.pPF 15000
        ⟨2000, 4000⟩).postdoc - 2000 ∧
      ∀ (pUG : ℝ → ℝ) (Bt U₀ : ℝ),
        (unconstrainedStep baselineRates pUG defaultBaselineCapacity.pPF Bt
          ⟨U₀, 15000, 2000, 4000⟩).postdoc - 2000 <
          (vacancyLimitedStep baselineRates defaultBaselineCapacity.pPF 15000
            ⟨2000, 4000⟩).postdoc - 2000 := by
  have hpPF_val : defaultBaselineCapacity.pPF 4000 = 9 / 100 := by
    rw [CapacityScales.pPF_eq, defaultBaselineCapacity_pPFMax, defaultBaselineCapacity_αF,
      defaultBaselineCapacity_KF]
    norm_num
  have hV_val : vacancies baselineRates 4000 = 120 := by
    rw [vacancies_def, baselineRates_aF]
    norm_num
  have hCdir_val : directCandidates baselineRates 15000 = 204 := by
    rw [directCandidates_def, baselineRates_pGF, baselineRates_gG]
    norm_num
  have hCpost_val : postdocCandidates defaultBaselineCapacity.pPF 4000 2000 = 180 := by
    rw [postdocCandidates_def, hpPF_val]
    norm_num
  have hCtot_val :
      totalCandidates baselineRates defaultBaselineCapacity.pPF 15000 2000 4000 = 384 := by
    rw [totalCandidates_def, hCdir_val, hCpost_val]
    norm_num
  have hover : vacancies baselineRates 4000 <
      totalCandidates baselineRates defaultBaselineCapacity.pPF 15000 2000 4000 := by
    rw [hV_val, hCtot_val]
    norm_num
  have hCpost_pos : 0 < postdocCandidates defaultBaselineCapacity.pPF 4000 2000 := by
    rw [hCpost_val]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [marketPressure_def, hCtot_val, hV_val]
    norm_num
  · exact vacancyLimitedStep_faculty_eq_of_vacancies_le hover.le
  · exact postdocHires_lt_postdocCandidates_of_oversubscribed (by norm_num) hCpost_pos hover
  · refine vacancyLimitedStep_postdoc_sub_pos_of_vacancies_add_exit_lt (by norm_num)
      (by rw [mem_downstreamFeasible_iff]; norm_num) (by rw [hpPF_val]; norm_num) ?_
    rw [hV_val, baselineRates_aP, baselineRates_pGP, baselineRates_gG]
    norm_num
  · intro pUG Bt U₀
    have hlt := unconstrainedStep_postdoc_lt_vacancyLimitedStep_of_oversubscribed
      (s := ⟨U₀, 15000, 2000, 4000⟩) pUG Bt (by norm_num) hCpost_pos hover
    linarith

end Papers.arxiv_2602_12188
