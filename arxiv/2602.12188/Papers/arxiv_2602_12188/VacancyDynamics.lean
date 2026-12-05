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
public import Papers.arxiv_2602_12188.StateSpace

import PaperLib.Dynamics.Nonautonomous.Compartmental.Comparison

/-!
# Vacancy-Limited Downstream Dynamics and Regime Structure

This module develops the analytical theory of the downstream postdoctoral and faculty system under
vacancy-limited hiring for the discrete-time mathematical sciences academic pipeline model of
Babasola et al. (`arXiv:2602.12188v1`):

1. **Positivity, faculty ceiling, and trajectory boundedness**: under nonnegative exogenous
   graduate stock inputs and admissible postdoctoral transition plus exit probabilities,
   `Papers.arxiv_2602_12188.vacancyLimitedStep` and
   `Papers.arxiv_2602_12188.vacancyLimitedTrajectory` preserve
   `Papers.arxiv_2602_12188.downstreamFeasible`; faculty stock is unconditionally antitone along
   every vacancy-limited trajectory (`F_{t+1} ≤ F_t ≤ F_0`); postdoctoral stock satisfies the
   uniform dissipative bound $P_t \le P_0 + p^{GP} g^G G_{\max} / a^P$ whenever $a^P > 0$; and
   every `CapacityScales` trajectory has a bounded range in `EuclideanSpace ℝ (Fin 2)`.
2. **Unsaturated vs. oversubscribed regimes and comparison with unconstrained hiring**: guarded
   characterizations of `Papers.arxiv_2602_12188.marketPressure` relative to unity separate the
   unsaturated regime ($C_t^{\mathrm{dir}} + C_t^{\mathrm{post}} \le V_t$), where vacancy-limited
   updates coincide with unconstrained downstream updates, from the oversubscribed regime
   ($V_t \le C_t^{\mathrm{dir}} + C_t^{\mathrm{post}}$), where faculty stock freezes at its initial
   level and unplaced postdoctoral candidates shift one-for-one into excess postdoctoral
   accumulation. We also characterize one-step postdoctoral accumulation and prove that when
   graduate inflow into postdocs exceeds $V_t + a^P P_t$, postdoctoral stock strictly increases
   regardless of $p^{PF}$.

## Main declarations

- `Papers.arxiv_2602_12188.vacancyLimitedStep_mem_downstreamFeasible`,
  `Papers.arxiv_2602_12188.vacancyLimitedTrajectory_mem_downstreamFeasible`,
  `Papers.arxiv_2602_12188.CapacityScales.vacancyLimitedStep_mem_downstreamFeasible`,
  `Papers.arxiv_2602_12188.CapacityScales.vacancyLimitedTrajectory_mem_downstreamFeasible`:
  forward invariance of `downstreamFeasible` under vacancy-limited updates.
- `Papers.arxiv_2602_12188.vacancyLimitedStep_faculty_le`,
  `Papers.arxiv_2602_12188.vacancyLimitedTrajectory_faculty_antitone`,
  `Papers.arxiv_2602_12188.vacancyLimitedTrajectory_faculty_le_initial`,
  `Papers.arxiv_2602_12188.vacancyLimitedTrajectory_postdoc_le`,
  `Papers.arxiv_2602_12188.CapacityScales.vacancyLimitedTrajectory_postdoc_le`,
  `Papers.arxiv_2602_12188.CapacityScales.isBounded_range_vacancyLimitedTrajectory`: faculty
  ceiling, dissipative postdoctoral bound, and Euclidean trajectory boundedness.
- `Papers.arxiv_2602_12188.marketPressure_nonneg`,
  `Papers.arxiv_2602_12188.marketPressure_le_one_iff`,
  `Papers.arxiv_2602_12188.marketPressure_ge_one_iff`,
  `Papers.arxiv_2602_12188.marketPressure_gt_one_iff`,
  `Papers.arxiv_2602_12188.vacancyLimitedStep_eq_unconstrainedStep_of_le`,
  `Papers.arxiv_2602_12188.vacancyLimitedStep_faculty_eq_of_vacancies_le`,
  `Papers.arxiv_2602_12188.vacancyLimitedTrajectory_faculty_eq_initial_of_oversubscribed`,
  `Papers.arxiv_2602_12188.postdocHires_lt_postdocCandidates_of_oversubscribed`,
  `Papers.arxiv_2602_12188.directHires_lt_directCandidates_of_oversubscribed`: market-pressure
  thresholds, exact agreement in the unsaturated regime, and frozen faculty workforce with strict
  rationing in the oversubscribed regime.
- `Papers.arxiv_2602_12188.unconstrainedStep_faculty_sub_vacancyLimitedStep`,
  `Papers.arxiv_2602_12188.vacancyLimitedStep_faculty_lt_unconstrainedStep_iff`,
  `Papers.arxiv_2602_12188.vacancyLimitedStep_postdoc_sub_unconstrainedStep`,
  `Papers.arxiv_2602_12188.unconstrainedStep_postdoc_le_vacancyLimitedStep`,
  `Papers.arxiv_2602_12188.unconstrainedStep_postdoc_lt_vacancyLimitedStep_of_oversubscribed`,
  `Papers.arxiv_2602_12188.vacancyLimitedStep_postdoc_sub_pos_iff`,
  `Papers.arxiv_2602_12188.vacancyLimitedStep_postdoc_sub_pos_of_vacancies_add_exit_lt`: exact
  congestion-shift identities between unconstrained and vacancy-limited updates and one-step
  postdoctoral accumulation criteria.

## Source correspondence

Corresponds to `arXiv:2602.12188v1` (`main.tex`):
- `\label{sec2}` (Subsections 2.2 and 2.3 — vacancy-limited hiring and downstream state updates):
  `totalHires_eq_totalCandidates_of_le`, `postdocHires_eq_postdocCandidates_of_le`,
  `directHires_eq_directCandidates_of_le`, `totalHires_eq_vacancies_of_le`,
  `vacancyLimitedStep_eq_unconstrainedStep_of_le`, `vacancyLimitedStep_faculty_eq_of_vacancies_le`.
- `\label{thm:positivity}`, `\label{thm:accumulation}` (Positivity,
  boundedness, and one-step accumulation adapted to the vacancy-limited downstream system):
  `vacancyLimitedStep_mem_downstreamFeasible`, `vacancyLimitedTrajectory_mem_downstreamFeasible`,
  `CapacityScales.vacancyLimitedStep_mem_downstreamFeasible`,
  `CapacityScales.vacancyLimitedTrajectory_mem_downstreamFeasible`,
  `vacancyLimitedStep_faculty_le`, `vacancyLimitedTrajectory_faculty_antitone`,
  `vacancyLimitedTrajectory_faculty_le_initial`, `vacancyLimitedTrajectory_postdoc_le`,
  `CapacityScales.vacancyLimitedTrajectory_postdoc_le`,
  `CapacityScales.isBounded_range_vacancyLimitedTrajectory`,
  `vacancyLimitedStep_postdoc_sub_pos_iff`,
  `vacancyLimitedStep_postdoc_sub_pos_of_vacancies_add_exit_lt`.
- `\label{sec3}`, `\label{sec4}` (Results and Discussion — market pressure, hiring constraints vs.
  unconstrained expansion, and postdoctoral buffer accumulation): `marketPressure_nonneg`,
  `marketPressure_le_one_iff`, `marketPressure_ge_one_iff`, `marketPressure_gt_one_iff`,
  `vacancyLimitedTrajectory_faculty_eq_initial_of_oversubscribed`,
  `postdocHires_lt_postdocCandidates_of_oversubscribed`,
  `directHires_lt_directCandidates_of_oversubscribed`,
  `unconstrainedStep_faculty_sub_vacancyLimitedStep`,
  `vacancyLimitedStep_faculty_le_unconstrainedStep`,
  `vacancyLimitedStep_faculty_lt_unconstrainedStep_iff`,
  `vacancyLimitedStep_postdoc_sub_unconstrainedStep`,
  `unconstrainedStep_postdoc_le_vacancyLimitedStep`,
  `unconstrainedStep_postdoc_lt_vacancyLimitedStep_of_oversubscribed`,
  `vacancyLimitedStep_faculty_sub`, `vacancyLimitedStep_faculty_sub_neg_iff`,
  `vacancyLimitedStep_postdoc_sub`, `postdocHires_le_vacancies`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_12188

open PaperLib

/-! ### Positivity, Faculty Ceiling, and Boundedness of Vacancy-Limited Dynamics -/

/-- One-step forward invariance of `downstreamFeasible` under `vacancyLimitedStep`: if `d` is
feasible, graduate stock `Gt` is nonnegative, and `0 ≤ pPF d.faculty` with
`pPF d.faculty + r.aP ≤ 1`, then `vacancyLimitedStep r pPF Gt d ∈ downstreamFeasible`. -/
theorem vacancyLimitedStep_mem_downstreamFeasible {r : PipelineRates} {pPF : ℝ → ℝ}
    {Gt : ℝ} {d : DownstreamState} (hd : d ∈ downstreamFeasible) (hGt : 0 ≤ Gt)
    (hpPF : 0 ≤ pPF d.faculty) (hpPF_aP : pPF d.faculty + r.aP ≤ 1) :
    vacancyLimitedStep r pPF Gt d ∈ downstreamFeasible := by
  obtain ⟨hP, hF⟩ := mem_downstreamFeasible_iff.mp hd
  rw [mem_downstreamFeasible_iff, vacancyLimitedStep_postdoc, vacancyLimitedStep_faculty]
  have hhires : postdocHires r pPF Gt d.postdoc d.faculty ≤ pPF d.faculty * d.postdoc := by
    rw [← postdocCandidates_def]
    exact postdocHires_le_postdocCandidates r d.faculty hGt hP hpPF
  have hret : 0 ≤ (1 - pPF d.faculty - r.aP) * d.postdoc :=
    mul_nonneg (by linarith) hP
  have hinflow : 0 ≤ r.pGP * r.gG * Gt :=
    mul_nonneg (mul_nonneg r.pGP_nonneg r.gG_nonneg) hGt
  have hF_ret : 0 ≤ (1 - r.aF) * d.faculty :=
    mul_nonneg (sub_nonneg.mpr r.aF_le_one) hF
  have htot : 0 ≤ totalHires r pPF Gt d.postdoc d.faculty :=
    totalHires_nonneg r hGt hP hF hpPF
  exact ⟨by linarith, add_nonneg hF_ret htot⟩

/-- Forward invariance of `downstreamFeasible` along `vacancyLimitedTrajectory` under nonnegative
graduate stock inputs and trajectory-wise admissible postdoctoral transition probabilities. -/
theorem vacancyLimitedTrajectory_mem_downstreamFeasible {r : PipelineRates} {pPF : ℝ → ℝ}
    {G : ℕ → ℝ} {d₀ : DownstreamState} (hd₀ : d₀ ∈ downstreamFeasible) (hG : ∀ t, 0 ≤ G t)
    (hpPF : ∀ t, 0 ≤ pPF (vacancyLimitedTrajectory r pPF G d₀ t).faculty)
    (hpPF_aP : ∀ t, pPF (vacancyLimitedTrajectory r pPF G d₀ t).faculty + r.aP ≤ 1) (t : ℕ) :
    vacancyLimitedTrajectory r pPF G d₀ t ∈ downstreamFeasible := by
  induction t with
  | zero => simpa using hd₀
  | succ t ih =>
    rw [vacancyLimitedTrajectory_succ]
    exact vacancyLimitedStep_mem_downstreamFeasible ih (hG t) (hpPF t) (hpPF_aP t)

/-- Under `CapacityScales`, `c.pPFMax + r.aP ≤ 1` guarantees one-step forward invariance of
`downstreamFeasible` for `vacancyLimitedStep r c.pPF Gt`. -/
theorem CapacityScales.vacancyLimitedStep_mem_downstreamFeasible (c : CapacityScales)
    {r : PipelineRates} {Gt : ℝ} {d : DownstreamState} (hd : d ∈ downstreamFeasible)
    (hGt : 0 ≤ Gt) (hpPF_aP : c.pPFMax + r.aP ≤ 1) :
    vacancyLimitedStep r c.pPF Gt d ∈ downstreamFeasible := by
  have hF : 0 ≤ d.faculty := (mem_downstreamFeasible_iff.mp hd).2
  exact Papers.arxiv_2602_12188.vacancyLimitedStep_mem_downstreamFeasible hd hGt
    (c.pPF_nonneg hF) ((add_le_add_left (c.pPF_le_pPFMax hF) r.aP).trans hpPF_aP)

/-- Under `CapacityScales`, `c.pPFMax + r.aP ≤ 1` and nonnegative graduate stock inputs guarantee
that `vacancyLimitedTrajectory r c.pPF G d₀` remains in `downstreamFeasible` for all `t`. -/
theorem CapacityScales.vacancyLimitedTrajectory_mem_downstreamFeasible (c : CapacityScales)
    {r : PipelineRates} {G : ℕ → ℝ} {d₀ : DownstreamState} (hd₀ : d₀ ∈ downstreamFeasible)
    (hG : ∀ t, 0 ≤ G t) (hpPF_aP : c.pPFMax + r.aP ≤ 1) (t : ℕ) :
    vacancyLimitedTrajectory r c.pPF G d₀ t ∈ downstreamFeasible := by
  induction t with
  | zero => simpa using hd₀
  | succ t ih =>
    rw [vacancyLimitedTrajectory_succ]
    exact c.vacancyLimitedStep_mem_downstreamFeasible ih (hG t) hpPF_aP

/-- Under vacancy-limited hiring, realized hires never exceed replacement vacancies, so one step
never increases faculty stock: `(vacancyLimitedStep r pPF Gt d).faculty ≤ d.faculty`. -/
theorem vacancyLimitedStep_faculty_le (r : PipelineRates) (pPF : ℝ → ℝ) (Gt : ℝ)
    (d : DownstreamState) :
    (vacancyLimitedStep r pPF Gt d).faculty ≤ d.faculty := by
  have hhires : totalHires r pPF Gt d.postdoc d.faculty ≤ r.aF * d.faculty := by
    rw [← vacancies_def]
    exact totalHires_le_vacancies r pPF Gt d.postdoc d.faculty
  rw [vacancyLimitedStep_faculty]
  linarith

/-- Faculty stock is antitone in time along every `vacancyLimitedTrajectory`. -/
theorem vacancyLimitedTrajectory_faculty_antitone (r : PipelineRates) (pPF : ℝ → ℝ)
    (G : ℕ → ℝ) (d₀ : DownstreamState) :
    Antitone fun t ↦ (vacancyLimitedTrajectory r pPF G d₀ t).faculty :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [vacancyLimitedTrajectory_succ]
    exact vacancyLimitedStep_faculty_le r pPF (G t) _

/-- Along every `vacancyLimitedTrajectory`, faculty stock is bounded above by its initial value
`d₀.faculty`. -/
theorem vacancyLimitedTrajectory_faculty_le_initial (r : PipelineRates) (pPF : ℝ → ℝ)
    (G : ℕ → ℝ) (d₀ : DownstreamState) (t : ℕ) :
    (vacancyLimitedTrajectory r pPF G d₀ t).faculty ≤ d₀.faculty := by
  simpa using vacancyLimitedTrajectory_faculty_antitone r pPF G d₀ (Nat.zero_le t)

/-- Uniform dissipative upper bound on postdoctoral stock along `vacancyLimitedTrajectory`: when
`0 ≤ G t ≤ Gmax` and `0 < r.aP` on a feasible trajectory, postdoctoral stock never exceeds
`d₀.postdoc + r.pGP * r.gG * Gmax / r.aP`. -/
theorem vacancyLimitedTrajectory_postdoc_le {r : PipelineRates} {pPF : ℝ → ℝ}
    {G : ℕ → ℝ} {Gmax : ℝ} {d₀ : DownstreamState} (hd₀ : d₀ ∈ downstreamFeasible)
    (hG_nonneg : ∀ t, 0 ≤ G t) (hG_le : ∀ t, G t ≤ Gmax) (haP : 0 < r.aP)
    (hpPF : ∀ t, 0 ≤ pPF (vacancyLimitedTrajectory r pPF G d₀ t).faculty)
    (hpPF_aP : ∀ t, pPF (vacancyLimitedTrajectory r pPF G d₀ t).faculty + r.aP ≤ 1) (t : ℕ) :
    (vacancyLimitedTrajectory r pPF G d₀ t).postdoc ≤
      d₀.postdoc + r.pGP * r.gG * Gmax / r.aP := by
  have h0 : 0 ≤ (vacancyLimitedTrajectory r pPF G d₀ 0).postdoc := by
    simpa using (mem_downstreamFeasible_iff.mp hd₀).1
  have hGmax : 0 ≤ Gmax := (hG_nonneg 0).trans (hG_le 0)
  have hb : 0 ≤ r.pGP * r.gG * Gmax :=
    mul_nonneg (mul_nonneg r.pGP_nonneg r.gG_nonneg) hGmax
  refine Dynamics.Compartmental.dissipative_le_add_div
    (x := fun k ↦ (vacancyLimitedTrajectory r pPF G d₀ k).postdoc)
    h0 hb haP r.aP_le_one (fun k ↦ ?_) t
  have hfeas := vacancyLimitedTrajectory_mem_downstreamFeasible hd₀ hG_nonneg hpPF hpPF_aP k
  obtain ⟨hPk, hFk⟩ := mem_downstreamFeasible_iff.mp hfeas
  have hhires : 0 ≤ postdocHires r pPF (G k)
      (vacancyLimitedTrajectory r pPF G d₀ k).postdoc
      (vacancyLimitedTrajectory r pPF G d₀ k).faculty :=
    postdocHires_nonneg r (hG_nonneg k) hPk hFk (hpPF k)
  have hinflow : r.pGP * r.gG * G k ≤ r.pGP * r.gG * Gmax :=
    mul_le_mul_of_nonneg_left (hG_le k) (mul_nonneg r.pGP_nonneg r.gG_nonneg)
  rw [vacancyLimitedTrajectory_succ, vacancyLimitedStep_postdoc]
  linarith

/-- Specialization of `vacancyLimitedTrajectory_postdoc_le` to `CapacityScales` under the
parameter bound `c.pPFMax + r.aP ≤ 1`. -/
theorem CapacityScales.vacancyLimitedTrajectory_postdoc_le (c : CapacityScales)
    {r : PipelineRates} {G : ℕ → ℝ} {Gmax : ℝ} {d₀ : DownstreamState}
    (hd₀ : d₀ ∈ downstreamFeasible) (hG_nonneg : ∀ t, 0 ≤ G t) (hG_le : ∀ t, G t ≤ Gmax)
    (hpPF_aP : c.pPFMax + r.aP ≤ 1) (haP : 0 < r.aP) (t : ℕ) :
    (vacancyLimitedTrajectory r c.pPF G d₀ t).postdoc ≤
      d₀.postdoc + r.pGP * r.gG * Gmax / r.aP := by
  have hfeas : ∀ k, vacancyLimitedTrajectory r c.pPF G d₀ k ∈ downstreamFeasible :=
    c.vacancyLimitedTrajectory_mem_downstreamFeasible hd₀ hG_nonneg hpPF_aP
  exact Papers.arxiv_2602_12188.vacancyLimitedTrajectory_postdoc_le hd₀ hG_nonneg hG_le haP
    (fun k ↦ c.pPF_nonneg (mem_downstreamFeasible_iff.mp (hfeas k)).2)
    (fun k ↦ (add_le_add_left
      (c.pPF_le_pPFMax (mem_downstreamFeasible_iff.mp (hfeas k)).2) r.aP).trans hpPF_aP) t

/-- Under bounded nonnegative graduate stock inputs `0 ≤ G t ≤ Gmax`, positive postdoctoral exit
`0 < r.aP`, and `c.pPFMax + r.aP ≤ 1`, the Euclidean range of
`vacancyLimitedTrajectory r c.pPF G d₀` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem CapacityScales.isBounded_range_vacancyLimitedTrajectory (c : CapacityScales)
    {r : PipelineRates} {G : ℕ → ℝ} {Gmax : ℝ} {d₀ : DownstreamState}
    (hd₀ : d₀ ∈ downstreamFeasible) (hG_nonneg : ∀ t, 0 ≤ G t) (hG_le : ∀ t, G t ≤ Gmax)
    (hpPF_aP : c.pPFMax + r.aP ≤ 1) (haP : 0 < r.aP) :
    Bornology.IsBounded
      (Set.range fun t ↦ (vacancyLimitedTrajectory r c.pPF G d₀ t).toEuclidean) := by
  let Pmax : ℝ := d₀.postdoc + r.pGP * r.gG * Gmax / r.aP
  let Fmax : ℝ := d₀.faculty
  obtain ⟨hP0, hF0⟩ := mem_downstreamFeasible_iff.mp hd₀
  have hPmax_nonneg : 0 ≤ Pmax :=
    add_nonneg hP0 (div_nonneg (mul_nonneg (mul_nonneg r.pGP_nonneg r.gG_nonneg)
      ((hG_nonneg 0).trans (hG_le 0))) haP.le)
  have hM_nonneg : 0 ≤ Pmax + Fmax := add_nonneg hPmax_nonneg hF0
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Pmax + Fmax, ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hfeas := c.vacancyLimitedTrajectory_mem_downstreamFeasible hd₀ hG_nonneg hpPF_aP t
  obtain ⟨hPt_nonneg, hFt_nonneg⟩ := mem_downstreamFeasible_iff.mp hfeas
  have hPt_le : (vacancyLimitedTrajectory r c.pPF G d₀ t).postdoc ≤ Pmax :=
    c.vacancyLimitedTrajectory_postdoc_le hd₀ hG_nonneg hG_le hpPF_aP haP t
  have hFt_le : (vacancyLimitedTrajectory r c.pPF G d₀ t).faculty ≤ Fmax :=
    vacancyLimitedTrajectory_faculty_le_initial r c.pPF G d₀ t
  rw [← sq_le_sq₀ (norm_nonneg _) hM_nonneg, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    DownstreamState.toEuclidean_apply_zero, DownstreamState.toEuclidean_apply_one]
  nlinarith

/-! ### Unsaturated vs. Oversubscribed Regimes & Comparison with Unconstrained Hiring -/

/-- On feasible states, `marketPressure r pPF G P F` is nonnegative. -/
theorem marketPressure_nonneg (r : PipelineRates) {pPF : ℝ → ℝ} {G P F : ℝ}
    (hG : 0 ≤ G) (hP : 0 ≤ P) (hF : 0 ≤ F) (hpPF : 0 ≤ pPF F) :
    0 ≤ marketPressure r pPF G P F := by
  rw [marketPressure_def]
  exact div_nonneg (totalCandidates_nonneg r F hG hP hpPF) (vacancies_nonneg r hF)

/-- Under positive faculty vacancies ($V_t > 0$), `marketPressure ≤ 1` holds if and only if total
faculty candidates do not exceed available vacancies. -/
theorem marketPressure_le_one_iff {r : PipelineRates} {pPF : ℝ → ℝ} {G P F : ℝ}
    (hV : 0 < vacancies r F) :
    marketPressure r pPF G P F ≤ 1 ↔ totalCandidates r pPF G P F ≤ vacancies r F := by
  rw [marketPressure_def, div_le_one hV]

/-- Under positive faculty vacancies ($V_t > 0$), `1 ≤ marketPressure` holds if and only if
available vacancies do not exceed total faculty candidates. -/
theorem marketPressure_ge_one_iff {r : PipelineRates} {pPF : ℝ → ℝ} {G P F : ℝ}
    (hV : 0 < vacancies r F) :
    1 ≤ marketPressure r pPF G P F ↔ vacancies r F ≤ totalCandidates r pPF G P F := by
  rw [marketPressure_def, one_le_div hV]

/-- Under positive faculty vacancies ($V_t > 0$), `1 < marketPressure` holds if and only if total
faculty candidates strictly exceed available vacancies. -/
theorem marketPressure_gt_one_iff {r : PipelineRates} {pPF : ℝ → ℝ} {G P F : ℝ}
    (hV : 0 < vacancies r F) :
    1 < marketPressure r pPF G P F ↔ vacancies r F < totalCandidates r pPF G P F := by
  rw [marketPressure_def, one_lt_div hV]

/-- In the unsaturated regime `totalCandidates r pPF G P F ≤ vacancies r F`, realized faculty hires
equal total candidate supply. -/
theorem totalHires_eq_totalCandidates_of_le {r : PipelineRates} {pPF : ℝ → ℝ} {G P F : ℝ}
    (hcap : totalCandidates r pPF G P F ≤ vacancies r F) :
    totalHires r pPF G P F = totalCandidates r pPF G P F := by
  rw [totalHires_def, totalCandidates_def]
  exact Dynamics.Compartmental.cappedTotal₂_eq_add_of_add_le
    (by rwa [← totalCandidates_def])

/-- In the unsaturated regime `totalCandidates r pPF G P F ≤ vacancies r F` with nonnegative
candidate pools, all postdoctoral faculty candidates are hired. -/
theorem postdocHires_eq_postdocCandidates_of_le {r : PipelineRates} {pPF : ℝ → ℝ} {G P F : ℝ}
    (hG : 0 ≤ G) (hP : 0 ≤ P) (hpPF : 0 ≤ pPF F)
    (hcap : totalCandidates r pPF G P F ≤ vacancies r F) :
    postdocHires r pPF G P F = postdocCandidates pPF F P := by
  rw [postdocHires_def]
  exact Dynamics.Compartmental.rationedShare₂_eq_right_of_add_le
    (directCandidates_nonneg r hG) (postdocCandidates_nonneg hpPF hP)
    (by rwa [← totalCandidates_def])

/-- In the unsaturated regime `totalCandidates r pPF G P F ≤ vacancies r F` with nonnegative
candidate pools, all direct graduate faculty candidates are hired. -/
theorem directHires_eq_directCandidates_of_le {r : PipelineRates} {pPF : ℝ → ℝ} {G P F : ℝ}
    (hG : 0 ≤ G) (hP : 0 ≤ P) (hpPF : 0 ≤ pPF F)
    (hcap : totalCandidates r pPF G P F ≤ vacancies r F) :
    directHires r pPF G P F = directCandidates r G := by
  rw [directHires_def]
  exact Dynamics.Compartmental.rationedShare₂_eq_right_of_add_le
    (postdocCandidates_nonneg hpPF hP) (directCandidates_nonneg r hG)
    (by rw [add_comm, ← totalCandidates_def]; exact hcap)

/-- In the unsaturated regime `totalCandidates ≤ vacancies`, the vacancy-limited postdoctoral
update coincides with the unconstrained postdoctoral update. -/
theorem vacancyLimitedStep_postdoc_eq_unconstrainedStep_of_le {r : PipelineRates}
    (pUG : ℝ → ℝ) {pPF : ℝ → ℝ} (Bt : ℝ) {s : PipelineState}
    (hG : 0 ≤ s.grad) (hP : 0 ≤ s.postdoc) (hpPF : 0 ≤ pPF s.faculty)
    (hcap : totalCandidates r pPF s.grad s.postdoc s.faculty ≤ vacancies r s.faculty) :
    (vacancyLimitedStep r pPF s.grad ⟨s.postdoc, s.faculty⟩).postdoc =
      (unconstrainedStep r pUG pPF Bt s).postdoc := by
  rw [vacancyLimitedStep_postdoc, unconstrainedStep_postdoc,
    postdocHires_eq_postdocCandidates_of_le hG hP hpPF hcap, postdocCandidates_def]
  ring

/-- In the unsaturated regime `totalCandidates ≤ vacancies`, the vacancy-limited faculty update
coincides with the unconstrained faculty update. -/
theorem vacancyLimitedStep_faculty_eq_unconstrainedStep_of_le {r : PipelineRates}
    (pUG : ℝ → ℝ) {pPF : ℝ → ℝ} (Bt : ℝ) {s : PipelineState}
    (hcap : totalCandidates r pPF s.grad s.postdoc s.faculty ≤ vacancies r s.faculty) :
    (vacancyLimitedStep r pPF s.grad ⟨s.postdoc, s.faculty⟩).faculty =
      (unconstrainedStep r pUG pPF Bt s).faculty := by
  rw [vacancyLimitedStep_faculty, unconstrainedStep_faculty,
    totalHires_eq_totalCandidates_of_le hcap, totalCandidates_def, directCandidates_def,
    postdocCandidates_def]
  ring

/-- In the unsaturated regime `totalCandidates ≤ vacancies` with nonnegative graduate and
postdoctoral candidate pools, both downstream coordinates of `vacancyLimitedStep` coincide with
`unconstrainedStep`. -/
theorem vacancyLimitedStep_eq_unconstrainedStep_of_le {r : PipelineRates}
    (pUG : ℝ → ℝ) {pPF : ℝ → ℝ} (Bt : ℝ) {s : PipelineState}
    (hG : 0 ≤ s.grad) (hP : 0 ≤ s.postdoc) (hpPF : 0 ≤ pPF s.faculty)
    (hcap : totalCandidates r pPF s.grad s.postdoc s.faculty ≤ vacancies r s.faculty) :
    (vacancyLimitedStep r pPF s.grad ⟨s.postdoc, s.faculty⟩).postdoc =
        (unconstrainedStep r pUG pPF Bt s).postdoc ∧
      (vacancyLimitedStep r pPF s.grad ⟨s.postdoc, s.faculty⟩).faculty =
        (unconstrainedStep r pUG pPF Bt s).faculty :=
  ⟨vacancyLimitedStep_postdoc_eq_unconstrainedStep_of_le pUG Bt hG hP hpPF hcap,
    vacancyLimitedStep_faculty_eq_unconstrainedStep_of_le pUG Bt hcap⟩

/-- In the saturated regime `vacancies r F ≤ totalCandidates r pPF G P F`, realized faculty hires
saturate at `vacancies r F`. -/
theorem totalHires_eq_vacancies_of_le {r : PipelineRates} {pPF : ℝ → ℝ} {G P F : ℝ}
    (hcap : vacancies r F ≤ totalCandidates r pPF G P F) :
    totalHires r pPF G P F = vacancies r F := by
  rw [totalHires_def]
  exact Dynamics.Compartmental.cappedTotal₂_eq_cap_of_le_add
    (by rwa [← totalCandidates_def])

/-- In the saturated regime `vacancies ≤ totalCandidates`, faculty exits are exactly replaced by
hires and the faculty workforce remains frozen at `d.faculty`, completely insensitive to upstream
candidate growth. -/
theorem vacancyLimitedStep_faculty_eq_of_vacancies_le {r : PipelineRates} {pPF : ℝ → ℝ}
    {Gt : ℝ} {d : DownstreamState}
    (hcap : vacancies r d.faculty ≤ totalCandidates r pPF Gt d.postdoc d.faculty) :
    (vacancyLimitedStep r pPF Gt d).faculty = d.faculty := by
  rw [vacancyLimitedStep_faculty, totalHires_eq_vacancies_of_le hcap, vacancies_def]
  ring

/-- Along a persistently oversubscribed trajectory (`vacancies ≤ totalCandidates` at every step),
the faculty workforce remains frozen at its initial stock `d₀.faculty` for all `t`. -/
theorem vacancyLimitedTrajectory_faculty_eq_initial_of_oversubscribed {r : PipelineRates}
    {pPF : ℝ → ℝ} {G : ℕ → ℝ} {d₀ : DownstreamState}
    (hover : ∀ t, vacancies r (vacancyLimitedTrajectory r pPF G d₀ t).faculty ≤
      totalCandidates r pPF (G t) (vacancyLimitedTrajectory r pPF G d₀ t).postdoc
        (vacancyLimitedTrajectory r pPF G d₀ t).faculty)
    (t : ℕ) :
    (vacancyLimitedTrajectory r pPF G d₀ t).faculty = d₀.faculty := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [vacancyLimitedTrajectory_succ, vacancyLimitedStep_faculty_eq_of_vacancies_le (hover t), ih]

/-- In the strictly oversubscribed regime `vacancies r F < totalCandidates r pPF G P F` with
`0 ≤ G` and positive postdoctoral candidate supply `0 < postdocCandidates pPF F P`, realized
postdoctoral hires are strictly rationed below postdoctoral candidate supply. -/
theorem postdocHires_lt_postdocCandidates_of_oversubscribed {r : PipelineRates} {pPF : ℝ → ℝ}
    {G P F : ℝ} (hG : 0 ≤ G) (hP : 0 < postdocCandidates pPF F P)
    (hover : vacancies r F < totalCandidates r pPF G P F) :
    postdocHires r pPF G P F < postdocCandidates pPF F P := by
  rw [postdocHires_def]
  exact Dynamics.Compartmental.rationedShare₂_lt_right_of_lt_add
    (directCandidates_nonneg r hG) hP (by rwa [← totalCandidates_def])

/-- In the strictly oversubscribed regime `vacancies r F < totalCandidates r pPF G P F` with
`0 ≤ P`, `0 ≤ pPF F`, and positive direct graduate candidate supply `0 < directCandidates r G`,
realized direct hires are strictly rationed below direct candidate supply. -/
theorem directHires_lt_directCandidates_of_oversubscribed {r : PipelineRates} {pPF : ℝ → ℝ}
    {G P F : ℝ} (hP : 0 ≤ P) (hpPF : 0 ≤ pPF F) (hG : 0 < directCandidates r G)
    (hover : vacancies r F < totalCandidates r pPF G P F) :
    directHires r pPF G P F < directCandidates r G := by
  rw [directHires_def]
  exact Dynamics.Compartmental.rationedShare₂_lt_right_of_lt_add
    (postdocCandidates_nonneg hpPF hP) hG
    (by rw [add_comm, ← totalCandidates_def]; exact hover)

/-- Exact faculty shortfall identity: the excess of one-step unconstrained faculty stock over
vacancy-limited faculty stock equals `totalCandidates - totalHires`. -/
theorem unconstrainedStep_faculty_sub_vacancyLimitedStep (r : PipelineRates) (pUG pPF : ℝ → ℝ)
    (Bt : ℝ) (s : PipelineState) :
    (unconstrainedStep r pUG pPF Bt s).faculty -
      (vacancyLimitedStep r pPF s.grad ⟨s.postdoc, s.faculty⟩).faculty =
      totalCandidates r pPF s.grad s.postdoc s.faculty -
        totalHires r pPF s.grad s.postdoc s.faculty := by
  rw [unconstrainedStep_faculty, vacancyLimitedStep_faculty, totalCandidates_def,
    directCandidates_def, postdocCandidates_def]
  ring

/-- One-step vacancy-limited faculty stock never exceeds unconstrained faculty stock from the same
state. -/
theorem vacancyLimitedStep_faculty_le_unconstrainedStep (r : PipelineRates) (pUG pPF : ℝ → ℝ)
    (Bt : ℝ) (s : PipelineState) :
    (vacancyLimitedStep r pPF s.grad ⟨s.postdoc, s.faculty⟩).faculty ≤
      (unconstrainedStep r pUG pPF Bt s).faculty := by
  have hsub := unconstrainedStep_faculty_sub_vacancyLimitedStep r pUG pPF Bt s
  have hle := totalHires_le_totalCandidates r pPF s.grad s.postdoc s.faculty
  linarith

/-- One-step vacancy-limited faculty stock is strictly smaller than unconstrained faculty stock if
and only if total faculty candidates strictly exceed available vacancies. -/
theorem vacancyLimitedStep_faculty_lt_unconstrainedStep_iff (r : PipelineRates)
    (pUG pPF : ℝ → ℝ) (Bt : ℝ) (s : PipelineState) :
    (vacancyLimitedStep r pPF s.grad ⟨s.postdoc, s.faculty⟩).faculty <
      (unconstrainedStep r pUG pPF Bt s).faculty ↔
      vacancies r s.faculty < totalCandidates r pPF s.grad s.postdoc s.faculty := by
  rw [← sub_pos, unconstrainedStep_faculty_sub_vacancyLimitedStep, sub_pos,
    totalHires_eq, ← totalCandidates_def, min_lt_iff]
  simp only [lt_irrefl, or_false]

/-- Exact postdoctoral buffer identity: the excess of one-step vacancy-limited postdoctoral stock
over unconstrained postdoctoral stock equals the unplaced postdoctoral candidates
`postdocCandidates - postdocHires`. -/
theorem vacancyLimitedStep_postdoc_sub_unconstrainedStep (r : PipelineRates) (pUG pPF : ℝ → ℝ)
    (Bt : ℝ) (s : PipelineState) :
    (vacancyLimitedStep r pPF s.grad ⟨s.postdoc, s.faculty⟩).postdoc -
      (unconstrainedStep r pUG pPF Bt s).postdoc =
      postdocCandidates pPF s.faculty s.postdoc -
        postdocHires r pPF s.grad s.postdoc s.faculty := by
  rw [vacancyLimitedStep_postdoc, unconstrainedStep_postdoc, postdocCandidates_def]
  ring

/-- On states with nonnegative graduate and postdoctoral candidate pools, one-step unconstrained
postdoctoral stock never exceeds vacancy-limited postdoctoral stock. -/
theorem unconstrainedStep_postdoc_le_vacancyLimitedStep {r : PipelineRates}
    (pUG : ℝ → ℝ) {pPF : ℝ → ℝ} (Bt : ℝ) {s : PipelineState}
    (hG : 0 ≤ s.grad) (hP : 0 ≤ s.postdoc) (hpPF : 0 ≤ pPF s.faculty) :
    (unconstrainedStep r pUG pPF Bt s).postdoc ≤
      (vacancyLimitedStep r pPF s.grad ⟨s.postdoc, s.faculty⟩).postdoc := by
  have hsub := vacancyLimitedStep_postdoc_sub_unconstrainedStep r pUG pPF Bt s
  have hle := postdocHires_le_postdocCandidates r s.faculty hG hP hpPF
  linarith

/-- Whenever vacancy constraints strictly bind (`vacancies < totalCandidates`) with `0 ≤ s.grad`
and positive postdoctoral candidate supply `0 < postdocCandidates pPF s.faculty s.postdoc`,
vacancy-limited hiring produces strictly larger postdoctoral stock than unconstrained hiring. -/
theorem unconstrainedStep_postdoc_lt_vacancyLimitedStep_of_oversubscribed {r : PipelineRates}
    (pUG : ℝ → ℝ) {pPF : ℝ → ℝ} (Bt : ℝ) {s : PipelineState}
    (hG : 0 ≤ s.grad) (hP : 0 < postdocCandidates pPF s.faculty s.postdoc)
    (hover : vacancies r s.faculty < totalCandidates r pPF s.grad s.postdoc s.faculty) :
    (unconstrainedStep r pUG pPF Bt s).postdoc <
      (vacancyLimitedStep r pPF s.grad ⟨s.postdoc, s.faculty⟩).postdoc := by
  have hsub := vacancyLimitedStep_postdoc_sub_unconstrainedStep r pUG pPF Bt s
  have hlt := postdocHires_lt_postdocCandidates_of_oversubscribed hG hP hover
  linarith

/-- Exact one-step faculty increment under `vacancyLimitedStep`:
`ΔF = totalHires - vacancies`. -/
theorem vacancyLimitedStep_faculty_sub (r : PipelineRates) (pPF : ℝ → ℝ) (Gt : ℝ)
    (d : DownstreamState) :
    (vacancyLimitedStep r pPF Gt d).faculty - d.faculty =
      totalHires r pPF Gt d.postdoc d.faculty - vacancies r d.faculty := by
  rw [vacancyLimitedStep_faculty, vacancies_def]
  ring

/-- Faculty stock strictly decreases in one `vacancyLimitedStep` if and only if total faculty
candidates fall strictly short of replacement vacancies. -/
theorem vacancyLimitedStep_faculty_sub_neg_iff (r : PipelineRates) (pPF : ℝ → ℝ) (Gt : ℝ)
    (d : DownstreamState) :
    (vacancyLimitedStep r pPF Gt d).faculty - d.faculty < 0 ↔
      totalCandidates r pPF Gt d.postdoc d.faculty < vacancies r d.faculty := by
  rw [vacancyLimitedStep_faculty_sub, sub_neg, totalHires_eq, ← totalCandidates_def, min_lt_iff]
  simp only [lt_irrefl, false_or]

/-- Exact one-step postdoctoral increment under `vacancyLimitedStep`:
`ΔP = pGP * gG * Gt - (postdocHires + aP * P)`. -/
theorem vacancyLimitedStep_postdoc_sub (r : PipelineRates) (pPF : ℝ → ℝ) (Gt : ℝ)
    (d : DownstreamState) :
    (vacancyLimitedStep r pPF Gt d).postdoc - d.postdoc =
      r.pGP * r.gG * Gt - (postdocHires r pPF Gt d.postdoc d.faculty + r.aP * d.postdoc) := by
  rw [vacancyLimitedStep_postdoc]
  ring

/-- Postdoctoral stock strictly increases in one `vacancyLimitedStep` if and only if graduate
inflow into postdoctoral positions strictly exceeds realized postdoctoral hires plus attrition. -/
theorem vacancyLimitedStep_postdoc_sub_pos_iff (r : PipelineRates) (pPF : ℝ → ℝ) (Gt : ℝ)
    (d : DownstreamState) :
    0 < (vacancyLimitedStep r pPF Gt d).postdoc - d.postdoc ↔
      postdocHires r pPF Gt d.postdoc d.faculty + r.aP * d.postdoc < r.pGP * r.gG * Gt := by
  rw [vacancyLimitedStep_postdoc_sub, sub_pos]

/-- On feasible states ($G \ge 0$, $P \ge 0$, $F \ge 0$, $p^{PF}(F) \ge 0$), realized postdoctoral
hires never exceed total available faculty vacancies `vacancies r F`. -/
theorem postdocHires_le_vacancies (r : PipelineRates) {pPF : ℝ → ℝ} {G P F : ℝ}
    (hG : 0 ≤ G) (hP : 0 ≤ P) (hF : 0 ≤ F) (hpPF : 0 ≤ pPF F) :
    postdocHires r pPF G P F ≤ vacancies r F := by
  have hdh : 0 ≤ directHires r pPF G P F := directHires_nonneg r hG hP hF hpPF
  have hsum : directHires r pPF G P F + postdocHires r pPF G P F = totalHires r pPF G P F :=
    directHires_add_postdocHires r pPF G P hF
  have htot : totalHires r pPF G P F ≤ vacancies r F := totalHires_le_vacancies r pPF G P F
  linarith

/-- Capacity-bottleneck accumulation criterion: on feasible states, whenever graduate inflow into
postdoctoral positions strictly exceeds total faculty vacancies plus postdoctoral attrition
(`vacancies r d.faculty + r.aP * d.postdoc < r.pGP * r.gG * Gt`), postdoctoral stock strictly
increases in one step regardless of the transition function `pPF`. -/
theorem vacancyLimitedStep_postdoc_sub_pos_of_vacancies_add_exit_lt {r : PipelineRates}
    {pPF : ℝ → ℝ} {Gt : ℝ} {d : DownstreamState} (hGt : 0 ≤ Gt)
    (hd : d ∈ downstreamFeasible) (hpPF : 0 ≤ pPF d.faculty)
    (h_inflow : vacancies r d.faculty + r.aP * d.postdoc < r.pGP * r.gG * Gt) :
    0 < (vacancyLimitedStep r pPF Gt d).postdoc - d.postdoc := by
  obtain ⟨hP, hF⟩ := mem_downstreamFeasible_iff.mp hd
  rw [vacancyLimitedStep_postdoc_sub_pos_iff]
  have hhires : postdocHires r pPF Gt d.postdoc d.faculty ≤ vacancies r d.faculty :=
    postdocHires_le_vacancies r hGt hP hF hpPF
  linarith

end Papers.arxiv_2602_12188
