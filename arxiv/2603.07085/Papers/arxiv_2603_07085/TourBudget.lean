module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Pozzi, Mauro Pontani, Alessandro
   Beolchi, Hadi Susanto, Elena Fantino, "Low-Energy and Low-Thrust Exploration Tour of
   Saturnian Moons with Full Lunar Surface Coverage", arXiv:2603.07085,
   https://arxiv.org/abs/2603.07085, DOI: https://doi.org/10.1016/j.actaastro.2026.03.002.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07085.QLawGuidance
public import Papers.arxiv_2603_07085.SurfaceCoverage

/-!
# End-to-End Multi-Leg Mission Budget, Timeline, and Transfer Comparison

This module formalizes Sections 5.2, 5.3, 6, and 7 of Pozzi, Pontani, Beolchi, Susanto, and
Fantino, *Low-Energy and Low-Thrust Exploration Tour of Saturnian Moons with Full Lunar Surface
Coverage* (`arXiv:2603.07085`), covering sequential multi-leg mass depletion, telescoping
propellant budgets, additive impulse and tour timelines, linear duration scaling under $N$-fold
science-orbit repetition, continuous electric-thruster energy, exact verification of the 5-ILM
Rhea-to-Mimas tour schedule (Tables 10, 11, and 12), analytical coplanar Hohmann versus tangential
low-thrust transfer inequalities, and the Table 13 benchmark comparisons.

## Main declarations

- Sequential mass depletion, impulse, timeline, thruster energy, and Tsiolkovsky staging:
  `Papers.arxiv_2603_07085.stageMass`, `Papers.arxiv_2603_07085.totalPropellant`,
  `Papers.arxiv_2603_07085.stageMass_last`,
  `Papers.arxiv_2603_07085.totalPropellant_eq_sub_stageMass`,
  `Papers.arxiv_2603_07085.stageMass_antitone`,
  `Papers.arxiv_2603_07085.stageMass_strictAnti`,
  `Papers.arxiv_2603_07085.stageMass_pos_of_totalPropellant_lt`,
  `Papers.arxiv_2603_07085.totalDeltaV`, `Papers.arxiv_2603_07085.tourDuration`,
  `Papers.arxiv_2603_07085.repeatedTourDuration`,
  `Papers.arxiv_2603_07085.repeatedTourDuration_strictMono`,
  `Papers.arxiv_2603_07085.thrusterEnergy`, `Papers.arxiv_2603_07085.tsiolkovskyPropellant`,
  `Papers.arxiv_2603_07085.tsiolkovskyPropellant_add`,
  `Papers.arxiv_2603_07085.stageMass_tsiolkovsky`
- 5-ILM Rhea-to-Mimas tour schedule (Tables 10, 11, and 12):
  `Papers.arxiv_2603_07085.TransferLeg`, `Papers.arxiv_2603_07085.fiveILMLegs`,
  `Papers.arxiv_2603_07085.fiveILM_totalDeltaV`,
  `Papers.arxiv_2603_07085.fiveILM_totalLTDuration`,
  `Papers.arxiv_2603_07085.fiveILM_totalPropellant`,
  `Papers.arxiv_2603_07085.fiveILM_stageMass_values`,
  `Papers.arxiv_2603_07085.SOIManifoldLeg`, `Papers.arxiv_2603_07085.fiveILMSOILegs`,
  `Papers.arxiv_2603_07085.fiveILMSOILegs_bounds`,
  `Papers.arxiv_2603_07085.fiveILM_totalSOIDuration`,
  `Papers.arxiv_2603_07085.PhaseKind`, `Papers.arxiv_2603_07085.TourPhase`,
  `Papers.arxiv_2603_07085.fiveILMTourPhases`,
  `Papers.arxiv_2603_07085.fiveILM_phases_mass_consistent`,
  `Papers.arxiv_2603_07085.fiveILM_phases_totalDuration`,
  `Papers.arxiv_2603_07085.fiveILM_hundredLoops_benchmark`,
  `Papers.arxiv_2603_07085.fiveILM_thrusterEnergy_640W`
- Analytical coplanar circular transfers and Table 13 benchmark comparison:
  `Papers.arxiv_2603_07085.circularSpeed`, `Papers.arxiv_2603_07085.hohmannSemiMajorAxis`,
  `Papers.arxiv_2603_07085.hohmannBurnOne`, `Papers.arxiv_2603_07085.hohmannBurnTwo`,
  `Papers.arxiv_2603_07085.hohmannDeltaV`, `Papers.arxiv_2603_07085.hohmannTime`,
  `Papers.arxiv_2603_07085.edelbaumDeltaV`,
  `Papers.arxiv_2603_07085.hohmannDeltaV_lt_edelbaumDeltaV`,
  `Papers.arxiv_2603_07085.table13LTCircleLegs`, `Papers.arxiv_2603_07085.table13HohmannLegs`,
  `Papers.arxiv_2603_07085.fiveILM_savings_over_ltCircle`,
  `Papers.arxiv_2603_07085.fiveILM_savings_over_hohmann`

## Source correspondence

- `AA_SaturnTour_Pozzi_2025_ArXiv.tex` Section 5.2, lines 1101–1204,
  Table 10 (`\label{tab:inter_moon_transfers}`, lines 1133–1149), and Table 11
  (`\label{tab:time2soi}`, lines 1152–1173): `stageMass`, `totalPropellant`, `stageMass_last`,
  `totalDeltaV`, `TransferLeg`, `fiveILMLegs`, `fiveILM_totalDeltaV`, `fiveILM_totalLTDuration`,
  `fiveILM_totalPropellant`, `fiveILM_stageMass_values`, `SOIManifoldLeg`, `fiveILMSOILegs`,
  `fiveILMSOILegs_bounds`, `fiveILM_totalSOIDuration`.
- `AA_SaturnTour_Pozzi_2025_ArXiv.tex` Section 5.3, lines 1220–1270, and Table 12
  (`\label{tab:mission_budget}`, lines 1223–1255): `tourDuration`, `repeatedTourDuration`,
  `repeatedTourDuration_strictMono`, `thrusterEnergy`, `PhaseKind`, `TourPhase`,
  `fiveILMTourPhases`, `fiveILM_phases_mass_consistent`, `fiveILM_phases_totalDuration`,
  `fiveILM_hundredLoops_benchmark`, `fiveILM_thrusterEnergy_640W`.
- `AA_SaturnTour_Pozzi_2025_ArXiv.tex` Section 6, lines 1272–1316, Table 13
  (`\label{tab:comparison}`, lines 1278–1301), and Section 7, lines 1334–1354:
  `tsiolkovskyPropellant`, `stageMass_tsiolkovsky`, `circularSpeed`, `hohmannSemiMajorAxis`,
  `hohmannBurnOne`, `hohmannBurnTwo`, `hohmannDeltaV`, `hohmannTime`, `edelbaumDeltaV`,
  `hohmannDeltaV_lt_edelbaumDeltaV`, `table13LTCircleLegs`, `table13HohmannLegs`,
  `fiveILM_savings_over_ltCircle`, `fiveILM_savings_over_hohmann`.
-/

public section

namespace Papers.arxiv_2603_07085

section SequentialMissionBudget

/-- Sequential spacecraft mass $m_j$ at stage $j \in \{0, \dots, K\}$ starting from initial mass
$m_0$ with per-leg propellant consumptions $\Delta m : \mathrm{Fin}\,K \to \mathbb{R}$, governed
by $m_{k+1} = m_k - \Delta m_k$. -/
@[expose]
def stageMass (m₀ : ℝ) {K : ℕ} (dm : Fin K → ℝ) (j : Fin (K + 1)) : ℝ :=
  Fin.induction m₀ (fun k acc ↦ acc - dm k) j

@[simp, grind =]
lemma stageMass_zero (m₀ : ℝ) {K : ℕ} (dm : Fin K → ℝ) :
    stageMass m₀ dm 0 = m₀ := rfl

@[simp, grind =]
lemma stageMass_succ (m₀ : ℝ) {K : ℕ} (dm : Fin K → ℝ) (k : Fin K) :
    stageMass m₀ dm k.succ = stageMass m₀ dm k.castSucc - dm k := rfl

/-- Cumulative propellant mass $\Delta m_{\mathrm{tot}} = \sum_{k=0}^{K-1} \Delta m_k$. -/
@[expose]
def totalPropellant {K : ℕ} (dm : Fin K → ℝ) : ℝ :=
  ∑ k, dm k

lemma totalPropellant_def {K : ℕ} (dm : Fin K → ℝ) :
    totalPropellant dm = ∑ k, dm k := rfl

@[simp, grind =]
lemma totalPropellant_zero (dm : Fin 0 → ℝ) : totalPropellant dm = 0 := by
  simp [totalPropellant_def]

/-- Non-negativity of cumulative propellant when every leg consumes non-negative mass. -/
theorem totalPropellant_nonneg {K : ℕ} {dm : Fin K → ℝ} (hdm : ∀ k, 0 ≤ dm k) :
    0 ≤ totalPropellant dm :=
  Finset.sum_nonneg fun k _ ↦ hdm k

/-- Strict positivity of cumulative propellant when at least one leg consumes positive mass. -/
theorem totalPropellant_pos {K : ℕ} {dm : Fin K → ℝ} (hdm : ∀ k, 0 ≤ dm k)
    (hex : ∃ k, 0 < dm k) : 0 < totalPropellant dm := by
  obtain ⟨k₀, hk₀⟩ := hex
  exact Finset.sum_pos' (fun k _ ↦ hdm k) ⟨k₀, Finset.mem_univ k₀, hk₀⟩

private lemma stageMass_castSucc (m₀ : ℝ) {K : ℕ} (dm : Fin (K + 1) → ℝ) (j : Fin (K + 1)) :
    stageMass m₀ dm j.castSucc =
      stageMass m₀ (fun k : Fin K ↦ dm k.castSucc) j := by
  refine Fin.induction rfl (fun k ih ↦ ?_) j
  change stageMass m₀ dm k.castSucc.succ =
    stageMass m₀ (fun i : Fin K ↦ dm i.castSucc) k.succ
  rw [stageMass_succ, stageMass_succ, ih]

/-- Telescoping final spacecraft mass after $K$ sequential legs:
$m_K = m_0 - \sum_{k=0}^{K-1} \Delta m_k$. -/
theorem stageMass_last (m₀ : ℝ) {K : ℕ} (dm : Fin K → ℝ) :
    stageMass m₀ dm (Fin.last K) = m₀ - totalPropellant dm := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hlast : Fin.last (K + 1) = (Fin.last K).succ := rfl
    rw [hlast, stageMass_succ, totalPropellant_def, Fin.sum_univ_castSucc, ← totalPropellant_def,
      stageMass_castSucc, ih]
    ring

/-- Telescoping propellant budget $\Delta m_{\mathrm{tot}} = m_0 - m_K$. -/
theorem totalPropellant_eq_sub_stageMass (m₀ : ℝ) {K : ℕ} (dm : Fin K → ℝ) :
    totalPropellant dm = m₀ - stageMass m₀ dm (Fin.last K) := by
  rw [stageMass_last]
  ring

/-- Spacecraft mass is antitone across stages whenever per-leg propellant burns are non-negative. -/
theorem stageMass_antitone {m₀ : ℝ} {K : ℕ} {dm : Fin K → ℝ} (hdm : ∀ k, 0 ≤ dm k) :
    Antitone (stageMass m₀ dm) := by
  intro i j hij
  refine Fin.induction (fun hi ↦ ?_) (fun k ih hi ↦ ?_) j hij
  · obtain rfl : i = 0 := Fin.le_zero_iff.mp hi
    exact le_rfl
  · rcases Nat.of_le_succ (Fin.le_iff_val_le_val.mp hi) with hle | heq
    · rw [stageMass_succ]
      linarith [ih hle, hdm k]
    · obtain rfl : i = k.succ := Fin.ext heq
      exact le_rfl

/-- Spacecraft mass is strictly decreasing across stages whenever every leg burns positive
propellant. -/
theorem stageMass_strictAnti {m₀ : ℝ} {K : ℕ} {dm : Fin K → ℝ} (hdm : ∀ k, 0 < dm k) :
    StrictAnti (stageMass m₀ dm) := by
  intro i j hij
  have hk_lt : i.val < K := by omega
  let k : Fin K := ⟨i.val, hk_lt⟩
  have hcast : k.castSucc = i := Fin.ext rfl
  have hsucc_le : k.succ ≤ j := Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hij)
  have hle := stageMass_antitone (m₀ := m₀) (fun r ↦ (hdm r).le) hsucc_le
  rw [stageMass_succ, hcast] at hle
  linarith [hdm k]

/-- If total propellant consumption is strictly less than $m_0$ and all burns are non-negative,
every intermediate and final spacecraft mass remains strictly positive. -/
theorem stageMass_pos_of_totalPropellant_lt {m₀ : ℝ} {K : ℕ} {dm : Fin K → ℝ}
    (hdm : ∀ k, 0 ≤ dm k) (hlt : totalPropellant dm < m₀) (j : Fin (K + 1)) :
    0 < stageMass m₀ dm j := by
  have hlast : 0 < stageMass m₀ dm (Fin.last K) := by
    rw [stageMass_last]
    linarith
  exact lt_of_lt_of_le hlast (stageMass_antitone hdm (Fin.le_last j))

/-- Cumulative total velocity impulse $\Delta V_{\mathrm{tot}} = \sum_{k=0}^{K-1} \Delta V_k$. -/
@[expose]
def totalDeltaV {K : ℕ} (dV : Fin K → ℝ) : ℝ :=
  ∑ k, dV k

lemma totalDeltaV_def {K : ℕ} (dV : Fin K → ℝ) :
    totalDeltaV dV = ∑ k, dV k := rfl

theorem totalDeltaV_nonneg {K : ℕ} {dV : Fin K → ℝ} (hdV : ∀ k, 0 ≤ dV k) :
    0 ≤ totalDeltaV dV :=
  Finset.sum_nonneg fun k _ ↦ hdV k

theorem totalDeltaV_mono {K : ℕ} {dV₁ dV₂ : Fin K → ℝ} (h : ∀ k, dV₁ k ≤ dV₂ k) :
    totalDeltaV dV₁ ≤ totalDeltaV dV₂ :=
  Finset.sum_le_sum fun k _ ↦ h k

/-- Additive end-to-end tour duration
$\Delta t_{\mathrm{tour}} = \Delta t_{\mathrm{sci}} + \Delta t_{\mathrm{SOI}} +
\Delta t_{\mathrm{LT}}$. -/
@[expose]
def tourDuration (dtSci dtSOI dtLT : ℝ) : ℝ :=
  dtSci + dtSOI + dtLT

lemma tourDuration_def (dtSci dtSOI dtLT : ℝ) :
    tourDuration dtSci dtSOI dtLT = dtSci + dtSOI + dtLT := rfl

/-- End-to-end tour duration when each science-orbit phase is repeated $N$ times:
$\Delta t_{\mathrm{tour}}(N) = N \, \Delta t_{\mathrm{sci}} + \Delta t_{\mathrm{SOI}} +
\Delta t_{\mathrm{LT}}$. -/
@[expose]
def repeatedTourDuration (dtSci dtSOI dtLT : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) * dtSci + dtSOI + dtLT

lemma repeatedTourDuration_def (dtSci dtSOI dtLT : ℝ) (N : ℕ) :
    repeatedTourDuration dtSci dtSOI dtLT N = (N : ℝ) * dtSci + dtSOI + dtLT := rfl

@[simp, grind =]
lemma repeatedTourDuration_zero (dtSci dtSOI dtLT : ℝ) :
    repeatedTourDuration dtSci dtSOI dtLT 0 = dtSOI + dtLT := by
  simp [repeatedTourDuration_def]

@[simp, grind =]
lemma repeatedTourDuration_one (dtSci dtSOI dtLT : ℝ) :
    repeatedTourDuration dtSci dtSOI dtLT 1 = tourDuration dtSci dtSOI dtLT := by
  simp [repeatedTourDuration_def, tourDuration_def]

lemma repeatedTourDuration_succ (dtSci dtSOI dtLT : ℝ) (N : ℕ) :
    repeatedTourDuration dtSci dtSOI dtLT (N + 1) =
      repeatedTourDuration dtSci dtSOI dtLT N + dtSci := by
  simp only [repeatedTourDuration_def, Nat.cast_add, Nat.cast_one]
  ring

/-- Linear duration increment $\Delta t_{\mathrm{tour}}(N) - \Delta t_{\mathrm{tour}}(1) =
(N - 1) \, \Delta t_{\mathrm{sci}}$ under $N$-fold repetition of science loops. -/
theorem repeatedTourDuration_sub_one (dtSci dtSOI dtLT : ℝ) (N : ℕ) :
    repeatedTourDuration dtSci dtSOI dtLT N - tourDuration dtSci dtSOI dtLT =
      ((N : ℝ) - 1) * dtSci := by
  rw [repeatedTourDuration_def, tourDuration_def]
  ring

/-- For positive single-loop science duration $\Delta t_{\mathrm{sci}} > 0$, total mission
duration is strictly increasing in the repetition count $N$. -/
theorem repeatedTourDuration_strictMono {dtSci : ℝ} (hSci : 0 < dtSci) (dtSOI dtLT : ℝ) :
    StrictMono (repeatedTourDuration dtSci dtSOI dtLT) := by
  intro m n hmn
  rw [repeatedTourDuration_def, repeatedTourDuration_def]
  have hcast : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
  linarith [mul_lt_mul_of_pos_right hcast hSci]

/-- Number of seconds in one Julian day ($86{,}400\,\mathrm{s}$). -/
@[expose]
def secondsPerDay : ℝ := 86400

/-- Electrical energy $E = P_{\mathrm{in}} \, \Delta t_{\mathrm{thrust}}$ consumed by a
constant-power electric propulsion system over thrust duration $\Delta t_{\mathrm{thrust}}$. -/
@[expose]
def thrusterEnergy (power duration : ℝ) : ℝ :=
  power * duration

lemma thrusterEnergy_def (power duration : ℝ) :
    thrusterEnergy power duration = power * duration := rfl

@[simp, grind =]
lemma thrusterEnergy_zero_duration (power : ℝ) : thrusterEnergy power 0 = 0 := by
  rw [thrusterEnergy_def, mul_zero]

theorem thrusterEnergy_nonneg {power duration : ℝ} (hP : 0 ≤ power) (hT : 0 ≤ duration) :
    0 ≤ thrusterEnergy power duration :=
  mul_nonneg hP hT

theorem thrusterEnergy_sum_duration (power : ℝ) {K : ℕ} (dt : Fin K → ℝ) :
    thrusterEnergy power (∑ k, dt k) = ∑ k, thrusterEnergy power (dt k) := by
  simp only [thrusterEnergy_def, Finset.mul_sum]

/-- Tsiolkovsky impulsive propellant consumption
$\Delta m = m_0 (1 - \exp(-\Delta V / (g_0 I_{\mathrm{sp}})))$. -/
@[expose]
noncomputable def tsiolkovskyPropellant (m₀ dV g₀ Isp : ℝ) : ℝ :=
  m₀ * (1 - Real.exp (-dV / (g₀ * Isp)))

lemma tsiolkovskyPropellant_def (m₀ dV g₀ Isp : ℝ) :
    tsiolkovskyPropellant m₀ dV g₀ Isp = m₀ * (1 - Real.exp (-dV / (g₀ * Isp))) := rfl

theorem tsiolkovskyPropellant_nonneg {m₀ dV g₀ Isp : ℝ} (hm₀ : 0 ≤ m₀) (hdV : 0 ≤ dV)
    (hg : 0 < g₀) (hIsp : 0 < Isp) :
    0 ≤ tsiolkovskyPropellant m₀ dV g₀ Isp := by
  rw [tsiolkovskyPropellant_def]
  have hexp : Real.exp (-dV / (g₀ * Isp)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hdV) (mul_pos hg hIsp).le
  exact mul_nonneg hm₀ (sub_nonneg.mpr hexp)

/-- For positive initial mass $m_0 > 0$, Tsiolkovsky propellant consumption is strictly less than
$m_0$. -/
theorem tsiolkovskyPropellant_lt {m₀ : ℝ} (hm₀ : 0 < m₀) (dV g₀ Isp : ℝ) :
    tsiolkovskyPropellant m₀ dV g₀ Isp < m₀ := by
  rw [tsiolkovskyPropellant_def]
  have hexp : 0 < Real.exp (-dV / (g₀ * Isp)) := Real.exp_pos _
  nlinarith

/-- Sequential Tsiolkovsky staging law: burning two impulses $\Delta V_1, \Delta V_2$ in sequence
consumes the same total propellant mass as a single combined impulse $\Delta V_1 + \Delta V_2$. -/
theorem tsiolkovskyPropellant_add (m₀ dV₁ dV₂ : ℝ) {g₀ Isp : ℝ} (hg : g₀ ≠ 0) (hIsp : Isp ≠ 0) :
    tsiolkovskyPropellant m₀ (dV₁ + dV₂) g₀ Isp =
      tsiolkovskyPropellant m₀ dV₁ g₀ Isp +
        tsiolkovskyPropellant (m₀ - tsiolkovskyPropellant m₀ dV₁ g₀ Isp) dV₂ g₀ Isp := by
  simp only [tsiolkovskyPropellant_def]
  have hden : g₀ * Isp ≠ 0 := mul_ne_zero hg hIsp
  have hdiv : -(dV₁ + dV₂) / (g₀ * Isp) = -dV₁ / (g₀ * Isp) + -dV₂ / (g₀ * Isp) := by
    field_simp
    ring
  rw [hdiv, Real.exp_add]
  ring

private lemma stageMass_tsiolkovsky_aux (m₀ : ℝ) {K : ℕ} (dV dm : Fin K → ℝ) {g₀ Isp : ℝ}
    (hg : g₀ ≠ 0) (hIsp : Isp ≠ 0)
    (hstep : ∀ k : Fin K, dm k = tsiolkovskyPropellant (stageMass m₀ dm k.castSucc) (dV k) g₀ Isp) :
    stageMass m₀ dm (Fin.last K) = m₀ * Real.exp (-totalDeltaV dV / (g₀ * Isp)) := by
  induction K with
  | zero =>
    have hsum : totalDeltaV dV = 0 := by simp [totalDeltaV_def]
    simp [hsum]
  | succ K ih =>
    have hlast : Fin.last (K + 1) = (Fin.last K).succ := rfl
    have hsub : ∀ k : Fin K,
        dm k.castSucc =
          tsiolkovskyPropellant (stageMass m₀ (fun i : Fin K ↦ dm i.castSucc) k.castSucc)
            (dV k.castSucc) g₀ Isp := by
      intro k
      rw [← stageMass_castSucc]
      exact hstep k.castSucc
    have ih' := ih (fun k : Fin K ↦ dV k.castSucc) (fun k : Fin K ↦ dm k.castSucc) hsub
    rw [hlast, stageMass_succ, hstep (Fin.last K), tsiolkovskyPropellant_def]
    have hmass_step :
        stageMass m₀ dm (Fin.last K).castSucc -
            stageMass m₀ dm (Fin.last K).castSucc * (1 - Real.exp (-dV (Fin.last K) / (g₀ * Isp))) =
          stageMass m₀ (fun i : Fin K ↦ dm i.castSucc) (Fin.last K) *
            Real.exp (-dV (Fin.last K) / (g₀ * Isp)) := by
      rw [stageMass_castSucc]
      ring
    rw [hmass_step, ih', mul_assoc, ← Real.exp_add]
    congr 1
    have hden : g₀ * Isp ≠ 0 := mul_ne_zero hg hIsp
    have htot : totalDeltaV dV = totalDeltaV (fun k : Fin K ↦ dV k.castSucc) + dV (Fin.last K) := by
      simp [totalDeltaV_def, Fin.sum_univ_castSucc]
    rw [htot]
    field_simp
    ring

/-- Multi-leg Tsiolkovsky staging theorem: if each leg $k$ depletes mass according to
`tsiolkovskyPropellant` from the preceding stage mass, then the final stage mass is
$m_0 \exp(-\Delta V_{\mathrm{tot}} / (g_0 I_{\mathrm{sp}}))$ and cumulative propellant equals
`tsiolkovskyPropellant m₀ (totalDeltaV dV) g₀ Isp`. -/
theorem stageMass_tsiolkovsky (m₀ : ℝ) {K : ℕ} (dV dm : Fin K → ℝ) {g₀ Isp : ℝ}
    (hg : g₀ ≠ 0) (hIsp : Isp ≠ 0)
    (hstep : ∀ k : Fin K, dm k = tsiolkovskyPropellant (stageMass m₀ dm k.castSucc) (dV k) g₀ Isp) :
    stageMass m₀ dm (Fin.last K) = m₀ * Real.exp (-totalDeltaV dV / (g₀ * Isp)) ∧
      totalPropellant dm = tsiolkovskyPropellant m₀ (totalDeltaV dV) g₀ Isp := by
  have hm : stageMass m₀ dm (Fin.last K) = m₀ * Real.exp (-totalDeltaV dV / (g₀ * Isp)) :=
    stageMass_tsiolkovsky_aux m₀ dV dm hg hIsp hstep
  refine ⟨hm, ?_⟩
  rw [totalPropellant_eq_sub_stageMass, hm, tsiolkovskyPropellant_def]
  ring

end SequentialMissionBudget

section FiveILMTourSchedule

/-- Performance summary $(\Delta V, \Delta t, \Delta m)$ of a single inter-moon transfer leg. -/
@[ext]
structure TransferLeg where
  /-- Velocity impulse $\Delta V$ [$\mathrm{m/s}$]. -/
  dV : ℝ
  /-- Transfer duration $\Delta t$ [$\mathrm{day}$]. -/
  dt : ℝ
  /-- Propellant consumption $\Delta m$ [$\mathrm{kg}$]. -/
  dm : ℝ

/-- Table 10 (`tab:inter_moon_transfers`) optimal low-thrust inter-moon transfers between SOIs:
Rh–Di, Di–Te, Te–En, and En–Mi. -/
@[expose]
def fiveILMLegs : Fin 4 → TransferLeg
  | 0 => ⟨1084, 336, 66.8⟩
  | 1 => ⟨876, 246, 48.9⟩
  | 2 => ⟨958, 254, 50.3⟩
  | 3 => ⟨1438, 331, 65.5⟩

/-- Table 10 total velocity impulse $\Delta V = 4356\,\mathrm{m/s}$ across the four inter-moon
low-thrust transfers. -/
theorem fiveILM_totalDeltaV :
    totalDeltaV (fun k ↦ (fiveILMLegs k).dV) = 4356 := by
  rw [totalDeltaV_def, Fin.sum_univ_four]
  norm_num [fiveILMLegs]

/-- Table 10 total low-thrust flight duration $\Delta t_{\mathrm{LT}} = 1167\,\mathrm{days}$. -/
theorem fiveILM_totalLTDuration :
    ∑ k, (fiveILMLegs k).dt = 1167 := by
  rw [Fin.sum_univ_four]
  norm_num [fiveILMLegs]

/-- Table 10 total propellant consumption $\Delta m = 231.5\,\mathrm{kg}$. -/
theorem fiveILM_totalPropellant :
    totalPropellant (fun k ↦ (fiveILMLegs k).dm) = 231.5 := by
  rw [totalPropellant_def, Fin.sum_univ_four]
  norm_num [fiveILMLegs]

/-- Exact sequential spacecraft mass evolution
$1000 \to 933.2 \to 884.3 \to 834.0 \to 768.5\,\mathrm{kg}$ across the four inter-moon
low-thrust transfers starting from $m_0 = 1000\,\mathrm{kg}$. -/
theorem fiveILM_stageMass_values :
    let dm : Fin 4 → ℝ := fun k ↦ (fiveILMLegs k).dm
    stageMass 1000 dm 0 = 1000 ∧
      stageMass 1000 dm 1 = 933.2 ∧
      stageMass 1000 dm 2 = 884.3 ∧
      stageMass 1000 dm 3 = 834.0 ∧
      stageMass 1000 dm 4 = 768.5 := by
  intro dm
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · change (1000 : ℝ) - 66.8 = 933.2; norm_num
  · change (1000 : ℝ) - 66.8 - 48.9 = 884.3; norm_num
  · change (1000 : ℝ) - 66.8 - 48.9 - 50.3 = 834.0; norm_num
  · change (1000 : ℝ) - 66.8 - 48.9 - 50.3 - 65.5 = 768.5; norm_num

/-- Table 11 (`tab:time2soi`) halo-to-SOI manifold transfer entry reporting minimum, maximum, and
optimal flight times [$\mathrm{day}$], halo orbit index in $\{1, \dots, 25\}$, and Northern/Southern
family flag. -/
@[ext]
structure SOIManifoldLeg where
  /-- Minimum family halo-to-SOI flight time $\Delta t^{\min}$ [$\mathrm{day}$]. -/
  dtMin : ℝ
  /-- Maximum family halo-to-SOI flight time $\Delta t^{\max}$ [$\mathrm{day}$]. -/
  dtMax : ℝ
  /-- Selected optimal-transfer halo-to-SOI flight time $\Delta t^{\mathrm{opt}}$ [$\mathrm{day}$].
  -/
  dtOpt : ℝ
  /-- Selected halo orbit index ($1 \le \text{index} \le 25$). -/
  orbitIndex : ℕ
  /-- `true` for Northern halo family, `false` for Southern halo family. -/
  isNorth : Bool

/-- Table 11 (`tab:time2soi`) eight ballistic halo-to-SOI manifold legs across SRh, SDi, STe, SEn,
and SMi. -/
@[expose]
def fiveILMSOILegs : Fin 8 → SOIManifoldLeg
  | 0 => ⟨3.36, 22.23, 3.56, 23, false⟩
  | 1 => ⟨1.99, 13.68, 2.55, 19, false⟩
  | 2 => ⟨1.98, 13.52, 2.08, 24, true⟩
  | 3 => ⟨1.33, 8.16, 1.51, 20, true⟩
  | 4 => ⟨1.34, 6.88, 4.95, 1, false⟩
  | 5 => ⟨0.88, 1.59, 1.02, 19, false⟩
  | 6 => ⟨0.89, 2.03, 1.15, 12, true⟩
  | 7 => ⟨0.57, 1.06, 1.04, 2, true⟩

/-- Every Table 11 halo-to-SOI entry satisfies $0 < \Delta t^{\min} \le \Delta t^{\mathrm{opt}} \le
\Delta t^{\max}$ and has a valid halo index in $\{1, \dots, 25\}$. -/
theorem fiveILMSOILegs_bounds (k : Fin 8) :
    0 < (fiveILMSOILegs k).dtMin ∧
      (fiveILMSOILegs k).dtMin ≤ (fiveILMSOILegs k).dtOpt ∧
      (fiveILMSOILegs k).dtOpt ≤ (fiveILMSOILegs k).dtMax ∧
      1 ≤ (fiveILMSOILegs k).orbitIndex ∧
      (fiveILMSOILegs k).orbitIndex ≤ 25 := by
  fin_cases k <;> norm_num [fiveILMSOILegs]

/-- Cumulative halo-to-SOI manifold flight duration $\Delta t_{\mathrm{SOI}} = 17.86\,\mathrm{days}$
across all eight SOI exit and entry legs in Table 11. -/
theorem fiveILM_totalSOIDuration :
    ∑ k, (fiveILMSOILegs k).dtOpt = 17.86 := by
  rw [Fin.sum_univ_eight]
  norm_num [fiveILMSOILegs]

/-- Classification of the three phase types in the end-to-end mission timeline (Table 12). -/
inductive PhaseKind where
  /-- Unpowered homoclinic/heteroclinic lunar science orbit. -/
  | science
  /-- Ballistic halo-to-SOI or SOI-to-halo invariant manifold leg. -/
  | soi
  /-- Propelled inter-moon low-thrust transfer arc. -/
  | lowThrust
  deriving DecidableEq

/-- Single row of the end-to-end mission budget and timeline (Table 12, `tab:mission_budget`). -/
@[ext]
structure TourPhase where
  /-- Phase category (science orbit, SOI manifold leg, or low-thrust transfer). -/
  kind : PhaseKind
  /-- Phase duration $\Delta t$ [$\mathrm{day}$]. -/
  dt : ℝ
  /-- Velocity impulse $\Delta V$ [$\mathrm{m/s}$]. -/
  dV : ℝ
  /-- Continuous thrust duration [$\mathrm{day}$]. -/
  dtThrust : ℝ
  /-- Propellant consumed $\Delta m$ [$\mathrm{kg}$]. -/
  dm : ℝ
  /-- Spacecraft mass at phase completion [$\mathrm{kg}$]. -/
  finalMass : ℝ

/-- Complete 17-phase end-to-end Rhea-to-Mimas mission schedule from Table 12
(`tab:mission_budget`). -/
@[expose]
def fiveILMTourPhases : Fin 17 → TourPhase
  | 0  => ⟨.science,   6.13, 0,    0,   0,    1000.0⟩
  | 1  => ⟨.soi,       3.56, 0,    0,   0,    1000.0⟩
  | 2  => ⟨.lowThrust, 336,  1084, 336, 66.8, 933.2⟩
  | 3  => ⟨.soi,       2.55, 0,    0,   0,    933.2⟩
  | 4  => ⟨.science,   5.25, 0,    0,   0,    933.2⟩
  | 5  => ⟨.soi,       2.08, 0,    0,   0,    933.2⟩
  | 6  => ⟨.lowThrust, 246,  876,  246, 48.9, 884.3⟩
  | 7  => ⟨.soi,       1.51, 0,    0,   0,    884.3⟩
  | 8  => ⟨.science,   3.50, 0,    0,   0,    884.3⟩
  | 9  => ⟨.soi,       4.95, 0,    0,   0,    884.3⟩
  | 10 => ⟨.lowThrust, 254,  958,  254, 50.3, 834.0⟩
  | 11 => ⟨.soi,       1.02, 0,    0,   0,    834.0⟩
  | 12 => ⟨.science,   1.64, 0,    0,   0,    834.0⟩
  | 13 => ⟨.soi,       1.15, 0,    0,   0,    834.0⟩
  | 14 => ⟨.lowThrust, 331,  1438, 331, 65.5, 768.5⟩
  | 15 => ⟨.soi,       1.04, 0,    0,   0,    768.5⟩
  | ⟨_ + 16, _⟩ => ⟨.science, 1.36, 0, 0, 0, 768.5⟩

/-- Exact verification of Table 12 totals and sequential mass consistency across all 17 phases:
$\Delta V = 4356\,\mathrm{m/s}$, cumulative thrust time $= 1167\,\mathrm{days}$,
$\Delta m = 231.5\,\mathrm{kg}$, and exact phase-by-phase mass evolution from $1000\,\mathrm{kg}$ to
$768.5\,\mathrm{kg}$. -/
theorem fiveILM_phases_mass_consistent :
    totalDeltaV (fun k ↦ (fiveILMTourPhases k).dV) = 4356 ∧
      (∑ k, (fiveILMTourPhases k).dtThrust) = 1167 ∧
      totalPropellant (fun k ↦ (fiveILMTourPhases k).dm) = 231.5 ∧
      ∀ k : Fin 17,
        stageMass 1000 (fun j ↦ (fiveILMTourPhases j).dm) k.succ =
          (fiveILMTourPhases k).finalMass := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [totalDeltaV_def, Fin.sum_univ_succ, fiveILMTourPhases]
    norm_num
  · simp only [Fin.sum_univ_succ, fiveILMTourPhases]
    norm_num
  · simp only [totalPropellant_def, Fin.sum_univ_succ, fiveILMTourPhases]
    norm_num
  · intro k
    refine Fin.induction ?_ (fun i ih ↦ ?_) k
    · change stageMass 1000 (fun j ↦ (fiveILMTourPhases j).dm) 0 -
          (fiveILMTourPhases 0).dm = (fiveILMTourPhases 0).finalMass
      rw [stageMass_zero]
      norm_num [fiveILMTourPhases]
    · have hcast : i.succ.castSucc = i.castSucc.succ := rfl
      rw [stageMass_succ, hcast, ih]
      fin_cases i <;> norm_num [fiveILMTourPhases]

/-- Exact breakdown of the Table 12 end-to-end tour duration into single-loop science orbits
($17.88\,\mathrm{days}$), halo-to-SOI manifold legs ($17.86\,\mathrm{days}$), and low-thrust
inter-moon arcs ($1167\,\mathrm{days}$), summing to $1202.74\,\mathrm{days}$ (rounded to
$1203\,\mathrm{days}$ in Table 12). -/
theorem fiveILM_phases_totalDuration :
    (∑ k ∈ Finset.univ.filter (fun k ↦ (fiveILMTourPhases k).kind = .science),
        (fiveILMTourPhases k).dt) = 17.88 ∧
      (∑ k ∈ Finset.univ.filter (fun k ↦ (fiveILMTourPhases k).kind = .soi),
        (fiveILMTourPhases k).dt) = 17.86 ∧
      (∑ k ∈ Finset.univ.filter (fun k ↦ (fiveILMTourPhases k).kind = .lowThrust),
        (fiveILMTourPhases k).dt) = 1167 ∧
      (∑ k, (fiveILMTourPhases k).dt) = tourDuration 17.88 17.86 1167 ∧
      tourDuration 17.88 17.86 1167 = 1202.74 ∧
      |tourDuration 17.88 17.86 1167 - 1203| < 0.3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_filter]
    simp only [Fin.sum_univ_succ, fiveILMTourPhases, ↓reduceIte]
    norm_num
  · rw [Finset.sum_filter]
    simp only [Fin.sum_univ_succ, fiveILMTourPhases]
    norm_num
  · rw [Finset.sum_filter]
    simp only [Fin.sum_univ_succ, fiveILMTourPhases]
    norm_num
  · simp only [tourDuration_def, Fin.sum_univ_succ, fiveILMTourPhases]
    norm_num
  · rw [tourDuration_def]
    norm_num
  · rw [tourDuration_def]
    norm_num

/-- Section 5.3 $N = 100$ science-orbit repetition benchmark (reconciling the prose statement
that duration increases "to approximately 5 years"): repeating each of the five lunar science orbits
$100$ times accumulates $1788\,\mathrm{days}$ ($\approx 4.90$ Julian years) of science dwelling
alone, while the total end-to-end mission duration is $2972.86\,\mathrm{days}$ ($\approx 8.14$
Julian years). -/
theorem fiveILM_hundredLoops_benchmark :
    (100 : ℝ) * 17.88 = 1788 ∧
      |(100 : ℝ) * 17.88 / 365.25 - 5| < 0.11 ∧
      repeatedTourDuration 17.88 17.86 1167 100 = 2972.86 ∧
      8 < repeatedTourDuration 17.88 17.86 1167 100 / 365.25 ∧
      repeatedTourDuration 17.88 17.86 1167 100 / 365.25 < 8.2 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  simp only [repeatedTourDuration_def]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Section 5.3 continuous electric-thruster energy consumption at
$P_{\mathrm{in}} = 640\,\mathrm{W}$ over the cumulative thrust duration of $1167\,\mathrm{days}$:
$E = 640 \times (1167 \times 86400) = 64{,}530{,}432{,}000\,\mathrm{J}$
($\approx 64.53\,\mathrm{GJ}$). -/
theorem fiveILM_thrusterEnergy_640W :
    thrusterEnergy 640 (1167 * secondsPerDay) = 64530432000 := by
  rw [thrusterEnergy_def, secondsPerDay]
  norm_num

end FiveILMTourSchedule

section CoplanarComparisonAndTable13

/-- Circular orbital speed $v_c = \sqrt{\mu_1 / r}$ at radius $r$ around a primary with
gravitational parameter $\mu_1$. -/
@[expose]
noncomputable def circularSpeed (μ₁ r : ℝ) : ℝ :=
  Real.sqrt (μ₁ / r)

lemma circularSpeed_def (μ₁ r : ℝ) :
    circularSpeed μ₁ r = Real.sqrt (μ₁ / r) := rfl

/-- Semi-major axis $a_{\mathrm{Hoh}} = (r_A + r_B) / 2$ of a coplanar Hohmann transfer ellipse
between circular orbits of radii $r_A$ and $r_B$. -/
@[expose]
noncomputable def hohmannSemiMajorAxis (rA rB : ℝ) : ℝ :=
  (rA + rB) / 2

lemma hohmannSemiMajorAxis_def (rA rB : ℝ) :
    hohmannSemiMajorAxis rA rB = (rA + rB) / 2 := rfl

/-- Magnitude of the first Hohmann tangential impulse $|\Delta V_1|$ at circular radius $r_A$
entering the transfer ellipse to radius $r_B$. -/
@[expose]
noncomputable def hohmannBurnOne (μ₁ rA rB : ℝ) : ℝ :=
  |Real.sqrt (2 * μ₁ * rB / (rA * (rA + rB))) - Real.sqrt (μ₁ / rA)|

lemma hohmannBurnOne_def (μ₁ rA rB : ℝ) :
    hohmannBurnOne μ₁ rA rB =
      |Real.sqrt (2 * μ₁ * rB / (rA * (rA + rB))) - Real.sqrt (μ₁ / rA)| := rfl

/-- Magnitude of the second Hohmann tangential impulse $|\Delta V_2|$ circularizing at radius
$r_B$ from the transfer ellipse originating at $r_A$. -/
@[expose]
noncomputable def hohmannBurnTwo (μ₁ rA rB : ℝ) : ℝ :=
  |Real.sqrt (μ₁ / rB) - Real.sqrt (2 * μ₁ * rA / (rB * (rA + rB)))|

lemma hohmannBurnTwo_def (μ₁ rA rB : ℝ) :
    hohmannBurnTwo μ₁ rA rB =
      |Real.sqrt (μ₁ / rB) - Real.sqrt (2 * μ₁ * rA / (rB * (rA + rB)))| := rfl

/-- Total two-impulse Hohmann velocity cost
$\Delta V_{\mathrm{Hoh}} = |\Delta V_1| + |\Delta V_2|$. -/
@[expose]
noncomputable def hohmannDeltaV (μ₁ rA rB : ℝ) : ℝ :=
  hohmannBurnOne μ₁ rA rB + hohmannBurnTwo μ₁ rA rB

lemma hohmannDeltaV_def (μ₁ rA rB : ℝ) :
    hohmannDeltaV μ₁ rA rB = hohmannBurnOne μ₁ rA rB + hohmannBurnTwo μ₁ rA rB := rfl

/-- Half-ellipse Hohmann transfer flight time
$\Delta t_{\mathrm{Hoh}} = \pi \sqrt{(r_A + r_B)^3 / (8 \mu_1)}$. -/
@[expose]
noncomputable def hohmannTime (μ₁ rA rB : ℝ) : ℝ :=
  Real.pi * Real.sqrt ((rA + rB) ^ 3 / (8 * μ₁))

lemma hohmannTime_def (μ₁ rA rB : ℝ) :
    hohmannTime μ₁ rA rB = Real.pi * Real.sqrt ((rA + rB) ^ 3 / (8 * μ₁)) := rfl

/-- Tangential low-thrust coplanar circle-to-circle (Edelbaum) velocity cost
$\Delta V_{\mathrm{LT}} = |\sqrt{\mu_1 / r_A} - \sqrt{\mu_1 / r_B}|$. -/
@[expose]
noncomputable def edelbaumDeltaV (μ₁ rA rB : ℝ) : ℝ :=
  |Real.sqrt (μ₁ / rA) - Real.sqrt (μ₁ / rB)|

lemma edelbaumDeltaV_def (μ₁ rA rB : ℝ) :
    edelbaumDeltaV μ₁ rA rB = |Real.sqrt (μ₁ / rA) - Real.sqrt (μ₁ / rB)| := rfl

@[simp, grind =]
lemma hohmannDeltaV_self (μ₁ r : ℝ) : hohmannDeltaV μ₁ r r = 0 := by
  have h1 : 2 * μ₁ * r / (r * (r + r)) = μ₁ / r := by
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · field_simp
      ring
  simp [hohmannDeltaV_def, hohmannBurnOne_def, hohmannBurnTwo_def, h1]

@[simp, grind =]
lemma edelbaumDeltaV_self (μ₁ r : ℝ) : edelbaumDeltaV μ₁ r r = 0 := by
  simp [edelbaumDeltaV_def]

/-- Symmetry of the two-impulse Hohmann $\Delta V$ under swapping departure and arrival radii. -/
theorem hohmannDeltaV_comm (μ₁ rA rB : ℝ) :
    hohmannDeltaV μ₁ rA rB = hohmannDeltaV μ₁ rB rA := by
  rw [hohmannDeltaV_def, hohmannDeltaV_def, hohmannBurnOne_def, hohmannBurnTwo_def,
    hohmannBurnOne_def, hohmannBurnTwo_def, add_comm rA rB, add_comm,
    abs_sub_comm (Real.sqrt (μ₁ / rB)),
    abs_sub_comm (Real.sqrt (2 * μ₁ * rB / (rA * (rB + rA))))]

/-- Symmetry of the tangential low-thrust circle-to-circle $\Delta V$ under swapping departure
and arrival radii. -/
theorem edelbaumDeltaV_comm (μ₁ rA rB : ℝ) :
    edelbaumDeltaV μ₁ rA rB = edelbaumDeltaV μ₁ rB rA := by
  rw [edelbaumDeltaV_def, edelbaumDeltaV_def, abs_sub_comm]

/-- Symmetry of the Hohmann transfer flight time under swapping departure and arrival radii. -/
theorem hohmannTime_comm (μ₁ rA rB : ℝ) :
    hohmannTime μ₁ rA rB = hohmannTime μ₁ rB rA := by
  rw [hohmannTime_def, hohmannTime_def, add_comm rA rB]

/-- Positivity of the Hohmann half-ellipse flight time for $\mu_1 > 0$ and $r_A, r_B > 0$. -/
theorem hohmannTime_pos {μ₁ rA rB : ℝ} (hμ : 0 < μ₁) (hrA : 0 < rA) (hrB : 0 < rB) :
    0 < hohmannTime μ₁ rA rB := by
  rw [hohmannTime_def]
  exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr (div_pos (pow_pos (by linarith) 3) (by linarith)))

private lemma hohmannDeltaV_lt_edelbaumDeltaV_of_lt {μ₁ rA rB : ℝ}
    (hμ : 0 < μ₁) (hrA : 0 < rA) (hlt : rA < rB) :
    hohmannDeltaV μ₁ rA rB < edelbaumDeltaV μ₁ rA rB := by
  have hrB : 0 < rB := lt_trans hrA hlt
  have hsum : 0 < rA + rB := by linarith
  have h1 : μ₁ / rA < 2 * μ₁ * rB / (rA * (rA + rB)) := by
    rw [div_lt_div_iff₀ hrA (mul_pos hrA hsum)]
    nlinarith [mul_pos hμ hrA]
  have h2 : 2 * μ₁ * rA / (rB * (rA + rB)) < μ₁ / rB := by
    rw [div_lt_div_iff₀ (mul_pos hrB hsum) hrB]
    nlinarith [mul_pos hμ hrB]
  have h3 : μ₁ / rB < μ₁ / rA := div_lt_div_of_pos_left hμ hrA hlt
  have hb1 : hohmannBurnOne μ₁ rA rB =
      Real.sqrt (2 * μ₁ * rB / (rA * (rA + rB))) - Real.sqrt (μ₁ / rA) := by
    rw [hohmannBurnOne_def, abs_of_pos (sub_pos.mpr (Real.sqrt_lt_sqrt (by positivity) h1))]
  have hb2 : hohmannBurnTwo μ₁ rA rB =
      Real.sqrt (μ₁ / rB) - Real.sqrt (2 * μ₁ * rA / (rB * (rA + rB))) := by
    rw [hohmannBurnTwo_def, abs_of_pos (sub_pos.mpr (Real.sqrt_lt_sqrt (by positivity) h2))]
  have hed : edelbaumDeltaV μ₁ rA rB = Real.sqrt (μ₁ / rA) - Real.sqrt (μ₁ / rB) := by
    rw [edelbaumDeltaV_def, abs_of_pos (sub_pos.mpr (Real.sqrt_lt_sqrt (by positivity) h3))]
  rw [hohmannDeltaV_def, hb1, hb2, hed]
  set sμ := Real.sqrt μ₁
  set sA := Real.sqrt rA
  set sB := Real.sqrt rB
  set sAB := Real.sqrt (rA + rB)
  set s2 := Real.sqrt 2
  have hsμ : 0 < sμ := Real.sqrt_pos.mpr hμ
  have hsA : 0 < sA := Real.sqrt_pos.mpr hrA
  have hsB : 0 < sB := Real.sqrt_pos.mpr hrB
  have hsAB : 0 < sAB := Real.sqrt_pos.mpr hsum
  have hs2 : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hsA_lt_sB : sA < sB := Real.sqrt_lt_sqrt hrA.le hlt
  have hrA_sq : sA ^ 2 = rA := Real.sq_sqrt hrA.le
  have hrB_sq : sB ^ 2 = rB := Real.sq_sqrt hrB.le
  have hrAB_sq : sAB ^ 2 = rA + rB := Real.sq_sqrt hsum.le
  have hr2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hqA : Real.sqrt (μ₁ / rA) = sμ / sA := Real.sqrt_div hμ.le rA
  have hqB : Real.sqrt (μ₁ / rB) = sμ / sB := Real.sqrt_div hμ.le rB
  have hq1 : Real.sqrt (2 * μ₁ * rB / (rA * (rA + rB))) = s2 * sμ * sB / (sA * sAB) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul hrA.le]
  have hq2 : Real.sqrt (2 * μ₁ * rA / (rB * (rA + rB))) = s2 * sμ * sA / (sB * sAB) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul hrB.le]
  rw [hqA, hqB, hq1, hq2]
  have hkey : s2 * (sB + sA) < 2 * sAB := by
    have hsq_lt : (s2 * (sB + sA)) ^ 2 < (2 * sAB) ^ 2 := by
      have hdiff : (2 * sAB) ^ 2 - (s2 * (sB + sA)) ^ 2 = 2 * (sB - sA) ^ 2 := by
        calc
          (2 * sAB) ^ 2 - (s2 * (sB + sA)) ^ 2
              = 4 * sAB ^ 2 - s2 ^ 2 * (sB + sA) ^ 2 := by ring
          _ = 4 * (rA + rB) - 2 * (sB + sA) ^ 2 := by rw [hrAB_sq, hr2_sq]
          _ = 4 * (sA ^ 2 + sB ^ 2) - 2 * (sB + sA) ^ 2 := by rw [hrA_sq, hrB_sq]
          _ = 2 * (sB - sA) ^ 2 := by ring
      linarith [sq_pos_of_pos (sub_pos.mpr hsA_lt_sB)]
    nlinarith [mul_pos hs2 (add_pos hsB hsA), hsAB]
  have hfactor :
      (sμ / sA - sμ / sB) -
        ((s2 * sμ * sB / (sA * sAB) - sμ / sA) + (sμ / sB - s2 * sμ * sA / (sB * sAB))) =
      sμ * (sB - sA) * (2 * sAB - s2 * (sB + sA)) / (sA * sB * sAB) := by
    field_simp [hsA.ne', hsB.ne', hsAB.ne']
    ring
  rw [← sub_pos, hfactor]
  exact div_pos (mul_pos (mul_pos hsμ (sub_pos.mpr hsA_lt_sB)) (sub_pos.mpr hkey))
    (mul_pos (mul_pos hsA hsB) hsAB)

/-- Between any two distinct coplanar circular orbits ($r_A \ne r_B$, $r_A, r_B > 0$), the
two-impulse Hohmann transfer strictly requires less $\Delta V$ than a continuous tangential
low-thrust circle-to-circle spiral: $\Delta V_{\mathrm{Hoh}} < \Delta V_{\mathrm{LT}}$
(matching every row of Table 13). -/
theorem hohmannDeltaV_lt_edelbaumDeltaV {μ₁ rA rB : ℝ}
    (hμ : 0 < μ₁) (hrA : 0 < rA) (hrB : 0 < rB) (hne : rA ≠ rB) :
    hohmannDeltaV μ₁ rA rB < edelbaumDeltaV μ₁ rA rB := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hohmannDeltaV_lt_edelbaumDeltaV_of_lt hμ hrA hlt
  · rw [hohmannDeltaV_comm, edelbaumDeltaV_comm]
    exact hohmannDeltaV_lt_edelbaumDeltaV_of_lt hμ hrB hgt

/-- Table 13 (`tab:comparison`) reference unperturbed planar tangential low-thrust
circle-to-circle transfers for $m_0 = 1000\,\mathrm{kg}$. -/
@[expose]
def table13LTCircleLegs : Fin 4 → TransferLeg
  | 0 => ⟨1542, 472, 93.5⟩
  | 1 => ⟨1320, 407, 73.2⟩
  | 2 => ⟨1278, 395, 65.2⟩
  | 3 => ⟨1675, 510, 77.8⟩

/-- Table 13 (`tab:comparison`) reference coplanar chemical Hohmann transfers
($I_{\mathrm{sp}} = 300\,\mathrm{s}$, $m_0 = 1000\,\mathrm{kg}$). -/
@[expose]
def table13HohmannLegs : Fin 4 → TransferLeg
  | 0 => ⟨1531, 1.79, 405⟩
  | 1 => ⟨1315, 1.15, 214⟩
  | 2 => ⟨1274, 0.81, 134⟩
  | 3 => ⟨1668, 0.57, 107⟩

/-- Exact verification of Table 13 totals for tangential low-thrust circle-to-circle
($\Delta V = 5815\,\mathrm{m/s}$, $\Delta t = 1784\,\mathrm{days}$, $\Delta m = 309.7\,\mathrm{kg}$)
and chemical Hohmann ($\Delta V = 5788\,\mathrm{m/s}$, $\Delta t = 4.32\,\mathrm{days}$,
$\Delta m = 860\,\mathrm{kg}$). -/
theorem table13_reference_totals :
    totalDeltaV (fun k ↦ (table13LTCircleLegs k).dV) = 5815 ∧
      (∑ k, (table13LTCircleLegs k).dt) = 1784 ∧
      totalPropellant (fun k ↦ (table13LTCircleLegs k).dm) = 309.7 ∧
      totalDeltaV (fun k ↦ (table13HohmannLegs k).dV) = 5788 ∧
      (∑ k, (table13HohmannLegs k).dt) = 4.32 ∧
      totalPropellant (fun k ↦ (table13HohmannLegs k).dm) = 860 ∧
      ∀ k : Fin 4, (table13HohmannLegs k).dV < (table13LTCircleLegs k).dV := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [totalDeltaV_def, Fin.sum_univ_four]; norm_num [table13LTCircleLegs]
  · rw [Fin.sum_univ_four]; norm_num [table13LTCircleLegs]
  · rw [totalPropellant_def, Fin.sum_univ_four]; norm_num [table13LTCircleLegs]
  · rw [totalDeltaV_def, Fin.sum_univ_four]; norm_num [table13HohmannLegs]
  · rw [Fin.sum_univ_four]; norm_num [table13HohmannLegs]
  · rw [totalPropellant_def, Fin.sum_univ_four]; norm_num [table13HohmannLegs]
  · intro k; fin_cases k <;> norm_num [table13HohmannLegs, table13LTCircleLegs]

/-- Exact leg-by-leg and cumulative $\Delta V$, transfer-time, and propellant savings of the
HIM-assisted 3D low-thrust tour ($4356\,\mathrm{m/s}$, $1167\,\mathrm{days}$, $231.5\,\mathrm{kg}$)
over unperturbed tangential LT circle-to-circle transfers ($5815\,\mathrm{m/s}$,
$1784\,\mathrm{days}$, $309.7\,\mathrm{kg}$): saves $1459\,\mathrm{m/s}$, $617\,\mathrm{days}$,
and $78.2\,\mathrm{kg}$ of propellant. -/
theorem fiveILM_savings_over_ltCircle :
    (∀ k : Fin 4,
      (fiveILMLegs k).dV < (table13LTCircleLegs k).dV ∧
        (fiveILMLegs k).dt < (table13LTCircleLegs k).dt ∧
        (fiveILMLegs k).dm < (table13LTCircleLegs k).dm) ∧
      totalDeltaV (fun k ↦ (table13LTCircleLegs k).dV) -
        totalDeltaV (fun k ↦ (fiveILMLegs k).dV) = 1459 ∧
      (∑ k, (table13LTCircleLegs k).dt) - (∑ k, (fiveILMLegs k).dt) = 617 ∧
      totalPropellant (fun k ↦ (table13LTCircleLegs k).dm) -
        totalPropellant (fun k ↦ (fiveILMLegs k).dm) = 78.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num [fiveILMLegs, table13LTCircleLegs]
  · rw [fiveILM_totalDeltaV, table13_reference_totals.1]
    norm_num
  · rw [fiveILM_totalLTDuration, table13_reference_totals.2.1]
    norm_num
  · rw [fiveILM_totalPropellant, table13_reference_totals.2.2.1]
    norm_num

/-- Exact leg-by-leg and cumulative $\Delta V$, propellant, and delivered-mass gains of the
HIM-assisted 3D low-thrust tour ($4356\,\mathrm{m/s}$, $231.5\,\mathrm{kg}$ propellant,
$768.5\,\mathrm{kg}$ final mass) over chemical Hohmann transfers ($5788\,\mathrm{m/s}$,
$860\,\mathrm{kg}$ propellant, $140\,\mathrm{kg}$ final mass): saves $1432\,\mathrm{m/s}$ and
$628.5\,\mathrm{kg}$ of propellant. -/
theorem fiveILM_savings_over_hohmann :
    (∀ k : Fin 4,
      (fiveILMLegs k).dV < (table13HohmannLegs k).dV ∧
        (fiveILMLegs k).dm < (table13HohmannLegs k).dm) ∧
      totalDeltaV (fun k ↦ (table13HohmannLegs k).dV) -
        totalDeltaV (fun k ↦ (fiveILMLegs k).dV) = 1432 ∧
      totalPropellant (fun k ↦ (table13HohmannLegs k).dm) -
        totalPropellant (fun k ↦ (fiveILMLegs k).dm) = 628.5 ∧
      stageMass 1000 (fun k ↦ (fiveILMLegs k).dm) (Fin.last 4) -
        stageMass 1000 (fun k ↦ (table13HohmannLegs k).dm) (Fin.last 4) = 628.5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num [fiveILMLegs, table13HohmannLegs]
  · rw [fiveILM_totalDeltaV, table13_reference_totals.2.2.2.1]
    norm_num
  · rw [fiveILM_totalPropellant, table13_reference_totals.2.2.2.2.2.1]
    norm_num
  · rw [stageMass_last, stageMass_last, fiveILM_totalPropellant,
      table13_reference_totals.2.2.2.2.2.1]
    norm_num

end CoplanarComparisonAndTable13

end Papers.arxiv_2603_07085
