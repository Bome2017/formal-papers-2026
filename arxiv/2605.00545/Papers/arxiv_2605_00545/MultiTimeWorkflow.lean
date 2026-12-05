module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Ying, Yuxuan Wang, Bowen Yang, Peijie
   Zhou, Lei Zhang, "Beyond Continuity: Simulation-free Reconstruction of Discrete Branching
   Dynamics from Single-cell Snapshots", arXiv:2605.00545 (v1),
   https://arxiv.org/abs/2605.00545v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2605_00545.Defs

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Multi-Time Dynamic RUOT Trajectory Concatenation and Action Decomposition

Formalizes the multi-time dynamic Regularized Unbalanced Optimal Transport (RUOT) trajectory
concatenation theory, interval action additivity, and subinterval minimizer equivalence of
`arXiv:2605.00545v1` (Section 5 and Appendix A.4) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_00545.RUOTTrajectory`,
  `Papers.arxiv_2605_00545.ruotSliceCost`,
  `Papers.arxiv_2605_00545.ruotIntervalAction`,
  `Papers.arxiv_2605_00545.IsAdmissibleTwoTimeRUOT`,
  `Papers.arxiv_2605_00545.IsAdmissibleMultiTimeRUOT`,
  `Papers.arxiv_2605_00545.concatRUOTTrajectories`: dynamic RUOT trajectory triples $(\rho, u, g)$
  governed piecewise by `SatisfiesFokkerPlanckSourceAt`, two-time and multi-time admissibility, and
  piecewise time-interval concatenation.
- `Papers.arxiv_2605_00545.IsAdmissibleMultiTimeRUOT.restrict`,
  `Papers.arxiv_2605_00545.IsAdmissibleMultiTimeRUOT.ruotIntervalAction_eq_sum`,
  `Papers.arxiv_2605_00545.isAdmissibleMultiTimeRUOT_concatRUOTTrajectories`,
  `Papers.arxiv_2605_00545.ruotIntervalAction_concatRUOTTrajectories`: restriction of multi-time
  admissible trajectories to subintervals, concatenation admissibility, and interval action
  additivity.
- `Papers.arxiv_2605_00545.multiTimeAction_sInf_eq_sum`,
  `Papers.arxiv_2605_00545.ruotMultiTimeCost_eq_sum`,
  `Papers.arxiv_2605_00545.ruotMultiTimeHalfCost_eq_sum`,
  `Papers.arxiv_2605_00545.IsMultiTimeRUOTMinimizer.restrict`,
  `Papers.arxiv_2605_00545.isMultiTimeRUOTMinimizer_concatRUOTTrajectories_iff`,
  `Papers.arxiv_2605_00545.isMultiTimeRUOTHalfCost_minimizer_concatRUOTTrajectories_iff`: exact
  multi-time RUOT infimum decomposition and equivalence between multi-time optimality and
  subinterval two-time optimality.
- `Papers.arxiv_2605_00545.heatGrowthTrajectory`,
  `Papers.arxiv_2605_00545.heatGrowthTrajectory_satisfiesFokkerPlanckSourceAt`,
  `Papers.arxiv_2605_00545.heatGrowthTrajectory_isAdmissibleMultiTimeRUOT`,
  `Papers.arxiv_2605_00545.isMultiTimeRUOTMinimizer_heatGrowthTrajectory_zero`,
  `Papers.arxiv_2605_00545.not_continuousAt_concatRUOTTrajectories_const_drift`,
  `Papers.arxiv_2605_00545.dynamicWfrPdeCost`,
  `Papers.arxiv_2605_00545.ruotNoGrowthCost`,
  `Papers.arxiv_2605_00545.ruotTwoTimeCost_le_ruotNoGrowthCost`: 3-time-point unbalanced Gaussian
  heat-flow admissibility and minimizer witnesses, velocity discontinuity witness under independent
  subinterval concatenation, dynamic WFR PDE reduction ($\nu = 0$,
  $\Psi(g) = \frac{\delta^2}{2}g^2$), and zero-growth RUOT limit reduction ($g_t \equiv 0$).

## Source correspondence

Read against `camera_ready.tex` (`arXiv:2605.00545v1`):
- Section 3.2 Eq. `\label{Dynamic WFR}` (lines 273–279): `dynamicWfrPdeCost`,
  `dynamicWfrPdeCost_eq_sInf`.
- Section 5 Eq. `\label{MM-RUOT}`, Proposition 5.1 `\label{prop:mm-ruot}` (lines 564–576), and
  Appendix A.4 `\label{pf:mm-ruot}` & Remark (lines 937–1015): `RUOTTrajectory`, `ruotSliceCost`,
  `ruotIntervalAction`, `IsAdmissibleTwoTimeRUOT`, `IsAdmissibleMultiTimeRUOT`, `ruotTwoTimeCost`,
  `ruotMultiTimeCost`, `ruotMultiTimeHalfCost`, `concatRUOTTrajectories`,
  `IsAdmissibleMultiTimeRUOT.restrict`, `IsAdmissibleMultiTimeRUOT.ruotIntervalAction_eq_sum`,
  `isAdmissibleMultiTimeRUOT_concatRUOTTrajectories`, `ruotIntervalAction_concatRUOTTrajectories`,
  `multiTimeAction_sInf_eq_sum`, `ruotMultiTimeCost_eq_sum`, `ruotMultiTimeHalfCost_eq_sum`,
  `IsTwoTimeRUOTMinimizer`, `IsMultiTimeRUOTMinimizer`, `IsMultiTimeRUOTMinimizer.restrict`,
  `isMultiTimeRUOTMinimizer_concatRUOTTrajectories_iff`,
  `isMultiTimeRUOTHalfCost_minimizer_concatRUOTTrajectories_iff`, `heatGrowthTrajectory`,
  `heatGrowthTrajectory_satisfiesFokkerPlanckSourceAt`,
  `heatGrowthTrajectory_isAdmissibleMultiTimeRUOT`,
  `isMultiTimeRUOTMinimizer_heatGrowthTrajectory_zero`,
  `not_continuousAt_concatRUOTTrajectories_const_drift`.
- Appendix D.1 lines 1811–1816 (`\text{RUOT}_{\text{no growth}}`): `ruotNoGrowthCost`,
  `ruotTwoTimeCost_le_ruotNoGrowthCost`.
- Scaling note: Section 5 Eq. `\label{MM-RUOT}` (line 568) writes a global prefactor
  $(t_K - t_0) / 2$, whereas Appendix A.4 `\label{pf:mm-ruot}` (lines 946, 965, 973, 981) uses
  $(t_K - t_0)$ so interval weights $(t_K - t_0) / (t_k - t_{k-1})$ match two-time prefactors
  $(t_k - t_{k-1})$. Both `ruotMultiTimeCost` and `ruotMultiTimeHalfCost` and their minimizer
  equivalences are formalized.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_00545

open Filter InnerProductSpace Laplacian MeasureTheory Real Set
open scoped RealInnerProductSpace Topology

/-! ### Multi-time RUOT trajectory concatenation and cost decomposition -/

section MultiTimeRUOT

/-- Dynamic Regularized Unbalanced Optimal Transport (RUOT) trajectory triple $(\rho, \bm{u}, g)$
on `EuclideanSpace ℝ (Fin d)`, consisting of time-indexed spatial density `ρ`, drift velocity field
`u`, and instantaneous scalar growth rate `g`. -/
@[ext]
structure RUOTTrajectory (d : ℕ) where
  /-- Time-dependent spatial density $\rho_t(\bm{x})$. -/
  ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Time-dependent spatial drift velocity $\bm{u}_t(\bm{x})$. -/
  u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  /-- Time-dependent scalar growth rate $g_t(\bm{x})$. -/
  g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ

variable {d : ℕ}

/-- Spatial RUOT action slice integral at time `t`:
$\int_{\mathbb{R}^d} \left(\frac{1}{2}\|\bm{u}_t(\bm{x})\|_2^2 + \Psi(g_t(\bm{x}))\right)
\rho_t(\bm{x})\,\mathrm{d}\bm{x}$. -/
def ruotSliceCost (Ψ : ℝ → ℝ) (traj : RUOTTrajectory d) (t : ℝ) : ℝ :=
  ∫ x, (1 / 2 * ‖traj.u t x‖ ^ 2 + Ψ (traj.g t x)) * traj.ρ t x

/-- Definitional unfolding of `ruotSliceCost`. -/
theorem ruotSliceCost_def (Ψ : ℝ → ℝ) (traj : RUOTTrajectory d) (t : ℝ) :
    ruotSliceCost Ψ traj t =
      ∫ x, (1 / 2 * ‖traj.u t x‖ ^ 2 + Ψ (traj.g t x)) * traj.ρ t x := by
  rfl

/-- Time-integrated RUOT action over the compact interval `[a, b]`:
$\int_{[a, b]} \int_{\mathbb{R}^d} \left(\frac{1}{2}\|\bm{u}_t(\bm{x})\|_2^2 +
\Psi(g_t(\bm{x}))\right)\rho_t(\bm{x})\,\mathrm{d}\bm{x}\,\mathrm{d}t$. -/
def ruotIntervalAction (Ψ : ℝ → ℝ) (traj : RUOTTrajectory d) (a b : ℝ) : ℝ :=
  ∫ t in Icc a b, ruotSliceCost Ψ traj t

/-- Definitional unfolding of `ruotIntervalAction`. -/
theorem ruotIntervalAction_def (Ψ : ℝ → ℝ) (traj : RUOTTrajectory d) (a b : ℝ) :
    ruotIntervalAction Ψ traj a b = ∫ t in Icc a b, ruotSliceCost Ψ traj t := by
  rfl

/-- Admissibility of a dynamic RUOT trajectory `traj` bridging endpoint densities `μa` and `μb` on
`[a, b]`: strict interval order `a < b`, nonnegative time-continuous density matching `μa` at `a`
and `μb` at `b`, satisfaction of `SatisfiesFokkerPlanckSourceAt` outside at most finitely many
switching times in `(a, b)`, and spatial/temporal Bochner integrability of the action. -/
structure IsAdmissibleTwoTimeRUOT (ν : ℝ) (Ψ : ℝ → ℝ) (a b : ℝ)
    (μa μb : EuclideanSpace ℝ (Fin d) → ℝ) (traj : RUOTTrajectory d) : Prop where
  /-- Non-degenerate time horizon `a < b`. -/
  hab : a < b
  /-- Nonnegativity of `ρ_t(x)` across `[a, b]`. -/
  ρ_nonneg : ∀ t ∈ Icc a b, ∀ x, 0 ≤ traj.ρ t x
  /-- Pointwise time continuity of `t ↦ ρ_t(x)` on `[a, b]`. -/
  ρ_cont_time : ∀ x, ContinuousOn (fun t ↦ traj.ρ t x) (Icc a b)
  /-- Initial marginal constraint `ρ_a = μa`. -/
  init_eq : traj.ρ a = μa
  /-- Terminal marginal constraint `ρ_b = μb`. -/
  term_eq : traj.ρ b = μb
  /-- Piecewise-in-time classical Fokker–Planck equation with growth source on `(a, b)` outside a
  finite switching set `S`. -/
  fpk_piecewise :
    ∃ S : Finset ℝ, ∀ t ∈ Ioo a b, t ∉ S → ∀ x,
      SatisfiesFokkerPlanckSourceAt ν traj.ρ traj.u traj.g t x
  /-- Spatial Bochner integrability of the RUOT Lagrangian density at each `t ∈ [a, b]`. -/
  slice_integrable :
    ∀ t ∈ Icc a b,
      Integrable (fun x ↦ (1 / 2 * ‖traj.u t x‖ ^ 2 + Ψ (traj.g t x)) * traj.ρ t x)
  /-- Temporal Bochner integrability of `ruotSliceCost Ψ traj` on `[a, b]`. -/
  time_integrable : IntegrableOn (ruotSliceCost Ψ traj) (Icc a b)

/-- Admissibility of a multi-time RUOT trajectory `traj` across $K + 1$ strictly increasing
snapshot times `tGrid : Fin (K + 1) → ℝ` ($K \ge 1$) with prescribed marginal densities
`μ : Fin (K + 1) → EuclideanSpace ℝ (Fin d) → ℝ`. -/
structure IsAdmissibleMultiTimeRUOT (ν : ℝ) (Ψ : ℝ → ℝ) {K : ℕ}
    (tGrid : Fin (K + 1) → ℝ) (μ : Fin (K + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (traj : RUOTTrajectory d) : Prop where
  /-- At least one inter-snapshot interval ($K \ge 1$). -/
  one_le_steps : 1 ≤ K
  /-- Strictly increasing snapshot times $t_0 < t_1 < \dots < t_K$. -/
  strictMono_tGrid : StrictMono tGrid
  /-- Global two-time RUOT admissibility on `[tGrid 0, tGrid (Fin.last K)]`. -/
  toTwoTime :
    IsAdmissibleTwoTimeRUOT ν Ψ (tGrid 0) (tGrid (Fin.last K)) (μ 0) (μ (Fin.last K)) traj
  /-- Exact marginal interpolation $\rho_{t_i} = \mu_i$ at every snapshot index `i`. -/
  marginal_eq : ∀ i : Fin (K + 1), traj.ρ (tGrid i) = μ i

/-- Two-time dynamic RUOT optimal value on `[a, b]` scaled by horizon length `b - a`. -/
def ruotTwoTimeCost (ν : ℝ) (Ψ : ℝ → ℝ) (a b : ℝ)
    (μa μb : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (b - a) * sInf {c : ℝ |
    ∃ traj : RUOTTrajectory d,
      IsAdmissibleTwoTimeRUOT ν Ψ a b μa μb traj ∧ ruotIntervalAction Ψ traj a b = c}

/-- Definitional unfolding of `ruotTwoTimeCost`. -/
theorem ruotTwoTimeCost_def (ν : ℝ) (Ψ : ℝ → ℝ) (a b : ℝ)
    (μa μb : EuclideanSpace ℝ (Fin d) → ℝ) :
    ruotTwoTimeCost ν Ψ a b μa μb =
      (b - a) * sInf {c : ℝ |
        ∃ traj : RUOTTrajectory d,
          IsAdmissibleTwoTimeRUOT ν Ψ a b μa μb traj ∧ ruotIntervalAction Ψ traj a b = c} := by
  rfl

/-- Multi-time dynamic RUOT optimal value across `tGrid` scaled by total horizon
`tGrid (Fin.last K) - tGrid 0`. -/
def ruotMultiTimeCost (ν : ℝ) (Ψ : ℝ → ℝ) {K : ℕ}
    (tGrid : Fin (K + 1) → ℝ) (μ : Fin (K + 1) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (tGrid (Fin.last K) - tGrid 0) * sInf {c : ℝ |
    ∃ traj : RUOTTrajectory d,
      IsAdmissibleMultiTimeRUOT ν Ψ tGrid μ traj ∧
        ruotIntervalAction Ψ traj (tGrid 0) (tGrid (Fin.last K)) = c}

/-- Definitional unfolding of `ruotMultiTimeCost`. -/
theorem ruotMultiTimeCost_def (ν : ℝ) (Ψ : ℝ → ℝ) {K : ℕ}
    (tGrid : Fin (K + 1) → ℝ) (μ : Fin (K + 1) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ruotMultiTimeCost ν Ψ tGrid μ =
      (tGrid (Fin.last K) - tGrid 0) * sInf {c : ℝ |
        ∃ traj : RUOTTrajectory d,
          IsAdmissibleMultiTimeRUOT ν Ψ tGrid μ traj ∧
            ruotIntervalAction Ψ traj (tGrid 0) (tGrid (Fin.last K)) = c} := by
  rfl

/-- Half-scaled multi-time dynamic RUOT optimal value with prefactor
`(tGrid (Fin.last K) - tGrid 0) / 2`. -/
def ruotMultiTimeHalfCost (ν : ℝ) (Ψ : ℝ → ℝ) {K : ℕ}
    (tGrid : Fin (K + 1) → ℝ) (μ : Fin (K + 1) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2) * ruotMultiTimeCost ν Ψ tGrid μ

/-- Definitional unfolding of `ruotMultiTimeHalfCost`. -/
theorem ruotMultiTimeHalfCost_def (ν : ℝ) (Ψ : ℝ → ℝ) {K : ℕ}
    (tGrid : Fin (K + 1) → ℝ) (μ : Fin (K + 1) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ruotMultiTimeHalfCost ν Ψ tGrid μ = (1 / 2) * ruotMultiTimeCost ν Ψ tGrid μ := by
  rfl

/-- Explicit `(t_K - t_0) / 2` prefactor representation of `ruotMultiTimeHalfCost`. -/
theorem ruotMultiTimeHalfCost_eq (ν : ℝ) (Ψ : ℝ → ℝ) {K : ℕ}
    (tGrid : Fin (K + 1) → ℝ) (μ : Fin (K + 1) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ruotMultiTimeHalfCost ν Ψ tGrid μ =
      ((tGrid (Fin.last K) - tGrid 0) / 2) * sInf {c : ℝ |
        ∃ traj : RUOTTrajectory d,
          IsAdmissibleMultiTimeRUOT ν Ψ tGrid μ traj ∧
            ruotIntervalAction Ψ traj (tGrid 0) (tGrid (Fin.last K)) = c} := by
  rw [ruotMultiTimeHalfCost_def, ruotMultiTimeCost_def]; ring

/-- Optimality predicate for a two-time RUOT trajectory on `[a, b]`. -/
def IsTwoTimeRUOTMinimizer (ν : ℝ) (Ψ : ℝ → ℝ) (a b : ℝ)
    (μa μb : EuclideanSpace ℝ (Fin d) → ℝ) (traj : RUOTTrajectory d) : Prop :=
  IsAdmissibleTwoTimeRUOT ν Ψ a b μa μb traj ∧
    (b - a) * ruotIntervalAction Ψ traj a b = ruotTwoTimeCost ν Ψ a b μa μb

/-- Optimality predicate for a multi-time RUOT trajectory across `tGrid`. -/
def IsMultiTimeRUOTMinimizer (ν : ℝ) (Ψ : ℝ → ℝ) {K : ℕ}
    (tGrid : Fin (K + 1) → ℝ) (μ : Fin (K + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (traj : RUOTTrajectory d) : Prop :=
  IsAdmissibleMultiTimeRUOT ν Ψ tGrid μ traj ∧
    (tGrid (Fin.last K) - tGrid 0) *
      ruotIntervalAction Ψ traj (tGrid 0) (tGrid (Fin.last K)) =
      ruotMultiTimeCost ν Ψ tGrid μ

/-- Active subinterval index in `Fin K` for time `t` across `tGrid`: the least index `j` satisfying
`t ≤ tGrid j.succ`, or `⟨K - 1, _⟩` when `t` exceeds all grid points. -/
def activePieceIndex {K : ℕ} (hK : 0 < K) (tGrid : Fin (K + 1) → ℝ) (t : ℝ) : Fin K := by
  classical
  let s : Finset (Fin K) := Finset.univ.filter (fun j : Fin K ↦ t ≤ tGrid j.succ)
  exact if hs : s.Nonempty then s.min' hs else ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩

private lemma activePieceIndex_eq_zero {K : ℕ} (hK : 0 < K) {tGrid : Fin (K + 1) → ℝ}
    {t : ℝ} (ht : t ≤ tGrid (⟨0, hK⟩ : Fin K).succ) :
    activePieceIndex hK tGrid t = ⟨0, hK⟩ := by
  classical
  unfold activePieceIndex
  let s : Finset (Fin K) := Finset.univ.filter (fun j : Fin K ↦ t ≤ tGrid j.succ)
  have hmem : (⟨0, hK⟩ : Fin K) ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
  have hs : s.Nonempty := ⟨⟨0, hK⟩, hmem⟩
  simp only [s, hs, ↓reduceDIte]
  exact le_antisymm (Finset.min'_le s ⟨0, hK⟩ hmem) (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))

private lemma activePieceIndex_eq_of_mem_Ioc {K : ℕ} (hK : 0 < K) {tGrid : Fin (K + 1) → ℝ}
    (hmono : StrictMono tGrid) (k : Fin K) {t : ℝ}
    (ht : t ∈ Ioc (tGrid k.castSucc) (tGrid k.succ)) :
    activePieceIndex hK tGrid t = k := by
  classical
  unfold activePieceIndex
  let s : Finset (Fin K) := Finset.univ.filter (fun j : Fin K ↦ t ≤ tGrid j.succ)
  have hmem : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2⟩
  have hs : s.Nonempty := ⟨k, hmem⟩
  simp only [s, hs, ↓reduceDIte]
  refine le_antisymm (Finset.min'_le s k hmem) ?_
  by_contra hlt
  push Not at hlt
  have hle : t ≤ tGrid (s.min' hs).succ := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  have hidx_le : (s.min' hs).succ ≤ k.castSucc := by
    rw [← Fin.val_fin_le, Fin.val_succ, Fin.val_castSucc]
    exact Nat.succ_le_of_lt (Fin.lt_def.mp hlt)
  linarith [hmono.monotone hidx_le, ht.1]

private lemma mem_Icc_activePieceIndex {K : ℕ} (hK : 0 < K) {tGrid : Fin (K + 1) → ℝ}
    {t : ℝ} (ht : t ∈ Icc (tGrid 0) (tGrid (Fin.last K))) :
    t ∈ Icc (tGrid (activePieceIndex hK tGrid t).castSucc)
      (tGrid (activePieceIndex hK tGrid t).succ) := by
  classical
  unfold activePieceIndex
  let s : Finset (Fin K) := Finset.univ.filter (fun j : Fin K ↦ t ≤ tGrid j.succ)
  let kLast : Fin K := ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩
  have hlast_succ : kLast.succ = Fin.last K := by ext; simp [kLast]; omega
  have hs : s.Nonempty := ⟨kLast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast_succ ▸ ht.2⟩⟩
  simp only [s, hs, ↓reduceDIte]
  set k := s.min' hs
  refine ⟨?_, (Finset.mem_filter.mp (Finset.min'_mem s hs)).2⟩
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
  · have hk_zero : k.castSucc = 0 := by ext; simpa using hk0
    exact hk_zero ▸ ht.1
  · let j : Fin K := ⟨k.1 - 1, by omega⟩
    have hjk : j < k := Fin.lt_def.mpr (by simp [j]; omega)
    have hj_not : j ∉ s := fun hj ↦ not_le_of_gt hjk (Finset.min'_le s j hj)
    have hj_gt : tGrid j.succ < t := by
      by_contra hle; push Not at hle
      exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    have hsucc : j.succ = k.castSucc := by ext; simp [j]; omega
    exact hsucc ▸ hj_gt.le

/-- Piecewise time concatenation of `K` subinterval RUOT trajectories across `tGrid`. On the first
subinterval `[tGrid 0, tGrid 1]` this evaluates `pieces 0`, and on each subsequent `(tGrid k,
tGrid (k + 1)]` it evaluates `pieces k`. -/
def concatRUOTTrajectories {K : ℕ} (tGrid : Fin (K + 1) → ℝ)
    (pieces : Fin K → RUOTTrajectory d) : RUOTTrajectory d :=
  if hK : 0 < K then
    { ρ := fun t x ↦ (pieces (activePieceIndex hK tGrid t)).ρ t x
      u := fun t x ↦ (pieces (activePieceIndex hK tGrid t)).u t x
      g := fun t x ↦ (pieces (activePieceIndex hK tGrid t)).g t x }
  else
    { ρ := 0, u := 0, g := 0 }

private lemma strictMono_of_twoTime_pieces {ν : ℝ} {Ψ : ℝ → ℝ} {K : ℕ}
    {tGrid : Fin (K + 1) → ℝ} {μ : Fin (K + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pieces : Fin K → RUOTTrajectory d}
    (hpieces : ∀ k : Fin K,
      IsAdmissibleTwoTimeRUOT ν Ψ (tGrid k.castSucc) (tGrid k.succ)
        (μ k.castSucc) (μ k.succ) (pieces k)) :
    StrictMono tGrid :=
  Fin.strictMono_iff_lt_succ.mpr fun k ↦ (hpieces k).hab

private lemma integral_Icc_eq_sum_subintervals {K : ℕ} {tGrid : Fin (K + 1) → ℝ}
    (hmono : StrictMono tGrid) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (tGrid 0) (tGrid (Fin.last K)))) :
    (∫ t in Icc (tGrid 0) (tGrid (Fin.last K)), f t) =
      ∑ k : Fin K, ∫ t in Icc (tGrid k.castSucc) (tGrid k.succ), f t := by
  suffices ∀ m : ℕ, ∀ hm : m ≤ K,
      (∫ t in Icc (tGrid 0) (tGrid ⟨m, Nat.lt_succ_of_le hm⟩), f t) =
        ∑ k : Fin m, ∫ t in Icc (tGrid ⟨k.1, by omega⟩) (tGrid ⟨k.1 + 1, by omega⟩), f t by
    exact (this K le_rfl).trans (Finset.sum_congr rfl fun _ _ ↦ rfl)
  intro m
  induction m with
  | zero =>
    intro hm
    have h0 : (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (K + 1)) = 0 := rfl
    rw [h0, MeasureTheory.integral_Icc_eq_integral_Ioc, Ioc_self, setIntegral_empty,
      Fintype.sum_empty]
  | succ m ih =>
    intro hm_succ
    have hmK : m ≤ K := Nat.le_of_succ_le hm_succ
    let km : Fin K := ⟨m, hm_succ⟩
    have hab : tGrid 0 ≤ tGrid km.castSucc := hmono.monotone (Fin.zero_le _)
    have hbc : tGrid km.castSucc ≤ tGrid km.succ := (hmono km.castSucc_lt_succ).le
    have hf1 : IntegrableOn f (Ioc (tGrid 0) (tGrid km.castSucc)) :=
      (hf.mono_set (Icc_subset_Icc le_rfl (hmono.monotone (Fin.le_last _)))).mono_set
        Ioc_subset_Icc_self
    have hf2 : IntegrableOn f (Ioc (tGrid km.castSucc) (tGrid km.succ)) :=
      (hf.mono_set (Icc_subset_Icc hab (hmono.monotone (Fin.le_last _)))).mono_set
        Ioc_subset_Icc_self
    change (∫ t in Icc (tGrid 0) (tGrid km.succ), f t) = _
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← Ioc_union_Ioc_eq_Ioc hab hbc,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hf1 hf2,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      Fin.sum_univ_castSucc]
    exact congrArg₂ (· + ·) (ih hmK) rfl

/-- **Multi-time RUOT restriction**: restricting an admissible multi-time RUOT trajectory `traj` to
each consecutive snapshot interval `[tGrid k.castSucc, tGrid k.succ]` yields an admissible two-time
RUOT trajectory between `μ k.castSucc` and `μ k.succ`. -/
theorem IsAdmissibleMultiTimeRUOT.restrict {ν : ℝ} {Ψ : ℝ → ℝ} {K : ℕ}
    {tGrid : Fin (K + 1) → ℝ} {μ : Fin (K + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {traj : RUOTTrajectory d} (h : IsAdmissibleMultiTimeRUOT ν Ψ tGrid μ traj) (k : Fin K) :
    IsAdmissibleTwoTimeRUOT ν Ψ (tGrid k.castSucc) (tGrid k.succ)
      (μ k.castSucc) (μ k.succ) traj := by
  have hsub_Icc :
      Icc (tGrid k.castSucc) (tGrid k.succ) ⊆ Icc (tGrid 0) (tGrid (Fin.last K)) :=
    Icc_subset_Icc (h.strictMono_tGrid.monotone (Fin.zero_le _))
      (h.strictMono_tGrid.monotone (Fin.le_last _))
  have hsub_Ioo :
      Ioo (tGrid k.castSucc) (tGrid k.succ) ⊆ Ioo (tGrid 0) (tGrid (Fin.last K)) :=
    Ioo_subset_Ioo (h.strictMono_tGrid.monotone (Fin.zero_le _))
      (h.strictMono_tGrid.monotone (Fin.le_last _))
  obtain ⟨S, hS⟩ := h.toTwoTime.fpk_piecewise
  exact
    { hab := h.strictMono_tGrid k.castSucc_lt_succ
      ρ_nonneg := fun t ht x ↦ h.toTwoTime.ρ_nonneg t (hsub_Icc ht) x
      ρ_cont_time := fun x ↦ (h.toTwoTime.ρ_cont_time x).mono hsub_Icc
      init_eq := h.marginal_eq k.castSucc
      term_eq := h.marginal_eq k.succ
      fpk_piecewise := ⟨S, fun t ht htS x ↦ hS t (hsub_Ioo ht) htS x⟩
      slice_integrable := fun t ht ↦ h.toTwoTime.slice_integrable t (hsub_Icc ht)
      time_integrable := h.toTwoTime.time_integrable.mono_set hsub_Icc }

/-- **Action additivity under restriction**: the total interval action of any admissible multi-time
RUOT trajectory equals the sum of its subinterval actions across `Fin K`. -/
theorem IsAdmissibleMultiTimeRUOT.ruotIntervalAction_eq_sum {ν : ℝ} {Ψ : ℝ → ℝ} {K : ℕ}
    {tGrid : Fin (K + 1) → ℝ} {μ : Fin (K + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {traj : RUOTTrajectory d} (h : IsAdmissibleMultiTimeRUOT ν Ψ tGrid μ traj) :
    ruotIntervalAction Ψ traj (tGrid 0) (tGrid (Fin.last K)) =
      ∑ k : Fin K, ruotIntervalAction Ψ traj (tGrid k.castSucc) (tGrid k.succ) := by
  simp_rw [ruotIntervalAction_def]
  exact integral_Icc_eq_sum_subintervals h.strictMono_tGrid h.toTwoTime.time_integrable

/-- On each half-open subinterval `(tGrid k.castSucc, tGrid k.succ]`, `concatRUOTTrajectories`
agrees identically in `(ρ, u, g)` with `pieces k`. -/
theorem concatRUOTTrajectories_eq_on_Ioc {K : ℕ} {tGrid : Fin (K + 1) → ℝ}
    (hmono : StrictMono tGrid) (pieces : Fin K → RUOTTrajectory d) (k : Fin K) {t : ℝ}
    (ht : t ∈ Ioc (tGrid k.castSucc) (tGrid k.succ)) :
    (concatRUOTTrajectories tGrid pieces).ρ t = (pieces k).ρ t ∧
      (concatRUOTTrajectories tGrid pieces).u t = (pieces k).u t ∧
      (concatRUOTTrajectories tGrid pieces).g t = (pieces k).g t := by
  have hK : 0 < K := Nat.zero_lt_of_lt k.2
  have hidx := activePieceIndex_eq_of_mem_Ioc hK hmono k ht
  simp only [concatRUOTTrajectories, hK, ↓reduceDIte]
  exact ⟨funext fun x ↦ by rw [hidx], funext fun x ↦ by rw [hidx], funext fun x ↦ by rw [hidx]⟩

/-- On each open subinterval `(tGrid k.castSucc, tGrid k.succ)`, `concatRUOTTrajectories` agrees
identically in `(ρ, u, g)` with `pieces k`. -/
theorem concatRUOTTrajectories_eq_on_Ioo {K : ℕ} {tGrid : Fin (K + 1) → ℝ}
    (hmono : StrictMono tGrid) (pieces : Fin K → RUOTTrajectory d) (k : Fin K) {t : ℝ}
    (ht : t ∈ Ioo (tGrid k.castSucc) (tGrid k.succ)) :
    (concatRUOTTrajectories tGrid pieces).ρ t = (pieces k).ρ t ∧
      (concatRUOTTrajectories tGrid pieces).u t = (pieces k).u t ∧
      (concatRUOTTrajectories tGrid pieces).g t = (pieces k).g t :=
  concatRUOTTrajectories_eq_on_Ioc hmono pieces k ⟨ht.1, ht.2.le⟩

/-- At every snapshot time `tGrid i`, the concatenated trajectory density matches `μ i`. -/
theorem concatRUOTTrajectories_marginal_eq {ν : ℝ} {Ψ : ℝ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    {tGrid : Fin (K + 1) → ℝ} {μ : Fin (K + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pieces : Fin K → RUOTTrajectory d}
    (hpieces : ∀ k : Fin K,
      IsAdmissibleTwoTimeRUOT ν Ψ (tGrid k.castSucc) (tGrid k.succ)
        (μ k.castSucc) (μ k.succ) (pieces k))
    (i : Fin (K + 1)) :
    (concatRUOTTrajectories tGrid pieces).ρ (tGrid i) = μ i := by
  have hmono : StrictMono tGrid := strictMono_of_twoTime_pieces hpieces
  have hKpos : 0 < K := hK
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · have hcast : (⟨0, hKpos⟩ : Fin K).castSucc = 0 := rfl
    have hidx := activePieceIndex_eq_zero hKpos (hmono (⟨0, hKpos⟩ : Fin K).castSucc_lt_succ).le
    rw [hcast] at hidx
    have heq : (concatRUOTTrajectories tGrid pieces).ρ (tGrid 0) =
        (pieces ⟨0, hKpos⟩).ρ (tGrid 0) := by
      simp only [concatRUOTTrajectories, hKpos, ↓reduceDIte]
      exact funext fun x ↦ by rw [hidx]
    rw [heq, ← hcast, (hpieces ⟨0, hKpos⟩).init_eq]
  · have hmem : tGrid j.succ ∈ Ioc (tGrid j.castSucc) (tGrid j.succ) :=
      ⟨hmono j.castSucc_lt_succ, le_rfl⟩
    rw [(concatRUOTTrajectories_eq_on_Ioc hmono pieces j hmem).1, (hpieces j).term_eq]

/-- On every closed subinterval `[tGrid k.castSucc, tGrid k.succ]`, the concatenated density `ρ`
agrees everywhere with `(pieces k).ρ`. -/
theorem concatRUOTTrajectories_ρ_eq_on_Icc {ν : ℝ} {Ψ : ℝ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    {tGrid : Fin (K + 1) → ℝ} {μ : Fin (K + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pieces : Fin K → RUOTTrajectory d}
    (hpieces : ∀ k : Fin K,
      IsAdmissibleTwoTimeRUOT ν Ψ (tGrid k.castSucc) (tGrid k.succ)
        (μ k.castSucc) (μ k.succ) (pieces k))
    (k : Fin K) {t : ℝ} (ht : t ∈ Icc (tGrid k.castSucc) (tGrid k.succ)) :
    (concatRUOTTrajectories tGrid pieces).ρ t = (pieces k).ρ t := by
  have hmono : StrictMono tGrid := strictMono_of_twoTime_pieces hpieces
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · rw [concatRUOTTrajectories_marginal_eq hK hpieces k.castSucc, (hpieces k).init_eq]
  · exact (concatRUOTTrajectories_eq_on_Ioc hmono pieces k ⟨hlt, ht.2⟩).1

private lemma continuousOn_Icc_of_subintervals {K : ℕ} (hK : 1 ≤ K) {tGrid : Fin (K + 1) → ℝ}
    (hmono : StrictMono tGrid) {f : ℝ → ℝ}
    (hcont : ∀ k : Fin K, ContinuousOn f (Icc (tGrid k.castSucc) (tGrid k.succ))) :
    ContinuousOn f (Icc (tGrid 0) (tGrid (Fin.last K))) := by
  suffices ∀ m : ℕ, 1 ≤ m → ∀ hm : m ≤ K,
      ContinuousOn f (Icc (tGrid 0) (tGrid ⟨m, Nat.lt_succ_of_le hm⟩)) by
    exact this K hK le_rfl
  intro m hm1
  induction m, hm1 using Nat.le_induction with
  | base => intro hm; exact hcont ⟨0, hm⟩
  | succ m _ ih =>
    intro hm_succ
    let km : Fin K := ⟨m, hm_succ⟩
    have h1 : ContinuousOn f (Icc (tGrid 0) (tGrid km.castSucc)) :=
      ih (Nat.le_of_succ_le hm_succ)
    have hunion := Icc_union_Icc_eq_Icc (hmono.monotone (Fin.zero_le _))
      (hmono km.castSucc_lt_succ).le
    have hp := (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr ⟨h1, hcont km⟩
    rw [hunion] at hp; exact hp

private lemma integrableOn_Icc_of_subintervals {K : ℕ} (hK : 1 ≤ K) {tGrid : Fin (K + 1) → ℝ}
    (hmono : StrictMono tGrid) {f : ℝ → ℝ}
    (hint : ∀ k : Fin K, IntegrableOn f (Icc (tGrid k.castSucc) (tGrid k.succ))) :
    IntegrableOn f (Icc (tGrid 0) (tGrid (Fin.last K))) := by
  suffices ∀ m : ℕ, 1 ≤ m → ∀ hm : m ≤ K,
      IntegrableOn f (Icc (tGrid 0) (tGrid ⟨m, Nat.lt_succ_of_le hm⟩)) by
    exact this K hK le_rfl
  intro m hm1
  induction m, hm1 using Nat.le_induction with
  | base => intro hm; exact hint ⟨0, hm⟩
  | succ m _ ih =>
    intro hm_succ
    let km : Fin K := ⟨m, hm_succ⟩
    have h1 : IntegrableOn f (Icc (tGrid 0) (tGrid km.castSucc)) :=
      ih (Nat.le_of_succ_le hm_succ)
    have hunion := Icc_union_Icc_eq_Icc (hmono.monotone (Fin.zero_le _))
      (hmono km.castSucc_lt_succ).le
    have hp := h1.union (hint km)
    rw [hunion] at hp; exact hp

private lemma ruotSliceCost_concat_eq_on_Ioo {K : ℕ} {tGrid : Fin (K + 1) → ℝ}
    (hmono : StrictMono tGrid) (Ψ : ℝ → ℝ) (pieces : Fin K → RUOTTrajectory d) (k : Fin K)
    {t : ℝ} (ht : t ∈ Ioo (tGrid k.castSucc) (tGrid k.succ)) :
    ruotSliceCost Ψ (concatRUOTTrajectories tGrid pieces) t =
      ruotSliceCost Ψ (pieces k) t := by
  obtain ⟨hρ, hu, hg⟩ := concatRUOTTrajectories_eq_on_Ioo hmono pieces k ht
  simp only [ruotSliceCost_def, hρ, hu, hg]

private lemma mem_subinterval_Ioo_of_not_mem_grid {K : ℕ} (hK : 1 ≤ K)
    {tGrid : Fin (K + 1) → ℝ} {t : ℝ}
    (ht : t ∈ Ioo (tGrid 0) (tGrid (Fin.last K)))
    (ht_not_grid : ∀ i : Fin (K + 1), t ≠ tGrid i) :
    ∃ k : Fin K, t ∈ Ioo (tGrid k.castSucc) (tGrid k.succ) := by
  let k := activePieceIndex hK tGrid t
  have hk_Icc := mem_Icc_activePieceIndex hK ⟨ht.1.le, ht.2.le⟩
  exact ⟨k, lt_of_le_of_ne hk_Icc.1 (ht_not_grid k.castSucc).symm,
    lt_of_le_of_ne hk_Icc.2 (ht_not_grid k.succ)⟩

/-- **Concatenation admissibility**: concatenating `K` admissible two-time RUOT trajectories
`pieces k` across consecutive intervals `[tGrid k.castSucc, tGrid k.succ]` yields an admissible
multi-time RUOT trajectory `concatRUOTTrajectories tGrid pieces`. -/
theorem isAdmissibleMultiTimeRUOT_concatRUOTTrajectories {ν : ℝ} {Ψ : ℝ → ℝ} {K : ℕ}
    (hK : 1 ≤ K) {tGrid : Fin (K + 1) → ℝ}
    {μ : Fin (K + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pieces : Fin K → RUOTTrajectory d}
    (hpieces : ∀ k : Fin K,
      IsAdmissibleTwoTimeRUOT ν Ψ (tGrid k.castSucc) (tGrid k.succ)
        (μ k.castSucc) (μ k.succ) (pieces k)) :
    IsAdmissibleMultiTimeRUOT ν Ψ tGrid μ (concatRUOTTrajectories tGrid pieces) := by
  classical
  have hmono : StrictMono tGrid := strictMono_of_twoTime_pieces hpieces
  have hKpos : 0 < K := hK
  have hlast_gt : tGrid 0 < tGrid (Fin.last K) :=
    hmono (Fin.lt_def.mpr (by
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Fin.val_last]
      exact hKpos))
  have hmarg := concatRUOTTrajectories_marginal_eq hK hpieces
  choose S_piece hS_piece using fun k ↦ (hpieces k).fpk_piecewise
  let S_all : Finset ℝ := (Finset.univ.biUnion S_piece) ∪ (Finset.univ.image tGrid)
  have hfpk : ∀ t ∈ Ioo (tGrid 0) (tGrid (Fin.last K)), t ∉ S_all → ∀ x,
      SatisfiesFokkerPlanckSourceAt ν
        (concatRUOTTrajectories tGrid pieces).ρ
        (concatRUOTTrajectories tGrid pieces).u
        (concatRUOTTrajectories tGrid pieces).g t x := by
    intro t ht htS x
    have ht_not_grid : ∀ i : Fin (K + 1), t ≠ tGrid i := fun i hti ↦
      htS (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hti.symm⟩))
    obtain ⟨k, htk⟩ := mem_subinterval_Ioo_of_not_mem_grid hK ht ht_not_grid
    have ht_not_Sk : t ∉ S_piece k := fun hm ↦
      htS (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hm⟩))
    have hpk := hS_piece k t htk ht_not_Sk x
    have hρ_ev :
        (fun s ↦ (concatRUOTTrajectories tGrid pieces).ρ s x) =ᶠ[𝓝 t]
          (fun s ↦ (pieces k).ρ s x) := by
      filter_upwards [isOpen_Ioo.mem_nhds htk] with s hs
      exact congrFun (concatRUOTTrajectories_eq_on_Ioo hmono pieces k hs).1 x
    obtain ⟨hρt, hut, hgt⟩ := concatRUOTTrajectories_eq_on_Ioo hmono pieces k htk
    refine ⟨hρ_ev.differentiableAt_iff.mpr hpk.diff_time, hρt.symm ▸ hpk.contDiff_space,
      hut.symm ▸ hpk.diff_drift, ?_⟩
    rw [hρ_ev.deriv_eq, hρt, hut, hgt]; exact hpk.pde_eq
  have hslice_int : ∀ t ∈ Icc (tGrid 0) (tGrid (Fin.last K)),
      Integrable (fun x ↦
        (1 / 2 * ‖(concatRUOTTrajectories tGrid pieces).u t x‖ ^ 2 +
          Ψ ((concatRUOTTrajectories tGrid pieces).g t x)) *
          (concatRUOTTrajectories tGrid pieces).ρ t x) := by
    intro t ht
    let k := activePieceIndex hKpos tGrid t
    have htk := mem_Icc_activePieceIndex hKpos ht
    simp only [concatRUOTTrajectories, hKpos, ↓reduceDIte]
    exact (hpieces k).slice_integrable t htk
  have htime_sub : ∀ k : Fin K,
      IntegrableOn (ruotSliceCost Ψ (concatRUOTTrajectories tGrid pieces))
        (Icc (tGrid k.castSucc) (tGrid k.succ)) := fun k ↦
    (((hpieces k).time_integrable.congr_set_ae Ioo_ae_eq_Icc).congr_fun
      (fun t ht ↦ (ruotSliceCost_concat_eq_on_Ioo hmono Ψ pieces k ht).symm)
      measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Icc.symm
  exact
    { one_le_steps := hK
      strictMono_tGrid := hmono
      marginal_eq := hmarg
      toTwoTime :=
        { hab := hlast_gt
          ρ_nonneg := fun t ht x ↦ by
            simp only [concatRUOTTrajectories, hKpos, ↓reduceDIte]
            exact (hpieces (activePieceIndex hKpos tGrid t)).ρ_nonneg t
              (mem_Icc_activePieceIndex hKpos ht) x
          ρ_cont_time := fun x ↦ continuousOn_Icc_of_subintervals hK hmono fun k ↦
            ((hpieces k).ρ_cont_time x).congr fun t ht ↦
              congrFun (concatRUOTTrajectories_ρ_eq_on_Icc hK hpieces k ht) x
          init_eq := hmarg 0
          term_eq := hmarg (Fin.last K)
          fpk_piecewise := ⟨S_all, hfpk⟩
          slice_integrable := hslice_int
          time_integrable := integrableOn_Icc_of_subintervals hK hmono htime_sub } }

/-- **Concatenation action additivity**: the total RUOT action of `concatRUOTTrajectories tGrid
pieces` equals the sum of the two-time interval actions of the individual pieces `pieces k`. -/
theorem ruotIntervalAction_concatRUOTTrajectories {ν : ℝ} {Ψ : ℝ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    {tGrid : Fin (K + 1) → ℝ} {μ : Fin (K + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pieces : Fin K → RUOTTrajectory d}
    (hpieces : ∀ k : Fin K,
      IsAdmissibleTwoTimeRUOT ν Ψ (tGrid k.castSucc) (tGrid k.succ)
        (μ k.castSucc) (μ k.succ) (pieces k)) :
    ruotIntervalAction Ψ (concatRUOTTrajectories tGrid pieces) (tGrid 0) (tGrid (Fin.last K)) =
      ∑ k : Fin K, ruotIntervalAction Ψ (pieces k) (tGrid k.castSucc) (tGrid k.succ) := by
  have hmono : StrictMono tGrid := strictMono_of_twoTime_pieces hpieces
  rw [(isAdmissibleMultiTimeRUOT_concatRUOTTrajectories hK hpieces).ruotIntervalAction_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ruotIntervalAction_def, ruotIntervalAction_def,
    MeasureTheory.integral_Icc_eq_integral_Ioo, MeasureTheory.integral_Icc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
    ruotSliceCost_concat_eq_on_Ioo hmono Ψ pieces k ht

/-- Nonnegativity of `ruotSliceCost` whenever `0 ≤ Ψ` and `traj.ρ t` is nonnegative. -/
theorem ruotSliceCost_nonneg {Ψ : ℝ → ℝ} (hΨ : ∀ g, 0 ≤ Ψ g) {traj : RUOTTrajectory d} {t : ℝ}
    (hρ : ∀ x, 0 ≤ traj.ρ t x) :
    0 ≤ ruotSliceCost Ψ traj t := by
  rw [ruotSliceCost_def]
  exact integral_nonneg fun x ↦ mul_nonneg (add_nonneg (by positivity) (hΨ _)) (hρ x)

/-- Nonnegativity of `ruotIntervalAction` on `[a, b]` for any admissible two-time trajectory when
`0 ≤ Ψ`. -/
theorem IsAdmissibleTwoTimeRUOT.ruotIntervalAction_nonneg {ν : ℝ} {Ψ : ℝ → ℝ}
    (hΨ : ∀ g, 0 ≤ Ψ g) {a b : ℝ} {μa μb : EuclideanSpace ℝ (Fin d) → ℝ}
    {traj : RUOTTrajectory d} (h : IsAdmissibleTwoTimeRUOT ν Ψ a b μa μb traj) :
    0 ≤ ruotIntervalAction Ψ traj a b := by
  rw [ruotIntervalAction_def]
  exact setIntegral_nonneg measurableSet_Icc fun t ht ↦
    ruotSliceCost_nonneg hΨ (h.ρ_nonneg t ht)

private lemma bddBelow_twoTimeActionSet {ν : ℝ} {Ψ : ℝ → ℝ} (hΨ : ∀ g, 0 ≤ Ψ g)
    (a b : ℝ) (μa μb : EuclideanSpace ℝ (Fin d) → ℝ) :
    BddBelow {c : ℝ |
      ∃ traj : RUOTTrajectory d,
        IsAdmissibleTwoTimeRUOT ν Ψ a b μa μb traj ∧ ruotIntervalAction Ψ traj a b = c} := by
  refine ⟨0, ?_⟩; rintro _ ⟨_, htraj, rfl⟩; exact htraj.ruotIntervalAction_nonneg hΨ

private lemma bddBelow_multiTimeActionSet {ν : ℝ} {Ψ : ℝ → ℝ} (hΨ : ∀ g, 0 ≤ Ψ g) {K : ℕ}
    (tGrid : Fin (K + 1) → ℝ) (μ : Fin (K + 1) → EuclideanSpace ℝ (Fin d) → ℝ) :
    BddBelow {c : ℝ |
      ∃ traj : RUOTTrajectory d,
        IsAdmissibleMultiTimeRUOT ν Ψ tGrid μ traj ∧
          ruotIntervalAction Ψ traj (tGrid 0) (tGrid (Fin.last K)) = c} := by
  refine ⟨0, ?_⟩; rintro _ ⟨_, htraj, rfl⟩; exact htraj.toTwoTime.ruotIntervalAction_nonneg hΨ

/-- Exact decomposition of the unweighted multi-time RUOT action infimum into the sum of
consecutive two-time RUOT action infima when `0 ≤ Ψ` and each subinterval admits an admissible
trajectory. -/
theorem multiTimeAction_sInf_eq_sum {ν : ℝ} {Ψ : ℝ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hΨ : ∀ g, 0 ≤ Ψ g) {tGrid : Fin (K + 1) → ℝ}
    {μ : Fin (K + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hne : ∀ k : Fin K, ∃ traj : RUOTTrajectory d,
      IsAdmissibleTwoTimeRUOT ν Ψ (tGrid k.castSucc) (tGrid k.succ)
        (μ k.castSucc) (μ k.succ) traj) :
    sInf {c : ℝ |
      ∃ traj : RUOTTrajectory d,
        IsAdmissibleMultiTimeRUOT ν Ψ tGrid μ traj ∧
          ruotIntervalAction Ψ traj (tGrid 0) (tGrid (Fin.last K)) = c} =
      ∑ k : Fin K, sInf {c : ℝ |
        ∃ traj : RUOTTrajectory d,
          IsAdmissibleTwoTimeRUOT ν Ψ (tGrid k.castSucc) (tGrid k.succ)
            (μ k.castSucc) (μ k.succ) traj ∧
            ruotIntervalAction Ψ traj (tGrid k.castSucc) (tGrid k.succ) = c} := by
  classical
  set Amulti := {c : ℝ |
    ∃ traj : RUOTTrajectory d,
      IsAdmissibleMultiTimeRUOT ν Ψ tGrid μ traj ∧
        ruotIntervalAction Ψ traj (tGrid 0) (tGrid (Fin.last K)) = c}
  set Ak : Fin K → Set ℝ := fun k ↦ {c : ℝ |
    ∃ traj : RUOTTrajectory d,
      IsAdmissibleTwoTimeRUOT ν Ψ (tGrid k.castSucc) (tGrid k.succ)
        (μ k.castSucc) (μ k.succ) traj ∧
        ruotIntervalAction Ψ traj (tGrid k.castSucc) (tGrid k.succ) = c}
  choose p₀ hp₀ using hne
  have hconcat₀ := isAdmissibleMultiTimeRUOT_concatRUOTTrajectories hK hp₀
  have hne_multi : Amulti.Nonempty := ⟨_, concatRUOTTrajectories tGrid p₀, hconcat₀, rfl⟩
  have hbdd_multi : BddBelow Amulti := bddBelow_multiTimeActionSet hΨ tGrid μ
  have hbdd_k : ∀ k, BddBelow (Ak k) := fun k ↦
    bddBelow_twoTimeActionSet hΨ (tGrid k.castSucc) (tGrid k.succ) (μ k.castSucc) (μ k.succ)
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (le_csInf hne_multi ?_)
  · have hKpos_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hex : ∀ k : Fin K, ∃ traj : RUOTTrajectory d,
        IsAdmissibleTwoTimeRUOT ν Ψ (tGrid k.castSucc) (tGrid k.succ)
          (μ k.castSucc) (μ k.succ) traj ∧
          ruotIntervalAction Ψ traj (tGrid k.castSucc) (tGrid k.succ) <
            sInf (Ak k) + ε / (K : ℝ) := fun k ↦ by
      have hne_k : (Ak k).Nonempty := ⟨_, p₀ k, hp₀ k, rfl⟩
      obtain ⟨c, ⟨traj, htraj, rfl⟩, hc⟩ := exists_lt_of_csInf_lt hne_k
        (lt_add_of_pos_right (sInf (Ak k)) (div_pos hε hKpos_real))
      exact ⟨traj, htraj, hc⟩
    choose pieces hpieces_adm hpieces_lt using hex
    have hle_inf : sInf Amulti ≤
        ruotIntervalAction Ψ (concatRUOTTrajectories tGrid pieces)
          (tGrid 0) (tGrid (Fin.last K)) :=
      csInf_le hbdd_multi ⟨concatRUOTTrajectories tGrid pieces,
        isAdmissibleMultiTimeRUOT_concatRUOTTrajectories hK hpieces_adm, rfl⟩
    rw [ruotIntervalAction_concatRUOTTrajectories hK hpieces_adm] at hle_inf
    have hsum_le :
        (∑ k : Fin K, ruotIntervalAction Ψ (pieces k) (tGrid k.castSucc) (tGrid k.succ)) ≤
          ∑ k : Fin K, (sInf (Ak k) + ε / (K : ℝ)) :=
      Finset.sum_le_sum fun k _ ↦ (hpieces_lt k).le
    have hsum_eps :
        (∑ k : Fin K, (sInf (Ak k) + ε / (K : ℝ))) = (∑ k : Fin K, sInf (Ak k)) + ε := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel₀ ε hKpos_real.ne']
    linarith
  · rintro c ⟨traj, htraj, rfl⟩
    rw [htraj.ruotIntervalAction_eq_sum]
    exact Finset.sum_le_sum fun k _ ↦ csInf_le (hbdd_k k) ⟨traj, htraj.restrict k, rfl⟩

/-- **Exact multi-time RUOT infimum decomposition**: when `0 ≤ Ψ` and each consecutive interval
`[tGrid k.castSucc, tGrid k.succ]` admits at least one admissible trajectory, the multi-time RUOT
cost decomposes as the horizon-ratio weighted sum of two-time RUOT costs:
$\mathrm{RUOT}(\mu_0, \dots, \mu_K) = \sum_{k=0}^{K-1}
\frac{t_K - t_0}{t_{k+1} - t_k}\,\mathrm{RUOT}(\mu_k, \mu_{k+1})$. -/
theorem ruotMultiTimeCost_eq_sum {ν : ℝ} {Ψ : ℝ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hΨ : ∀ g, 0 ≤ Ψ g) {tGrid : Fin (K + 1) → ℝ}
    {μ : Fin (K + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hne : ∀ k : Fin K, ∃ traj : RUOTTrajectory d,
      IsAdmissibleTwoTimeRUOT ν Ψ (tGrid k.castSucc) (tGrid k.succ)
        (μ k.castSucc) (μ k.succ) traj) :
    ruotMultiTimeCost ν Ψ tGrid μ =
      ∑ k : Fin K,
        ((tGrid (Fin.last K) - tGrid 0) / (tGrid k.succ - tGrid k.castSucc)) *
          ruotTwoTimeCost ν Ψ (tGrid k.castSucc) (tGrid k.succ) (μ k.castSucc) (μ k.succ) := by
  rw [ruotMultiTimeCost_def, multiTimeAction_sInf_eq_sum hK hΨ hne, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨traj, htraj⟩ := hne k
  have hdt : tGrid k.succ - tGrid k.castSucc ≠ 0 := sub_ne_zero_of_ne htraj.hab.ne'
  rw [ruotTwoTimeCost_def]; field_simp [hdt]

/-- Half-scaled counterpart of `ruotMultiTimeCost_eq_sum` for `ruotMultiTimeHalfCost`. -/
theorem ruotMultiTimeHalfCost_eq_sum {ν : ℝ} {Ψ : ℝ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hΨ : ∀ g, 0 ≤ Ψ g) {tGrid : Fin (K + 1) → ℝ}
    {μ : Fin (K + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hne : ∀ k : Fin K, ∃ traj : RUOTTrajectory d,
      IsAdmissibleTwoTimeRUOT ν Ψ (tGrid k.castSucc) (tGrid k.succ)
        (μ k.castSucc) (μ k.succ) traj) :
    ruotMultiTimeHalfCost ν Ψ tGrid μ =
      (1 / 2) * ∑ k : Fin K,
        ((tGrid (Fin.last K) - tGrid 0) / (tGrid k.succ - tGrid k.castSucc)) *
          ruotTwoTimeCost ν Ψ (tGrid k.castSucc) (tGrid k.succ) (μ k.castSucc) (μ k.succ) := by
  rw [ruotMultiTimeHalfCost_def, ruotMultiTimeCost_eq_sum hK hΨ hne]

/-- Equivalence between minimizing `ruotMultiTimeCost` and attaining `ruotMultiTimeHalfCost`. -/
theorem isMultiTimeRUOTMinimizer_iff_halfCost {ν : ℝ} {Ψ : ℝ → ℝ} {K : ℕ}
    {tGrid : Fin (K + 1) → ℝ} {μ : Fin (K + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {traj : RUOTTrajectory d} :
    IsMultiTimeRUOTMinimizer ν Ψ tGrid μ traj ↔
      IsAdmissibleMultiTimeRUOT ν Ψ tGrid μ traj ∧
        ((tGrid (Fin.last K) - tGrid 0) / 2) *
          ruotIntervalAction Ψ traj (tGrid 0) (tGrid (Fin.last K)) =
          ruotMultiTimeHalfCost ν Ψ tGrid μ := by
  rw [IsMultiTimeRUOTMinimizer, ruotMultiTimeHalfCost_def]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linarith

/-- **Restriction of multi-time RUOT minimizers**: if `traj` minimizes multi-time RUOT under
`0 ≤ Ψ`, then `traj` minimizes two-time RUOT on every consecutive subinterval
`[tGrid k.castSucc, tGrid k.succ]`. -/
theorem IsMultiTimeRUOTMinimizer.restrict {ν : ℝ} {Ψ : ℝ → ℝ} (hΨ : ∀ g, 0 ≤ Ψ g) {K : ℕ}
    {tGrid : Fin (K + 1) → ℝ} {μ : Fin (K + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {traj : RUOTTrajectory d} (hmin : IsMultiTimeRUOTMinimizer ν Ψ tGrid μ traj) (k : Fin K) :
    IsTwoTimeRUOTMinimizer ν Ψ (tGrid k.castSucc) (tGrid k.succ)
      (μ k.castSucc) (μ k.succ) traj := by
  obtain ⟨hadm, hcost⟩ := hmin
  refine ⟨hadm.restrict k, ?_⟩
  have hne : ∀ j : Fin K, ∃ tr,
      IsAdmissibleTwoTimeRUOT ν Ψ (tGrid j.castSucc) (tGrid j.succ)
        (μ j.castSucc) (μ j.succ) tr := fun j ↦ ⟨traj, hadm.restrict j⟩
  have htot_pos : tGrid (Fin.last K) - tGrid 0 ≠ 0 := sub_ne_zero_of_ne hadm.toTwoTime.hab.ne'
  rw [ruotMultiTimeCost_def, multiTimeAction_sInf_eq_sum hadm.one_le_steps hΨ hne] at hcost
  have hact_eq := mul_left_cancel₀ htot_pos hcost
  rw [hadm.ruotIntervalAction_eq_sum] at hact_eq
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin K)),
      sInf {c : ℝ |
        ∃ tr : RUOTTrajectory d,
          IsAdmissibleTwoTimeRUOT ν Ψ (tGrid j.castSucc) (tGrid j.succ)
            (μ j.castSucc) (μ j.succ) tr ∧
            ruotIntervalAction Ψ tr (tGrid j.castSucc) (tGrid j.succ) = c} ≤
        ruotIntervalAction Ψ traj (tGrid j.castSucc) (tGrid j.succ) :=
    fun j _ ↦ csInf_le
      (bddBelow_twoTimeActionSet hΨ (tGrid j.castSucc) (tGrid j.succ) (μ j.castSucc) (μ j.succ))
      ⟨traj, hadm.restrict j, rfl⟩
  rw [ruotTwoTimeCost_def,
    ← (Finset.sum_eq_sum_iff_of_le hle).mp hact_eq.symm k (Finset.mem_univ k)]

/-- **Multi-time RUOT concatenation minimizer equivalence**: for nonnegative penalty `0 ≤ Ψ` and
admissible subinterval trajectories `pieces`, the concatenated trajectory
`concatRUOTTrajectories tGrid pieces` minimizes multi-time RUOT if and only if every `pieces k`
minimizes two-time RUOT on `[tGrid k.castSucc, tGrid k.succ]`. -/
theorem isMultiTimeRUOTMinimizer_concatRUOTTrajectories_iff {ν : ℝ} {Ψ : ℝ → ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hΨ : ∀ g, 0 ≤ Ψ g) {tGrid : Fin (K + 1) → ℝ}
    {μ : Fin (K + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pieces : Fin K → RUOTTrajectory d}
    (hpieces : ∀ k : Fin K,
      IsAdmissibleTwoTimeRUOT ν Ψ (tGrid k.castSucc) (tGrid k.succ)
        (μ k.castSucc) (μ k.succ) (pieces k)) :
    IsMultiTimeRUOTMinimizer ν Ψ tGrid μ (concatRUOTTrajectories tGrid pieces) ↔
      ∀ k : Fin K,
        IsTwoTimeRUOTMinimizer ν Ψ (tGrid k.castSucc) (tGrid k.succ)
          (μ k.castSucc) (μ k.succ) (pieces k) := by
  have hadm := isAdmissibleMultiTimeRUOT_concatRUOTTrajectories hK hpieces
  have hne : ∀ k : Fin K, ∃ tr,
      IsAdmissibleTwoTimeRUOT ν Ψ (tGrid k.castSucc) (tGrid k.succ)
        (μ k.castSucc) (μ k.succ) tr := fun k ↦ ⟨pieces k, hpieces k⟩
  have htot_ne : tGrid (Fin.last K) - tGrid 0 ≠ 0 := sub_ne_zero_of_ne hadm.toTwoTime.hab.ne'
  have hle : ∀ k ∈ Finset.univ,
      sInf {c : ℝ |
        ∃ tr : RUOTTrajectory d,
          IsAdmissibleTwoTimeRUOT ν Ψ (tGrid k.castSucc) (tGrid k.succ)
            (μ k.castSucc) (μ k.succ) tr ∧
            ruotIntervalAction Ψ tr (tGrid k.castSucc) (tGrid k.succ) = c} ≤
        ruotIntervalAction Ψ (pieces k) (tGrid k.castSucc) (tGrid k.succ) :=
    fun k _ ↦ csInf_le
      (bddBelow_twoTimeActionSet hΨ (tGrid k.castSucc) (tGrid k.succ) (μ k.castSucc) (μ k.succ))
      ⟨pieces k, hpieces k, rfl⟩
  constructor
  · rintro ⟨_, hcost⟩ k
    refine ⟨hpieces k, ?_⟩
    rw [ruotMultiTimeCost_def, multiTimeAction_sInf_eq_sum hK hΨ hne,
      ruotIntervalAction_concatRUOTTrajectories hK hpieces] at hcost
    have hsum_eq := mul_left_cancel₀ htot_ne hcost
    rw [ruotTwoTimeCost_def,
      ← (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq.symm k (Finset.mem_univ k)]
  · intro hmin_k
    refine ⟨hadm, ?_⟩
    rw [ruotMultiTimeCost_def, multiTimeAction_sInf_eq_sum hK hΨ hne,
      ruotIntervalAction_concatRUOTTrajectories hK hpieces]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_cost := (hmin_k k).2
    rw [ruotTwoTimeCost_def] at hk_cost
    exact mul_left_cancel₀ (sub_ne_zero_of_ne (hpieces k).hab.ne') hk_cost

/-- Half-scaled multi-time RUOT minimizer equivalence for `ruotMultiTimeHalfCost`. -/
theorem isMultiTimeRUOTHalfCost_minimizer_concatRUOTTrajectories_iff {ν : ℝ} {Ψ : ℝ → ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hΨ : ∀ g, 0 ≤ Ψ g) {tGrid : Fin (K + 1) → ℝ}
    {μ : Fin (K + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pieces : Fin K → RUOTTrajectory d}
    (hpieces : ∀ k : Fin K,
      IsAdmissibleTwoTimeRUOT ν Ψ (tGrid k.castSucc) (tGrid k.succ)
        (μ k.castSucc) (μ k.succ) (pieces k)) :
    (IsAdmissibleMultiTimeRUOT ν Ψ tGrid μ (concatRUOTTrajectories tGrid pieces) ∧
      ((tGrid (Fin.last K) - tGrid 0) / 2) *
        ruotIntervalAction Ψ (concatRUOTTrajectories tGrid pieces)
          (tGrid 0) (tGrid (Fin.last K)) =
        ruotMultiTimeHalfCost ν Ψ tGrid μ) ↔
      ∀ k : Fin K,
        IsTwoTimeRUOTMinimizer ν Ψ (tGrid k.castSucc) (tGrid k.succ)
          (μ k.castSucc) (μ k.succ) (pieces k) := by
  rw [← isMultiTimeRUOTMinimizer_iff_halfCost,
    isMultiTimeRUOTMinimizer_concatRUOTTrajectories_iff hK hΨ hpieces]

/-! #### Concrete 3-time-point Gaussian heat-flow non-vacuity witness -/

private def euclidFinOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
  { (EuclideanSpace.proj (0 : Fin 1)).toLinearMap with
    invFun := fun r ↦ EuclideanSpace.single 0 r
    left_inv := fun x ↦ by ext i; fin_cases i; simp
    right_inv := fun r ↦ by simp
    norm_map' := fun x ↦ by
      change |x.ofLp 0| = ‖x‖
      rw [← sq_eq_sq₀ (abs_nonneg _) (norm_nonneg x), sq_abs, EuclideanSpace.norm_sq_eq]
      simp }

/-- Explicit 1D unbalanced Gaussian heat-flow trajectory on `EuclideanSpace ℝ (Fin 1)` with zero
drift, constant growth rate `r`, and density
$\rho_t(x) = (2\pi)^{-1/2} t^{-1/2} \exp(r t - \|x\|^2 / (2 t))$ for $t > 0$. -/
def heatGrowthTrajectory (r : ℝ) : RUOTTrajectory 1 where
  ρ t x := (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt t)⁻¹ * Real.exp (r * t - ‖x‖ ^ 2 / (2 * t))
  u _ _ := 0
  g _ _ := r

/-- For every `t > 0` and `x`, `heatGrowthTrajectory r` satisfies the classical Fokker–Planck
equation with unit diffusion `ν = 1` and constant growth source `r`. -/
theorem heatGrowthTrajectory_satisfiesFokkerPlanckSourceAt (r : ℝ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin 1)) :
    SatisfiesFokkerPlanckSourceAt 1 (heatGrowthTrajectory r).ρ
      (heatGrowthTrajectory r).u (heatGrowthTrajectory r).g t x := by
  set c := (Real.sqrt (2 * Real.pi))⁻¹
  have hsp_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have ht_ne : t ≠ 0 := ht.ne'
  have h2t_ne : 2 * t ≠ 0 := mul_ne_zero two_ne_zero ht_ne
  have hd_sqrt_inv : HasDerivAt (fun s : ℝ ↦ (Real.sqrt s)⁻¹)
      (-(1 / (2 * Real.sqrt t)) / (Real.sqrt t) ^ 2) t :=
    (Real.hasDerivAt_sqrt ht_ne).inv hsqrt_ne
  have hd1 : HasDerivAt (fun s : ℝ ↦ r * s) (r * 1) t := (hasDerivAt_id t).const_mul r
  have hd2 : HasDerivAt (fun s : ℝ ↦ ‖x‖ ^ 2 / (2 * s))
      ((0 * (2 * t) - ‖x‖ ^ 2 * (2 * 1)) / (2 * t) ^ 2) t :=
    (hasDerivAt_const t (‖x‖ ^ 2)).div ((hasDerivAt_id t).const_mul (2 : ℝ)) h2t_ne
  have hd_arg : HasDerivAt (fun s : ℝ ↦ r * s - ‖x‖ ^ 2 / (2 * s))
      (r * 1 - (0 * (2 * t) - ‖x‖ ^ 2 * (2 * 1)) / (2 * t) ^ 2) t := by
    simpa [Pi.sub_def] using hd1.sub hd2
  have hd_time : HasDerivAt (fun s ↦ (heatGrowthTrajectory r).ρ s x)
      (c * (-(1 / (2 * Real.sqrt t)) / (Real.sqrt t) ^ 2 * Real.exp (r * t - ‖x‖ ^ 2 / (2 * t)) +
        (Real.sqrt t)⁻¹ * (Real.exp (r * t - ‖x‖ ^ 2 / (2 * t)) *
          (r * 1 - (0 * (2 * t) - ‖x‖ ^ 2 * (2 * 1)) / (2 * t) ^ 2)))) t := by
    have hprod := (hd_sqrt_inv.mul hd_arg.exp).const_mul c
    simpa only [Pi.mul_def, heatGrowthTrajectory, mul_assoc] using hprod
  let φ : ℝ → ℝ := fun z ↦ c * (Real.sqrt t)⁻¹ * Real.exp (r * t - z / (2 * t))
  have hφ_cd : ContDiff ℝ 2 φ := by unfold φ; fun_prop
  have hρ_eq_φ : (heatGrowthTrajectory r).ρ t = fun y ↦ φ (‖y‖ ^ 2) := rfl
  have hρ_cd : ContDiff ℝ 2 ((heatGrowthTrajectory r).ρ t) :=
    hρ_eq_φ ▸ hφ_cd.comp (contDiff_norm_sq ℝ)
  have hdφ1 : ∀ z : ℝ, HasDerivAt φ
      (c * (Real.sqrt t)⁻¹ * (Real.exp (r * t - z / (2 * t)) * (0 - 1 / (2 * t)))) z := fun z ↦ by
    have hlin : HasDerivAt (fun w : ℝ ↦ r * t - w / (2 * t)) (0 - 1 / (2 * t)) z := by
      simpa [Pi.sub_def] using (hasDerivAt_const z (r * t)).sub
        ((hasDerivAt_id z).div_const (2 * t))
    simpa only [φ, mul_assoc] using hlin.exp.const_mul (c * (Real.sqrt t)⁻¹)
  have hdφ2 : HasDerivAt (deriv φ)
      ((c * (Real.sqrt t)⁻¹ * (0 - 1 / (2 * t))) *
        (Real.exp (r * t - ‖x‖ ^ 2 / (2 * t)) * (0 - 1 / (2 * t)))) (‖x‖ ^ 2) := by
    have hderiv_φ1 : deriv φ = fun z ↦
        (c * (Real.sqrt t)⁻¹ * (0 - 1 / (2 * t))) * Real.exp (r * t - z / (2 * t)) := by
      ext z; rw [(hdφ1 z).deriv]; ring
    rw [hderiv_φ1]
    have hlin : HasDerivAt (fun w : ℝ ↦ r * t - w / (2 * t)) (0 - 1 / (2 * t)) (‖x‖ ^ 2) := by
      simpa [Pi.sub_def] using (hasDerivAt_const (‖x‖ ^ 2) (r * t)).sub
        ((hasDerivAt_id (‖x‖ ^ 2)).div_const (2 * t))
    exact hlin.exp.const_mul _
  refine ⟨hd_time.differentiableAt, hρ_cd.contDiffAt, differentiableAt_const 0, ?_⟩
  have hzero_flux : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      (heatGrowthTrajectory r).ρ t y • (heatGrowthTrajectory r).u t y) = 0 := by
    ext y; simp [heatGrowthTrajectory]
  have hlap : Δ ((heatGrowthTrajectory r).ρ t) x =
      4 * ‖x‖ ^ 2 * deriv (deriv φ) (‖x‖ ^ 2) +
        2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) * deriv φ (‖x‖ ^ 2) :=
    hρ_eq_φ ▸ hφ_cd.laplacian_comp_norm_sq x
  rw [hd_time.deriv, hzero_flux, vecDivergence_zero, add_zero, hlap, hdφ2.deriv,
    (hdφ1 (‖x‖ ^ 2)).deriv]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  rw [hfin]
  simp only [Nat.cast_one, heatGrowthTrajectory, c]
  field_simp [hsp_ne, hsqrt_ne, ht_ne]
  rw [Real.sq_sqrt ht.le]
  ring

private lemma integral_heatGrowthDensity {r t : ℝ} (ht : 0 < t) :
    (∫ x : EuclideanSpace ℝ (Fin 1), (heatGrowthTrajectory r).ρ t x) = Real.exp (r * t) := by
  have hrew : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (heatGrowthTrajectory r).ρ t x) =
      fun x : EuclideanSpace ℝ (Fin 1) ↦
        ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt t)⁻¹ * Real.exp (r * t)) *
          Real.exp (-(1 / (2 * t)) * (euclidFinOneEquiv x) ^ 2) := by
    ext x
    have hnorm : ‖x‖ ^ 2 = (euclidFinOneEquiv x) ^ 2 := by
      rw [← euclidFinOneEquiv.norm_map x, Real.norm_eq_abs, sq_abs]
    have hexp : r * t - (euclidFinOneEquiv x) ^ 2 / (2 * t) =
        r * t + -(1 / (2 * t)) * (euclidFinOneEquiv x) ^ 2 := by ring
    simp only [heatGrowthTrajectory, hnorm, hexp, Real.exp_add]
    ring
  rw [hrew, integral_const_mul]
  have hcomp :
      (∫ x : EuclideanSpace ℝ (Fin 1),
        Real.exp (-(1 / (2 * t)) * (euclidFinOneEquiv x) ^ 2)) =
        ∫ u : ℝ, Real.exp (-(1 / (2 * t)) * u ^ 2) :=
    euclidFinOneEquiv.measurePreserving.integral_comp
      euclidFinOneEquiv.toHomeomorph.measurableEmbedding
      (fun u : ℝ ↦ Real.exp (-(1 / (2 * t)) * u ^ 2))
  rw [hcomp, integral_gaussian (1 / (2 * t))]
  have hpi_div : Real.pi / (1 / (2 * t)) = (2 * Real.pi) * t := by field_simp [ht.ne']
  rw [hpi_div, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hsp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  field_simp [hsp, hst]

/-- **Concrete 3-time-point non-vacuity theorem**: on `EuclideanSpace ℝ (Fin 1)` with snapshot
times `![1, 2, 3]` ($K = 2$), unit diffusion `ν = 1`, quadratic growth penalty
`Ψ(g) = g ^ 2 / 2`, and any constant growth rate `r : ℝ`, `heatGrowthTrajectory r` is a valid
`IsAdmissibleMultiTimeRUOT` trajectory whose total mass at snapshot `t` equals $\exp(r t)$. -/
theorem heatGrowthTrajectory_isAdmissibleMultiTimeRUOT (r : ℝ) :
    IsAdmissibleMultiTimeRUOT 1 (fun g ↦ g ^ 2 / 2)
      ![(1 : ℝ), 2, 3] (fun i ↦ (heatGrowthTrajectory r).ρ (![(1 : ℝ), 2, 3] i))
      (heatGrowthTrajectory r) ∧
      ∀ t : ℝ, 0 < t →
        (∫ x : EuclideanSpace ℝ (Fin 1), (heatGrowthTrajectory r).ρ t x) = Real.exp (r * t) := by
  have hmono : StrictMono ![(1 : ℝ), 2, 3] :=
    Fin.strictMono_iff_lt_succ.mpr fun k ↦ by fin_cases k <;> norm_num
  have hslice_eq : ∀ t ∈ Icc (1 : ℝ) 3,
      ruotSliceCost (fun g ↦ g ^ 2 / 2) (heatGrowthTrajectory r) t =
        (r ^ 2 / 2) * Real.exp (r * t) := by
    intro t ht
    rw [ruotSliceCost_def]
    simp only [heatGrowthTrajectory, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_add]
    change (∫ x : EuclideanSpace ℝ (Fin 1), (r ^ 2 / 2) * (heatGrowthTrajectory r).ρ t x) = _
    rw [integral_const_mul, integral_heatGrowthDensity (lt_of_lt_of_le zero_lt_one ht.1)]
  have hslice_int : ∀ t ∈ Icc (1 : ℝ) 3,
      Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (1 / 2 * ‖(heatGrowthTrajectory r).u t x‖ ^ 2 +
          ((heatGrowthTrajectory r).g t x) ^ 2 / 2) * (heatGrowthTrajectory r).ρ t x) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hbase : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
        Real.exp (-(1 / (2 * t)) * (euclidFinOneEquiv x) ^ 2)) :=
      euclidFinOneEquiv.measurePreserving.integrable_comp_of_integrable
        (integrable_exp_neg_mul_sq (by positivity))
    have hrew : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (1 / 2 * ‖(heatGrowthTrajectory r).u t x‖ ^ 2 +
          ((heatGrowthTrajectory r).g t x) ^ 2 / 2) * (heatGrowthTrajectory r).ρ t x) =
        fun x : EuclideanSpace ℝ (Fin 1) ↦
          ((r ^ 2 / 2) * (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt t)⁻¹ * Real.exp (r * t)) *
            Real.exp (-(1 / (2 * t)) * (euclidFinOneEquiv x) ^ 2) := by
      ext x
      have hnorm : ‖x‖ ^ 2 = (euclidFinOneEquiv x) ^ 2 := by
        rw [← euclidFinOneEquiv.norm_map x, Real.norm_eq_abs, sq_abs]
      have hexp : r * t - (euclidFinOneEquiv x) ^ 2 / (2 * t) =
          r * t + -(1 / (2 * t)) * (euclidFinOneEquiv x) ^ 2 := by ring
      simp only [heatGrowthTrajectory, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, zero_add, hnorm, hexp, Real.exp_add]
      ring
    exact hrew ▸ hbase.const_mul _
  have hcont_slice : ContinuousOn (fun t : ℝ ↦ (r ^ 2 / 2) * Real.exp (r * t)) (Icc 1 3) := by
    fun_prop
  refine ⟨{
    one_le_steps := by decide
    strictMono_tGrid := hmono
    marginal_eq := fun _ ↦ rfl
    toTwoTime :=
      { hab := by norm_num [Fin.last]
        ρ_nonneg := fun t _ x ↦ by simp only [heatGrowthTrajectory]; positivity
        ρ_cont_time := fun x ↦ by
          change ContinuousOn (fun t : ℝ ↦
            (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt t)⁻¹ *
              Real.exp (r * t - ‖x‖ ^ 2 / (2 * t))) (Icc 1 3)
          refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) ?_
          · exact ContinuousOn.inv₀ Real.continuous_sqrt.continuousOn fun t ht ↦
              (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one ht.1)).ne'
          · exact Real.continuous_exp.comp_continuousOn
              (ContinuousOn.sub (by fun_prop)
                (ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦ by linarith [ht.1]))
        init_eq := rfl
        term_eq := rfl
        fpk_piecewise := ⟨∅, fun t ht _ x ↦
          heatGrowthTrajectory_satisfiesFokkerPlanckSourceAt r (lt_trans zero_lt_one ht.1) x⟩
        slice_integrable := hslice_int
        time_integrable := hcont_slice.integrableOn_Icc.congr_fun
          (fun t ht ↦ (hslice_eq t ht).symm) measurableSet_Icc } },
    fun _ ht ↦ integral_heatGrowthDensity ht⟩

/-- Zero-growth Gaussian heat-flow minimizer witness: for any nonnegative growth penalty `Ψ` with
`Ψ 0 = 0`, `heatGrowthTrajectory 0` minimizes multi-time RUOT across `![1, 2, 3]`. -/
theorem isMultiTimeRUOTMinimizer_heatGrowthTrajectory_zero {Ψ : ℝ → ℝ}
    (hΨ : ∀ g, 0 ≤ Ψ g) (hΨ0 : Ψ 0 = 0) :
    IsMultiTimeRUOTMinimizer 1 Ψ ![(1 : ℝ), 2, 3]
      (fun i ↦ (heatGrowthTrajectory 0).ρ (![(1 : ℝ), 2, 3] i))
      (heatGrowthTrajectory 0) := by
  have hbase := (heatGrowthTrajectory_isAdmissibleMultiTimeRUOT 0).1
  have hslice0 : ∀ t, ruotSliceCost Ψ (heatGrowthTrajectory 0) t = 0 := fun t ↦ by
    simp [ruotSliceCost_def, heatGrowthTrajectory, hΨ0]
  have hadm : IsAdmissibleMultiTimeRUOT 1 Ψ ![(1 : ℝ), 2, 3]
      (fun i ↦ (heatGrowthTrajectory 0).ρ (![(1 : ℝ), 2, 3] i)) (heatGrowthTrajectory 0) :=
    { one_le_steps := hbase.one_le_steps, strictMono_tGrid := hbase.strictMono_tGrid
      marginal_eq := hbase.marginal_eq
      toTwoTime :=
        { hab := hbase.toTwoTime.hab, ρ_nonneg := hbase.toTwoTime.ρ_nonneg
          ρ_cont_time := hbase.toTwoTime.ρ_cont_time, init_eq := rfl, term_eq := rfl
          fpk_piecewise := hbase.toTwoTime.fpk_piecewise
          slice_integrable := fun t _ ↦ by
            have hzero : (fun x : EuclideanSpace ℝ (Fin 1) ↦
                (1 / 2 * ‖(heatGrowthTrajectory 0).u t x‖ ^ 2 +
                  Ψ ((heatGrowthTrajectory 0).g t x)) * (heatGrowthTrajectory 0).ρ t x) = 0 := by
              ext x; simp [heatGrowthTrajectory, hΨ0]
            rw [hzero]
            exact integrable_zero _ _ _
          time_integrable := funext hslice0 ▸ integrableOn_zero } }
  have hact0 : ruotIntervalAction Ψ (heatGrowthTrajectory 0)
      (![(1 : ℝ), 2, 3] 0) (![(1 : ℝ), 2, 3] (Fin.last 2)) = 0 := by
    simp [ruotIntervalAction_def, hslice0]
  refine ⟨hadm, ?_⟩
  rw [ruotMultiTimeCost_def, hact0, mul_zero, eq_comm, mul_eq_zero]
  exact Or.inr (le_antisymm (csInf_le (bddBelow_multiTimeActionSet hΨ _ _) ⟨_, hadm, hact0⟩)
    (le_csInf ⟨0, _, hadm, hact0⟩ fun _ ⟨_, htr, htr_eq⟩ ↦
      htr_eq ▸ htr.toTwoTime.ruotIntervalAction_nonneg hΨ))

/-- Concatenating two RUOT pieces with distinct constant spatial drifts `u₁ ≠ u₂` across
`![0, 1, 2]` produces a velocity field that fails to be time-continuous at `t = 1`. -/
theorem not_continuousAt_concatRUOTTrajectories_const_drift
    (ρ₁ ρ₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (g₁ g₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    {u₁ u₂ : EuclideanSpace ℝ (Fin d)} (hu : u₁ ≠ u₂) :
    ¬ ContinuousAt (fun t ↦ (concatRUOTTrajectories ![(0 : ℝ), 1, 2]
      ![{ ρ := ρ₁, u := fun _ _ ↦ u₁, g := g₁ },
        { ρ := ρ₂, u := fun _ _ ↦ u₂, g := g₂ }]).u t 0) 1 := by
  intro hcont
  set pieces : Fin 2 → RUOTTrajectory d :=
    ![{ ρ := ρ₁, u := fun _ _ ↦ u₁, g := g₁ }, { ρ := ρ₂, u := fun _ _ ↦ u₂, g := g₂ }]
  have hmono : StrictMono ![(0 : ℝ), 1, 2] :=
    Fin.strictMono_iff_lt_succ.mpr fun k ↦ by fin_cases k <;> norm_num
  have hu1 : (concatRUOTTrajectories ![(0 : ℝ), 1, 2] pieces).u 1 0 = u₁ := by
    have hidx : activePieceIndex (by decide : 0 < 2) ![(0 : ℝ), 1, 2] 1 = 0 :=
      activePieceIndex_eq_zero (by decide : 0 < 2) (t := 1) (by norm_num)
    simp [concatRUOTTrajectories, hidx, pieces]
  have hev : (fun t ↦ (concatRUOTTrajectories ![(0 : ℝ), 1, 2] pieces).u t 0) =ᶠ[𝓝[>] (1 : ℝ)]
      fun _ ↦ u₂ := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with t ht
    simpa [pieces] using
      congrFun (concatRUOTTrajectories_eq_on_Ioc hmono pieces 1 ⟨ht.1, ht.2.le⟩).2.1 0
  exact hu (tendsto_nhds_unique (hu1 ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' hev.symm))

/-- Dynamic Wasserstein–Fisher–Rao PDE optimal value on `[0, 1]`
($\nu = 0$, $\Psi(g) = \frac{\delta^2}{2} g^2$,
$\partial_t \rho + \nabla_{\bm{x}} \cdot (\rho \bm{u}) = \rho g$, $\rho_0 = \mu_0$,
$\rho_1 = \mu_1$). -/
def dynamicWfrPdeCost (δ : ℝ) (μ₀ μ₁ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ruotTwoTimeCost 0 (fun g ↦ (δ ^ 2 / 2) * g ^ 2) 0 1 μ₀ μ₁

/-- Definitional unfolding of `dynamicWfrPdeCost`. -/
theorem dynamicWfrPdeCost_def (δ : ℝ) (μ₀ μ₁ : EuclideanSpace ℝ (Fin d) → ℝ) :
    dynamicWfrPdeCost δ μ₀ μ₁ =
      ruotTwoTimeCost 0 (fun g ↦ (δ ^ 2 / 2) * g ^ 2) 0 1 μ₀ μ₁ := by rfl

/-- Explicit Benamou–Brenier–Chizat PDE action representation of `dynamicWfrPdeCost` on `[0, 1]`. -/
theorem dynamicWfrPdeCost_eq_sInf (δ : ℝ) (μ₀ μ₁ : EuclideanSpace ℝ (Fin d) → ℝ) :
    dynamicWfrPdeCost δ μ₀ μ₁ =
      sInf {c : ℝ | ∃ traj : RUOTTrajectory d,
        IsAdmissibleTwoTimeRUOT 0 (fun g ↦ (δ ^ 2 / 2) * g ^ 2) 0 1 μ₀ μ₁ traj ∧
          (∫ t in Icc (0 : ℝ) 1,
            ∫ x, (1 / 2 * (‖traj.u t x‖ ^ 2 + δ ^ 2 * (traj.g t x) ^ 2)) * traj.ρ t x) = c} := by
  rw [dynamicWfrPdeCost_def, ruotTwoTimeCost_def, sub_zero, one_mul]
  congr 1; ext c; constructor
  · rintro ⟨traj, htraj, rfl⟩
    refine ⟨traj, htraj, ?_⟩
    rw [ruotIntervalAction_def]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    rw [ruotSliceCost_def]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
  · rintro ⟨traj, htraj, rfl⟩
    refine ⟨traj, htraj, ?_⟩
    rw [ruotIntervalAction_def]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    rw [ruotSliceCost_def]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)

/-- Zero-growth dynamic RUOT optimal value $\mathrm{RUOT}_{\mathrm{no\ growth}}(\mu_0, \mu_1)$ on
`[0, 1]` constraining $g_t \equiv 0$ ($\partial_t \rho + \nabla_{\bm{x}} \cdot (\rho \bm{u}) =
\frac{\nu^2}{2}\Delta_{\bm{x}}\rho$, $\rho_0 = \mu_0$, $\rho_1 = \mu_1$). -/
def ruotNoGrowthCost (ν : ℝ) (μ₀ μ₁ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sInf {c : ℝ | ∃ traj : RUOTTrajectory d,
    IsAdmissibleTwoTimeRUOT ν (fun _ ↦ 0) 0 1 μ₀ μ₁ traj ∧ traj.g = 0 ∧
      (∫ t in Icc (0 : ℝ) 1, ∫ x, (1 / 2 * ‖traj.u t x‖ ^ 2) * traj.ρ t x) = c}

/-- Definitional unfolding of `ruotNoGrowthCost`. -/
theorem ruotNoGrowthCost_def (ν : ℝ) (μ₀ μ₁ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ruotNoGrowthCost ν μ₀ μ₁ =
      sInf {c : ℝ | ∃ traj : RUOTTrajectory d,
        IsAdmissibleTwoTimeRUOT ν (fun _ ↦ 0) 0 1 μ₀ μ₁ traj ∧ traj.g = 0 ∧
          (∫ t in Icc (0 : ℝ) 1, ∫ x, (1 / 2 * ‖traj.u t x‖ ^ 2) * traj.ρ t x) = c} := by rfl

/-- When the growth penalty `Ψ` is nonnegative and satisfies `Ψ 0 = 0`, relaxing the zero-growth
constraint $g_t \equiv 0$ yields `ruotTwoTimeCost ν Ψ 0 1 μ₀ μ₁ ≤ ruotNoGrowthCost ν μ₀ μ₁`. -/
theorem ruotTwoTimeCost_le_ruotNoGrowthCost {ν : ℝ} {Ψ : ℝ → ℝ}
    (hΨ : ∀ g, 0 ≤ Ψ g) (hΨ0 : Ψ 0 = 0) {μ₀ μ₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hne : ∃ traj : RUOTTrajectory d,
      IsAdmissibleTwoTimeRUOT ν (fun _ ↦ 0) 0 1 μ₀ μ₁ traj ∧ traj.g = 0) :
    ruotTwoTimeCost ν Ψ 0 1 μ₀ μ₁ ≤ ruotNoGrowthCost ν μ₀ μ₁ := by
  rw [ruotTwoTimeCost_def, ruotNoGrowthCost_def, sub_zero, one_mul]
  rcases hne with ⟨traj₀, h₀, hg₀⟩
  refine le_csInf ⟨∫ t in Icc (0 : ℝ) 1, ∫ x, (1 / 2 * ‖traj₀.u t x‖ ^ 2) * traj₀.ρ t x,
    traj₀, h₀, hg₀, rfl⟩ ?_
  rintro c ⟨traj, htraj, hg, rfl⟩
  have hslice_eq : ∀ t, ruotSliceCost Ψ traj t = ruotSliceCost (fun _ ↦ 0) traj t := fun t ↦ by
    simp [ruotSliceCost_def, hg, hΨ0]
  have hadmΨ : IsAdmissibleTwoTimeRUOT ν Ψ 0 1 μ₀ μ₁ traj :=
    { hab := htraj.hab, ρ_nonneg := htraj.ρ_nonneg, ρ_cont_time := htraj.ρ_cont_time
      init_eq := htraj.init_eq, term_eq := htraj.term_eq, fpk_piecewise := htraj.fpk_piecewise
      slice_integrable := fun t ht ↦ by simpa [hg, hΨ0] using htraj.slice_integrable t ht
      time_integrable := (funext hslice_eq).symm ▸ htraj.time_integrable }
  have hact_eq : ruotIntervalAction Ψ traj 0 1 =
      ∫ t in Icc (0 : ℝ) 1, ∫ x, (1 / 2 * ‖traj.u t x‖ ^ 2) * traj.ρ t x := by
    rw [ruotIntervalAction_def]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    rw [hslice_eq, ruotSliceCost_def]; simp
  have hbdd : BddBelow {c : ℝ | ∃ tr : RUOTTrajectory d,
      IsAdmissibleTwoTimeRUOT ν Ψ 0 1 μ₀ μ₁ tr ∧ ruotIntervalAction Ψ tr 0 1 = c} :=
    ⟨0, fun _ ⟨tr, htr, htr_eq⟩ ↦ htr_eq ▸ htr.ruotIntervalAction_nonneg hΨ⟩
  exact hact_eq ▸ csInf_le hbdd ⟨traj, hadmΨ, rfl⟩

end MultiTimeRUOT

end Papers.arxiv_2605_00545
