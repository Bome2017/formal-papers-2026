module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Juan M. Morales, "Second-Order Cone Valid Inequalities for Set-Point Tracking with Energy
Storage", arXiv:2611.21526 (v1), https://arxiv.org/abs/2611.21526. Original paper copyright (c)
2026 Juan M. Morales, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Tactic.Positivity

/-!
# Set-Point Tracking Problem with Energy Storage

Formalization of Section 2 ("Set-Point Tracking Problem") of Juan M. Morales,
*Second-Order Cone Valid Inequalities for Set-Point Tracking with Energy Storage*
(`arXiv:2611.21526v1`):

1. **Operational set and natural relaxation**: the multi-period storage feasible set
   `operationalSet` (`\mathcal{P}`) with power limits, state-of-charge bounds, inter-temporal
   energy balance, and bilinear complementarity `pd t * pc t = 0`, together with its convex
   natural relaxation `naturalRelaxationSet` dropping complementarity.
2. **Binary mode reformulation**: period-level and horizon-level equivalences between the
   complementarity constraints and binary mode indicators `u t ∈ {0, 1}` enforcing
   `pd t ≤ PbarD * (1 - u t)` and `pc t ≤ PbarC * u t`.
3. **Set-point tracking objective and epigraph reformulation**: the quadratic tracking objective
   `trackingObj`, the single-period epigraph set `singlePeriodEpigraph` (`\mathcal{E}_t`),
   the multi-period epigraph feasible set `epigraphFeasibleSet`, infimal-value and minimizer
   equivalences between the tracking problem and its epigraph form, and simultaneous
   charging/discharging shift invariance.
4. **Non-vacuity and strict relaxation witnesses**: an explicit `T = 2` feasible schedule in
   `operationalSet` with active charging at `t = 0` and active discharging at `t = 1`, and a
   witness in `naturalRelaxationSet \ operationalSet` exhibiting simultaneous charging and
   discharging with unchanged tracking error.

## Main declarations

- **Operational set & natural relaxation**: `Optimization.SetPointTracking.operationalSet`,
  `Optimization.SetPointTracking.operationalSet_def`,
  `Optimization.SetPointTracking.mem_operationalSet_iff`,
  `Optimization.SetPointTracking.naturalRelaxationSet`,
  `Optimization.SetPointTracking.naturalRelaxationSet_def`,
  `Optimization.SetPointTracking.mem_naturalRelaxationSet_iff`,
  `Optimization.SetPointTracking.operationalSet_subset_naturalRelaxationSet`,
  `Optimization.SetPointTracking.convex_naturalRelaxationSet`.
- **Binary mode reformulation**: `Optimization.SetPointTracking.compl_bounds_iff_exists_binary`,
  `Optimization.SetPointTracking.mem_operationalSet_iff_exists_binary`.
- **Objective & epigraph reformulation**: `Optimization.SetPointTracking.trackingObj`,
  `Optimization.SetPointTracking.trackingObj_def`,
  `Optimization.SetPointTracking.trackingObj_apply`,
  `Optimization.SetPointTracking.trackingObj_nonneg`,
  `Optimization.SetPointTracking.singlePeriodEpigraph`,
  `Optimization.SetPointTracking.singlePeriodEpigraph_def`,
  `Optimization.SetPointTracking.mem_singlePeriodEpigraph_iff`,
  `Optimization.SetPointTracking.epigraphFeasibleSet`,
  `Optimization.SetPointTracking.epigraphFeasibleSet_def`,
  `Optimization.SetPointTracking.mem_epigraphFeasibleSet_iff`,
  `Optimization.SetPointTracking.trackingObj_le_sum_epigraph`,
  `Optimization.SetPointTracking.mem_epigraphFeasibleSet_tracking`,
  `Optimization.SetPointTracking.sInf_trackingObj_eq_sInf_epigraph`,
  `Optimization.SetPointTracking.isMinOn_trackingObj_iff_epigraph`,
  `Optimization.SetPointTracking.trackingObj_simultaneous_shift`.
- **Witnesses**: `Optimization.SetPointTracking.operationalSet_witness_mem`,
  `Optimization.SetPointTracking.naturalRelaxationSet_witness_mem`,
  `Optimization.SetPointTracking.operationalSet_ssubset_naturalRelaxationSet_witness`.

## Source correspondence

Corresponds to `main_STP_Letter.tex` (`arXiv:2611.21526v1`,
Section 2, `\label{sec:Formulation}`): `\label{eq:Pset}`, `\label{eq:STP_max_power}`,
`\label{eq:STP_max_level}`, `\label{eq:STP_dynamic_state}`, `\label{eq:STP_comp}`,
`\label{eq:STP}`, `\label{eq:STP_epi}`, and `\label{eq:E}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Optimization.SetPointTracking

/-! ### 1. Operational set and natural convex relaxation -/

section OperationalSet

/-- Operational set of an energy storage unit over `T` periods with discharging/charging limits
`PbarD`, `PbarC`, state-of-charge bounds `sLo`, `sHi`, efficiencies `etaD`, `etaC`, period length
`delta`, and initial state of charge `s0`. Elements are triples `(pd, pc, s)` of discharging,
charging, and state-of-charge trajectories. -/
def operationalSet {T : ℕ} (PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ) :
    Set ((Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)) :=
  {x | ∀ t : Fin T,
    0 ≤ x.1 t ∧ x.1 t ≤ PbarD ∧
    0 ≤ x.2.1 t ∧ x.2.1 t ≤ PbarC ∧
    0 ≤ x.2.2 t ∧ sLo ≤ x.2.2 t ∧ x.2.2 t ≤ sHi ∧
    x.2.2 t = (Fin.cons s0 x.2.2 : Fin (T + 1) → ℝ) t.castSucc +
      delta * (etaC * x.2.1 t - x.1 t / etaD) ∧
    x.1 t * x.2.1 t = 0}

lemma operationalSet_def {T : ℕ} (PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ) :
    operationalSet PbarD PbarC sLo sHi etaD etaC delta s0 =
      {x : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) | ∀ t : Fin T,
        0 ≤ x.1 t ∧ x.1 t ≤ PbarD ∧
        0 ≤ x.2.1 t ∧ x.2.1 t ≤ PbarC ∧
        0 ≤ x.2.2 t ∧ sLo ≤ x.2.2 t ∧ x.2.2 t ≤ sHi ∧
        x.2.2 t = (Fin.cons s0 x.2.2 : Fin (T + 1) → ℝ) t.castSucc +
          delta * (etaC * x.2.1 t - x.1 t / etaD) ∧
        x.1 t * x.2.1 t = 0} := rfl

@[simp, grind =]
lemma mem_operationalSet_iff {T : ℕ} {PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ}
    {x : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)} :
    x ∈ operationalSet PbarD PbarC sLo sHi etaD etaC delta s0 ↔
      ∀ t : Fin T,
        0 ≤ x.1 t ∧ x.1 t ≤ PbarD ∧
        0 ≤ x.2.1 t ∧ x.2.1 t ≤ PbarC ∧
        0 ≤ x.2.2 t ∧ sLo ≤ x.2.2 t ∧ x.2.2 t ≤ sHi ∧
        x.2.2 t = (Fin.cons s0 x.2.2 : Fin (T + 1) → ℝ) t.castSucc +
          delta * (etaC * x.2.1 t - x.1 t / etaD) ∧
        x.1 t * x.2.1 t = 0 := Iff.rfl

/-- Natural convex relaxation of the storage operational set obtained by dropping the
complementarity constraints `pd t * pc t = 0`. -/
def naturalRelaxationSet {T : ℕ} (PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ) :
    Set ((Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)) :=
  {x | ∀ t : Fin T,
    0 ≤ x.1 t ∧ x.1 t ≤ PbarD ∧
    0 ≤ x.2.1 t ∧ x.2.1 t ≤ PbarC ∧
    0 ≤ x.2.2 t ∧ sLo ≤ x.2.2 t ∧ x.2.2 t ≤ sHi ∧
    x.2.2 t = (Fin.cons s0 x.2.2 : Fin (T + 1) → ℝ) t.castSucc +
      delta * (etaC * x.2.1 t - x.1 t / etaD)}

lemma naturalRelaxationSet_def {T : ℕ} (PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ) :
    naturalRelaxationSet PbarD PbarC sLo sHi etaD etaC delta s0 =
      {x : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ) | ∀ t : Fin T,
        0 ≤ x.1 t ∧ x.1 t ≤ PbarD ∧
        0 ≤ x.2.1 t ∧ x.2.1 t ≤ PbarC ∧
        0 ≤ x.2.2 t ∧ sLo ≤ x.2.2 t ∧ x.2.2 t ≤ sHi ∧
        x.2.2 t = (Fin.cons s0 x.2.2 : Fin (T + 1) → ℝ) t.castSucc +
          delta * (etaC * x.2.1 t - x.1 t / etaD)} := rfl

@[simp, grind =]
lemma mem_naturalRelaxationSet_iff {T : ℕ} {PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ}
    {x : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)} :
    x ∈ naturalRelaxationSet PbarD PbarC sLo sHi etaD etaC delta s0 ↔
      ∀ t : Fin T,
        0 ≤ x.1 t ∧ x.1 t ≤ PbarD ∧
        0 ≤ x.2.1 t ∧ x.2.1 t ≤ PbarC ∧
        0 ≤ x.2.2 t ∧ sLo ≤ x.2.2 t ∧ x.2.2 t ≤ sHi ∧
        x.2.2 t = (Fin.cons s0 x.2.2 : Fin (T + 1) → ℝ) t.castSucc +
          delta * (etaC * x.2.1 t - x.1 t / etaD) :=
  Iff.rfl

/-- Every operational schedule belongs to the natural relaxation set. -/
theorem operationalSet_subset_naturalRelaxationSet {T : ℕ}
    (PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ) :
    operationalSet (T := T) PbarD PbarC sLo sHi etaD etaC delta s0 ⊆
      naturalRelaxationSet PbarD PbarC sLo sHi etaD etaC delta s0 := by
  intro x hx
  rw [mem_naturalRelaxationSet_iff]
  intro t
  rw [mem_operationalSet_iff] at hx
  rcases hx t with ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

private lemma fin_cons_affine {T : ℕ} (s0 a b : ℝ) (hab : a + b = 1)
    (s₁ s₂ : Fin T → ℝ) (t : Fin T) :
    (Fin.cons s0 (a • s₁ + b • s₂) : Fin (T + 1) → ℝ) t.castSucc =
      a * (Fin.cons s0 s₁ : Fin (T + 1) → ℝ) t.castSucc +
        b * (Fin.cons s0 s₂ : Fin (T + 1) → ℝ) t.castSucc := by
  cases T with
  | zero => exact Fin.elim0 t
  | succ n =>
    refine Fin.cases ?_ ?_ t
    · simp only [Fin.castSucc_zero, Fin.cons_zero]
      calc s0 = (a + b) * s0 := by rw [hab, one_mul]
        _ = a * s0 + b * s0 := by ring
    · intro i
      simp only [Fin.castSucc_succ, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- The natural relaxation set is convex over `ℝ`. -/
theorem convex_naturalRelaxationSet {T : ℕ}
    (PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ) :
    Convex ℝ (naturalRelaxationSet (T := T) PbarD PbarC sLo sHi etaD etaC delta s0) := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  rw [mem_naturalRelaxationSet_iff] at hx hy ⊢
  intro t
  rcases hx t with ⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8⟩
  rcases hy t with ⟨hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8⟩
  have hCons := fin_cons_affine s0 a b hab x.2.2 y.2.2 t
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith, by nlinarith, by nlinarith, ?_⟩
  rw [hCons, hx8, hy8]
  ring

end OperationalSet

/-! ### 2. Binary mode reformulation -/

section BinaryReformulation

/-- Period-level equivalence between bounded complementarity constraints and binary mode
activation `u ∈ {0, 1}`. -/
theorem compl_bounds_iff_exists_binary {PbarD PbarC pd pc : ℝ}
    (hPd : 0 ≤ PbarD) (hPc : 0 ≤ PbarC) :
    (0 ≤ pd ∧ pd ≤ PbarD ∧ 0 ≤ pc ∧ pc ≤ PbarC ∧ pd * pc = 0) ↔
      ∃ u : ℝ, (u = 0 ∨ u = 1) ∧ 0 ≤ pd ∧ pd ≤ PbarD * (1 - u) ∧
        0 ≤ pc ∧ pc ≤ PbarC * u := by
  constructor
  · rintro ⟨hpd0, hpdP, hpc0, hpcP, hmul⟩
    rcases mul_eq_zero.mp hmul with hpd | hpc
    · refine ⟨1, Or.inr rfl, hpd0, ?_, hpc0, ?_⟩ <;> linarith
    · refine ⟨0, Or.inl rfl, hpd0, ?_, hpc0, ?_⟩ <;> linarith
  · rintro ⟨u, hu, hpd0, hpdU, hpc0, hpcU⟩
    rcases hu with rfl | rfl
    · have hpc : pc = 0 := by linarith
      refine ⟨hpd0, ?_, hpc0, by linarith [hPc], by simp [hpc]⟩
      linarith
    · have hpd : pd = 0 := by linarith
      refine ⟨hpd0, by linarith [hPd], hpc0, ?_, by simp [hpd]⟩
      linarith

/-- Horizon-level binary reformulation of the operational set: a trajectory lies in
`operationalSet` iff there exists a binary mode schedule `u : Fin T → ℝ` enforcing the
power limits `pd t ≤ PbarD * (1 - u t)` and `pc t ≤ PbarC * u t`. -/
theorem mem_operationalSet_iff_exists_binary {T : ℕ}
    {PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ}
    (hPd : 0 ≤ PbarD) (hPc : 0 ≤ PbarC)
    {x : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)} :
    x ∈ operationalSet PbarD PbarC sLo sHi etaD etaC delta s0 ↔
      ∃ u : Fin T → ℝ, ∀ t : Fin T,
        (u t = 0 ∨ u t = 1) ∧
        0 ≤ x.1 t ∧ x.1 t ≤ PbarD * (1 - u t) ∧
        0 ≤ x.2.1 t ∧ x.2.1 t ≤ PbarC * u t ∧
        0 ≤ x.2.2 t ∧ sLo ≤ x.2.2 t ∧ x.2.2 t ≤ sHi ∧
        x.2.2 t = (Fin.cons s0 x.2.2 : Fin (T + 1) → ℝ) t.castSucc +
          delta * (etaC * x.2.1 t - x.1 t / etaD) := by
  classical
  constructor
  · intro hx
    rw [mem_operationalSet_iff] at hx
    refine ⟨fun t ↦ if x.1 t = 0 then 1 else 0, fun t ↦ ?_⟩
    dsimp only
    rcases hx t with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    split_ifs with hpd
    · refine ⟨Or.inr rfl, h1, by simp [hpd], h3, by simpa using h4, h5, h6, h7, h8⟩
    · have hpc : x.2.1 t = 0 := (mul_eq_zero.mp h9).resolve_left hpd
      refine ⟨Or.inl rfl, h1, by simpa using h2, h3, by simp [hpc], h5, h6, h7, h8⟩
  · rintro ⟨u, hu⟩
    rw [mem_operationalSet_iff]
    intro t
    rcases hu t with ⟨huBin, h1, h2, h3, h4, h5, h6, h7, h8⟩
    rcases huBin with hu0 | hu1
    · have hpc : x.2.1 t = 0 := by linarith [show x.2.1 t ≤ PbarC * 0 from hu0 ▸ h4]
      refine ⟨h1, ?_, h3, ?_, h5, h6, h7, h8, by simp [hpc]⟩
      · linarith [show x.1 t ≤ PbarD * (1 - 0) from hu0 ▸ h2]
      · simpa [hpc] using hPc
    · have hpd : x.1 t = 0 := by linarith [show x.1 t ≤ PbarD * (1 - 1) from hu1 ▸ h2]
      refine ⟨h1, ?_, h3, ?_, h5, h6, h7, h8, by simp [hpd]⟩
      · simpa [hpd] using hPd
      · linarith [show x.2.1 t ≤ PbarC * 1 from hu1 ▸ h4]

end BinaryReformulation

/-! ### 3. Set-point tracking objective and epigraph reformulation -/

section TrackingAndEpigraph

/-- Quadratic set-point tracking error objective `∑ t, (pd t - pc t - ps t) ^ 2` for a
reference signal `ps`, discharging schedule `pd`, and charging schedule `pc`. -/
def trackingObj {T : ℕ} (ps pd pc : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, (pd t - pc t - ps t) ^ 2

lemma trackingObj_def {T : ℕ} (ps pd pc : Fin T → ℝ) :
    trackingObj ps pd pc = ∑ t : Fin T, (pd t - pc t - ps t) ^ 2 := rfl

@[simp, grind =]
lemma trackingObj_apply {T : ℕ} (ps pd pc : Fin T → ℝ) :
    trackingObj ps pd pc = ∑ t : Fin T, (pd t - pc t - ps t) ^ 2 := rfl

/-- The set-point tracking objective is nonnegative. -/
theorem trackingObj_nonneg {T : ℕ} (ps pd pc : Fin T → ℝ) :
    0 ≤ trackingObj ps pd pc :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Single-period epigraph `\mathcal{E}_t` of the tracking error under complementarity:
triples `(z, pd, pc)` with `0 ≤ pd`, `0 ≤ pc`, `(pd - pc - ps) ^ 2 ≤ z`, and `pd * pc = 0`. -/
def singlePeriodEpigraph (ps : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ (p.2.1 - p.2.2 - ps) ^ 2 ≤ p.1 ∧ p.2.1 * p.2.2 = 0}

lemma singlePeriodEpigraph_def (ps : ℝ) :
    singlePeriodEpigraph ps =
      {p : ℝ × ℝ × ℝ | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ (p.2.1 - p.2.2 - ps) ^ 2 ≤ p.1 ∧
        p.2.1 * p.2.2 = 0} := rfl

@[simp, grind =]
lemma mem_singlePeriodEpigraph_iff {ps : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ singlePeriodEpigraph ps ↔
      0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ (p.2.1 - p.2.2 - ps) ^ 2 ≤ p.1 ∧
        p.2.1 * p.2.2 = 0 := Iff.rfl

/-- Feasible set of the epigraph reformulation of the set-point tracking problem, pairing an
operational schedule `x = (pd, pc, s)` with auxiliary per-period epigraph variables `z`. -/
def epigraphFeasibleSet {T : ℕ} (PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ)
    (ps : Fin T → ℝ) :
    Set (((Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)) × (Fin T → ℝ)) :=
  {q | q.1 ∈ operationalSet PbarD PbarC sLo sHi etaD etaC delta s0 ∧
    ∀ t : Fin T, (q.2 t, q.1.1 t, q.1.2.1 t) ∈ singlePeriodEpigraph (ps t)}

lemma epigraphFeasibleSet_def {T : ℕ} (PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ)
    (ps : Fin T → ℝ) :
    epigraphFeasibleSet PbarD PbarC sLo sHi etaD etaC delta s0 ps =
      {q : ((Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)) × (Fin T → ℝ) |
        q.1 ∈ operationalSet PbarD PbarC sLo sHi etaD etaC delta s0 ∧
        ∀ t : Fin T, (q.2 t, q.1.1 t, q.1.2.1 t) ∈ singlePeriodEpigraph (ps t)} := rfl

@[simp, grind =]
lemma mem_epigraphFeasibleSet_iff {T : ℕ}
    {PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ} {ps : Fin T → ℝ}
    {q : ((Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)) × (Fin T → ℝ)} :
    q ∈ epigraphFeasibleSet PbarD PbarC sLo sHi etaD etaC delta s0 ps ↔
      q.1 ∈ operationalSet PbarD PbarC sLo sHi etaD etaC delta s0 ∧
      ∀ t : Fin T, (q.2 t, q.1.1 t, q.1.2.1 t) ∈ singlePeriodEpigraph (ps t) := Iff.rfl

/-- Any epigraph-feasible pair `(x, z)` has epigraph sum at least the tracking objective of `x`. -/
theorem trackingObj_le_sum_epigraph {T : ℕ}
    {PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ} {ps : Fin T → ℝ}
    {x : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)} {z : Fin T → ℝ}
    (hq : (x, z) ∈ epigraphFeasibleSet PbarD PbarC sLo sHi etaD etaC delta s0 ps) :
    trackingObj ps x.1 x.2.1 ≤ ∑ t : Fin T, z t :=
  Finset.sum_le_sum fun t _ ↦ (hq.2 t).2.2.1

/-- Lifting an operational schedule `x` with its periodwise tracking errors produces a feasible
point of `epigraphFeasibleSet`. -/
theorem mem_epigraphFeasibleSet_tracking {T : ℕ}
    {PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ} {ps : Fin T → ℝ}
    {x : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)}
    (hx : x ∈ operationalSet PbarD PbarC sLo sHi etaD etaC delta s0) :
    (x, fun t ↦ (x.1 t - x.2.1 t - ps t) ^ 2) ∈
      epigraphFeasibleSet PbarD PbarC sLo sHi etaD etaC delta s0 ps := by
  refine ⟨hx, fun t ↦ ?_⟩
  rw [mem_operationalSet_iff] at hx
  rcases hx t with ⟨h1, _, h3, _, _, _, _, _, h9⟩
  exact ⟨h1, h3, le_rfl, h9⟩

/-- Equality of infimal objective values between the set-point tracking problem and its epigraph
reformulation whenever `operationalSet` is nonempty. -/
theorem sInf_trackingObj_eq_sInf_epigraph {T : ℕ}
    {PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ} {ps : Fin T → ℝ}
    (hNe : (operationalSet (T := T) PbarD PbarC sLo sHi etaD etaC delta s0).Nonempty) :
    sInf ((fun x ↦ trackingObj ps x.1 x.2.1) ''
        operationalSet PbarD PbarC sLo sHi etaD etaC delta s0) =
      sInf ((fun q ↦ ∑ t : Fin T, q.2 t) ''
        epigraphFeasibleSet PbarD PbarC sLo sHi etaD etaC delta s0 ps) := by
  have hBddOp : BddBelow ((fun x ↦ trackingObj ps x.1 x.2.1) ''
      operationalSet PbarD PbarC sLo sHi etaD etaC delta s0) :=
    ⟨0, by rintro _ ⟨x, _, rfl⟩; exact trackingObj_nonneg ps x.1 x.2.1⟩
  have hBddEpi : BddBelow ((fun q ↦ ∑ t : Fin T, q.2 t) ''
      epigraphFeasibleSet PbarD PbarC sLo sHi etaD etaC delta s0 ps) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨x, z⟩, hq, rfl⟩
    exact (trackingObj_nonneg ps x.1 x.2.1).trans (trackingObj_le_sum_epigraph hq)
  rcases hNe with ⟨x₀, hx₀⟩
  have hNeEpi : ((fun q ↦ ∑ t : Fin T, q.2 t) ''
      epigraphFeasibleSet PbarD PbarC sLo sHi etaD etaC delta s0 ps).Nonempty :=
    ⟨_, ⟨x₀, fun t ↦ (x₀.1 t - x₀.2.1 t - ps t) ^ 2⟩,
      mem_epigraphFeasibleSet_tracking hx₀, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hNeEpi ?_
    rintro _ ⟨⟨x, z⟩, hq, rfl⟩
    exact (csInf_le hBddOp ⟨x, hq.1, rfl⟩).trans (trackingObj_le_sum_epigraph hq)
  · refine le_csInf ⟨_, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact csInf_le hBddEpi
      ⟨(x, fun t ↦ (x.1 t - x.2.1 t - ps t) ^ 2), mem_epigraphFeasibleSet_tracking hx, rfl⟩

/-- Minimizer equivalence between the set-point tracking problem and its epigraph reformulation:
a schedule `x` is feasible and minimizes `trackingObj` on `operationalSet` if and only if
`x ∈ operationalSet` and `(x, fun t ↦ (x.1 t - x.2.1 t - ps t) ^ 2)` minimizes `∑ t, z t` on
`epigraphFeasibleSet`. -/
theorem isMinOn_trackingObj_iff_epigraph {T : ℕ}
    {PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ} {ps : Fin T → ℝ}
    {x : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)} :
    (x ∈ operationalSet PbarD PbarC sLo sHi etaD etaC delta s0 ∧
      IsMinOn (fun y ↦ trackingObj ps y.1 y.2.1)
        (operationalSet PbarD PbarC sLo sHi etaD etaC delta s0) x) ↔
      (x ∈ operationalSet PbarD PbarC sLo sHi etaD etaC delta s0 ∧
        IsMinOn (fun q ↦ ∑ t : Fin T, q.2 t)
          (epigraphFeasibleSet PbarD PbarC sLo sHi etaD etaC delta s0 ps)
          (x, fun t ↦ (x.1 t - x.2.1 t - ps t) ^ 2)) := by
  constructor
  · rintro ⟨hx, hMin⟩
    refine ⟨hx, ?_⟩
    rintro ⟨y, z⟩ hq
    exact (hMin hq.1).trans (trackingObj_le_sum_epigraph hq)
  · rintro ⟨hx, hMin⟩
    refine ⟨hx, ?_⟩
    intro y hy
    exact hMin (mem_epigraphFeasibleSet_tracking hy)

/-- Shifting both discharging and charging schedules by any common vector `k : Fin T → ℝ`
leaves the tracking objective unchanged. -/
theorem trackingObj_simultaneous_shift {T : ℕ} (ps pd pc k : Fin T → ℝ) :
    trackingObj ps (pd + k) (pc + k) = trackingObj ps pd pc := by
  simp only [trackingObj_apply, Pi.add_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

end TrackingAndEpigraph

/-! ### 4. Non-vacuity and strict relaxation witnesses -/

section Witnesses

/-- Concrete `T = 2` operational schedule with active charging at `t = 0` and active discharging
at `t = 1`. -/
theorem operationalSet_witness_mem :
    (![(0 : ℝ), 1 / 2], ![5 / 4, 0], ![3, 2]) ∈
      operationalSet (T := 2) 2 3 1 5 (1 / 2) (4 / 5) 1 2 := by
  rw [mem_operationalSet_iff]
  intro t
  fin_cases t <;> norm_num

/-- Concrete `T = 2` schedule in `naturalRelaxationSet` exhibiting simultaneous charging and
discharging at `t = 0` (`pd 0 = 5 / 6 > 0`, `pc 0 = 25 / 12 > 0`) with identical tracking error
to the complementarity-feasible schedule `operationalSet_witness_mem` for every signal `ps`. -/
theorem naturalRelaxationSet_witness_mem (ps : Fin 2 → ℝ) :
    (![(5 / 6 : ℝ), 1 / 2], ![25 / 12, 0], ![2, 1]) ∈
      naturalRelaxationSet (T := 2) 2 3 1 5 (1 / 2) (4 / 5) 1 2 ∧
      (![(5 / 6 : ℝ), 1 / 2], ![25 / 12, 0], ![2, 1]) ∉
        operationalSet (T := 2) 2 3 1 5 (1 / 2) (4 / 5) 1 2 ∧
      trackingObj ps ![5 / 6, 1 / 2] ![25 / 12, 0] =
        trackingObj ps ![0, 1 / 2] ![5 / 4, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_naturalRelaxationSet_iff]
    intro t
    fin_cases t <;> norm_num
  · intro hMem
    rw [mem_operationalSet_iff] at hMem
    have h0 := (hMem 0).2.2.2.2.2.2.2.2
    norm_num at h0
  · have hpd : ![5 / 6, 1 / 2] = ![(0 : ℝ), 1 / 2] + ![5 / 6, 0] := by
      ext t; fin_cases t <;> norm_num
    have hpc : ![25 / 12, 0] = ![(5 / 4 : ℝ), 0] + ![5 / 6, 0] := by
      ext t; fin_cases t <;> norm_num
    rw [hpd, hpc, trackingObj_simultaneous_shift]

/-- The natural relaxation strictly contains the operational set on the `T = 2` benchmark
parameters. -/
theorem operationalSet_ssubset_naturalRelaxationSet_witness :
    operationalSet (T := 2) 2 3 1 5 (1 / 2) (4 / 5) 1 2 ⊂
      naturalRelaxationSet (T := 2) 2 3 1 5 (1 / 2) (4 / 5) 1 2 := by
  refine ⟨operationalSet_subset_naturalRelaxationSet _ _ _ _ _ _ _ _, fun hSub ↦ ?_⟩
  have hw := naturalRelaxationSet_witness_mem (fun _ ↦ 0)
  exact hw.2.1 (hSub hw.1)

end Witnesses

end Optimization.SetPointTracking
