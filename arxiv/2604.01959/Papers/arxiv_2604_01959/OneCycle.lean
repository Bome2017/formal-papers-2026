module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev and Anton V.
   Proskurnikov, "Output Corridor Impulsive Control of First-order Continuous System with
   Non-local Attractivity Analysis", arXiv:2604.01959v1 (2026-04-02),
   https://arxiv.org/abs/2604.01959v1. Copyright (c) 2026 Alexander Medvedev and Anton V.
   Proskurnikov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01959.Defs

/-!
# Ultimate Bounds, Steady-State Corridor Equivalence, and Corridor-Spanning 1-Cycles

Asymptotic bounds, discrete-to-continuous steady-state corridor equivalence, return-map fixed
points, periodic $1$-cycle trajectories, and unique parameter synthesis for corridor-spanning
$1$-cycles of the scalar impulsive feedback system $\dot{x}(t) = a x(t)$ ($a < 0$).

## Main declarations

* `ImpulsiveCorridor.isBoundedUnder_le_preStateSeq`,
  `ImpulsiveCorridor.isBoundedUnder_ge_preStateSeq`,
  `ImpulsiveCorridor.isBoundedUnder_le_postStateSeq`,
  `ImpulsiveCorridor.isBoundedUnder_ge_postStateSeq`,
  `ImpulsiveCorridor.isBoundedUnder_le_closedLoopSol`,
  `ImpulsiveCorridor.isBoundedUnder_ge_closedLoopSol` (and `IsCoboundedUnder` counterparts):
  explicit filter boundedness guards ensuring `Filter.liminf` and `Filter.limsup` never take
  totalized junk values.
* `ImpulsiveCorridor.le_liminf_preStateSeq`, `ImpulsiveCorridor.limsup_preStateSeq_le`,
  `ImpulsiveCorridor.limsup_postStateSeq_le`: discrete ultimate bounds on pre- and post-impulse
  state sequences under global modulation bounds $\Phi(x) \in [\Phi_1, \Phi_2]$ and
  $F(x) \in [F_1, F_2]$.
* `ImpulsiveCorridor.liminf_closedLoopSol_eq_liminf_preStateSeq`,
  `ImpulsiveCorridor.limsup_closedLoopSol_eq_limsup_postStateSeq`,
  `ImpulsiveCorridor.liminf_preStateSeq_le_limsup_postStateSeq`: discrete-to-continuous steady-state
  bridge connecting `closedLoopSol` to `preStateSeq` and `postStateSeq`.
* `ImpulsiveCorridor.le_liminf_closedLoopSol`, `ImpulsiveCorridor.limsup_closedLoopSol_le`,
  `ImpulsiveCorridor.ultimate_bounds_closedLoopSol`,
  `ImpulsiveCorridor.IsImpulsiveFeedbackSolution.ultimate_bounds`: ultimate lower and upper bounds
  on continuous-time closed-loop trajectories.
* `ImpulsiveCorridor.SatisfiesSteadyStateCorridor`,
  `ImpulsiveCorridor.satisfiesSteadyStateCorridor_closedLoopSol_iff`,
  `ImpulsiveCorridor.corridor_bounds_of_tight_steadyState`,
  `ImpulsiveCorridor.printed_corridor_lower_bound_neg`,
  `ImpulsiveCorridor.not_printed_corridor_upper_bound`: steady-state output corridor predicate,
  equivalence with sampled pre- and post-impulse limits, repaired tight-corridor compatibility
  bounds, and refutation of the sign-swapped printed display.
* `ImpulsiveCorridor.exists_pos_fixedPt_returnMap`, `ImpulsiveCorridor.oneCycleFixedPt`,
  `ImpulsiveCorridor.closedLoopSol_periodic_of_fixedPt`,
  `ImpulsiveCorridor.isLeast_period_closedLoopSol_of_fixedPt`: existence of positive return-map
  fixed points and periodic $1$-cycle trajectories with least period $\Phi(x_*)$.
* `ImpulsiveCorridor.sInf_closedLoopSol_Ioo_of_fixedPt`,
  `ImpulsiveCorridor.sSup_closedLoopSol_Ioo_of_fixedPt`,
  `ImpulsiveCorridor.sInf_closedLoopSol_Ico_of_fixedPt`,
  `ImpulsiveCorridor.sSup_closedLoopSol_Ico_of_fixedPt`: sharp per-period infimum and supremum of a
  $1$-cycle trajectory together with nonemptiness and boundedness guards.
* `ImpulsiveCorridor.IsCorridorSpanning`, `ImpulsiveCorridor.corridorPeriod`,
  `ImpulsiveCorridor.corridorWeight`, `ImpulsiveCorridor.isCorridorSpanning_iff_eq`,
  `ImpulsiveCorridor.existsUnique_isCorridorSpanning`: corridor-spanning $1$-cycle equations and
  their unique closed-form solution $(T, \lambda)$.

## Source correspondence

* `root.tex`, Section III (lines 163–248):
  - Proposition 1 (`\label{prop.bound}`, `\eqref{eq:upper-old}`, `\eqref{eq:lower-old}`,
    lines 174–179): `le_liminf_closedLoopSol`, `limsup_closedLoopSol_le`,
    `ultimate_bounds_closedLoopSol`, `IsImpulsiveFeedbackSolution.ultimate_bounds`.
  - Corridor compatibility inequality (line 184): `corridor_bounds_of_tight_steadyState`,
    `printed_corridor_lower_bound_neg`, `not_printed_corridor_upper_bound`,
    `exists_closedLoopSol_tight_corridor_not_printed_bound`.
  - Sampled steady-state corridor equivalence `\eqref{eq:corridor-t_n}` (lines 188–191):
    `SatisfiesSteadyStateCorridor`, `satisfiesSteadyStateCorridor_closedLoopSol_iff`,
    `liminf_closedLoopSol_eq_liminf_preStateSeq`, `limsup_closedLoopSol_eq_limsup_postStateSeq`,
    `liminf_preStateSeq_le_limsup_postStateSeq`.
  - Return-map fixed point `\eqref{eq:fp}` and explicit formula `\eqref{eq:fp_an}` (lines 208–221):
    `exists_pos_fixedPt_returnMap`, `oneCycleFixedPt`, `fixedPt_returnMap_iff_eq_oneCycleFixedPt`,
    `returnMap_oneCycleFixedPt_eq`, `closedLoopSol_periodic_of_fixedPt`,
    `isLeast_period_closedLoopSol_of_fixedPt`.
  - Proposition 2 (`\label{prop:tight-1cycle}`, lines 227–236):
    `sInf_closedLoopSol_Ioo_of_fixedPt`, `sSup_closedLoopSol_Ioo_of_fixedPt`,
    `sInf_closedLoopSol_Ico_of_fixedPt`, `sSup_closedLoopSol_Ico_of_fixedPt`.
  - Corridor-spanning $1$-cycle parameters `\eqref{eq:key-equation}` (lines 238–247):
    `IsCorridorSpanning`, `corridorPeriod`, `corridorWeight`, `isCorridorSpanning_iff_eq`,
    `existsUnique_isCorridorSpanning`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2604_01959.ImpulsiveCorridor

/-! ### 1. Guarded filter boundedness and discrete ultimate bounds -/

/-- Algebraic identity equating the two forms of the lower ultimate pre-impulse bound:
$\frac{F_1}{\mathrm{e}^{-a \Phi_2} - 1} =
\frac{F_1 \mathrm{e}^{a \Phi_2}}{1 - \mathrm{e}^{a \Phi_2}}$. -/
private lemma lowerBound_eq_exp_div {a Φ₂ F₁ : ℝ} (ha : a < 0) (hΦ₂ : 0 < Φ₂) :
    F₁ / (Real.exp (-a * Φ₂) - 1) =
      F₁ * Real.exp (a * Φ₂) / (1 - Real.exp (a * Φ₂)) := by
  have hneg : a * Φ₂ < 0 := mul_neg_of_neg_of_pos ha hΦ₂
  have hpos : 0 < -a * Φ₂ := by linarith
  have hden1 : Real.exp (-a * Φ₂) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hpos).ne'
  have hden2 : 1 - Real.exp (a * Φ₂) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr hneg).ne'
  have hmul : Real.exp (-a * Φ₂) * Real.exp (a * Φ₂) = 1 := by
    rw [← Real.exp_add]
    have hz : -a * Φ₂ + a * Φ₂ = 0 := by ring
    rw [hz, Real.exp_zero]
  rw [div_eq_div_iff hden1 hden2]
  calc
    F₁ * (1 - Real.exp (a * Φ₂)) = F₁ * (Real.exp (-a * Φ₂) * Real.exp (a * Φ₂) -
        Real.exp (a * Φ₂)) := by rw [hmul]
    _ = F₁ * Real.exp (a * Φ₂) * (Real.exp (-a * Φ₂) - 1) := by ring

/-- Pointwise geometric comparison bounds for `preStateSeq` under global modulation bounds
$\Phi(x) \in [\Phi_1, \Phi_2]$ and $F(x) \in [F_1, F_2]$ on $[0, \infty)$. -/
private lemma preStateSeq_geometric_sandwich {a Φ₁ Φ₂ F₁ F₂ x₀ : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ x ∈ Set.Icc Φ₁ Φ₂)
    (hF₁ : 0 < F₁) (hF : ∀ x ≥ 0, F x ∈ Set.Icc F₁ F₂) (hx₀ : 0 ≤ x₀) :
    let lo := F₁ * Real.exp (a * Φ₂) / (1 - Real.exp (a * Φ₂))
    let hi := F₂ * Real.exp (a * Φ₁) / (1 - Real.exp (a * Φ₁))
    ∀ n : ℕ,
      lo + Real.exp (a * Φ₂) ^ n * (x₀ - lo) ≤ preStateSeq a Φ F x₀ n ∧
        preStateSeq a Φ F x₀ n ≤ hi + Real.exp (a * Φ₁) ^ n * (x₀ - hi) := by
  intro lo hi
  have hΦ₀ := hΦ 0 le_rfl
  have hΦ₂ : 0 < Φ₂ := lt_of_lt_of_le hΦ₁ (hΦ₀.1.trans hΦ₀.2)
  have hFpos : ∀ x ≥ 0, 0 < F x := fun x hx ↦ lt_of_lt_of_le hF₁ (hF x hx).1
  have hr₁_lt : Real.exp (a * Φ₁) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hΦ₁)
  have hr₂_lt : Real.exp (a * Φ₂) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hΦ₂)
  have h1r₁ : 0 < 1 - Real.exp (a * Φ₁) := sub_pos.mpr hr₁_lt
  have h1r₂ : 0 < 1 - Real.exp (a * Φ₂) := sub_pos.mpr hr₂_lt
  have hlo_eq : Real.exp (a * Φ₂) * (lo + F₁) = lo := by
    dsimp only [lo]
    field_simp [h1r₂.ne']
    ring
  have hhi_eq : Real.exp (a * Φ₁) * (hi + F₂) = hi := by
    dsimp only [hi]
    field_simp [h1r₁.ne']
    ring
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    set xn := preStateSeq a Φ F x₀ n
    have hxn_nonneg : 0 ≤ xn := preStateSeq_nonneg hFpos hx₀ n
    have hΦn := hΦ xn hxn_nonneg
    have hFn := hF xn hxn_nonneg
    have hsum_pos : 0 < xn + F xn := add_pos_of_nonneg_of_pos hxn_nonneg (hFpos xn hxn_nonneg)
    have hexp_lo : Real.exp (a * Φ₂) ≤ Real.exp (a * Φ xn) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hΦn.2 ha.le)
    have hexp_hi : Real.exp (a * Φ xn) ≤ Real.exp (a * Φ₁) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hΦn.1 ha.le)
    rw [preStateSeq_succ, returnMap_def]
    refine ⟨?_, ?_⟩
    · have hstep1 : Real.exp (a * Φ₂) * (xn + F₁) ≤ Real.exp (a * Φ xn) * (xn + F xn) := by
        calc
          Real.exp (a * Φ₂) * (xn + F₁) ≤ Real.exp (a * Φ₂) * (xn + F xn) :=
            mul_le_mul_of_nonneg_left (by linarith [hFn.1]) (Real.exp_pos _).le
          _ ≤ Real.exp (a * Φ xn) * (xn + F xn) :=
            mul_le_mul_of_nonneg_right hexp_lo hsum_pos.le
      have hstep2 : lo + Real.exp (a * Φ₂) ^ (n + 1) * (x₀ - lo) ≤
          Real.exp (a * Φ₂) * (xn + F₁) := by
        have hmul := mul_le_mul_of_nonneg_left ih.1 (Real.exp_pos (a * Φ₂)).le
        calc
          lo + Real.exp (a * Φ₂) ^ (n + 1) * (x₀ - lo) =
              Real.exp (a * Φ₂) * (lo + F₁) +
                Real.exp (a * Φ₂) * (Real.exp (a * Φ₂) ^ n * (x₀ - lo)) := by
            rw [hlo_eq, pow_succ']
            ring
          _ = Real.exp (a * Φ₂) * (lo + Real.exp (a * Φ₂) ^ n * (x₀ - lo)) +
              Real.exp (a * Φ₂) * F₁ := by ring
          _ ≤ Real.exp (a * Φ₂) * xn + Real.exp (a * Φ₂) * F₁ := by linarith
          _ = Real.exp (a * Φ₂) * (xn + F₁) := by ring
      exact hstep2.trans hstep1
    · have hstep1 : Real.exp (a * Φ xn) * (xn + F xn) ≤ Real.exp (a * Φ₁) * (xn + F₂) := by
        calc
          Real.exp (a * Φ xn) * (xn + F xn) ≤ Real.exp (a * Φ₁) * (xn + F xn) :=
            mul_le_mul_of_nonneg_right hexp_hi hsum_pos.le
          _ ≤ Real.exp (a * Φ₁) * (xn + F₂) :=
            mul_le_mul_of_nonneg_left (by linarith [hFn.2]) (Real.exp_pos _).le
      have hstep2 : Real.exp (a * Φ₁) * (xn + F₂) ≤
          hi + Real.exp (a * Φ₁) ^ (n + 1) * (x₀ - hi) := by
        have hmul := mul_le_mul_of_nonneg_left ih.2 (Real.exp_pos (a * Φ₁)).le
        calc
          Real.exp (a * Φ₁) * (xn + F₂) = Real.exp (a * Φ₁) * xn + Real.exp (a * Φ₁) * F₂ := by ring
          _ ≤ Real.exp (a * Φ₁) * (hi + Real.exp (a * Φ₁) ^ n * (x₀ - hi)) +
              Real.exp (a * Φ₁) * F₂ := by linarith
          _ = Real.exp (a * Φ₁) * (hi + F₂) +
              Real.exp (a * Φ₁) * (Real.exp (a * Φ₁) ^ n * (x₀ - hi)) := by ring
          _ = hi + Real.exp (a * Φ₁) ^ (n + 1) * (x₀ - hi) := by
            rw [hhi_eq, pow_succ']
            ring
      exact hstep1.trans hstep2

/-- Uniform upper bound on `preStateSeq` when $\Phi(x) \ge \Phi_1 > 0$ and $0 < F(x) \le F_2$ on
$[0, \infty)$. -/
private lemma preStateSeq_le_max {a Φ₁ F₂ x₀ : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x)
    (hFpos : ∀ x ≥ 0, 0 < F x) (hFhi : ∀ x ≥ 0, F x ≤ F₂) (hx₀ : 0 ≤ x₀) :
    ∀ n : ℕ, preStateSeq a Φ F x₀ n ≤
      max x₀ (F₂ * Real.exp (a * Φ₁) / (1 - Real.exp (a * Φ₁))) := by
  set hi := F₂ * Real.exp (a * Φ₁) / (1 - Real.exp (a * Φ₁))
  have hr₁_lt : Real.exp (a * Φ₁) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hΦ₁)
  have h1r₁ : 0 < 1 - Real.exp (a * Φ₁) := sub_pos.mpr hr₁_lt
  have hhi_eq : Real.exp (a * Φ₁) * (hi + F₂) = hi := by
    dsimp only [hi]
    field_simp [h1r₁.ne']
    ring
  intro n
  induction n with
  | zero =>
    rw [preStateSeq_zero]
    exact le_max_left x₀ hi
  | succ n ih =>
    set xn := preStateSeq a Φ F x₀ n
    have hxn_nonneg : 0 ≤ xn := preStateSeq_nonneg hFpos hx₀ n
    have hsum_pos : 0 < xn + F xn := add_pos_of_nonneg_of_pos hxn_nonneg (hFpos xn hxn_nonneg)
    have hexp_hi : Real.exp (a * Φ xn) ≤ Real.exp (a * Φ₁) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hΦ xn hxn_nonneg) ha.le)
    rw [preStateSeq_succ, returnMap_def]
    have hstep : Real.exp (a * Φ xn) * (xn + F xn) ≤ Real.exp (a * Φ₁) * (max x₀ hi + F₂) := by
      calc
        Real.exp (a * Φ xn) * (xn + F xn) ≤ Real.exp (a * Φ₁) * (xn + F xn) :=
          mul_le_mul_of_nonneg_right hexp_hi hsum_pos.le
        _ ≤ Real.exp (a * Φ₁) * (max x₀ hi + F₂) :=
          mul_le_mul_of_nonneg_left (by linarith [hFhi xn hxn_nonneg]) (Real.exp_pos _).le
    refine hstep.trans ?_
    rcases le_total x₀ hi with hle | hge
    · rw [max_eq_right hle, hhi_eq]
    · rw [max_eq_left hge]
      have hhi_le : Real.exp (a * Φ₁) * (hi + F₂) ≤ x₀ := hhi_eq.trans_le hge
      have hmul : Real.exp (a * Φ₁) * (x₀ - hi) ≤ 1 * (x₀ - hi) :=
        mul_le_mul_of_nonneg_right hr₁_lt.le (sub_nonneg.mpr hge)
      linarith

/-- Under positive impulse amplitudes on $[0, \infty)$ and $x_0 \ge 0$, `preStateSeq` is bounded
below along `atTop`. -/
theorem isBoundedUnder_ge_preStateSeq {a : ℝ} {Φ F : ℝ → ℝ} {x₀ : ℝ}
    (hF : ∀ x ≥ 0, 0 < F x) (hx₀ : 0 ≤ x₀) :
    IsBoundedUnder (· ≥ ·) atTop (preStateSeq a Φ F x₀) :=
  isBoundedUnder_of ⟨0, preStateSeq_nonneg hF hx₀⟩

/-- Under positive impulse amplitudes on $[0, \infty)$ and $x_0 \ge 0$, `preStateSeq` is cobounded
under `(· ≤ ·)` along `atTop`. -/
theorem isCoboundedUnder_le_preStateSeq {a : ℝ} {Φ F : ℝ → ℝ} {x₀ : ℝ}
    (hF : ∀ x ≥ 0, 0 < F x) (hx₀ : 0 ≤ x₀) :
    IsCoboundedUnder (· ≤ ·) atTop (preStateSeq a Φ F x₀) :=
  (isBoundedUnder_ge_preStateSeq hF hx₀).isCobounded_le

/-- Under $a < 0$, $\Phi(x) \ge \Phi_1 > 0$, $0 < F(x) \le F_2$ on $[0, \infty)$, and $x_0 \ge 0$,
`preStateSeq` is bounded above along `atTop`. -/
theorem isBoundedUnder_le_preStateSeq {a Φ₁ F₂ : ℝ} {Φ F : ℝ → ℝ} {x₀ : ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x)
    (hFpos : ∀ x ≥ 0, 0 < F x) (hFhi : ∀ x ≥ 0, F x ≤ F₂) (hx₀ : 0 ≤ x₀) :
    IsBoundedUnder (· ≤ ·) atTop (preStateSeq a Φ F x₀) :=
  isBoundedUnder_of ⟨max x₀ (F₂ * Real.exp (a * Φ₁) / (1 - Real.exp (a * Φ₁))),
    preStateSeq_le_max ha hΦ₁ hΦ hFpos hFhi hx₀⟩

/-- Under $a < 0$, $\Phi(x) \ge \Phi_1 > 0$, $0 < F(x) \le F_2$ on $[0, \infty)$, and $x_0 \ge 0$,
`preStateSeq` is cobounded under `(· ≥ ·)` along `atTop`. -/
theorem isCoboundedUnder_ge_preStateSeq {a Φ₁ F₂ : ℝ} {Φ F : ℝ → ℝ} {x₀ : ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x)
    (hFpos : ∀ x ≥ 0, 0 < F x) (hFhi : ∀ x ≥ 0, F x ≤ F₂) (hx₀ : 0 ≤ x₀) :
    IsCoboundedUnder (· ≥ ·) atTop (preStateSeq a Φ F x₀) :=
  (isBoundedUnder_le_preStateSeq ha hΦ₁ hΦ hFpos hFhi hx₀).isCobounded_ge

/-- Under positive impulse amplitudes on $[0, \infty)$ and $x_0 \ge 0$, `postStateSeq` is bounded
below along `atTop`. -/
theorem isBoundedUnder_ge_postStateSeq {a : ℝ} {Φ F : ℝ → ℝ} {x₀ : ℝ}
    (hF : ∀ x ≥ 0, 0 < F x) (hx₀ : 0 ≤ x₀) :
    IsBoundedUnder (· ≥ ·) atTop (postStateSeq a Φ F x₀) :=
  isBoundedUnder_of ⟨0, fun n ↦ (postStateSeq_pos hF hx₀ n).le⟩

/-- Under positive impulse amplitudes on $[0, \infty)$ and $x_0 \ge 0$, `postStateSeq` is cobounded
under `(· ≤ ·)` along `atTop`. -/
theorem isCoboundedUnder_le_postStateSeq {a : ℝ} {Φ F : ℝ → ℝ} {x₀ : ℝ}
    (hF : ∀ x ≥ 0, 0 < F x) (hx₀ : 0 ≤ x₀) :
    IsCoboundedUnder (· ≤ ·) atTop (postStateSeq a Φ F x₀) :=
  (isBoundedUnder_ge_postStateSeq hF hx₀).isCobounded_le

/-- Under $a < 0$, $\Phi(x) \ge \Phi_1 > 0$, $0 < F(x) \le F_2$ on $[0, \infty)$, and $x_0 \ge 0$,
`postStateSeq` is bounded above along `atTop`. -/
theorem isBoundedUnder_le_postStateSeq {a Φ₁ F₂ : ℝ} {Φ F : ℝ → ℝ} {x₀ : ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x)
    (hFpos : ∀ x ≥ 0, 0 < F x) (hFhi : ∀ x ≥ 0, F x ≤ F₂) (hx₀ : 0 ≤ x₀) :
    IsBoundedUnder (· ≤ ·) atTop (postStateSeq a Φ F x₀) := by
  refine isBoundedUnder_of
    ⟨max x₀ (F₂ * Real.exp (a * Φ₁) / (1 - Real.exp (a * Φ₁))) + F₂, fun n ↦ ?_⟩
  rw [postStateSeq_def]
  have hxn := preStateSeq_le_max ha hΦ₁ hΦ hFpos hFhi hx₀ n
  have hFn := hFhi (preStateSeq a Φ F x₀ n) (preStateSeq_nonneg hFpos hx₀ n)
  linarith

/-- Under $a < 0$, $\Phi(x) \ge \Phi_1 > 0$, $0 < F(x) \le F_2$ on $[0, \infty)$, and $x_0 \ge 0$,
`postStateSeq` is cobounded under `(· ≥ ·)` along `atTop`. -/
theorem isCoboundedUnder_ge_postStateSeq {a Φ₁ F₂ : ℝ} {Φ F : ℝ → ℝ} {x₀ : ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x)
    (hFpos : ∀ x ≥ 0, 0 < F x) (hFhi : ∀ x ≥ 0, F x ≤ F₂) (hx₀ : 0 ≤ x₀) :
    IsCoboundedUnder (· ≥ ·) atTop (postStateSeq a Φ F x₀) :=
  (isBoundedUnder_le_postStateSeq ha hΦ₁ hΦ hFpos hFhi hx₀).isCobounded_ge

/-- Under $\Phi(x) \ge \Phi_1 > 0$, $F(x) > 0$ on $[0, \infty)$, and $x_{\mathrm{init}} > 0$,
`closedLoopSol` is bounded below along `atTop`. -/
theorem isBoundedUnder_ge_closedLoopSol {a Φ₁ : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x) (hF : ∀ x ≥ 0, 0 < F x) (hx : 0 < x_init) :
    IsBoundedUnder (· ≥ ·) atTop (closedLoopSol a Φ F x_init t₀) :=
  isBoundedUnder_of ⟨0, fun t ↦ (closedLoopSol_pos hΦ₁ hΦ hF hx t).le⟩

/-- Under $\Phi(x) \ge \Phi_1 > 0$, $F(x) > 0$ on $[0, \infty)$, and $x_{\mathrm{init}} > 0$,
`closedLoopSol` is cobounded under `(· ≤ ·)` along `atTop`. -/
theorem isCoboundedUnder_le_closedLoopSol {a Φ₁ : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x) (hF : ∀ x ≥ 0, 0 < F x) (hx : 0 < x_init) :
    IsCoboundedUnder (· ≤ ·) atTop (closedLoopSol a Φ F x_init t₀) :=
  (isBoundedUnder_ge_closedLoopSol hΦ₁ hΦ hF hx).isCobounded_le

/-- Under $a < 0$, $\Phi(x) \ge \Phi_1 > 0$, $0 < F(x) \le F_2$ on $[0, \infty)$, and
$x_{\mathrm{init}} > 0$, `closedLoopSol` is bounded above along `atTop`. -/
theorem isBoundedUnder_le_closedLoopSol {a Φ₁ F₂ : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x)
    (hFpos : ∀ x ≥ 0, 0 < F x) (hFhi : ∀ x ≥ 0, F x ≤ F₂) (hx : 0 < x_init) :
    IsBoundedUnder (· ≤ ·) atTop (closedLoopSol a Φ F x_init t₀) := by
  set x₀ := initialPreState a x_init t₀
  have hx₀ : 0 ≤ x₀ := (initialPreState_pos hx t₀).le
  have hΦpos : ∀ x ≥ 0, 0 < Φ x := fun x hx' ↦ lt_of_lt_of_le hΦ₁ (hΦ x hx')
  rw [IsBoundedUnder, IsBounded]
  refine ⟨max x₀ (F₂ * Real.exp (a * Φ₁) / (1 - Real.exp (a * Φ₁))) + F₂, ?_⟩
  rw [eventually_map]
  filter_upwards [eventually_ge_atTop t₀] with t ht
  obtain ⟨n, hn, -⟩ := existsUnique_mem_Ico_firingTime (a := a) (t₀ := t₀) hΦ₁ hΦ hFpos hx₀ ht
  have hle := closedLoopSol_le_postStateSeq_of_mem_Ico ha hx hΦpos hFpos hn
  rw [postStateSeq_def] at hle
  have hxn := preStateSeq_le_max ha hΦ₁ hΦ hFpos hFhi hx₀ n
  have hFn := hFhi (preStateSeq a Φ F x₀ n) (preStateSeq_nonneg hFpos hx₀ n)
  linarith

/-- Under $a < 0$, $\Phi(x) \ge \Phi_1 > 0$, $0 < F(x) \le F_2$ on $[0, \infty)$, and
$x_{\mathrm{init}} > 0$, `closedLoopSol` is cobounded under `(· ≥ ·)` along `atTop`. -/
theorem isCoboundedUnder_ge_closedLoopSol {a Φ₁ F₂ : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x)
    (hFpos : ∀ x ≥ 0, 0 < F x) (hFhi : ∀ x ≥ 0, F x ≤ F₂) (hx : 0 < x_init) :
    IsCoboundedUnder (· ≥ ·) atTop (closedLoopSol a Φ F x_init t₀) :=
  (isBoundedUnder_le_closedLoopSol ha hΦ₁ hΦ hFpos hFhi hx).isCobounded_ge

/-- Discrete ultimate lower bound
$\frac{F_1}{\mathrm{e}^{-a \Phi_2} - 1} \le \liminf_{n \to \infty} x_n$ for `preStateSeq`. -/
theorem le_liminf_preStateSeq {a Φ₁ Φ₂ F₁ F₂ x₀ : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ x ∈ Set.Icc Φ₁ Φ₂)
    (hF₁ : 0 < F₁) (hF : ∀ x ≥ 0, F x ∈ Set.Icc F₁ F₂) (hx₀ : 0 ≤ x₀) :
    F₁ / (Real.exp (-a * Φ₂) - 1) ≤ Filter.liminf (preStateSeq a Φ F x₀) atTop := by
  have hΦ₀ := hΦ 0 le_rfl
  have hΦ₂ : 0 < Φ₂ := lt_of_lt_of_le hΦ₁ (hΦ₀.1.trans hΦ₀.2)
  have hFpos : ∀ x ≥ 0, 0 < F x := fun x hx ↦ lt_of_lt_of_le hF₁ (hF x hx).1
  rw [lowerBound_eq_exp_div ha hΦ₂]
  set lo := F₁ * Real.exp (a * Φ₂) / (1 - Real.exp (a * Φ₂))
  let u : ℕ → ℝ := fun n ↦ lo + Real.exp (a * Φ₂) ^ n * (x₀ - lo)
  have hr₂_lt : Real.exp (a * Φ₂) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hΦ₂)
  have htend : Tendsto u atTop (𝓝 lo) := by
    have hpow : Tendsto (fun n : ℕ ↦ Real.exp (a * Φ₂) ^ n * (x₀ - lo)) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hr₂_lt).mul_const (x₀ - lo)
    simpa only [add_zero] using tendsto_const_nhds.add hpow
  rw [← htend.liminf_eq]
  exact liminf_le_liminf
    (Filter.Eventually.of_forall fun n ↦
      (preStateSeq_geometric_sandwich ha hΦ₁ hΦ hF₁ hF hx₀ n).1)
    htend.isBoundedUnder_ge
    (isCoboundedUnder_ge_preStateSeq ha hΦ₁ (fun x hx ↦ (hΦ x hx).1)
      hFpos (fun x hx ↦ (hF x hx).2) hx₀)

/-- Discrete ultimate upper bound
$\limsup_{n \to \infty} x_n \le \frac{F_2 \mathrm{e}^{a \Phi_1}}{1 - \mathrm{e}^{a \Phi_1}}$ for
`preStateSeq`. -/
theorem limsup_preStateSeq_le {a Φ₁ Φ₂ F₁ F₂ x₀ : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ x ∈ Set.Icc Φ₁ Φ₂)
    (hF₁ : 0 < F₁) (hF : ∀ x ≥ 0, F x ∈ Set.Icc F₁ F₂) (hx₀ : 0 ≤ x₀) :
    Filter.limsup (preStateSeq a Φ F x₀) atTop ≤
      F₂ * Real.exp (a * Φ₁) / (1 - Real.exp (a * Φ₁)) := by
  have hFpos : ∀ x ≥ 0, 0 < F x := fun x hx ↦ lt_of_lt_of_le hF₁ (hF x hx).1
  set hi := F₂ * Real.exp (a * Φ₁) / (1 - Real.exp (a * Φ₁))
  let v : ℕ → ℝ := fun n ↦ hi + Real.exp (a * Φ₁) ^ n * (x₀ - hi)
  have hr₁_lt : Real.exp (a * Φ₁) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hΦ₁)
  have htend : Tendsto v atTop (𝓝 hi) := by
    have hpow : Tendsto (fun n : ℕ ↦ Real.exp (a * Φ₁) ^ n * (x₀ - hi)) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hr₁_lt).mul_const (x₀ - hi)
    simpa only [add_zero] using tendsto_const_nhds.add hpow
  rw [← htend.limsup_eq]
  exact limsup_le_limsup
    (Filter.Eventually.of_forall fun n ↦
      (preStateSeq_geometric_sandwich ha hΦ₁ hΦ hF₁ hF hx₀ n).2)
    (isCoboundedUnder_le_preStateSeq hFpos hx₀)
    htend.isBoundedUnder_le

/-- Discrete ultimate upper bound
$\limsup_{n \to \infty} x(t_n^+) \le \frac{F_2}{1 - \mathrm{e}^{a \Phi_1}}$ for `postStateSeq`. -/
theorem limsup_postStateSeq_le {a Φ₁ Φ₂ F₁ F₂ x₀ : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ x ∈ Set.Icc Φ₁ Φ₂)
    (hF₁ : 0 < F₁) (hF : ∀ x ≥ 0, F x ∈ Set.Icc F₁ F₂) (hx₀ : 0 ≤ x₀) :
    Filter.limsup (postStateSeq a Φ F x₀) atTop ≤
      F₂ / (1 - Real.exp (a * Φ₁)) := by
  have hFpos : ∀ x ≥ 0, 0 < F x := fun x hx ↦ lt_of_lt_of_le hF₁ (hF x hx).1
  set hi := F₂ * Real.exp (a * Φ₁) / (1 - Real.exp (a * Φ₁))
  have hr₁_lt : Real.exp (a * Φ₁) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hΦ₁)
  have h1r₁ : 0 < 1 - Real.exp (a * Φ₁) := sub_pos.mpr hr₁_lt
  have hhi_add : hi + F₂ = F₂ / (1 - Real.exp (a * Φ₁)) := by
    dsimp only [hi]
    field_simp [h1r₁.ne']
    ring
  let w : ℕ → ℝ := fun n ↦ hi + Real.exp (a * Φ₁) ^ n * (x₀ - hi) + F₂
  have htend : Tendsto w atTop (𝓝 (F₂ / (1 - Real.exp (a * Φ₁)))) := by
    rw [← hhi_add]
    have hpow : Tendsto (fun n : ℕ ↦ Real.exp (a * Φ₁) ^ n * (x₀ - hi)) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hr₁_lt).mul_const (x₀ - hi)
    have h1 : Tendsto (fun n : ℕ ↦ hi + Real.exp (a * Φ₁) ^ n * (x₀ - hi)) atTop (𝓝 hi) := by
      simpa only [add_zero] using tendsto_const_nhds.add hpow
    exact h1.add tendsto_const_nhds
  rw [← htend.limsup_eq]
  refine limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ ?_)
    (isCoboundedUnder_le_postStateSeq hFpos hx₀) htend.isBoundedUnder_le
  rw [postStateSeq_def]
  have hxn := (preStateSeq_geometric_sandwich ha hΦ₁ hΦ hF₁ hF hx₀ n).2
  have hFn := (hF (preStateSeq a Φ F x₀ n) (preStateSeq_nonneg hFpos hx₀ n)).2
  dsimp only [w]
  linarith

/-! ### 2. Discrete-to-continuous `liminf` / `limsup` bridge and Proposition 1 -/

/-- Helper partitioning $t \ge t_N$ into a firing interval $[t_n, t_{n+1})$ with $N \le n$. -/
private lemma exists_mem_Ico_firingTime_of_ge {a Φ₁ t₀ x₀ t : ℝ} {Φ F : ℝ → ℝ} {N : ℕ}
    (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hx₀ : 0 ≤ x₀) (ht : firingTime a Φ F t₀ x₀ N ≤ t) :
    ∃ n : ℕ, N ≤ n ∧
      t ∈ Set.Ico (firingTime a Φ F t₀ x₀ n) (firingTime a Φ F t₀ x₀ (n + 1)) := by
  have hΦpos : ∀ x ≥ 0, 0 < Φ x := fun x hx' ↦ lt_of_lt_of_le hΦ₁ (hΦ x hx')
  have hmono := strictMono_firingTime (a := a) (t₀ := t₀) hΦpos hF hx₀
  have ht₀_le : t₀ ≤ t := by
    have h0 : firingTime a Φ F t₀ x₀ 0 ≤ firingTime a Φ F t₀ x₀ N :=
      hmono.monotone (Nat.zero_le N)
    rw [firingTime_zero] at h0
    exact h0.trans ht
  obtain ⟨n, hn, -⟩ := existsUnique_mem_Ico_firingTime (a := a) (t₀ := t₀) hΦ₁ hΦ hF hx₀ ht₀_le
  exact ⟨n, Nat.lt_succ_iff.mp (hmono.lt_iff_lt.mp (ht.trans_lt hn.2)), hn⟩

/-- Discrete-to-continuous lower-limit identity
$\liminf_{t \to \infty} x(t) = \liminf_{n \to \infty} x(t_n^-)$ under upper boundedness of the
sampled pre-impulse sequence. -/
theorem liminf_closedLoopSol_eq_liminf_preStateSeq {a Φ₁ : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x)
    (hF : ∀ x ≥ 0, 0 < F x) (hx : 0 < x_init)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (preStateSeq a Φ F (initialPreState a x_init t₀))) :
    Filter.liminf (closedLoopSol a Φ F x_init t₀) atTop =
      Filter.liminf (preStateSeq a Φ F (initialPreState a x_init t₀)) atTop := by
  set x₀ := initialPreState a x_init t₀
  have hx₀ : 0 ≤ x₀ := (initialPreState_pos hx t₀).le
  have hΦpos : ∀ x ≥ 0, 0 < Φ x := fun x hx' ↦ lt_of_lt_of_le hΦ₁ (hΦ x hx')
  have hmono := strictMono_firingTime (a := a) (t₀ := t₀) hΦpos hF hx₀
  have htend_ft := tendsto_firingTime_atTop (a := a) (t₀ := t₀) hΦ₁ hΦ hF hx₀
  have hge_x := isBoundedUnder_ge_preStateSeq (a := a) (Φ := Φ) hF hx₀
  have hcob_x : IsCoboundedUnder (· ≥ ·) atTop (preStateSeq a Φ F x₀) := hbdd.isCobounded_ge
  have hge_sol := isBoundedUnder_ge_closedLoopSol (a := a) (t₀ := t₀) hΦ₁ hΦ hF hx
  have hcob_sol : IsCoboundedUnder (· ≥ ·) atTop (closedLoopSol a Φ F x_init t₀) := by
    obtain ⟨B, hB⟩ := hbdd
    rw [eventually_map] at hB
    obtain ⟨N, hN⟩ := eventually_atTop.mp hB
    refine IsCoboundedUnder.of_frequently_le (a := B + 1) ?_
    rw [Filter.frequently_atTop]
    intro T
    obtain ⟨M, hM⟩ := eventually_atTop.mp (tendsto_atTop.mp htend_ft T)
    let k := max M N
    have hk_T : T ≤ firingTime a Φ F t₀ x₀ k := hM k (le_max_left _ _)
    have hk_B : preStateSeq a Φ F x₀ (k + 1) < B + 1 :=
      lt_of_le_of_lt (hN (k + 1) (Nat.le_succ_of_le (le_max_right _ _))) (lt_add_one B)
    have hlt_ft : firingTime a Φ F t₀ x₀ k < firingTime a Φ F t₀ x₀ (k + 1) :=
      hmono (Nat.lt_succ_self k)
    have hlim := tendsto_closedLoopSol_left_firingTime_succ (F := F) hmono k
    have hmem : Set.Ioo (firingTime a Φ F t₀ x₀ k) (firingTime a Φ F t₀ x₀ (k + 1)) ∩
        {s | closedLoopSol a Φ F x_init t₀ s < B + 1} ∈
          𝓝[<] (firingTime a Φ F t₀ x₀ (k + 1)) :=
      Filter.inter_mem (Ioo_mem_nhdsLT hlt_ft) (hlim.eventually (gt_mem_nhds hk_B))
    have : (𝓝[<] (firingTime a Φ F t₀ x₀ (k + 1))).NeBot := nhdsLT_neBot _
    obtain ⟨s, hsIoo, hs_lt⟩ := Filter.nonempty_of_mem hmem
    exact ⟨s, hk_T.trans hsIoo.1.le, hs_lt.le⟩
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    set y := (Filter.liminf (preStateSeq a Φ F x₀) atTop +
      Filter.liminf (closedLoopSol a Φ F x_init t₀) atTop) / 2
    have hy : y < Filter.liminf (closedLoopSol a Φ F x_init t₀) atTop := by
      dsimp only [y]; linarith
    have hev_sol : ∀ᶠ t in atTop, y < closedLoopSol a Φ F x_init t₀ t :=
      eventually_lt_of_lt_liminf hy hge_sol
    obtain ⟨T, hT⟩ := eventually_atTop.mp hev_sol
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp htend_ft T)
    have hy_le : y ≤ Filter.liminf (preStateSeq a Φ F x₀) atTop := by
      refine le_liminf_of_le hcob_x ?_
      rw [eventually_atTop]
      refine ⟨N + 1, fun m hm ↦ ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      have hkN : N ≤ k := by omega
      have hTk : T ≤ firingTime a Φ F t₀ x₀ k := hN k hkN
      have hlt_ft : firingTime a Φ F t₀ x₀ k < firingTime a Φ F t₀ x₀ (k + 1) :=
        hmono (Nat.lt_succ_self k)
      have hlim := tendsto_closedLoopSol_left_firingTime_succ (F := F) hmono k
      have : (𝓝[<] (firingTime a Φ F t₀ x₀ (k + 1))).NeBot := nhdsLT_neBot _
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hlt_ft] with s hs
      exact (hT s (hTk.trans hs.1.le)).le
    dsimp only [y] at hy_le
    linarith
  · by_contra! hlt
    set y := (Filter.liminf (closedLoopSol a Φ F x_init t₀) atTop +
      Filter.liminf (preStateSeq a Φ F x₀) atTop) / 2
    have hy : y < Filter.liminf (preStateSeq a Φ F x₀) atTop := by
      dsimp only [y]; linarith
    have hev_x : ∀ᶠ n in atTop, y < preStateSeq a Φ F x₀ n :=
      eventually_lt_of_lt_liminf hy hge_x
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev_x
    have hy_le : y ≤ Filter.liminf (closedLoopSol a Φ F x_init t₀) atTop := by
      refine le_liminf_of_le hcob_sol ?_
      filter_upwards [eventually_ge_atTop (firingTime a Φ F t₀ x₀ N)] with t ht
      obtain ⟨n, hN_le, hn⟩ := exists_mem_Ico_firingTime_of_ge hΦ₁ hΦ hF hx₀ ht
      have hy_lt : y < preStateSeq a Φ F x₀ (n + 1) := hN (n + 1) (Nat.le_succ_of_le hN_le)
      exact (hy_lt.trans (preStateSeq_succ_lt_closedLoopSol_of_mem_Ico ha hx hΦpos hF hn)).le
    dsimp only [y] at hy_le
    linarith

/-- Discrete-to-continuous upper-limit identity
$\limsup_{t \to \infty} x(t) = \limsup_{n \to \infty} x(t_n^+)$ under upper boundedness of the
sampled post-impulse sequence. -/
theorem limsup_closedLoopSol_eq_limsup_postStateSeq {a Φ₁ : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x)
    (hF : ∀ x ≥ 0, 0 < F x) (hx : 0 < x_init)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (postStateSeq a Φ F (initialPreState a x_init t₀))) :
    Filter.limsup (closedLoopSol a Φ F x_init t₀) atTop =
      Filter.limsup (postStateSeq a Φ F (initialPreState a x_init t₀)) atTop := by
  set x₀ := initialPreState a x_init t₀
  have hx₀ : 0 ≤ x₀ := (initialPreState_pos hx t₀).le
  have hΦpos : ∀ x ≥ 0, 0 < Φ x := fun x hx' ↦ lt_of_lt_of_le hΦ₁ (hΦ x hx')
  have hmono := strictMono_firingTime (a := a) (t₀ := t₀) hΦpos hF hx₀
  have htend_ft := tendsto_firingTime_atTop (a := a) (t₀ := t₀) hΦ₁ hΦ hF hx₀
  have hcob_p := isCoboundedUnder_le_postStateSeq (a := a) (Φ := Φ) hF hx₀
  have hcob_sol := isCoboundedUnder_le_closedLoopSol (a := a) (t₀ := t₀) hΦ₁ hΦ hF hx
  have hbdd_sol : IsBoundedUnder (· ≤ ·) atTop (closedLoopSol a Φ F x_init t₀) := by
    obtain ⟨B, hB⟩ := hbdd
    rw [eventually_map] at hB
    obtain ⟨N, hN⟩ := eventually_atTop.mp hB
    rw [IsBoundedUnder, IsBounded]
    refine ⟨B, ?_⟩
    rw [eventually_map]
    filter_upwards [eventually_ge_atTop (firingTime a Φ F t₀ x₀ N)] with t ht
    obtain ⟨n, hN_le, hn⟩ := exists_mem_Ico_firingTime_of_ge hΦ₁ hΦ hF hx₀ ht
    exact (closedLoopSol_le_postStateSeq_of_mem_Ico ha hx hΦpos hF hn).trans (hN n hN_le)
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    set y := (Filter.limsup (postStateSeq a Φ F x₀) atTop +
      Filter.limsup (closedLoopSol a Φ F x_init t₀) atTop) / 2
    have hy : Filter.limsup (postStateSeq a Φ F x₀) atTop < y := by
      dsimp only [y]; linarith
    have hev_p : ∀ᶠ n in atTop, postStateSeq a Φ F x₀ n < y :=
      eventually_lt_of_limsup_lt hy hbdd
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev_p
    have hy_ge : Filter.limsup (closedLoopSol a Φ F x_init t₀) atTop ≤ y := by
      refine limsup_le_of_le hcob_sol ?_
      filter_upwards [eventually_ge_atTop (firingTime a Φ F t₀ x₀ N)] with t ht
      obtain ⟨n, hN_le, hn⟩ := exists_mem_Ico_firingTime_of_ge hΦ₁ hΦ hF hx₀ ht
      exact (closedLoopSol_le_postStateSeq_of_mem_Ico ha hx hΦpos hF hn).trans (hN n hN_le).le
    dsimp only [y] at hy_ge
    linarith
  · by_contra! hlt
    set y := (Filter.limsup (closedLoopSol a Φ F x_init t₀) atTop +
      Filter.limsup (postStateSeq a Φ F x₀) atTop) / 2
    have hy : Filter.limsup (closedLoopSol a Φ F x_init t₀) atTop < y := by
      dsimp only [y]; linarith
    have hev_sol : ∀ᶠ t in atTop, closedLoopSol a Φ F x_init t₀ t < y :=
      eventually_lt_of_limsup_lt hy hbdd_sol
    obtain ⟨T, hT⟩ := eventually_atTop.mp hev_sol
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp htend_ft T)
    have hy_ge : Filter.limsup (postStateSeq a Φ F x₀) atTop ≤ y := by
      refine limsup_le_of_le hcob_p ?_
      rw [eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [← closedLoopSol_firingTime hmono n]
      exact (hT _ (hN n hn)).le
    dsimp only [y] at hy_ge
    linarith

/-- Ordering $\liminf_{n \to \infty} x(t_n^-) \le \limsup_{n \to \infty} x(t_n^+)$ between the
steady-state pre-impulse lower limit and post-impulse upper limit. -/
theorem liminf_preStateSeq_le_limsup_postStateSeq {a : ℝ} {Φ F : ℝ → ℝ} {x₀ : ℝ}
    (hF : ∀ x ≥ 0, 0 < F x) (hx₀ : 0 ≤ x₀)
    (hbdd_pre : IsBoundedUnder (· ≤ ·) atTop (preStateSeq a Φ F x₀))
    (hbdd_post : IsBoundedUnder (· ≤ ·) atTop (postStateSeq a Φ F x₀)) :
    Filter.liminf (preStateSeq a Φ F x₀) atTop ≤
      Filter.limsup (postStateSeq a Φ F x₀) atTop := by
  have h1 : Filter.liminf (preStateSeq a Φ F x₀) atTop ≤
      Filter.limsup (preStateSeq a Φ F x₀) atTop :=
    liminf_le_limsup hbdd_pre (isBoundedUnder_ge_preStateSeq hF hx₀)
  have h2 : Filter.limsup (preStateSeq a Φ F x₀) atTop ≤
      Filter.limsup (postStateSeq a Φ F x₀) atTop := by
    refine limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ ?_)
      (isCoboundedUnder_le_preStateSeq hF hx₀) hbdd_post
    rw [postStateSeq_def]
    have hFn := hF (preStateSeq a Φ F x₀ n) (preStateSeq_nonneg hF hx₀ n)
    linarith
  exact h1.trans h2

/-- Continuous-time ultimate lower bound
$\frac{F_1}{\mathrm{e}^{-a \Phi_2} - 1} \le \liminf_{t \to \infty} x(t)$ for `closedLoopSol`. -/
theorem le_liminf_closedLoopSol {a Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ x ∈ Set.Icc Φ₁ Φ₂)
    (hF₁ : 0 < F₁) (hF : ∀ x ≥ 0, F x ∈ Set.Icc F₁ F₂) (hx : 0 < x_init) :
    F₁ / (Real.exp (-a * Φ₂) - 1) ≤ Filter.liminf (closedLoopSol a Φ F x_init t₀) atTop := by
  have hx₀ : 0 ≤ initialPreState a x_init t₀ := (initialPreState_pos hx t₀).le
  have hFpos : ∀ x ≥ 0, 0 < F x := fun x hx' ↦ lt_of_lt_of_le hF₁ (hF x hx').1
  have hbdd := isBoundedUnder_le_preStateSeq ha hΦ₁ (fun x hx' ↦ (hΦ x hx').1)
    hFpos (fun x hx' ↦ (hF x hx').2) hx₀
  rw [liminf_closedLoopSol_eq_liminf_preStateSeq ha hΦ₁ (fun x hx' ↦ (hΦ x hx').1) hFpos hx hbdd]
  exact le_liminf_preStateSeq ha hΦ₁ hΦ hF₁ hF hx₀

/-- Continuous-time ultimate upper bound
$\limsup_{t \to \infty} x(t) \le \frac{F_2}{1 - \mathrm{e}^{a \Phi_1}}$ for `closedLoopSol`. -/
theorem limsup_closedLoopSol_le {a Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ x ∈ Set.Icc Φ₁ Φ₂)
    (hF₁ : 0 < F₁) (hF : ∀ x ≥ 0, F x ∈ Set.Icc F₁ F₂) (hx : 0 < x_init) :
    Filter.limsup (closedLoopSol a Φ F x_init t₀) atTop ≤
      F₂ / (1 - Real.exp (a * Φ₁)) := by
  have hx₀ : 0 ≤ initialPreState a x_init t₀ := (initialPreState_pos hx t₀).le
  have hFpos : ∀ x ≥ 0, 0 < F x := fun x hx' ↦ lt_of_lt_of_le hF₁ (hF x hx').1
  have hbdd := isBoundedUnder_le_postStateSeq ha hΦ₁ (fun x hx' ↦ (hΦ x hx').1)
    hFpos (fun x hx' ↦ (hF x hx').2) hx₀
  rw [limsup_closedLoopSol_eq_limsup_postStateSeq ha hΦ₁ (fun x hx' ↦ (hΦ x hx').1) hFpos hx hbdd]
  exact limsup_postStateSeq_le ha hΦ₁ hΦ hF₁ hF hx₀

/-- Two-sided ultimate bounds on `closedLoopSol` under global modulation bounds
$\Phi(x) \in [\Phi_1, \Phi_2]$ and $F(x) \in [F_1, F_2]$ on $[0, \infty)$. -/
theorem ultimate_bounds_closedLoopSol {a Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ x ∈ Set.Icc Φ₁ Φ₂)
    (hF₁ : 0 < F₁) (hF : ∀ x ≥ 0, F x ∈ Set.Icc F₁ F₂) (hx : 0 < x_init) :
    F₁ / (Real.exp (-a * Φ₂) - 1) ≤ Filter.liminf (closedLoopSol a Φ F x_init t₀) atTop ∧
      Filter.limsup (closedLoopSol a Φ F x_init t₀) atTop ≤ F₂ / (1 - Real.exp (a * Φ₁)) :=
  ⟨le_liminf_closedLoopSol ha hΦ₁ hΦ hF₁ hF hx,
    limsup_closedLoopSol_le ha hΦ₁ hΦ hF₁ hF hx⟩

/-- Two-sided ultimate bounds for any hybrid trajectory `(x, tSeq, xMinus)` satisfying
`IsImpulsiveFeedbackSolution a Φ F x_init t₀` with $x_{\mathrm{init}} > 0$ and $t_0 \ge 0$. -/
theorem IsImpulsiveFeedbackSolution.ultimate_bounds {a Φ₁ Φ₂ F₁ F₂ x_init t₀ : ℝ}
    {Φ F : ℝ → ℝ} {x : ℝ → ℝ} {tSeq xMinus : ℕ → ℝ}
    (hsol : IsImpulsiveFeedbackSolution a Φ F x_init t₀ x tSeq xMinus)
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ x ∈ Set.Icc Φ₁ Φ₂)
    (hF₁ : 0 < F₁) (hF : ∀ x ≥ 0, F x ∈ Set.Icc F₁ F₂)
    (hx : 0 < x_init) (ht₀ : 0 ≤ t₀) :
    F₁ / (Real.exp (-a * Φ₂) - 1) ≤ Filter.liminf x atTop ∧
      Filter.limsup x atTop ≤ F₂ / (1 - Real.exp (a * Φ₁)) := by
  have heq_all := (hsol.eq_closedLoopSol ht₀).2.2
  have heq : x =ᶠ[atTop] closedLoopSol a Φ F x_init t₀ := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact heq_all t ht
  rw [liminf_congr heq, limsup_congr heq]
  exact ultimate_bounds_closedLoopSol ha hΦ₁ hΦ hF₁ hF hx

/-! ### 3. Steady-state corridor condition and compatibility bounds -/

/-- Steady-state output corridor condition
$x_{\min}^* \le \liminf_{t \to \infty} x(t)$ and $\limsup_{t \to \infty} x(t) \le x_{\max}^*$. -/
def SatisfiesSteadyStateCorridor (xMin xMax : ℝ) (x : ℝ → ℝ) : Prop :=
  xMin ≤ Filter.liminf x atTop ∧ Filter.limsup x atTop ≤ xMax

/-- Definitional unfolding of `SatisfiesSteadyStateCorridor`. -/
theorem satisfiesSteadyStateCorridor_def (xMin xMax : ℝ) (x : ℝ → ℝ) :
    SatisfiesSteadyStateCorridor xMin xMax x =
      (xMin ≤ Filter.liminf x atTop ∧ Filter.limsup x atTop ≤ xMax) :=
  (rfl)

@[simp, grind =]
theorem satisfiesSteadyStateCorridor_iff {xMin xMax : ℝ} {x : ℝ → ℝ} :
    SatisfiesSteadyStateCorridor xMin xMax x ↔
      xMin ≤ Filter.liminf x atTop ∧ Filter.limsup x atTop ≤ xMax :=
  Iff.rfl

/-- Equivalence between continuous-time steady-state corridor satisfaction of `closedLoopSol` and
sampled pre- and post-impulse ultimate bounds
$x_{\min}^* \le \liminf_{n \to \infty} x(t_n^-)$ and
$\limsup_{n \to \infty} x(t_n^+) \le x_{\max}^*$. -/
theorem satisfiesSteadyStateCorridor_closedLoopSol_iff {a Φ₁ Φ₂ F₁ F₂ xMin xMax : ℝ}
    {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ x ∈ Set.Icc Φ₁ Φ₂)
    (hF₁ : 0 < F₁) (hF : ∀ x ≥ 0, F x ∈ Set.Icc F₁ F₂) (hx : 0 < x_init) :
    SatisfiesSteadyStateCorridor xMin xMax (closedLoopSol a Φ F x_init t₀) ↔
      xMin ≤ Filter.liminf (preStateSeq a Φ F (initialPreState a x_init t₀)) atTop ∧
        Filter.limsup (postStateSeq a Φ F (initialPreState a x_init t₀)) atTop ≤ xMax := by
  have hx₀ : 0 ≤ initialPreState a x_init t₀ := (initialPreState_pos hx t₀).le
  have hFpos : ∀ x ≥ 0, 0 < F x := fun x hx' ↦ lt_of_lt_of_le hF₁ (hF x hx').1
  have hbdd_pre := isBoundedUnder_le_preStateSeq ha hΦ₁ (fun x hx' ↦ (hΦ x hx').1)
    hFpos (fun x hx' ↦ (hF x hx').2) hx₀
  have hbdd_post := isBoundedUnder_le_postStateSeq ha hΦ₁ (fun x hx' ↦ (hΦ x hx').1)
    hFpos (fun x hx' ↦ (hF x hx').2) hx₀
  rw [satisfiesSteadyStateCorridor_iff,
    liminf_closedLoopSol_eq_liminf_preStateSeq ha hΦ₁ (fun x hx' ↦ (hΦ x hx').1) hFpos hx hbdd_pre,
    limsup_closedLoopSol_eq_limsup_postStateSeq ha hΦ₁ (fun x hx' ↦ (hΦ x hx').1) hFpos hx
      hbdd_post]

/-- Repaired necessary compatibility condition for full steady-state corridor utilization:
if $\liminf_{t \to \infty} x(t) = x_{\min}^*$ and $\limsup_{t \to \infty} x(t) = x_{\max}^*$ with
$x_{\min}^* < x_{\max}^*$, then
$\frac{F_1}{\mathrm{e}^{-a \Phi_2} - 1} \le x_{\min}^* < x_{\max}^* \le
\frac{F_2}{1 - \mathrm{e}^{a \Phi_1}}$. -/
theorem corridor_bounds_of_tight_steadyState {a Φ₁ Φ₂ F₁ F₂ xMin xMax : ℝ}
    {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ x ∈ Set.Icc Φ₁ Φ₂)
    (hF₁ : 0 < F₁) (hF : ∀ x ≥ 0, F x ∈ Set.Icc F₁ F₂)
    (hx : 0 < x_init) (hcorr : xMin < xMax)
    (hinf : Filter.liminf (closedLoopSol a Φ F x_init t₀) atTop = xMin)
    (hsup : Filter.limsup (closedLoopSol a Φ F x_init t₀) atTop = xMax) :
    F₁ / (Real.exp (-a * Φ₂) - 1) ≤ xMin ∧
      xMin < xMax ∧
      xMax ≤ F₂ / (1 - Real.exp (a * Φ₁)) := by
  have hb := ultimate_bounds_closedLoopSol (t₀ := t₀) ha hΦ₁ hΦ hF₁ hF hx
  rw [hinf] at hb
  rw [hsup] at hb
  exact ⟨hb.1, hcorr, hb.2⟩

/-- For $a < 0$, $\Phi_2 > 0$, and $F_1 > 0$, the sign-swapped lower expression
$\frac{F_1}{\mathrm{e}^{a \Phi_2} - 1}$ printed on line 184 of `root.tex` is strictly negative. -/
theorem printed_corridor_lower_bound_neg {a Φ₂ F₁ : ℝ}
    (ha : a < 0) (hΦ₂ : 0 < Φ₂) (hF₁ : 0 < F₁) :
    F₁ / (Real.exp (a * Φ₂) - 1) < 0 := by
  have hexp : Real.exp (a * Φ₂) - 1 < 0 :=
    sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hΦ₂))
  exact div_neg_of_pos_of_neg hF₁ hexp

/-- For $a < 0$, $\Phi_1 > 0$, $F_2 > 0$, and $x_{\max}^* > 0$, the sign-swapped upper inequality
$x_{\max}^* \le \frac{F_2}{1 - \mathrm{e}^{-a \Phi_1}}$ printed on line 184 of `root.tex` never
holds. -/
theorem not_printed_corridor_upper_bound {a Φ₁ F₂ xMax : ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hF₂ : 0 < F₂) (hxMax : 0 < xMax) :
    ¬ xMax ≤ F₂ / (1 - Real.exp (-a * Φ₁)) := by
  have hpos : 0 < -a * Φ₁ := mul_pos (neg_pos.mpr ha) hΦ₁
  have hden : 1 - Real.exp (-a * Φ₁) < 0 :=
    sub_neg.mpr (Real.one_lt_exp_iff.mpr hpos)
  have hneg : F₂ / (1 - Real.exp (-a * Φ₁)) < 0 := div_neg_of_pos_of_neg hF₂ hden
  exact not_le_of_gt (hneg.trans hxMax)

/-! ### 4. Return-map fixed points, 1-cycle periodicity, and per-period extrema -/

/-- Under continuous modulation functions $\Phi, F$ on $[0, \infty)$ satisfying
$\Phi(x) \in [\Phi_1, \Phi_2]$ ($\Phi_1 > 0$) and $F(x) \in [F_1, F_2]$ ($F_1 > 0$) with $a < 0$,
`returnMap a Φ F` admits a strictly positive fixed point $x_*$ in the invariant interval
$[\frac{F_1}{\mathrm{e}^{-a \Phi_2} - 1},
  \frac{F_2 \mathrm{e}^{a \Phi_1}}{1 - \mathrm{e}^{a \Phi_1}}]$. -/
theorem exists_pos_fixedPt_returnMap {a Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ x ∈ Set.Icc Φ₁ Φ₂)
    (hF₁ : 0 < F₁) (hF : ∀ x ≥ 0, F x ∈ Set.Icc F₁ F₂)
    (hΦ_cont : ContinuousOn Φ (Set.Ici 0)) (hF_cont : ContinuousOn F (Set.Ici 0)) :
    ∃ xStar ∈ Set.Icc (F₁ / (Real.exp (-a * Φ₂) - 1))
        (F₂ * Real.exp (a * Φ₁) / (1 - Real.exp (a * Φ₁))),
      0 < xStar ∧ returnMap a Φ F xStar = xStar := by
  have hΦ₀ := hΦ 0 le_rfl
  have hF₀ := hF 0 le_rfl
  have hΦ₂ : 0 < Φ₂ := lt_of_lt_of_le hΦ₁ (hΦ₀.1.trans hΦ₀.2)
  have hΦ₁₂ : Φ₁ ≤ Φ₂ := hΦ₀.1.trans hΦ₀.2
  have hF₁₂ : F₁ ≤ F₂ := hF₀.1.trans hF₀.2
  set lo := F₁ / (Real.exp (-a * Φ₂) - 1)
  set hi := F₂ * Real.exp (a * Φ₁) / (1 - Real.exp (a * Φ₁))
  have hr₁_lt : Real.exp (a * Φ₁) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hΦ₁)
  have hr₂_lt : Real.exp (a * Φ₂) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hΦ₂)
  have h1r₁ : 0 < 1 - Real.exp (a * Φ₁) := sub_pos.mpr hr₁_lt
  have h1r₂ : 0 < 1 - Real.exp (a * Φ₂) := sub_pos.mpr hr₂_lt
  have hlo_alt : lo = F₁ * Real.exp (a * Φ₂) / (1 - Real.exp (a * Φ₂)) :=
    lowerBound_eq_exp_div ha hΦ₂
  have hlo_pos : 0 < lo := by
    rw [hlo_alt]
    exact div_pos (mul_pos hF₁ (Real.exp_pos _)) h1r₂
  have hlo_le_hi : lo ≤ hi := by
    rw [hlo_alt]
    have hexp_le : Real.exp (a * Φ₂) ≤ Real.exp (a * Φ₁) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hΦ₁₂ ha.le)
    have hnum_le : F₁ * Real.exp (a * Φ₂) ≤ F₂ * Real.exp (a * Φ₁) :=
      mul_le_mul hF₁₂ hexp_le (Real.exp_pos _).le (hF₁.le.trans hF₁₂)
    have hden_le : 1 - Real.exp (a * Φ₁) ≤ 1 - Real.exp (a * Φ₂) := by linarith
    exact div_le_div₀ (mul_nonneg (hF₁.le.trans hF₁₂) (Real.exp_pos _).le) hnum_le h1r₁ hden_le
  have hsub : Set.Icc lo hi ⊆ Set.Ici 0 := fun x hx ↦ hlo_pos.le.trans hx.1
  let g : ℝ → ℝ := fun x ↦ returnMap a Φ F x - x
  have hg_cont : ContinuousOn g (Set.Icc lo hi) :=
    ((continuousOn_returnMap hΦ_cont hF_cont).mono hsub).sub continuousOn_id
  have hg_lo : 0 ≤ g lo := by
    dsimp only [g]
    rw [sub_nonneg, returnMap_def]
    have hΦ_lo := hΦ lo hlo_pos.le
    have hF_lo := hF lo hlo_pos.le
    have hexp : Real.exp (a * Φ₂) ≤ Real.exp (a * Φ lo) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hΦ_lo.2 ha.le)
    have hlo_eq : Real.exp (a * Φ₂) * (lo + F₁) = lo := by
      rw [hlo_alt]
      field_simp [h1r₂.ne']
      ring
    calc
      lo = Real.exp (a * Φ₂) * (lo + F₁) := hlo_eq.symm
      _ ≤ Real.exp (a * Φ₂) * (lo + F lo) :=
        mul_le_mul_of_nonneg_left (by linarith [hF_lo.1]) (Real.exp_pos _).le
      _ ≤ Real.exp (a * Φ lo) * (lo + F lo) :=
        mul_le_mul_of_nonneg_right hexp (by linarith [hlo_pos, hF₁, hF_lo.1])
  have hg_hi : g hi ≤ 0 := by
    dsimp only [g]
    rw [sub_nonpos, returnMap_def]
    have hhi_nonneg : 0 ≤ hi := hlo_pos.le.trans hlo_le_hi
    have hΦ_hi := hΦ hi hhi_nonneg
    have hF_hi := hF hi hhi_nonneg
    have hexp : Real.exp (a * Φ hi) ≤ Real.exp (a * Φ₁) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hΦ_hi.1 ha.le)
    have hhi_eq : Real.exp (a * Φ₁) * (hi + F₂) = hi := by
      dsimp only [hi]
      field_simp [h1r₁.ne']
      ring
    calc
      Real.exp (a * Φ hi) * (hi + F hi) ≤ Real.exp (a * Φ₁) * (hi + F hi) :=
        mul_le_mul_of_nonneg_right hexp (by linarith [hhi_nonneg, hF₁, hF_hi.1])
      _ ≤ Real.exp (a * Φ₁) * (hi + F₂) :=
        mul_le_mul_of_nonneg_left (by linarith [hF_hi.2]) (Real.exp_pos _).le
      _ = hi := hhi_eq
  have hmem0 : (0 : ℝ) ∈ Set.Icc (g hi) (g lo) := ⟨hg_hi, hg_lo⟩
  obtain ⟨xStar, hxStar, hg0⟩ := intermediate_value_Icc' hlo_le_hi hg_cont hmem0
  exact ⟨xStar, hxStar, lt_of_lt_of_le hlo_pos hxStar.1, sub_eq_zero.mp hg0⟩

/-- Explicit pre-impulse fixed point
$x_* = \frac{\lambda \mathrm{e}^{a T}}{1 - \mathrm{e}^{a T}}$ of a $1$-cycle with period $T$ and
impulse weight $\lambda$. -/
noncomputable def oneCycleFixedPt (a T lam : ℝ) : ℝ :=
  lam * Real.exp (a * T) / (1 - Real.exp (a * T))

/-- Definitional unfolding of `oneCycleFixedPt`. -/
theorem oneCycleFixedPt_def (a T lam : ℝ) :
    oneCycleFixedPt a T lam = lam * Real.exp (a * T) / (1 - Real.exp (a * T)) :=
  (rfl)

/-- For $a < 0$, $T > 0$, and $\lambda > 0$, `oneCycleFixedPt a T lam` is strictly positive. -/
theorem oneCycleFixedPt_pos {a T lam : ℝ} (ha : a < 0) (hT : 0 < T) (hlam : 0 < lam) :
    0 < oneCycleFixedPt a T lam := by
  rw [oneCycleFixedPt_def]
  have hden : 0 < 1 - Real.exp (a * T) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hT))
  exact div_pos (mul_pos hlam (Real.exp_pos _)) hden

/-- Post-impulse identity $x_* + \lambda = \frac{\lambda}{1 - \mathrm{e}^{a T}}$ for a $1$-cycle
with $a < 0$ and $T > 0$. -/
theorem oneCycleFixedPt_add_eq {a T lam : ℝ} (ha : a < 0) (hT : 0 < T) :
    oneCycleFixedPt a T lam + lam = lam / (1 - Real.exp (a * T)) := by
  rw [oneCycleFixedPt_def]
  have hden : 1 - Real.exp (a * T) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hT))).ne'
  field_simp [hden]
  ring

/-- Characterization of fixed points of `returnMap`: for $a < 0$ and $\Phi(x_*) > 0$,
$Q(x_*) = x_*$ if and only if $x_* = \mathrm{oneCycleFixedPt}\; a\; (\Phi(x_*))\; (F(x_*))$. -/
theorem fixedPt_returnMap_iff_eq_oneCycleFixedPt {a : ℝ} {Φ F : ℝ → ℝ} {xStar : ℝ}
    (ha : a < 0) (hΦ : 0 < Φ xStar) :
    returnMap a Φ F xStar = xStar ↔ xStar = oneCycleFixedPt a (Φ xStar) (F xStar) := by
  rw [returnMap_def, oneCycleFixedPt_def]
  have hden : 1 - Real.exp (a * Φ xStar) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hΦ))).ne'
  rw [eq_div_iff hden]
  constructor <;> intro h <;> linarith

/-- Any modulation functions interpolating $\Phi(x_*) = T$ and $F(x_*) = \lambda$ at
$x_* = \mathrm{oneCycleFixedPt}\; a\; T\; \lambda$ ($a < 0$, $T > 0$) admit $x_*$ as a fixed point
of `returnMap`. -/
theorem returnMap_oneCycleFixedPt_eq {a T lam : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hT : 0 < T)
    (hΦ : Φ (oneCycleFixedPt a T lam) = T) (hF : F (oneCycleFixedPt a T lam) = lam) :
    returnMap a Φ F (oneCycleFixedPt a T lam) = oneCycleFixedPt a T lam := by
  have hΦ_pos : 0 < Φ (oneCycleFixedPt a T lam) := by rwa [hΦ]
  rw [fixedPt_returnMap_iff_eq_oneCycleFixedPt ha hΦ_pos, hΦ, hF]

/-- Strict monotonicity of `firingTime` at a return-map fixed point with positive period. -/
private lemma strictMono_firingTime_of_fixedPt {a t₀ xStar : ℝ} {Φ F : ℝ → ℝ}
    (hΦ : 0 < Φ xStar) (hfp : returnMap a Φ F xStar = xStar) :
    StrictMono (firingTime a Φ F t₀ xStar) := by
  intro m n hmn
  rw [firingTime_eq_add_mul_of_fixedPt hfp m, firingTime_eq_add_mul_of_fixedPt hfp n]
  have hlt : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
  linarith [mul_lt_mul_of_pos_right hlt hΦ]

/-- Partitioning of $[t_0, \infty)$ into uniform firing intervals $[t_n, t_{n+1})$ at a return-map
fixed point. -/
private lemma exists_mem_Ico_firingTime_of_fixedPt {a t₀ xStar t : ℝ} {Φ F : ℝ → ℝ}
    (hΦ : 0 < Φ xStar) (hfp : returnMap a Φ F xStar = xStar) (ht : t₀ ≤ t) :
    ∃ n : ℕ, t ∈ Set.Ico (firingTime a Φ F t₀ xStar n) (firingTime a Φ F t₀ xStar (n + 1)) := by
  let n : ℕ := ⌊(t - t₀) / Φ xStar⌋₊
  refine ⟨n, ?_, ?_⟩
  · rw [firingTime_eq_add_mul_of_fixedPt hfp n]
    have hdiv_nonneg : 0 ≤ (t - t₀) / Φ xStar := div_nonneg (sub_nonneg.mpr ht) hΦ.le
    have hle := Nat.floor_le hdiv_nonneg
    have hmul := (le_div_iff₀ hΦ).mp hle
    linarith
  · rw [firingTime_eq_add_mul_of_fixedPt hfp (n + 1)]
    have hlt := Nat.lt_floor_add_one ((t - t₀) / Φ xStar)
    have hmul := (div_lt_iff₀ hΦ).mp hlt
    push_cast
    linarith

/-- If the initial pre-impulse state $x_0 = \mathrm{initialPreState}\; a\; x_{\mathrm{init}}\; t_0$
is a fixed point of `returnMap` with $\Phi(x) > 0$ on $[0, \infty)$ and $x_{\mathrm{init}} > 0$,
then `closedLoopSol` is periodic on $[t_0, \infty)$ with period $\Phi(x_0)$. -/
theorem closedLoopSol_periodic_of_fixedPt {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (hx : 0 < x_init) (hΦ : ∀ x ≥ 0, 0 < Φ x)
    (hfp : returnMap a Φ F (initialPreState a x_init t₀) = initialPreState a x_init t₀)
    {t : ℝ} (ht : t₀ ≤ t) :
    closedLoopSol a Φ F x_init t₀ (t + Φ (initialPreState a x_init t₀)) =
      closedLoopSol a Φ F x_init t₀ t := by
  set x₀ := initialPreState a x_init t₀
  have hx₀ : 0 < x₀ := initialPreState_pos hx t₀
  have hT : 0 < Φ x₀ := hΦ x₀ hx₀.le
  have hmono := strictMono_firingTime_of_fixedPt (t₀ := t₀) hT hfp
  obtain ⟨n, hn⟩ := exists_mem_Ico_firingTime_of_fixedPt (t₀ := t₀) hT hfp ht
  have hn_shift : t + Φ x₀ ∈
      Set.Ico (firingTime a Φ F t₀ x₀ (n + 1)) (firingTime a Φ F t₀ x₀ (n + 2)) := by
    rw [firingTime_eq_add_mul_of_fixedPt hfp (n + 1),
      firingTime_eq_add_mul_of_fixedPt hfp (n + 2)]
    rw [firingTime_eq_add_mul_of_fixedPt hfp n,
      firingTime_eq_add_mul_of_fixedPt hfp (n + 1)] at hn
    have hn1 := hn.1
    have hn2 := hn.2
    push_cast at hn1 hn2 ⊢
    constructor <;> linarith
  rw [closedLoopSol_of_mem_Ico hmono hn_shift, closedLoopSol_of_mem_Ico hmono hn]
  rw [postStateSeq_def, postStateSeq_def, preStateSeq_eq_of_fixedPt hfp (n + 1),
    preStateSeq_eq_of_fixedPt hfp n, firingTime_eq_add_mul_of_fixedPt hfp (n + 1),
    firingTime_eq_add_mul_of_fixedPt hfp n]
  congr 2
  push_cast
  ring

/-- For $a < 0$, no $p \in (0, \Phi(x_0))$ is a period of `closedLoopSol` on $[t_0, \infty)$ when
$x_0 = \mathrm{initialPreState}\; a\; x_{\mathrm{init}}\; t_0$ is a fixed point of `returnMap`. -/
theorem not_periodic_Ioo_of_fixedPt {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ p : ℝ}
    (ha : a < 0) (hx : 0 < x_init) (hF : ∀ x ≥ 0, 0 < F x)
    (hfp : returnMap a Φ F (initialPreState a x_init t₀) = initialPreState a x_init t₀)
    (hp : p ∈ Set.Ioo 0 (Φ (initialPreState a x_init t₀))) :
    ¬ ∀ t ≥ t₀, closedLoopSol a Φ F x_init t₀ (t + p) = closedLoopSol a Φ F x_init t₀ t := by
  intro hper
  set x₀ := initialPreState a x_init t₀
  have hx₀ : 0 < x₀ := initialPreState_pos hx t₀
  have hT : 0 < Φ x₀ := hp.1.trans hp.2
  have hmono := strictMono_firingTime_of_fixedPt (t₀ := t₀) hT hfp
  have ht0_mem : t₀ ∈ Set.Ico (firingTime a Φ F t₀ x₀ 0) (firingTime a Φ F t₀ x₀ 1) := by
    rw [firingTime_zero, firingTime_eq_add_mul_of_fixedPt hfp 1]
    simp [hT]
  have htp_mem : t₀ + p ∈ Set.Ico (firingTime a Φ F t₀ x₀ 0) (firingTime a Φ F t₀ x₀ 1) := by
    rw [firingTime_zero, firingTime_eq_add_mul_of_fixedPt hfp 1]
    simp only [Nat.cast_one, one_mul, Set.mem_Ico]
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have heq := hper t₀ le_rfl
  rw [closedLoopSol_of_mem_Ico hmono htp_mem, closedLoopSol_of_mem_Ico hmono ht0_mem,
    firingTime_zero, postStateSeq_def, preStateSeq_zero] at heq
  have hpost_pos : 0 < x₀ + F x₀ := add_pos hx₀ (hF x₀ hx₀.le)
  have hexp_lt : Real.exp (a * (t₀ + p - t₀)) < Real.exp (a * (t₀ - t₀)) := by
    refine Real.exp_lt_exp.mpr ?_
    have hmul : a * p < 0 := mul_neg_of_neg_of_pos ha hp.1
    simpa using hmul
  have hlt := mul_lt_mul_of_pos_right hexp_lt hpost_pos
  linarith

/-- At a return-map fixed point $x_0 = \mathrm{initialPreState}\; a\; x_{\mathrm{init}}\; t_0$ with
$a < 0$, $x_{\mathrm{init}} > 0$, $\Phi > 0$, and $F > 0$ on $[0, \infty)$, $\Phi(x_0)$ is the
least positive period of `closedLoopSol` on $[t_0, \infty)$. -/
theorem isLeast_period_closedLoopSol_of_fixedPt {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (ha : a < 0) (hx : 0 < x_init) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hfp : returnMap a Φ F (initialPreState a x_init t₀) = initialPreState a x_init t₀) :
    IsLeast
      {p : ℝ | 0 < p ∧
        ∀ t ≥ t₀, closedLoopSol a Φ F x_init t₀ (t + p) = closedLoopSol a Φ F x_init t₀ t}
      (Φ (initialPreState a x_init t₀)) := by
  refine ⟨⟨hΦ _ (initialPreState_pos hx t₀).le,
    fun t ht ↦ closedLoopSol_periodic_of_fixedPt hx hΦ hfp ht⟩, fun p hp ↦ ?_⟩
  by_contra! hlt
  exact not_periodic_Ioo_of_fixedPt ha hx hF hfp ⟨hp.1, hlt⟩ hp.2

/-- Nonemptiness guard for the open per-period image
`closedLoopSol a Φ F x_init t₀ '' Set.Ioo t_n t_{n+1}`. -/
theorem nonempty_image_closedLoopSol_Ioo {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (hx : 0 < x_init) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x) (n : ℕ) :
    (closedLoopSol a Φ F x_init t₀ ''
      Set.Ioo (firingTime a Φ F t₀ (initialPreState a x_init t₀) n)
        (firingTime a Φ F t₀ (initialPreState a x_init t₀) (n + 1))).Nonempty :=
  (Set.nonempty_Ioo.mpr
    (firingTime_lt_succ hΦ hF (initialPreState_pos hx t₀).le n)).image _

/-- Nonemptiness guard for the half-open per-period image
`closedLoopSol a Φ F x_init t₀ '' Set.Ico t_n t_{n+1}`. -/
theorem nonempty_image_closedLoopSol_Ico {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (hx : 0 < x_init) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x) (n : ℕ) :
    (closedLoopSol a Φ F x_init t₀ ''
      Set.Ico (firingTime a Φ F t₀ (initialPreState a x_init t₀) n)
        (firingTime a Φ F t₀ (initialPreState a x_init t₀) (n + 1))).Nonempty :=
  (Set.nonempty_Ico.mpr
    (firingTime_lt_succ hΦ hF (initialPreState_pos hx t₀).le n)).image _

/-- Lower boundedness guard for `closedLoopSol a Φ F x_init t₀ '' Set.Ico t_n t_{n+1}` on a
$1$-cycle. -/
theorem bddBelow_image_closedLoopSol_Ico_of_fixedPt {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (ha : a < 0) (hx : 0 < x_init) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hfp : returnMap a Φ F (initialPreState a x_init t₀) = initialPreState a x_init t₀)
    (n : ℕ) :
    BddBelow (closedLoopSol a Φ F x_init t₀ ''
      Set.Ico (firingTime a Φ F t₀ (initialPreState a x_init t₀) n)
        (firingTime a Φ F t₀ (initialPreState a x_init t₀) (n + 1))) := by
  refine ⟨initialPreState a x_init t₀, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hlt := preStateSeq_succ_lt_closedLoopSol_of_mem_Ico ha hx hΦ hF ht
  rw [preStateSeq_eq_of_fixedPt hfp (n + 1)] at hlt
  exact hlt.le

/-- Lower boundedness guard for `closedLoopSol a Φ F x_init t₀ '' Set.Ioo t_n t_{n+1}` on a
$1$-cycle. -/
theorem bddBelow_image_closedLoopSol_Ioo_of_fixedPt {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (ha : a < 0) (hx : 0 < x_init) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hfp : returnMap a Φ F (initialPreState a x_init t₀) = initialPreState a x_init t₀)
    (n : ℕ) :
    BddBelow (closedLoopSol a Φ F x_init t₀ ''
      Set.Ioo (firingTime a Φ F t₀ (initialPreState a x_init t₀) n)
        (firingTime a Φ F t₀ (initialPreState a x_init t₀) (n + 1))) :=
  (bddBelow_image_closedLoopSol_Ico_of_fixedPt ha hx hΦ hF hfp n).mono
    (Set.image_mono Set.Ioo_subset_Ico_self)

/-- Upper boundedness guard for `closedLoopSol a Φ F x_init t₀ '' Set.Ico t_n t_{n+1}` on a
$1$-cycle. -/
theorem bddAbove_image_closedLoopSol_Ico_of_fixedPt {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (ha : a < 0) (hx : 0 < x_init) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hfp : returnMap a Φ F (initialPreState a x_init t₀) = initialPreState a x_init t₀)
    (n : ℕ) :
    BddAbove (closedLoopSol a Φ F x_init t₀ ''
      Set.Ico (firingTime a Φ F t₀ (initialPreState a x_init t₀) n)
        (firingTime a Φ F t₀ (initialPreState a x_init t₀) (n + 1))) := by
  set x₀ := initialPreState a x_init t₀
  refine ⟨x₀ + F x₀, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hle := closedLoopSol_le_postStateSeq_of_mem_Ico ha hx hΦ hF ht
  rwa [postStateSeq_def, preStateSeq_eq_of_fixedPt hfp n] at hle

/-- Upper boundedness guard for `closedLoopSol a Φ F x_init t₀ '' Set.Ioo t_n t_{n+1}` on a
$1$-cycle. -/
theorem bddAbove_image_closedLoopSol_Ioo_of_fixedPt {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (ha : a < 0) (hx : 0 < x_init) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hfp : returnMap a Φ F (initialPreState a x_init t₀) = initialPreState a x_init t₀)
    (n : ℕ) :
    BddAbove (closedLoopSol a Φ F x_init t₀ ''
      Set.Ioo (firingTime a Φ F t₀ (initialPreState a x_init t₀) n)
        (firingTime a Φ F t₀ (initialPreState a x_init t₀) (n + 1))) :=
  (bddAbove_image_closedLoopSol_Ico_of_fixedPt ha hx hΦ hF hfp n).mono
    (Set.image_mono Set.Ioo_subset_Ico_self)

/-- Per-period open-interval infimum $\inf_{t \in (t_n, t_{n+1})} x(t) = x_*$ and explicit
parameter formula $\frac{\lambda \mathrm{e}^{a T}}{1 - \mathrm{e}^{a T}}$ on a $1$-cycle. -/
theorem sInf_closedLoopSol_Ioo_of_fixedPt {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (ha : a < 0) (hx : 0 < x_init) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hfp : returnMap a Φ F (initialPreState a x_init t₀) = initialPreState a x_init t₀)
    (n : ℕ) :
    let x₀ := initialPreState a x_init t₀
    sInf (closedLoopSol a Φ F x_init t₀ ''
      Set.Ioo (firingTime a Φ F t₀ x₀ n) (firingTime a Φ F t₀ x₀ (n + 1))) = x₀ ∧
    sInf (closedLoopSol a Φ F x_init t₀ ''
      Set.Ioo (firingTime a Φ F t₀ x₀ n) (firingTime a Φ F t₀ x₀ (n + 1))) =
      oneCycleFixedPt a (Φ x₀) (F x₀) := by
  intro x₀
  have hx₀ : 0 ≤ x₀ := (initialPreState_pos hx t₀).le
  have hT : 0 < Φ x₀ := hΦ x₀ hx₀
  have hmono := strictMono_firingTime (a := a) (t₀ := t₀) hΦ hF hx₀
  have hsInf : sInf (closedLoopSol a Φ F x_init t₀ ''
      Set.Ioo (firingTime a Φ F t₀ x₀ n) (firingTime a Φ F t₀ x₀ (n + 1))) = x₀ := by
    refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
      (nonempty_image_closedLoopSol_Ioo hx hΦ hF n) ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      have hlt := preStateSeq_succ_lt_closedLoopSol ha hx hΦ hF ht
      rw [preStateSeq_eq_of_fixedPt hfp (n + 1)] at hlt
      exact hlt.le
    · intro b hb
      have hlt_ft : firingTime a Φ F t₀ x₀ n < firingTime a Φ F t₀ x₀ (n + 1) :=
        hmono (Nat.lt_succ_self n)
      have hlim := tendsto_closedLoopSol_left_firingTime_succ (F := F) hmono n
      rw [preStateSeq_eq_of_fixedPt hfp (n + 1)] at hlim
      have hmem := Filter.inter_mem (Ioo_mem_nhdsLT hlt_ft) (hlim.eventually (gt_mem_nhds hb))
      have : (𝓝[<] (firingTime a Φ F t₀ x₀ (n + 1))).NeBot := nhdsLT_neBot _
      obtain ⟨t, htIoo, ht_lt⟩ := Filter.nonempty_of_mem hmem
      exact ⟨closedLoopSol a Φ F x_init t₀ t, ⟨t, htIoo, rfl⟩, ht_lt⟩
  exact ⟨hsInf, hsInf.trans ((fixedPt_returnMap_iff_eq_oneCycleFixedPt ha hT).mp hfp)⟩

/-- Per-period open-interval supremum $\sup_{t \in (t_n, t_{n+1})} x(t) = x_* + \lambda$ and
explicit parameter formula $\frac{\lambda}{1 - \mathrm{e}^{a T}}$ on a $1$-cycle. -/
theorem sSup_closedLoopSol_Ioo_of_fixedPt {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (ha : a < 0) (hx : 0 < x_init) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hfp : returnMap a Φ F (initialPreState a x_init t₀) = initialPreState a x_init t₀)
    (n : ℕ) :
    let x₀ := initialPreState a x_init t₀
    sSup (closedLoopSol a Φ F x_init t₀ ''
      Set.Ioo (firingTime a Φ F t₀ x₀ n) (firingTime a Φ F t₀ x₀ (n + 1))) = x₀ + F x₀ ∧
    sSup (closedLoopSol a Φ F x_init t₀ ''
      Set.Ioo (firingTime a Φ F t₀ x₀ n) (firingTime a Φ F t₀ x₀ (n + 1))) =
      F x₀ / (1 - Real.exp (a * Φ x₀)) := by
  intro x₀
  have hx₀ : 0 ≤ x₀ := (initialPreState_pos hx t₀).le
  have hT : 0 < Φ x₀ := hΦ x₀ hx₀
  have hmono := strictMono_firingTime (a := a) (t₀ := t₀) hΦ hF hx₀
  have hsSup : sSup (closedLoopSol a Φ F x_init t₀ ''
      Set.Ioo (firingTime a Φ F t₀ x₀ n) (firingTime a Φ F t₀ x₀ (n + 1))) = x₀ + F x₀ := by
    refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
      (nonempty_image_closedLoopSol_Ioo hx hΦ hF n) ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      have hle := closedLoopSol_le_postStateSeq_of_mem_Ico ha hx hΦ hF ⟨ht.1.le, ht.2⟩
      rwa [postStateSeq_def, preStateSeq_eq_of_fixedPt hfp n] at hle
    · intro b hb
      have hlt_ft : firingTime a Φ F t₀ x₀ n < firingTime a Φ F t₀ x₀ (n + 1) :=
        hmono (Nat.lt_succ_self n)
      have hlim := tendsto_closedLoopSol_right_firingTime (F := F) hmono n
      rw [postStateSeq_def, preStateSeq_eq_of_fixedPt hfp n] at hlim
      have hmem := Filter.inter_mem (Ioo_mem_nhdsGT hlt_ft) (hlim.eventually (lt_mem_nhds hb))
      have : (𝓝[>] (firingTime a Φ F t₀ x₀ n)).NeBot := nhdsGT_neBot _
      obtain ⟨t, htIoo, ht_gt⟩ := Filter.nonempty_of_mem hmem
      exact ⟨closedLoopSol a Φ F x_init t₀ t, ⟨t, htIoo, rfl⟩, ht_gt⟩
  have hfp_eq : x₀ = oneCycleFixedPt a (Φ x₀) (F x₀) :=
    (fixedPt_returnMap_iff_eq_oneCycleFixedPt ha hT).mp hfp
  have hdiv : x₀ + F x₀ = F x₀ / (1 - Real.exp (a * Φ x₀)) := by
    nth_rw 1 [hfp_eq]
    exact oneCycleFixedPt_add_eq ha hT
  exact ⟨hsSup, hsSup.trans hdiv⟩

/-- Per-period half-open-interval infimum $\inf_{t \in [t_n, t_{n+1})} x(t) = x_*$ and explicit
parameter formula on a $1$-cycle. -/
theorem sInf_closedLoopSol_Ico_of_fixedPt {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (ha : a < 0) (hx : 0 < x_init) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hfp : returnMap a Φ F (initialPreState a x_init t₀) = initialPreState a x_init t₀)
    (n : ℕ) :
    let x₀ := initialPreState a x_init t₀
    sInf (closedLoopSol a Φ F x_init t₀ ''
      Set.Ico (firingTime a Φ F t₀ x₀ n) (firingTime a Φ F t₀ x₀ (n + 1))) = x₀ ∧
    sInf (closedLoopSol a Φ F x_init t₀ ''
      Set.Ico (firingTime a Φ F t₀ x₀ n) (firingTime a Φ F t₀ x₀ (n + 1))) =
      oneCycleFixedPt a (Φ x₀) (F x₀) := by
  intro x₀
  have hx₀ : 0 ≤ x₀ := (initialPreState_pos hx t₀).le
  have hT : 0 < Φ x₀ := hΦ x₀ hx₀
  have hsInf : sInf (closedLoopSol a Φ F x_init t₀ ''
      Set.Ico (firingTime a Φ F t₀ x₀ n) (firingTime a Φ F t₀ x₀ (n + 1))) = x₀ := by
    refine le_antisymm ?_ ?_
    · have hle := csInf_le_csInf
        (bddBelow_image_closedLoopSol_Ico_of_fixedPt ha hx hΦ hF hfp n)
        (nonempty_image_closedLoopSol_Ioo hx hΦ hF n)
        (Set.image_mono Set.Ioo_subset_Ico_self)
      rwa [(sInf_closedLoopSol_Ioo_of_fixedPt ha hx hΦ hF hfp n).1] at hle
    · refine le_csInf (nonempty_image_closedLoopSol_Ico hx hΦ hF n) ?_
      rintro _ ⟨t, ht, rfl⟩
      have hlt := preStateSeq_succ_lt_closedLoopSol_of_mem_Ico ha hx hΦ hF ht
      rw [preStateSeq_eq_of_fixedPt hfp (n + 1)] at hlt
      exact hlt.le
  exact ⟨hsInf, hsInf.trans ((fixedPt_returnMap_iff_eq_oneCycleFixedPt ha hT).mp hfp)⟩

/-- Per-period half-open-interval supremum $\sup_{t \in [t_n, t_{n+1})} x(t) = x_* + \lambda$ and
explicit parameter formula on a $1$-cycle. -/
theorem sSup_closedLoopSol_Ico_of_fixedPt {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (ha : a < 0) (hx : 0 < x_init) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hfp : returnMap a Φ F (initialPreState a x_init t₀) = initialPreState a x_init t₀)
    (n : ℕ) :
    let x₀ := initialPreState a x_init t₀
    sSup (closedLoopSol a Φ F x_init t₀ ''
      Set.Ico (firingTime a Φ F t₀ x₀ n) (firingTime a Φ F t₀ x₀ (n + 1))) = x₀ + F x₀ ∧
    sSup (closedLoopSol a Φ F x_init t₀ ''
      Set.Ico (firingTime a Φ F t₀ x₀ n) (firingTime a Φ F t₀ x₀ (n + 1))) =
      F x₀ / (1 - Real.exp (a * Φ x₀)) := by
  intro x₀
  have hx₀ : 0 ≤ x₀ := (initialPreState_pos hx t₀).le
  have hT : 0 < Φ x₀ := hΦ x₀ hx₀
  have hsSup : sSup (closedLoopSol a Φ F x_init t₀ ''
      Set.Ico (firingTime a Φ F t₀ x₀ n) (firingTime a Φ F t₀ x₀ (n + 1))) = x₀ + F x₀ := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (nonempty_image_closedLoopSol_Ico hx hΦ hF n) ?_
      rintro _ ⟨t, ht, rfl⟩
      have hle := closedLoopSol_le_postStateSeq_of_mem_Ico ha hx hΦ hF ht
      rwa [postStateSeq_def, preStateSeq_eq_of_fixedPt hfp n] at hle
    · have hle := csSup_le_csSup
        (bddAbove_image_closedLoopSol_Ico_of_fixedPt ha hx hΦ hF hfp n)
        (nonempty_image_closedLoopSol_Ioo hx hΦ hF n)
        (Set.image_mono Set.Ioo_subset_Ico_self)
      rwa [(sSup_closedLoopSol_Ioo_of_fixedPt ha hx hΦ hF hfp n).1] at hle
  have hfp_eq : x₀ = oneCycleFixedPt a (Φ x₀) (F x₀) :=
    (fixedPt_returnMap_iff_eq_oneCycleFixedPt ha hT).mp hfp
  have hdiv : x₀ + F x₀ = F x₀ / (1 - Real.exp (a * Φ x₀)) := by
    nth_rw 1 [hfp_eq]
    exact oneCycleFixedPt_add_eq ha hT
  exact ⟨hsSup, hsSup.trans hdiv⟩

/-- Asymptotic `liminf` and `limsup` of `closedLoopSol` on a $1$-cycle:
$\liminf_{t \to \infty} x(t) = x_*$ and $\limsup_{t \to \infty} x(t) = x_* + F(x_*)$. -/
theorem liminf_limsup_closedLoopSol_of_fixedPt {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (ha : a < 0) (hx : 0 < x_init) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hfp : returnMap a Φ F (initialPreState a x_init t₀) = initialPreState a x_init t₀) :
    let x₀ := initialPreState a x_init t₀
    Filter.liminf (closedLoopSol a Φ F x_init t₀) atTop = x₀ ∧
      Filter.limsup (closedLoopSol a Φ F x_init t₀) atTop = x₀ + F x₀ := by
  intro x₀
  have hx₀ : 0 ≤ x₀ := (initialPreState_pos hx t₀).le
  have hT : 0 < Φ x₀ := hΦ x₀ hx₀
  have hmono := strictMono_firingTime (a := a) (t₀ := t₀) hΦ hF hx₀
  have htend_ft : Tendsto (firingTime a Φ F t₀ x₀) atTop atTop := by
    have heq : firingTime a Φ F t₀ x₀ = fun n : ℕ ↦ t₀ + n * Φ x₀ :=
      funext (firingTime_eq_add_mul_of_fixedPt hfp)
    rw [heq]
    exact tendsto_atTop_add_const_left atTop t₀ (tendsto_natCast_atTop_atTop.atTop_mul_const hT)
  have hev_bounds : ∀ᶠ t in atTop,
      x₀ ≤ closedLoopSol a Φ F x_init t₀ t ∧ closedLoopSol a Φ F x_init t₀ t ≤ x₀ + F x₀ := by
    filter_upwards [eventually_ge_atTop t₀] with t ht
    obtain ⟨n, hn⟩ := exists_mem_Ico_firingTime_of_fixedPt (t₀ := t₀) hT hfp ht
    have hlt := preStateSeq_succ_lt_closedLoopSol_of_mem_Ico ha hx hΦ hF hn
    rw [preStateSeq_eq_of_fixedPt hfp (n + 1)] at hlt
    have hle := closedLoopSol_le_postStateSeq_of_mem_Ico ha hx hΦ hF hn
    rw [postStateSeq_def, preStateSeq_eq_of_fixedPt hfp n] at hle
    exact ⟨hlt.le, hle⟩
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (closedLoopSol a Φ F x_init t₀) := by
    rw [IsBoundedUnder, IsBounded]
    exact ⟨x₀, by rw [eventually_map]; exact hev_bounds.mono fun _ h ↦ h.1⟩
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop (closedLoopSol a Φ F x_init t₀) := by
    rw [IsBoundedUnder, IsBounded]
    exact ⟨x₀ + F x₀, by rw [eventually_map]; exact hev_bounds.mono fun _ h ↦ h.2⟩
  refine ⟨le_antisymm ?_ (le_liminf_of_le hbdd_le.isCobounded_ge (hev_bounds.mono fun _ h ↦ h.1)),
    le_antisymm (limsup_le_of_le hbdd_ge.isCobounded_le (hev_bounds.mono fun _ h ↦ h.2)) ?_⟩
  · by_contra! hlt
    set m := (x₀ + Filter.liminf (closedLoopSol a Φ F x_init t₀) atTop) / 2
    have hm1 : x₀ < m := by dsimp only [m]; linarith
    have hm2 : m < Filter.liminf (closedLoopSol a Φ F x_init t₀) atTop := by
      dsimp only [m]; linarith
    have hev_m := eventually_lt_of_lt_liminf hm2 hbdd_ge
    obtain ⟨Tm, hTm⟩ := eventually_atTop.mp hev_m
    obtain ⟨M, hM⟩ := eventually_atTop.mp (tendsto_atTop.mp htend_ft Tm)
    have hlt_M : firingTime a Φ F t₀ x₀ M < firingTime a Φ F t₀ x₀ (M + 1) :=
      hmono (Nat.lt_succ_self M)
    have hlimM := tendsto_closedLoopSol_left_firingTime_succ (F := F) hmono M
    rw [preStateSeq_eq_of_fixedPt hfp (M + 1)] at hlimM
    have hmem := Filter.inter_mem (Ioo_mem_nhdsLT hlt_M) (hlimM.eventually (gt_mem_nhds hm1))
    have : (𝓝[<] (firingTime a Φ F t₀ x₀ (M + 1))).NeBot := nhdsLT_neBot _
    obtain ⟨s, hsIoo, hs_lt⟩ := Filter.nonempty_of_mem hmem
    change closedLoopSol a Φ F x_init t₀ s < m at hs_lt
    have hs_gt := hTm s ((hM M le_rfl).trans hsIoo.1.le)
    linarith
  · refine le_limsup_of_frequently_le ?_ hbdd_le
    rw [Filter.frequently_atTop]
    intro T
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp htend_ft T)
    refine ⟨firingTime a Φ F t₀ x₀ N, hN N le_rfl, ?_⟩
    rw [closedLoopSol_firingTime hmono N, postStateSeq_def, preStateSeq_eq_of_fixedPt hfp N]

/-! ### 5. Corridor-spanning 1-cycles and unique parameter synthesis -/

/-- Corridor-spanning condition for $1$-cycle parameters $(T, \lambda)$ relative to the target
corridor $[x_{\min}^*, x_{\max}^*]$:
$x_{\min}^* = \frac{\lambda \mathrm{e}^{a T}}{1 - \mathrm{e}^{a T}}$ and
$x_{\max}^* = \frac{\lambda}{1 - \mathrm{e}^{a T}}$. -/
def IsCorridorSpanning (a xMin xMax T lam : ℝ) : Prop :=
  xMin = lam * Real.exp (a * T) / (1 - Real.exp (a * T)) ∧
    xMax = lam / (1 - Real.exp (a * T))

/-- Definitional unfolding of `IsCorridorSpanning`. -/
theorem isCorridorSpanning_def (a xMin xMax T lam : ℝ) :
    IsCorridorSpanning a xMin xMax T lam =
      (xMin = lam * Real.exp (a * T) / (1 - Real.exp (a * T)) ∧
        xMax = lam / (1 - Real.exp (a * T))) :=
  (rfl)

@[simp, grind =]
theorem isCorridorSpanning_iff {a xMin xMax T lam : ℝ} :
    IsCorridorSpanning a xMin xMax T lam ↔
      xMin = lam * Real.exp (a * T) / (1 - Real.exp (a * T)) ∧
        xMax = lam / (1 - Real.exp (a * T)) :=
  Iff.rfl

/-- Unique inter-impulse period $T = \frac{\ln x_{\min}^* - \ln x_{\max}^*}{a}$ of the
corridor-spanning $1$-cycle. -/
noncomputable def corridorPeriod (a xMin xMax : ℝ) : ℝ :=
  (Real.log xMin - Real.log xMax) / a

/-- Definitional unfolding of `corridorPeriod`. -/
theorem corridorPeriod_def (a xMin xMax : ℝ) :
    corridorPeriod a xMin xMax = (Real.log xMin - Real.log xMax) / a :=
  (rfl)

/-- For $a < 0$ and $0 < x_{\min}^* < x_{\max}^*$, `corridorPeriod a xMin xMax` is strictly
positive. -/
theorem corridorPeriod_pos {a xMin xMax : ℝ}
    (ha : a < 0) (hxMin : 0 < xMin) (hcorr : xMin < xMax) :
    0 < corridorPeriod a xMin xMax := by
  rw [corridorPeriod_def]
  have hlog : Real.log xMin - Real.log xMax < 0 :=
    sub_neg.mpr (Real.log_lt_log hxMin hcorr)
  exact div_pos_of_neg_of_neg hlog ha

/-- Unique impulse weight $\lambda = x_{\max}^* - x_{\min}^*$ of the corridor-spanning $1$-cycle. -/
noncomputable def corridorWeight (xMin xMax : ℝ) : ℝ :=
  xMax - xMin

/-- Definitional unfolding of `corridorWeight`. -/
theorem corridorWeight_def (xMin xMax : ℝ) :
    corridorWeight xMin xMax = xMax - xMin :=
  (rfl)

/-- For $x_{\min}^* < x_{\max}^*$, `corridorWeight xMin xMax` is strictly positive. -/
theorem corridorWeight_pos {xMin xMax : ℝ} (hcorr : xMin < xMax) :
    0 < corridorWeight xMin xMax :=
  sub_pos.mpr hcorr

/-- Evaluating `oneCycleFixedPt` at `(corridorPeriod a xMin xMax, corridorWeight xMin xMax)`
recovers the lower corridor bound $x_{\min}^*$. -/
theorem oneCycleFixedPt_corridorPeriod_corridorWeight {a xMin xMax : ℝ}
    (ha : a < 0) (hxMin : 0 < xMin) (hcorr : xMin < xMax) :
    oneCycleFixedPt a (corridorPeriod a xMin xMax) (corridorWeight xMin xMax) = xMin := by
  have hxMax : 0 < xMax := hxMin.trans hcorr
  rw [oneCycleFixedPt_def, corridorPeriod_def, corridorWeight_def]
  have haT : a * ((Real.log xMin - Real.log xMax) / a) = Real.log (xMin / xMax) := by
    rw [mul_div_cancel₀ _ ha.ne, ← Real.log_div hxMin.ne' hxMax.ne']
  rw [haT, Real.exp_log (div_pos hxMin hxMax)]
  have hne : xMax - xMin ≠ 0 := sub_ne_zero.mpr hcorr.ne'
  field_simp [hxMax.ne', hne]

/-- Unique solvability of the corridor-spanning parameter equations: for $a < 0$ and
$0 < x_{\min}^* < x_{\max}^*$, `IsCorridorSpanning a xMin xMax T lam` holds if and only if
$T = \mathrm{corridorPeriod}\; a\; x_{\min}^*\; x_{\max}^*$ and
$\lambda = \mathrm{corridorWeight}\; x_{\min}^*\; x_{\max}^*$. -/
theorem isCorridorSpanning_iff_eq {a xMin xMax T lam : ℝ}
    (ha : a < 0) (hxMin : 0 < xMin) (hcorr : xMin < xMax) :
    IsCorridorSpanning a xMin xMax T lam ↔
      T = corridorPeriod a xMin xMax ∧ lam = corridorWeight xMin xMax := by
  have hxMax : 0 < xMax := hxMin.trans hcorr
  rw [isCorridorSpanning_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hden : 1 - Real.exp (a * T) ≠ 0 := by
      intro hd
      rw [hd, div_zero] at h2
      linarith
    have hxMin_eq : xMin = xMax * Real.exp (a * T) := by
      rw [h1, mul_div_right_comm, ← h2]
    have hexp : Real.exp (a * T) = xMin / xMax := by
      rw [eq_div_iff hxMax.ne', mul_comm]
      exact hxMin_eq.symm
    have hlam : lam = corridorWeight xMin xMax := by
      rw [corridorWeight_def]
      have hmul : lam = xMax * (1 - Real.exp (a * T)) := ((eq_div_iff hden).mp h2).symm
      rw [hmul, hexp]
      field_simp [hxMax.ne']
    have hT : T = corridorPeriod a xMin xMax := by
      rw [corridorPeriod_def, eq_div_iff ha.ne, mul_comm, ← Real.log_div hxMin.ne' hxMax.ne',
        ← hexp, Real.log_exp]
    exact ⟨hT, hlam⟩
  · rintro ⟨rfl, rfl⟩
    have hfp := oneCycleFixedPt_corridorPeriod_corridorWeight ha hxMin hcorr
    rw [oneCycleFixedPt_def] at hfp
    refine ⟨hfp.symm, ?_⟩
    have hTpos := corridorPeriod_pos ha hxMin hcorr
    have hadd := oneCycleFixedPt_add_eq (lam := corridorWeight xMin xMax) ha hTpos
    rw [oneCycleFixedPt_corridorPeriod_corridorWeight ha hxMin hcorr] at hadd
    rw [corridorWeight_def] at hadd ⊢
    linarith

/-- Existence and uniqueness of the corridor-spanning $1$-cycle parameter pair $(T, \lambda)$ for
any $a < 0$ and $0 < x_{\min}^* < x_{\max}^*$. -/
theorem existsUnique_isCorridorSpanning {a xMin xMax : ℝ}
    (ha : a < 0) (hxMin : 0 < xMin) (hcorr : xMin < xMax) :
    ∃! p : ℝ × ℝ, IsCorridorSpanning a xMin xMax p.1 p.2 := by
  refine ⟨(corridorPeriod a xMin xMax, corridorWeight xMin xMax),
    (isCorridorSpanning_iff_eq ha hxMin hcorr).mpr ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨T, lam⟩ hp
  obtain ⟨rfl, rfl⟩ := (isCorridorSpanning_iff_eq ha hxMin hcorr).mp hp
  rfl

/-- Concrete closed-loop counterexample to the sign-swapped corridor inequality printed on line 184
of `root.tex`: for any $a < 0$ and $0 < x_{\min}^* < x_{\max}^*$, constant modulation functions
$\Phi \equiv \mathrm{corridorPeriod}\; a\; x_{\min}^*\; x_{\max}^*$ and
$F \equiv \mathrm{corridorWeight}\; x_{\min}^*\; x_{\max}^*$ satisfy all standing continuity,
local Lipschitz, and positivity bounds, generate a genuine closed-loop $1$-cycle utilizing the full
corridor ($\liminf = x_{\min}^*$, $\limsup = x_{\max}^*$), satisfy the repaired compatibility
bounds, and refute the printed upper inequality
$x_{\max}^* \le \frac{F_2}{1 - \mathrm{e}^{-a \Phi_1}}$. -/
theorem exists_closedLoopSol_tight_corridor_not_printed_bound {a xMin xMax : ℝ}
    (ha : a < 0) (hxMin : 0 < xMin) (hcorr : xMin < xMax) :
    ∃ (Φ₁ Φ₂ F₁ F₂ : ℝ) (Φ F : ℝ → ℝ),
      0 < Φ₁ ∧ (∀ x ≥ 0, Φ x ∈ Set.Icc Φ₁ Φ₂) ∧
      0 < F₁ ∧ (∀ x ≥ 0, F x ∈ Set.Icc F₁ F₂) ∧
      LocallyLipschitzOn (Set.Ici 0) Φ ∧ LocallyLipschitzOn (Set.Ici 0) F ∧
      Filter.liminf (closedLoopSol a Φ F xMin 0) atTop = xMin ∧
      Filter.limsup (closedLoopSol a Φ F xMin 0) atTop = xMax ∧
      (F₁ / (Real.exp (-a * Φ₂) - 1) ≤ xMin ∧
        xMin < xMax ∧
        xMax ≤ F₂ / (1 - Real.exp (a * Φ₁))) ∧
      ¬ xMax ≤ F₂ / (1 - Real.exp (-a * Φ₁)) := by
  let T := corridorPeriod a xMin xMax
  let lam := corridorWeight xMin xMax
  have hT : 0 < T := corridorPeriod_pos ha hxMin hcorr
  have hlam : 0 < lam := corridorWeight_pos hcorr
  let Φ : ℝ → ℝ := fun _ ↦ T
  let F : ℝ → ℝ := fun _ ↦ lam
  have hΦ_mem : ∀ x ≥ 0, Φ x ∈ Set.Icc T T := fun _ _ ↦ ⟨le_rfl, le_rfl⟩
  have hF_mem : ∀ x ≥ 0, F x ∈ Set.Icc lam lam := fun _ _ ↦ ⟨le_rfl, le_rfl⟩
  have hfp_val : oneCycleFixedPt a T lam = xMin :=
    oneCycleFixedPt_corridorPeriod_corridorWeight ha hxMin hcorr
  have hfp : returnMap a Φ F (initialPreState a xMin 0) = initialPreState a xMin 0 := by
    rw [initialPreState_zero_right, ← hfp_val]
    exact returnMap_oneCycleFixedPt_eq ha hT rfl rfl
  have hlim := liminf_limsup_closedLoopSol_of_fixedPt (t₀ := 0)
    ha hxMin (fun _ _ ↦ hT) (fun _ _ ↦ hlam) hfp
  dsimp only at hlim
  rw [initialPreState_zero_right] at hlim
  have hlim_sup : Filter.limsup (closedLoopSol a Φ F xMin 0) atTop = xMax := by
    rw [hlim.2]
    dsimp only [F, lam]
    rw [corridorWeight_def]
    linarith
  have hΦ_lip : LocallyLipschitzOn (Set.Ici 0) Φ := fun _ _ ↦
    ⟨0, Set.univ, Filter.univ_mem, (LipschitzWith.const T).lipschitzOnWith⟩
  have hF_lip : LocallyLipschitzOn (Set.Ici 0) F := fun _ _ ↦
    ⟨0, Set.univ, Filter.univ_mem, (LipschitzWith.const lam).lipschitzOnWith⟩
  refine ⟨T, T, lam, lam, Φ, F, hT, hΦ_mem, hlam, hF_mem, hΦ_lip, hF_lip,
    hlim.1, hlim_sup,
    corridor_bounds_of_tight_steadyState ha hT hΦ_mem hlam hF_mem hxMin hcorr hlim.1 hlim_sup,
    not_printed_corridor_upper_bound ha hT hlam (hxMin.trans hcorr)⟩

end Papers.arxiv_2604_01959.ImpulsiveCorridor
