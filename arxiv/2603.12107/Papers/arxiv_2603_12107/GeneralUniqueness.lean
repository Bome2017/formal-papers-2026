module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor D Olson, Timothy C Reluga, "Social
   Distancing Equilibria in Games under Conventional SI Dynamics", arXiv:2603.12107 (v3),
   https://arxiv.org/abs/2603.12107. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12107.DelayEquilibrium
public import Papers.arxiv_2603_12107.PontryaginSetup

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp

/-!
# Shooting Uniqueness of General Nash Equilibria

Formalization of Section 6 of Connor D. Olson and Timothy C. Reluga, *"Social Distancing Equilibria
in Games under Conventional SI Dynamics"* (`arXiv:2603.12107v3`), under standard Lean axioms.

## Main declarations

- `zeroPhaseCrossingTime`, `transitionTime`, `zeroPhaseCrossingTime_strictAntiOn`,
  `transitionTime_strictAntiOn`, `lemma_si1_min_strictAntiOn`: single-phase crossing times and
  strict monotonicity with respect to `Φ₀` (Lemma 3).
- `lemma_si2_terminal_time_eq`, `lemma_si2_strictAnti`, `lemma_si3_terminal_time_eq`,
  `twoPhaseTerminalTime`, `hasDerivAt_twoPhase_terminal_time`, `twoPhaseTerminalTime_strictMono`:
  exact terminal-time formulas and strict monotonicity across the `c = 1/m` and two-phase regimes
  (Lemmas 4 and 5).
- `shootingTerminalTime`, `shootingTerminalTime_strictAntiOn`, `shootingTerminalTime_continuousOn`,
  `exists_unique_shootingTerminalTime`, `shootingTerminalTime_eq_iff_bvp`,
  `unique_decisionPotentialBVP`: bijective shooting map from `Φ₀ ∈ (0, I₀]` onto `[0, ∞)` and
  global uniqueness of the decision-potential BVP.
- `unique_sisdg_nash_equilibrium`, `exists_sisdg_nash_equilibrium_delayStrategy`,
  `isDecisionPotentialBVP_implies_subgamePerfect_nash`,
  `exists_subgamePerfect_sisdg_nash_delayStrategy`,
  `delayEquilibriumDuration_satisfies_three_regimes`,
  `unique_sisdg_nash_equilibrium_delayEquilibriumDuration`,
  `exists_sisdg_nash_equilibrium_delayEquilibriumDuration`,
  `exists_subgamePerfect_sisdg_nash_delayEquilibriumDuration`: full-game Nash and subgame-perfect
  Nash uniqueness theorems identifying every Nash equilibrium off a finite set with the closed-form
  Lambert `W₀` two-phase delay strategy.
- `IsDecisionPotentialSolution.min_deriv_le`, `section6_phi_deriv_lower_bound_erratum_witness`:
  sharp uniform derivative lower bound `min Φ₀ (I₀ / m)` and sharpness counterexample showing
  `min Φ₀ (1 / m)` fails when `I₀ < 1`.
- `terminal_time_of_init_potential`, `terminal_time_boundary_agreement`,
  `section6_corollary_zero_phase_erratum_witness`, `sisdg_main_theorems_nonvacuous`: corrected
  Section 6 Corollary 7 formulas, boundary agreement, `1 / (Φ₀ * I₀)` counterexample witness, and
  unconditional interior non-vacuity witness for the main DSISDG theorems.

## Source correspondence

`arXiv:2603.12107v3`, Section 6 (`main.tex:1065-1337`):
- Opening monotonicity/finite-time argument (`main.tex:1071-1072`):
  `IsDecisionPotentialSolution.min_deriv_le`.
- Lemma 3 (Eqs. (39)–(41), `main.tex:1111-1148`), Lemma 4 (Eq. (43), `main.tex:1157-1180`), and
  Lemma 5 (Eq. (45), `main.tex:1188-1222`, with implicit ODE hypotheses made explicit):
  `zeroPhaseCrossingTime`, `transitionTime`, `lemma_si1_min_strictAntiOn`,
  `lemma_si2_terminal_time_eq`, `lemma_si3_terminal_time_eq`, `hasDerivAt_twoPhase_terminal_time`.
- Theorem 6 (including full-game Nash characterization via Pontryagin necessity and sufficiency,
  plus non-vacuity witness, `main.tex:1226-1292`): `unique_decisionPotentialBVP`,
  `unique_sisdg_nash_equilibrium`, `unique_sisdg_nash_equilibrium_delayEquilibriumDuration`,
  `exists_sisdg_nash_equilibrium_delayEquilibriumDuration`,
  `exists_subgamePerfect_sisdg_nash_delayEquilibriumDuration`, `sisdg_main_theorems_nonvacuous`.
- Corollary 7 (`main.tex:1300-1312`): `terminal_time_of_init_potential`,
  `terminal_time_boundary_agreement`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2603_12107

private lemma continuous_thresholdRisk' (m : ℝ) : Continuous (thresholdRisk m) := by
  rw [thresholdRisk_def]; fun_prop

private lemma continuousOn_if_le_set {s : Set ℝ} {f g p q : ℝ → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hp : ContinuousOn p s) (hq : ContinuousOn q s)
    (hfg : ∀ x ∈ s, p x = q x → f x = g x) :
    ContinuousOn (fun x ↦ if p x ≤ q x then f x else g x) s :=
  continuousOn_iff_continuous_domRestrict.mpr
    (continuous_if_le hp.domRestrict hq.domRestrict
      hf.domRestrict.continuousOn hg.domRestrict.continuousOn
      fun x heq ↦ hfg x.1 x.2 heq)

private lemma logistic_den_pos' {I₀ : ℝ} (hI₀ : I₀ ∈ Icc 0 1) (u : ℝ) :
    0 < I₀ + (1 - I₀) * Real.exp (-u) := by
  have hexp : 0 < Real.exp (-u) := Real.exp_pos (-u)
  rcases hI₀.1.eq_or_lt with rfl | hpos
  · simpa using hexp
  · nlinarith [hI₀.2]

private lemma logisticPrevalence_pos' {I₀ : ℝ} (hI₀ : I₀ ∈ Ioc 0 1) (u : ℝ) :
    0 < logisticPrevalence I₀ u := by
  rw [logisticPrevalence_apply]
  exact div_pos hI₀.1 (logistic_den_pos' ⟨hI₀.1.le, hI₀.2⟩ u)

/-! ### 1. Shooting Monotonicity Lemmas (Lemmas 3, 4, 5) -/

section ShootingMonotonicity

/-- Single-phase zero-control terminal crossing time `t*(I₀, Φ₀) = log (1 / Φ₀ - (1 - I₀) / I₀)`
at which `Φ₀ e^{t*} = I(t*)` when `Φ₀ ∈ (0, I₀]`. -/
noncomputable def zeroPhaseCrossingTime (I₀ Φ₀ : ℝ) : ℝ :=
  Real.log (1 / Φ₀ - (1 - I₀) / I₀)
/-- Definitional equality for `zeroPhaseCrossingTime`. -/
theorem zeroPhaseCrossingTime_def (I₀ : ℝ) :
    zeroPhaseCrossingTime I₀ = fun Φ₀ ↦ Real.log (1 / Φ₀ - (1 - I₀) / I₀) := by rfl
/-- Pointwise evaluation of `zeroPhaseCrossingTime`. -/
@[simp, grind =] theorem zeroPhaseCrossingTime_apply (I₀ Φ₀ : ℝ) :
    zeroPhaseCrossingTime I₀ Φ₀ = Real.log (1 / Φ₀ - (1 - I₀) / I₀) := by rfl

/-- Transition time `τ(m, Φ₀) = -log (m * Φ₀)` at which `Φ₀ e^τ = 1 / m` when
`Φ₀ ∈ (0, 1 / m]`. -/
noncomputable def transitionTime (m Φ₀ : ℝ) : ℝ :=
  -Real.log (m * Φ₀)
/-- Definitional equality for `transitionTime`. -/
theorem transitionTime_def (m : ℝ) :
    transitionTime m = fun Φ₀ ↦ -Real.log (m * Φ₀) := by rfl
/-- Pointwise evaluation of `transitionTime`. -/
@[simp, grind =] theorem transitionTime_apply (m Φ₀ : ℝ) :
    transitionTime m Φ₀ = -Real.log (m * Φ₀) := by rfl

private lemma zeroPhase_arg_pos {I₀ Φ₀ : ℝ} (hI₀ : I₀ ∈ Ioc 0 1) (hΦ₀ : Φ₀ ∈ Ioc 0 I₀) :
    0 < 1 / Φ₀ - (1 - I₀) / I₀ := by
  have h1 : 1 / I₀ ≤ 1 / Φ₀ := one_div_le_one_div_of_le hΦ₀.1 hΦ₀.2
  have h2 : (1 - I₀) / I₀ = 1 / I₀ - 1 := by field_simp [hI₀.1.ne']
  linarith

/-- At `Φ₀ = I₀ > 0`, `zeroPhaseCrossingTime I₀ I₀ = 0`. -/
theorem zeroPhaseCrossingTime_self {I₀ : ℝ} (hI₀ : 0 < I₀) :
    zeroPhaseCrossingTime I₀ I₀ = 0 := by
  rw [zeroPhaseCrossingTime_apply, show 1 / I₀ - (1 - I₀) / I₀ = 1 by field_simp [hI₀.ne']; ring,
    Real.log_one]

/-- Along `c* = 0`, `Φ₀ * exp t = logisticPrevalence I₀ t` holds for `t ∈ ℝ` if and only if
`t = zeroPhaseCrossingTime I₀ Φ₀` (`I₀ ∈ (0, 1]`, `Φ₀ ∈ (0, I₀]`). -/
theorem exp_mul_eq_logisticPrevalence_iff {I₀ Φ₀ t : ℝ} (hI₀ : I₀ ∈ Ioc 0 1)
    (hΦ₀ : Φ₀ ∈ Ioc 0 I₀) :
    Φ₀ * Real.exp t = logisticPrevalence I₀ t ↔ t = zeroPhaseCrossingTime I₀ Φ₀ := by
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hden_pos : 0 < I₀ * Real.exp t + (1 - I₀) := by nlinarith [hI₀.1, hI₀.2, hexp_pos]
  have hden2_pos : 0 < I₀ + (1 - I₀) * Real.exp (-t) :=
    logistic_den_pos' ⟨hI₀.1.le, hI₀.2⟩ t
  have hlog_eq : logisticPrevalence I₀ t = I₀ * Real.exp t / (I₀ * Real.exp t + (1 - I₀)) := by
    rw [logisticPrevalence_apply]
    have hexp_inv : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    field_simp [hden_pos.ne', hden2_pos.ne']
    calc I₀ * (I₀ * Real.exp t + (1 - I₀))
        = I₀ * (I₀ * Real.exp t) + I₀ * (1 - I₀) * 1 := by ring
      _ = I₀ * (I₀ * Real.exp t) + I₀ * (1 - I₀) * (Real.exp (-t) * Real.exp t) := by
            rw [hexp_inv]
      _ = I₀ * (I₀ + (1 - I₀) * Real.exp (-t)) * Real.exp t := by ring
  rw [hlog_eq, eq_div_iff hden_pos.ne']
  have hid : Φ₀ * Real.exp t * (I₀ * Real.exp t + (1 - I₀)) - I₀ * Real.exp t =
      (I₀ * Real.exp t) * (Φ₀ * (Real.exp t + (1 - I₀) / I₀) - 1) := by
    field_simp [hI₀.1.ne']
  have harg : 0 < 1 / Φ₀ - (1 - I₀) / I₀ := zeroPhase_arg_pos hI₀ hΦ₀
  constructor
  · intro h
    have hmul0 : (I₀ * Real.exp t) * (Φ₀ * (Real.exp t + (1 - I₀) / I₀) - 1) = 0 := by linarith
    have hfac : Φ₀ * (Real.exp t + (1 - I₀) / I₀) - 1 = 0 :=
      (mul_eq_zero.mp hmul0).resolve_left (mul_pos hI₀.1 hexp_pos).ne'
    have hexp_eq : Real.exp t = 1 / Φ₀ - (1 - I₀) / I₀ := by
      have : Φ₀ * Real.exp t = 1 - Φ₀ * ((1 - I₀) / I₀) := by linarith
      field_simp [hΦ₀.1.ne', hI₀.1.ne'] at this ⊢; linarith
    rw [zeroPhaseCrossingTime_apply, ← hexp_eq, Real.log_exp]
  · rintro rfl
    rw [zeroPhaseCrossingTime_apply, Real.exp_log harg]
    have hfac : Φ₀ * (1 / Φ₀ - (1 - I₀) / I₀ + (1 - I₀) / I₀) - 1 = 0 := by
      field_simp [hΦ₀.1.ne']; ring
    have hmul0 : (I₀ * (1 / Φ₀ - (1 - I₀) / I₀)) *
        (Φ₀ * (1 / Φ₀ - (1 - I₀) / I₀ + (1 - I₀) / I₀) - 1) = 0 :=
      mul_eq_zero.mpr (Or.inr hfac)
    rw [zeroPhaseCrossingTime_apply, Real.exp_log harg] at hid
    linarith

/-- `zeroPhaseCrossingTime I₀` is strictly decreasing on `(0, I₀]`. -/
theorem zeroPhaseCrossingTime_strictAntiOn {I₀ : ℝ} (hI₀ : I₀ ∈ Ioc 0 1) :
    StrictAntiOn (zeroPhaseCrossingTime I₀) (Ioc 0 I₀) := by
  intro Φ₁ hΦ₁ Φ₂ hΦ₂ hlt
  rw [zeroPhaseCrossingTime_apply, zeroPhaseCrossingTime_apply]
  exact Real.log_lt_log (zeroPhase_arg_pos hI₀ hΦ₂)
    (sub_lt_sub_right (one_div_lt_one_div_of_lt hΦ₁.1 hlt) _)

/-- `zeroPhaseCrossingTime I₀ Φ₀` is nonnegative for `Φ₀ ∈ (0, I₀]`. -/
theorem zeroPhaseCrossingTime_nonneg {I₀ Φ₀ : ℝ} (hI₀ : I₀ ∈ Ioc 0 1) (hΦ₀ : Φ₀ ∈ Ioc 0 I₀) :
    0 ≤ zeroPhaseCrossingTime I₀ Φ₀ := by
  rcases hΦ₀.2.eq_or_lt with rfl | hlt
  · exact (zeroPhaseCrossingTime_self hI₀.1).ge
  · rw [← zeroPhaseCrossingTime_self hI₀.1]
    exact (zeroPhaseCrossingTime_strictAntiOn hI₀ hΦ₀ ⟨hI₀.1, le_rfl⟩ hlt).le

/-- `transitionTime m` is strictly decreasing on `(0, ∞)`. -/
theorem transitionTime_strictAntiOn {m : ℝ} (hm : 0 < m) :
    StrictAntiOn (transitionTime m) (Ioi 0) := by
  intro Φ₁ hΦ₁ Φ₂ hΦ₂ hlt
  rw [transitionTime_apply, transitionTime_apply]
  exact neg_lt_neg (Real.log_lt_log (mul_pos hm hΦ₁) (mul_lt_mul_of_pos_left hlt hm))

/-- `transitionTime m Φ₀` is nonnegative for `0 < Φ₀ ≤ 1 / m`. -/
theorem transitionTime_nonneg {m Φ₀ : ℝ} (hm : 0 < m) (hΦ₀ : 0 < Φ₀) (hle : Φ₀ ≤ 1 / m) :
    0 ≤ transitionTime m Φ₀ := by
  rw [transitionTime_apply, neg_nonneg]
  exact Real.log_nonpos (mul_pos hm hΦ₀).le (by linarith [(le_div_iff₀ hm).mp hle])

/-- **Lemma 3 (`main.tex:1111-1117`)**: for `0 < Φ₀ < min I₀ (1 / m)` (`I₀ ∈ (0, 1]`, `m > 0`),
`min (zeroPhaseCrossingTime I₀ Φ₀) (transitionTime m Φ₀)` is strictly decreasing in `Φ₀`. -/
theorem lemma_si1_min_strictAntiOn {m I₀ : ℝ} (hm : 0 < m) (hI₀ : I₀ ∈ Ioc 0 1) :
    StrictAntiOn (fun Φ₀ ↦ min (zeroPhaseCrossingTime I₀ Φ₀) (transitionTime m Φ₀))
      (Ioo 0 (min I₀ (1 / m))) := by
  intro Φ₁ hΦ₁ Φ₂ hΦ₂ hlt
  have h₁ := zeroPhaseCrossingTime_strictAntiOn hI₀
    ⟨hΦ₁.1, hΦ₁.2.le.trans (min_le_left _ _)⟩ ⟨hΦ₂.1, hΦ₂.2.le.trans (min_le_left _ _)⟩ hlt
  have h₂ := transitionTime_strictAntiOn hm hΦ₁.1 hΦ₂.1 hlt
  exact lt_min (lt_of_le_of_lt (min_le_left _ _) h₁) (lt_of_le_of_lt (min_le_right _ _) h₂)

/-- **Lemma 4 (`main.tex:1157-1164`)**: if `(I, Φ, c)` solves `IsDecisionPotentialBVP` on
`[0, t_f]` (`t_f ≥ 0`, `m > 0`, `I₀ ∈ (0, 1]`) with `1 / m ≤ Φ 0`, then
`t_f = m * (I₀ - Φ 0) / I₀`. -/
theorem lemma_si2_terminal_time_eq {m t_f I₀ : ℝ} {I Φ c : ℝ → ℝ} (hm : 0 < m) (htf : 0 ≤ t_f)
    (hI₀ : I₀ ∈ Ioc 0 1) (hbvp : IsDecisionPotentialBVP m t_f I₀ I Φ c)
    (hge : 1 / m ≤ Φ 0) :
    t_f = m * (I₀ - Φ 0) / I₀ := by
  obtain ⟨hsol, hterm⟩ := isDecisionPotentialBVP_iff.mp hbvp
  have hΦ₀_pos : 0 < Φ 0 := (div_pos zero_lt_one hm).trans_le hge
  obtain ⟨_, _, hΦ_mono, _⟩ := hsol.pos_and_strictMonoOn hm htf hI₀ hΦ₀_pos
  have hc_inv : ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ), c t = 1 / m := by
    obtain ⟨_, _, _, _, _, _, _, F, hF⟩ := isDecisionPotentialSolution_iff.mp hsol
    refine ⟨F, fun t ht ↦ ?_⟩
    have hΦ_gt : 1 / m < Φ t :=
      lt_of_le_of_lt hge (hΦ_mono ⟨le_rfl, htf⟩ (Ioo_subset_Icc_self ht.1) ht.1.1)
    rcases inBestResponseControlSet_iff.mp (hF t ht).1 with ⟨hlt, _⟩ | ⟨heq, _⟩ | ⟨_, hinv⟩ <;>
      [linarith; linarith; exact hinv]
  have hI_const : I t_f = I₀ := by
    obtain ⟨hI_init, _, _, hI_cont, _, _, _, F₁, hF₁⟩ := isDecisionPotentialSolution_iff.mp hsol
    obtain ⟨F₂, hF₂⟩ := hc_inv
    have hconst := eq_of_hasDerivAt_zero_off_finset (F := F₁ ∪ F₂) htf hI_cont fun t ht ↦ by
      have ht₁ : t ∉ (F₁ : Set ℝ) := fun h ↦ ht.2 (by simp [Finset.mem_coe.mp h])
      have ht₂ : t ∉ (F₂ : Set ℝ) := fun h ↦ ht.2 (by simp [Finset.mem_coe.mp h])
      obtain ⟨_, hId, _⟩ := hF₁ t ⟨ht.1, ht₁⟩
      rw [hF₂ t ⟨ht.1, ht₂⟩, thresholdRisk_apply, mul_one_div_cancel hm.ne', sub_self, max_self,
        zero_mul, zero_mul] at hId
      exact hId
    rw [hconst t_f ⟨htf, le_rfl⟩, hI_init]
  have hΦ_eq := decisionPotential_const_inv_efficiency hm le_rfl htf le_rfl hsol hc_inv
  rw [(isDecisionPotentialSolution_iff.mp hsol).1, hterm, hI_const, sub_zero] at hΦ_eq
  field_simp [hm.ne', hI₀.1.ne'] at hΦ_eq ⊢
  linarith

/-- `Φ₀ ↦ m * (I₀ - Φ₀) / I₀` is strictly decreasing for `m > 0` and `I₀ > 0`. -/
theorem lemma_si2_strictAnti {m I₀ : ℝ} (hm : 0 < m) (hI₀ : 0 < I₀) :
    StrictAnti (fun Φ₀ ↦ m * (I₀ - Φ₀) / I₀) :=
  fun _ _ hlt ↦ div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (sub_lt_sub_left hlt I₀) hm) hI₀

/-- Two-phase terminal time `t_f(m, I₀, τ) = τ + m - 1 / I(τ)` as a function of the switching
time `τ`. -/
noncomputable def twoPhaseTerminalTime (m I₀ τ : ℝ) : ℝ :=
  τ + m - 1 / logisticPrevalence I₀ τ
/-- Definitional equality for `twoPhaseTerminalTime`. -/
theorem twoPhaseTerminalTime_def (m I₀ : ℝ) :
    twoPhaseTerminalTime m I₀ = fun τ ↦ τ + m - 1 / logisticPrevalence I₀ τ := by rfl
/-- Pointwise evaluation of `twoPhaseTerminalTime`. -/
@[simp, grind =] theorem twoPhaseTerminalTime_apply (m I₀ τ : ℝ) :
    twoPhaseTerminalTime m I₀ τ = τ + m - 1 / logisticPrevalence I₀ τ := by rfl

/-- Explicit derivative `d/dτ (τ + m - 1 / I(τ)) = 1 + ((1 - I₀) / I₀) exp (-τ) > 0`. -/
theorem hasDerivAt_twoPhase_terminal_time {m I₀ τ : ℝ} (hI₀ : I₀ ∈ Ioc 0 1) :
    HasDerivAt (twoPhaseTerminalTime m I₀) (1 + ((1 - I₀) / I₀) * Real.exp (-τ)) τ := by
  have heq : twoPhaseTerminalTime m I₀ =
      fun x ↦ x + m - (1 + ((1 - I₀) / I₀) * Real.exp (-x)) := by
    ext x; rw [twoPhaseTerminalTime_apply, logisticPrevalence_apply]
    have hden_ne : I₀ + (1 - I₀) * Real.exp (-x) ≠ 0 :=
      (logistic_den_pos' ⟨hI₀.1.le, hI₀.2⟩ x).ne'
    field_simp [hI₀.1.ne', hden_ne]
  rw [heq]
  have hd : HasDerivAt (fun x ↦ x + m - (1 + ((1 - I₀) / I₀) * Real.exp (-x)))
      (1 - ((1 - I₀) / I₀) * (-Real.exp (-τ))) τ :=
    ((hasDerivAt_id τ).add_const m).sub
      ((((hasDerivAt_id τ).neg.exp.congr_deriv (by simp)).const_mul
        ((1 - I₀) / I₀)).const_add 1)
  exact hd.congr_deriv (by ring)

/-- `twoPhaseTerminalTime m I₀` is strictly increasing on `ℝ` for `I₀ ∈ (0, 1]`. -/
theorem twoPhaseTerminalTime_strictMono {m I₀ : ℝ} (hI₀ : I₀ ∈ Ioc 0 1) :
    StrictMono (twoPhaseTerminalTime m I₀) :=
  strictMono_of_deriv_pos fun τ ↦ by
    rw [(hasDerivAt_twoPhase_terminal_time hI₀).deriv]
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (div_nonneg (sub_nonneg.mpr hI₀.2) hI₀.1.le) (Real.exp_pos (-τ)).le)

/-- **Lemma 5 (`main.tex:1188-1193`)**: if `(I, Φ, c)` solves `IsDecisionPotentialBVP` on
`[0, t_f]` with `m > 0`, `I₀ ∈ (0, 1]`, `0 < Φ 0 ≤ 1 / m`, and `transitionTime m (Φ 0) ≤ t_f`,
then `t_f = twoPhaseTerminalTime m I₀ (transitionTime m (Φ 0))`. -/
theorem lemma_si3_terminal_time_eq {m t_f I₀ : ℝ} {I Φ c : ℝ → ℝ} (hm : 0 < m) (htf : 0 ≤ t_f)
    (hI₀ : I₀ ∈ Ioc 0 1) (hbvp : IsDecisionPotentialBVP m t_f I₀ I Φ c)
    (hΦ₀_pos : 0 < Φ 0) (hΦ₀_le : Φ 0 ≤ 1 / m)
    (hτ_le : transitionTime m (Φ 0) ≤ t_f) :
    t_f = twoPhaseTerminalTime m I₀ (transitionTime m (Φ 0)) := by
  let τ := transitionTime m (Φ 0)
  have hτ_le' : -Real.log (m * Φ 0) ≤ t_f := hτ_le
  obtain ⟨hsol, hterm⟩ := isDecisionPotentialBVP_iff.mp hbvp
  have hcan := eq_decisionPotentialSolution hm htf hI₀ hΦ₀_pos hsol
    (exists_decisionPotentialSolution hm htf hI₀ hΦ₀_pos)
  have hτ_canon : (if 1 / m ≤ Φ 0 then 0 else min t_f (-Real.log (m * Φ 0))) = τ := by
    by_cases hge : 1 / m ≤ Φ 0
    · have hΦ_eq : Φ 0 = 1 / m := le_antisymm hΦ₀_le hge
      rw [ite_eq_left hge]; dsimp only [τ, transitionTime]
      rw [hΦ_eq, mul_one_div_cancel hm.ne', Real.log_one, neg_zero]
    · rw [ite_eq_right hge, min_eq_right hτ_le']; rfl
  have hIF := hcan.1 t_f ⟨htf, le_rfl⟩
  rw [hτ_canon] at hIF
  have hI_tf : I t_f = logisticPrevalence I₀ τ := by rw [hIF.1, min_eq_right hτ_le]
  have hΦ_tf : Φ t_f = Φ 0 * Real.exp τ + (logisticPrevalence I₀ τ / m) * (t_f - τ) := by
    rw [hIF.2]; by_cases hle : t_f ≤ τ
    · have h_eq : t_f = τ := le_antisymm hle hτ_le
      rw [ite_eq_left hle, h_eq, sub_self, mul_zero, add_zero]
    · exact ite_eq_right hle
  have hΦτ : Φ 0 * Real.exp τ = 1 / m := by
    dsimp only [τ, transitionTime]
    rw [Real.exp_neg, Real.exp_log (mul_pos hm hΦ₀_pos)]
    field_simp [hm.ne', hΦ₀_pos.ne']
  have hIτ_pos : 0 < logisticPrevalence I₀ τ := logisticPrevalence_pos' hI₀ τ
  have h_eq : 1 / m + (logisticPrevalence I₀ τ / m) * (t_f - τ) = logisticPrevalence I₀ τ := by
    rw [← hΦτ, ← hΦ_tf, hterm, hI_tf]
  rw [twoPhaseTerminalTime_apply]
  have hmul : 1 + logisticPrevalence I₀ τ * (t_f - τ) = m * logisticPrevalence I₀ τ := by
    have h_m : m * (1 / m + logisticPrevalence I₀ τ / m * (t_f - τ)) =
        m * logisticPrevalence I₀ τ := congrArg (m * ·) h_eq
    field_simp [hm.ne'] at h_m; linarith
  have hdiv : (1 + logisticPrevalence I₀ τ * (t_f - τ)) / logisticPrevalence I₀ τ = m :=
    (div_eq_iff hIτ_pos.ne').mpr hmul
  have hsplit : 1 / logisticPrevalence I₀ τ + (t_f - τ) = m := by
    field_simp [hIτ_pos.ne'] at hdiv ⊢; linarith
  change t_f = τ + m - 1 / logisticPrevalence I₀ τ
  linarith

end ShootingMonotonicity

/-! ### 2. Shooting Bijection and Uniqueness of the BVP and Full-Game Nash Equilibrium -/

section GlobalUniqueness

/-- Shooting terminal time `T_f(m, I₀, Φ₀)` as a function of initial decision potential
`Φ₀ ∈ (0, I₀]`. -/
noncomputable def shootingTerminalTime (m I₀ Φ₀ : ℝ) : ℝ :=
  if 1 / m ≤ Φ₀ then m * (I₀ - Φ₀) / I₀
  else if m * (1 - I₀) * Φ₀ ≤ (m - 1) * I₀ then
    twoPhaseTerminalTime m I₀ (transitionTime m Φ₀)
  else zeroPhaseCrossingTime I₀ Φ₀
/-- Definitional equality for `shootingTerminalTime`. -/
theorem shootingTerminalTime_def (m I₀ : ℝ) :
    shootingTerminalTime m I₀ = fun Φ₀ ↦
      if 1 / m ≤ Φ₀ then m * (I₀ - Φ₀) / I₀
      else if m * (1 - I₀) * Φ₀ ≤ (m - 1) * I₀ then
        twoPhaseTerminalTime m I₀ (transitionTime m Φ₀)
      else zeroPhaseCrossingTime I₀ Φ₀ := by rfl
/-- Pointwise evaluation of `shootingTerminalTime`. -/
@[simp, grind =] theorem shootingTerminalTime_apply (m I₀ Φ₀ : ℝ) :
    shootingTerminalTime m I₀ Φ₀ =
      if 1 / m ≤ Φ₀ then m * (I₀ - Φ₀) / I₀
      else if m * (1 - I₀) * Φ₀ ≤ (m - 1) * I₀ then
        twoPhaseTerminalTime m I₀ (transitionTime m Φ₀)
      else zeroPhaseCrossingTime I₀ Φ₀ := by rfl

private lemma crossing_le_transition_iff {m I₀ Φ₀ : ℝ} (hm : 0 < m) (hI₀ : I₀ ∈ Ioc 0 1)
    (hΦ₀ : Φ₀ ∈ Ioc 0 I₀) :
    (zeroPhaseCrossingTime I₀ Φ₀ ≤ transitionTime m Φ₀ ↔
      (m - 1) * I₀ ≤ m * (1 - I₀) * Φ₀) ∧
    (transitionTime m Φ₀ ≤ zeroPhaseCrossingTime I₀ Φ₀ ↔
      m * (1 - I₀) * Φ₀ ≤ (m - 1) * I₀) := by
  have hexp_t : Real.exp (zeroPhaseCrossingTime I₀ Φ₀) = 1 / Φ₀ - (1 - I₀) / I₀ := by
    rw [zeroPhaseCrossingTime_apply, Real.exp_log (zeroPhase_arg_pos hI₀ hΦ₀)]
  have hexp_τ : Real.exp (transitionTime m Φ₀) = 1 / (m * Φ₀) := by
    rw [transitionTime_apply, Real.exp_neg, Real.exp_log (mul_pos hm hΦ₀.1), one_div]
  have hmΦ : 0 < m * Φ₀ := mul_pos hm hΦ₀.1
  have hmul : (1 / Φ₀ - (1 - I₀) / I₀) * (m * Φ₀) =
      m - m * (1 - I₀) * Φ₀ / I₀ := by field_simp [hΦ₀.1.ne', hI₀.1.ne']
  constructor
  · rw [← Real.exp_le_exp, hexp_t, hexp_τ, le_div_iff₀ hmΦ, hmul]
    have h1 : m - 1 ≤ m * (1 - I₀) * Φ₀ / I₀ ↔ (m - 1) * I₀ ≤ m * (1 - I₀) * Φ₀ :=
      le_div_iff₀ hI₀.1
    constructor
    · intro h; exact h1.mp (by linarith)
    · intro h; have := h1.mpr h; linarith
  · rw [← Real.exp_le_exp, hexp_t, hexp_τ, div_le_iff₀ hmΦ, hmul]
    have h1 : m * (1 - I₀) * Φ₀ / I₀ ≤ m - 1 ↔ m * (1 - I₀) * Φ₀ ≤ (m - 1) * I₀ :=
      div_le_iff₀ hI₀.1
    constructor
    · intro h; exact h1.mp (by linarith)
    · intro h; have := h1.mpr h; linarith

private lemma inv_le_logisticPrevalence_transition_iff {m I₀ Φ₀ : ℝ} (hm : 0 < m)
    (hI₀ : I₀ ∈ Ioc 0 1) (hΦ₀ : 0 < Φ₀) :
    1 / m ≤ logisticPrevalence I₀ (transitionTime m Φ₀) ↔
      m * (1 - I₀) * Φ₀ ≤ (m - 1) * I₀ := by
  have hexp : Real.exp (-transitionTime m Φ₀) = m * Φ₀ := by
    rw [transitionTime_apply, neg_neg, Real.exp_log (mul_pos hm hΦ₀)]
  have hden : 0 < I₀ + (1 - I₀) * (m * Φ₀) := by
    have := logistic_den_pos' ⟨hI₀.1.le, hI₀.2⟩ (transitionTime m Φ₀)
    rwa [hexp] at this
  rw [logisticPrevalence_apply, hexp, div_le_div_iff₀ hm hden, one_mul]
  constructor <;> intro h <;> linarith

private lemma twoPhaseTerminalTime_at_inv_eff {m I₀ : ℝ} (hm : 0 < m) (hI₀ : I₀ ∈ Ioc 0 1) :
    twoPhaseTerminalTime m I₀ (transitionTime m (1 / m)) = m * (I₀ - 1 / m) / I₀ := by
  rw [transitionTime_apply, mul_one_div_cancel hm.ne', Real.log_one, neg_zero,
    twoPhaseTerminalTime_apply, logisticPrevalence_zero, zero_add]
  field_simp [hm.ne', hI₀.1.ne']

private lemma twoPhaseTerminalTime_at_boundary {m I₀ Φ₀ : ℝ} (hm : 0 < m) (hI₀ : I₀ ∈ Ioc 0 1)
    (hΦ₀ : Φ₀ ∈ Ioc 0 I₀) (heq : m * (1 - I₀) * Φ₀ = (m - 1) * I₀) :
    twoPhaseTerminalTime m I₀ (transitionTime m Φ₀) = zeroPhaseCrossingTime I₀ Φ₀ := by
  have hle₁ := (crossing_le_transition_iff hm hI₀ hΦ₀).1.mpr heq.ge
  have hle₂ := (crossing_le_transition_iff hm hI₀ hΦ₀).2.mpr heq.le
  have ht_eq : transitionTime m Φ₀ = zeroPhaseCrossingTime I₀ Φ₀ := le_antisymm hle₂ hle₁
  have hI_eq : logisticPrevalence I₀ (transitionTime m Φ₀) = 1 / m := by
    apply le_antisymm
    · have hexp : Real.exp (-transitionTime m Φ₀) = m * Φ₀ := by
        rw [transitionTime_apply, neg_neg, Real.exp_log (mul_pos hm hΦ₀.1)]
      have hden : 0 < I₀ + (1 - I₀) * (m * Φ₀) := by
        have := logistic_den_pos' ⟨hI₀.1.le, hI₀.2⟩ (transitionTime m Φ₀)
        rwa [hexp] at this
      rw [logisticPrevalence_apply, hexp, div_le_div_iff₀ hden hm, one_mul]; linarith
    · exact (inv_le_logisticPrevalence_transition_iff hm hI₀ hΦ₀.1).mpr heq.le
  rw [twoPhaseTerminalTime_apply, ht_eq, ← ht_eq, hI_eq, one_div_one_div, add_sub_cancel_right]

/-- At `Φ₀ = I₀`, `shootingTerminalTime m I₀ I₀ = 0`. -/
theorem shootingTerminalTime_self {m I₀ : ℝ} (hm : 0 < m) (hI₀ : I₀ ∈ Ioc 0 1) :
    shootingTerminalTime m I₀ I₀ = 0 := by
  rw [shootingTerminalTime_apply]
  split_ifs with h₁ h₂
  · simp
  · exfalso
    have hmul : m * (1 - I₀) * I₀ - (m - 1) * I₀ = I₀ * (1 - m * I₀) := by ring
    have hlt : m * I₀ < 1 := by linarith [(lt_div_iff₀ hm).mp (not_le.mp h₁)]
    nlinarith [hI₀.1]
  · exact zeroPhaseCrossingTime_self hI₀.1

/-- `shootingTerminalTime m I₀` is nonnegative on `(0, I₀]`. -/
theorem shootingTerminalTime_nonneg {m I₀ Φ₀ : ℝ} (hm : 0 < m) (hI₀ : I₀ ∈ Ioc 0 1)
    (hΦ₀ : Φ₀ ∈ Ioc 0 I₀) : 0 ≤ shootingTerminalTime m I₀ Φ₀ := by
  rw [shootingTerminalTime_apply]
  split_ifs with h₁ h₂
  · exact div_nonneg (mul_nonneg hm.le (sub_nonneg.mpr hΦ₀.2)) hI₀.1.le
  · have hτ_nn : 0 ≤ transitionTime m Φ₀ :=
      transitionTime_nonneg hm hΦ₀.1 (not_le.mp h₁).le
    have hIτ_ge : 1 / m ≤ logisticPrevalence I₀ (transitionTime m Φ₀) :=
      (inv_le_logisticPrevalence_transition_iff hm hI₀ hΦ₀.1).mpr h₂
    have hinv_le : 1 / logisticPrevalence I₀ (transitionTime m Φ₀) ≤ m := by
      rw [div_le_iff₀ (logisticPrevalence_pos' hI₀ _)]
      have := mul_le_mul_of_nonneg_left hIτ_ge hm.le; rwa [mul_one_div_cancel hm.ne'] at this
    rw [twoPhaseTerminalTime_apply]; linarith
  · exact zeroPhaseCrossingTime_nonneg hI₀ hΦ₀

/-- `shootingTerminalTime m I₀` is continuous on `(0, I₀]` for `m > 0` and `I₀ ∈ (0, 1]`. -/
theorem shootingTerminalTime_continuousOn {m I₀ : ℝ} (hm : 0 < m) (hI₀ : I₀ ∈ Ioc 0 1) :
    ContinuousOn (shootingTerminalTime m I₀) (Ioc 0 I₀) := by
  let f₂ : ℝ → ℝ := fun Φ₀ ↦ m * (I₀ - Φ₀) / I₀
  let f₃ : ℝ → ℝ := fun Φ₀ ↦ twoPhaseTerminalTime m I₀ (transitionTime m Φ₀)
  let f₁ : ℝ → ℝ := fun Φ₀ ↦ zeroPhaseCrossingTime I₀ Φ₀
  let g : ℝ → ℝ := fun Φ₀ ↦ if m * (1 - I₀) * Φ₀ ≤ (m - 1) * I₀ then f₃ Φ₀ else f₁ Φ₀
  have hf₂_cont : ContinuousOn f₂ (Ioc 0 I₀) := by dsimp only [f₂]; fun_prop
  have hf₃_cont : ContinuousOn f₃ (Ioc 0 I₀) := by
    have hτ : ContinuousOn (fun Φ₀ ↦ -Real.log (m * Φ₀)) (Ioc 0 I₀) :=
      (Real.continuousOn_log.comp (continuousOn_const.mul continuousOn_id)
        fun x (hx : x ∈ Ioc 0 I₀) ↦ (mul_pos hm hx.1).ne').neg
    have htwo : Continuous (fun τ ↦ τ + m - 1 / logisticPrevalence I₀ τ) :=
      (continuous_id.add continuous_const).sub
        (continuous_const.div (continuous_logisticPrevalence ⟨hI₀.1.le, hI₀.2⟩)
          fun x ↦ (logisticPrevalence_pos' hI₀ x).ne')
    exact htwo.comp_continuousOn hτ
  have hf₁_cont : ContinuousOn f₁ (Ioc 0 I₀) :=
    Real.continuousOn_log.comp
      (((continuousOn_const (c := (1 : ℝ))).div continuousOn_id
        fun x (hx : x ∈ Ioc 0 I₀) ↦ hx.1.ne').sub continuousOn_const)
      fun _ hx ↦ (zeroPhase_arg_pos hI₀ hx).ne'
  have hg_cont : ContinuousOn g (Ioc 0 I₀) :=
    continuousOn_if_le_set hf₃_cont hf₁_cont (by fun_prop) continuousOn_const
      fun Φ₀ hx heq ↦ twoPhaseTerminalTime_at_boundary hm hI₀ hx heq
  have heq_shoot : EqOn (shootingTerminalTime m I₀) (fun Φ₀ ↦ if 1 / m ≤ Φ₀ then f₂ Φ₀ else g Φ₀)
      (Ioc 0 I₀) := fun _ _ ↦ rfl
  refine (continuousOn_if_le_set hf₂_cont hg_cont continuousOn_const continuousOn_id
    fun Φ₀ hx heq ↦ ?_).congr heq_shoot
  have hΦ_inv : Φ₀ = 1 / m := heq.symm
  subst hΦ_inv
  have hle_b : m * (1 - I₀) * (1 / m) ≤ (m - 1) * I₀ := by
    have h1 : 1 ≤ m * I₀ := by linarith [(div_le_iff₀ hm).mp hx.2]
    have hmul : m * (1 - I₀) * (1 / m) = 1 - I₀ := by field_simp [hm.ne']
    linarith
  dsimp only [f₂, g, f₃]
  rw [ite_eq_left hle_b, twoPhaseTerminalTime_at_inv_eff hm hI₀]

/-- `shootingTerminalTime m I₀` is strictly decreasing on `(0, I₀]` for `m > 0` and
`I₀ ∈ (0, 1]`. -/
theorem shootingTerminalTime_strictAntiOn {m I₀ : ℝ} (hm : 0 < m) (hI₀ : I₀ ∈ Ioc 0 1) :
    StrictAntiOn (shootingTerminalTime m I₀) (Ioc 0 I₀) := by
  let f₂ : ℝ → ℝ := fun Φ₀ ↦ m * (I₀ - Φ₀) / I₀
  let f₃ : ℝ → ℝ := fun Φ₀ ↦ twoPhaseTerminalTime m I₀ (transitionTime m Φ₀)
  let f₁ : ℝ → ℝ := fun Φ₀ ↦ zeroPhaseCrossingTime I₀ Φ₀
  let g : ℝ → ℝ := fun Φ₀ ↦ if m * (1 - I₀) * Φ₀ ≤ (m - 1) * I₀ then f₃ Φ₀ else f₁ Φ₀
  have hf₃_anti : StrictAntiOn f₃ (Ioc 0 I₀) := fun Φ₁ h₁ Φ₂ h₂ hlt ↦
    twoPhaseTerminalTime_strictMono hI₀ (transitionTime_strictAntiOn hm h₁.1 h₂.1 hlt)
  have hf₁_anti : StrictAntiOn f₁ (Ioc 0 I₀) := zeroPhaseCrossingTime_strictAntiOn hI₀
  have hg_anti : StrictAntiOn g (Ioc 0 I₀) := by
    intro Φ₁ h₁ Φ₂ h₂ hlt
    by_cases hc₁ : m * (1 - I₀) * Φ₁ ≤ (m - 1) * I₀
    · by_cases hc₂ : m * (1 - I₀) * Φ₂ ≤ (m - 1) * I₀
      · dsimp only [g]; rw [ite_eq_left hc₁, ite_eq_left hc₂]; exact hf₃_anti h₁ h₂ hlt
      · push Not at hc₂
        have h1I₀ : 0 < 1 - I₀ := by
          by_contra hle; push Not at hle
          have h_eq : I₀ = 1 := le_antisymm hI₀.2 (by linarith)
          subst h_eq; simp at hc₁ hc₂; linarith
        have hden_pos : 0 < m * (1 - I₀) := mul_pos hm h1I₀
        have hm1 : 0 < m - 1 := by
          have : 0 < (m - 1) * I₀ := by nlinarith [h₁.1, hI₀.1]
          exact pos_of_mul_pos_left this hI₀.1.le
        let Φ_b : ℝ := (m - 1) * I₀ / (m * (1 - I₀))
        have hΦb_pos : 0 < Φ_b := div_pos (mul_pos hm1 hI₀.1) hden_pos
        have hΦb_le₂ : Φ_b ≤ Φ₂ := (div_le_iff₀ hden_pos).mpr (by linarith)
        have h₁_le_b : Φ₁ ≤ Φ_b := (le_div_iff₀ hden_pos).mpr (by linarith)
        have hΦb_mem : Φ_b ∈ Ioc 0 I₀ := ⟨hΦb_pos, hΦb_le₂.trans h₂.2⟩
        have hb_eq : m * (1 - I₀) * Φ_b = (m - 1) * I₀ := by
          dsimp only [Φ_b]; field_simp [hm.ne', h1I₀.ne']
        have hf_eq : f₃ Φ_b = f₁ Φ_b := twoPhaseTerminalTime_at_boundary hm hI₀ hΦb_mem hb_eq
        dsimp only [g]; rw [ite_eq_left hc₁, ite_eq_right (not_le_of_gt hc₂)]
        rcases h₁_le_b.eq_or_lt with rfl | hlt_b
        · rw [hf_eq]; exact hf₁_anti hΦb_mem h₂ hlt
        · rcases hΦb_le₂.eq_or_lt with rfl | hlt_b₂
          · rw [← hf_eq]; exact hf₃_anti h₁ hΦb_mem hlt_b
          · exact (hf₁_anti hΦb_mem h₂ hlt_b₂).trans (hf_eq ▸ hf₃_anti h₁ hΦb_mem hlt_b)
    · push Not at hc₁
      have hc₂ : ¬ (m * (1 - I₀) * Φ₂ ≤ (m - 1) * I₀) := by
        have : m * (1 - I₀) * Φ₁ ≤ m * (1 - I₀) * Φ₂ :=
          mul_le_mul_of_nonneg_left hlt.le (mul_nonneg hm.le (sub_nonneg.mpr hI₀.2))
        linarith
      dsimp only [g]; rw [ite_eq_right (not_le_of_gt hc₁), ite_eq_right hc₂]
      exact hf₁_anti h₁ h₂ hlt
  intro Φ₁ h₁ Φ₂ h₂ hlt
  change (if 1 / m ≤ Φ₁ then f₂ Φ₁ else g Φ₁) > (if 1 / m ≤ Φ₂ then f₂ Φ₂ else g Φ₂)
  by_cases hle₁ : 1 / m ≤ Φ₁
  · have hle₂ : 1 / m ≤ Φ₂ := hle₁.trans hlt.le
    rw [ite_eq_left hle₁, ite_eq_left hle₂]; exact lemma_si2_strictAnti hm hI₀.1 hlt
  · push Not at hle₁
    by_cases hle₂ : 1 / m ≤ Φ₂
    · have hinv_mem : 1 / m ∈ Ioc 0 I₀ := ⟨div_pos zero_lt_one hm, hle₂.trans h₂.2⟩
      have hle_b : m * (1 - I₀) * (1 / m) ≤ (m - 1) * I₀ := by
        have h1 : 1 ≤ m * I₀ := by linarith [(div_le_iff₀ hm).mp hinv_mem.2]
        have hmul : m * (1 - I₀) * (1 / m) = 1 - I₀ := by field_simp [hm.ne']
        linarith
      have h_glue : g (1 / m) = f₂ (1 / m) := by
        dsimp only [g, f₃, f₂]; rw [ite_eq_left hle_b, twoPhaseTerminalTime_at_inv_eff hm hI₀]
      rw [ite_eq_right (not_le_of_gt hle₁), ite_eq_left hle₂]
      calc f₂ Φ₂ ≤ f₂ (1 / m) := (lemma_si2_strictAnti hm hI₀.1).antitone hle₂
        _ = g (1 / m) := h_glue.symm
        _ < g Φ₁ := hg_anti h₁ hinv_mem hle₁
    · rw [ite_eq_right (not_le_of_gt hle₁), ite_eq_right hle₂]; exact hg_anti h₁ h₂ hlt

/-- As `Φ₀ → 0⁺` within `(0, I₀]`, `shootingTerminalTime m I₀ Φ₀ → +∞`. -/
theorem tendsto_shootingTerminalTime_zero_right {m I₀ : ℝ} (hm : 0 < m) (hI₀ : I₀ ∈ Ioc 0 1) :
    Tendsto (shootingTerminalTime m I₀) (𝓝[Ioc 0 I₀] 0) atTop := by
  let δ₀ : ℝ := min (I₀ / 2) (1 / m)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hI₀.1) (div_pos zero_lt_one hm)
  have hbound : ∀ᶠ Φ₀ in 𝓝[Ioc 0 I₀] 0,
      min (Real.log (1 / (2 * Φ₀))) (Real.log (1 / (m * Φ₀))) ≤ shootingTerminalTime m I₀ Φ₀ := by
    have hmem : Ioc 0 I₀ ∩ Iio δ₀ ∈ 𝓝[Ioc 0 I₀] 0 :=
      inter_mem_nhdsWithin (Ioc 0 I₀) (Iio_mem_nhds hδ₀_pos)
    filter_upwards [hmem] with Φ₀ ⟨hΦ₀, hlt_δ⟩
    have hlt_inv : Φ₀ < 1 / m := lt_of_lt_of_le hlt_δ (min_le_right _ _)
    have hle_half : Φ₀ ≤ I₀ / 2 := (lt_of_lt_of_le hlt_δ (min_le_left _ _)).le
    rw [shootingTerminalTime_apply, ite_eq_right (not_le_of_gt hlt_inv)]
    split_ifs with hb
    · have hIτ_ge : 1 / m ≤ logisticPrevalence I₀ (transitionTime m Φ₀) :=
        (inv_le_logisticPrevalence_transition_iff hm hI₀ hΦ₀.1).mpr hb
      have hinv_le : 1 / logisticPrevalence I₀ (transitionTime m Φ₀) ≤ m := by
        rw [div_le_iff₀ (logisticPrevalence_pos' hI₀ _)]
        have := mul_le_mul_of_nonneg_left hIτ_ge hm.le; rwa [mul_one_div_cancel hm.ne'] at this
      have hτ_eq : transitionTime m Φ₀ = Real.log (1 / (m * Φ₀)) := by
        rw [transitionTime_apply, ← Real.log_inv, inv_eq_one_div]
      refine (min_le_right _ _).trans ?_
      rw [← hτ_eq, twoPhaseTerminalTime_apply]; linarith
    · refine (min_le_left _ _).trans ?_
      rw [zeroPhaseCrossingTime_apply]
      refine Real.log_le_log (div_pos zero_lt_one (mul_pos zero_lt_two hΦ₀.1)) ?_
      have h1 : 2 ≤ I₀ / Φ₀ := (le_div_iff₀ hΦ₀.1).mpr (by linarith)
      have h2 : 1 / (2 * Φ₀) ≤ 1 / Φ₀ - 1 / I₀ := by
        have : 1 / Φ₀ - 1 / I₀ - 1 / (2 * Φ₀) = (I₀ / Φ₀ - 2) / (2 * I₀) := by
          field_simp [hΦ₀.1.ne', hI₀.1.ne']; ring
        have hpos : 0 ≤ (I₀ / Φ₀ - 2) / (2 * I₀) :=
          div_nonneg (sub_nonneg.mpr h1) (mul_pos zero_lt_two hI₀.1).le
        linarith
      have h3 : 1 / Φ₀ - 1 / I₀ ≤ 1 / Φ₀ - (1 - I₀) / I₀ := by
        have : (1 - I₀) / I₀ = 1 / I₀ - 1 := by field_simp [hI₀.1.ne']
        linarith
      exact h2.trans h3
  have htend_log2 : Tendsto (fun Φ₀ : ℝ ↦ Real.log (1 / (2 * Φ₀))) (𝓝[Ioc 0 I₀] 0) atTop := by
    have hmul : Tendsto (fun Φ₀ : ℝ ↦ 2 * Φ₀) (𝓝[Ioc 0 I₀] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          |>.trans (by simp))
        (eventually_nhdsWithin_of_forall fun _ hx ↦ mul_pos zero_lt_two hx.1)
    simpa only [Function.comp_def, one_div] using
      Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hmul)
  have htend_logm : Tendsto (fun Φ₀ : ℝ ↦ Real.log (1 / (m * Φ₀))) (𝓝[Ioc 0 I₀] 0) atTop := by
    have hmul : Tendsto (fun Φ₀ : ℝ ↦ m * Φ₀) (𝓝[Ioc 0 I₀] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          |>.trans (by simp))
        (eventually_nhdsWithin_of_forall fun _ hx ↦ mul_pos hm hx.1)
    simpa only [Function.comp_def, one_div] using
      Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hmul)
  refine tendsto_atTop_mono' _ hbound (tendsto_atTop.mpr fun B ↦ ?_)
  filter_upwards [tendsto_atTop.mp htend_log2 B, tendsto_atTop.mp htend_logm B] with Φ₀ h₂ hm'
  exact le_min h₂ hm'

/-- **Bijectivity of the Shooting Map**: for every `m > 0`, `I₀ ∈ (0, 1]`, and `t_f ≥ 0`, there
exists a unique initial decision potential `Φ₀ ∈ (0, I₀]` with
`shootingTerminalTime m I₀ Φ₀ = t_f`. -/
theorem exists_unique_shootingTerminalTime {m I₀ t_f : ℝ} (hm : 0 < m) (hI₀ : I₀ ∈ Ioc 0 1)
    (htf : 0 ≤ t_f) :
    ∃! Φ₀ ∈ Ioc 0 I₀, shootingTerminalTime m I₀ Φ₀ = t_f := by
  have hev := (tendsto_atTop.mp (tendsto_shootingTerminalTime_zero_right hm hI₀) (t_f + 1))
  obtain ⟨U, hU_open, hU_zero, hU_sub⟩ := mem_nhdsWithin.mp hev
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU_open 0 hU_zero
  let δ : ℝ := min (I₀ / 2) (r / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hI₀.1) (half_pos hr_pos)
  have hδ_lt_I₀ : δ < I₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hI₀.1)
  have hδ_mem : δ ∈ Ioc 0 I₀ := ⟨hδ_pos, hδ_lt_I₀.le⟩
  have hδ_ball : δ ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)
  have htf_le_δ : t_f ≤ shootingTerminalTime m I₀ δ := by
    have h_mem : t_f + 1 ≤ shootingTerminalTime m I₀ δ := hU_sub ⟨hr_ball hδ_ball, hδ_mem⟩
    linarith
  have h0_eq : shootingTerminalTime m I₀ I₀ = 0 := shootingTerminalTime_self hm hI₀
  obtain ⟨Φ₀, hΦ₀_cc, hΦ₀_eq⟩ := intermediate_value_Icc' hδ_lt_I₀.le
    ((shootingTerminalTime_continuousOn hm hI₀).mono
      fun _ hx ↦ ⟨lt_of_lt_of_le hδ_pos hx.1, hx.2⟩)
    ⟨h0_eq ▸ htf, htf_le_δ⟩
  refine ⟨Φ₀, ⟨⟨hδ_pos.trans_le hΦ₀_cc.1, hΦ₀_cc.2⟩, hΦ₀_eq⟩, fun Φ₁ hΦ₁ ↦ ?_⟩
  exact (shootingTerminalTime_strictAntiOn hm hI₀).injOn hΦ₁.1
    ⟨hδ_pos.trans_le hΦ₀_cc.1, hΦ₀_cc.2⟩ (hΦ₁.2.trans hΦ₀_eq.symm)

/-- **Shooting Equivalence**: for `m > 0`, `t_f ≥ 0`, `I₀ ∈ (0, 1]`, and `Φ₀ ∈ (0, I₀]`,
`shootingTerminalTime m I₀ Φ₀ = t_f` holds if and only if the canonical IVP solution starting from
`Φ₀` satisfies the BVP terminal condition `Φ(t_f) = I(t_f)`. -/
theorem shootingTerminalTime_eq_iff_bvp {m I₀ t_f Φ₀ : ℝ} (hm : 0 < m) (hI₀ : I₀ ∈ Ioc 0 1)
    (htf : 0 ≤ t_f) (hΦ₀ : Φ₀ ∈ Ioc 0 I₀) :
    shootingTerminalTime m I₀ Φ₀ = t_f ↔
      ∃ I Φ c, IsDecisionPotentialBVP m t_f I₀ I Φ c ∧ Φ 0 = Φ₀ := by
  constructor
  · intro hshoot
    have hsol := exists_decisionPotentialSolution hm htf hI₀ hΦ₀.1
    set τ := if 1 / m ≤ Φ₀ then 0 else min t_f (-Real.log (m * Φ₀))
    let I : ℝ → ℝ := fun t ↦ logisticPrevalence I₀ (min t τ)
    let Φ : ℝ → ℝ := fun t ↦ if t ≤ τ then Φ₀ * Real.exp t else
      Φ₀ * Real.exp τ + (logisticPrevalence I₀ τ / m) * (t - τ)
    let c : ℝ → ℝ := delayStrategy m t_f (t_f - τ)
    have hτ_nn : 0 ≤ τ := by
      dsimp only [τ]; split_ifs with hge
      · exact le_rfl
      · exact le_min htf (transitionTime_nonneg hm hΦ₀.1 (not_le.mp hge).le)
    have hΦ₀_eq : Φ 0 = Φ₀ := by
      dsimp only [Φ]; rw [ite_eq_left hτ_nn, Real.exp_zero, mul_one]
    refine ⟨I, Φ, c, isDecisionPotentialBVP_iff.mpr ⟨hΦ₀_eq.symm ▸ hsol, ?_⟩, hΦ₀_eq⟩
    rw [shootingTerminalTime_apply] at hshoot
    split_ifs at hshoot with h₁ h₂
    · have hτ0 : τ = 0 := by dsimp only [τ]; exact ite_eq_left h₁
      have hItf : I t_f = I₀ := by
        dsimp only [I]; rw [hτ0, min_eq_right htf, logisticPrevalence_zero]
      have hΦtf : Φ t_f = Φ₀ + (I₀ / m) * t_f := by
        dsimp only [Φ]; by_cases hle : t_f ≤ τ
        · have htf0 : t_f = 0 := le_antisymm (hle.trans hτ0.le) htf
          rw [ite_eq_left hle, htf0]; simp
        · rw [ite_eq_right hle, hτ0, Real.exp_zero, mul_one, logisticPrevalence_zero, sub_zero]
      rw [hΦtf, hItf, ← hshoot]
      field_simp [hm.ne', hI₀.1.ne']; ring
    · have hlt : Φ₀ < 1 / m := not_le.mp h₁
      have hτ_tr_nn : 0 ≤ transitionTime m Φ₀ := transitionTime_nonneg hm hΦ₀.1 hlt.le
      have hIτ_ge : 1 / m ≤ logisticPrevalence I₀ (transitionTime m Φ₀) :=
        (inv_le_logisticPrevalence_transition_iff hm hI₀ hΦ₀.1).mpr h₂
      have hinv_le : 1 / logisticPrevalence I₀ (transitionTime m Φ₀) ≤ m := by
        rw [div_le_iff₀ (logisticPrevalence_pos' hI₀ _)]
        have := mul_le_mul_of_nonneg_left hIτ_ge hm.le; rwa [mul_one_div_cancel hm.ne'] at this
      have hτ_le_tf : -Real.log (m * Φ₀) ≤ t_f := by
        rw [← transitionTime_apply, ← hshoot, twoPhaseTerminalTime_apply]; linarith
      have hτ_eq : τ = transitionTime m Φ₀ := by
        dsimp only [τ]; rw [ite_eq_right h₁, min_eq_right hτ_le_tf]; rfl
      have hΦτ : Φ₀ * Real.exp (transitionTime m Φ₀) = 1 / m := by
        rw [transitionTime_apply, Real.exp_neg, Real.exp_log (mul_pos hm hΦ₀.1)]
        field_simp [hm.ne', hΦ₀.1.ne']
      have hItf : I t_f = logisticPrevalence I₀ (transitionTime m Φ₀) := by
        dsimp only [I]; rw [hτ_eq, min_eq_right ((transitionTime_apply m Φ₀) ▸ hτ_le_tf)]
      have hΦtf : Φ t_f = 1 / m +
          (logisticPrevalence I₀ (transitionTime m Φ₀) / m) * (t_f - transitionTime m Φ₀) := by
        dsimp only [Φ]; rw [hτ_eq]
        by_cases hle : t_f ≤ transitionTime m Φ₀
        · have heq : t_f = transitionTime m Φ₀ :=
            le_antisymm hle ((transitionTime_apply m Φ₀) ▸ hτ_le_tf)
          rw [ite_eq_left hle, heq, hΦτ, sub_self, mul_zero, add_zero]
        · rw [ite_eq_right hle, hΦτ]
      rw [hΦtf, hItf, ← hshoot, twoPhaseTerminalTime_apply]
      have hIτ_pos : 0 < logisticPrevalence I₀ (transitionTime m Φ₀) :=
        logisticPrevalence_pos' hI₀ _
      field_simp [hm.ne', hIτ_pos.ne']; ring
    · have hlt : Φ₀ < 1 / m := not_le.mp h₁
      have htf_le_tr : t_f ≤ -Real.log (m * Φ₀) := by
        rw [← transitionTime_apply, ← hshoot]
        exact (crossing_le_transition_iff hm hI₀ hΦ₀).1.mpr (not_le.mp h₂).le
      have hτ_eq : τ = t_f := by
        dsimp only [τ]; rw [ite_eq_right h₁, min_eq_left htf_le_tr]
      have hItf : I t_f = logisticPrevalence I₀ t_f := by
        dsimp only [I]; rw [hτ_eq, min_self]
      have hΦtf : Φ t_f = Φ₀ * Real.exp t_f := by
        dsimp only [Φ]; rw [hτ_eq, ite_eq_left le_rfl]
      rw [hΦtf, hItf]
      exact (exp_mul_eq_logisticPrevalence_iff hI₀ hΦ₀).mpr hshoot.symm
  · rintro ⟨I, Φ, c, hbvp, rfl⟩
    rw [shootingTerminalTime_apply]
    split_ifs with h₁ h₂
    · exact (lemma_si2_terminal_time_eq hm htf hI₀ hbvp h₁).symm
    · have hlt : Φ 0 < 1 / m := not_le.mp h₁
      have hτ_le : transitionTime m (Φ 0) ≤ t_f := by
        by_contra hgt; push Not at hgt
        have hgt' : t_f < -Real.log (m * Φ 0) := hgt
        have hcan := eq_decisionPotentialSolution hm htf hI₀ hΦ₀.1
          (isDecisionPotentialBVP_iff.mp hbvp).1
          (exists_decisionPotentialSolution hm htf hI₀ hΦ₀.1)
        have hτ_canon : (if 1 / m ≤ Φ 0 then 0 else min t_f (-Real.log (m * Φ 0))) = t_f := by
          rw [ite_eq_right h₁, min_eq_left hgt'.le]
        have hIF := hcan.1 t_f ⟨htf, le_rfl⟩
        rw [hτ_canon, min_self, ite_eq_left le_rfl] at hIF
        have htf_eq : t_f = zeroPhaseCrossingTime I₀ (Φ 0) :=
          (exp_mul_eq_logisticPrevalence_iff hI₀ hΦ₀).mp
            (by rw [← hIF.2, ← hIF.1, (isDecisionPotentialBVP_iff.mp hbvp).2])
        have hle_cross := (crossing_le_transition_iff hm hI₀ hΦ₀).2.mpr h₂
        linarith
      exact (lemma_si3_terminal_time_eq hm htf hI₀ hbvp hΦ₀.1 hlt.le hτ_le).symm
    · have hlt : Φ 0 < 1 / m := not_le.mp h₁
      have hgt : transitionTime m (Φ 0) < t_f → False := by
        intro hlt_tr
        have hlt_tr' : -Real.log (m * Φ 0) < t_f := hlt_tr
        have hcan := eq_decisionPotentialSolution hm htf hI₀ hΦ₀.1
          (isDecisionPotentialBVP_iff.mp hbvp).1
          (exists_decisionPotentialSolution hm htf hI₀ hΦ₀.1)
        have hτ_canon : (if 1 / m ≤ Φ 0 then 0 else min t_f (-Real.log (m * Φ 0))) =
            transitionTime m (Φ 0) := by
          rw [ite_eq_right h₁, min_eq_right hlt_tr'.le]; rfl
        have hIF := hcan.1 t_f ⟨htf, le_rfl⟩
        rw [hτ_canon, min_eq_right hlt_tr.le, ite_eq_right (not_le_of_gt hlt_tr)] at hIF
        have hΦτ : Φ 0 * Real.exp (transitionTime m (Φ 0)) = 1 / m := by
          rw [transitionTime_apply, Real.exp_neg, Real.exp_log (mul_pos hm hΦ₀.1)]
          field_simp [hm.ne', hΦ₀.1.ne']
        have h_term : 1 / m + (logisticPrevalence I₀ (transitionTime m (Φ 0)) / m) *
            (t_f - transitionTime m (Φ 0)) =
            logisticPrevalence I₀ (transitionTime m (Φ 0)) := by
          rw [← hΦτ, ← hIF.2, ← hIF.1, (isDecisionPotentialBVP_iff.mp hbvp).2]
        have h_ge : logisticPrevalence I₀ (transitionTime m (Φ 0)) ≥ 1 / m := by
          have hpos : 0 < (logisticPrevalence I₀ (transitionTime m (Φ 0)) / m) *
              (t_f - transitionTime m (Φ 0)) :=
            mul_pos (div_pos (logisticPrevalence_pos' hI₀ _) hm) (sub_pos.mpr hlt_tr)
          linarith
        exact h₂ ((inv_le_logisticPrevalence_transition_iff hm hI₀ hΦ₀.1).mp h_ge)
      have htf_le : t_f ≤ -Real.log (m * Φ 0) := not_lt.mp hgt
      have hcan := eq_decisionPotentialSolution hm htf hI₀ hΦ₀.1
        (isDecisionPotentialBVP_iff.mp hbvp).1
        (exists_decisionPotentialSolution hm htf hI₀ hΦ₀.1)
      have hτ_canon : (if 1 / m ≤ Φ 0 then 0 else min t_f (-Real.log (m * Φ 0))) = t_f := by
        rw [ite_eq_right h₁, min_eq_left htf_le]
      have hIF := hcan.1 t_f ⟨htf, le_rfl⟩
      rw [hτ_canon, min_self, ite_eq_left le_rfl] at hIF
      exact ((exp_mul_eq_logisticPrevalence_iff hI₀ hΦ₀).mp
        (by rw [← hIF.2, ← hIF.1, (isDecisionPotentialBVP_iff.mp hbvp).2])).symm

private lemma decisionPotentialBVP_init_mem_Ioc {m t_f I₀ : ℝ} {I Φ c : ℝ → ℝ} (hm : 0 < m)
    (htf : 0 ≤ t_f) (hI₀ : I₀ ∈ Ioc 0 1) (hbvp : IsDecisionPotentialBVP m t_f I₀ I Φ c) :
    Φ 0 ∈ Ioc 0 I₀ := by
  obtain ⟨hsol, hterm⟩ := isDecisionPotentialBVP_iff.mp hbvp
  obtain ⟨V₀, hfil, hVtf⟩ := (filippovIV_zero_terminal_iff_decisionPotentialBVP htf hI₀).mp hbvp
  have hV₀_mem := adjoint_terminal_zero_implies_init_mem_Icc hm htf hI₀ hfil hVtf
  have hI₀_ne : I 0 ≠ 0 := ((isDecisionPotentialSolution_iff.mp hsol).1 ▸ hI₀.1).ne'
  have hΦ₀_eq : Φ 0 = I₀ * (V₀ + 1) := by
    have h0 := (isFilippovIVSolution_iff.mp hfil).2.1
    rw [(isDecisionPotentialSolution_iff.mp hsol).1, sub_eq_iff_eq_add] at h0
    have h1 : Φ 0 / I₀ = V₀ + 1 := by linarith
    have h2 : Φ 0 = (V₀ + 1) * I₀ := (div_eq_iff hI₀.1.ne').mp h1
    linarith
  have hΦ₀_le : Φ 0 ≤ I₀ := by rw [hΦ₀_eq]; nlinarith [hI₀.1, hV₀_mem.2]
  have hΦ₀_nn : 0 ≤ Φ 0 := by rw [hΦ₀_eq]; exact mul_nonneg hI₀.1.le (by linarith [hV₀_mem.1])
  refine ⟨lt_of_le_of_ne hΦ₀_nn fun h0 ↦ ?_, hΦ₀_le⟩
  have hΦ₀_zero : Φ 0 = 0 := h0.symm
  obtain ⟨hI_init, _, hc_pw, hI_cont, hΦ_cont, hint_I, _, F, hF⟩ :=
    isDecisionPotentialSolution_iff.mp hsol
  have hI_eq := eq_sisdgPrevalence htf ⟨hI₀.1.le, hI₀.2⟩ hc_pw
    (isSISDGPrevalence_iff.mpr ⟨hI_init, hI_cont, hint_I, F, fun t ht ↦ (hF t ht).2.1⟩)
  have hItf_pos : 0 < I t_f := by
    rw [hI_eq t_f ⟨htf, le_rfl⟩]
    exact hI₀.1.trans_le (sisdgPrevalence_mem_Icc ⟨hI₀.1.le, hI₀.2⟩ htf c).1
  by_cases hall : ∀ t ∈ Icc 0 t_f, Φ t < 1 / m
  · have hzero : ∀ s ∈ Ioo 0 t_f \ (F : Set ℝ), c s = 0 := fun s hs ↦ by
      have hlt := hall s (Ioo_subset_Icc_self hs.1)
      rcases inBestResponseControlSet_iff.mp (hF s hs).1 with ⟨_, h0'⟩ | ⟨heq, _⟩ | ⟨hgt, _⟩ <;>
        [exact h0'; linarith; linarith]
    have h_exp := decisionPotential_const_zero le_rfl htf le_rfl hsol ⟨F, hzero⟩
    rw [hΦ₀_zero, zero_mul, hterm] at h_exp
    linarith
  · push Not at hall
    obtain ⟨t_hit, ht_hit, hΦ_hit⟩ := hall
    let S : Set ℝ := Icc 0 t_f ∩ Φ ⁻¹' Ici (1 / (2 * m))
    have hS_closed : IsClosed S := hΦ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_ne : S.Nonempty := ⟨t_hit, ht_hit, by
      change 1 / (2 * m) ≤ Φ t_hit
      have hhalf : 1 / (2 * m) < 1 / m := by
        rw [div_lt_div_iff₀ (by positivity) hm]; linarith
      linarith⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
    let t₁ : ℝ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun heq ↦ by
      have : 1 / (2 * m) ≤ Φ 0 := heq ▸ ht₁_mem.2
      rw [hΦ₀_zero] at this; linarith [div_pos zero_lt_one (by positivity : 0 < 2 * m)]
    have hlt_on : ∀ s ∈ Ioo 0 t₁, Φ s < 1 / m := fun s hs ↦ by
      have hlt_half : Φ s < 1 / (2 * m) := by
        by_contra hge; push Not at hge
        exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hs.1.le, hs.2.le.trans ht₁_mem.1.2⟩, hge⟩) hs.2
      have hhalf : 1 / (2 * m) < 1 / m := by
        rw [div_lt_div_iff₀ (by positivity) hm]; linarith
      exact hlt_half.trans hhalf
    have hzero : ∀ s ∈ Ioo 0 t₁ \ (F : Set ℝ), c s = 0 := fun s hs ↦ by
      have hlt := hlt_on s hs.1
      rcases inBestResponseControlSet_iff.mp
          (hF s ⟨⟨hs.1.1, hs.1.2.trans_le ht₁_mem.1.2⟩, hs.2⟩).1 with
        ⟨_, h0'⟩ | ⟨heq, _⟩ | ⟨hgt, _⟩ <;> [exact h0'; linarith; linarith]
    have h_exp := decisionPotential_const_zero le_rfl ht₁_pos.le ht₁_mem.1.2 hsol ⟨F, hzero⟩
    rw [hΦ₀_zero, zero_mul] at h_exp
    have : 1 / (2 * m) ≤ Φ t₁ := ht₁_mem.2
    rw [h_exp] at this; linarith [div_pos zero_lt_one (by positivity : 0 < 2 * m)]

/-- **Uniqueness of the Decision-Potential BVP**: for `m > 0`, `t_f ≥ 0`, and `I₀ ∈ (0, 1]`,
there exists a solution `(I, Φ, c)` to `IsDecisionPotentialBVP m t_f I₀`, and any two BVP
solutions agree on `(I, Φ)` everywhere on `[0, t_f]` and on `c` off a finite set. -/
theorem unique_decisionPotentialBVP {m t_f I₀ : ℝ} (hm : 0 < m) (htf : 0 ≤ t_f)
    (hI₀ : I₀ ∈ Ioc 0 1) :
    (∃ I Φ c, IsDecisionPotentialBVP m t_f I₀ I Φ c) ∧
      ∀ {I₁ Φ₁ c₁ I₂ Φ₂ c₂},
        IsDecisionPotentialBVP m t_f I₀ I₁ Φ₁ c₁ →
        IsDecisionPotentialBVP m t_f I₀ I₂ Φ₂ c₂ →
        (∀ t ∈ Icc 0 t_f, I₁ t = I₂ t ∧ Φ₁ t = Φ₂ t) ∧
          ∃ F : Finset ℝ, ∀ t ∈ Icc 0 t_f \ (F : Set ℝ), c₁ t = c₂ t := by
  obtain ⟨Φ₀, ⟨hΦ₀_mem, hΦ₀_shoot⟩, hΦ₀_uniq⟩ := exists_unique_shootingTerminalTime hm hI₀ htf
  refine ⟨?_, ?_⟩
  · obtain ⟨I, Φ, c, hbvp, _⟩ :=
      (shootingTerminalTime_eq_iff_bvp hm hI₀ htf hΦ₀_mem).mp hΦ₀_shoot
    exact ⟨I, Φ, c, hbvp⟩
  · intro I₁ Φ₁ c₁ I₂ Φ₂ c₂ hbvp₁ hbvp₂
    have hΦ₁_mem := decisionPotentialBVP_init_mem_Ioc hm htf hI₀ hbvp₁
    have hΦ₂_mem := decisionPotentialBVP_init_mem_Ioc hm htf hI₀ hbvp₂
    have hs₁ := (shootingTerminalTime_eq_iff_bvp hm hI₀ htf hΦ₁_mem).mpr ⟨I₁, Φ₁, c₁, hbvp₁, rfl⟩
    have hs₂ := (shootingTerminalTime_eq_iff_bvp hm hI₀ htf hΦ₂_mem).mpr ⟨I₂, Φ₂, c₂, hbvp₂, rfl⟩
    have hΦ_eq : Φ₁ 0 = Φ₂ 0 :=
      (hΦ₀_uniq (Φ₁ 0) ⟨hΦ₁_mem, hs₁⟩).trans (hΦ₀_uniq (Φ₂ 0) ⟨hΦ₂_mem, hs₂⟩).symm
    exact eq_decisionPotentialSolution hm htf hI₀ hΦ₁_mem.1
      (isDecisionPotentialBVP_iff.mp hbvp₁).1
      (hΦ_eq ▸ (isDecisionPotentialBVP_iff.mp hbvp₂).1)

private lemma delayStrategy_isDecisionPotentialBVP {m t_f I₀ x_star : ℝ} (hm : 0 < m)
    (htf : 0 < t_f) (hI₀ : I₀ ∈ Ioc 0 1)
    (hreg : (I₀ * (1 + (m - 1) * Real.exp t_f) ≤ 1 ∧ x_star = 0) ∨
      (I₀ * (m - t_f) ≥ 1 ∧ x_star = t_f) ∨
      (x_star ∈ Ioo 0 t_f ∧ logisticPrevalence I₀ (t_f - x_star) = 1 / (m - x_star))) :
    ∃ I Φ, IsDecisionPotentialBVP m t_f I₀ I Φ (delayStrategy m t_f x_star) := by
  rcases hreg with ⟨h_low, hx_eq⟩ | ⟨h_high, hx_eq⟩ | ⟨hx_oo, h_int⟩
  · rw [hx_eq]
    let Φ₀ : ℝ := logisticPrevalence I₀ t_f * Real.exp (-t_f)
    have hΦ₀_pos : 0 < Φ₀ := mul_pos (logisticPrevalence_pos' hI₀ t_f) (Real.exp_pos (-t_f))
    have hIm_le : logisticPrevalence I₀ t_f * m ≤ 1 :=
      (logisticPrevalence_mul_le_one_iff ⟨hI₀.1.le, hI₀.2⟩).mpr h_low
    have hΦ₀_lt : Φ₀ < 1 / m := by
      have hexp_lt : Real.exp (-t_f) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr htf)
      have hmul : Φ₀ * m < 1 := by
        calc Φ₀ * m = (logisticPrevalence I₀ t_f * m) * Real.exp (-t_f) := by dsimp only [Φ₀]; ring
          _ ≤ 1 * Real.exp (-t_f) := mul_le_mul_of_nonneg_right hIm_le (Real.exp_pos _).le
          _ < 1 := by linarith
      exact (lt_div_iff₀ hm).mpr hmul
    have hlog_ge : t_f ≤ -Real.log (m * Φ₀) := by
      rw [le_neg, ← Real.exp_le_exp, Real.exp_log (mul_pos hm hΦ₀_pos)]
      dsimp only [Φ₀]
      calc m * (logisticPrevalence I₀ t_f * Real.exp (-t_f)) =
            (logisticPrevalence I₀ t_f * m) * Real.exp (-t_f) := by ring
        _ ≤ 1 * Real.exp (-t_f) := mul_le_mul_of_nonneg_right hIm_le (Real.exp_pos _).le
        _ = Real.exp (-t_f) := one_mul _
    have hsol := exists_decisionPotentialSolution hm htf.le hI₀ hΦ₀_pos
    have hτ_eq : (if 1 / m ≤ Φ₀ then 0 else min t_f (-Real.log (m * Φ₀))) = t_f := by
      rw [ite_eq_right (not_le_of_gt hΦ₀_lt), min_eq_left hlog_ge]
    let I : ℝ → ℝ := fun t ↦ logisticPrevalence I₀ (min t t_f)
    let Φ : ℝ → ℝ := fun t ↦ if t ≤ t_f then Φ₀ * Real.exp t else
      Φ₀ * Real.exp t_f + (logisticPrevalence I₀ t_f / m) * (t - t_f)
    have hΦ₀_eq : Φ 0 = Φ₀ := by dsimp only [Φ]; rw [ite_eq_left htf.le, Real.exp_zero, mul_one]
    refine ⟨I, Φ, isDecisionPotentialBVP_iff.mpr ⟨?_, ?_⟩⟩
    · have hsol' : IsDecisionPotentialSolution m t_f I₀ Φ₀ I Φ (delayStrategy m t_f 0) := by
        simpa only [hτ_eq, sub_self] using hsol
      rwa [hΦ₀_eq]
    · simp only [I, Φ, min_self, ite_eq_left le_rfl]
      dsimp only [Φ₀]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  · rw [hx_eq]
    let Φ₀ : ℝ := I₀ * (1 - t_f / m)
    have hmtf_pos : 0 < m - t_f := by
      by_contra hle; push Not at hle
      linarith [mul_nonpos_of_nonneg_of_nonpos hI₀.1.le hle]
    have hΦ₀_ge : 1 / m ≤ Φ₀ := by
      rw [div_le_iff₀ hm]; dsimp only [Φ₀]; field_simp [hm.ne']; linarith
    have hΦ₀_pos : 0 < Φ₀ := (div_pos zero_lt_one hm).trans_le hΦ₀_ge
    have hsol := exists_decisionPotentialSolution hm htf.le hI₀ hΦ₀_pos
    have hτ_eq : (if 1 / m ≤ Φ₀ then 0 else min t_f (-Real.log (m * Φ₀))) = 0 :=
      ite_eq_left hΦ₀_ge
    let I : ℝ → ℝ := fun t ↦ logisticPrevalence I₀ (min t 0)
    let Φ : ℝ → ℝ := fun t ↦ if t ≤ 0 then Φ₀ * Real.exp t else
      Φ₀ * Real.exp 0 + (logisticPrevalence I₀ 0 / m) * (t - 0)
    have hΦ₀_eq : Φ 0 = Φ₀ := by dsimp only [Φ]; rw [ite_eq_left le_rfl, Real.exp_zero, mul_one]
    refine ⟨I, Φ, isDecisionPotentialBVP_iff.mpr ⟨?_, ?_⟩⟩
    · have hsol' : IsDecisionPotentialSolution m t_f I₀ Φ₀ I Φ (delayStrategy m t_f t_f) := by
        dsimp only at hsol
        rw [hτ_eq] at hsol
        change IsDecisionPotentialSolution m t_f I₀ Φ₀ I Φ (delayStrategy m t_f (t_f - 0)) at hsol
        simpa only [sub_zero] using hsol
      rwa [hΦ₀_eq]
    · simp only [I, Φ, min_eq_right htf.le, ite_eq_right (not_le_of_gt htf),
        Real.exp_zero, mul_one, logisticPrevalence_zero, sub_zero]
      dsimp only [Φ₀]; field_simp [hm.ne']; ring
  · let τ : ℝ := t_f - x_star
    have hτ_pos : 0 < τ := sub_pos.mpr hx_oo.2
    have hτ_lt : τ < t_f := by dsimp only [τ]; linarith [hx_oo.1]
    let Φ₀ : ℝ := (1 / m) * Real.exp (-τ)
    have hΦ₀_pos : 0 < Φ₀ := by dsimp only [Φ₀]; positivity
    have hΦ₀_lt : Φ₀ < 1 / m := by
      dsimp only [Φ₀]
      calc (1 / m) * Real.exp (-τ) < (1 / m) * 1 :=
            mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hτ_pos))
              (div_pos zero_lt_one hm)
        _ = 1 / m := mul_one _
    have hlog_eq : -Real.log (m * Φ₀) = τ := by
      dsimp only [Φ₀]
      rw [show m * ((1 / m) * Real.exp (-τ)) = Real.exp (-τ) by field_simp [hm.ne'],
        Real.log_exp, neg_neg]
    have hsol := exists_decisionPotentialSolution hm htf.le hI₀ hΦ₀_pos
    have hτ_eq : (if 1 / m ≤ Φ₀ then 0 else min t_f (-Real.log (m * Φ₀))) = τ := by
      rw [ite_eq_right (not_le_of_gt hΦ₀_lt), hlog_eq, min_eq_right hτ_lt.le]
    have hsub_eq : t_f - τ = x_star := by dsimp only [τ]; ring
    have hmx_pos : 0 < m - x_star := by
      have hpos : 0 < 1 / (m - x_star) := h_int ▸ logisticPrevalence_pos' hI₀ (t_f - x_star)
      exact one_div_pos.mp hpos
    let I : ℝ → ℝ := fun t ↦ logisticPrevalence I₀ (min t τ)
    let Φ : ℝ → ℝ := fun t ↦ if t ≤ τ then Φ₀ * Real.exp t else
      Φ₀ * Real.exp τ + (logisticPrevalence I₀ τ / m) * (t - τ)
    have hΦ₀_eq : Φ 0 = Φ₀ := by dsimp only [Φ]; rw [ite_eq_left hτ_pos.le, Real.exp_zero, mul_one]
    refine ⟨I, Φ, isDecisionPotentialBVP_iff.mpr ⟨?_, ?_⟩⟩
    · have hsol' : IsDecisionPotentialSolution m t_f I₀ Φ₀ I Φ (delayStrategy m t_f x_star) := by
        simpa only [hτ_eq, hsub_eq] using hsol
      rwa [hΦ₀_eq]
    · simp only [I, Φ, min_eq_right hτ_lt.le, ite_eq_right (not_le_of_gt hτ_lt)]
      have hΦτ : Φ₀ * Real.exp τ = 1 / m := by
        dsimp only [Φ₀]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have hIτ : logisticPrevalence I₀ τ = 1 / (m - x_star) := h_int
      rw [hΦτ, hIτ, hsub_eq]
      field_simp [hm.ne', hmx_pos.ne']; ring

/-- **Main Uniqueness Theorem for Nash Equilibria**: for `m > 0`, `t_f > 0`, and `I₀ ∈ (0, 1]`,
there exists a unique delay duration `x_star ∈ [0, t_f]` characterized by the three regimes
- `I₀ (1 + (m - 1) exp t_f) ≤ 1` (`x_star = 0`),
- `I₀ (m - t_f) ≥ 1` (`x_star = t_f`),
- `x_star ∈ (0, t_f)` with `I(t_f - x_star) = 1 / (m - x_star)`,
and every full-game Nash equilibrium `c_star` agrees with `delayStrategy m t_f x_star` off a finite
set in `[0, t_f]`. -/
theorem unique_sisdg_nash_equilibrium {m t_f I₀ : ℝ} (hm : 0 < m) (htf : 0 < t_f)
    (hI₀ : I₀ ∈ Ioc 0 1) :
    (∃! x_star ∈ Icc 0 t_f,
      (I₀ * (1 + (m - 1) * Real.exp t_f) ≤ 1 ∧ x_star = 0) ∨
        (I₀ * (m - t_f) ≥ 1 ∧ x_star = t_f) ∨
        (x_star ∈ Ioo 0 t_f ∧ logisticPrevalence I₀ (t_f - x_star) = 1 / (m - x_star))) ∧
      ∀ x_star ∈ Icc 0 t_f,
        ((I₀ * (1 + (m - 1) * Real.exp t_f) ≤ 1 ∧ x_star = 0) ∨
          (I₀ * (m - t_f) ≥ 1 ∧ x_star = t_f) ∨
          (x_star ∈ Ioo 0 t_f ∧ logisticPrevalence I₀ (t_f - x_star) = 1 / (m - x_star))) →
        ∀ c_star, IsSISDGNashEquilibrium m t_f I₀ c_star →
          ∃ F : Finset ℝ, ∀ t ∈ Icc 0 t_f \ (F : Set ℝ),
            c_star t = delayStrategy m t_f x_star t := by
  have hI₀_cc : I₀ ∈ Icc 0 1 := ⟨hI₀.1.le, hI₀.2⟩
  have hess_of_reg : ∀ {x : ℝ}, x ∈ Icc 0 t_f →
      ((I₀ * (1 + (m - 1) * Real.exp t_f) ≤ 1 ∧ x = 0) ∨
        (I₀ * (m - t_f) ≥ 1 ∧ x = t_f) ∨
        (x ∈ Ioo 0 t_f ∧ logisticPrevalence I₀ (t_f - x) = 1 / (m - x))) →
      IsDSISDGESS m t_f I₀ x := by
    intro x hx hreg
    rcases hreg with ⟨h_low, rfl⟩ | ⟨h_high, rfl⟩ | ⟨hx_oo, h_int⟩
    · exact delay_zero_ess hm htf hI₀_cc h_low
    · exact delay_full_ess hm htf hI₀_cc h_high
    · exact delay_interior_ess_of_Ioc hm hI₀ hx_oo h_int
  refine ⟨?_, fun x_star hx_mem hreg c_star hnash ↦ ?_⟩
  · have hex : ∃ x_star ∈ Icc 0 t_f,
        (I₀ * (1 + (m - 1) * Real.exp t_f) ≤ 1 ∧ x_star = 0) ∨
          (I₀ * (m - t_f) ≥ 1 ∧ x_star = t_f) ∨
          (x_star ∈ Ioo 0 t_f ∧ logisticPrevalence I₀ (t_f - x_star) = 1 / (m - x_star)) := by
      by_cases h₁ : I₀ * (1 + (m - 1) * Real.exp t_f) ≤ 1
      · exact ⟨0, ⟨le_rfl, htf.le⟩, Or.inl ⟨h₁, rfl⟩⟩
      · by_cases h₂ : 1 ≤ I₀ * (m - t_f)
        · exact ⟨t_f, ⟨htf.le, le_rfl⟩, Or.inr (Or.inl ⟨h₂, rfl⟩)⟩
        · push Not at h₁ h₂
          let b : ℝ := min t_f m
          have hb_pos : 0 < b := lt_min htf hm
          let f : ℝ → ℝ := fun x ↦ logisticPrevalence I₀ (t_f - x) * (m - x)
          have hf_cont : ContinuousOn f (Icc 0 b) :=
            ((continuous_logisticPrevalence hI₀_cc).comp
              (continuous_const.sub continuous_id)).mul
              (continuous_const.sub continuous_id) |>.continuousOn
          have hf0 : 1 < f 0 := by
            have h0 : f 0 = logisticPrevalence I₀ t_f * m := by dsimp only [f]; simp
            rw [h0]
            by_contra hle; push Not at hle
            exact not_lt_of_ge ((logisticPrevalence_mul_le_one_iff hI₀_cc).mp hle) h₁
          have hfb : f b < 1 := by
            dsimp only [f]
            rcases le_total t_f m with hle | hge
            · have hb_eq : b = t_f := min_eq_left hle
              change logisticPrevalence I₀ (t_f - b) * (m - b) < 1
              rw [hb_eq, sub_self, logisticPrevalence_zero]; exact h₂
            · have hb_eq : b = m := min_eq_right hge
              change logisticPrevalence I₀ (t_f - b) * (m - b) < 1
              rw [hb_eq, sub_self, mul_zero]; exact zero_lt_one
          obtain ⟨x_star, hx_cc, hx_eq⟩ := intermediate_value_Icc' hb_pos.le hf_cont
            ⟨hfb.le, hf0.le⟩
          have hx_ne0 : x_star ≠ 0 := fun h0 ↦ by rw [h0] at hx_eq; linarith
          have hx_neb : x_star ≠ b := fun hb ↦ by rw [hb] at hx_eq; linarith
          have hx_lt_b : x_star < b := lt_of_le_of_ne hx_cc.2 hx_neb
          have hmx_pos : 0 < m - x_star := by
            linarith [lt_of_lt_of_le hx_lt_b (min_le_right t_f m)]
          have hx_oo : x_star ∈ Ioo 0 t_f :=
            ⟨lt_of_le_of_ne hx_cc.1 hx_ne0.symm, lt_of_lt_of_le hx_lt_b (min_le_left t_f m)⟩
          refine ⟨x_star, Ioo_subset_Icc_self hx_oo, Or.inr (Or.inr ⟨hx_oo, ?_⟩)⟩
          dsimp only [f] at hx_eq
          exact eq_one_div_of_mul_eq_one_left hx_eq
    obtain ⟨x_star, hx_mem, hreg⟩ := hex
    refine ⟨x_star, ⟨hx_mem, hreg⟩, fun y hy ↦ ?_⟩
    obtain ⟨hy_mem, hy_reg⟩ := hy
    by_contra hne
    have h1 := (isDSISDGStrictNash_iff.mp (isDSISDGESS_iff.mp (hess_of_reg hx_mem hreg)).1).2
      y hy_mem hne
    have h2 := (isDSISDGInvasionStable_iff.mp
      (isDSISDGESS_iff.mp (hess_of_reg hy_mem hy_reg)).2).2 x_star hx_mem (Ne.symm hne)
    linarith
  · obtain ⟨I_d, Φ_d, hbvp_d⟩ := delayStrategy_isDecisionPotentialBVP hm htf hI₀ hreg
    have hbvp_c := isSISDGNashEquilibrium_implies_decisionPotentialBVP hm htf.le hI₀ hnash
    exact ((unique_decisionPotentialBVP hm htf.le hI₀).2 hbvp_c hbvp_d).2

/-- Every canonical two-phase delay strategy satisfying the three-regime equilibrium condition is a
Nash equilibrium of the full normalized SISDG (`m > 0`, `t_f > 0`, `I₀ ∈ (0, 1]`). -/
theorem exists_sisdg_nash_equilibrium_delayStrategy {m t_f I₀ x_star : ℝ} (hm : 0 < m)
    (htf : 0 < t_f) (hI₀ : I₀ ∈ Ioc 0 1)
    (hreg : (I₀ * (1 + (m - 1) * Real.exp t_f) ≤ 1 ∧ x_star = 0) ∨
      (I₀ * (m - t_f) ≥ 1 ∧ x_star = t_f) ∨
      (x_star ∈ Ioo 0 t_f ∧ logisticPrevalence I₀ (t_f - x_star) = 1 / (m - x_star))) :
    IsSISDGNashEquilibrium m t_f I₀ (delayStrategy m t_f x_star) := by
  obtain ⟨I, Φ, hbvp⟩ := delayStrategy_isDecisionPotentialBVP hm htf hI₀ hreg
  obtain ⟨hsol, _⟩ := isDecisionPotentialBVP_iff.mp hbvp
  obtain ⟨hI_init, _, _, hI_cont, _, hint_I, _, F_bvp, hF_bvp⟩ :=
    isDecisionPotentialSolution_iff.mp hsol
  have hI₀_cc : I₀ ∈ Icc 0 1 := ⟨hI₀.1.le, hI₀.2⟩
  have hc_pw : IsPiecewiseContinuousOn (delayStrategy m t_f x_star) 0 t_f :=
    isPiecewiseContinuousOn_delayStrategy m t_f x_star
  have hc_adm : IsAdmissibleSISDGStrategy t_f (delayStrategy m t_f x_star) :=
    isAdmissibleSISDGStrategy_iff.mpr ⟨hc_pw, fun t _ ↦ delayStrategy_nonneg hm.le t_f x_star t⟩
  have hI_eq := eq_sisdgPrevalence htf.le hI₀_cc hc_pw
    (isSISDGPrevalence_iff.mpr ⟨hI_init, hI_cont, hint_I, F_bvp, fun t ht ↦ (hF_bvp t ht).2.1⟩)
  obtain ⟨V₀, hfil, hVtf⟩ := (filippovIV_zero_terminal_iff_decisionPotentialBVP htf.le hI₀).mp hbvp
  have hfil' := isFilippovIVSolution_iff.mp hfil
  have hadj : IsSISDGAdjoint m t_f (delayStrategy m t_f x_star)
      (sisdgPrevalence m I₀ (delayStrategy m t_f x_star)) (fun t ↦ Φ t / I t - 1) := by
    rw [isSISDGAdjoint_iff]
    refine ⟨hVtf, hfil'.2.2.2.2.1, ?_, hfil'.2.2.2.2.2.2.2.choose, fun t ht ↦ ?_⟩
    · exact hfil'.2.2.2.2.2.2.1.congr fun t ht ↦ by
        rw [uIoc_of_le htf.le] at ht; rw [hI_eq t (Ioc_subset_Icc_self ht)]
    · exact (hfil'.2.2.2.2.2.2.2.choose_spec t ht).2.2.congr_deriv
        (by nth_rw 1 [hI_eq t (Ioo_subset_Icc_self ht.1)])
  have hV_eq := eq_sisdgAdjoint htf.le hI₀_cc hc_pw hc_pw hadj
  have hI_mem := (hsol.pos_and_strictMonoOn hm htf.le hI₀
    (decisionPotentialBVP_init_mem_Ioc hm htf.le hI₀ hbvp).1).1
  refine pontryagin_sufficiency_nash hm htf.le hI₀_cc hc_adm ⟨F_bvp, fun t ht ↦ ?_⟩
  have hbr := (hF_bvp t ht).1
  have ht_cc := Ioo_subset_Icc_self ht.1
  have hIt_ne : I t ≠ 0 := (hI₀.1.trans_le (hI_mem t ht_cc).1).ne'
  have hΦ_eq : sisdgPrevalence m I₀ (delayStrategy m t_f x_star) t *
      (sisdgAdjoint m t_f I₀ (delayStrategy m t_f x_star) (delayStrategy m t_f x_star) t + 1) =
      Φ t := by
    rw [← hI_eq t ht_cc, ← hV_eq t ht_cc]; field_simp [hIt_ne]; ring
  rwa [hΦ_eq]

/-- Every admissible decision-potential BVP solution is a subgame-perfect Nash equilibrium of the
full normalized SISDG (`m > 0`, `t_f ≥ 0`, `I₀ ∈ (0, 1]`). -/
theorem isDecisionPotentialBVP_implies_subgamePerfect_nash {m t_f I₀ : ℝ} {I Φ c : ℝ → ℝ}
    (hm : 0 < m) (htf : 0 ≤ t_f) (hI₀ : I₀ ∈ Ioc 0 1)
    (hc_adm : IsAdmissibleSISDGStrategy t_f c)
    (hbvp : IsDecisionPotentialBVP m t_f I₀ I Φ c) :
    IsSubgamePerfectSISDGNash m t_f I₀ c := by
  classical
  obtain ⟨hc_pw, hc_nn⟩ := isAdmissibleSISDGStrategy_iff.mp hc_adm
  obtain ⟨hsol, hterm⟩ := isDecisionPotentialBVP_iff.mp hbvp
  obtain ⟨hI_init, _, _, hI_cont, hΦ_cont, hint_I, _, F₂, hF₂_spec⟩ :=
    isDecisionPotentialSolution_iff.mp hsol
  rw [isSubgamePerfectSISDGNash_iff]
  refine ⟨hc_adm, fun t₀ ht₀ ↦ ?_⟩
  let T : ℝ := t_f - t₀
  have hT_nn : 0 ≤ T := sub_nonneg.mpr ht₀.2
  let I_s : ℝ → ℝ := fun s ↦ I (t₀ + s)
  let Φ_s : ℝ → ℝ := fun s ↦ Φ (t₀ + s)
  let c_s : ℝ → ℝ := fun s ↦ c (t₀ + s)
  have hI_mem := (hsol.pos_and_strictMonoOn hm htf hI₀
    (decisionPotentialBVP_init_mem_Ioc hm htf hI₀ hbvp).1).1
  have hIt₀_ioc : I t₀ ∈ Ioc 0 1 := ⟨hI₀.1.trans_le (hI_mem t₀ ht₀).1, (hI_mem t₀ ht₀).2⟩
  have hIt₀_cc : I t₀ ∈ Icc 0 1 := ⟨hIt₀_ioc.1.le, hIt₀_ioc.2⟩
  have hI_eq_prev := eq_sisdgPrevalence htf ⟨hI₀.1.le, hI₀.2⟩ hc_pw
    (isSISDGPrevalence_iff.mpr ⟨hI_init, hI_cont, hint_I, F₂, fun t ht ↦ (hF₂_spec t ht).2.1⟩)
  obtain ⟨F₁, M, hF₁_cont, hF₁_bdd⟩ := isPiecewiseContinuousOn_iff.mp hc_pw
  let F' : Finset ℝ := F₁.image (fun x ↦ x - t₀)
  have hc_s_pw : IsPiecewiseContinuousOn c_s 0 T := by
    rw [isPiecewiseContinuousOn_iff]
    refine ⟨F', M, ?_, fun s hs ↦ hF₁_bdd (t₀ + s)
      ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩⟩
    refine hF₁_cont.comp (continuous_const.add continuous_id).continuousOn fun s hs ↦ ?_
    refine ⟨⟨by linarith [ht₀.1, hs.1.1], by linarith [hs.1.2]⟩, fun hmem ↦ hs.2 ?_⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨t₀ + s, Finset.mem_coe.mp hmem, by ring⟩)
  have hc_s_adm : IsAdmissibleSISDGStrategy T c_s :=
    isAdmissibleSISDGStrategy_iff.mpr
      ⟨hc_s_pw, fun s hs ↦ hc_nn (t₀ + s) ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩⟩
  have hIs_cont : ContinuousOn I_s (Icc 0 T) :=
    hI_cont.comp (continuous_const.add continuous_id).continuousOn
      fun s hs ↦ ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩
  have hΦs_cont : ContinuousOn Φ_s (Icc 0 T) :=
    hΦ_cont.comp (continuous_const.add continuous_id).continuousOn
      fun s hs ↦ ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩
  let F₂' : Finset ℝ := F₂.image (fun x ↦ x - t₀)
  have hcont_I_rhs : Continuous fun q : ℝ × ℝ × ℝ ↦ thresholdRisk m q.1 * q.2.1 * (1 - q.2.1) :=
    (((continuous_thresholdRisk' m).comp continuous_fst).mul
      (continuous_fst.comp continuous_snd)).mul
      (continuous_const.sub (continuous_fst.comp continuous_snd))
  have hcont_Φ_rhs : Continuous fun q : ℝ × ℝ × ℝ ↦ thresholdRisk m q.1 * q.2.1 + q.1 * q.2.2 :=
    (((continuous_thresholdRisk' m).comp continuous_fst).mul
      (continuous_fst.comp continuous_snd)).add
      (continuous_fst.mul (continuous_snd.comp continuous_snd))
  have hint_I_s := hc_s_pw.intervalIntegrable_comp₃
    (fun q ↦ thresholdRisk m q.1 * q.2.1 * (1 - q.2.1)) hT_nn hIs_cont hIs_cont hcont_I_rhs
  have hint_Φ_s := hc_s_pw.intervalIntegrable_comp₃
    (fun q ↦ thresholdRisk m q.1 * q.2.1 + q.1 * q.2.2) hT_nn hΦs_cont hIs_cont hcont_Φ_rhs
  have hderiv_s : ∀ s ∈ Ioo 0 T \ (F₂' : Set ℝ),
      InBestResponseControlSet m (Φ_s s) (c_s s) ∧
        HasDerivAt I_s (thresholdRisk m (c_s s) * I_s s * (1 - I_s s)) s ∧
        HasDerivAt Φ_s (thresholdRisk m (c_s s) * Φ_s s + c_s s * I_s s) s := by
    intro s hs
    have hnot : t₀ + s ∉ (F₂ : Set ℝ) := fun hmem ↦ hs.2
      (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨t₀ + s, Finset.mem_coe.mp hmem, by ring⟩))
    obtain ⟨hbr, hId, hΦd⟩ := hF₂_spec (t₀ + s)
      ⟨⟨by linarith [ht₀.1, hs.1.1], by linarith [hs.1.2]⟩, hnot⟩
    have hshift : HasDerivAt (fun u : ℝ ↦ t₀ + u) 1 s :=
      ((hasDerivAt_id s).const_add t₀).congr_deriv (by simp)
    exact ⟨hbr, (hId.comp s hshift).congr_deriv (by dsimp only [I_s, c_s]; ring),
      (hΦd.comp s hshift).congr_deriv (by dsimp only [Φ_s, I_s, c_s]; ring)⟩
  have hbvp_s : IsDecisionPotentialBVP m T (I t₀) I_s Φ_s c_s :=
    isDecisionPotentialBVP_iff.mpr
      ⟨isDecisionPotentialSolution_iff.mpr
        ⟨by simp [I_s], by simp [Φ_s], hc_s_pw, hIs_cont, hΦs_cont, hint_I_s, hint_Φ_s,
          F₂', hderiv_s⟩,
        by dsimp only [Φ_s, I_s, T]; rw [add_sub_cancel, hterm]⟩
  have hIs_eq := eq_sisdgPrevalence hT_nn hIt₀_cc hc_s_pw
    (isSISDGPrevalence_iff.mpr ⟨by simp [I_s], hIs_cont, hint_I_s,
      F₂', fun s hs ↦ (hderiv_s s hs).2.1⟩)
  obtain ⟨V₀, hfil_s, hVtf_s⟩ :=
    (filippovIV_zero_terminal_iff_decisionPotentialBVP hT_nn hIt₀_ioc).mp hbvp_s
  have hfil_s' := isFilippovIVSolution_iff.mp hfil_s
  have hadj_s : IsSISDGAdjoint m T c_s (sisdgPrevalence m (I t₀) c_s)
      (fun s ↦ Φ_s s / I_s s - 1) := by
    rw [isSISDGAdjoint_iff]
    refine ⟨hVtf_s, hfil_s'.2.2.2.2.1, ?_, hfil_s'.2.2.2.2.2.2.2.choose, fun s hs ↦ ?_⟩
    · exact hfil_s'.2.2.2.2.2.2.1.congr fun s hs ↦ by
        rw [uIoc_of_le hT_nn] at hs; rw [hIs_eq s (Ioc_subset_Icc_self hs)]
    · exact (hfil_s'.2.2.2.2.2.2.2.choose_spec s hs).2.2.congr_deriv
        (by nth_rw 1 [hIs_eq s (Ioo_subset_Icc_self hs.1)])
  have hV_eq := eq_sisdgAdjoint hT_nn hIt₀_cc hc_s_pw hc_s_pw hadj_s
  rw [← hI_eq_prev t₀ ht₀]
  refine pontryagin_sufficiency_nash hm hT_nn hIt₀_cc hc_s_adm ⟨F₂', fun s hs ↦ ?_⟩
  have hbr := (hderiv_s s hs).1
  have hs_cc := Ioo_subset_Icc_self hs.1
  have hIst_ne : I_s s ≠ 0 :=
    (hI₀.1.trans_le (hI_mem (t₀ + s) ⟨by linarith [ht₀.1, hs_cc.1], by linarith [hs_cc.2]⟩).1).ne'
  have hΦ_eq : sisdgPrevalence m (I t₀) c_s s * (sisdgAdjoint m T (I t₀) c_s c_s s + 1) =
      Φ_s s := by
    rw [← hIs_eq s hs_cc, ← hV_eq s hs_cc]; field_simp [hIst_ne]; ring
  rwa [hΦ_eq]

/-- Every canonical equilibrium delay strategy is subgame-perfect Nash in the full normalized
SISDG (`m > 0`, `t_f > 0`, `I₀ ∈ (0, 1]`). -/
theorem exists_subgamePerfect_sisdg_nash_delayStrategy {m t_f I₀ x_star : ℝ} (hm : 0 < m)
    (htf : 0 < t_f) (hI₀ : I₀ ∈ Ioc 0 1)
    (hreg : (I₀ * (1 + (m - 1) * Real.exp t_f) ≤ 1 ∧ x_star = 0) ∨
      (I₀ * (m - t_f) ≥ 1 ∧ x_star = t_f) ∨
      (x_star ∈ Ioo 0 t_f ∧ logisticPrevalence I₀ (t_f - x_star) = 1 / (m - x_star))) :
    IsSubgamePerfectSISDGNash m t_f I₀ (delayStrategy m t_f x_star) := by
  obtain ⟨I, Φ, hbvp⟩ := delayStrategy_isDecisionPotentialBVP hm htf hI₀ hreg
  exact isDecisionPotentialBVP_implies_subgamePerfect_nash hm htf.le hI₀
    (isAdmissibleSISDGStrategy_iff.mpr
      ⟨isPiecewiseContinuousOn_delayStrategy m t_f x_star,
        fun t _ ↦ delayStrategy_nonneg hm.le t_f x_star t⟩) hbvp

private lemma twoPhase_formula_eq {m I₀ Φ₀ : ℝ} (hm : 0 < m) (hI₀ : I₀ ∈ Ioc 0 1)
    (hΦ₀ : 0 < Φ₀) :
    twoPhaseTerminalTime m I₀ (transitionTime m Φ₀) =
      m - Real.log (m * Φ₀) - (m * (1 - I₀) * Φ₀ + I₀) / I₀ := by
  have hexp : Real.exp (-transitionTime m Φ₀) = m * Φ₀ := by
    rw [transitionTime_apply, neg_neg, Real.exp_log (mul_pos hm hΦ₀)]
  have hden_pos : 0 < I₀ + (1 - I₀) * (m * Φ₀) :=
    hexp ▸ logistic_den_pos' ⟨hI₀.1.le, hI₀.2⟩ (transitionTime m Φ₀)
  rw [twoPhaseTerminalTime_apply, logisticPrevalence_apply, hexp, transitionTime_apply]
  field_simp [hI₀.1.ne', hden_pos.ne']; ring

/-- **Section 6 Corollary**: exact terminal-time formulas `t_f(Φ₀)` in all three regimes for
`m > 0`, `I₀ ∈ (0, 1]`, and `Φ₀ ∈ (0, I₀]`, including the explicit two-phase formula
`t_f(Φ₀) = m - log (m * Φ₀) - (m * (1 - I₀) * Φ₀ + I₀) / I₀`. -/
theorem terminal_time_of_init_potential {m I₀ Φ₀ : ℝ} (hm : 0 < m) (hI₀ : I₀ ∈ Ioc 0 1)
    (hΦ₀ : Φ₀ ∈ Ioc 0 I₀) :
    (1 / m ≤ Φ₀ → shootingTerminalTime m I₀ Φ₀ = m * (I₀ - Φ₀) / I₀) ∧
    (Φ₀ < 1 / m → m * (1 - I₀) * Φ₀ ≤ (m - 1) * I₀ →
      shootingTerminalTime m I₀ Φ₀ =
        m - Real.log (m * Φ₀) - (m * (1 - I₀) * Φ₀ + I₀) / I₀) ∧
    (Φ₀ < 1 / m → (m - 1) * I₀ < m * (1 - I₀) * Φ₀ →
      shootingTerminalTime m I₀ Φ₀ = Real.log (1 / Φ₀ - (1 - I₀) / I₀)) := by
  refine ⟨fun h₁ ↦ ?_, fun h₁ h₂ ↦ ?_, fun h₁ h₂ ↦ ?_⟩
  · rw [shootingTerminalTime_apply, ite_eq_left h₁]
  · rw [shootingTerminalTime_apply, ite_eq_right (not_le_of_gt h₁), ite_eq_left h₂,
      twoPhase_formula_eq hm hI₀ hΦ₀.1]
  · rw [shootingTerminalTime_apply, ite_eq_right (not_le_of_gt h₁),
      ite_eq_right (not_le_of_gt h₂), zeroPhaseCrossingTime_apply]

/-- **Section 6 Corollary Boundary Agreement**: the three closed-form terminal-time formulas
agree with `shootingTerminalTime` and with one another along both regime boundaries
`Φ₀ = 1 / m` and `Φ₀ = (m - 1) * I₀ / (m * (1 - I₀))`. -/
theorem terminal_time_boundary_agreement :
    (∀ {m I₀ : ℝ}, 0 < m → I₀ ∈ Ioc 0 1 → 1 / m ≤ I₀ →
      let Φ₀ : ℝ := 1 / m
      m * (I₀ - Φ₀) / I₀ = m - Real.log (m * Φ₀) - (m * (1 - I₀) * Φ₀ + I₀) / I₀ ∧
        shootingTerminalTime m I₀ Φ₀ = m * (I₀ - Φ₀) / I₀) ∧
    (∀ {m I₀ : ℝ}, 1 < m → I₀ ∈ Ioo 0 1 →
      let Φ₀ : ℝ := (m - 1) * I₀ / (m * (1 - I₀))
      Φ₀ ≤ I₀ →
        m - Real.log (m * Φ₀) - (m * (1 - I₀) * Φ₀ + I₀) / I₀ =
          Real.log (1 / Φ₀ - (1 - I₀) / I₀) ∧
          shootingTerminalTime m I₀ Φ₀ = Real.log (1 / Φ₀ - (1 - I₀) / I₀)) := by
  refine ⟨fun {m I₀} hm hI₀ hle ↦ ?_, fun {m I₀} hm1 hI₀ hle ↦ ?_⟩
  · have hΦ₀ : (1 / m : ℝ) ∈ Ioc 0 I₀ := ⟨div_pos zero_lt_one hm, hle⟩
    exact ⟨by rw [← twoPhase_formula_eq hm hI₀ hΦ₀.1, twoPhaseTerminalTime_at_inv_eff hm hI₀],
      (terminal_time_of_init_potential hm hI₀ hΦ₀).1 le_rfl⟩
  · set Φ₀ : ℝ := (m - 1) * I₀ / (m * (1 - I₀))
    have hm : 0 < m := zero_lt_one.trans hm1
    have h1I₀ : 0 < 1 - I₀ := sub_pos.mpr hI₀.2
    have hΦ₀ : Φ₀ ∈ Ioc 0 I₀ := ⟨div_pos (mul_pos (sub_pos.mpr hm1) hI₀.1) (mul_pos hm h1I₀), hle⟩
    have hI₀_oc : I₀ ∈ Ioc 0 1 := ⟨hI₀.1, hI₀.2.le⟩
    have hbnd : m * (1 - I₀) * Φ₀ = (m - 1) * I₀ := by
      dsimp only [Φ₀]; field_simp [hm.ne', h1I₀.ne']
    have heq : m - Real.log (m * Φ₀) - (m * (1 - I₀) * Φ₀ + I₀) / I₀ =
        Real.log (1 / Φ₀ - (1 - I₀) / I₀) := by
      rw [← twoPhase_formula_eq hm hI₀_oc hΦ₀.1,
        twoPhaseTerminalTime_at_boundary hm hI₀_oc hΦ₀ hbnd, zeroPhaseCrossingTime_apply]
    refine ⟨heq, ?_⟩
    by_cases hlt : Φ₀ < 1 / m
    · rw [(terminal_time_of_init_potential hm hI₀_oc hΦ₀).2.1 hlt hbnd.le, heq]
    · have hge : 1 / m ≤ Φ₀ := not_lt.mp hlt
      have hΦ_inv : Φ₀ = 1 / m := eq_one_div_of_mul_eq_one_right (by
        have h1 : 1 ≤ m * Φ₀ := ((div_le_iff₀ hm).mp hge).trans_eq (mul_comm _ _)
        nlinarith [hI₀.1])
      rw [(terminal_time_of_init_potential hm hI₀_oc hΦ₀).1 hge, hΦ_inv,
        ← twoPhaseTerminalTime_at_inv_eff hm hI₀_oc,
        twoPhase_formula_eq hm hI₀_oc (div_pos zero_lt_one hm), ← hΦ_inv, heq]

/-- **Section 6 Corollary 7 (`main.tex:1303`) Discrepancy Witness**: at `m = 2`, `I₀ = 1 / 4`,
`Φ₀ = 1 / 4`, the single-phase `c* = 0` BVP terminates immediately at `t_f = 0`, whereas the
formula `log (1 / (Φ₀ * I₀) - (1 - I₀) / I₀)` printed in `arXiv:2603.12107v3` gives
`log 13 > 2 ≠ 0`. -/
theorem section6_corollary_zero_phase_erratum_witness :
    let m : ℝ := 2
    let I₀ : ℝ := 1 / 4
    let Φ₀ : ℝ := 1 / 4
    0 < m ∧ I₀ ∈ Ioc 0 1 ∧ Φ₀ ∈ Ioc 0 I₀ ∧ Φ₀ < 1 / m ∧
      (m - 1) * I₀ < m * (1 - I₀) * Φ₀ ∧
      shootingTerminalTime m I₀ Φ₀ = 0 ∧
      Real.log (1 / Φ₀ - (1 - I₀) / I₀) = 0 ∧
      2 < Real.log (1 / (Φ₀ * I₀) - (1 - I₀) / I₀) := by
  dsimp only
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num,
    by norm_num, ?_, by norm_num, ?_⟩
  · rw [shootingTerminalTime_apply, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      zeroPhaseCrossingTime_apply]
    norm_num
  · rw [show (1 : ℝ) / ((1 / 4) * (1 / 4)) - (1 - 1 / 4) / (1 / 4) = 13 by norm_num,
      lt_iff_not_ge]
    intro hle
    have hexp : (13 : ℝ) ≤ Real.exp 2 :=
      Real.exp_log (show (0 : ℝ) < 13 by norm_num) ▸ Real.exp_le_exp.mpr hle
    have hq_le : Real.exp (1 / 3) ≤ 3 / 2 := by
      have h1 : (2 : ℝ) / 3 ≤ Real.exp (-(1 / 3 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1; linarith
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hq_le 6
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow; linarith

/-- `delayEquilibriumDuration m I₀ t_f` lies in `[0, t_f]` and satisfies the three-regime
characterization of `unique_sisdg_nash_equilibrium` when `m > 0`, `t_f > 0`, and `I₀ ∈ (0, 1]`. -/
theorem delayEquilibriumDuration_satisfies_three_regimes {m t_f I₀ : ℝ} (hm : 0 < m)
    (htf : 0 < t_f) (hI₀ : I₀ ∈ Ioc 0 1) :
    let x_star := delayEquilibriumDuration m I₀ t_f
    x_star ∈ Icc 0 t_f ∧
      ((I₀ * (1 + (m - 1) * Real.exp t_f) ≤ 1 ∧ x_star = 0) ∨
        (I₀ * (m - t_f) ≥ 1 ∧ x_star = t_f) ∨
        (x_star ∈ Ioo 0 t_f ∧ logisticPrevalence I₀ (t_f - x_star) = 1 / (m - x_star))) := by
  intro x_star
  have hI₀_cc : I₀ ∈ Icc 0 1 := ⟨hI₀.1.le, hI₀.2⟩
  refine ⟨delayEquilibriumDuration_mem_Icc htf hI₀_cc m, ?_⟩
  dsimp only [x_star]
  rw [delayEquilibriumDuration_apply]
  split_ifs with h₁ h₂
  · exact Or.inl ⟨h₁.le, rfl⟩
  · exact Or.inr (Or.inl ⟨h₂.le, rfl⟩)
  · push Not at h₁ h₂
    have hx_def : m - 1 - Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f)) =
        delayEquilibriumDuration m I₀ t_f := (delayEquilibriumDuration_of_interior h₁ h₂).symm
    have hx_cc := delayEquilibriumDuration_mem_Icc htf hI₀_cc m
    rw [← hx_def] at hx_cc
    have h_eq := delayEquilibriumDuration_prevalence_eq hI₀ h₁ h₂
    rw [← hx_def] at h_eq
    set x := m - 1 - Real.lambertW ((1 / I₀ - 1) * Real.exp (m - 1 - t_f))
    by_cases hx0 : x = 0
    · rw [hx0] at h_eq ⊢
      have hIm : logisticPrevalence I₀ t_f * m ≤ 1 := by
        rw [← sub_zero t_f, h_eq, sub_zero, one_div_mul_cancel hm.ne']
      exact Or.inl ⟨(logisticPrevalence_mul_le_one_iff hI₀_cc).mp hIm, rfl⟩
    · by_cases hxtf : x = t_f
      · rw [hxtf] at h_eq ⊢
        rw [sub_self, logisticPrevalence_zero] at h_eq
        have hmtf_pos : 0 < m - t_f := one_div_pos.mp (h_eq ▸ hI₀.1)
        exact Or.inr (Or.inl ⟨by rw [h_eq, one_div_mul_cancel hmtf_pos.ne'], rfl⟩)
      · exact Or.inr (Or.inr
          ⟨⟨lt_of_le_of_ne hx_cc.1 (Ne.symm hx0), lt_of_le_of_ne hx_cc.2 hxtf⟩, h_eq⟩)

/-- **Main Uniqueness Theorem (closed-form DSISDG characterization)**: for `m > 0`, `t_f > 0`,
and `I₀ ∈ (0, 1]`, every full-game Nash equilibrium `c_star` agrees off a finite set in `[0, t_f]`
with the closed-form delay strategy `delayStrategy m t_f (delayEquilibriumDuration m I₀ t_f)`. -/
theorem unique_sisdg_nash_equilibrium_delayEquilibriumDuration {m t_f I₀ : ℝ} (hm : 0 < m)
    (htf : 0 < t_f) (hI₀ : I₀ ∈ Ioc 0 1) {c_star : ℝ → ℝ}
    (hnash : IsSISDGNashEquilibrium m t_f I₀ c_star) :
    ∃ F : Finset ℝ, ∀ t ∈ Icc 0 t_f \ (F : Set ℝ),
      c_star t = delayStrategy m t_f (delayEquilibriumDuration m I₀ t_f) t :=
  let ⟨hx_mem, hreg⟩ := delayEquilibriumDuration_satisfies_three_regimes hm htf hI₀
  (unique_sisdg_nash_equilibrium hm htf hI₀).2 _ hx_mem hreg c_star hnash

/-- Existence of a full-game Nash equilibrium given by the closed-form Lambert `W₀` two-phase
delay strategy (`m > 0`, `t_f > 0`, `I₀ ∈ (0, 1]`). -/
theorem exists_sisdg_nash_equilibrium_delayEquilibriumDuration {m t_f I₀ : ℝ} (hm : 0 < m)
    (htf : 0 < t_f) (hI₀ : I₀ ∈ Ioc 0 1) :
    IsSISDGNashEquilibrium m t_f I₀
      (delayStrategy m t_f (delayEquilibriumDuration m I₀ t_f)) :=
  exists_sisdg_nash_equilibrium_delayStrategy hm htf hI₀
    (delayEquilibriumDuration_satisfies_three_regimes hm htf hI₀).2

/-- Existence of a subgame-perfect Nash equilibrium given by the closed-form Lambert `W₀`
two-phase delay strategy (`m > 0`, `t_f > 0`, `I₀ ∈ (0, 1]`). -/
theorem exists_subgamePerfect_sisdg_nash_delayEquilibriumDuration {m t_f I₀ : ℝ} (hm : 0 < m)
    (htf : 0 < t_f) (hI₀ : I₀ ∈ Ioc 0 1) :
    IsSubgamePerfectSISDGNash m t_f I₀
      (delayStrategy m t_f (delayEquilibriumDuration m I₀ t_f)) :=
  exists_subgamePerfect_sisdg_nash_delayStrategy hm htf hI₀
    (delayEquilibriumDuration_satisfies_three_regimes hm htf hI₀).2

/-- Uniform positive lower bound on the decision-potential derivative off the exception set `F`:
along any `IsDecisionPotentialSolution` with `m > 0`, `0 ≤ t_f`, `I₀ ∈ (0, 1]`, and `0 < Φ₀`,
`min Φ₀ (I₀ / m) ≤ thresholdRisk m (c t) * Φ t + c t * I t` for all `t ∈ (0, t_f) \ F`, giving
the sharp constant `min Φ₀ (I₀ / m)` stated in Section 6 (`main.tex:1071-1072`) of
`arXiv:2603.12107v3`. -/
theorem IsDecisionPotentialSolution.min_deriv_le {m t_f I₀ Φ₀ : ℝ} {I Φ c : ℝ → ℝ}
    (hm : 0 < m) (htf : 0 ≤ t_f) (hI₀ : I₀ ∈ Ioc 0 1) (hΦ₀ : 0 < Φ₀)
    (hsol : IsDecisionPotentialSolution m t_f I₀ Φ₀ I Φ c) :
    ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 t_f \ (F : Set ℝ),
      min Φ₀ (I₀ / m) ≤ thresholdRisk m (c t) * Φ t + c t * I t ∧
        HasDerivAt Φ (thresholdRisk m (c t) * Φ t + c t * I t) t := by
  obtain ⟨hI_mem, _, hΦ_mono, _⟩ :=
    IsDecisionPotentialSolution.pos_and_strictMonoOn hm htf hI₀ hΦ₀ hsol
  obtain ⟨_, hΦ_init, _, _, _, _, _, F, hF⟩ := isDecisionPotentialSolution_iff.mp hsol
  refine ⟨F, fun t ht ↦ ?_⟩
  obtain ⟨hbr, _, hΦd⟩ := hF t ht
  refine ⟨?_, hΦd⟩
  have hIt := hI_mem t (Ioo_subset_Icc_self ht.1)
  have hΦt_gt : Φ₀ < Φ t := by
    rw [← hΦ_init]
    exact hΦ_mono ⟨le_rfl, htf⟩ (Ioo_subset_Icc_self ht.1) ht.1.1
  rcases inBestResponseControlSet_iff.mp hbr with ⟨_, h0⟩ | ⟨hΦ_eq, hc_mem⟩ | ⟨_, hinv⟩
  · rw [h0, thresholdRisk_zero, one_mul, zero_mul, add_zero]
    exact min_le_of_left_le hΦt_gt.le
  · have hm_le : m * c t ≤ 1 := by
      calc m * c t ≤ m * (1 / m) := mul_le_mul_of_nonneg_left hc_mem.2 hm.le
        _ = 1 := mul_one_div_cancel hm.ne'
    rw [hΦ_eq, thresholdRisk_eq_of_le hm_le]
    have hdiff : 0 ≤ (1 / m - c t) * (1 - I t) :=
      mul_nonneg (sub_nonneg.mpr hc_mem.2) (sub_nonneg.mpr hIt.2)
    have hid : (1 - m * c t) * (1 / m) + c t * I t =
        I t / m + (1 / m - c t) * (1 - I t) := by
      field_simp [hm.ne']; ring
    have hI_div : I₀ / m ≤ I t / m := div_le_div_of_nonneg_right hIt.1 hm.le
    exact min_le_of_right_le (by linarith)
  · rw [hinv, thresholdRisk_apply, mul_one_div_cancel hm.ne', sub_self, max_self,
      zero_mul, zero_add, one_div_mul_eq_div]
    exact min_le_of_right_le (div_le_div_of_nonneg_right hIt.1 hm.le)

/-- **Section 6 (`Φ̇ ≥ min(Φ₀, I₀ / m)`) Sharpness Witness**: at `m = 2`, `I₀ = 3 / 4`,
`Φ₀ = 5 / 8`, `t_f = 1 / 3` (`Φ₀ ∈ (0, I₀]` and `1 / m = 1 / 2 < Φ₀`), `I ≡ 3 / 4`,
`Φ(t) = 5 / 8 + (3 / 8) * t`, `c ≡ 1 / 2` solves `IsDecisionPotentialBVP`, yet `deriv Φ t = 3 / 8`
which is strictly less than `1 / 2 = min Φ₀ (1 / m)` for all `t ∈ (0, t_f)`, confirming that the
`I₀` factor in `min Φ₀ (I₀ / m)` (`main.tex:1071-1072` of `arXiv:2603.12107v3`) is necessary. -/
theorem section6_phi_deriv_lower_bound_erratum_witness :
    let m : ℝ := 2
    let I₀ : ℝ := 3 / 4
    let Φ₀ : ℝ := 5 / 8
    let t_f : ℝ := 1 / 3
    let I : ℝ → ℝ := fun _ ↦ 3 / 4
    let Φ : ℝ → ℝ := fun t ↦ 5 / 8 + (3 / 8) * t
    let c : ℝ → ℝ := fun _ ↦ 1 / 2
    0 < m ∧ 0 < t_f ∧ I₀ ∈ Ioc 0 1 ∧ Φ₀ ∈ Ioc 0 I₀ ∧ Φ 0 = Φ₀ ∧
      IsDecisionPotentialBVP m t_f I₀ I Φ c ∧
      ∀ t ∈ Ioo 0 t_f, deriv Φ t < min Φ₀ (1 / m) := by
  dsimp only
  have htr : thresholdRisk (2 : ℝ) (1 / 2) = 0 := by norm_num [thresholdRisk_apply]
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (5 / 8 : ℝ) + (3 / 8) * s) (3 / 8) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).const_mul (3 / 8 : ℝ)).const_add (5 / 8 : ℝ)
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, isDecisionPotentialBVP_iff.mpr ⟨isDecisionPotentialSolution_iff.mpr
      ⟨rfl, by norm_num, IsPiecewiseContinuousOn.const _ 0 (1 / 3), continuousOn_const,
        by fun_prop, intervalIntegrable_const, by norm_num [htr], ∅, fun t ht ↦ ?_⟩,
      by norm_num⟩, fun t _ ↦ ?_⟩
  · refine ⟨inBestResponseControlSet_iff.mpr (Or.inr (Or.inr ⟨by linarith [ht.1.1], rfl⟩)), ?_, ?_⟩
    · rw [htr]; simpa using hasDerivAt_const t (3 / 4 : ℝ)
    · rw [htr]; exact (hd t).congr_deriv (by norm_num)
  · rw [(hd t).deriv]; norm_num

/-- Unconditional interior non-vacuity witness at `m = 2`, `t_f = 2`, `I₀ = 1 / 4` jointly
satisfying the DSISDG ESS, full-game Nash, subgame-perfect Nash, and BVP hypotheses. -/
theorem sisdg_main_theorems_nonvacuous :
    let m : ℝ := 2
    let t_f : ℝ := 2
    let I₀ : ℝ := 1 / 4
    0 < m ∧ 0 < t_f ∧ I₀ ∈ Ioo 0 1 ∧ delayEquilibriumDuration m I₀ t_f ∈ Ioo 0 t_f ∧
      IsDSISDGESS m t_f I₀ (delayEquilibriumDuration m I₀ t_f) ∧
      IsSISDGNashEquilibrium m t_f I₀ (delayStrategy m t_f (delayEquilibriumDuration m I₀ t_f)) ∧
      IsSubgamePerfectSISDGNash m t_f I₀
        (delayStrategy m t_f (delayEquilibriumDuration m I₀ t_f)) ∧
      ∃ I Φ, IsDecisionPotentialBVP m t_f I₀ I Φ
        (delayStrategy m t_f (delayEquilibriumDuration m I₀ t_f)) := by
  dsimp only
  have hm : (0 : ℝ) < 2 := by norm_num
  have hI₀ : (1 / 4 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hI₀_oc : (1 / 4 : ℝ) ∈ Ioc 0 1 := ⟨hI₀.1, hI₀.2.le⟩
  have hlow : 1 < (1 / 4 : ℝ) * (1 + (2 - 1) * Real.exp 2) := by
    linarith [Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)]
  have hnash := exists_sisdg_nash_equilibrium_delayEquilibriumDuration hm hm hI₀_oc
  exact ⟨hm, hm, hI₀, delayEquilibriumDuration_mem_Ioo hm hI₀ hlow (by norm_num),
    delayEquilibriumDuration_ess hm hm ⟨hI₀.1.le, hI₀.2.le⟩, hnash,
    exists_subgamePerfect_sisdg_nash_delayEquilibriumDuration hm hm hI₀_oc,
    ⟨_, _, isSISDGNashEquilibrium_implies_decisionPotentialBVP hm hm.le hI₀_oc hnash⟩⟩

end GlobalUniqueness

end Papers.arxiv_2603_12107
