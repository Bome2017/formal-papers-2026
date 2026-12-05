module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malhar A. Managoli, Vinod M. Prabhakaran,
   "Memory Constrained Adversarial Hypothesis Testing", arXiv:2605.12063 (v2),
   https://arxiv.org/abs/2605.12063. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_12063/README.md.
-/

public import Papers.arxiv_2605_12063.AchievabilitySubmartingale

/-!
# Achievability Internal-State Occupancy Supermartingale

This module formalizes the internal-state occupancy potential $V^{(s)}$, the corrected occupancy
process $M_n^{(s)} = \tilde{M}_n^{(s)} - V^{(s)}(R_n)$, its supermartingale property under $H = 0$,
and the resulting finite-horizon Cesàro internal-state occupancy bounds establishing
`\label{eq:low_interior_occupancy}` for Managoli and Prabhakaran (`arXiv:2605.12063v2`) under
standard Lean axioms.

## Main declarations
* `potentialVs`, `potentialVs_zero`, `potentialVs_lt`, `potentialVs_eq`, `potentialVs_gt`,
  `potentialVs_last`, `potentialVs_lt_eq_geom_div`, `potentialVs_gt_eq_geom_div`: internal-state
  potential $V^{(s)}$, regime characterizations, and closed-form geometric-series formulas.
* `tildeMsTerm`, `tildeMs`, `processMs`, `stepIncrementMs`, `processMs_historySnoc_sub`:
  uncorrected and corrected occupancy processes $\tilde{M}_n^{(s)}$ and $M_n^{(s)}$ and one-step
  state-transition increments.
* `one_step_drift_processMs_nonpos`, `supermartingale_processMs`: non-positive conditional one-step
  drift and finite-horizon supermartingale theorem under $H = 0$.
* `cesaroStateProb_internal_le_boundary`, `cesaroStateProb_internal_le_max_boundary`: finite-horizon
  Cesàro occupancy bounds for internal states `0 < s.val < S - 1` in terms of boundary Cesàro
  probabilities and $O(1 / n)$ potential variation.

## Source correspondence
* `journal_version.tex` (`arXiv:2605.12063v2`):
  - Section IV (`\label{sec:achievability}`, lines 457–467): internal-state occupancy control
    leading to `\label{eq:low_interior_occupancy}` (proved in `v2` via stationary detailed
    balance of limiting occupation measures, and here via the finite-horizon potential
    supermartingale `M_n^{(s)}`).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2605_12063

open Finset Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! ### Section 1: Internal-State Occupancy Potential `V^{(s)}` and Process `M_n^{(s)}` -/

/-- State potential `V^{(s)} : Fin S → ℝ` for the internal-state occupancy supermartingale
`M_n^{(s)} = M̃_n^{(s)} - V^{(s)}(R_n)`, defined with finite geometric sums so it is well-defined
for all `γ₀ > 0` and `η ∈ (0, 1 / 2]` including `γ₀ = 1` and `η = 1 / 2`. -/
noncomputable def potentialVs (S : ℕ) (s : Fin S) (δ κ η γ0 ρ0Plus ρ0Minus : ℝ) (t : Fin S) :
    ℝ :=
  let a := (1 - η) / η
  let g := γ0⁻¹
  if t.val = 0 then
    a * ((∑ j ∈ Icc 1 s.val, g ^ j) - δ * ρ0Plus * g ^ s.val)
  else if t.val < s.val then
    a * (∑ j ∈ Icc 1 (s.val - t.val), g ^ j)
  else if t.val = S - 1 then
    (∑ j ∈ range (S - 1 - s.val), a ^ j) - κ * δ * ρ0Minus * a ^ (S - 2 - s.val)
  else if t.val = s.val then
    1
  else
    ∑ j ∈ range (t.val - s.val), a ^ j

theorem potentialVs_def (S : ℕ) (s : Fin S) (δ κ η γ0 ρ0Plus ρ0Minus : ℝ) (t : Fin S) :
    potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus t =
      let a := (1 - η) / η
      let g := γ0⁻¹
      if t.val = 0 then
        a * ((∑ j ∈ Icc 1 s.val, g ^ j) - δ * ρ0Plus * g ^ s.val)
      else if t.val < s.val then
        a * (∑ j ∈ Icc 1 (s.val - t.val), g ^ j)
      else if t.val = S - 1 then
        (∑ j ∈ range (S - 1 - s.val), a ^ j) - κ * δ * ρ0Minus * a ^ (S - 2 - s.val)
      else if t.val = s.val then
        1
      else
        ∑ j ∈ range (t.val - s.val), a ^ j := by rfl

private theorem sum_Icc_one_succ (g : ℝ) (m : ℕ) :
    (∑ j ∈ Icc 1 (m + 1), g ^ j) = (∑ j ∈ Icc 1 m, g ^ j) + g ^ (m + 1) := by
  have h_eq : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
    ext i; simp only [mem_Icc, mem_insert]; omega
  rw [h_eq, sum_insert (show m + 1 ∉ Icc 1 m by simp only [mem_Icc]; omega), add_comm]

private theorem sum_Icc_one_inv_pow {γ0 : ℝ} (hγ0_ne0 : γ0 ≠ 0) (hγ0_ne1 : γ0 ≠ 1) (m : ℕ) :
    (∑ j ∈ Icc 1 m, γ0⁻¹ ^ j) = (γ0 ^ m - 1) / (γ0 ^ m * (γ0 - 1)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hsub : γ0 - 1 ≠ 0 := sub_ne_zero.mpr hγ0_ne1
    have hpowk : γ0 ^ k ≠ 0 := pow_ne_zero k hγ0_ne0
    have hpowk1 : γ0 ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hγ0_ne0
    rw [sum_Icc_one_succ, ih, inv_pow]
    field_simp [hsub, hpowk, hpowk1]
    rw [pow_succ]; ring

/-- Value of `potentialVs` at the left boundary `t.val = 0`. -/
theorem potentialVs_zero {S : ℕ} (s : Fin S) (δ κ η γ0 ρ0Plus ρ0Minus : ℝ)
    {t : Fin S} (ht : t.val = 0) :
    potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus t =
      ((1 - η) / η) * ((∑ j ∈ Icc 1 s.val, γ0⁻¹ ^ j) - δ * ρ0Plus * γ0⁻¹ ^ s.val) := by
  unfold potentialVs; simp [ht]

/-- Value of `potentialVs` on internal states strictly to the left of `s` (`0 < t.val < s.val`). -/
theorem potentialVs_lt {S : ℕ} (s : Fin S) (δ κ η γ0 ρ0Plus ρ0Minus : ℝ)
    {t : Fin S} (ht0 : 0 < t.val) (hts : t.val < s.val) :
    potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus t =
      ((1 - η) / η) * (∑ j ∈ Icc 1 (s.val - t.val), γ0⁻¹ ^ j) := by
  unfold potentialVs; simp [show t.val ≠ 0 by omega, hts]

/-- Value of `potentialVs` at the target internal state `t.val = s.val`. -/
theorem potentialVs_eq {S : ℕ} {s : Fin S} (hs0 : 0 < s.val) (hsS : s.val < S - 1)
    (δ κ η γ0 ρ0Plus ρ0Minus : ℝ) {t : Fin S} (ht : t.val = s.val) :
    potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus t = 1 := by
  unfold potentialVs
  simp [ht, show s.val ≠ 0 by omega, show s.val ≠ S - 1 by omega]

/-- Value of `potentialVs` on internal states strictly to the right of `s`
(`s.val < t.val < S - 1`). -/
theorem potentialVs_gt {S : ℕ} (s : Fin S) (δ κ η γ0 ρ0Plus ρ0Minus : ℝ)
    {t : Fin S} (hts : s.val < t.val) (htS : t.val < S - 1) :
    potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus t =
      ∑ j ∈ range (t.val - s.val), ((1 - η) / η) ^ j := by
  unfold potentialVs
  simp [show t.val ≠ 0 by omega, show ¬ t.val < s.val by omega,
    show t.val ≠ S - 1 by omega, show t.val ≠ s.val by omega]

/-- Value of `potentialVs` at the right boundary `t.val = S - 1`. -/
theorem potentialVs_last {S : ℕ} {s : Fin S} (hsS : s.val < S - 1)
    (δ κ η γ0 ρ0Plus ρ0Minus : ℝ) {t : Fin S} (ht : t.val = S - 1) :
    potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus t =
      (∑ j ∈ range (S - 1 - s.val), ((1 - η) / η) ^ j) -
        κ * δ * ρ0Minus * ((1 - η) / η) ^ (S - 2 - s.val) := by
  unfold potentialVs
  simp [ht, show S - 1 ≠ 0 by omega, show ¬ S - 1 < s.val by omega]

/-- Closed-form geometric-series expression for `potentialVs` on `0 < t.val < s.val` when
`γ₀ ≠ 0` and `γ₀ ≠ 1`. -/
theorem potentialVs_lt_eq_geom_div {S : ℕ} (s : Fin S) (δ κ η γ0 ρ0Plus ρ0Minus : ℝ)
    (hγ0_ne0 : γ0 ≠ 0) (hγ0_ne1 : γ0 ≠ 1) {t : Fin S} (ht0 : 0 < t.val) (hts : t.val < s.val) :
    potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus t =
      ((1 - η) / η) * ((γ0 ^ (s.val - t.val) - 1) / (γ0 ^ (s.val - t.val) * (γ0 - 1))) := by
  rw [potentialVs_lt s δ κ η γ0 ρ0Plus ρ0Minus ht0 hts, sum_Icc_one_inv_pow hγ0_ne0 hγ0_ne1]

/-- Closed-form geometric-series expression for `potentialVs` on `s.val < t.val < S - 1` when
`(1 - η) / η ≠ 1`. -/
theorem potentialVs_gt_eq_geom_div {S : ℕ} (s : Fin S) (δ κ η γ0 ρ0Plus ρ0Minus : ℝ)
    (ha : (1 - η) / η ≠ 1) {t : Fin S} (hts : s.val < t.val) (htS : t.val < S - 1) :
    potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus t =
      (((1 - η) / η) ^ (t.val - s.val) - 1) / (((1 - η) / η) - 1) := by
  rw [potentialVs_gt s δ κ η γ0 ρ0Plus ρ0Minus hts htS, geom_sum_eq ha]

/-- Single-step indicator reward in `M̃_n^{(s)}` upon entering state `t`. -/
noncomputable def tildeMsTerm (S : ℕ) (s : Fin S) (δ κ η γ0 ρ0Plus ρ0Minus : ℝ) (t : Fin S) :
    ℝ :=
  let a := (1 - η) / η
  let g := γ0⁻¹
  (if t.val = s.val then (1 : ℝ) else 0) -
    δ * (a * g ^ s.val * ρ0Plus * (if t.val = 0 then (1 : ℝ) else 0) +
      κ * a ^ (S - 2 - s.val) * ρ0Minus * (if t.val = S - 1 then (1 : ℝ) else 0))

theorem tildeMsTerm_def (S : ℕ) (s : Fin S) (δ κ η γ0 ρ0Plus ρ0Minus : ℝ) (t : Fin S) :
    tildeMsTerm S s δ κ η γ0 ρ0Plus ρ0Minus t =
      let a := (1 - η) / η
      let g := γ0⁻¹
      (if t.val = s.val then (1 : ℝ) else 0) -
        δ * (a * g ^ s.val * ρ0Plus * (if t.val = 0 then (1 : ℝ) else 0) +
          κ * a ^ (S - 2 - s.val) * ρ0Minus * (if t.val = S - 1 then (1 : ℝ) else 0)) := by rfl

private theorem tildeMsTerm_zero {S : ℕ} {s : Fin S} (hs0 : 0 < s.val) (hsS : s.val < S - 1)
    {δ κ η γ0 ρ0Plus ρ0Minus : ℝ} {t : Fin S} (ht : t.val = 0) :
    tildeMsTerm S s δ κ η γ0 ρ0Plus ρ0Minus t =
      -(δ * (((1 - η) / η) * γ0⁻¹ ^ s.val * ρ0Plus)) := by
  unfold tildeMsTerm
  simp [ht, show (0 : ℕ) ≠ s.val by omega, show (0 : ℕ) ≠ S - 1 by omega]

private theorem tildeMsTerm_eq {S : ℕ} {s : Fin S} (hs0 : 0 < s.val) (hsS : s.val < S - 1)
    {δ κ η γ0 ρ0Plus ρ0Minus : ℝ} {t : Fin S} (ht : t.val = s.val) :
    tildeMsTerm S s δ κ η γ0 ρ0Plus ρ0Minus t = 1 := by
  unfold tildeMsTerm
  simp [ht, show s.val ≠ 0 by omega, show s.val ≠ S - 1 by omega]

private theorem tildeMsTerm_last {S : ℕ} {s : Fin S} (hs0 : 0 < s.val) (hsS : s.val < S - 1)
    {δ κ η γ0 ρ0Plus ρ0Minus : ℝ} {t : Fin S} (ht : t.val = S - 1) :
    tildeMsTerm S s δ κ η γ0 ρ0Plus ρ0Minus t =
      -(δ * (κ * ((1 - η) / η) ^ (S - 2 - s.val) * ρ0Minus)) := by
  unfold tildeMsTerm
  simp [ht, show S - 1 ≠ s.val by omega, show S - 1 ≠ 0 by omega]

private theorem tildeMsTerm_other {S : ℕ} (s : Fin S) {δ κ η γ0 ρ0Plus ρ0Minus : ℝ}
    {t : Fin S} (ht0 : t.val ≠ 0) (htS : t.val ≠ S - 1) (hts : t.val ≠ s.val) :
    tildeMsTerm S s δ κ η γ0 ρ0Plus ρ0Minus t = 0 := by
  unfold tildeMsTerm; simp [ht0, htS, hts]

/-- Uncorrected internal-state occupancy process `M̃_n^{(s)}`. -/
noncomputable def tildeMs (S : ℕ) {X : Type*} (s : Fin S) (δ κ η γ0 ρ0Plus ρ0Minus : ℝ)
    (n : ℕ) (h : History S X n) : ℝ :=
  cumulativeStateSum (tildeMsTerm S s δ κ η γ0 ρ0Plus ρ0Minus) n h

/-- Corrected internal-state occupancy process `M_n^{(s)} = M̃_n^{(s)} - V^{(s)}(R_n)`. -/
noncomputable def processMs (S : ℕ) {X : Type*} (s : Fin S) (δ κ η γ0 ρ0Plus ρ0Minus : ℝ)
    (n : ℕ) (h : History S X n) : ℝ :=
  tildeMs S s δ κ η γ0 ρ0Plus ρ0Minus n h -
    potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus (h.2 (Fin.last n))

/-- Single-step increment `M_{n+1}^{(s)} - M_n^{(s)}` upon transitioning from `r` to `t`. -/
noncomputable def stepIncrementMs (S : ℕ) (s : Fin S) (δ κ η γ0 ρ0Plus ρ0Minus : ℝ)
    (r t : Fin S) : ℝ :=
  tildeMsTerm S s δ κ η γ0 ρ0Plus ρ0Minus t -
    potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus t +
    potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus r

/-- Extending a history `h₀` by `(x, t)` changes `processMs` by `stepIncrementMs`. -/
theorem processMs_historySnoc_sub {S : ℕ} {X : Type*} (s : Fin S)
    (δ κ η γ0 ρ0Plus ρ0Minus : ℝ) (n : ℕ) (h₀ : History S X n) (x : X) (t : Fin S) :
    processMs S s δ κ η γ0 ρ0Plus ρ0Minus (n + 1) (historySnoc h₀ x t) -
      processMs S s δ κ η γ0 ρ0Plus ρ0Minus n h₀ =
      stepIncrementMs S s δ κ η γ0 ρ0Plus ρ0Minus (h₀.2 (Fin.last n)) t := by
  unfold processMs tildeMs stepIncrementMs
  rw [cumulativeStateSum_historySnoc, historySnoc_snd_last]; ring

/-! ### Section 2: One-Step Drift, Supermartingale Property, and Cesàro Occupancy Bounds -/

private theorem stepIncrementMs_values {S : ℕ} (s : Fin S) (hs0 : 0 < s.val)
    (hsS : s.val < S - 1) (δ κ η γ0 ρ0Plus ρ0Minus : ℝ) (r t : Fin S) :
    let a := (1 - η) / η
    let g := γ0⁻¹
    (r.val = 0 ∧ t.val = 0 →
      stepIncrementMs S s δ κ η γ0 ρ0Plus ρ0Minus r t = -(δ * a * g ^ s.val * ρ0Plus)) ∧
    (r.val = 0 ∧ t.val = 1 →
      stepIncrementMs S s δ κ η γ0 ρ0Plus ρ0Minus r t = a * g ^ s.val * (1 - δ * ρ0Plus)) ∧
    (r.val = S - 1 ∧ t.val = S - 1 →
      stepIncrementMs S s δ κ η γ0 ρ0Plus ρ0Minus r t =
        -(κ * δ * ρ0Minus * a ^ (S - 2 - s.val))) ∧
    (r.val = S - 1 ∧ t.val = S - 2 →
      stepIncrementMs S s δ κ η γ0 ρ0Plus ρ0Minus r t =
        (1 - κ * δ * ρ0Minus) * a ^ (S - 2 - s.val)) ∧
    (0 < r.val ∧ r.val < s.val ∧ t.val = r.val →
      stepIncrementMs S s δ κ η γ0 ρ0Plus ρ0Minus r t = 0) ∧
    (0 < r.val ∧ r.val < s.val ∧ t.val = r.val - 1 →
      stepIncrementMs S s δ κ η γ0 ρ0Plus ρ0Minus r t = -(a * g ^ (s.val - r.val + 1))) ∧
    (0 < r.val ∧ r.val < s.val ∧ t.val = r.val + 1 →
      stepIncrementMs S s δ κ η γ0 ρ0Plus ρ0Minus r t = a * g ^ (s.val - r.val)) ∧
    (s.val < r.val ∧ r.val < S - 1 ∧ t.val = r.val →
      stepIncrementMs S s δ κ η γ0 ρ0Plus ρ0Minus r t = 0) ∧
    (s.val < r.val ∧ r.val < S - 1 ∧ t.val = r.val - 1 →
      stepIncrementMs S s δ κ η γ0 ρ0Plus ρ0Minus r t = a ^ (r.val - s.val - 1)) ∧
    (s.val < r.val ∧ r.val < S - 1 ∧ t.val = r.val + 1 →
      stepIncrementMs S s δ κ η γ0 ρ0Plus ρ0Minus r t = -(a ^ (r.val - s.val))) ∧
    (r.val = s.val ∧ t.val = s.val →
      stepIncrementMs S s δ κ η γ0 ρ0Plus ρ0Minus r t = 1) ∧
    (r.val = s.val ∧ t.val = s.val - 1 →
      stepIncrementMs S s δ κ η γ0 ρ0Plus ρ0Minus r t = 1 - a * g) ∧
    (r.val = s.val ∧ t.val = s.val + 1 →
      stepIncrementMs S s δ κ η γ0 ρ0Plus ρ0Minus r t = 0) := by
  intro a g
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hr, ht⟩; unfold stepIncrementMs
    rw [tildeMsTerm_zero hs0 hsS ht, potentialVs_zero s _ _ _ _ _ _ ht,
      potentialVs_zero s _ _ _ _ _ _ hr]
    dsimp [a, g]; ring
  · rintro ⟨hr, ht⟩; unfold stepIncrementMs
    by_cases hts : t.val = s.val
    · have hs1 : s.val = 1 := by omega
      rw [tildeMsTerm_eq hs0 hsS hts, potentialVs_eq hs0 hsS _ _ _ _ _ _ hts,
        potentialVs_zero s _ _ _ _ _ _ hr, hs1, show Icc 1 1 = {1} from rfl, sum_singleton]
      dsimp [a, g]; ring
    · have ht_lt : t.val < s.val := by omega
      have h_succ : s.val = (s.val - 1) + 1 := by omega
      rw [tildeMsTerm_other s (by omega) (by omega) hts,
        potentialVs_lt s _ _ _ _ _ _ (by omega) ht_lt, potentialVs_zero s _ _ _ _ _ _ hr, ht]
      conv_lhs => rw [show Icc 1 s.val = Icc 1 ((s.val - 1) + 1) by rw [← h_succ]]
      rw [sum_Icc_one_succ, ← h_succ]; dsimp [a, g]; ring
  · rintro ⟨hr, ht⟩; unfold stepIncrementMs
    rw [tildeMsTerm_last hs0 hsS ht, potentialVs_last hsS _ _ _ _ _ _ ht,
      potentialVs_last hsS _ _ _ _ _ _ hr]
    dsimp [a, g]; ring
  · rintro ⟨hr, ht⟩; unfold stepIncrementMs
    by_cases hts : t.val = s.val
    · rw [tildeMsTerm_eq hs0 hsS hts, potentialVs_eq hs0 hsS _ _ _ _ _ _ hts,
        potentialVs_last hsS _ _ _ _ _ _ hr, show S - 1 - s.val = 1 by omega,
        show S - 2 - s.val = 0 by omega, sum_range_one]
      dsimp [a, g]; ring
    · rw [tildeMsTerm_other s (by omega) (by omega) hts,
        potentialVs_gt s _ _ _ _ _ _ (by omega) (by omega),
        potentialVs_last hsS _ _ _ _ _ _ hr, ht,
        show S - 1 - s.val = (S - 2 - s.val) + 1 by omega, sum_range_succ]
      dsimp [a, g]; ring
  · rintro ⟨hr0, hrs, ht⟩; unfold stepIncrementMs
    rw [tildeMsTerm_other s (by omega) (by omega) (by omega),
      potentialVs_lt s _ _ _ _ _ _ (by omega) (by omega), potentialVs_lt s _ _ _ _ _ _ hr0 hrs, ht]
    ring
  · rintro ⟨hr0, hrs, ht⟩; unfold stepIncrementMs
    by_cases ht0 : t.val = 0
    · have h_succ : s.val = (s.val - 1) + 1 := by omega
      rw [tildeMsTerm_zero hs0 hsS ht0, potentialVs_zero s _ _ _ _ _ _ ht0,
        potentialVs_lt s _ _ _ _ _ _ hr0 hrs, show r.val = 1 by omega,
        show s.val - 1 + 1 = s.val from h_succ.symm]
      conv_lhs => rw [show Icc 1 s.val = Icc 1 ((s.val - 1) + 1) by rw [← h_succ]]
      rw [sum_Icc_one_succ, ← h_succ]; dsimp [a, g]; ring
    · rw [tildeMsTerm_other s ht0 (by omega) (by omega),
        potentialVs_lt s _ _ _ _ _ _ (by omega) (by omega),
        potentialVs_lt s _ _ _ _ _ _ hr0 hrs,
        show s.val - t.val = (s.val - r.val) + 1 by omega, sum_Icc_one_succ]
      dsimp [a, g]; ring
  · rintro ⟨hr0, hrs, ht⟩; unfold stepIncrementMs
    by_cases hts : t.val = s.val
    · rw [tildeMsTerm_eq hs0 hsS hts, potentialVs_eq hs0 hsS _ _ _ _ _ _ hts,
        potentialVs_lt s _ _ _ _ _ _ hr0 hrs, show s.val - r.val = 1 by omega,
        show Icc 1 1 = {1} from rfl, sum_singleton]
      dsimp [a, g]; ring
    · rw [tildeMsTerm_other s (by omega) (by omega) hts,
        potentialVs_lt s _ _ _ _ _ _ (by omega) (by omega),
        potentialVs_lt s _ _ _ _ _ _ hr0 hrs,
        show s.val - r.val = (s.val - t.val) + 1 by omega, sum_Icc_one_succ]
      dsimp [a, g]; ring
  · rintro ⟨hrs, hrS, ht⟩; unfold stepIncrementMs
    rw [tildeMsTerm_other s (by omega) (by omega) (by omega),
      potentialVs_gt s _ _ _ _ _ _ (by omega) (by omega), potentialVs_gt s _ _ _ _ _ _ hrs hrS, ht]
    ring
  · rintro ⟨hrs, hrS, ht⟩; unfold stepIncrementMs
    by_cases hts : t.val = s.val
    · rw [tildeMsTerm_eq hs0 hsS hts, potentialVs_eq hs0 hsS _ _ _ _ _ _ hts,
        potentialVs_gt s _ _ _ _ _ _ hrs hrS, show r.val - s.val = 1 by omega,
        show 1 - 1 = 0 from rfl, sum_range_one]
      dsimp [a, g]; ring
    · rw [tildeMsTerm_other s (by omega) (by omega) hts,
        potentialVs_gt s _ _ _ _ _ _ (by omega) (by omega),
        potentialVs_gt s _ _ _ _ _ _ hrs hrS,
        show r.val - s.val - 1 = t.val - s.val by omega,
        show r.val - s.val = (t.val - s.val) + 1 by omega, sum_range_succ]
      dsimp [a, g]; ring
  · rintro ⟨hrs, hrS, ht⟩; unfold stepIncrementMs
    by_cases htS : t.val = S - 1
    · rw [tildeMsTerm_last hs0 hsS htS, potentialVs_last hsS _ _ _ _ _ _ htS,
        potentialVs_gt s _ _ _ _ _ _ hrs hrS,
        show S - 1 - s.val = (r.val - s.val) + 1 by omega,
        show S - 2 - s.val = r.val - s.val by omega, sum_range_succ]
      dsimp [a, g]; ring
    · rw [tildeMsTerm_other s (by omega) htS (by omega),
        potentialVs_gt s _ _ _ _ _ _ (by omega) (by omega),
        potentialVs_gt s _ _ _ _ _ _ hrs hrS,
        show t.val - s.val = (r.val - s.val) + 1 by omega, sum_range_succ]
      dsimp [a, g]; ring
  · rintro ⟨hr, ht⟩; unfold stepIncrementMs
    rw [tildeMsTerm_eq hs0 hsS ht, potentialVs_eq hs0 hsS _ _ _ _ _ _ ht,
      potentialVs_eq hs0 hsS _ _ _ _ _ _ hr]
    ring
  · rintro ⟨hr, ht⟩; unfold stepIncrementMs
    by_cases ht0 : t.val = 0
    · rw [tildeMsTerm_zero hs0 hsS ht0, potentialVs_zero s _ _ _ _ _ _ ht0,
        potentialVs_eq hs0 hsS _ _ _ _ _ _ hr, show s.val = 1 by omega,
        show Icc 1 1 = {1} from rfl, sum_singleton]
      dsimp [a, g]; ring
    · rw [tildeMsTerm_other s ht0 (by omega) (by omega),
        potentialVs_lt s _ _ _ _ _ _ (by omega) (by omega),
        potentialVs_eq hs0 hsS _ _ _ _ _ _ hr, show s.val - t.val = 1 by omega,
        show Icc 1 1 = {1} from rfl, sum_singleton]
      dsimp [a, g]; ring
  · rintro ⟨hr, ht⟩; unfold stepIncrementMs
    by_cases htS : t.val = S - 1
    · rw [tildeMsTerm_last hs0 hsS htS, potentialVs_last hsS _ _ _ _ _ _ htS,
        potentialVs_eq hs0 hsS _ _ _ _ _ _ hr, show S - 1 - s.val = 1 by omega,
        show S - 2 - s.val = 0 by omega, sum_range_one]
      ring
    · rw [tildeMsTerm_other s (by omega) htS (by omega),
        potentialVs_gt s _ _ _ _ _ _ (by omega) (by omega),
        potentialVs_eq hs0 hsS _ _ _ _ _ _ hr, show t.val - s.val = 1 by omega, sum_range_one]
      ring

section InternalOccupancy
variable {S : ℕ} (hS : 3 ≤ S) {X : Type*} [Fintype X] {P0 : Set (X → ℝ)} (hP0 : IsHypothesisSet P0)
  {fPlusC fMinusC fPlusG fMinusG : X → ℝ} (hC : (fPlusC, fMinusC) ∈ validWeightPairs X)
  (hG : (fPlusG, fMinusG) ∈ validWeightPairs X) {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 2)
  (hfPG_ge : ∀ x, η ≤ fPlusG x) (hγ0_pos : 0 < paramGamma0 P0 fPlusG fMinusG)
  {δ κ : ℝ} (hδ_nonneg : 0 ≤ δ) (hδ_le : δ ≤ 1) (hκ_nonneg : 0 ≤ κ) (hκδ_le : κ * δ ≤ 1)
  (init : Fin S) (s : Fin S) (hs0 : 0 < s.val) (hsS : s.val < S - 1)
include hS hP0 hC hG hη_pos hη_le hfPG_ge hγ0_pos hδ_nonneg hδ_le hκ_nonneg hκδ_le hs0 hsS

/-- One-step conditional expectation of `processMs` is non-positive under any `H = 0` strategy `A`
when `f_+^γ ≥ η` for `η ∈ (0, 1 / 2]` and `0 < paramGamma0 P0 fPlusG fMinusG`. -/
theorem one_step_drift_processMs_nonpos (A : AdvStrategy S X P0) (n : ℕ) (h₀ : History S X n) :
    let D := achievabilityDetector S hS fPlusC fMinusC fPlusG fMinusG hC hG δ κ
      hδ_nonneg hδ_le hκ_nonneg hκδ_le init
    let γ0 := paramGamma0 P0 fPlusG fMinusG
    let ρ0Plus := rho0Plus P0 fPlusC; let ρ0Minus := rho0Minus P0 fMinusC
    ∑ x : X, ∑ t : Fin S,
      A.chooseDist n h₀ x * D.trans (h₀.2 (Fin.last n)) x t *
        (processMs S s δ κ η γ0 ρ0Plus ρ0Minus (n + 1) (historySnoc h₀ x t) -
          processMs S s δ κ η γ0 ρ0Plus ρ0Minus n h₀) ≤ 0 := by
  intro D γ0 ρ0Plus ρ0Minus
  rcases mem_validWeightPairs_iff.mp hG with ⟨_, _, hsumG⟩
  let r := h₀.2 (Fin.last n); let p := A.chooseDist n h₀
  let a := (1 - η) / η; let g := γ0⁻¹
  have hp_mem : p ∈ P0 := A.chooseDist_mem n h₀
  have hp_prob : IsProbDist p := hP0.isProbDist hp_mem
  have ha_nn : 0 ≤ a := div_nonneg (by linarith) hη_pos.le
  have hg_nn : 0 ≤ g := inv_nonneg.mpr hγ0_pos.le
  have hEp_plus_ge : η ≤ distExpect p fPlusG := const_le_distExpect_of_const_le hp_prob hfPG_ge
  have hEp_sum_le : distExpect p fPlusG + distExpect p fMinusG ≤ 1 := by
    rw [← distExpect_add]; exact distExpect_le_of_le_const hp_prob hsumG
  have h_vals := stepIncrementMs_values s hs0 hsS δ κ η γ0 ρ0Plus ρ0Minus r
  simp_rw [processMs_historySnoc_sub]
  dsimp only [D]; rw [achievabilityDetector_trans]
  change ∑ x : X, ∑ t : Fin S,
    p x * achievabilityTrans S fPlusC fMinusC fPlusG fMinusG δ κ r x t *
      stepIncrementMs S s δ κ η γ0 ρ0Plus ρ0Minus r t ≤ 0
  rw [sum_chooseDist_achievabilityTrans_mul hS p fPlusC fMinusC fPlusG fMinusG hp_prob δ κ r]
  by_cases hr0 : r.val = 0
  · simp only [hr0, ↓reduceDIte]
    rw [(h_vals ⟨1, by omega⟩).2.1 ⟨hr0, rfl⟩, (h_vals ⟨0, by omega⟩).1 ⟨hr0, rfl⟩]
    have h_eq :
        δ * distExpect p fPlusC * (a * g ^ s.val * (1 - δ * ρ0Plus)) +
          (1 - δ * distExpect p fPlusC) * (-(δ * a * g ^ s.val * ρ0Plus)) =
        (δ * a * g ^ s.val) * (distExpect p fPlusC - ρ0Plus) := by ring
    rw [h_eq]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg hδ_nonneg ha_nn) (pow_nonneg hg_nn _))
      (sub_nonpos.mpr (distExpect_le_rho0Plus hP0.subset_probSimplex hC hp_mem))
  · simp only [hr0, ↓reduceDIte]
    by_cases hrS : r.val = S - 1
    · simp only [hrS, ↓reduceDIte]
      rw [(h_vals ⟨S - 2, by omega⟩).2.2.2.1 ⟨hrS, rfl⟩,
        (h_vals ⟨S - 1, by omega⟩).2.2.1 ⟨hrS, rfl⟩]
      have h_eq :
          κ * δ * distExpect p fMinusC * ((1 - κ * δ * ρ0Minus) * a ^ (S - 2 - s.val)) +
            (1 - κ * δ * distExpect p fMinusC) * (-(κ * δ * ρ0Minus * a ^ (S - 2 - s.val))) =
          (κ * δ * a ^ (S - 2 - s.val)) * (distExpect p fMinusC - ρ0Minus) := by ring
      rw [h_eq]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg hκ_nonneg hδ_nonneg) (pow_nonneg ha_nn _))
        (sub_nonpos.mpr (distExpect_le_rho0Minus hP0.subset_probSimplex hC hp_mem))
    · simp only [hrS, ↓reduceDIte]
      by_cases hrs_lt : r.val < s.val
      · have hr_pos : 0 < r.val := by omega
        rw [(h_vals ⟨r.val + 1, by have := r.isLt; omega⟩).2.2.2.2.2.2.1 ⟨hr_pos, hrs_lt, rfl⟩,
          (h_vals ⟨r.val - 1, by have := r.isLt; omega⟩).2.2.2.2.2.1 ⟨hr_pos, hrs_lt, rfl⟩,
          (h_vals r).2.2.2.2.1 ⟨hr_pos, hrs_lt, rfl⟩]
        have hg_pow : g ^ (s.val - r.val) = g ^ (s.val - r.val + 1) * γ0 := by
          rw [pow_succ, mul_assoc, inv_mul_cancel₀ hγ0_pos.ne', mul_one]
        have h_eq :
            distExpect p fPlusG * (a * g ^ (s.val - r.val)) +
              distExpect p fMinusG * (-(a * g ^ (s.val - r.val + 1))) +
              (1 - distExpect p fPlusG - distExpect p fMinusG) * 0 =
            (a * g ^ (s.val - r.val + 1)) *
              (γ0 * distExpect p fPlusG - distExpect p fMinusG) := by rw [hg_pow]; ring
        rw [h_eq]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha_nn (pow_nonneg hg_nn _))
          (sub_nonpos.mpr (paramGamma0_mul_distExpect_le hP0.subset_probSimplex hG hp_mem))
      · by_cases hrs_eq : r.val = s.val
        · rw [(h_vals ⟨r.val + 1, by have := r.isLt; omega⟩).2.2.2.2.2.2.2.2.2.2.2.2
            ⟨hrs_eq, by simp [hrs_eq]⟩,
            (h_vals ⟨r.val - 1, by have := r.isLt; omega⟩).2.2.2.2.2.2.2.2.2.2.2.1
            ⟨hrs_eq, by simp [hrs_eq]⟩,
            (h_vals r).2.2.2.2.2.2.2.2.2.2.1 ⟨hrs_eq, hrs_eq⟩]
          have h_ag_minus : 1 - η ≤ (a * g) * distExpect p fMinusG := by
            calc 1 - η = a * η := by dsimp [a]; exact (div_mul_cancel₀ (1 - η) hη_pos.ne').symm
              _ ≤ a * distExpect p fPlusG := mul_le_mul_of_nonneg_left hEp_plus_ge ha_nn
              _ = (a * g) * (γ0 * distExpect p fPlusG) := by
                  dsimp [g]; rw [mul_assoc, inv_mul_cancel_left₀ hγ0_pos.ne']
              _ ≤ (a * g) * distExpect p fMinusG :=
                  mul_le_mul_of_nonneg_left
                    (paramGamma0_mul_distExpect_le hP0.subset_probSimplex hG hp_mem)
                    (mul_nonneg ha_nn hg_nn)
          linarith
        · have hrs_gt : s.val < r.val := by omega
          have hrS_lt : r.val < S - 1 := by omega
          rw [(h_vals ⟨r.val + 1, by have := r.isLt; omega⟩).2.2.2.2.2.2.2.2.2.1
            ⟨hrs_gt, hrS_lt, rfl⟩,
            (h_vals ⟨r.val - 1, by have := r.isLt; omega⟩).2.2.2.2.2.2.2.2.1
            ⟨hrs_gt, hrS_lt, rfl⟩,
            (h_vals r).2.2.2.2.2.2.2.1 ⟨hrs_gt, hrS_lt, rfl⟩]
          have ha_pow : a ^ (r.val - s.val) = a ^ (r.val - s.val - 1) * a := by
            conv_lhs => rw [show r.val - s.val = (r.val - s.val - 1) + 1 by omega, pow_succ]
          have h_eq :
              distExpect p fPlusG * (-(a ^ (r.val - s.val))) +
                distExpect p fMinusG * a ^ (r.val - s.val - 1) +
                (1 - distExpect p fPlusG - distExpect p fMinusG) * 0 =
              a ^ (r.val - s.val - 1) *
                (distExpect p fMinusG - a * distExpect p fPlusG) := by rw [ha_pow]; ring
          rw [h_eq]
          refine mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ha_nn _) ?_
          have h_a_plus : 1 - η ≤ a * distExpect p fPlusG := by
            calc 1 - η = a * η := by dsimp [a]; exact (div_mul_cancel₀ (1 - η) hη_pos.ne').symm
              _ ≤ a * distExpect p fPlusG := mul_le_mul_of_nonneg_left hEp_plus_ge ha_nn
          linarith

/-- Under `H = 0`, for every internal state `s` (`0 < s.val ∧ s.val < S - 1`), the corrected
occupancy process `M_n^{(s)} = M̃_n^{(s)} - V^{(s)}(R_n)` is a supermartingale on every finite
horizon `N`. -/
theorem supermartingale_processMs (A : AdvStrategy S X P0) (N : ℕ) :
    let D := achievabilityDetector S hS fPlusC fMinusC fPlusG fMinusG hC hG δ κ
      hδ_nonneg hδ_le hκ_nonneg hκδ_le init
    let γ0 := paramGamma0 P0 fPlusG fMinusG
    let ρ0Plus := rho0Plus P0 fPlusC; let ρ0Minus := rho0Minus P0 fMinusC
    Supermartingale
      (fun n ω ↦ processMs S s δ κ η γ0 ρ0Plus ρ0Minus (min n N) (historyTruncate N n ω))
      (historyFiltration S X N) (historyMeasure D hP0.subset_probSimplex A N) :=
  supermartingale_of_one_step_drift_nonpos _ hP0.subset_probSimplex A N _
    (one_step_drift_processMs_nonpos hS hP0 hC hG hη_pos hη_le hfPG_ge hγ0_pos hδ_nonneg hδ_le
      hκ_nonneg hκδ_le init s hs0 hsS A)

/-- Finite-horizon Cesàro occupancy bound for an internal state `s` (`0 < s.val < S - 1`) under
`H = 0`: `cesaroStateProb D A n s` is bounded above by `δ` times a linear combination of the end
state Cesàro probabilities plus a `O(1 / n)` potential variation term. -/
theorem cesaroStateProb_internal_le_boundary (A : AdvStrategy S X P0) (n : ℕ) :
    let D := achievabilityDetector S hS fPlusC fMinusC fPlusG fMinusG hC hG δ κ
      hδ_nonneg hδ_le hκ_nonneg hκδ_le init
    let γ0 := paramGamma0 P0 fPlusG fMinusG
    let ρ0Plus := rho0Plus P0 fPlusC; let ρ0Minus := rho0Minus P0 fMinusC
    let a := (1 - η) / η; let g := γ0⁻¹
    cesaroStateProb D A n s ≤
      δ * (a * g ^ s.val * ρ0Plus * cesaroStateProb D A n ⟨0, by omega⟩ +
        κ * a ^ (S - 2 - s.val) * ρ0Minus * cesaroStateProb D A n ⟨S - 1, by omega⟩) +
      ((∑ t : Fin S, stateProb D A n t * potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus t) -
        potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus init) / (n : ℝ) := by
  intro D γ0 ρ0Plus ρ0Minus a g
  let s0 : Fin S := ⟨0, by omega⟩; let sLast : Fin S := ⟨S - 1, by omega⟩
  change cesaroStateProb D A n s ≤
    δ * (a * g ^ s.val * ρ0Plus * cesaroStateProb D A n s0 +
      κ * a ^ (S - 2 - s.val) * ρ0Minus * cesaroStateProb D A n sLast) +
    ((∑ t : Fin S, stateProb D A n t * potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus t) -
      potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus init) / (n : ℝ)
  have h_global := sum_trajectoryProb_le_zero_of_drift_nonpos D hP0.subset_probSimplex A
    (processMs S s δ κ η γ0 ρ0Plus ρ0Minus)
    (one_step_drift_processMs_nonpos hS hP0 hC hG hη_pos hη_le hfPG_ge hγ0_pos hδ_nonneg hδ_le
      hκ_nonneg hκδ_le init s hs0 hsS A) n
  have h0 :
      processMs S s δ κ η γ0 ρ0Plus ρ0Minus 0 ((Fin.elim0, fun _ ↦ D.init) : History S X 0) =
      -potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus init := by
    unfold processMs tildeMs; simp [D]
  have hn :
      (∑ h : History S X n,
        trajectoryProb D A n h * processMs S s δ κ η γ0 ρ0Plus ρ0Minus n h) =
      (∑ h : History S X n, trajectoryProb D A n h * tildeMs S s δ κ η γ0 ρ0Plus ρ0Minus n h) -
        ∑ t : Fin S, stateProb D A n t * potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus t := by
    unfold processMs; simp_rw [mul_sub, sum_sub_distrib, sum_trajectoryProb_state_fun]
  rw [h0, hn] at h_global
  have h_div :
      (1 / (n : ℝ)) * (∑ h : History S X n,
        trajectoryProb D A n h * tildeMs S s δ κ η γ0 ρ0Plus ρ0Minus n h) -
        ((∑ t : Fin S, stateProb D A n t * potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus t) -
          potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus init) / (n : ℝ) ≤ 0 := by
    have h1 := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity)
      (sub_nonpos.mpr h_global)
    have h2 : (1 / (n : ℝ)) *
        (((∑ h : History S X n, trajectoryProb D A n h * tildeMs S s δ κ η γ0 ρ0Plus ρ0Minus n h) -
          ∑ t : Fin S, stateProb D A n t * potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus t) -
          -potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus init) =
        (1 / (n : ℝ)) * (∑ h : History S X n,
          trajectoryProb D A n h * tildeMs S s δ κ η γ0 ρ0Plus ρ0Minus n h) -
        ((∑ t : Fin S, stateProb D A n t * potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus t) -
          potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus init) / (n : ℝ) := by ring
    rwa [h2] at h1
  unfold tildeMs at h_div
  rw [cesaro_expect_cumulativeStateSum D hP0.subset_probSimplex A
    (tildeMsTerm S s δ κ η γ0 ρ0Plus ρ0Minus) n] at h_div
  have h_sum_term :
      (∑ t : Fin S, cesaroStateProb D A n t * tildeMsTerm S s δ κ η γ0 ρ0Plus ρ0Minus t) =
      cesaroStateProb D A n s -
        δ * (a * g ^ s.val * ρ0Plus * cesaroStateProb D A n s0 +
          κ * a ^ (S - 2 - s.val) * ρ0Minus * cesaroStateProb D A n sLast) := by
    have h_rew := sum_fin_three_mul (S := S) (i := s.val) (j := 0) (k := S - 1)
      s.isLt (by omega) (by omega) (by omega) (by omega) (by omega)
      1 (-(δ * (a * g ^ s.val * ρ0Plus))) (-(δ * (κ * a ^ (S - 2 - s.val) * ρ0Minus)))
      (cesaroStateProb D A n)
    have h_lhs :
        (∑ t : Fin S, cesaroStateProb D A n t * tildeMsTerm S s δ κ η γ0 ρ0Plus ρ0Minus t) =
        ∑ t : Fin S,
          (if t.val = s.val then 1
           else if t.val = 0 then -(δ * (a * g ^ s.val * ρ0Plus))
           else if t.val = S - 1 then -(δ * (κ * a ^ (S - 2 - s.val) * ρ0Minus))
           else 0) * cesaroStateProb D A n t := sum_congr rfl fun t _ ↦ by
      unfold tildeMsTerm; dsimp [a, g]; split_ifs <;> first | omega | ring
    rw [h_lhs, h_rew]; dsimp [s0, sLast]; ring
  rw [h_sum_term] at h_div; linarith

/-- Coarse Cesàro occupancy bound for an internal state `s` (`0 < s.val < S - 1`) in terms of
`max (a * g ^ s.val * ρ0Plus) (κ * a ^ (S - 2 - s.val) * ρ0Minus)` times total boundary Cesàro
occupancy, plus the `O(1 / n)` potential variation term. -/
theorem cesaroStateProb_internal_le_max_boundary (A : AdvStrategy S X P0) (n : ℕ) :
    let D := achievabilityDetector S hS fPlusC fMinusC fPlusG fMinusG hC hG δ κ
      hδ_nonneg hδ_le hκ_nonneg hκδ_le init
    let γ0 := paramGamma0 P0 fPlusG fMinusG
    let ρ0Plus := rho0Plus P0 fPlusC; let ρ0Minus := rho0Minus P0 fMinusC
    let a := (1 - η) / η; let g := γ0⁻¹
    cesaroStateProb D A n s ≤
      δ * max (a * g ^ s.val * ρ0Plus) (κ * a ^ (S - 2 - s.val) * ρ0Minus) *
        (cesaroStateProb D A n ⟨0, by omega⟩ + cesaroStateProb D A n ⟨S - 1, by omega⟩) +
      ((∑ t : Fin S, stateProb D A n t * potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus t) -
        potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus init) / (n : ℝ) := by
  intro D γ0 ρ0Plus ρ0Minus a g
  let s0 : Fin S := ⟨0, by omega⟩; let sLast : Fin S := ⟨S - 1, by omega⟩
  change cesaroStateProb D A n s ≤
    δ * max (a * g ^ s.val * ρ0Plus) (κ * a ^ (S - 2 - s.val) * ρ0Minus) *
      (cesaroStateProb D A n s0 + cesaroStateProb D A n sLast) +
    ((∑ t : Fin S, stateProb D A n t * potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus t) -
      potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus init) / (n : ℝ)
  have h_base : cesaroStateProb D A n s ≤
      δ * (a * g ^ s.val * ρ0Plus * cesaroStateProb D A n s0 +
        κ * a ^ (S - 2 - s.val) * ρ0Minus * cesaroStateProb D A n sLast) +
      ((∑ t : Fin S, stateProb D A n t * potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus t) -
        potentialVs S s δ κ η γ0 ρ0Plus ρ0Minus init) / (n : ℝ) :=
    cesaroStateProb_internal_le_boundary hS hP0 hC hG hη_pos hη_le hfPG_ge hγ0_pos
      hδ_nonneg hδ_le hκ_nonneg hκδ_le init s hs0 hsS A n
  have h0_nn : 0 ≤ cesaroStateProb D A n s0 :=
    cesaroStateProb_nonneg D hP0.subset_probSimplex A n s0
  have hS_nn : 0 ≤ cesaroStateProb D A n sLast :=
    cesaroStateProb_nonneg D hP0.subset_probSimplex A n sLast
  have h_lin :
      a * g ^ s.val * ρ0Plus * cesaroStateProb D A n s0 +
        κ * a ^ (S - 2 - s.val) * ρ0Minus * cesaroStateProb D A n sLast ≤
      max (a * g ^ s.val * ρ0Plus) (κ * a ^ (S - 2 - s.val) * ρ0Minus) *
        (cesaroStateProb D A n s0 + cesaroStateProb D A n sLast) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) h0_nn)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hS_nn)
  have h_mul := mul_le_mul_of_nonneg_left h_lin hδ_nonneg
  rw [← mul_assoc] at h_mul; linarith

end InternalOccupancy

end Papers.arxiv_2605_12063

end
