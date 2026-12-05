module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Dooley, Camden Kilton, Brynley
   Needham, Graham Walther, Todd R. Young, "Population Structures with Positive Feedback and
   Asymmetric Division", arXiv:2608.03604 (v1), https://arxiv.org/abs/2608.03604v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03604.ClusterDynamics
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Mode 1:2 Trajectory, Periodic PCS, and Mother Reset Formula

This module formalizes Section 3.1 of *Population Structures with Positive Feedback and Asymmetric
Division* by Gabriel Dooley, Camden Kilton, Brynley Needham, Graham Walther, and Todd R. Young
(`arXiv:2608.03604v1`) under standard Lean axioms:

1. **Speed $\alpha_{1/3}$, reset phase $g$, and event times**: `alpha12`, `gFormula12`,
   `pcsTime₁`–`pcsTime₄`, `pcsTimeStar`, and `IsMode12EventOrderParams`, working uniformly for
   all $\alpha \ge 1$ (including the degenerate zero-feedback case $\alpha = 1$).
2. **One-cycle trajectory and periodic PCS extension**: `pcsCycle12` on $[0, g]$, its periodic
   extension `pcsTraj12` via `periodicClusterExtend`, cluster ODE verification
   (`pcsCycle12_isClusterODESolutionOn`), event-order verification (`pcsCycle12_followsEventOrder`),
   and full `IsModePCSCycle` / `IsModePCS` certification (`isModePCSCycle_pcsTraj12`,
   `isModePCS_pcsTraj12`).
3. **Uniqueness of $g$ (`Lemma 3.1`)**: `lemma12g_of_ode`, `IsModePCSCycle.g_eq_gFormula12`, and
   `IsModePCSCycle.g_eq_gFormula12_of_followsEventOrder`.

## Source correspondence

- `Asymmetric_Positive_Feedback.tex` (Section 3.1,
  lines 1052–1191):
  - Equation (4), Lemma 3.1: `alpha12`, `gFormula12`,
    `pcsTime₁`–`pcsTimeStar`, `IsMode12EventOrderParams`, `pcsCycle12`, `pcsTraj12`,
    `pcsCycle12_isClusterODESolutionOn`, `pcsCycle12_followsEventOrder`,
    `isModePCSCycle_pcsTraj12`, `isModePCS_pcsTraj12`, `lemma12g_of_ode`,
    `IsModePCSCycle.g_eq_gFormula12`, `IsModePCSCycle.g_eq_gFormula12_of_followsEventOrder`.

## Formalization Notes

None for Section 3.1 (`gFormula12` and `lemma12g_of_ode` hold for all `IsPositiveFeedback ρ`,
including $\rho \equiv 0$ where $\alpha = 1$ and $g = 1/2$).
-/

public section

namespace Papers.arxiv_2608_03604

open Topology

/-! ### Cluster Signaling Helpers for Mode 1:2 -/

/-- When no cluster in a mode `1:2` configuration lies in $S$, `clusterSignalingFraction` is $0$. -/
theorem clusterSignalingFraction_mode12_eq_zero {P : RegionParams} {X : ClusterState 1 2}
    (hd₀ : X.daughter 0 ∉ P.signalingRegion) (hd₁ : X.daughter 1 ∉ P.signalingRegion)
    (hm₀ : X.mother 0 ∉ P.signalingRegion) : clusterSignalingFraction P X = 0 := by
  refine clusterSignalingFraction_eq_zero_of_notMem P X (fun i ↦ ?_) (fun j ↦ ?_)
  · fin_cases i <;> assumption
  · fin_cases j; exact hm₀

/-- When only `D₀` in a mode `1:2` configuration lies in $S$, `clusterSignalingFraction` is
$1 / 3$. -/
theorem clusterSignalingFraction_mode12_eq_one_third {P : RegionParams} {X : ClusterState 1 2}
    (hd₀ : X.daughter 0 ∈ P.signalingRegion) (hd₁ : X.daughter 1 ∉ P.signalingRegion)
    (hm₀ : X.mother 0 ∉ P.signalingRegion) : clusterSignalingFraction P X = 1 / 3 := by
  have h := clusterSignalingFraction_eq_one_div_of_unique_daughter P X 0 hd₀
    (fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; exact hd₁])
    (fun j ↦ by fin_cases j; exact hm₀)
  norm_num at h; exact h

/-! ### Speed $\alpha_{1/3}$, Reset Phase $g$, and Event Times -/

/-- Feedback-accelerated progression rate $\alpha = 1 + \rho(1/3)$ experienced by clusters in $R$
when the lone daughter cluster ($1/3$ of the population) lies in $S$. -/
noncomputable def alpha12 (ρ : ℝ → ℝ) : ℝ := 1 + ρ (1 / 3)

/-- Definitional unfolding of `alpha12`. -/
theorem alpha12_def (ρ : ℝ → ℝ) : alpha12 ρ = 1 + ρ (1 / 3) := by unfold alpha12; rfl

theorem one_le_alpha12 {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ) : 1 ≤ alpha12 ρ := by
  rw [alpha12_def]; exact hρ.one_le_one_add_of_nonneg (by norm_num)

theorem alpha12_pos {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ) : 0 < alpha12 ρ :=
  zero_lt_one.trans_le (one_le_alpha12 hρ)

theorem one_lt_alpha12 {ρ : ℝ → ℝ} (hρ : 0 < ρ (1 / 3)) : 1 < alpha12 ρ := by
  rw [alpha12_def]; linarith

theorem IsStrictPositiveFeedback.one_lt_alpha12 {ρ : ℝ → ℝ}
    (hρ : IsStrictPositiveFeedback ρ) : 1 < alpha12 ρ :=
  Papers.arxiv_2608_03604.one_lt_alpha12 (hρ.pos_of_pos (by norm_num))

/-- Closed-form mother reset coordinate
$g = \frac{\alpha + (1 - \alpha)(r_2 - s_1)}{1 + \alpha}$ for a mode $1:2$ PCS following
$\mathbf{r_1 s_1 r_2 s_2 1}$. -/
noncomputable def gFormula12 (P : RegionParams) (α : ℝ) : ℝ :=
  (α + (1 - α) * (P.r₂ - P.s₁)) / (1 + α)

/-- Definitional unfolding of `gFormula12`. -/
theorem gFormula12_def (P : RegionParams) (α : ℝ) :
    gFormula12 P α = (α + (1 - α) * (P.r₂ - P.s₁)) / (1 + α) := by unfold gFormula12; rfl

/-- Return-time identity satisfied by `gFormula12 P α`. -/
theorem gFormula12_return_eq (P : RegionParams) {α : ℝ} (hα : α ≠ 0) (hα1 : 1 + α ≠ 0) :
    1 + P.s₁ - P.r₂ + (P.r₂ - P.s₁ - gFormula12 P α) / α = gFormula12 P α := by
  rw [gFormula12_def]; field_simp; ring

/-- Characterization of `gFormula12 P α` as the unique solution of the mode $1:2$ return-time
equation $1 + s_1 - r_2 + (r_2 - s_1 - g)/\alpha = g$. -/
theorem gFormula12_eq_iff (P : RegionParams) {α g : ℝ} (hα : α ≠ 0) (hα1 : 1 + α ≠ 0) :
    1 + P.s₁ - P.r₂ + (P.r₂ - P.s₁ - g) / α = g ↔ g = gFormula12 P α := by
  rw [gFormula12_def]
  constructor <;> intro h
  · have hmul : (1 + P.s₁ - P.r₂) * α + (P.r₂ - P.s₁ - g) = g * α := by
      have := congrArg (· * α) h; field_simp at this; linarith
    exact (eq_div_iff hα1).mpr (by linarith)
  · rw [h]; field_simp; ring

/-- At $\alpha = 1$ (zero feedback), `gFormula12 P 1 = 1 / 2`. -/
@[simp]
theorem gFormula12_one (P : RegionParams) : gFormula12 P 1 = 1 / 2 := by
  rw [gFormula12_def]; norm_num

/-- First event time $t_1 = r_1 - g$ where $(D_1, M)$ reach $r_1$. -/
noncomputable def pcsTime₁ (P : RegionParams) (g : ℝ) : ℝ := P.r₁ - g

/-- Second event time $t_2 = s_1$ where $D_0$ enters $S$. -/
noncomputable def pcsTime₂ (P : RegionParams) : ℝ := P.s₁

/-- Third event time $t_3 = (r_2 - s_1 - g) / \alpha + s_1$ where $(D_1, M)$ leave $R$. -/
noncomputable def pcsTime₃ (P : RegionParams) (α g : ℝ) : ℝ := (P.r₂ - P.s₁ - g) / α + P.s₁

/-- Fourth event time $t_4 = s_2$ where $D_0$ leaves $S$. -/
noncomputable def pcsTime₄ (P : RegionParams) : ℝ := P.s₂

/-- Fundamental return time $t^* = 1 + s_1 - r_2 + (r_2 - s_1 - g)/\alpha$ where $(D_1, M)$ reach
$1$. -/
noncomputable def pcsTimeStar (P : RegionParams) (α g : ℝ) : ℝ :=
  1 + P.s₁ - P.r₂ + (P.r₂ - P.s₁ - g) / α

@[simp] theorem pcsTime₁_def (P : RegionParams) (g : ℝ) : pcsTime₁ P g = P.r₁ - g := by
  unfold pcsTime₁; rfl
@[simp] theorem pcsTime₂_def (P : RegionParams) : pcsTime₂ P = P.s₁ := by unfold pcsTime₂; rfl
@[simp] theorem pcsTime₃_def (P : RegionParams) (α g : ℝ) :
    pcsTime₃ P α g = (P.r₂ - P.s₁ - g) / α + P.s₁ := by unfold pcsTime₃; rfl
@[simp] theorem pcsTime₄_def (P : RegionParams) : pcsTime₄ P = P.s₂ := by unfold pcsTime₄; rfl
@[simp] theorem pcsTimeStar_def (P : RegionParams) (α g : ℝ) :
    pcsTimeStar P α g = 1 + P.s₁ - P.r₂ + (P.r₂ - P.s₁ - g) / α := by
  unfold pcsTimeStar; rfl

/-- At `g = gFormula12 P α`, the fundamental return time $t^*$ equals $g$. -/
theorem pcsTimeStar_eq_gFormula12 (P : RegionParams) {α : ℝ} (hα : α ≠ 0) (hα1 : 1 + α ≠ 0) :
    pcsTimeStar P α (gFormula12 P α) = gFormula12 P α := by
  rw [pcsTimeStar_def]; exact gFormula12_return_eq P hα hα1

/-- Admissibility condition on parameters `P` and speed $\alpha$ guaranteeing that
$g = \mathrm{gFormula12}\; P\; \alpha$ satisfies $s_2 < g < r_1$ and the five events
$\mathbf{r_1 s_1 r_2 s_2 1}$ occur in strictly increasing order $0 < t_1 < t_2 < t_3 < t_4 < g$. -/
def IsMode12EventOrderParams (P : RegionParams) (α : ℝ) : Prop :=
  let g := gFormula12 P α
  P.s₂ < g ∧ g < P.r₁ ∧ 0 < P.r₁ - g ∧ P.r₁ - g < P.s₁ ∧
    P.s₁ < (P.r₂ - P.s₁ - g) / α + P.s₁ ∧ (P.r₂ - P.s₁ - g) / α + P.s₁ < P.s₂

/-- Definitional unfolding of `IsMode12EventOrderParams`. -/
theorem isMode12EventOrderParams_def (P : RegionParams) (α : ℝ) :
    IsMode12EventOrderParams P α =
      (let g := gFormula12 P α
      P.s₂ < g ∧ g < P.r₁ ∧ 0 < P.r₁ - g ∧ P.r₁ - g < P.s₁ ∧
        P.s₁ < (P.r₂ - P.s₁ - g) / α + P.s₁ ∧
          (P.r₂ - P.s₁ - g) / α + P.s₁ < P.s₂) := by
  unfold IsMode12EventOrderParams; rfl

/-- Characterization of `IsMode12EventOrderParams`. -/
@[grind =]
theorem isMode12EventOrderParams_iff (P : RegionParams) (α : ℝ) :
    IsMode12EventOrderParams P α ↔
      let g := gFormula12 P α
      P.s₂ < g ∧ g < P.r₁ ∧ 0 < P.r₁ - g ∧ P.r₁ - g < P.s₁ ∧
        P.s₁ < (P.r₂ - P.s₁ - g) / α + P.s₁ ∧ (P.r₂ - P.s₁ - g) / α + P.s₁ < P.s₂ := by
  rw [isMode12EventOrderParams_def]

namespace IsMode12EventOrderParams

variable {P : RegionParams} {α : ℝ}

theorem s₂_lt_g (h : IsMode12EventOrderParams P α) : P.s₂ < gFormula12 P α := h.1
theorem g_lt_r₁ (h : IsMode12EventOrderParams P α) : gFormula12 P α < P.r₁ := h.2.1
theorem t₁_pos (h : IsMode12EventOrderParams P α) : 0 < P.r₁ - gFormula12 P α := h.2.2.1
theorem t₁_lt_s₁ (h : IsMode12EventOrderParams P α) : P.r₁ - gFormula12 P α < P.s₁ := h.2.2.2.1
theorem s₁_lt_t₃ (h : IsMode12EventOrderParams P α) :
    P.s₁ < (P.r₂ - P.s₁ - gFormula12 P α) / α + P.s₁ := h.2.2.2.2.1
theorem t₃_lt_s₂ (h : IsMode12EventOrderParams P α) :
    (P.r₂ - P.s₁ - gFormula12 P α) / α + P.s₁ < P.s₂ := h.2.2.2.2.2

/-- Under `IsMode12EventOrderParams`, $g + s_1 < r_2$ whenever $\alpha > 0$. -/
theorem g_add_s₁_lt_r₂ (h : IsMode12EventOrderParams P α) (hα : 0 < α) :
    gFormula12 P α + P.s₁ < P.r₂ := by
  have hnum : 0 < P.r₂ - P.s₁ - gFormula12 P α :=
    (div_pos_iff_of_pos_right hα).mp (by linarith [h.s₁_lt_t₃])
  linarith

/-- Under `IsMode12EventOrderParams`, the reset parameter $g$ lies in $(0, 1)$. -/
theorem gFormula12_mem_Ioo (h : IsMode12EventOrderParams P α) :
    gFormula12 P α ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨P.s₂_pos.trans h.s₂_lt_g, h.g_lt_r₁.trans P.r₁_lt_one⟩

/-- Under `IsMode12EventOrderParams`, $g \in [0, 1)$. -/
theorem gFormula12_mem_Ico (h : IsMode12EventOrderParams P α) :
    gFormula12 P α ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨h.gFormula12_mem_Ioo.1.le, h.gFormula12_mem_Ioo.2⟩

end IsMode12EventOrderParams

/-! ### One-Cycle Trajectory `pcsCycle12` and Periodic Extension `pcsTraj12` -/

/-- One-cycle piecewise-affine mode $1:2$ PCS trajectory $(D_0(t), D_1(t), M(t))$ on $[0, g]$
starting at $(0, g, g)$ and crossing $\mathbf{r_1 s_1 r_2 s_2 1}$. -/
noncomputable def pcsCycle12 (P : RegionParams) (α g : ℝ) (t : ℝ) : ClusterState 1 2 where
  daughter i :=
    if i = 0 then t
    else if t ≤ P.s₁ then g + t
    else if t ≤ (P.r₂ - P.s₁ - g) / α + P.s₁ then α * (t - P.s₁) + P.s₁ + g
    else t - (P.r₂ - P.s₁ - g) / α - P.s₁ + P.r₂
  mother _ :=
    if t ≤ P.s₁ then g + t
    else if t ≤ (P.r₂ - P.s₁ - g) / α + P.s₁ then α * (t - P.s₁) + P.s₁ + g
    else t - (P.r₂ - P.s₁ - g) / α - P.s₁ + P.r₂

/-- Definitional unfolding of `pcsCycle12`. -/
theorem pcsCycle12_def (P : RegionParams) (α g t : ℝ) :
    pcsCycle12 P α g t =
      { daughter := fun i ↦
          if i = 0 then t
          else if t ≤ P.s₁ then g + t
          else if t ≤ (P.r₂ - P.s₁ - g) / α + P.s₁ then α * (t - P.s₁) + P.s₁ + g
          else t - (P.r₂ - P.s₁ - g) / α - P.s₁ + P.r₂
        mother := fun _ ↦
          if t ≤ P.s₁ then g + t
          else if t ≤ (P.r₂ - P.s₁ - g) / α + P.s₁ then α * (t - P.s₁) + P.s₁ + g
          else t - (P.r₂ - P.s₁ - g) / α - P.s₁ + P.r₂ } := by
  unfold pcsCycle12; rfl

@[simp] theorem pcsCycle12_daughter_zero (P : RegionParams) (α g t : ℝ) :
    (pcsCycle12 P α g t).daughter 0 = t := by simp [pcsCycle12_def]
@[simp] theorem pcsCycle12_mother_eq_daughter_one (P : RegionParams) (α g t : ℝ) :
    (pcsCycle12 P α g t).mother 0 = (pcsCycle12 P α g t).daughter 1 := by simp [pcsCycle12_def]

theorem pcsCycle12_daughter_one_of_le_s₁ (P : RegionParams) {α g t : ℝ} (ht : t ≤ P.s₁) :
    (pcsCycle12 P α g t).daughter 1 = g + t := by simp [pcsCycle12_def, ht]

theorem pcsCycle12_daughter_one_of_s₁_lt_le (P : RegionParams) {α g t : ℝ}
    (ht₁ : P.s₁ < t) (ht₂ : t ≤ (P.r₂ - P.s₁ - g) / α + P.s₁) :
    (pcsCycle12 P α g t).daughter 1 = α * (t - P.s₁) + P.s₁ + g := by
  simp [pcsCycle12_def, not_le.mpr ht₁, ht₂]

theorem pcsCycle12_daughter_one_of_gt (P : RegionParams) {α g t : ℝ}
    (ht : (P.r₂ - P.s₁ - g) / α + P.s₁ < t) (hα : 0 < α) (hg : g + P.s₁ < P.r₂) :
    (pcsCycle12 P α g t).daughter 1 = t - (P.r₂ - P.s₁ - g) / α - P.s₁ + P.r₂ := by
  have h1 : P.s₁ < t := by have : 0 < (P.r₂ - P.s₁ - g) / α := div_pos (by linarith) hα; linarith
  simp [pcsCycle12_def, not_le.mpr h1, not_le.mpr ht]

theorem pcsCycle12_zero_daughter_zero (P : RegionParams) (α g : ℝ) :
    (pcsCycle12 P α g 0).daughter 0 = 0 := by simp [pcsCycle12_daughter_zero]
@[simp] theorem pcsCycle12_zero_daughter_one (P : RegionParams) (α g : ℝ) :
    (pcsCycle12 P α g 0).daughter 1 = g := by simp [pcsCycle12_daughter_one_of_le_s₁ P P.s₁_pos.le]
theorem pcsCycle12_zero_mother (P : RegionParams) (α g : ℝ) :
    (pcsCycle12 P α g 0).mother 0 = g := by simp

theorem pcsCycle12_at_t₁ (P : RegionParams) {α g : ℝ} (hg : P.r₁ - g < P.s₁) :
    (pcsCycle12 P α g (pcsTime₁ P g)).daughter 1 = P.r₁ := by
  rw [pcsTime₁_def, pcsCycle12_daughter_one_of_le_s₁ P hg.le]; ring

theorem pcsCycle12_at_t₂ (P : RegionParams) (α g : ℝ) :
    (pcsCycle12 P α g (pcsTime₂ P)).daughter 0 = P.s₁ := by
  rw [pcsTime₂_def, pcsCycle12_daughter_zero]

theorem pcsCycle12_at_t₃ (P : RegionParams) {α g : ℝ} (hα : α ≠ 0)
    (ht : 0 < (P.r₂ - P.s₁ - g) / α) :
    (pcsCycle12 P α g (pcsTime₃ P α g)).daughter 1 = P.r₂ := by
  rw [pcsTime₃_def, pcsCycle12_daughter_one_of_s₁_lt_le P (by linarith) le_rfl]; field_simp; ring

theorem pcsCycle12_at_t₄ (P : RegionParams) (α g : ℝ) :
    (pcsCycle12 P α g (pcsTime₄ P)).daughter 0 = P.s₂ := by
  rw [pcsTime₄_def, pcsCycle12_daughter_zero]

theorem pcsCycle12_at_tStar (P : RegionParams) {α g : ℝ} (hα : 0 < α) (hg : g + P.s₁ < P.r₂) :
    (pcsCycle12 P α g (pcsTimeStar P α g)).daughter 1 = 1 := by
  rw [pcsTimeStar_def, pcsCycle12_daughter_one_of_gt P (by linarith [P.r₂_lt_one]) hα hg]; ring

/-- Continuity of the coordinate trajectories of `pcsCycle12 P α g` on `ℝ` whenever
$\alpha \ne 0$ and $s_1 \le (r_2 - s_1 - g)/\alpha + s_1$. -/
theorem continuous_pcsCycle12_daughter_one (P : RegionParams) {α g : ℝ}
    (hα : α ≠ 0) (ht : P.s₁ ≤ (P.r₂ - P.s₁ - g) / α + P.s₁) :
    Continuous (fun t ↦ (pcsCycle12 P α g t).daughter 1) := by
  let t₃ : ℝ := (P.r₂ - P.s₁ - g) / α + P.s₁
  let f₁ : ℝ → ℝ := fun t ↦ g + t
  let f₂ : ℝ → ℝ := fun t ↦ α * (t - P.s₁) + P.s₁ + g
  let f₃ : ℝ → ℝ := fun t ↦ t - (P.r₂ - P.s₁ - g) / α - P.s₁ + P.r₂
  have hf₂₃ : Continuous (fun t ↦ if t ≤ t₃ then f₂ t else f₃ t) := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun a ha ↦ ?_
    have hat : a = t₃ := ha; subst hat; dsimp [f₂, f₃, t₃]; field_simp; ring
  have h12 : Continuous (fun t ↦ if t ≤ P.s₁ then f₁ t else if t ≤ t₃ then f₂ t else f₃ t) := by
    refine Continuous.if_le (by fun_prop) hf₂₃ continuous_id continuous_const fun a ha ↦ ?_
    have hat : a = P.s₁ := ha; subst hat; dsimp [f₁, f₂, t₃]
    rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot ht).elim)]; ring
  simpa [pcsCycle12_def, f₁, f₂, f₃, t₃] using h12

/-- Global $g$-periodic mode $1:2$ PCS trajectory extending `pcsCycle12` from $[0, g)$ to all
$t \in \mathbb{R}$ via `periodicClusterExtend`. -/
@[expose] noncomputable def pcsTraj12 (P : RegionParams) (α g t : ℝ) : ClusterState 1 2 :=
  if hg : 0 < g then periodicClusterExtend g hg (pcsCycle12 P α g) t
  else pcsCycle12 P α g t

/-- Definitional unfolding of `pcsTraj12`. -/
theorem pcsTraj12_def (P : RegionParams) (α g t : ℝ) :
    pcsTraj12 P α g t =
      if hg : 0 < g then periodicClusterExtend g hg (pcsCycle12 P α g) t
      else pcsCycle12 P α g t := rfl

theorem pcsTraj12_eq_cycle_of_mem_Ico (P : RegionParams) (α : ℝ) {g t : ℝ} (hg : 0 < g)
    (ht : t ∈ Set.Ico 0 g) : pcsTraj12 P α g t = pcsCycle12 P α g t := by
  rw [pcsTraj12_def]; split_ifs
  exact periodicClusterExtend_eq_self hg (pcsCycle12 P α g) ht

theorem pcsTraj12_add_period (P : RegionParams) (α : ℝ) {g : ℝ} (hg : 0 < g) (t : ℝ) :
    pcsTraj12 P α g (t + g) = pcsTraj12 P α g t := by
  rw [pcsTraj12_def, pcsTraj12_def]; split_ifs
  exact periodicClusterExtend_add_period g hg (pcsCycle12 P α g) t

theorem pcsTraj12_zero (P : RegionParams) (α g : ℝ) :
    pcsTraj12 P α g 0 = pcsCycle12 P α g 0 := by
  by_cases hg : 0 < g
  · exact pcsTraj12_eq_cycle_of_mem_Ico P α hg ⟨le_rfl, hg⟩
  · simp [pcsTraj12_def, hg]

@[simp] theorem pcsTraj12_zero_daughter_zero (P : RegionParams) (α g : ℝ) :
    (pcsTraj12 P α g 0).daughter 0 = 0 := by rw [pcsTraj12_zero, pcsCycle12_zero_daughter_zero]
@[simp] theorem pcsTraj12_zero_daughter_one (P : RegionParams) (α g : ℝ) :
    (pcsTraj12 P α g 0).daughter 1 = g := by rw [pcsTraj12_zero, pcsCycle12_zero_daughter_one]
@[simp] theorem pcsTraj12_zero_mother (P : RegionParams) (α g : ℝ) :
    (pcsTraj12 P α g 0).mother 0 = g := by rw [pcsTraj12_zero, pcsCycle12_zero_mother]

/-! ### ODE Verification, Event Order, and Mode 1:2 PCS Certification -/

/-- Verification that `pcsCycle12 P (alpha12 ρ) g` solves the cluster ODE `IsClusterODESolutionOn`
on $[0, g]$ under `IsMode12EventOrderParams P (alpha12 ρ)` and `IsPositiveFeedback ρ`. -/
theorem pcsCycle12_isClusterODESolutionOn (P : RegionParams) {ρ : ℝ → ℝ}
    (hρ : IsPositiveFeedback ρ) (hp : IsMode12EventOrderParams P (alpha12 ρ)) :
    let α := alpha12 ρ
    let g := gFormula12 P α
    IsClusterODESolutionOn P ρ (pcsCycle12 P α g) 0 g := by
  intro α g
  have hα_pos : 0 < α := alpha12_pos hρ
  have hcont₁ : Continuous (fun t ↦ (pcsCycle12 P α g t).daughter 1) :=
    continuous_pcsCycle12_daughter_one P hα_pos.ne' hp.s₁_lt_t₃.le
  have assemble : ∀ (t v₁ : ℝ),
      HasDerivAt (fun s ↦ (pcsCycle12 P α g s).daughter 0) 1 t →
      HasDerivAt (fun s ↦ (pcsCycle12 P α g s).daughter 1) v₁ t →
      clusterPointVelocity P ρ (pcsCycle12 P α g t) ((pcsCycle12 P α g t).daughter 0) = 1 →
      clusterPointVelocity P ρ (pcsCycle12 P α g t) ((pcsCycle12 P α g t).daughter 1) = v₁ →
      (∀ i : Fin 2, HasDerivAt (fun s ↦ (pcsCycle12 P α g s).daughter i)
        (clusterPointVelocity P ρ (pcsCycle12 P α g t) ((pcsCycle12 P α g t).daughter i)) t) ∧
      (∀ j : Fin 1, HasDerivAt (fun s ↦ (pcsCycle12 P α g s).mother j)
        (clusterPointVelocity P ρ (pcsCycle12 P α g t) ((pcsCycle12 P α g t).mother j)) t) := by
    intro t v₁ hd₀ hd₁ hv₀ hv₁
    simp only [Fin.forall_fin_two, Fin.forall_fin_one, pcsCycle12_mother_eq_daughter_one]
    exact ⟨⟨hv₀ ▸ hd₀, hv₁ ▸ hd₁⟩, hv₁ ▸ hd₁⟩
  rw [isClusterODESolutionOn_iff]
  refine ⟨Fin.forall_fin_two.mpr ⟨continuous_id.continuousOn, hcont₁.continuousOn⟩,
    Fin.forall_fin_one.mpr hcont₁.continuousOn, {P.s₁, (P.r₂ - P.s₁ - g) / α + P.s₁}, ?_⟩
  intro t ht htE
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htE
  obtain ⟨ht₂, ht₃⟩ := htE
  have hD₀_deriv : HasDerivAt (fun s ↦ (pcsCycle12 P α g s).daughter 0) 1 t := hasDerivAt_id t
  rcases lt_or_gt_of_ne ht₂ with h_lt_s₁ | h_gt_s₁
  · have hev : (fun s ↦ (pcsCycle12 P α g s).daughter 1) =ᶠ[𝓝 t] fun s ↦ g + s := by
      filter_upwards [Iio_mem_nhds h_lt_s₁] with s hs
      exact pcsCycle12_daughter_one_of_le_s₁ P hs.le
    have hd₀_nS : (pcsCycle12 P α g t).daughter 0 ∉ P.signalingRegion := by
      rw [pcsCycle12_daughter_zero, P.mem_signalingRegion_iff, not_and_or]
      exact Or.inl (not_le.mpr h_lt_s₁)
    have hd₀_nR : (pcsCycle12 P α g t).daughter 0 ∉ P.responsiveRegion := by
      rw [pcsCycle12_daughter_zero, P.mem_responsiveRegion_iff, not_and_or]
      exact Or.inl (not_le.mpr (h_lt_s₁.trans P.s₁_lt_r₁))
    have hd₁_nS : (pcsCycle12 P α g t).daughter 1 ∉ P.signalingRegion := by
      rw [pcsCycle12_daughter_one_of_le_s₁ P h_lt_s₁.le, P.mem_signalingRegion_iff, not_and_or]
      exact Or.inr (not_le.mpr (by linarith [ht.1, hp.s₂_lt_g]))
    have hI := clusterSignalingFraction_mode12_eq_zero hd₀_nS hd₁_nS (by simpa using hd₁_nS)
    have hv₁ : clusterPointVelocity P ρ (pcsCycle12 P α g t)
        ((pcsCycle12 P α g t).daughter 1) = 1 := by
      classical
      rw [clusterPointVelocity_def, hI, hρ.map_zero, add_zero]; split_ifs <;> rfl
    exact assemble t 1 hD₀_deriv (((hasDerivAt_id t).const_add g).congr_of_eventuallyEq hev)
      (clusterPointVelocity_of_notMem_responsiveRegion P ρ _ hd₀_nR) hv₁
  · rcases lt_or_gt_of_ne ht₃ with h_lt_t₃ | h_gt_t₃
    · let t₃ : ℝ := (P.r₂ - P.s₁ - g) / α + P.s₁
      have hev : (fun s ↦ (pcsCycle12 P α g s).daughter 1) =ᶠ[𝓝 t]
          fun s ↦ α * (s - P.s₁) + P.s₁ + g := by
        filter_upwards [Ioo_mem_nhds h_gt_s₁ h_lt_t₃] with s hs
        exact pcsCycle12_daughter_one_of_s₁_lt_le P hs.1 hs.2.le
      have hD₁_deriv : HasDerivAt (fun s ↦ (pcsCycle12 P α g s).daughter 1) α t :=
        HasDerivAt.congr_of_eventuallyEq (by
          simpa using
            ((((hasDerivAt_id t).sub_const P.s₁).const_mul α).add_const P.s₁).add_const g) hev
      have hd₀_S : (pcsCycle12 P α g t).daughter 0 ∈ P.signalingRegion := by
        rw [pcsCycle12_daughter_zero, P.mem_signalingRegion_iff]
        exact ⟨h_gt_s₁.le, (h_lt_t₃.trans hp.t₃_lt_s₂).le⟩
      have hd₁_R : (pcsCycle12 P α g t).daughter 1 ∈ P.responsiveRegion := by
        rw [pcsCycle12_daughter_one_of_s₁_lt_le P h_gt_s₁ h_lt_t₃.le, P.mem_responsiveRegion_iff]
        have hpos : 0 ≤ α * (t - P.s₁) := mul_nonneg hα_pos.le (sub_nonneg.mpr h_gt_s₁.le)
        have hle : α * (t - P.s₁) ≤ α * (t₃ - P.s₁) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right h_lt_t₃.le P.s₁) hα_pos.le
        have hcalc : α * (t₃ - P.s₁) + P.s₁ + g = P.r₂ := by dsimp [t₃]; field_simp; ring
        exact ⟨by linarith [hp.t₁_lt_s₁], by linarith⟩
      have hd₁_nS := P.notMem_signalingRegion_of_mem_responsiveRegion hd₁_R
      have hI := clusterSignalingFraction_mode12_eq_one_third hd₀_S hd₁_nS (by simpa using hd₁_nS)
      have hv₁ : clusterPointVelocity P ρ (pcsCycle12 P α g t)
          ((pcsCycle12 P α g t).daughter 1) = α := by
        rw [clusterPointVelocity_of_mem_responsiveRegion P ρ _ hd₁_R, hI]
        dsimp [α]; rw [alpha12_def]
      exact assemble t α hD₀_deriv hD₁_deriv
        (clusterPointVelocity_of_notMem_responsiveRegion P ρ _
          (P.notMem_responsiveRegion_of_mem_signalingRegion hd₀_S)) hv₁
    · have hg_s₁_lt_r₂ := hp.g_add_s₁_lt_r₂ hα_pos
      have hev : (fun s ↦ (pcsCycle12 P α g s).daughter 1) =ᶠ[𝓝 t]
          fun s ↦ s - (P.r₂ - P.s₁ - g) / α - P.s₁ + P.r₂ := by
        filter_upwards [Ioi_mem_nhds h_gt_t₃] with s hs
        exact pcsCycle12_daughter_one_of_gt P hs hα_pos hg_s₁_lt_r₂
      have hD₁_deriv : HasDerivAt (fun s ↦ (pcsCycle12 P α g s).daughter 1) 1 t :=
        HasDerivAt.congr_of_eventuallyEq (by
          simpa using ((((hasDerivAt_id t).sub_const
            ((P.r₂ - P.s₁ - g) / α)).sub_const P.s₁).add_const P.r₂)) hev
      have hd₀_nR : (pcsCycle12 P α g t).daughter 0 ∉ P.responsiveRegion := by
        rw [pcsCycle12_daughter_zero, P.mem_responsiveRegion_iff, not_and_or]
        exact Or.inl (not_le.mpr (ht.2.trans hp.g_lt_r₁))
      have hd₁_nR : (pcsCycle12 P α g t).daughter 1 ∉ P.responsiveRegion := by
        rw [pcsCycle12_daughter_one_of_gt P h_gt_t₃ hα_pos hg_s₁_lt_r₂,
          P.mem_responsiveRegion_iff, not_and_or]
        exact Or.inr (not_le.mpr (by linarith))
      exact assemble t 1 hD₀_deriv hD₁_deriv
        (clusterPointVelocity_of_notMem_responsiveRegion P ρ _ hd₀_nR)
        (clusterPointVelocity_of_notMem_responsiveRegion P ρ _ hd₁_nR)

/-- Verification that `pcsCycle12 P α g` follows `canonicalEventOrder = [r₁, s₁, r₂, s₂, 1]`. -/
theorem pcsCycle12_followsEventOrder (P : RegionParams) {α : ℝ} (hα : 0 < α)
    (hp : IsMode12EventOrderParams P α) :
    let g := gFormula12 P α
    FollowsEventOrder P (fun t ↦ (pcsCycle12 P α g t).daughter) canonicalEventOrder
      [pcsTime₁ P g, pcsTime₂ P, pcsTime₃ P α g, pcsTime₄ P, pcsTimeStar P α g] := by
  intro g
  have htStar_eq := pcsTimeStar_eq_gFormula12 P hα.ne' (by linarith)
  have hdiv_pos : 0 < (P.r₂ - P.s₁ - g) / α := by linarith [hp.s₁_lt_t₃]
  rw [followsEventOrder_iff, canonicalEventOrder_def]
  refine ⟨?_, ?_⟩
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true,
      pcsTime₁_def, pcsTime₂_def, pcsTime₃_def, pcsTime₄_def]
    rw [htStar_eq]
    exact ⟨hp.t₁_lt_s₁, hp.s₁_lt_t₃, hp.t₃_lt_s₂, hp.s₂_lt_g⟩
  · simp only [List.forall₂_cons, List.forall₂_nil_left_iff, occursAtEvent_iff]
    refine ⟨⟨1, ?_⟩, ⟨0, ?_⟩, ⟨1, ?_⟩, ⟨0, ?_⟩, ⟨1, ?_⟩, trivial⟩
    · rw [ClusterEvent.threshold_r₁, pcsCycle12_at_t₁ P hp.t₁_lt_s₁]
    · rw [ClusterEvent.threshold_s₁, pcsCycle12_at_t₂]
    · rw [ClusterEvent.threshold_r₂, pcsCycle12_at_t₃ P hα.ne' hdiv_pos]
    · rw [ClusterEvent.threshold_s₂, pcsCycle12_at_t₄]
    · rw [ClusterEvent.threshold_one, pcsCycle12_at_tStar P hα (hp.g_add_s₁_lt_r₂ hα)]

/-- Verification that `(pcsTraj12 P (alpha12 ρ) g, pcsCycle12 P (alpha12 ρ) g)` forms a mode
$1:2$ `IsModePCSCycle` with period $g$. -/
theorem isModePCSCycle_pcsTraj12 (P : RegionParams) {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ)
    (hp : IsMode12EventOrderParams P (alpha12 ρ)) :
    let α := alpha12 ρ
    let g := gFormula12 P α
    IsModePCSCycle P ρ 1 2 g g (pcsTraj12 P α g) (pcsCycle12 P α g) := by
  intro α g
  have hα_pos : 0 < α := alpha12_pos hρ
  have hg_mem := hp.gFormula12_mem_Ico
  have hg_pos := hp.gFormula12_mem_Ioo.1
  have htStar_eq := pcsTimeStar_eq_gFormula12 P hα_pos.ne' (by linarith)
  have h1 := pcsCycle12_at_tStar P hα_pos (hp.g_add_s₁_lt_r₂ hα_pos)
  rw [htStar_eq] at h1
  have hcyc := isModePCSCycle_periodicClusterExtend hg_pos
    (X_cycle := pcsCycle12 P α g) (by norm_num) (by norm_num) hg_mem
    (fun t _ j _ ↦ by fin_cases j; rfl)
    (fun _ ↦ pcsCycle12_zero_daughter_zero P α g) (fun _ ↦ pcsCycle12_zero_mother P α g)
    (fun i₁ i₂ hi ↦ by
      fin_cases i₁ <;> fin_cases i₂
      · exact (lt_irrefl 0 hi).elim
      · simpa using hg_pos
      · exact absurd hi (by decide)
      · exact (lt_irrefl 1 hi).elim)
    (Fin.forall_fin_two.mpr ⟨by simp, by simpa using hg_mem⟩)
    (Fin.forall_fin_one.mpr (by simpa using ⟨le_rfl, hp.gFormula12_mem_Ioo.2⟩))
    (pcsCycle12_isClusterODESolutionOn P hρ hp)
    (fun k hk ↦ by
      obtain rfl : k = 0 := by omega
      change (pcsCycle12 P α g g).daughter 0 = (pcsCycle12 P α g 0).daughter 1
      simp)
    (fun _ ↦ pcsCycle12_daughter_zero P α g g) (fun _ ↦ h1)
    (fun _ ↦ by simpa [pcsCycle12_mother_eq_daughter_one] using h1)
  have heq : periodicClusterExtend g hg_pos (pcsCycle12 P α g) = pcsTraj12 P α g :=
    funext fun t ↦ by
      rw [pcsTraj12_def]; split_ifs with h
      · rfl
      · exact absurd hg_pos h
  rwa [heq] at hcyc

/-- Verification that `pcsTraj12 P (alpha12 ρ) (gFormula12 P (alpha12 ρ))` is a mode $1:2$ PCS
with return time $g$. -/
theorem isModePCS_pcsTraj12 (P : RegionParams) {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ)
    (hp : IsMode12EventOrderParams P (alpha12 ρ)) :
    IsModePCS P ρ 1 2 (gFormula12 P (alpha12 ρ))
      (pcsTraj12 P (alpha12 ρ) (gFormula12 P (alpha12 ρ))) :=
  (isModePCSCycle_pcsTraj12 P hρ hp).isModePCS

/-! ### Uniqueness of $g$ from the Mode 1:2 Cluster ODE -/

/-- Uniqueness of $g$ from the mode $1:2$ cluster ODE (`Lemma 3.1`): if `X : ℝ → ClusterState 1 2`
solves `IsClusterODESolutionOn P ρ X 0 tStar` under positive feedback with $s_2 < g < r_1$, initial
condition $(0, g, g)$, synchronization $M(t) = D_1(t)$, and strictly ordered event crossings
$0 < t_1 < t_2 < t_3 < t_4 < t^*$ for $\mathbf{r_1 s_1 r_2 s_2 1}$ returning with $D_0(t^*) = g$
and $D_1(t^*) = 1$, then $g = \mathrm{gFormula12}\; P\; (\alpha_{1/3})$, $t^* = g$, all event
times match `pcsTime₁..₄`, and `X` agrees with `pcsCycle12` on $[0, t^*]$. -/
theorem lemma12g_of_ode (P : RegionParams) {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ)
    {g t₁ t₂ t₃ t₄ tStar : ℝ} {X : ℝ → ClusterState 1 2}
    (hg : P.s₂ < g ∧ g < P.r₁) (ht : 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₄ ∧ t₄ < tStar)
    (hODE : IsClusterODESolutionOn P ρ X 0 tStar)
    (hinit : (X 0).daughter 0 = 0 ∧ (X 0).daughter 1 = g ∧ (X 0).mother 0 = g)
    (hsync : ∀ t ∈ Set.Icc 0 tStar, (X t).mother 0 = (X t).daughter 1)
    (hev : (X t₁).daughter 1 = P.r₁ ∧ (X t₂).daughter 0 = P.s₁ ∧
      (X t₃).daughter 1 = P.r₂ ∧ (X t₄).daughter 0 = P.s₂ ∧
      (X tStar).daughter 1 = 1 ∧ (X tStar).daughter 0 = g) :
    g = gFormula12 P (alpha12 ρ) ∧
    t₁ = pcsTime₁ P g ∧ t₂ = pcsTime₂ P ∧ t₃ = pcsTime₃ P (alpha12 ρ) g ∧
    t₄ = pcsTime₄ P ∧ tStar = g ∧
    ∀ t ∈ Set.Icc 0 tStar, X t = pcsCycle12 P (alpha12 ρ) g t := by
  obtain ⟨hs₂g, hgr₁⟩ := hg
  obtain ⟨ht₁_pos, ht₁₂, ht₂₃, ht₃₄, ht₄s⟩ := ht
  have ht₂_pos : 0 < t₂ := ht₁_pos.trans ht₁₂; have ht₃_pos : 0 < t₃ := ht₂_pos.trans ht₂₃
  have ht₄_pos : 0 < t₄ := ht₃_pos.trans ht₃₄; have htStar_pos : 0 < tStar := ht₄_pos.trans ht₄s
  obtain ⟨hmonoD, _⟩ := strictMonoOn_of_clusterODESolution (hρ.hasPositiveClusterSpeed 1 2) hODE
  rw [isClusterODESolutionOn_iff] at hODE
  obtain ⟨hcontD, _, E, hderiv⟩ := hODE
  obtain ⟨hD₀_0, hD₁_0, _⟩ := hinit
  obtain ⟨hD₁_t₁, hD₀_t₂, hD₁_t₃, hD₀_t₄, hD₁_tStar, hD₀_tStar⟩ := hev
  have hD₀_eq_id : ∀ t ∈ Set.Icc 0 tStar, (X t).daughter 0 = t := by
    have ha := affine_eq_of_hasDerivAt_const_except_finset (a := 0) (b := tStar) (hcontD 0)
      (fun t ht_oo htE ↦ by
        have hlt : (X t).daughter 0 < P.r₁ := by
          linarith [(hmonoD 0) (Set.Ioo_subset_Icc_self ht_oo) ⟨htStar_pos.le, le_rfl⟩ ht_oo.2,
            hD₀_tStar]
        have hnR : (X t).daughter 0 ∉ P.responsiveRegion := by
          rw [P.mem_responsiveRegion_iff, not_and_or]; exact Or.inl (not_le.mpr hlt)
        have hd₀ := (hderiv t ht_oo htE).1 0
        rwa [clusterPointVelocity_of_notMem_responsiveRegion P ρ (X t) hnR] at hd₀)
    intro t ht_cc; linarith [ha le_rfl ht_cc.1 ht_cc.2, hD₀_0]
  have ht₂_eq : t₂ = P.s₁ := by linarith [hD₀_eq_id t₂ ⟨ht₂_pos.le, by linarith⟩, hD₀_t₂]
  have ht₄_eq : t₄ = P.s₂ := by linarith [hD₀_eq_id t₄ ⟨ht₄_pos.le, ht₄s.le⟩, hD₀_t₄]
  have htStar_eq : tStar = g := by linarith [hD₀_eq_id tStar ⟨htStar_pos.le, le_rfl⟩, hD₀_tStar]
  have ht₁_cc : t₁ ∈ Set.Icc 0 tStar := ⟨ht₁_pos.le, by linarith⟩
  have ht₃_cc : t₃ ∈ Set.Icc 0 tStar := ⟨ht₃_pos.le, by linarith⟩
  have ha0 := affine_eq_of_hasDerivAt_const_except_finset (a := 0) (b := t₁)
    ((hcontD 1).mono (Set.Icc_subset_Icc le_rfl ht₁_cc.2))
    (fun t ht_oo htE ↦ by
      have ht_all : t ∈ Set.Ioo 0 tStar := ⟨ht_oo.1, by linarith [ht_oo.2]⟩
      have hlt : (X t).daughter 1 < P.r₁ := by
        linarith [(hmonoD 1) (Set.Ioo_subset_Icc_self ht_all) ht₁_cc ht_oo.2, hD₁_t₁]
      have hnR : (X t).daughter 1 ∉ P.responsiveRegion := by
        rw [P.mem_responsiveRegion_iff, not_and_or]; exact Or.inl (not_le.mpr hlt)
      have hd₁ := (hderiv t ht_all htE).1 1
      rwa [clusterPointVelocity_of_notMem_responsiveRegion P ρ (X t) hnR] at hd₁)
  have ha1 := affine_eq_of_hasDerivAt_const_except_finset (a := t₁) (b := t₂)
    ((hcontD 1).mono (Set.Icc_subset_Icc ht₁_pos.le (by linarith)))
    (fun t ht_oo htE ↦ by
      have ht_all : t ∈ Set.Ioo 0 tStar := ⟨ht₁_pos.trans ht_oo.1, by linarith [ht_oo.2]⟩
      have ht_cc := Set.Ioo_subset_Icc_self ht_all
      have hD₀_nS : (X t).daughter 0 ∉ P.signalingRegion := by
        rw [hD₀_eq_id t ht_cc, P.mem_signalingRegion_iff, not_and_or]
        exact Or.inl (not_le.mpr (ht_oo.2.trans_eq ht₂_eq))
      have hD₁_nS : (X t).daughter 1 ∉ P.signalingRegion := by
        have hgt : P.r₁ < (X t).daughter 1 := by
          linarith [(hmonoD 1) ht₁_cc ht_cc ht_oo.1, hD₁_t₁]
        rw [P.mem_signalingRegion_iff, not_and_or]
        exact Or.inr (not_le.mpr (P.s₂_lt_r₁.trans hgt))
      have hI := clusterSignalingFraction_mode12_eq_zero hD₀_nS hD₁_nS
        (by rw [hsync t ht_cc]; exact hD₁_nS)
      have hv : clusterPointVelocity P ρ (X t) ((X t).daughter 1) = 1 := by
        classical
        rw [clusterPointVelocity_def, hI, hρ.map_zero, add_zero]; split_ifs <;> rfl
      have hd₁ := (hderiv t ht_all htE).1 1; rwa [hv] at hd₁)
  have ha2 := affine_eq_of_hasDerivAt_const_except_finset (a := t₂) (b := t₃)
    ((hcontD 1).mono (Set.Icc_subset_Icc ht₂_pos.le ht₃_cc.2))
    (fun t ht_oo htE ↦ by
      have ht_all : t ∈ Set.Ioo 0 tStar := ⟨ht₂_pos.trans ht_oo.1, by linarith [ht_oo.2]⟩
      have ht_cc := Set.Ioo_subset_Icc_self ht_all
      have hD₀_S : (X t).daughter 0 ∈ P.signalingRegion := by
        rw [hD₀_eq_id t ht_cc, P.mem_signalingRegion_iff]
        exact ⟨ht₂_eq ▸ ht_oo.1.le, ht₄_eq ▸ (ht_oo.2.trans ht₃₄).le⟩
      have hD₁_R : (X t).daughter 1 ∈ P.responsiveRegion := by
        rw [P.mem_responsiveRegion_iff]
        exact ⟨by linarith [(hmonoD 1) ht₁_cc ht_cc (ht₁₂.trans ht_oo.1), hD₁_t₁],
          by linarith [(hmonoD 1) ht_cc ht₃_cc ht_oo.2, hD₁_t₃]⟩
      have hD₁_nS := P.notMem_signalingRegion_of_mem_responsiveRegion hD₁_R
      have hI := clusterSignalingFraction_mode12_eq_one_third hD₀_S hD₁_nS
        (by rw [hsync t ht_cc]; exact hD₁_nS)
      have hv : clusterPointVelocity P ρ (X t) ((X t).daughter 1) = alpha12 ρ := by
        rw [clusterPointVelocity_of_mem_responsiveRegion P ρ (X t) hD₁_R, hI, alpha12_def]
      have hd₁ := (hderiv t ht_all htE).1 1; rwa [hv] at hd₁)
  have ha3 := affine_eq_of_hasDerivAt_const_except_finset (a := t₃) (b := tStar)
    ((hcontD 1).mono (Set.Icc_subset_Icc ht₃_pos.le le_rfl))
    (fun t ht_oo htE ↦ by
      have ht_all : t ∈ Set.Ioo 0 tStar := ⟨ht₃_pos.trans ht_oo.1, ht_oo.2⟩
      have hgt : P.r₂ < (X t).daughter 1 := by
        linarith [(hmonoD 1) ht₃_cc (Set.Ioo_subset_Icc_self ht_all) ht_oo.1, hD₁_t₃]
      have hnR : (X t).daughter 1 ∉ P.responsiveRegion := by
        rw [P.mem_responsiveRegion_iff, not_and_or]; exact Or.inr (not_le.mpr hgt)
      have hd₁ := (hderiv t ht_all htE).1 1
      rwa [clusterPointVelocity_of_notMem_responsiveRegion P ρ (X t) hnR] at hd₁)
  have hD₁_at_t₁ : (X t₁).daughter 1 = g + t₁ := by linarith [ha0 le_rfl ht₁_pos.le le_rfl, hD₁_0]
  have ht₁_eq : t₁ = pcsTime₁ P g := by rw [pcsTime₁_def]; linarith [hD₁_t₁, hD₁_at_t₁]
  have hD₁_at_t₂ : (X t₂).daughter 1 = g + P.s₁ := by
    linarith [ha1 le_rfl ht₁₂.le le_rfl, hD₁_at_t₁, ht₂_eq]
  have hα_pos : 0 < alpha12 ρ := alpha12_pos hρ
  have hD₁_at_t₃ : (X t₃).daughter 1 = alpha12 ρ * (t₃ - P.s₁) + P.s₁ + g := by
    have := ha2 le_rfl ht₂₃.le le_rfl; rw [hD₁_at_t₂, ht₂_eq] at this; linarith
  have ht₃_eq : t₃ = pcsTime₃ P (alpha12 ρ) g := by
    rw [pcsTime₃_def]
    have hdiv : t₃ - P.s₁ = (P.r₂ - P.s₁ - g) / alpha12 ρ :=
      (eq_div_iff hα_pos.ne').mpr (by linarith [hD₁_t₃, hD₁_at_t₃])
    linarith
  have hD₁_at_tStar :
      (X tStar).daughter 1 = tStar - (P.r₂ - P.s₁ - g) / alpha12 ρ - P.s₁ + P.r₂ := by
    have := ha3 le_rfl (ht₃₄.trans ht₄s).le le_rfl
    rw [hD₁_t₃, ht₃_eq, pcsTime₃_def] at this; linarith
  have hg_eq : g = gFormula12 P (alpha12 ρ) :=
    (gFormula12_eq_iff P hα_pos.ne' (by linarith)).mp
      (by linarith [hD₁_tStar, hD₁_at_tStar, htStar_eq])
  refine ⟨hg_eq, ht₁_eq, ht₂_eq, ht₃_eq, ht₄_eq, htStar_eq, fun t ht ↦ ?_⟩
  have hD₁_eq_pcs : (X t).daughter 1 = (pcsCycle12 P (alpha12 ρ) g t).daughter 1 := by
    rcases le_or_gt t t₁ with h1 | h1
    · rw [pcsCycle12_daughter_one_of_le_s₁ P (h1.trans (ht₁₂.le.trans ht₂_eq.le))]
      linarith [ha0 ht.1 h1 le_rfl, hD₁_0]
    · rcases le_or_gt t t₂ with h2 | h2
      · rw [pcsCycle12_daughter_one_of_le_s₁ P (h2.trans ht₂_eq.le)]
        linarith [ha1 h1.le h2 le_rfl, hD₁_at_t₁]
      · rcases le_or_gt t t₃ with h3 | h3
        · rw [pcsCycle12_daughter_one_of_s₁_lt_le P (ht₂_eq ▸ h2)
            (by rw [← pcsTime₃_def, ← ht₃_eq]; exact h3)]
          have := ha2 le_rfl h2.le h3; rw [hD₁_at_t₂, ht₂_eq] at this; linarith
        · have ht₃_lt : (P.r₂ - P.s₁ - g) / alpha12 ρ + P.s₁ < t := by
            rw [← pcsTime₃_def, ← ht₃_eq]; exact h3
          have hg_s₁_lt_r₂ : g + P.s₁ < P.r₂ := by
            have hlt : P.s₁ < (P.r₂ - P.s₁ - g) / alpha12 ρ + P.s₁ := by
              rw [← pcsTime₃_def, ← ht₃_eq, ← ht₂_eq]; exact ht₂₃
            have : 0 < P.r₂ - P.s₁ - g := (div_pos_iff_of_pos_right hα_pos).mp (by linarith)
            linarith
          rw [pcsCycle12_daughter_one_of_gt P ht₃_lt hα_pos hg_s₁_lt_r₂]
          have := ha3 le_rfl h3.le ht.2; rw [hD₁_t₃, ht₃_eq, pcsTime₃_def] at this; linarith
  ext i
  · fin_cases i
    · exact (hD₀_eq_id t ht).trans (pcsCycle12_daughter_zero P (alpha12 ρ) g t).symm
    · exact hD₁_eq_pcs
  · fin_cases i
    change (X t).mother 0 = (pcsCycle12 P (alpha12 ρ) g t).mother 0
    rw [hsync t ht, hD₁_eq_pcs, pcsCycle12_mother_eq_daughter_one]

/-- Uniqueness of $g$ and period $\tau$ directly for `IsModePCSCycle P ρ 1 2 g τ X X_cycle`
with explicit event crossing equalities on `X_cycle`. -/
theorem IsModePCSCycle.g_eq_gFormula12 {P : RegionParams} {ρ : ℝ → ℝ} {g τ : ℝ}
    {X X_cycle : ℝ → ClusterState 1 2} (hcyc : IsModePCSCycle P ρ 1 2 g τ X X_cycle)
    (hρ : IsPositiveFeedback ρ) (hg : P.s₂ < g ∧ g < P.r₁)
    {t₁ t₂ t₃ t₄ : ℝ} (ht : 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₄ ∧ t₄ < τ)
    (hev : (X_cycle t₁).daughter 1 = P.r₁ ∧ (X_cycle t₂).daughter 0 = P.s₁ ∧
      (X_cycle t₃).daughter 1 = P.r₂ ∧ (X_cycle t₄).daughter 0 = P.s₂) :
    g = gFormula12 P (alpha12 ρ) ∧ τ = g := by
  have hc0 := hcyc.cycle_zero
  rcases hcyc with ⟨_, _, _, _, _, _, _, hsync, hd0, hm0, _, _, _, hODE, _, hshift_g,
    hlast_d, _⟩
  have hτ_pos : 0 < τ := by linarith
  have hinit :
      (X_cycle 0).daughter 0 = 0 ∧ (X_cycle 0).daughter 1 = g ∧ (X_cycle 0).mother 0 = g := by
    have hX0_m := hm0 (by norm_num)
    have hs0 := hsync 0 ⟨le_rfl, hτ_pos.le⟩ 0 (by norm_num)
    have hidx : (⟨2 - 1 + (0 : Fin 1).val, by norm_num⟩ : Fin 2) = 1 := rfl
    rw [hidx] at hs0; rw [← hc0] at hX0_m
    exact ⟨hc0 ▸ hd0 (by norm_num), hs0.symm.trans hX0_m, hX0_m⟩
  have hres := lemma12g_of_ode P hρ hg ht hODE hinit
    (fun t ht_cc ↦ hsync t ht_cc 0 (by norm_num))
    ⟨hev.1, hev.2.1, hev.2.2.1, hev.2.2.2, hlast_d (by norm_num), hshift_g (by norm_num)⟩
  exact ⟨hres.1, hres.2.2.2.2.2.1⟩

/-- Uniqueness of $g$ and period $\tau$ directly from `IsModePCSCycle` and
`FollowsEventOrder P (fun t ↦ (X_cycle t).daughter) canonicalEventOrder [t₁, t₂, t₃, t₄, τ]`. -/
theorem IsModePCSCycle.g_eq_gFormula12_of_followsEventOrder {P : RegionParams} {ρ : ℝ → ℝ}
    {g τ : ℝ} {X X_cycle : ℝ → ClusterState 1 2}
    (hcyc : IsModePCSCycle P ρ 1 2 g τ X X_cycle)
    (hρ : IsPositiveFeedback ρ) (hg : P.s₂ < g ∧ g < P.r₁) {t₁ t₂ t₃ t₄ : ℝ}
    (ht₁_nonneg : 0 ≤ t₁)
    (hord : FollowsEventOrder P (fun t ↦ (X_cycle t).daughter) canonicalEventOrder
      [t₁, t₂, t₃, t₄, τ]) :
    g = gFormula12 P (alpha12 ρ) ∧ τ = g := by
  rw [followsEventOrder_iff, canonicalEventOrder_def] at hord
  obtain ⟨hchain, hfa⟩ := hord
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hchain
  rcases hchain with ⟨ht₁₂, ht₂₃, ht₃₄, ht₄τ⟩
  obtain ⟨hmonoD, _⟩ := strictMonoOn_of_clusterODESolution (hρ.hasPositiveClusterSpeed 1 2)
    hcyc.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hτ_pos : 0 < τ := by linarith
  have hD₁_0 : (X_cycle 0).daughter 1 = g := by
    have hs0 := hcyc.2.2.2.2.2.2.2.1 0 ⟨le_rfl, hτ_pos.le⟩ 0 (by norm_num)
    have hm0 := hcyc.2.2.2.2.2.2.2.2.2.1 (by norm_num)
    rw [← hcyc.cycle_zero] at hm0; exact hs0.symm.trans hm0
  have hret₀ : (X_cycle τ).daughter 0 = g := hcyc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by norm_num)
  have hD₀_le : ∀ t ∈ Set.Icc 0 τ, (X_cycle t).daughter 0 ≤ g := fun t ht_cc ↦ by
    simpa [hret₀] using (hmonoD 0).le_iff_le ht_cc ⟨hτ_pos.le, le_rfl⟩ |>.mpr ht_cc.2
  have hD₁_ge : ∀ t ∈ Set.Icc 0 τ, g ≤ (X_cycle t).daughter 1 := fun t ht_cc ↦ by
    simpa [hD₁_0] using (hmonoD 1).le_iff_le ⟨le_rfl, hτ_pos.le⟩ ht_cc |>.mpr ht_cc.1
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff, occursAtEvent_iff] at hfa
  rcases hfa with ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩, ⟨i₃, hi₃⟩, ⟨i₄, hi₄⟩, _⟩
  have hD₁_t₁ : (X_cycle t₁).daughter 1 = P.r₁ := by
    fin_cases i₁
    · change (X_cycle t₁).daughter 0 = P.r₁ at hi₁
      have := hD₀_le t₁ ⟨ht₁_nonneg, by linarith⟩; linarith [hg.2]
    · change (X_cycle t₁).daughter 1 = P.r₁ at hi₁; exact hi₁
  have ht₁_ne : t₁ ≠ 0 := by
    intro ht₁_0
    rw [ht₁_0, hD₁_0] at hD₁_t₁
    linarith [hg.2]
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_nonneg ht₁_ne.symm
  have ht : 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₄ ∧ t₄ < τ := ⟨ht₁_pos, ht₁₂, ht₂₃, ht₃₄, ht₄τ⟩
  have hD₀_t₂ : (X_cycle t₂).daughter 0 = P.s₁ := by
    fin_cases i₂
    · change (X_cycle t₂).daughter 0 = P.s₁ at hi₂; exact hi₂
    · change (X_cycle t₂).daughter 1 = P.s₁ at hi₂
      have := hD₁_ge t₂ ⟨by linarith, by linarith⟩; linarith [P.s₁_lt_s₂, hg.1]
  have hD₁_t₃ : (X_cycle t₃).daughter 1 = P.r₂ := by
    fin_cases i₃
    · change (X_cycle t₃).daughter 0 = P.r₂ at hi₃
      have := hD₀_le t₃ ⟨by linarith, by linarith⟩; linarith [hg.2, P.r₁_lt_r₂]
    · change (X_cycle t₃).daughter 1 = P.r₂ at hi₃; exact hi₃
  have hD₀_t₄ : (X_cycle t₄).daughter 0 = P.s₂ := by
    fin_cases i₄
    · change (X_cycle t₄).daughter 0 = P.s₂ at hi₄; exact hi₄
    · change (X_cycle t₄).daughter 1 = P.s₂ at hi₄
      have := hD₁_ge t₄ ⟨by linarith, ht₄τ.le⟩; linarith [hg.1]
  exact hcyc.g_eq_gFormula12 hρ hg ht ⟨hD₁_t₁, hD₀_t₂, hD₁_t₃, hD₀_t₄⟩

end Papers.arxiv_2608_03604
