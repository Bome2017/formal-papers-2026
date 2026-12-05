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

public import Papers.arxiv_2608_03604.Mode12Trajectory
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Mode 1:2 Parameter Witnesses, Perturbed Trajectories, and Return Maps

This module formalizes Lemma 3.2 and Section 3.2 of *Population Structures with Positive Feedback
and Asymmetric Division* by Gabriel Dooley, Camden Kilton, Brynley Needham, Graham Walther, and
Todd R. Young (`arXiv:2608.03604v1`) under standard Lean axioms, uniformly for all $\alpha \ge 1$
(including $\alpha = 1$ for zero feedback):

1. **Admissible parameter witnesses (`Lemma 3.2`)**: `witnessMode12ParamsOfGeOne`,
   `witnessMode12ParamsOfGtOne`, `witnessMode12Params`, `exists_mode12EventOrderParams`, and
   `exists_open_mode12EventOrderParams`.
2. **Perturbed trajectories on the `pertRadius12` box**: `pertTime₁`–`pertTime₅`,
   `pertLiftTraj12`, `pertFixedTraj12`, `pertSwitchingTraj12`, and cluster ODE verification
   (`pertFixedTraj12_ode`, `pertSwitchingTraj12_ode`) covering $d_1 < g$, $d_1 = g$, and
   $d_1 > g$.
3. **Cohort event-closeness (`Definition 2.7`)**: `mode12CohortSpec`,
   `followsCohortSpec_pcsCycle12`, `pertFixedTraj12_isEventClose`, and
   `pertSwitchingTraj12_isEventClose`.
4. **Trajectory-defined return maps and `AddCircle 1` identities**: `partialReturnMap12Fixed`,
   `partialReturnMap12Switching`, `partialReturnMap12Fixed_eq_affine`,
   `partialReturnMap12Switching_eq_affine`, `poincareMap12Fixed`, `poincareMap12Switching`,
   `pertFixedTraj12_return_eq`, `pertSwitchingTraj12_return_eq`, and
   `exists_perturbed12Domain_all_sign_regimes`.

## Source correspondence

- `Asymmetric_Positive_Feedback.tex` (Sections 3.1–3.2,
  lines 1192–1604):
  - Lemma 3.2: `witnessMode12ParamsOfGeOne`, `witnessMode12Params`,
    `exists_mode12EventOrderParams`, `exists_open_mode12EventOrderParams`.
  - Section 3.2 (`F_{\mathbf{f}}, F_{\mathbf{s}}`): `pertTime₁`–`pertTime₅`, `pertLiftTraj12`,
    `pertFixedTraj12`, `pertSwitchingTraj12`, `pertRadius12`, `pertFixedTraj12_ode`,
    `pertSwitchingTraj12_ode`, `mode12CohortSpec`, `pertFixedTraj12_isEventClose`,
    `pertSwitchingTraj12_isEventClose`, `partialReturnMap12Fixed`, `partialReturnMap12Switching`,
    `poincareMap12Fixed`, `poincareMap12Switching`, `pertFixedTraj12_return_eq`,
    `pertSwitchingTraj12_return_eq`, `exists_perturbed12Domain_all_sign_regimes`.
-/

public section

namespace Papers.arxiv_2608_03604

open Topology

/-! ### Lemma 3.2: Parameter Existence for All $\alpha \ge 1$ -/

private noncomputable def mkWitness12 {α : ℝ} (hα : 1 ≤ α) :
    { P : RegionParams // IsMode12EventOrderParams P α } := by
  let s₁ : ℝ := 1 / (2 * (1 + α))
  let r₂ : ℝ := (1 / 2 + s₁ + 1) / 2
  let g : ℝ := (α + (1 - α) * (r₂ - s₁)) / (1 + α)
  let t₃ : ℝ := (r₂ - s₁ - g) / α + s₁
  let s₂ : ℝ := (t₃ + g) / 2
  let r₁ : ℝ := g + s₁ / 2
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have h1α_pos : 0 < 1 + α := by linarith
  have hs₁_pos : 0 < s₁ := by dsimp [s₁]; positivity
  have hs₁_lt_half : s₁ < 1 / 2 := by
    dsimp [s₁]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hr₂_lt_one : r₂ < 1 := by dsimp [r₂]; linarith
  have hhalf_lt_diff : 1 / 2 < r₂ - s₁ := by dsimp [r₂]; linarith
  have hdiff_sub_g_pos : 0 < r₂ - s₁ - g := by
    have hid : r₂ - s₁ - g = α * (2 * (r₂ - s₁) - 1) / (1 + α) := by
      dsimp [g]; field_simp; ring
    rw [hid]; exact div_pos (mul_pos hα_pos (by linarith)) h1α_pos
  have hs₁_lt_t₃ : s₁ < t₃ := by dsimp [t₃]; linarith [div_pos hdiff_sub_g_pos hα_pos]
  have ht₃_lt_g : t₃ < g := by
    have hid : g - t₃ = 1 - r₂ := by dsimp [g, t₃]; field_simp; ring
    linarith
  have hs₁_lt_s₂ : s₁ < s₂ := by dsimp [s₂]; linarith
  have ht₃_lt_s₂ : t₃ < s₂ := by dsimp [s₂]; linarith
  have hs₂_lt_g : s₂ < g := by dsimp [s₂]; linarith
  have hg_lt_r₁ : g < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt_r₂ : r₁ < r₂ := by dsimp [r₁]; linarith
  have hr₁g_lt_s₁ : r₁ - g < s₁ := by dsimp [r₁]; linarith
  refine ⟨⟨s₁, s₂, r₁, r₂, hs₁_pos, hs₁_lt_s₂, hs₂_lt_g.trans hg_lt_r₁, hr₁_lt_r₂, hr₂_lt_one⟩, ?_⟩
  rw [isMode12EventOrderParams_iff]
  have hg_eq : gFormula12 ⟨s₁, s₂, r₁, r₂, hs₁_pos, hs₁_lt_s₂, hs₂_lt_g.trans hg_lt_r₁,
      hr₁_lt_r₂, hr₂_lt_one⟩ α = g := by rw [gFormula12_def]
  dsimp only; rw [hg_eq]
  exact ⟨hs₂_lt_g, hg_lt_r₁, sub_pos.mpr hg_lt_r₁, hr₁g_lt_s₁, hs₁_lt_t₃, ht₃_lt_s₂⟩

/-- Explicit mode $1:2$ region parameters `(s₁, s₂, r₁, r₂)` realizing the event order
$\mathbf{r_1 s_1 r_2 s_2 1}$ for any speed $\alpha \ge 1$ (`Lemma 3.2`). -/
noncomputable def witnessMode12ParamsOfGeOne (α : ℝ) (hα : 1 ≤ α) : RegionParams :=
  (mkWitness12 hα).1

/-- Strict-feedback alias for `witnessMode12ParamsOfGeOne`. -/
noncomputable def witnessMode12ParamsOfGtOne (α : ℝ) (hα : 1 < α) : RegionParams :=
  witnessMode12ParamsOfGeOne α hα.le

/-- Witness region parameters associated to any `IsPositiveFeedback ρ` (`Lemma 3.2`). -/
noncomputable def witnessMode12Params {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ) : RegionParams :=
  witnessMode12ParamsOfGeOne (alpha12 ρ) (one_le_alpha12 hρ)

/-- Definitional unfolding of `witnessMode12ParamsOfGtOne`. -/
theorem witnessMode12ParamsOfGtOne_def (α : ℝ) (hα : 1 < α) :
    witnessMode12ParamsOfGtOne α hα = witnessMode12ParamsOfGeOne α hα.le := by
  unfold witnessMode12ParamsOfGtOne; rfl

/-- Definitional unfolding of `witnessMode12Params`. -/
theorem witnessMode12Params_def {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ) :
    witnessMode12Params hρ = witnessMode12ParamsOfGeOne (alpha12 ρ) (one_le_alpha12 hρ) := by
  unfold witnessMode12Params; rfl

/-- `witnessMode12ParamsOfGeOne α hα` satisfies `IsMode12EventOrderParams P α` for every
$\alpha \ge 1$. -/
theorem isMode12EventOrderParams_witnessMode12ParamsOfGeOne (α : ℝ) (hα : 1 ≤ α) :
    IsMode12EventOrderParams (witnessMode12ParamsOfGeOne α hα) α :=
  (mkWitness12 hα).2

/-- `witnessMode12Params hρ` satisfies `IsMode12EventOrderParams` for any `IsPositiveFeedback ρ`. -/
theorem isMode12EventOrderParams_witnessMode12Params {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ) :
    IsMode12EventOrderParams (witnessMode12Params hρ) (alpha12 ρ) := by
  rw [witnessMode12Params_def]
  exact isMode12EventOrderParams_witnessMode12ParamsOfGeOne (alpha12 ρ) (one_le_alpha12 hρ)

/-- Existence of admissible parameters for any positive feedback function (`Lemma 3.2`). -/
theorem exists_mode12EventOrderParams {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ) :
    ∃ P : RegionParams, IsMode12EventOrderParams P (alpha12 ρ) :=
  ⟨witnessMode12Params hρ, isMode12EventOrderParams_witnessMode12Params hρ⟩

/-- Existence of a nonempty open set in `{s₁, s₂, r₁, r₂}` parameter space realizing the mode
$1:2$ event order $\mathbf{r_1 s_1 r_2 s_2 1}$ for any positive feedback (`Lemma 3.2`). -/
theorem exists_open_mode12EventOrderParams {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ) :
    ∃ P₀ : RegionParams, ∃ ε > 0, ∀ P : RegionParams,
      |P.s₁ - P₀.s₁| < ε → |P.s₂ - P₀.s₂| < ε →
      |P.r₁ - P₀.r₁| < ε → |P.r₂ - P₀.r₂| < ε →
        IsMode12EventOrderParams P (alpha12 ρ) := by
  let P₀ := witnessMode12Params hρ
  let α := alpha12 ρ
  have hα : 1 ≤ α := one_le_alpha12 hρ
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have h1α_pos : 0 < 1 + α := by linarith
  have hp₀ := isMode12EventOrderParams_witnessMode12Params hρ
  let g₀ := gFormula12 P₀ α
  let t₃₀ := (P₀.r₂ - P₀.s₁ - g₀) / α + P₀.s₁
  let ε : ℝ := min (min (g₀ - P₀.s₂) (P₀.r₁ - g₀))
    (min (P₀.s₁ - (P₀.r₁ - g₀)) (min (t₃₀ - P₀.s₁) (P₀.s₂ - t₃₀))) / 7
  have hε_pos : 0 < ε := div_pos (lt_min (lt_min (sub_pos.mpr hp₀.s₂_lt_g)
    (sub_pos.mpr hp₀.g_lt_r₁)) (lt_min (sub_pos.mpr hp₀.t₁_lt_s₁)
    (lt_min (sub_pos.mpr hp₀.s₁_lt_t₃) (sub_pos.mpr hp₀.t₃_lt_s₂)))) (by norm_num)
  have hε_le : 7 * ε ≤ g₀ - P₀.s₂ ∧ 7 * ε ≤ P₀.r₁ - g₀ ∧ 7 * ε ≤ P₀.s₁ - (P₀.r₁ - g₀) ∧
      7 * ε ≤ t₃₀ - P₀.s₁ ∧ 7 * ε ≤ P₀.s₂ - t₃₀ := by
    have h7 : 7 * ε = min (min (g₀ - P₀.s₂) (P₀.r₁ - g₀))
        (min (P₀.s₁ - (P₀.r₁ - g₀)) (min (t₃₀ - P₀.s₁) (P₀.s₂ - t₃₀))) := by dsimp [ε]; ring
    rw [h7]; exact ⟨min_le_left _ _ |>.trans (min_le_left _ _),
      min_le_left _ _ |>.trans (min_le_right _ _),
      min_le_right _ _ |>.trans (min_le_left _ _),
      min_le_right _ _ |>.trans (min_le_right _ _ |>.trans (min_le_left _ _)),
      min_le_right _ _ |>.trans (min_le_right _ _ |>.trans (min_le_right _ _))⟩
  refine ⟨P₀, ε, hε_pos, fun P hs₁ hs₂ hr₁ hr₂ ↦ ?_⟩
  let g := gFormula12 P α
  let t₃ := (P.r₂ - P.s₁ - g) / α + P.s₁
  have hg_diff : |g - g₀| < 2 * ε := by
    have hid : g - g₀ = ((1 - α) / (1 + α)) * ((P.r₂ - P₀.r₂) - (P.s₁ - P₀.s₁)) := by
      dsimp [g, g₀]; rw [gFormula12_def, gFormula12_def]; field_simp; ring
    have hcoef : |(1 - α) / (1 + α)| ≤ 1 := by
      rw [abs_div, abs_of_pos h1α_pos, div_le_one h1α_pos, abs_le]; constructor <;> linarith
    rw [hid, abs_mul]
    calc |(1 - α) / (1 + α)| * |(P.r₂ - P₀.r₂) - (P.s₁ - P₀.s₁)|
        ≤ 1 * |(P.r₂ - P₀.r₂) - (P.s₁ - P₀.s₁)| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
      _ ≤ |P.r₂ - P₀.r₂| + |P.s₁ - P₀.s₁| := by rw [one_mul]; exact abs_sub _ _
      _ < 2 * ε := by linarith
  have ht₃_diff : |t₃ - t₃₀| < 5 * ε := by
    have hid : t₃ - t₃₀ =
        ((P.r₂ - P₀.r₂) - (P.s₁ - P₀.s₁) - (g - g₀)) / α + (P.s₁ - P₀.s₁) := by
      dsimp [t₃, t₃₀]; ring
    have hnum : |(P.r₂ - P₀.r₂) - (P.s₁ - P₀.s₁) - (g - g₀)| < 4 * ε := by
      have h1 := abs_sub ((P.r₂ - P₀.r₂) - (P.s₁ - P₀.s₁)) (g - g₀)
      have h2 := abs_sub (P.r₂ - P₀.r₂) (P.s₁ - P₀.s₁)
      linarith
    have hdiv : |((P.r₂ - P₀.r₂) - (P.s₁ - P₀.s₁) - (g - g₀)) / α| < 4 * ε := by
      rw [abs_div, abs_of_pos hα_pos]; exact (div_le_self (abs_nonneg _) hα).trans_lt hnum
    rw [hid]
    have h3 := abs_add_le (((P.r₂ - P₀.r₂) - (P.s₁ - P₀.s₁) - (g - g₀)) / α) (P.s₁ - P₀.s₁)
    linarith
  have hs₁' := abs_lt.mp hs₁; have hs₂' := abs_lt.mp hs₂
  have hr₁' := abs_lt.mp hr₁; have hg' := abs_lt.mp hg_diff; have ht₃' := abs_lt.mp ht₃_diff
  rw [isMode12EventOrderParams_iff]
  refine ⟨by linarith [hε_le.1], by linarith [hε_le.2.1], by linarith [hε_le.2.1],
    by linarith [hε_le.2.2.1], by linarith [hε_le.2.2.2.1], by linarith [hε_le.2.2.2.2]⟩

/-! ### Perturbed Event Times, Trajectories, and Neighborhood Radius -/

/-- Perturbed time $t_1 = s_1 - d_0$ at which $D_0$ enters $S$. -/
noncomputable def pertTime₁ (P : RegionParams) (x : Fin 2 → ℝ) : ℝ := P.s₁ - x 0

/-- Perturbed time $t_2 = (r_2 - s_1 + d_0 - g)/\alpha + s_1 - d_0$ at which $M$ exits $R$. -/
noncomputable def pertTime₂ (P : RegionParams) (α g : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (P.r₂ - P.s₁ + x 0 - g) / α + P.s₁ - x 0

/-- Perturbed time $t_3 = (r_2 - s_1 + d_0 - d_1)/\alpha + s_1 - d_0$ at which $D_1$ exits $R$. -/
noncomputable def pertTime₃ (P : RegionParams) (α : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (P.r₂ - P.s₁ + x 0 - x 1) / α + P.s₁ - x 0

/-- Perturbed fixed-model return time $t_{\mathbf{f}}^*$ where $M$ reaches $1$. -/
noncomputable def pertTime₄ (P : RegionParams) (α g : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  1 - P.r₂ + (P.r₂ - P.s₁ + x 0 - g) / α + P.s₁ - x 0

/-- Perturbed switching-model return time $t_{\mathbf{s}}^*$ where $D_1$ reaches $1$. -/
noncomputable def pertTime₅ (P : RegionParams) (α : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  1 - P.r₂ + (P.r₂ - P.s₁ + x 0 - x 1) / α + P.s₁ - x 0

theorem pertTime₁_def (P : RegionParams) (x : Fin 2 → ℝ) :
    pertTime₁ P x = P.s₁ - x 0 := by unfold pertTime₁; rfl
theorem pertTime₂_def (P : RegionParams) (α g : ℝ) (x : Fin 2 → ℝ) :
    pertTime₂ P α g x = (P.r₂ - P.s₁ + x 0 - g) / α + P.s₁ - x 0 := by unfold pertTime₂; rfl
theorem pertTime₃_def (P : RegionParams) (α : ℝ) (x : Fin 2 → ℝ) :
    pertTime₃ P α x = (P.r₂ - P.s₁ + x 0 - x 1) / α + P.s₁ - x 0 := by unfold pertTime₃; rfl
theorem pertTime₄_def (P : RegionParams) (α g : ℝ) (x : Fin 2 → ℝ) :
    pertTime₄ P α g x = 1 - P.r₂ + (P.r₂ - P.s₁ + x 0 - g) / α + P.s₁ - x 0 := by
  unfold pertTime₄; rfl
theorem pertTime₅_def (P : RegionParams) (α : ℝ) (x : Fin 2 → ℝ) :
    pertTime₅ P α x = 1 - P.r₂ + (P.r₂ - P.s₁ + x 0 - x 1) / α + P.s₁ - x 0 := by
  unfold pertTime₅; rfl

@[simp] theorem pertTime₁_pcs (P : RegionParams) (g : ℝ) :
    pertTime₁ P (pairVec 0 g) = pcsTime₂ P := by simp [pertTime₁_def]
@[simp] theorem pertTime₂_pcs (P : RegionParams) (α g : ℝ) :
    pertTime₂ P α g (pairVec 0 g) = pcsTime₃ P α g := by simp [pertTime₂_def]
@[simp] theorem pertTime₃_pcs (P : RegionParams) (α g : ℝ) :
    pertTime₃ P α (pairVec 0 g) = pcsTime₃ P α g := by simp [pertTime₃_def]
@[simp] theorem pertTime₄_pcs (P : RegionParams) (α g : ℝ) :
    pertTime₄ P α g (pairVec 0 g) = pcsTimeStar P α g := by simp [pertTime₄_def]; ring
@[simp] theorem pertTime₅_pcs (P : RegionParams) (α g : ℝ) :
    pertTime₅ P α (pairVec 0 g) = pcsTimeStar P α g := by simp [pertTime₅_def]; ring

/-- Lifted perturbed cluster coordinates before wrapping across $1 \sim 0$, starting from
$(d_0, d_1, g)$ with `d₀ = x 0`, `d₁ = x 1`. -/
noncomputable def pertLiftTraj12 (P : RegionParams) (α g : ℝ) (x : Fin 2 → ℝ) (t : ℝ) :
    ClusterState 1 2 where
  daughter i :=
    if i = 0 then x 0 + t
    else if t ≤ pertTime₁ P x then x 1 + t
    else if t ≤ pertTime₃ P α x then α * (t - P.s₁ + x 0) + P.s₁ - x 0 + x 1
    else t - (P.r₂ - P.s₁ + x 0 - x 1) / α - P.s₁ + x 0 + P.r₂
  mother _ :=
    if t ≤ pertTime₁ P x then g + t
    else if t ≤ pertTime₂ P α g x then α * (t - P.s₁ + x 0) + P.s₁ - x 0 + g
    else t - (P.r₂ - P.s₁ + x 0 - g) / α - P.s₁ + x 0 + P.r₂

/-- Definitional unfolding of `pertLiftTraj12`. -/
theorem pertLiftTraj12_def (P : RegionParams) (α g : ℝ) (x : Fin 2 → ℝ) (t : ℝ) :
    pertLiftTraj12 P α g x t =
      { daughter := fun i ↦
          if i = 0 then x 0 + t
          else if t ≤ pertTime₁ P x then x 1 + t
          else if t ≤ pertTime₃ P α x then α * (t - P.s₁ + x 0) + P.s₁ - x 0 + x 1
          else t - (P.r₂ - P.s₁ + x 0 - x 1) / α - P.s₁ + x 0 + P.r₂
        mother := fun _ ↦
          if t ≤ pertTime₁ P x then g + t
          else if t ≤ pertTime₂ P α g x then α * (t - P.s₁ + x 0) + P.s₁ - x 0 + g
          else t - (P.r₂ - P.s₁ + x 0 - g) / α - P.s₁ + x 0 + P.r₂ } := by
  unfold pertLiftTraj12; rfl

/-- Perturbed trajectory in $[0, 1)$ under $\mathbf{C_f}$ up to
$t_{\mathbf{f}}^* = \mathrm{pertTime}_4$ (wrapping $D_0$ around $1 \sim 0$ and resetting $D_1$
strictly after $t_5$ so `(pertFixedTraj12 ... (pertTime₅ ...)).daughter 1 = 1`). -/
noncomputable def pertFixedTraj12 (P : RegionParams) (α g : ℝ) (x : Fin 2 → ℝ) (t : ℝ) :
    ClusterState 1 2 where
  daughter i :=
    if i = 0 then toIcoMod zero_lt_one 0 (x 0 + t)
    else
      if t ≤ pertTime₅ P α x then (pertLiftTraj12 P α g x t).daughter 1
      else (pertLiftTraj12 P α g x t).daughter 1 - 1
  mother _ := (pertLiftTraj12 P α g x t).mother 0

/-- Definitional unfolding of `pertFixedTraj12`. -/
theorem pertFixedTraj12_def (P : RegionParams) (α g : ℝ) (x : Fin 2 → ℝ) (t : ℝ) :
    pertFixedTraj12 P α g x t =
      { daughter := fun i ↦
          if i = 0 then toIcoMod zero_lt_one 0 (x 0 + t)
          else
            if t ≤ pertTime₅ P α x then (pertLiftTraj12 P α g x t).daughter 1
            else (pertLiftTraj12 P α g x t).daughter 1 - 1
        mother := fun _ ↦ (pertLiftTraj12 P α g x t).mother 0 } := by
  unfold pertFixedTraj12; rfl

/-- Perturbed trajectory in $[0, 1)$ under $\mathbf{C_s}$ up to
$t_{\mathbf{s}}^* = \mathrm{pertTime}_5$ (wrapping $D_0$ around $1 \sim 0$ and resetting $M$
strictly after $t_4$ so `(pertSwitchingTraj12 ... (pertTime₄ ...)).mother 0 = 1`). -/
noncomputable def pertSwitchingTraj12 (P : RegionParams) (α g : ℝ) (x : Fin 2 → ℝ) (t : ℝ) :
    ClusterState 1 2 where
  daughter i :=
    if i = 0 then toIcoMod zero_lt_one 0 (x 0 + t)
    else (pertLiftTraj12 P α g x t).daughter 1
  mother _ :=
    if t ≤ pertTime₄ P α g x then (pertLiftTraj12 P α g x t).mother 0
    else (pertLiftTraj12 P α g x t).mother 0 - 1

/-- Definitional unfolding of `pertSwitchingTraj12`. -/
theorem pertSwitchingTraj12_def (P : RegionParams) (α g : ℝ) (x : Fin 2 → ℝ) (t : ℝ) :
    pertSwitchingTraj12 P α g x t =
      { daughter := fun i ↦
          if i = 0 then toIcoMod zero_lt_one 0 (x 0 + t)
          else (pertLiftTraj12 P α g x t).daughter 1
        mother := fun _ ↦
          if t ≤ pertTime₄ P α g x then (pertLiftTraj12 P α g x t).mother 0
          else (pertLiftTraj12 P α g x t).mother 0 - 1 } := by
  unfold pertSwitchingTraj12; rfl

/-- Positive radius for the neighborhood of $(0, g)$ on $\{M = g\}$ on which all perturbed events
occur in the required order regardless of the sign of $d_1 - g$. -/
noncomputable def pertRadius12 (P : RegionParams) (α : ℝ) : ℝ :=
  let g := gFormula12 P α
  let t₃ := pcsTime₃ P α g
  min (min (1 - P.r₂) P.s₁)
    (min (min ((P.s₁ - (P.r₁ - g)) / 2) ((P.r₂ - P.s₁ - g) / 2))
      (min ((P.s₂ - t₃) / 3) (min ((g - P.s₂) / 3) ((P.r₁ - g) / 2))))

/-- Definitional unfolding of `pertRadius12`. -/
theorem pertRadius12_def (P : RegionParams) (α : ℝ) :
    pertRadius12 P α =
      (let g := gFormula12 P α
      let t₃ := pcsTime₃ P α g
      min (min (1 - P.r₂) P.s₁)
        (min (min ((P.s₁ - (P.r₁ - g)) / 2) ((P.r₂ - P.s₁ - g) / 2))
          (min ((P.s₂ - t₃) / 3) (min ((g - P.s₂) / 3) ((P.r₁ - g) / 2))))) := by
  unfold pertRadius12; rfl

theorem pertRadius12_pos (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) : 0 < pertRadius12 P α := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have hr₂g : 0 < P.r₂ - P.s₁ - gFormula12 P α :=
    (div_pos_iff_of_pos_right hα_pos).mp (by linarith [hp.s₁_lt_t₃])
  rw [pertRadius12_def]
  refine lt_min (lt_min (sub_pos.mpr P.r₂_lt_one) P.s₁_pos)
    (lt_min (lt_min (div_pos (sub_pos.mpr hp.t₁_lt_s₁) (by norm_num)) (div_pos hr₂g (by norm_num)))
      (lt_min (div_pos (sub_pos.mpr (by rw [pcsTime₃_def]; exact hp.t₃_lt_s₂)) (by norm_num))
        (lt_min (div_pos (sub_pos.mpr hp.s₂_lt_g) (by norm_num))
          (div_pos (sub_pos.mpr hp.g_lt_r₁) (by norm_num)))))

private lemma pertRadius12_bounds (P : RegionParams) (α : ℝ) :
    let g := gFormula12 P α; let δ := pertRadius12 P α
    δ ≤ 1 - P.r₂ ∧ δ ≤ P.s₁ ∧ δ ≤ (P.s₁ - (P.r₁ - g)) / 2 ∧ δ ≤ (P.r₂ - P.s₁ - g) / 2 ∧
    δ ≤ (P.s₂ - pcsTime₃ P α g) / 3 ∧ δ ≤ (g - P.s₂) / 3 ∧ δ ≤ (P.r₁ - g) / 2 := by
  intro g δ; have h : δ ≤ pertRadius12 P α := le_rfl; rw [pertRadius12_def] at h
  simp only [le_min_iff] at h; exact ⟨h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem pertRadius12_lt_half (P : RegionParams) {α : ℝ} (hp : IsMode12EventOrderParams P α) :
    pertRadius12 P α < 1 / 2 := by
  have hle := (pertRadius12_bounds P α).2.2.2.2.2.2
  linarith [P.r₁_lt_one, P.s₂_pos, hp.s₂_lt_g]

private lemma pertLiftTraj12_daughter_one_apply (P : RegionParams) (α g : ℝ) (x : Fin 2 → ℝ)
    (s : ℝ) :
    (pertLiftTraj12 P α g x s).daughter 1 =
      if s ≤ pertTime₁ P x then x 1 + s
      else if s ≤ pertTime₃ P α x then α * (s - P.s₁ + x 0) + P.s₁ - x 0 + x 1
      else s - (P.r₂ - P.s₁ + x 0 - x 1) / α - P.s₁ + x 0 + P.r₂ := by
  simp [pertLiftTraj12_def]

private lemma pertLiftTraj12_mother_apply (P : RegionParams) (α g : ℝ) (x : Fin 2 → ℝ) (s : ℝ) :
    (pertLiftTraj12 P α g x s).mother 0 =
      if s ≤ pertTime₁ P x then g + s
      else if s ≤ pertTime₂ P α g x then α * (s - P.s₁ + x 0) + P.s₁ - x 0 + g
      else s - (P.r₂ - P.s₁ + x 0 - g) / α - P.s₁ + x 0 + P.r₂ := by
  simp [pertLiftTraj12_def]

private lemma pertLiftTraj12_daughter_one_eq (P : RegionParams) (α g : ℝ) (x : Fin 2 → ℝ) :
    (fun s ↦ (pertLiftTraj12 P α g x s).daughter 1) = fun s ↦
      if s ≤ pertTime₁ P x then x 1 + s
      else if s ≤ pertTime₃ P α x then α * (s - P.s₁ + x 0) + P.s₁ - x 0 + x 1
      else s - (P.r₂ - P.s₁ + x 0 - x 1) / α - P.s₁ + x 0 + P.r₂ :=
  funext (pertLiftTraj12_daughter_one_apply P α g x)

private lemma pertLiftTraj12_mother_eq (P : RegionParams) (α g : ℝ) (x : Fin 2 → ℝ) :
    (fun s ↦ (pertLiftTraj12 P α g x s).mother 0) = fun s ↦
      if s ≤ pertTime₁ P x then g + s
      else if s ≤ pertTime₂ P α g x then α * (s - P.s₁ + x 0) + P.s₁ - x 0 + g
      else s - (P.r₂ - P.s₁ + x 0 - g) / α - P.s₁ + x 0 + P.r₂ :=
  funext (pertLiftTraj12_mother_apply P α g x)

private lemma pert_bounds (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) {x : Fin 2 → ℝ}
    (hx₀ : |x 0| < pertRadius12 P α) (hx₁ : |x 1 - gFormula12 P α| < pertRadius12 P α) :
    let g := gFormula12 P α
    0 < pertTime₁ P x ∧ pertTime₁ P x < pertTime₂ P α g x ∧ pertTime₁ P x < pertTime₃ P α x ∧
    pertTime₂ P α g x < P.s₂ - x 0 ∧ pertTime₃ P α x < P.s₂ - x 0 ∧
    P.s₂ - x 0 < pertTime₄ P α g x ∧ P.s₂ - x 0 < pertTime₅ P α x ∧
    0 < P.r₁ - g ∧ 0 < P.r₁ - x 1 ∧
    P.r₁ - g < pertTime₁ P x ∧ P.r₁ - x 1 < pertTime₁ P x ∧
    x 0 + pertTime₄ P α g x < P.r₁ ∧ x 0 + pertTime₅ P α x < P.r₁ ∧
    P.r₂ < 1 + x 0 ∧ |x 1 - g| / α < P.s₁ ∧ |x 1 - g| / α < 1 - P.r₂ ∧
    P.s₂ < x 1 := by
  intro g; set δ := pertRadius12 P α
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  obtain ⟨hδ₁, hδ₂, hδ₃, hδ₄, hδ₅, hδ₆, hδ₇⟩ := pertRadius12_bounds P α
  obtain ⟨hx₀_lo, hx₀_hi⟩ := abs_lt.mp hx₀; obtain ⟨hx₁_lo, hx₁_hi⟩ := abs_lt.mp hx₁
  have hdiv₀ : |x 0 / α| < δ := by
    rw [abs_div, abs_of_pos hα_pos]; exact (div_le_self (abs_nonneg _) hα).trans_lt hx₀
  have hdiv₁ : |(x 1 - g) / α| < δ := by
    rw [abs_div, abs_of_pos hα_pos]; exact (div_le_self (abs_nonneg _) hα).trans_lt hx₁
  have ha₀ := abs_lt.mp hdiv₀; have ha₁ := abs_lt.mp hdiv₁
  have hret_g : 1 - P.r₂ + pcsTime₃ P α g = g := by
    have hstar := pcsTimeStar_eq_gFormula12 P hα_pos.ne' (by linarith)
    rw [pcsTimeStar_def] at hstar; rw [pcsTime₃_def]; linarith
  have ht₂_eq : pertTime₂ P α g x = pcsTime₃ P α g + x 0 / α - x 0 := by
    rw [pertTime₂_def, pcsTime₃_def]; ring
  have ht₃_eq : pertTime₃ P α x = pcsTime₃ P α g + x 0 / α - (x 1 - g) / α - x 0 := by
    rw [pertTime₃_def, pcsTime₃_def]; ring
  have ht₄_eq : pertTime₄ P α g x = g + x 0 / α - x 0 := by
    rw [pertTime₄_def]
    have h1 : 1 - P.r₂ + (P.r₂ - P.s₁ + x 0 - g) / α + P.s₁ - x 0 =
        (1 - P.r₂ + pcsTime₃ P α g) + x 0 / α - x 0 := by rw [pcsTime₃_def]; ring
    rw [h1, hret_g]
  have ht₅_eq : pertTime₅ P α x = g + x 0 / α - (x 1 - g) / α - x 0 := by
    rw [pertTime₅_def]
    have h1 : 1 - P.r₂ + (P.r₂ - P.s₁ + x 0 - x 1) / α + P.s₁ - x 0 =
        (1 - P.r₂ + pcsTime₃ P α g) + x 0 / α - (x 1 - g) / α - x 0 := by rw [pcsTime₃_def]; ring
    rw [h1, hret_g]
  have ht₃_lt_s₂ : pcsTime₃ P α g < P.s₂ := by rw [pcsTime₃_def]; exact hp.t₃_lt_s₂
  refine ⟨by rw [pertTime₁_def]; linarith,
    by rw [pertTime₁_def, pertTime₂_def]
       linarith [div_pos (by linarith : 0 < P.r₂ - P.s₁ + x 0 - g) hα_pos],
    by rw [pertTime₁_def, pertTime₃_def]
       linarith [div_pos (by linarith : 0 < P.r₂ - P.s₁ + x 0 - x 1) hα_pos],
    by rw [ht₂_eq]; linarith, by rw [ht₃_eq]; linarith,
    by rw [ht₄_eq]; linarith [hp.s₂_lt_g], by rw [ht₅_eq]; linarith [hp.s₂_lt_g],
    sub_pos.mpr hp.g_lt_r₁, by linarith,
    by rw [pertTime₁_def]; linarith [hp.t₁_lt_s₁], by rw [pertTime₁_def]; linarith [hp.t₁_lt_s₁],
    by rw [ht₄_eq]; linarith [hp.g_lt_r₁], by rw [ht₅_eq]; linarith [hp.g_lt_r₁],
    by linarith [P.r₂_lt_one], (div_le_self (abs_nonneg _) hα).trans_lt (hx₁.trans_le hδ₂),
    (div_le_self (abs_nonneg _) hα).trans_lt (hx₁.trans_le hδ₁), by linarith [hp.s₂_lt_g]⟩

private lemma toIcoMod_add_eq_self {y : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y < 1) :
    toIcoMod zero_lt_one 0 y = y := by
  rw [toIcoMod_eq_iff]; exact ⟨⟨hy₀, by simpa using hy₁⟩, 0, by simp⟩

private lemma toIcoMod_add_eq_one_add {y : ℝ} (hy₀ : -1 ≤ y) (hy₁ : y < 0) :
    toIcoMod zero_lt_one 0 y = 1 + y := by
  rw [toIcoMod_eq_iff]; exact ⟨⟨by linarith, by simpa using hy₁⟩, -1, by simp⟩

private lemma daughter_zero_wrap_props (P : RegionParams) (x : Fin 2 → ℝ) {t : ℝ}
    (ht_pos : 0 < t) (hr₂_x₀ : P.r₂ < 1 + x 0) (hx₀t_r₁ : x 0 + t < P.r₁) (hne₀ : t ≠ -x 0) :
    HasDerivAt (fun s ↦ toIcoMod zero_lt_one 0 (x 0 + s)) 1 t ∧
    toIcoMod zero_lt_one 0 (x 0 + t) ∉ P.responsiveRegion ∧
    (toIcoMod zero_lt_one 0 (x 0 + t) ∈ P.signalingRegion ↔
      pertTime₁ P x ≤ t ∧ t ≤ P.s₂ - x 0) := by
  have hx₀t_gt : -1 < x 0 + t := by linarith [P.r₂_pos]
  have hx₀t_lt : x 0 + t < 1 := hx₀t_r₁.trans P.r₁_lt_one
  have hne : x 0 + t ≠ 0 := fun h ↦ hne₀ (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev : (fun s ↦ toIcoMod zero_lt_one 0 (x 0 + s)) =ᶠ[𝓝 t] fun s ↦ 1 + (x 0 + s) := by
        filter_upwards [Ioo_mem_nhds (by linarith : -1 - x 0 < t) (by linarith : t < -x 0)] with
          s hs
        exact toIcoMod_add_eq_one_add (by linarith [hs.1]) (by linarith [hs.2])
      exact (((hasDerivAt_id t).const_add (x 0)).const_add 1).congr_of_eventuallyEq hev
    · have hev : (fun s ↦ toIcoMod zero_lt_one 0 (x 0 + s)) =ᶠ[𝓝 t] fun s ↦ x 0 + s := by
        filter_upwards [Ioo_mem_nhds (by linarith : -x 0 < t) (by linarith : t < 1 - x 0)] with s hs
        exact toIcoMod_add_eq_self (by linarith [hs.1]) (by linarith [hs.2])
      exact ((hasDerivAt_id t).const_add (x 0)).congr_of_eventuallyEq hev
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [toIcoMod_add_eq_one_add (by linarith) hlt, P.mem_responsiveRegion_iff, not_and_or]
      exact Or.inr (not_le.mpr (by linarith))
    · rw [toIcoMod_add_eq_self hgt.le hx₀t_lt, P.mem_responsiveRegion_iff, not_and_or]
      exact Or.inl (not_le.mpr hx₀t_r₁)
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [toIcoMod_add_eq_one_add (by linarith) hlt, P.mem_signalingRegion_iff, pertTime₁_def]
      exact ⟨fun ⟨_, hle⟩ ↦ absurd (by linarith [P.s₂_lt_r₂]) (not_false), fun ⟨hle, _⟩ ↦ by
        exfalso; linarith [P.s₁_pos]⟩
    · rw [toIcoMod_add_eq_self hgt.le hx₀t_lt, P.mem_signalingRegion_iff, pertTime₁_def]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-! ### Perturbed Cluster ODE Verification -/

private lemma pertLiftTraj12_coord_deriv_and_loc (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (x : Fin 2 → ℝ) {c tCross t : ℝ} (ht_pos : 0 < t)
    (htCross_eq : tCross = (P.r₂ - P.s₁ + x 0 - c) / α + P.s₁ - x 0)
    (hc_s₂ : P.s₂ < c) (ht₁_lt : pertTime₁ P x < tCross) (hrc_lt : P.r₁ - c < pertTime₁ P x) :
    let L : ℝ → ℝ := fun s ↦
      if s ≤ pertTime₁ P x then c + s
      else if s ≤ tCross then α * (s - P.s₁ + x 0) + P.s₁ - x 0 + c
      else s - (P.r₂ - P.s₁ + x 0 - c) / α - P.s₁ + x 0 + P.r₂
    (t < pertTime₁ P x → HasDerivAt L 1 t ∧ L t ∉ P.signalingRegion) ∧
    (pertTime₁ P x < t → t < tCross → HasDerivAt L α t ∧ L t ∈ P.responsiveRegion) ∧
    (tCross < t → HasDerivAt L 1 t ∧ L t ∉ P.responsiveRegion ∧ L t ∉ P.signalingRegion) := by
  intro L
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  refine ⟨fun h1 ↦ ?_, fun h1 hc ↦ ?_, fun hc ↦ ?_⟩
  · have hev : L =ᶠ[𝓝 t] fun s ↦ c + s := by
      filter_upwards [Iio_mem_nhds h1] with s hs; simp [L, hs.le]
    refine ⟨((hasDerivAt_id t).const_add c).congr_of_eventuallyEq hev, ?_⟩
    rw [show L t = c + t by simp [L, h1.le], P.mem_signalingRegion_iff, not_and_or]
    exact Or.inr (not_le.mpr (by linarith))
  · have hev : L =ᶠ[𝓝 t] fun s ↦ α * (s - P.s₁ + x 0) + P.s₁ - x 0 + c := by
      filter_upwards [Ioo_mem_nhds h1 hc] with s hs; simp [L, not_le.mpr hs.1, hs.2.le]
    have hd : HasDerivAt L α t := HasDerivAt.congr_of_eventuallyEq (by
      simpa using (((((hasDerivAt_id t).sub_const P.s₁).add_const (x 0)).const_mul α).add_const
        P.s₁).sub_const (x 0) |>.add_const c) hev
    refine ⟨hd, ?_⟩
    rw [show L t = α * (t - P.s₁ + x 0) + P.s₁ - x 0 + c by simp [L, not_le.mpr h1, hc.le],
      P.mem_responsiveRegion_iff]
    have hpos : 0 ≤ α * (t - P.s₁ + x 0) :=
      mul_nonneg hα_pos.le (by rw [pertTime₁_def] at h1; linarith)
    have hle : α * (t - P.s₁ + x 0) ≤ α * (tCross - P.s₁ + x 0) :=
      mul_le_mul_of_nonneg_left (by linarith) hα_pos.le
    have hcalc : α * (tCross - P.s₁ + x 0) + P.s₁ - x 0 + c = P.r₂ := by
      rw [htCross_eq]; field_simp; ring
    rw [pertTime₁_def] at h1 hrc_lt
    exact ⟨by linarith, by linarith⟩
  · have h1 : pertTime₁ P x < t := ht₁_lt.trans hc
    have hev : L =ᶠ[𝓝 t] fun s ↦ s - (P.r₂ - P.s₁ + x 0 - c) / α - P.s₁ + x 0 + P.r₂ := by
      filter_upwards [Ioi_mem_nhds hc] with s hs
      simp [L, not_le.mpr (ht₁_lt.trans hs), not_le.mpr hs]
    have hd : HasDerivAt L 1 t := HasDerivAt.congr_of_eventuallyEq (by
      simpa using ((((hasDerivAt_id t).sub_const
        ((P.r₂ - P.s₁ + x 0 - c) / α)).sub_const P.s₁).add_const (x 0)).add_const P.r₂) hev
    have heq : L t = t - (P.r₂ - P.s₁ + x 0 - c) / α - P.s₁ + x 0 + P.r₂ := by
      simp [L, not_le.mpr h1, not_le.mpr hc]
    have hgt : P.r₂ < L t := by rw [heq]; rw [htCross_eq] at hc; linarith
    exact ⟨hd, by rw [P.mem_responsiveRegion_iff, not_and_or]; exact Or.inr (not_le.mpr hgt),
      by rw [P.mem_signalingRegion_iff, not_and_or]
         exact Or.inr (not_le.mpr (P.s₂_lt_r₂.trans hgt))⟩

private lemma pertTraj12_ode_assemble (P : RegionParams) {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ)
    (X : ℝ → ClusterState 1 2) (x : Fin 2 → ℝ) {g t : ℝ}
    (ht₂s₂ : pertTime₂ P (alpha12 ρ) g x < P.s₂ - x 0)
    (ht₃s₂ : pertTime₃ P (alpha12 ρ) x < P.s₂ - x 0)
    (hne₁ : t ≠ pertTime₁ P x) (hne₂ : t ≠ pertTime₂ P (alpha12 ρ) g x)
    (hne₃ : t ≠ pertTime₃ P (alpha12 ρ) x)
    (hD₀_deriv : HasDerivAt (fun s ↦ (X s).daughter 0) 1 t)
    (hv₀ : clusterPointVelocity P ρ (X t) ((X t).daughter 0) = 1)
    (hD₀_S_iff : (X t).daughter 0 ∈ P.signalingRegion ↔ pertTime₁ P x ≤ t ∧ t ≤ P.s₂ - x 0)
    (hD₁ : (t < pertTime₁ P x → HasDerivAt (fun s ↦ (X s).daughter 1) 1 t ∧
        (X t).daughter 1 ∉ P.signalingRegion) ∧
      (pertTime₁ P x < t → t < pertTime₃ P (alpha12 ρ) x →
        HasDerivAt (fun s ↦ (X s).daughter 1) (alpha12 ρ) t ∧
        (X t).daughter 1 ∈ P.responsiveRegion) ∧
      (pertTime₃ P (alpha12 ρ) x < t → HasDerivAt (fun s ↦ (X s).daughter 1) 1 t ∧
        (X t).daughter 1 ∉ P.responsiveRegion ∧ (X t).daughter 1 ∉ P.signalingRegion))
    (hM : (t < pertTime₁ P x → HasDerivAt (fun s ↦ (X s).mother 0) 1 t ∧
        (X t).mother 0 ∉ P.signalingRegion) ∧
      (pertTime₁ P x < t → t < pertTime₂ P (alpha12 ρ) g x →
        HasDerivAt (fun s ↦ (X s).mother 0) (alpha12 ρ) t ∧ (X t).mother 0 ∈ P.responsiveRegion) ∧
      (pertTime₂ P (alpha12 ρ) g x < t → HasDerivAt (fun s ↦ (X s).mother 0) 1 t ∧
        (X t).mother 0 ∉ P.responsiveRegion ∧ (X t).mother 0 ∉ P.signalingRegion)) :
    HasDerivAt (fun s ↦ (X s).daughter 0) (clusterPointVelocity P ρ (X t) ((X t).daughter 0)) t ∧
    HasDerivAt (fun s ↦ (X s).daughter 1) (clusterPointVelocity P ρ (X t) ((X t).daughter 1)) t ∧
    HasDerivAt (fun s ↦ (X s).mother 0) (clusterPointVelocity P ρ (X t) ((X t).mother 0)) t := by
  let α := alpha12 ρ
  rcases lt_or_gt_of_ne hne₁ with hlt1 | hgt1
  · obtain ⟨hd₁, hd₁_nS⟩ := hD₁.1 hlt1; obtain ⟨hdM, hm_nS⟩ := hM.1 hlt1
    have hd₀_nS : (X t).daughter 0 ∉ P.signalingRegion := fun hm ↦ by linarith [(hD₀_S_iff.mp hm).1]
    have hI := clusterSignalingFraction_mode12_eq_zero hd₀_nS hd₁_nS hm_nS
    have hv₁ : clusterPointVelocity P ρ (X t) ((X t).daughter 1) = 1 := by
      classical
      rw [clusterPointVelocity_def, hI, hρ.map_zero, add_zero]; split_ifs <;> rfl
    have hvM : clusterPointVelocity P ρ (X t) ((X t).mother 0) = 1 := by
      classical
      rw [clusterPointVelocity_def, hI, hρ.map_zero, add_zero]; split_ifs <;> rfl
    rw [hv₀, hv₁, hvM]; exact ⟨hD₀_deriv, hd₁, hdM⟩
  · refine ⟨hv₀ ▸ hD₀_deriv, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hne₃ with hlt3 | hgt3
      · obtain ⟨hd₁, hd₁_R⟩ := hD₁.2.1 hgt1 hlt3
        have hm_nS : (X t).mother 0 ∉ P.signalingRegion := by
          rcases lt_or_gt_of_ne hne₂ with hlt2 | hgt2
          · exact P.notMem_signalingRegion_of_mem_responsiveRegion (hM.2.1 hgt1 hlt2).2
          · exact (hM.2.2 hgt2).2.2
        have hI := clusterSignalingFraction_mode12_eq_one_third
          (hD₀_S_iff.mpr ⟨hgt1.le, (hlt3.trans ht₃s₂).le⟩)
          (P.notMem_signalingRegion_of_mem_responsiveRegion hd₁_R) hm_nS
        rwa [clusterPointVelocity_of_mem_responsiveRegion P ρ _ hd₁_R, hI, ← alpha12_def]
      · obtain ⟨hd₁, hd₁_nR, _⟩ := hD₁.2.2 hgt3
        rwa [clusterPointVelocity_of_notMem_responsiveRegion P ρ (X t) hd₁_nR]
    · rcases lt_or_gt_of_ne hne₂ with hlt2 | hgt2
      · obtain ⟨hdM, hm_R⟩ := hM.2.1 hgt1 hlt2
        have hd₁_nS : (X t).daughter 1 ∉ P.signalingRegion := by
          rcases lt_or_gt_of_ne hne₃ with hlt3 | hgt3
          · exact P.notMem_signalingRegion_of_mem_responsiveRegion (hD₁.2.1 hgt1 hlt3).2
          · exact (hD₁.2.2 hgt3).2.2
        have hI := clusterSignalingFraction_mode12_eq_one_third
          (hD₀_S_iff.mpr ⟨hgt1.le, (hlt2.trans ht₂s₂).le⟩) hd₁_nS
          (P.notMem_signalingRegion_of_mem_responsiveRegion hm_R)
        rwa [clusterPointVelocity_of_mem_responsiveRegion P ρ _ hm_R, hI, ← alpha12_def]
      · obtain ⟨hdM, hm_nR, _⟩ := hM.2.2 hgt2
        rwa [clusterPointVelocity_of_notMem_responsiveRegion P ρ (X t) hm_nR]

private lemma pertTraj12_shifted_deriv_and_loc (P : RegionParams) {α t₁ tCross tReset t : ℝ}
    (L Y : ℝ → ℝ) (hneReset : t ≠ tReset) (ht₁_lt : t₁ < tCross) (htCross_lt : tCross < tReset)
    (hY_lt : ∀ s, s < tReset → Y s = L s) (hY_gt : ∀ s, tReset < s → Y s = L s - 1)
    (hY_gt_loc : tReset < t → Y t ∉ P.responsiveRegion ∧ Y t ∉ P.signalingRegion)
    (hL : (t < t₁ → HasDerivAt L 1 t ∧ L t ∉ P.signalingRegion) ∧
      (t₁ < t → t < tCross → HasDerivAt L α t ∧ L t ∈ P.responsiveRegion) ∧
      (tCross < t → HasDerivAt L 1 t ∧ L t ∉ P.responsiveRegion ∧ L t ∉ P.signalingRegion)) :
    (t < t₁ → HasDerivAt Y 1 t ∧ Y t ∉ P.signalingRegion) ∧
    (t₁ < t → t < tCross → HasDerivAt Y α t ∧ Y t ∈ P.responsiveRegion) ∧
    (tCross < t → HasDerivAt Y 1 t ∧ Y t ∉ P.responsiveRegion ∧ Y t ∉ P.signalingRegion) := by
  refine ⟨fun h1 ↦ ?_, fun h1 hC ↦ ?_, fun hC ↦ ?_⟩
  · have hR : t < tReset := h1.trans (ht₁_lt.trans htCross_lt)
    have hev : Y =ᶠ[𝓝 t] L := by filter_upwards [Iio_mem_nhds hR] with s hs; exact hY_lt s hs
    exact ⟨(hL.1 h1).1.congr_of_eventuallyEq hev, by rw [hY_lt t hR]; exact (hL.1 h1).2⟩
  · have hR : t < tReset := hC.trans htCross_lt
    have hev : Y =ᶠ[𝓝 t] L := by filter_upwards [Iio_mem_nhds hR] with s hs; exact hY_lt s hs
    exact ⟨(hL.2.1 h1 hC).1.congr_of_eventuallyEq hev, by rw [hY_lt t hR]; exact (hL.2.1 h1 hC).2⟩
  · rcases lt_or_gt_of_ne hneReset with hltR | hgtR
    · have hev : Y =ᶠ[𝓝 t] L := by
        filter_upwards [Iio_mem_nhds hltR] with s hs; exact hY_lt s hs
      obtain ⟨hd, hnR, hnS⟩ := hL.2.2 hC
      exact ⟨hd.congr_of_eventuallyEq hev, by rwa [hY_lt t hltR], by rwa [hY_lt t hltR]⟩
    · have hev : Y =ᶠ[𝓝 t] fun s ↦ L s - 1 := by
        filter_upwards [Ioi_mem_nhds hgtR] with s hs; exact hY_gt s hs
      exact ⟨((hL.2.2 hC).1.sub_const 1).congr_of_eventuallyEq hev,
        (hY_gt_loc hgtR).1, (hY_gt_loc hgtR).2⟩

/-- Verification that `pertFixedTraj12` solves the mode $1:2$ cluster ODE for $\mathbf{C_f}$ on
$[0, t_{\mathbf{f}}^*]$ away from the finite crossing and reset times, for all $x$ in the
`pertRadius12` box and all `IsPositiveFeedback ρ` ($\alpha \ge 1$). -/
theorem pertFixedTraj12_ode (P : RegionParams) {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ)
    (hp : IsMode12EventOrderParams P (alpha12 ρ)) {x : Fin 2 → ℝ}
    (hx₀ : |x 0| < pertRadius12 P (alpha12 ρ))
    (hx₁ : |x 1 - gFormula12 P (alpha12 ρ)| < pertRadius12 P (alpha12 ρ)) :
    ∀ t ∈ Set.Ioo 0 (pertTime₄ P (alpha12 ρ) (gFormula12 P (alpha12 ρ)) x),
      t ≠ -x 0 → t ≠ pertTime₁ P x → t ≠ pertTime₂ P (alpha12 ρ) (gFormula12 P (alpha12 ρ)) x →
      t ≠ pertTime₃ P (alpha12 ρ) x → t ≠ pertTime₅ P (alpha12 ρ) x →
        HasDerivAt
          (fun s ↦ (pertFixedTraj12 P (alpha12 ρ) (gFormula12 P (alpha12 ρ)) x s).daughter 0)
          (clusterPointVelocity P ρ
            (pertFixedTraj12 P (alpha12 ρ) (gFormula12 P (alpha12 ρ)) x t)
            ((pertFixedTraj12 P (alpha12 ρ) (gFormula12 P (alpha12 ρ)) x t).daughter 0)) t ∧
        HasDerivAt
          (fun s ↦ (pertFixedTraj12 P (alpha12 ρ) (gFormula12 P (alpha12 ρ)) x s).daughter 1)
          (clusterPointVelocity P ρ
            (pertFixedTraj12 P (alpha12 ρ) (gFormula12 P (alpha12 ρ)) x t)
            ((pertFixedTraj12 P (alpha12 ρ) (gFormula12 P (alpha12 ρ)) x t).daughter 1)) t ∧
        HasDerivAt (fun s ↦ (pertFixedTraj12 P (alpha12 ρ) (gFormula12 P (alpha12 ρ)) x s).mother 0)
          (clusterPointVelocity P ρ
            (pertFixedTraj12 P (alpha12 ρ) (gFormula12 P (alpha12 ρ)) x t)
            ((pertFixedTraj12 P (alpha12 ρ) (gFormula12 P (alpha12 ρ)) x t).mother 0)) t := by
  set α := alpha12 ρ; set g := gFormula12 P α; set X := pertFixedTraj12 P α g x
  intro t ht hne₀ hne₁ hne₂ hne₃ hne₅
  have hα_ge : 1 ≤ α := one_le_alpha12 hρ
  have hα_pos : 0 < α := zero_lt_one.trans_le hα_ge
  obtain ⟨_, ht₁₂, ht₁₃, ht₂s₂, ht₃s₂, _, _, _, _, hrg_t₁, hrx₁_t₁, hx₀t₄, _, hr₂_x₀,
    hdiff_s₁, _, hs₂_x₁⟩ := pert_bounds P hα_ge hp hx₀ hx₁
  obtain ⟨hD₀_wrap, hD₀_nR_wrap, hD₀_S_iff_wrap⟩ :=
    daughter_zero_wrap_props P x ht.1 hr₂_x₀ (by linarith [ht.2, hx₀t₄]) hne₀
  have hD₀_eq : ∀ s, (X s).daughter 0 = toIcoMod zero_lt_one 0 (x 0 + s) := fun s ↦ by
    simp [X, pertFixedTraj12_def]
  have hM_eq : (fun s ↦ (X s).mother 0) = fun s ↦ (pertLiftTraj12 P α g x s).mother 0 := by
    funext s; simp [X, pertFixedTraj12_def]
  have hM_deriv := hM_eq ▸ pertLiftTraj12_mother_eq P α g x ▸
    pertLiftTraj12_coord_deriv_and_loc P hα_ge x ht.1 (pertTime₂_def P α g x) hp.s₂_lt_g ht₁₂ hrg_t₁
  have ht₃_lt_t₅ : pertTime₃ P α x < pertTime₅ P α x := by
    rw [pertTime₃_def, pertTime₅_def]; linarith [P.r₂_lt_one]
  have hD₁_deriv := pertTraj12_shifted_deriv_and_loc P (α := α)
    (fun s ↦ (pertLiftTraj12 P α g x s).daughter 1) (fun s ↦ (X s).daughter 1)
    hne₅ ht₁₃ ht₃_lt_t₅
    (fun s hs ↦ by simp [X, pertFixedTraj12_def, hs.le])
    (fun s hs ↦ by simp [X, pertFixedTraj12_def, not_le.mpr hs])
    (fun hgt5 ↦ by
      have heq : (X t).daughter 1 = t - pertTime₅ P α x := by
        have h3 := ht₃_lt_t₅.trans hgt5
        have hlift : (pertLiftTraj12 P α g x t).daughter 1 =
            t - (P.r₂ - P.s₁ + x 0 - x 1) / α - P.s₁ + x 0 + P.r₂ := by
          simp [pertLiftTraj12_def, not_le.mpr (ht₁₃.trans h3), not_le.mpr h3]
        have h0 : ¬ (1 : Fin 2) = 0 := by decide
        dsimp [X]; rw [pertFixedTraj12_def]; dsimp only
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt5)), hlift, pertTime₅_def]; ring
      have h_lt_s₁ : (X t).daughter 1 < P.s₁ := by
        have hdiff : pertTime₄ P α g x - pertTime₅ P α x = (x 1 - g) / α := by
          rw [pertTime₄_def, pertTime₅_def]; ring
        have hle_abs : (x 1 - g) / α ≤ |x 1 - g| / α :=
          div_le_div_of_nonneg_right (le_abs_self _) hα_pos.le
        linarith [ht.2, hdiff_s₁]
      exact ⟨by rw [P.mem_responsiveRegion_iff, not_and_or]
                exact Or.inl (not_le.mpr (h_lt_s₁.trans P.s₁_lt_r₁)),
        by rw [P.mem_signalingRegion_iff, not_and_or]; exact Or.inl (not_le.mpr h_lt_s₁)⟩)
    (pertLiftTraj12_daughter_one_eq P α g x ▸ pertLiftTraj12_coord_deriv_and_loc P hα_ge x ht.1
      (pertTime₃_def P α x) hs₂_x₁ ht₁₃ hrx₁_t₁)
  exact pertTraj12_ode_assemble P hρ X x ht₂s₂ ht₃s₂ hne₁ hne₂ hne₃
    (by simpa [hD₀_eq] using hD₀_wrap)
    (clusterPointVelocity_of_notMem_responsiveRegion P ρ _ (by rw [hD₀_eq t]; exact hD₀_nR_wrap))
    (by rw [hD₀_eq t]; exact hD₀_S_iff_wrap) hD₁_deriv hM_deriv

/-- Verification that `pertSwitchingTraj12` solves the mode $1:2$ cluster ODE for $\mathbf{C_s}$ on
$[0, t_{\mathbf{s}}^*]$ away from the finite crossing and reset times, for all $x$ in the
`pertRadius12` box and all `IsPositiveFeedback ρ` ($\alpha \ge 1$). -/
theorem pertSwitchingTraj12_ode (P : RegionParams) {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ)
    (hp : IsMode12EventOrderParams P (alpha12 ρ)) {x : Fin 2 → ℝ}
    (hx₀ : |x 0| < pertRadius12 P (alpha12 ρ))
    (hx₁ : |x 1 - gFormula12 P (alpha12 ρ)| < pertRadius12 P (alpha12 ρ)) :
    ∀ t ∈ Set.Ioo 0 (pertTime₅ P (alpha12 ρ) x),
      t ≠ -x 0 → t ≠ pertTime₁ P x → t ≠ pertTime₂ P (alpha12 ρ) (gFormula12 P (alpha12 ρ)) x →
      t ≠ pertTime₃ P (alpha12 ρ) x → t ≠ pertTime₄ P (alpha12 ρ) (gFormula12 P (alpha12 ρ)) x →
        HasDerivAt
          (fun s ↦ (pertSwitchingTraj12 P (alpha12 ρ) (gFormula12 P (alpha12 ρ)) x s).daughter 0)
          (clusterPointVelocity P ρ
            (pertSwitchingTraj12 P (alpha12 ρ) (gFormula12 P (alpha12 ρ)) x t)
            ((pertSwitchingTraj12 P (alpha12 ρ) (gFormula12 P (alpha12 ρ)) x t).daughter 0)) t ∧
        HasDerivAt
          (fun s ↦ (pertSwitchingTraj12 P (alpha12 ρ) (gFormula12 P (alpha12 ρ)) x s).daughter 1)
          (clusterPointVelocity P ρ
            (pertSwitchingTraj12 P (alpha12 ρ) (gFormula12 P (alpha12 ρ)) x t)
            ((pertSwitchingTraj12 P (alpha12 ρ) (gFormula12 P (alpha12 ρ)) x t).daughter 1)) t ∧
        HasDerivAt
          (fun s ↦ (pertSwitchingTraj12 P (alpha12 ρ) (gFormula12 P (alpha12 ρ)) x s).mother 0)
          (clusterPointVelocity P ρ
            (pertSwitchingTraj12 P (alpha12 ρ) (gFormula12 P (alpha12 ρ)) x t)
            ((pertSwitchingTraj12 P (alpha12 ρ) (gFormula12 P (alpha12 ρ)) x t).mother 0)) t := by
  set α := alpha12 ρ; set g := gFormula12 P α; set X := pertSwitchingTraj12 P α g x
  intro t ht hne₀ hne₁ hne₂ hne₃ hne₄
  have hα_ge : 1 ≤ α := one_le_alpha12 hρ
  have hα_pos : 0 < α := zero_lt_one.trans_le hα_ge
  obtain ⟨_, ht₁₂, ht₁₃, ht₂s₂, ht₃s₂, _, _, _, _, hrg_t₁, hrx₁_t₁, _, hx₀t₅, hr₂_x₀,
    hdiff_s₁, _, hs₂_x₁⟩ := pert_bounds P hα_ge hp hx₀ hx₁
  obtain ⟨hD₀_wrap, hD₀_nR_wrap, hD₀_S_iff_wrap⟩ :=
    daughter_zero_wrap_props P x ht.1 hr₂_x₀ (by linarith [ht.2, hx₀t₅]) hne₀
  have hD₀_eq : ∀ s, (X s).daughter 0 = toIcoMod zero_lt_one 0 (x 0 + s) := fun s ↦ by
    simp [X, pertSwitchingTraj12_def]
  have hD₁_eq : (fun s ↦ (X s).daughter 1) = fun s ↦ (pertLiftTraj12 P α g x s).daughter 1 := by
    funext s; simp [X, pertSwitchingTraj12_def]
  have hD₁_deriv := hD₁_eq ▸ pertLiftTraj12_daughter_one_eq P α g x ▸
    pertLiftTraj12_coord_deriv_and_loc P hα_ge x ht.1 (pertTime₃_def P α x) hs₂_x₁ ht₁₃ hrx₁_t₁
  have ht₂_lt_t₄ : pertTime₂ P α g x < pertTime₄ P α g x := by
    rw [pertTime₂_def, pertTime₄_def]; linarith [P.r₂_lt_one]
  have hM_deriv := pertTraj12_shifted_deriv_and_loc P (α := α)
    (fun s ↦ (pertLiftTraj12 P α g x s).mother 0) (fun s ↦ (X s).mother 0)
    hne₄ ht₁₂ ht₂_lt_t₄
    (fun s hs ↦ by simp [X, pertSwitchingTraj12_def, hs.le])
    (fun s hs ↦ by simp [X, pertSwitchingTraj12_def, not_le.mpr hs])
    (fun hgt4 ↦ by
      have heq : (X t).mother 0 = t - pertTime₄ P α g x := by
        have h2 := ht₂_lt_t₄.trans hgt4
        have hlift : (pertLiftTraj12 P α g x t).mother 0 =
            t - (P.r₂ - P.s₁ + x 0 - g) / α - P.s₁ + x 0 + P.r₂ := by
          simp [pertLiftTraj12_def, not_le.mpr (ht₁₂.trans h2), not_le.mpr h2]
        dsimp [X]; rw [pertSwitchingTraj12_def]; dsimp only
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt4)), hlift, pertTime₄_def]; ring
      have h_lt_s₁ : (X t).mother 0 < P.s₁ := by
        have hdiff : pertTime₅ P α x - pertTime₄ P α g x = (g - x 1) / α := by
          rw [pertTime₄_def, pertTime₅_def]; ring
        have hle_abs : (g - x 1) / α ≤ |x 1 - g| / α := by
          rw [abs_sub_comm]; exact div_le_div_of_nonneg_right (le_abs_self _) hα_pos.le
        linarith [ht.2, hdiff_s₁]
      exact ⟨by rw [P.mem_responsiveRegion_iff, not_and_or]
                exact Or.inl (not_le.mpr (h_lt_s₁.trans P.s₁_lt_r₁)),
        by rw [P.mem_signalingRegion_iff, not_and_or]; exact Or.inl (not_le.mpr h_lt_s₁)⟩)
    (pertLiftTraj12_mother_eq P α g x ▸ pertLiftTraj12_coord_deriv_and_loc P hα_ge x ht.1
      (pertTime₂_def P α g x) hp.s₂_lt_g ht₁₂ hrg_t₁)
  exact pertTraj12_ode_assemble P hρ X x ht₂s₂ ht₃s₂ hne₁ hne₂ hne₃
    (by simpa [hD₀_eq] using hD₀_wrap)
    (clusterPointVelocity_of_notMem_responsiveRegion P ρ _ (by rw [hD₀_eq t]; exact hD₀_nR_wrap))
    (by rw [hD₀_eq t]; exact hD₀_S_iff_wrap) hD₁_deriv hM_deriv

/-! ### Cohort-Grouped Event Closeness (`Definition 2.7`) -/

/-- Cohort-grouped event specification (`Definition 2.7`) for mode $1:2$ trajectories following
$\mathbf{r_1 s_1 r_2 s_2 1}$ on $(0, g + \delta)$, grouping the synchronized pair $(D_1, M_0)$ into
cohorts $0$, $2$, and $4$ so perturbed trajectories may split $(D_1, M_0)$ in either order. -/
noncomputable def mode12CohortSpec (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) :
    CohortEventSpec P 1 2 5 0 (pertRadius12 P α) (gFormula12 P α) where
  tRef := ![P.r₁ - gFormula12 P α, P.s₁, pcsTime₃ P α (gFormula12 P α), P.s₂, gFormula12 P α]
  tRef_mem r := by
    have hδ := pertRadius12_pos P hα hp
    have ht₃ : P.s₁ < pcsTime₃ P α (gFormula12 P α) ∧ pcsTime₃ P α (gFormula12 P α) < P.s₂ := by
      rw [pcsTime₃_def]; exact ⟨hp.s₁_lt_t₃, hp.t₃_lt_s₂⟩
    fin_cases r <;> dsimp <;>
      exact ⟨by linarith [hp.t₁_pos, P.s₁_pos, P.s₂_pos, hp.s₂_lt_g],
        by linarith [hp.t₁_lt_s₁, hp.s₂_lt_g]⟩
  tRef_strictMono := by
    rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i <;> dsimp
    · exact hp.t₁_lt_s₁
    · rw [pcsTime₃_def]; exact hp.s₁_lt_t₃
    · rw [pcsTime₃_def]; exact hp.t₃_lt_s₂
    · exact hp.s₂_lt_g
  ev := ![.r₁, .s₁, .r₂, .s₂, .one]
  dCohort := ![{1}, {0}, {1}, {0}, {1}]
  mCohort := ![{0}, ∅, {0}, ∅, {0}]
  cohort_nonempty r := by fin_cases r <;> exact Or.inl (Finset.singleton_nonempty _)

@[simp] theorem mode12CohortSpec_tRef (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) :
    (mode12CohortSpec P hα hp).tRef =
      ![P.r₁ - gFormula12 P α, P.s₁, pcsTime₃ P α (gFormula12 P α), P.s₂, gFormula12 P α] := by
  unfold mode12CohortSpec; rfl
@[simp] theorem mode12CohortSpec_ev (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) :
    (mode12CohortSpec P hα hp).ev = ![.r₁, .s₁, .r₂, .s₂, .one] := by
  unfold mode12CohortSpec; rfl
@[simp] theorem mode12CohortSpec_dCohort (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) :
    (mode12CohortSpec P hα hp).dCohort = ![{1}, {0}, {1}, {0}, {1}] := by
  unfold mode12CohortSpec; rfl
@[simp] theorem mode12CohortSpec_mCohort (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) :
    (mode12CohortSpec P hα hp).mCohort = ![{0}, ∅, {0}, ∅, {0}] := by
  unfold mode12CohortSpec; rfl

/-- The reference one-cycle trajectory `pcsCycle12` satisfies `FollowsCohortSpec` for
`mode12CohortSpec`. -/
theorem followsCohortSpec_pcsCycle12 (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) :
    FollowsCohortSpec (mode12CohortSpec P hα hp) (pcsCycle12 P α (gFormula12 P α)) := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have hdiv_pos : 0 < (P.r₂ - P.s₁ - gFormula12 P α) / α := by linarith [hp.s₁_lt_t₃]
  have htStar := pcsTimeStar_eq_gFormula12 P hα_pos.ne' (by linarith)
  have h1Star : (pcsCycle12 P α (gFormula12 P α) (gFormula12 P α)).daughter 1 = 1 := by
    have h := pcsCycle12_at_tStar P hα_pos (hp.g_add_s₁_lt_r₂ hα_pos); rwa [htStar] at h
  intro r
  fin_cases r <;> simp only [mode12CohortSpec_tRef, mode12CohortSpec_ev,
    mode12CohortSpec_dCohort, mode12CohortSpec_mCohort, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val, Finset.mem_singleton,
    Finset.notMem_empty, false_implies, implies_true, forall_eq]
  · exact ⟨by simpa [pcsTime₁_def] using pcsCycle12_at_t₁ P (α := α) hp.t₁_lt_s₁,
      by simpa [pcsTime₁_def] using pcsCycle12_at_t₁ P (α := α) hp.t₁_lt_s₁⟩
  · rw [ClusterEvent.threshold_s₁, pcsCycle12_daughter_zero]; exact ⟨rfl, trivial⟩
  · exact ⟨by simpa using pcsCycle12_at_t₃ P hα_pos.ne' hdiv_pos,
      by simpa using pcsCycle12_at_t₃ P hα_pos.ne' hdiv_pos⟩
  · rw [ClusterEvent.threshold_s₂, pcsCycle12_daughter_zero]; exact ⟨rfl, trivial⟩
  · exact ⟨h1Star, by simpa [pcsCycle12_mother_eq_daughter_one] using h1Star⟩

private def mode12Band (P : RegionParams) (α : ℝ) (x : Fin 2 → ℝ) : Fin 5 → ℝ → Prop
  | 0, t => 0 < t ∧ t < pertTime₁ P x
  | 1, t => t = pertTime₁ P x
  | 2, t => pertTime₁ P x < t ∧ t < P.s₂ - x 0
  | 3, t => t = P.s₂ - x 0
  | 4, t => P.s₂ - x 0 < t ∧ t < gFormula12 P α + pertRadius12 P α

private lemma mode12Band_lt {P : RegionParams} {α : ℝ} {x : Fin 2 → ℝ}
    (h1s : pertTime₁ P x < P.s₂ - x 0) {r₁ r₂ : Fin 5} (hr : r₁ < r₂) {t₁ t₂ : ℝ}
    (h1 : mode12Band P α x r₁ t₁) (h2 : mode12Band P α x r₂ t₂) : t₁ < t₂ := by
  fin_cases r₁ <;> fin_cases r₂ <;>
    first | exact absurd hr (by decide) | (dsimp [mode12Band] at h1 h2; linarith)

private lemma mode12Band_Ioo {P : RegionParams} {α : ℝ} {x : Fin 2 → ℝ}
    (h01 : 0 < pertTime₁ P x) (h1s : pertTime₁ P x < P.s₂ - x 0)
    (hs_hi : P.s₂ - x 0 < gFormula12 P α + pertRadius12 P α) {r : Fin 5} {t : ℝ}
    (h : mode12Band P α x r t) : t ∈ Set.Ioo 0 (gFormula12 P α + pertRadius12 P α) := by
  fin_cases r <;> (dsimp [mode12Band] at h; exact ⟨by linarith, by linarith⟩)

private lemma pert_isEventClose_of_crossings (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) {x : Fin 2 → ℝ} (Y : ℝ → ClusterState 1 2)
    (hx₀ : |x 0| < pertRadius12 P α) (hx₁ : |x 1 - gFormula12 P α| < pertRadius12 P α)
    (hcD₁_r₁ : (Y (P.r₁ - x 1)).daughter 1 = P.r₁)
    (hcM₀_r₁ : (Y (P.r₁ - gFormula12 P α)).mother 0 = P.r₁)
    (hcD₀_s₁ : (Y (pertTime₁ P x)).daughter 0 = P.s₁)
    (hcD₁_r₂ : (Y (pertTime₃ P α x)).daughter 1 = P.r₂)
    (hcM₀_r₂ : (Y (pertTime₂ P α (gFormula12 P α) x)).mother 0 = P.r₂)
    (hcD₀_s₂ : (Y (P.s₂ - x 0)).daughter 0 = P.s₂)
    (hcD₁_one : (Y (pertTime₅ P α x)).daughter 1 = 1)
    (hcM₀_one : (Y (pertTime₄ P α (gFormula12 P α) x)).mother 0 = 1) :
    IsEventClose (mode12CohortSpec P hα hp) (pcsCycle12 P α (gFormula12 P α)) Y := by
  set g := gFormula12 P α; set δ := pertRadius12 P α
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  obtain ⟨ht₁_pos, ht₁₂, ht₁₃, ht₂s₂, ht₃s₂, hs₂t₄, hs₂t₅, _, hrx₁_pos,
    hrg_t₁, hrx₁_t₁, _, _, _, _, _, _⟩ := pert_bounds P hα hp hx₀ hx₁
  have hret_g : 1 - P.r₂ + pcsTime₃ P α g = g := by
    have hstar := pcsTimeStar_eq_gFormula12 P hα_pos.ne' (by linarith)
    rw [pcsTimeStar_def] at hstar; rw [pcsTime₃_def]; linarith
  have h1α_nonneg : 0 ≤ 1 - 1 / α := sub_nonneg.mpr ((div_le_one hα_pos).mpr hα)
  have h1α_lt : 1 - 1 / α < 1 := by linarith [div_pos one_pos hα_pos]
  have ht₄_lt : pertTime₄ P α g x < g + δ := by
    have h4 : pertTime₄ P α g x = g - x 0 * (1 - 1 / α) := by
      rw [pertTime₄_def]
      have h1 : 1 - P.r₂ + (P.r₂ - P.s₁ + x 0 - g) / α + P.s₁ - x 0 =
          (1 - P.r₂ + pcsTime₃ P α g) - x 0 * (1 - 1 / α) := by rw [pcsTime₃_def]; ring
      rw [h1, hret_g]
    have hmul : -x 0 * (1 - 1 / α) < δ :=
      (mul_le_mul_of_nonneg_right (neg_le_abs _) h1α_nonneg).trans_lt
        ((mul_le_mul_of_nonneg_left h1α_lt.le (abs_nonneg _)).trans_lt (by linarith))
    linarith
  have ht₅_lt : pertTime₅ P α x < g + δ := by
    have h5 : pertTime₅ P α x = g - x 0 * (1 - 1 / α) - (x 1 - g) * (1 / α) := by
      rw [pertTime₅_def]
      have h1 : 1 - P.r₂ + (P.r₂ - P.s₁ + x 0 - x 1) / α + P.s₁ - x 0 =
          (1 - P.r₂ + pcsTime₃ P α g) - x 0 * (1 - 1 / α) - (x 1 - g) * (1 / α) := by
        rw [pcsTime₃_def]; ring
      rw [h1, hret_g]
    have hmul0 : -x 0 * (1 - 1 / α) ≤ δ * (1 - 1 / α) :=
      mul_le_mul_of_nonneg_right (le_trans (neg_le_abs _) hx₀.le) h1α_nonneg
    have hmul1 : -(x 1 - g) * (1 / α) < δ * (1 / α) :=
      mul_lt_mul_of_pos_right (lt_of_le_of_lt (neg_le_abs _) hx₁) (div_pos one_pos hα_pos)
    linarith
  have h1s : pertTime₁ P x < P.s₂ - x 0 := ht₁₂.trans ht₂s₂
  have hs_hi : P.s₂ - x 0 < g + δ := hs₂t₄.trans ht₄_lt
  let tD : Fin 5 → Fin 2 → ℝ := ![fun _ ↦ P.r₁ - x 1, fun _ ↦ pertTime₁ P x,
    fun _ ↦ pertTime₃ P α x, fun _ ↦ P.s₂ - x 0, fun _ ↦ pertTime₅ P α x]
  let tM : Fin 5 → Fin 1 → ℝ := ![fun _ ↦ P.r₁ - g, fun _ ↦ 0,
    fun _ ↦ pertTime₂ P α g x, fun _ ↦ 0, fun _ ↦ pertTime₄ P α g x]
  have hDB : ∀ r i, i ∈ (mode12CohortSpec P hα hp).dCohort r → mode12Band P α x r (tD r i) := by
    intro r i _
    fin_cases r
    · exact ⟨hrx₁_pos, hrx₁_t₁⟩
    · exact rfl
    · exact ⟨ht₁₃, ht₃s₂⟩
    · exact rfl
    · exact ⟨hs₂t₅, ht₅_lt⟩
  have hMB : ∀ r j, j ∈ (mode12CohortSpec P hα hp).mCohort r → mode12Band P α x r (tM r j) :=
    fun r j hj ↦ by
      fin_cases r <;> simp only [mode12CohortSpec_mCohort, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val, Finset.notMem_empty] at hj
      · exact ⟨hp.t₁_pos, hrg_t₁⟩
      · exact ⟨ht₁₂, ht₂s₂⟩
      · exact ⟨hs₂t₄, ht₄_lt⟩
  refine ⟨followsCohortSpec_pcsCycle12 P hα hp, tD, tM, fun r i hi ↦ ?_, fun r j hj ↦ ?_,
    fun r₁ r₂ hr ↦ ?_⟩
  · refine ⟨mode12Band_Ioo ht₁_pos h1s hs_hi (hDB r i hi), ?_⟩
    fin_cases r <;> simp only [mode12CohortSpec_dCohort, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val, Finset.mem_singleton] at hi <;>
      subst hi <;> simpa [tD]
  · refine ⟨mode12Band_Ioo ht₁_pos h1s hs_hi (hMB r j hj), ?_⟩
    fin_cases r <;> simp only [mode12CohortSpec_mCohort, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val, Finset.mem_singleton,
      Finset.notMem_empty] at hj <;> subst hj <;> simpa [tM]
  · exact ⟨fun i₁ hi₁ i₂ hi₂ ↦ mode12Band_lt h1s hr (hDB r₁ i₁ hi₁) (hDB r₂ i₂ hi₂),
      fun i₁ hi₁ j₂ hj₂ ↦ mode12Band_lt h1s hr (hDB r₁ i₁ hi₁) (hMB r₂ j₂ hj₂),
      fun j₁ hj₁ i₂ hi₂ ↦ mode12Band_lt h1s hr (hMB r₁ j₁ hj₁) (hDB r₂ i₂ hi₂),
      fun j₁ hj₁ j₂ hj₂ ↦ mode12Band_lt h1s hr (hMB r₁ j₁ hj₁) (hMB r₂ j₂ hj₂)⟩

/-- `pertFixedTraj12 P α (gFormula12 P α) x` is event-close (`Definition 2.7`) to `pcsCycle12` on
the `pertRadius12` neighborhood for all $\alpha \ge 1$. -/
theorem pertFixedTraj12_isEventClose (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) {x : Fin 2 → ℝ}
    (hx₀ : |x 0| < pertRadius12 P α) (hx₁ : |x 1 - gFormula12 P α| < pertRadius12 P α) :
    IsEventClose (mode12CohortSpec P hα hp) (pcsCycle12 P α (gFormula12 P α))
      (pertFixedTraj12 P α (gFormula12 P α) x) := by
  set g := gFormula12 P α
  obtain ⟨_, ht₁₂, ht₁₃, _, _, _, _, _, _, hrg_t₁, hrx₁_t₁, _, _, _, _, _, _⟩ :=
    pert_bounds P hα hp hx₀ hx₁
  have h01 : ¬ (1 : Fin 2) = 0 := by decide
  have ht₃_lt_t₅ : pertTime₃ P α x < pertTime₅ P α x := by
    rw [pertTime₃_def, pertTime₅_def]; linarith [P.r₂_lt_one]
  have ht₂_lt_t₄ : pertTime₂ P α g x < pertTime₄ P α g x := by
    rw [pertTime₂_def, pertTime₄_def]; linarith [P.r₂_lt_one]
  refine pert_isEventClose_of_crossings P hα hp _ hx₀ hx₁ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [pertFixedTraj12_def]; dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h01), ite_eq_left_iff.mpr (fun h ↦
      absurd ((hrx₁_t₁.trans ht₁₃).le.trans ht₃_lt_t₅.le) h),
      pertLiftTraj12_daughter_one_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hrx₁_t₁.le h)]; ring
  · rw [pertFixedTraj12_def]; dsimp only
    rw [pertLiftTraj12_mother_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hrg_t₁.le h)]; ring
  · rw [pertFixedTraj12_def]; dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), pertTime₁_def]
    simpa [sub_add_cancel] using toIcoMod_add_eq_self P.s₁_pos.le P.s₁_lt_one
  · rw [pertFixedTraj12_def]; dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h01),
      ite_eq_left_iff.mpr (fun h ↦ absurd ht₃_lt_t₅.le h), pertLiftTraj12_daughter_one_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht₁₃)),
      ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), pertTime₃_def]; field_simp; ring
  · rw [pertFixedTraj12_def]; dsimp only
    rw [pertLiftTraj12_mother_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht₁₂)),
      ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), pertTime₂_def]; field_simp; ring
  · rw [pertFixedTraj12_def]; dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    simpa [sub_add_cancel] using toIcoMod_add_eq_self P.s₂_pos.le P.s₂_lt_one
  · rw [pertFixedTraj12_def]; dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h01), ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
      pertLiftTraj12_daughter_one_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (ht₁₃.trans ht₃_lt_t₅))),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht₃_lt_t₅)), pertTime₅_def]; ring
  · rw [pertFixedTraj12_def]; dsimp only
    rw [pertLiftTraj12_mother_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (ht₁₂.trans ht₂_lt_t₄))),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht₂_lt_t₄)), pertTime₄_def]; ring

/-- `pertSwitchingTraj12 P α (gFormula12 P α) x` is event-close (`Definition 2.7`) to `pcsCycle12`
on the `pertRadius12` neighborhood for all $\alpha \ge 1$. -/
theorem pertSwitchingTraj12_isEventClose (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) {x : Fin 2 → ℝ}
    (hx₀ : |x 0| < pertRadius12 P α) (hx₁ : |x 1 - gFormula12 P α| < pertRadius12 P α) :
    IsEventClose (mode12CohortSpec P hα hp) (pcsCycle12 P α (gFormula12 P α))
      (pertSwitchingTraj12 P α (gFormula12 P α) x) := by
  set g := gFormula12 P α
  obtain ⟨_, ht₁₂, ht₁₃, _, _, _, _, _, _, hrg_t₁, hrx₁_t₁, _, _, _, _, _, _⟩ :=
    pert_bounds P hα hp hx₀ hx₁
  have h01 : ¬ (1 : Fin 2) = 0 := by decide
  have ht₂_lt_t₄ : pertTime₂ P α g x < pertTime₄ P α g x := by
    rw [pertTime₂_def, pertTime₄_def]; linarith [P.r₂_lt_one]
  have ht₃_lt_t₅ : pertTime₃ P α x < pertTime₅ P α x := by
    rw [pertTime₃_def, pertTime₅_def]; linarith [P.r₂_lt_one]
  refine pert_isEventClose_of_crossings P hα hp _ hx₀ hx₁ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [pertSwitchingTraj12_def]; dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h01), pertLiftTraj12_daughter_one_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd hrx₁_t₁.le h)]; ring
  · rw [pertSwitchingTraj12_def]; dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hrg_t₁.trans ht₁₂).le.trans ht₂_lt_t₄.le) h),
      pertLiftTraj12_mother_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hrg_t₁.le h)]; ring
  · rw [pertSwitchingTraj12_def]; dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), pertTime₁_def]
    simpa [sub_add_cancel] using toIcoMod_add_eq_self P.s₁_pos.le P.s₁_lt_one
  · rw [pertSwitchingTraj12_def]; dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h01), pertLiftTraj12_daughter_one_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht₁₃)),
      ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), pertTime₃_def]; field_simp; ring
  · rw [pertSwitchingTraj12_def]; dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht₂_lt_t₄.le h), pertLiftTraj12_mother_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht₁₂)),
      ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), pertTime₂_def]; field_simp; ring
  · rw [pertSwitchingTraj12_def]; dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    simpa [sub_add_cancel] using toIcoMod_add_eq_self P.s₂_pos.le P.s₂_lt_one
  · rw [pertSwitchingTraj12_def]; dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h01), pertLiftTraj12_daughter_one_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (ht₁₃.trans ht₃_lt_t₅))),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht₃_lt_t₅)), pertTime₅_def]; ring
  · rw [pertSwitchingTraj12_def]; dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), pertLiftTraj12_mother_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (ht₁₂.trans ht₂_lt_t₄))),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht₂_lt_t₄)), pertTime₄_def]; ring

/-! ### Trajectory-Defined Return Maps, Poincaré Maps, and Return Identities -/

/-- Partial return map $F_{\mathbf{f}}$ for $\mathbf{C_f}$, defined by evaluating
`fixedReturnCoords g` on `pertFixedTraj12` at $t_{\mathbf{f}}^* = \mathrm{pertTime}_4$ and lifting
the leading coordinate onto $(-1/2, 1/2)$ via `toIcoMod zero_lt_one (-(1 / 2))`. -/
noncomputable def partialReturnMap12Fixed (P : RegionParams) (α g : ℝ) (x : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  let Xret := fixedReturnCoords g (pertFixedTraj12 P α g x (pertTime₄ P α g x))
  pairVec (toIcoMod zero_lt_one (-(1 / 2)) (Xret.daughter 0)) (Xret.daughter 1)

/-- Partial return map $F_{\mathbf{s}}$ for $\mathbf{C_s}$, defined by evaluating
`switchingReturnCoords g` on `pertSwitchingTraj12` at $t_{\mathbf{s}}^* = \mathrm{pertTime}_5$ and
lifting the leading coordinate onto $(-1/2, 1/2)$ via `toIcoMod zero_lt_one (-(1 / 2))`. -/
noncomputable def partialReturnMap12Switching (P : RegionParams) (α g : ℝ) (x : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  let Xret := switchingReturnCoords g (pertSwitchingTraj12 P α g x (pertTime₅ P α x))
  pairVec (toIcoMod zero_lt_one (-(1 / 2)) (Xret.daughter 0)) (Xret.daughter 1)

theorem partialReturnMap12Fixed_def (P : RegionParams) (α g : ℝ) (x : Fin 2 → ℝ) :
    partialReturnMap12Fixed P α g x =
      (let Xret := fixedReturnCoords g (pertFixedTraj12 P α g x (pertTime₄ P α g x))
      pairVec (toIcoMod zero_lt_one (-(1 / 2)) (Xret.daughter 0)) (Xret.daughter 1)) := by
  unfold partialReturnMap12Fixed; rfl

theorem partialReturnMap12Switching_def (P : RegionParams) (α g : ℝ) (x : Fin 2 → ℝ) :
    partialReturnMap12Switching P α g x =
      (let Xret := switchingReturnCoords g (pertSwitchingTraj12 P α g x (pertTime₅ P α x))
      pairVec (toIcoMod zero_lt_one (-(1 / 2)) (Xret.daughter 0)) (Xret.daughter 1)) := by
  unfold partialReturnMap12Switching; rfl

/-- Full Poincaré return map $P_{\mathbf{f}} = F_{\mathbf{f}}^{[2]}$ for $\mathbf{C_f}$
($\mathrm{lcm}(1, 2) = 2$). -/
noncomputable def poincareMap12Fixed (P : RegionParams) (α g : ℝ) : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  (partialReturnMap12Fixed P α g)^[Nat.lcm 1 2]

/-- Full Poincaré return map $P_{\mathbf{s}} = F_{\mathbf{s}}^{[3]}$ for $\mathbf{C_s}$
($1 + 2 = 3$). -/
noncomputable def poincareMap12Switching (P : RegionParams) (α g : ℝ) :
    (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  (partialReturnMap12Switching P α g)^[1 + 2]

theorem poincareMap12Fixed_def (P : RegionParams) (α g : ℝ) :
    poincareMap12Fixed P α g = (partialReturnMap12Fixed P α g)^[Nat.lcm 1 2] := by
  unfold poincareMap12Fixed; rfl

theorem poincareMap12Switching_def (P : RegionParams) (α g : ℝ) :
    poincareMap12Switching P α g = (partialReturnMap12Switching P α g)^[1 + 2] := by
  unfold poincareMap12Switching; rfl

private lemma pertFixedTraj12_at_tStar_vals (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) {x : Fin 2 → ℝ}
    (hx₀ : |x 0| < pertRadius12 P α) (hx₁ : |x 1 - gFormula12 P α| < pertRadius12 P α) :
    let g := gFormula12 P α; let X := pertFixedTraj12 P α g x; let tStar := pertTime₄ P α g x
    (X tStar).mother 0 = 1 ∧
    (X tStar).daughter 0 = 1 - P.r₂ + P.s₁ + (P.r₂ - P.s₁ + x 0 - g) / α ∧
    (pertLiftTraj12 P α g x tStar).daughter 1 = 1 + (x 1 - g) / α := by
  intro g X tStar
  obtain ⟨_, ht₁₂, ht₁₃, _, _, _, _, _, _, _, _, hx₀t₄, _, _, _, _, _⟩ :=
    pert_bounds P hα hp hx₀ hx₁
  obtain ⟨hδ₁, _, _, _, _, _, _⟩ := pertRadius12_bounds P α
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have ht₂_lt_t₄ : pertTime₂ P α g x < tStar := by
    dsimp [tStar]; rw [pertTime₂_def, pertTime₄_def]; linarith [P.r₂_lt_one]
  have ht₃_lt_t₄ : pertTime₃ P α x < tStar := by
    dsimp [tStar]; rw [pertTime₃_def, pertTime₄_def]
    have h1 : g - x 1 < pertRadius12 P α := by linarith [(abs_lt.mp hx₁).1]
    have hle : (g - x 1) / α < 1 - P.r₂ := by
      rcases le_or_gt (g - x 1) 0 with hneg | hpos
      · exact (div_nonpos_of_nonpos_of_nonneg hneg hα_pos.le).trans_lt (sub_pos.mpr P.r₂_lt_one)
      · exact (div_le_self hpos.le hα).trans_lt (h1.trans_le hδ₁)
    linarith [show (P.r₂ - P.s₁ + x 0 - x 1) / α - (P.r₂ - P.s₁ + x 0 - g) / α =
      (g - x 1) / α by ring]
  refine ⟨?_, ?_, ?_⟩
  · dsimp [X]; rw [pertFixedTraj12_def]; dsimp only
    rw [pertLiftTraj12_mother_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (ht₁₂.trans ht₂_lt_t₄))),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht₂_lt_t₄))]
    dsimp [tStar]; rw [pertTime₄_def]; ring
  · have hmod := toIcoMod_add_eq_self (by linarith [P.s₂_pos, ht₁₃] : 0 ≤ x 0 + tStar)
      (hx₀t₄.trans P.r₁_lt_one)
    dsimp [X]; rw [pertFixedTraj12_def]; dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hmod]; dsimp [tStar]; rw [pertTime₄_def]; ring
  · rw [pertLiftTraj12_daughter_one_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (ht₁₃.trans ht₃_lt_t₄))),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht₃_lt_t₄))]
    dsimp [tStar]; rw [pertTime₄_def]; ring

private lemma pertSwitchingTraj12_at_tStar_vals (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) {x : Fin 2 → ℝ}
    (hx₀ : |x 0| < pertRadius12 P α) (hx₁ : |x 1 - gFormula12 P α| < pertRadius12 P α) :
    let g := gFormula12 P α; let X := pertSwitchingTraj12 P α g x; let tStar := pertTime₅ P α x
    (X tStar).daughter 1 = 1 ∧
    (X tStar).daughter 0 = 1 - P.r₂ + P.s₁ + (P.r₂ - P.s₁ + x 0 - x 1) / α ∧
    (pertLiftTraj12 P α g x tStar).mother 0 = 1 + (g - x 1) / α := by
  intro g X tStar
  obtain ⟨_, ht₁₂, ht₁₃, _, _, _, _, _, _, _, _, _, hx₀t₅, _, _, _, _⟩ :=
    pert_bounds P hα hp hx₀ hx₁
  obtain ⟨hδ₁, _, _, _, _, _, _⟩ := pertRadius12_bounds P α
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have ht₃_lt_t₅ : pertTime₃ P α x < tStar := by
    dsimp [tStar]; rw [pertTime₃_def, pertTime₅_def]; linarith [P.r₂_lt_one]
  have ht₂_lt_t₅ : pertTime₂ P α g x < tStar := by
    dsimp [tStar]; rw [pertTime₂_def, pertTime₅_def]
    have h1 : x 1 - g < pertRadius12 P α := (abs_lt.mp hx₁).2
    have hle : (x 1 - g) / α < 1 - P.r₂ := by
      rcases le_or_gt (x 1 - g) 0 with hneg | hpos
      · exact (div_nonpos_of_nonpos_of_nonneg hneg hα_pos.le).trans_lt (sub_pos.mpr P.r₂_lt_one)
      · exact (div_le_self hpos.le hα).trans_lt (h1.trans_le hδ₁)
    linarith [show (P.r₂ - P.s₁ + x 0 - g) / α - (P.r₂ - P.s₁ + x 0 - x 1) / α =
      (x 1 - g) / α by ring]
  refine ⟨?_, ?_, ?_⟩
  · have h01 : ¬ (1 : Fin 2) = 0 := by decide
    dsimp [X]; rw [pertSwitchingTraj12_def]; dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h01), pertLiftTraj12_daughter_one_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (ht₁₃.trans ht₃_lt_t₅))),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht₃_lt_t₅))]
    dsimp [tStar]; rw [pertTime₅_def]; ring
  · have hmod := toIcoMod_add_eq_self (by linarith [P.s₂_pos, ht₁₂] : 0 ≤ x 0 + tStar)
      (hx₀t₅.trans P.r₁_lt_one)
    dsimp [X]; rw [pertSwitchingTraj12_def]; dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hmod]; dsimp [tStar]; rw [pertTime₅_def]; ring
  · rw [pertLiftTraj12_mother_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (ht₁₂.trans ht₂_lt_t₅))),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht₂_lt_t₅))]
    dsimp [tStar]; rw [pertTime₅_def]; ring

private lemma toIcoMod_half_eq_of_abs_lt_half {y : ℝ} (hy : |y| < 1 / 2) :
    toIcoMod zero_lt_one (-(1 / 2)) y = y := by
  rw [toIcoMod_eq_self (hp := zero_lt_one)]; have h := abs_lt.mp hy
  exact ⟨by linarith, by linarith⟩

/-- On the `pertRadius12` neighborhood, `partialReturnMap12Fixed` equals the explicit affine
formula $((d_1 - g)/\alpha, 1 - r_2 + s_1 + (r_2 - s_1 + d_0 - g)/\alpha)$ for all
$\alpha \ge 1$. -/
theorem partialReturnMap12Fixed_eq_affine (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) {x : Fin 2 → ℝ}
    (hx₀ : |x 0| < pertRadius12 P α) (hx₁ : |x 1 - gFormula12 P α| < pertRadius12 P α) :
    partialReturnMap12Fixed P α (gFormula12 P α) x = pairVec ((x 1 - gFormula12 P α) / α)
      (1 - P.r₂ + P.s₁ + (P.r₂ - P.s₁ + x 0 - gFormula12 P α) / α) := by
  set g := gFormula12 P α
  obtain ⟨_, hD₀_val, hD₁_lift⟩ := pertFixedTraj12_at_tStar_vals P hα hp hx₀ hx₁
  have habs : |(x 1 - g) / α| < 1 / 2 := by
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le hα)]
    exact (div_le_self (abs_nonneg _) hα).trans_lt (hx₁.trans (pertRadius12_lt_half P hp))
  rw [partialReturnMap12Fixed_def]; dsimp only
  apply fin2_ext
  · rw [pairVec_zero, pairVec_zero, fixedReturnCoords_daughter_apply]
    split_ifs with h
    · rw [pertFixedTraj12_def]; dsimp only
      split_ifs with h0
      · exact absurd (congrArg Fin.val h0) (by norm_num)
      · rw [hD₁_lift, add_comm, toIcoMod_add_right, toIcoMod_half_eq_of_abs_lt_half habs]
      · rw [hD₁_lift, add_sub_cancel_left, toIcoMod_half_eq_of_abs_lt_half habs]
    · exact absurd rfl h
  · rw [pairVec_one, pairVec_one, fixedReturnCoords_daughter_apply]; exact hD₀_val

/-- On the `pertRadius12` neighborhood, `partialReturnMap12Switching` equals the explicit affine
formula $((g - d_1)/\alpha, 1 - r_2 + s_1 + (r_2 - s_1 + d_0 - d_1)/\alpha)$ for all
$\alpha \ge 1$. -/
theorem partialReturnMap12Switching_eq_affine (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) {x : Fin 2 → ℝ}
    (hx₀ : |x 0| < pertRadius12 P α) (hx₁ : |x 1 - gFormula12 P α| < pertRadius12 P α) :
    partialReturnMap12Switching P α (gFormula12 P α) x = pairVec ((gFormula12 P α - x 1) / α)
      (1 - P.r₂ + P.s₁ + (P.r₂ - P.s₁ + x 0 - x 1) / α) := by
  set g := gFormula12 P α
  obtain ⟨_, hD₀_val, hM_lift⟩ := pertSwitchingTraj12_at_tStar_vals P hα hp hx₀ hx₁
  have habs : |(g - x 1) / α| < 1 / 2 := by
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le hα), abs_sub_comm]
    exact (div_le_self (abs_nonneg _) hα).trans_lt (hx₁.trans (pertRadius12_lt_half P hp))
  rw [partialReturnMap12Switching_def]; dsimp only
  apply fin2_ext
  · rw [pairVec_zero, pairVec_zero, switchingReturnCoords_daughter_apply]
    split_ifs with h₁ h₂
    · rw [pertSwitchingTraj12_def]; dsimp only
      split_ifs
      · rw [hM_lift, add_comm, toIcoMod_add_right, toIcoMod_half_eq_of_abs_lt_half habs]
      · rw [hM_lift, add_sub_cancel_left, toIcoMod_half_eq_of_abs_lt_half habs]
    · exact absurd Nat.zero_lt_one h₂
    · exact absurd rfl h₁
  · rw [pairVec_one, pairVec_one, switchingReturnCoords_daughter_apply]; exact hD₀_val

/-- At $t_{\mathbf{f}}^* = \mathrm{pertTime}_4$, $M$ reaches $1$ and the daughter coordinates under
both `fixedReturnCoords` and `fixedClusterShift` agree with `partialReturnMap12Fixed` in
$\mathbb{R}/\mathbb{Z}$ (`AddCircle 1`) for all $\alpha \ge 1$. -/
theorem pertFixedTraj12_return_eq (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) {x : Fin 2 → ℝ}
    (hx₀ : |x 0| < pertRadius12 P α) (hx₁ : |x 1 - gFormula12 P α| < pertRadius12 P α) :
    (pertFixedTraj12 P α (gFormula12 P α) x (pertTime₄ P α (gFormula12 P α) x)).mother 0 = 1 ∧
      (∀ i : Fin 2,
        (((fixedReturnCoords (gFormula12 P α) (pertFixedTraj12 P α (gFormula12 P α) x
            (pertTime₄ P α (gFormula12 P α) x))).daughter i : ℝ) : AddCircle (1 : ℝ)) =
          ((partialReturnMap12Fixed P α (gFormula12 P α) x i : ℝ) : AddCircle (1 : ℝ))) ∧
      (∀ i : Fin 2,
        (((fixedClusterShift (gFormula12 P α) (pertFixedTraj12 P α (gFormula12 P α) x
            (pertTime₄ P α (gFormula12 P α) x))).daughter i : ℝ) : AddCircle (1 : ℝ)) =
          ((partialReturnMap12Fixed P α (gFormula12 P α) x i : ℝ) : AddCircle (1 : ℝ))) := by
  set g := gFormula12 P α; set X := pertFixedTraj12 P α g x; set tStar := pertTime₄ P α g x
  obtain ⟨hM_one, hD₀_val, hD₁_lift⟩ := pertFixedTraj12_at_tStar_vals P hα hp hx₀ hx₁
  have haff := partialReturnMap12Fixed_eq_affine P hα hp hx₀ hx₁
  have h01 : ¬ (1 : Fin 2) = 0 := by decide
  have hD₁_mod : (((X tStar).daughter 1 : ℝ) : AddCircle (1 : ℝ)) =
      (((x 1 - g) / α : ℝ) : AddCircle (1 : ℝ)) := by
    dsimp [X]; rw [pertFixedTraj12_def]; dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h01)]
    split_ifs
    · rw [hD₁_lift, add_comm, AddCircle.coe_add_period]
    · rw [hD₁_lift, add_sub_cancel_left]
  refine ⟨hM_one, fun i ↦ ?_, fun i ↦ ?_⟩
  · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · rw [fixedReturnCoords_daughter_apply, haff, pairVec_zero]; exact hD₁_mod
    · rw [fixedReturnCoords_daughter_apply, haff, pairVec_one]
      exact congrArg ((↑) : ℝ → AddCircle (1 : ℝ)) hD₀_val
  · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · have hcs0 : (fixedClusterShift g (X tStar)).daughter 0 =
          if 1 ≤ (X tStar).daughter 1 then (X tStar).daughter 1 - 1 else (X tStar).daughter 1 := rfl
      rw [haff, pairVec_zero, hcs0]
      split_ifs
      · rw [← AddCircle.coe_add_period 1 (_ - 1), sub_add_cancel]; exact hD₁_mod
      · exact hD₁_mod
    · rw [fixedClusterShift_daughter_of_ne_zero g (X tStar) (by decide), haff, pairVec_one]
      exact congrArg ((↑) : ℝ → AddCircle (1 : ℝ)) hD₀_val

/-- At $t_{\mathbf{s}}^* = \mathrm{pertTime}_5$, $D_1$ reaches $1$ and the daughter coordinates
under both `switchingReturnCoords` and `switchingClusterShift` agree with
`partialReturnMap12Switching` in $\mathbb{R}/\mathbb{Z}$ (`AddCircle 1`) for all
$\alpha \ge 1$. -/
theorem pertSwitchingTraj12_return_eq (P : RegionParams) {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) {x : Fin 2 → ℝ}
    (hx₀ : |x 0| < pertRadius12 P α) (hx₁ : |x 1 - gFormula12 P α| < pertRadius12 P α) :
    (pertSwitchingTraj12 P α (gFormula12 P α) x (pertTime₅ P α x)).daughter 1 = 1 ∧
      (∀ i : Fin 2,
        (((switchingReturnCoords (gFormula12 P α) (pertSwitchingTraj12 P α (gFormula12 P α) x
            (pertTime₅ P α x))).daughter i : ℝ) : AddCircle (1 : ℝ)) =
          ((partialReturnMap12Switching P α (gFormula12 P α) x i : ℝ) : AddCircle (1 : ℝ))) ∧
      (∀ i : Fin 2,
        (((switchingClusterShift (gFormula12 P α) (pertSwitchingTraj12 P α (gFormula12 P α) x
            (pertTime₅ P α x))).daughter i : ℝ) : AddCircle (1 : ℝ)) =
          ((partialReturnMap12Switching P α (gFormula12 P α) x i : ℝ) : AddCircle (1 : ℝ))) := by
  set g := gFormula12 P α; set X := pertSwitchingTraj12 P α g x; set tStar := pertTime₅ P α x
  obtain ⟨hD₁_one, hD₀_val, hM_lift⟩ := pertSwitchingTraj12_at_tStar_vals P hα hp hx₀ hx₁
  have haff := partialReturnMap12Switching_eq_affine P hα hp hx₀ hx₁
  have hM_mod : (((X tStar).mother 0 : ℝ) : AddCircle (1 : ℝ)) =
      (((g - x 1) / α : ℝ) : AddCircle (1 : ℝ)) := by
    dsimp [X]; rw [pertSwitchingTraj12_def]; dsimp only
    split_ifs
    · rw [hM_lift, add_comm, AddCircle.coe_add_period]
    · rw [hM_lift, add_sub_cancel_left]
  refine ⟨hD₁_one, fun i ↦ ?_, fun i ↦ ?_⟩
  · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · rw [switchingReturnCoords_daughter_apply, haff, pairVec_zero]; exact hM_mod
    · rw [switchingReturnCoords_daughter_apply, haff, pairVec_one]
      exact congrArg ((↑) : ℝ → AddCircle (1 : ℝ)) hD₀_val
  · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · have hcs0 : (switchingClusterShift g (X tStar)).daughter 0 =
          if 1 ≤ (X tStar).mother 0 then (X tStar).mother 0 - 1 else (X tStar).mother 0 := rfl
      rw [haff, pairVec_zero, hcs0]
      split_ifs
      · rw [← AddCircle.coe_add_period 1 (_ - 1), sub_add_cancel]; exact hM_mod
      · exact hM_mod
    · rw [switchingClusterShift_daughter_of_ne_zero g (X tStar) (by decide), haff, pairVec_one]
      exact congrArg ((↑) : ℝ → AddCircle (1 : ℝ)) hD₀_val

/-- Explicit realization of all sign regimes of $(d_0, d_1 - g)$ inside the `pertRadius12`
neighborhood (covering $d_1 < g$, $d_1 = g$, and $d_1 > g$ uniformly), where both partial return
maps realize their exact affine formulas, both trajectories are cohort event-close to `pcsCycle12`,
and both satisfy the mode $1:2$ cluster ODE away from the finite crossing and reset times. -/
theorem exists_perturbed12Domain_all_sign_regimes {P : RegionParams} {α : ℝ} (hα : 1 ≤ α)
    (hp : IsMode12EventOrderParams P α) :
    ∃ r : ℝ, 0 < r ∧
      ∀ σ₀ σ₁ : ℝ, |σ₀| ≤ 1 → |σ₁| ≤ 1 →
        let x : Fin 2 → ℝ := pairVec (σ₀ * r) (gFormula12 P α + σ₁ * r)
        |x 0| < pertRadius12 P α ∧
        |x 1 - gFormula12 P α| < pertRadius12 P α ∧
        x 1 - gFormula12 P α = σ₁ * r ∧
        partialReturnMap12Fixed P α (gFormula12 P α) x =
          pairVec ((x 1 - gFormula12 P α) / α)
            (1 - P.r₂ + P.s₁ + (P.r₂ - P.s₁ + x 0 - gFormula12 P α) / α) ∧
        partialReturnMap12Switching P α (gFormula12 P α) x =
          pairVec ((gFormula12 P α - x 1) / α)
            (1 - P.r₂ + P.s₁ + (P.r₂ - P.s₁ + x 0 - x 1) / α) ∧
        IsEventClose (mode12CohortSpec P hα hp)
          (pcsCycle12 P α (gFormula12 P α)) (pertFixedTraj12 P α (gFormula12 P α) x) ∧
        IsEventClose (mode12CohortSpec P hα hp)
          (pcsCycle12 P α (gFormula12 P α)) (pertSwitchingTraj12 P α (gFormula12 P α) x) ∧
        (∀ ρ : ℝ → ℝ, IsPositiveFeedback ρ → alpha12 ρ = α →
          (∀ t ∈ Set.Ioo 0 (pertTime₄ P α (gFormula12 P α) x),
            t ≠ -x 0 → t ≠ pertTime₁ P x → t ≠ pertTime₂ P α (gFormula12 P α) x →
            t ≠ pertTime₃ P α x → t ≠ pertTime₅ P α x →
              HasDerivAt
                (fun s ↦ (pertFixedTraj12 P α (gFormula12 P α) x s).daughter 0)
                (clusterPointVelocity P ρ
                  (pertFixedTraj12 P α (gFormula12 P α) x t)
                  ((pertFixedTraj12 P α (gFormula12 P α) x t).daughter 0)) t ∧
              HasDerivAt
                (fun s ↦ (pertFixedTraj12 P α (gFormula12 P α) x s).daughter 1)
                (clusterPointVelocity P ρ
                  (pertFixedTraj12 P α (gFormula12 P α) x t)
                  ((pertFixedTraj12 P α (gFormula12 P α) x t).daughter 1)) t ∧
              HasDerivAt
                (fun s ↦ (pertFixedTraj12 P α (gFormula12 P α) x s).mother 0)
                (clusterPointVelocity P ρ
                  (pertFixedTraj12 P α (gFormula12 P α) x t)
                  ((pertFixedTraj12 P α (gFormula12 P α) x t).mother 0)) t) ∧
          (∀ t ∈ Set.Ioo 0 (pertTime₅ P α x),
            t ≠ -x 0 → t ≠ pertTime₁ P x → t ≠ pertTime₂ P α (gFormula12 P α) x →
            t ≠ pertTime₃ P α x → t ≠ pertTime₄ P α (gFormula12 P α) x →
              HasDerivAt
                (fun s ↦ (pertSwitchingTraj12 P α (gFormula12 P α) x s).daughter 0)
                (clusterPointVelocity P ρ
                  (pertSwitchingTraj12 P α (gFormula12 P α) x t)
                  ((pertSwitchingTraj12 P α (gFormula12 P α) x t).daughter 0)) t ∧
              HasDerivAt
                (fun s ↦ (pertSwitchingTraj12 P α (gFormula12 P α) x s).daughter 1)
                (clusterPointVelocity P ρ
                  (pertSwitchingTraj12 P α (gFormula12 P α) x t)
                  ((pertSwitchingTraj12 P α (gFormula12 P α) x t).daughter 1)) t ∧
              HasDerivAt
                (fun s ↦ (pertSwitchingTraj12 P α (gFormula12 P α) x s).mother 0)
                (clusterPointVelocity P ρ
                  (pertSwitchingTraj12 P α (gFormula12 P α) x t)
                  ((pertSwitchingTraj12 P α (gFormula12 P α) x t).mother 0)) t)) := by
  have hδ : 0 < pertRadius12 P α := pertRadius12_pos P hα hp
  refine ⟨pertRadius12 P α / 2, half_pos hδ, fun σ₀ σ₁ hσ₀ hσ₁ ↦ ?_⟩
  intro x
  have hr : 0 < pertRadius12 P α / 2 := half_pos hδ
  have hx₀ : |x 0| < pertRadius12 P α := by
    change |σ₀ * (pertRadius12 P α / 2)| < pertRadius12 P α
    rw [abs_mul, abs_of_pos hr]
    nlinarith
  have hx₁ : |x 1 - gFormula12 P α| < pertRadius12 P α := by
    change |(gFormula12 P α + σ₁ * (pertRadius12 P α / 2)) - gFormula12 P α| < pertRadius12 P α
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hr]
    nlinarith
  refine ⟨hx₀, hx₁, by simp [x],
    partialReturnMap12Fixed_eq_affine P hα hp hx₀ hx₁,
    partialReturnMap12Switching_eq_affine P hα hp hx₀ hx₁,
    pertFixedTraj12_isEventClose P hα hp hx₀ hx₁,
    pertSwitchingTraj12_isEventClose P hα hp hx₀ hx₁,
    fun ρ hρ hα_eq ↦ ?_⟩
  rcases hα_eq with rfl
  exact ⟨pertFixedTraj12_ode P hρ hp hx₀ hx₁, pertSwitchingTraj12_ode P hρ hp hx₀ hx₁⟩

end Papers.arxiv_2608_03604
