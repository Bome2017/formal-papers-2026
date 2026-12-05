module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Diao, "Counterexamples for BFGS-type
   methods under arbitrary strong Wolfe constants", arXiv:2609.09686,
   https://arxiv.org/abs/2609.09686v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Smooth Building Blocks (`arXiv:2609.09686`, Appendix A)

Formalization of the smooth step function, affine smooth transition `smoothStep`, and localized
smooth window `smoothWindow` from Section 4.1 (`\label{sec:template}`, lines 548–563) and
Appendix A (`\label{sec:app-blocks}`, lines 1285–1374) of Rui Diao,
*Counterexamples for BFGS-type methods under arbitrary strong Wolfe constants*
(`main.tex`).

## Main declarations

- **Smooth switch `Real.smoothTransition`**:
  - `smoothTransition_symm`, `smoothTransition_mem_Icc`,
    `iteratedDeriv_smoothTransition_eq_zero_of_not_mem_Ioo`,
    `deriv_smoothTransition_eq_zero_of_not_mem_Ioo`,
    `integral_smoothTransition_Icc`, `bddAbove_range_abs_iteratedDeriv_smoothTransition`,
    `smoothSwitchDerivBound`, `smoothSwitchDerivBound_def`, `smoothSwitchDerivBound_nonneg`,
    `abs_iteratedDeriv_smoothTransition_le`, `abs_deriv_smoothTransition_le`,
    `abs_deriv_deriv_smoothTransition_le`.
- **Smooth transition `smoothStep`**:
  - `smoothStep`, `smoothStep_def`, `contDiff_smoothStep`, `smoothStep_eq_zero_of_le`,
    `smoothStep_eq_one_of_ge`, `smoothStep_mem_Icc`, `smoothStep_nonneg`, `smoothStep_le_one`,
    `smoothStep_monotone`, `iteratedDeriv_smoothStep`,
    `iteratedDeriv_smoothStep_eq_zero_of_not_mem_Ioo`, `abs_iteratedDeriv_smoothStep_le`,
    `sSup_abs_iteratedDeriv_smoothStep`, `deriv_smoothStep`, `abs_deriv_smoothStep_le`,
    `abs_deriv_deriv_smoothStep_le`, `integral_smoothStep`, `integral_one_sub_smoothStep`.
- **Smooth window `smoothWindow`**:
  - `smoothWindow`, `smoothWindow_def`, `contDiff_smoothWindow`, `smoothWindow_mem_Icc`,
    `smoothWindow_nonneg`, `smoothWindow_le_one`, `smoothWindow_eq_one_of_mem_Icc`,
    `smoothWindow_eq_zero_of_le`, `smoothWindow_eq_zero_of_ge`,
    `smoothWindow_eq_zero_of_not_mem_Ioo`, `iteratedDeriv_smoothWindow_eq_zero`,
    `abs_iteratedDeriv_smoothWindow_le`, `abs_deriv_smoothWindow_le`,
    `abs_deriv_deriv_smoothWindow_le`, `integral_smoothWindow_Icc`, `integral_smoothWindow`,
    `smoothWindow_spike_symm`, `integral_smoothWindow_spike`, `integral_smoothWindow_spike_Icc`,
    `integral_mul_smoothWindow_spike`, `integral_mul_smoothWindow_spike_Icc`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.09686`):
- Section 4.1 (`\label{sec:template}`, `\label{eq:Sdef}`–`\label{eq:Pidef}`, lines 548–563):
  Mathlib's `Real.smoothTransition` (`S`), `smoothStep` ($S(\cdot; t_0, t_1)$), and
  `smoothWindow` ($\Pi(\cdot; t_0, t_1, t_2, t_3)$).
- Appendix A:
  - `\label{lem:S}` (lines 1292–1311): `smoothTransition_symm`, `smoothTransition_mem_Icc`,
    `iteratedDeriv_smoothTransition_eq_zero_of_not_mem_Ioo`,
    `deriv_smoothTransition_eq_zero_of_not_mem_Ioo`, `integral_smoothTransition_Icc`,
    `bddAbove_range_abs_iteratedDeriv_smoothTransition`, `smoothSwitchDerivBound`, and its bound
    lemmas.
  - `\label{lem:trans}` (lines 1313–1330): `contDiff_smoothStep`, `smoothStep_eq_zero_of_le`,
    `smoothStep_eq_one_of_ge`, `smoothStep_mem_Icc`, `smoothStep_nonneg`, `smoothStep_le_one`,
    `smoothStep_monotone`, `iteratedDeriv_smoothStep`,
    `iteratedDeriv_smoothStep_eq_zero_of_not_mem_Ioo`, `abs_iteratedDeriv_smoothStep_le`,
    `sSup_abs_iteratedDeriv_smoothStep`, `deriv_smoothStep`, `abs_deriv_smoothStep_le`,
    `abs_deriv_deriv_smoothStep_le`, `integral_smoothStep`, `integral_one_sub_smoothStep`.
  - `\label{lem:window}` (lines 1332–1373): `contDiff_smoothWindow`, `smoothWindow_mem_Icc`,
    `smoothWindow_nonneg`, `smoothWindow_le_one`, `smoothWindow_eq_one_of_mem_Icc`,
    `smoothWindow_eq_zero_of_le`, `smoothWindow_eq_zero_of_ge`,
    `smoothWindow_eq_zero_of_not_mem_Ioo`, `iteratedDeriv_smoothWindow_eq_zero`,
    `abs_iteratedDeriv_smoothWindow_le`, `abs_deriv_smoothWindow_le`,
    `abs_deriv_deriv_smoothWindow_le`, `integral_smoothWindow_Icc`, `integral_smoothWindow`,
    `smoothWindow_spike_symm`, `integral_smoothWindow_spike`, `integral_smoothWindow_spike_Icc`,
    `integral_mul_smoothWindow_spike`, `integral_mul_smoothWindow_spike_Icc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09686

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

/-! ### 1. Smooth Switch `Real.smoothTransition` -/

section SmoothSwitch

/-- Global reflection symmetry of the standard smooth switch `Real.smoothTransition` about `1 / 2`:
`Real.smoothTransition (1 - u) = 1 - Real.smoothTransition u`. -/
theorem smoothTransition_symm (u : ℝ) :
    Real.smoothTransition (1 - u) = 1 - Real.smoothTransition u := by
  have hden : expNegInvGlue u + expNegInvGlue (1 - u) ≠ 0 :=
    (Real.smoothTransition.pos_denom u).ne'
  simp only [Real.smoothTransition, sub_sub_cancel]
  rw [add_comm (expNegInvGlue (1 - u)) (expNegInvGlue u)]
  field_simp [hden]
  ring

/-- `Real.smoothTransition` maps `ℝ` into `[0, 1]`. -/
theorem smoothTransition_mem_Icc (u : ℝ) : Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩

/-- Every positive-order iterated derivative of `Real.smoothTransition` vanishes outside
`(0, 1)`. -/
theorem iteratedDeriv_smoothTransition_eq_zero_of_not_mem_Ioo {m : ℕ} (hm : 1 ≤ m) {u : ℝ}
    (hu : u ∉ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv m Real.smoothTransition u = 0 := by
  have hneg : ∀ v < (0 : ℝ), iteratedDeriv m Real.smoothTransition v = 0 := by
    intro v hv
    have hev : Real.smoothTransition =ᶠ[𝓝 v] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hv] with x hx
      exact Real.smoothTransition.zero_of_nonpos hx.le
    rw [hev.iteratedDeriv_eq m, iteratedDeriv_const, ite_eq_right_iff]
    intro hm0
    omega
  have hpos : ∀ v > (1 : ℝ), iteratedDeriv m Real.smoothTransition v = 0 := by
    intro v hv
    have hev : Real.smoothTransition =ᶠ[𝓝 v] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hv] with x hx
      exact Real.smoothTransition.one_of_one_le hx.le
    rw [hev.iteratedDeriv_eq m, iteratedDeriv_const, ite_eq_right_iff]
    intro hm0
    omega
  have hcont : Continuous (iteratedDeriv m Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (m : ℕ∞))).continuous_iteratedDeriv m le_rfl
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hu
  rcases hu with hu0 | hu1
  · rcases lt_or_eq_of_le hu0 with hlt | rfl
    · exact hneg u hlt
    · have h1 : Tendsto (iteratedDeriv m Real.smoothTransition) (𝓝[<] 0)
          (𝓝 (iteratedDeriv m Real.smoothTransition 0)) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (iteratedDeriv m Real.smoothTransition) (𝓝[<] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun x hx ↦ (hneg x hx).symm
      exact tendsto_nhds_unique h1 h2
  · rcases lt_or_eq_of_le hu1 with hlt | rfl
    · exact hpos u hlt
    · have h1 : Tendsto (iteratedDeriv m Real.smoothTransition) (𝓝[>] 1)
          (𝓝 (iteratedDeriv m Real.smoothTransition 1)) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (iteratedDeriv m Real.smoothTransition) (𝓝[>] 1) (𝓝 0) :=
        tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun x hx ↦ (hpos x hx).symm
      exact tendsto_nhds_unique h1 h2

/-- The first derivative of `Real.smoothTransition` vanishes outside `(0, 1)`. -/
theorem deriv_smoothTransition_eq_zero_of_not_mem_Ioo {u : ℝ} (hu : u ∉ Set.Ioo (0 : ℝ) 1) :
    deriv Real.smoothTransition u = 0 := by
  simpa only [iteratedDeriv_one] using
    iteratedDeriv_smoothTransition_eq_zero_of_not_mem_Ioo le_rfl hu

/-- Symmetry integral of `Real.smoothTransition` over `[0, 1]`:
`∫ u in (0 : ℝ)..1, Real.smoothTransition u = 1 / 2`. -/
theorem integral_smoothTransition_Icc :
    ∫ u in (0 : ℝ)..1, Real.smoothTransition u = 1 / 2 := by
  have hint : IntervalIntegrable Real.smoothTransition volume (0 : ℝ) 1 :=
    Real.smoothTransition.continuous.intervalIntegrable 0 1
  have hint_sym : IntervalIntegrable (fun u ↦ Real.smoothTransition (1 - u)) volume (0 : ℝ) 1 :=
    (Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id)).intervalIntegrable
      0 1
  have hswap : ∫ u in (0 : ℝ)..1, Real.smoothTransition (1 - u) =
      ∫ u in (0 : ℝ)..1, Real.smoothTransition u := by
    rw [intervalIntegral.integral_comp_sub_left Real.smoothTransition 1]
    norm_num
  have hsum : (∫ u in (0 : ℝ)..1, Real.smoothTransition u) +
      (∫ u in (0 : ℝ)..1, Real.smoothTransition (1 - u)) = 1 := by
    rw [← intervalIntegral.integral_add hint hint_sym]
    have hfun : (fun u ↦ Real.smoothTransition u + Real.smoothTransition (1 - u)) =
        fun _ ↦ (1 : ℝ) := funext fun u ↦ by
      rw [smoothTransition_symm u]
      ring
    rw [hfun, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  linarith

/-- Every `m`-th iterated derivative of `Real.smoothTransition` is globally bounded in absolute
value on `ℝ`. -/
theorem bddAbove_range_abs_iteratedDeriv_smoothTransition (m : ℕ) :
    BddAbove (Set.range fun u ↦ |iteratedDeriv m Real.smoothTransition u|) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨1, ?_⟩
    rintro _ ⟨u, rfl⟩
    dsimp only
    rw [iteratedDeriv_zero, abs_of_nonneg (Real.smoothTransition.nonneg u)]
    exact Real.smoothTransition.le_one u
  · have hcont : Continuous (fun u ↦ |iteratedDeriv m Real.smoothTransition u|) :=
      ((Real.smoothTransition.contDiff (n := (m : ℕ∞))).continuous_iteratedDeriv m le_rfl).abs
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcont.continuousOn (s := Set.Icc (0 : ℝ) 1))
    refine ⟨max 0 C, ?_⟩
    rintro _ ⟨u, rfl⟩
    dsimp only
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
    · exact le_trans (by simpa [Real.norm_eq_abs] using hC u hu) (le_max_right 0 C)
    · have hu_not : u ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ hu (Set.Ioo_subset_Icc_self h)
      rw [iteratedDeriv_smoothTransition_eq_zero_of_not_mem_Ioo hm hu_not, abs_zero]
      exact le_max_left 0 C

/-- The uniform $L^\infty$ bound $C_m = \|S^{(m)}\|_\infty$ on the `m`-th derivative of
`Real.smoothTransition`. -/
def smoothSwitchDerivBound (m : ℕ) : ℝ :=
  sSup (Set.range fun u ↦ |iteratedDeriv m Real.smoothTransition u|)

/-- Definitional expansion of `smoothSwitchDerivBound`. -/
theorem smoothSwitchDerivBound_def (m : ℕ) :
    smoothSwitchDerivBound m =
      sSup (Set.range fun u ↦ |iteratedDeriv m Real.smoothTransition u|) := by
  rw [smoothSwitchDerivBound]

/-- `smoothSwitchDerivBound m` is nonnegative. -/
theorem smoothSwitchDerivBound_nonneg (m : ℕ) : 0 ≤ smoothSwitchDerivBound m :=
  (abs_nonneg _).trans
    (le_csSup (bddAbove_range_abs_iteratedDeriv_smoothTransition m) ⟨0, rfl⟩)

/-- Pointwise bound `|iteratedDeriv m Real.smoothTransition u| ≤ smoothSwitchDerivBound m`. -/
theorem abs_iteratedDeriv_smoothTransition_le (m : ℕ) (u : ℝ) :
    |iteratedDeriv m Real.smoothTransition u| ≤ smoothSwitchDerivBound m :=
  le_csSup (bddAbove_range_abs_iteratedDeriv_smoothTransition m) ⟨u, rfl⟩

/-- First-derivative bound `|deriv Real.smoothTransition u| ≤ smoothSwitchDerivBound 1`. -/
theorem abs_deriv_smoothTransition_le (u : ℝ) :
    |deriv Real.smoothTransition u| ≤ smoothSwitchDerivBound 1 := by
  simpa only [iteratedDeriv_one] using abs_iteratedDeriv_smoothTransition_le 1 u

/-- Second-derivative bound
`|deriv (deriv Real.smoothTransition) u| ≤ smoothSwitchDerivBound 2`. -/
theorem abs_deriv_deriv_smoothTransition_le (u : ℝ) :
    |deriv (deriv Real.smoothTransition) u| ≤ smoothSwitchDerivBound 2 := by
  have h2 : deriv (deriv Real.smoothTransition) u = iteratedDeriv 2 Real.smoothTransition u := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2]
  exact abs_iteratedDeriv_smoothTransition_le 2 u

end SmoothSwitch

/-! ### 2. Smooth Transition `smoothStep` -/

section SmoothStep

/-- Smooth transition $S(t; t_0, t_1) := S((t - t_0)/(t_1 - t_0))$ switching from `0` on
`(-∞, t₀]` to `1` on `[t₁, ∞)` for `t₀ < t₁`. -/
def smoothStep (t₀ t₁ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - t₀) / (t₁ - t₀))

/-- Definitional expansion of `smoothStep`. -/
theorem smoothStep_def (t₀ t₁ t : ℝ) :
    smoothStep t₀ t₁ t = Real.smoothTransition ((t - t₀) / (t₁ - t₀)) := by
  rw [smoothStep]

/-- `smoothStep t₀ t₁` is `C^∞` (and `C^n` for every `n : ℕ∞`) on `ℝ`. -/
@[fun_prop]
theorem contDiff_smoothStep (t₀ t₁ : ℝ) {n : ℕ∞} : ContDiff ℝ n (smoothStep t₀ t₁) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (t₁ - t₀))

/-- `smoothStep t₀ t₁ t = 0` for `t ≤ t₀` when `t₀ < t₁`. -/
theorem smoothStep_eq_zero_of_le {t₀ t₁ : ℝ} (h : t₀ < t₁) {t : ℝ} (ht : t ≤ t₀) :
    smoothStep t₀ t₁ t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr h).le)

/-- `smoothStep t₀ t₁ t = 1` for `t₁ ≤ t` when `t₀ < t₁`. -/
theorem smoothStep_eq_one_of_ge {t₀ t₁ : ℝ} (h : t₀ < t₁) {t : ℝ} (ht : t₁ ≤ t) :
    smoothStep t₀ t₁ t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr h)).mpr (by linarith))

/-- `smoothStep t₀ t₁ t ∈ [0, 1]` for all `t₀, t₁, t : ℝ`. -/
theorem smoothStep_mem_Icc (t₀ t₁ t : ℝ) : smoothStep t₀ t₁ t ∈ Set.Icc (0 : ℝ) 1 :=
  smoothTransition_mem_Icc _

/-- `0 ≤ smoothStep t₀ t₁ t` for all `t₀, t₁, t : ℝ`. -/
theorem smoothStep_nonneg (t₀ t₁ t : ℝ) : 0 ≤ smoothStep t₀ t₁ t :=
  Real.smoothTransition.nonneg _

/-- `smoothStep t₀ t₁ t ≤ 1` for all `t₀, t₁, t : ℝ`. -/
theorem smoothStep_le_one (t₀ t₁ t : ℝ) : smoothStep t₀ t₁ t ≤ 1 :=
  Real.smoothTransition.le_one _

/-- For `t₀ < t₁`, `smoothStep t₀ t₁` is monotone on `ℝ`. -/
theorem smoothStep_monotone {t₀ t₁ : ℝ} (h : t₀ < t₁) : Monotone (smoothStep t₀ t₁) :=
  fun _ _ hab ↦ Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right hab t₀) (sub_pos.mpr h).le)

/-- Exact chain-rule formula for all `m`-th derivatives of `smoothStep t₀ t₁` when `t₀ < t₁`. -/
theorem iteratedDeriv_smoothStep {t₀ t₁ : ℝ} (h : t₀ < t₁) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (smoothStep t₀ t₁) t =
      (t₁ - t₀)⁻¹ ^ m * iteratedDeriv m Real.smoothTransition ((t - t₀) / (t₁ - t₀)) := by
  have hstep : smoothStep t₀ t₁ =
      fun x ↦ (fun y ↦ Real.smoothTransition (y - t₀ / (t₁ - t₀))) ((t₁ - t₀)⁻¹ * x) := by
    ext x
    rw [smoothStep_def]
    congr 1
    field_simp [(sub_pos.mpr h).ne']
  have hcd : ContDiff ℝ m (fun y : ℝ ↦ Real.smoothTransition (y - t₀ / (t₁ - t₀))) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  rw [hstep, iteratedDeriv_comp_const_mul hcd (t₁ - t₀)⁻¹]
  have hshift := congrFun (iteratedDeriv_comp_sub_const m Real.smoothTransition (t₀ / (t₁ - t₀)))
    ((t₁ - t₀)⁻¹ * t)
  change (t₁ - t₀)⁻¹ ^ m *
      iteratedDeriv m (fun y ↦ Real.smoothTransition (y - t₀ / (t₁ - t₀))) ((t₁ - t₀)⁻¹ * t) =
    (t₁ - t₀)⁻¹ ^ m * iteratedDeriv m Real.smoothTransition ((t - t₀) / (t₁ - t₀))
  rw [hshift]
  congr 2
  field_simp [(sub_pos.mpr h).ne']

/-- Every positive-order derivative of `smoothStep t₀ t₁` vanishes outside `(t₀, t₁)` when
`t₀ < t₁`. -/
theorem iteratedDeriv_smoothStep_eq_zero_of_not_mem_Ioo {t₀ t₁ : ℝ} (h : t₀ < t₁) {m : ℕ}
    (hm : 1 ≤ m) {t : ℝ} (ht : t ∉ Set.Ioo t₀ t₁) :
    iteratedDeriv m (smoothStep t₀ t₁) t = 0 := by
  rw [iteratedDeriv_smoothStep h m t]
  have hu : (t - t₀) / (t₁ - t₀) ∉ Set.Ioo (0 : ℝ) 1 := by
    intro hu'
    apply ht
    have hpos : 0 < t₁ - t₀ := sub_pos.mpr h
    refine ⟨?_, ?_⟩
    · have := (lt_div_iff₀ hpos).mp hu'.1
      linarith
    · have := (div_lt_one hpos).mp hu'.2
      linarith
  rw [iteratedDeriv_smoothTransition_eq_zero_of_not_mem_Ioo hm hu, mul_zero]

/-- Pointwise bound on the `m`-th derivative of `smoothStep t₀ t₁` when `t₀ < t₁`:
`|iteratedDeriv m (smoothStep t₀ t₁) t| ≤ smoothSwitchDerivBound m / (t₁ - t₀) ^ m`. -/
theorem abs_iteratedDeriv_smoothStep_le {t₀ t₁ : ℝ} (h : t₀ < t₁) (m : ℕ) (t : ℝ) :
    |iteratedDeriv m (smoothStep t₀ t₁) t| ≤ smoothSwitchDerivBound m / (t₁ - t₀) ^ m := by
  rw [iteratedDeriv_smoothStep h m t, abs_mul, abs_pow,
    abs_of_nonneg (inv_nonneg.mpr (sub_pos.mpr h).le), inv_pow, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (abs_iteratedDeriv_smoothTransition_le m _)
    (pow_nonneg (sub_pos.mpr h).le m)

/-- Exact $L^\infty$ norm of the `m`-th derivative of `smoothStep t₀ t₁` when `t₀ < t₁`. -/
theorem sSup_abs_iteratedDeriv_smoothStep {t₀ t₁ : ℝ} (h : t₀ < t₁) (m : ℕ) :
    sSup (Set.range fun t ↦ |iteratedDeriv m (smoothStep t₀ t₁) t|) =
      smoothSwitchDerivBound m / (t₁ - t₀) ^ m := by
  have hden : 0 < (t₁ - t₀) ^ m := pow_pos (sub_pos.mpr h) m
  have hrange : (Set.range fun t ↦ |iteratedDeriv m (smoothStep t₀ t₁) t|) =
      (fun r ↦ r / (t₁ - t₀) ^ m) ''
        (Set.range fun u ↦ |iteratedDeriv m Real.smoothTransition u|) := by
    ext y
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨|iteratedDeriv m Real.smoothTransition ((t - t₀) / (t₁ - t₀))|,
        ⟨(t - t₀) / (t₁ - t₀), rfl⟩, ?_⟩
      rw [iteratedDeriv_smoothStep h m t, abs_mul, abs_pow,
        abs_of_nonneg (inv_nonneg.mpr (sub_pos.mpr h).le), inv_pow, div_eq_inv_mul]
    · rintro ⟨r, ⟨u, rfl⟩, rfl⟩
      refine ⟨t₀ + (t₁ - t₀) * u, ?_⟩
      have hu : (t₀ + (t₁ - t₀) * u - t₀) / (t₁ - t₀) = u := by
        field_simp [(sub_pos.mpr h).ne']
        ring
      rw [iteratedDeriv_smoothStep h m _, hu, abs_mul, abs_pow,
        abs_of_nonneg (inv_nonneg.mpr (sub_pos.mpr h).le), inv_pow, div_eq_inv_mul]
  rw [hrange, smoothSwitchDerivBound_def]
  have hb : BddAbove (Set.range fun u ↦ |iteratedDeriv m Real.smoothTransition u|) :=
    bddAbove_range_abs_iteratedDeriv_smoothTransition m
  have hne : (Set.range fun u ↦ |iteratedDeriv m Real.smoothTransition u|).Nonempty := ⟨_, ⟨0, rfl⟩⟩
  have himg_ne : ((fun r ↦ r / (t₁ - t₀) ^ m) ''
      Set.range fun u ↦ |iteratedDeriv m Real.smoothTransition u|).Nonempty := hne.image _
  have himg_bd : BddAbove ((fun r ↦ r / (t₁ - t₀) ^ m) ''
      Set.range fun u ↦ |iteratedDeriv m Real.smoothTransition u|) := by
    obtain ⟨M, hM⟩ := hb
    refine ⟨M / (t₁ - t₀) ^ m, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact div_le_div_of_nonneg_right (hM hr) hden.le
  apply le_antisymm
  · refine csSup_le himg_ne ?_
    rintro _ ⟨r, hr, rfl⟩
    exact div_le_div_of_nonneg_right (le_csSup hb hr) hden.le
  · rw [div_le_iff₀ hden]
    refine csSup_le hne ?_
    intro r hr
    rw [← div_le_iff₀ hden]
    exact le_csSup himg_bd ⟨r, hr, rfl⟩

/-- First derivative formula for `smoothStep t₀ t₁` when `t₀ < t₁`. -/
theorem deriv_smoothStep {t₀ t₁ : ℝ} (h : t₀ < t₁) (t : ℝ) :
    deriv (smoothStep t₀ t₁) t =
      (t₁ - t₀)⁻¹ * deriv Real.smoothTransition ((t - t₀) / (t₁ - t₀)) := by
  simpa only [iteratedDeriv_one, pow_one] using iteratedDeriv_smoothStep h 1 t

/-- Pointwise first-derivative bound for `smoothStep t₀ t₁` when `t₀ < t₁`. -/
theorem abs_deriv_smoothStep_le {t₀ t₁ : ℝ} (h : t₀ < t₁) (t : ℝ) :
    |deriv (smoothStep t₀ t₁) t| ≤ smoothSwitchDerivBound 1 / (t₁ - t₀) := by
  simpa only [iteratedDeriv_one, pow_one] using abs_iteratedDeriv_smoothStep_le h 1 t

/-- Pointwise second-derivative bound for `smoothStep t₀ t₁` when `t₀ < t₁`. -/
theorem abs_deriv_deriv_smoothStep_le {t₀ t₁ : ℝ} (h : t₀ < t₁) (t : ℝ) :
    |deriv (deriv (smoothStep t₀ t₁)) t| ≤ smoothSwitchDerivBound 2 / (t₁ - t₀) ^ 2 := by
  have h2 : deriv (deriv (smoothStep t₀ t₁)) t = iteratedDeriv 2 (smoothStep t₀ t₁) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2]
  exact abs_iteratedDeriv_smoothStep_le h 2 t

/-- Transition integral of `smoothStep t₀ t₁` over `[t₀, t₁]` when `t₀ < t₁`:
`∫ t in t₀..t₁, smoothStep t₀ t₁ t = (t₁ - t₀) / 2`. -/
theorem integral_smoothStep {t₀ t₁ : ℝ} (h : t₀ < t₁) :
    ∫ t in t₀..t₁, smoothStep t₀ t₁ t = (t₁ - t₀) / 2 := by
  have hne : t₁ - t₀ ≠ 0 := (sub_pos.mpr h).ne'
  simp only [smoothStep]
  have hcomp := intervalIntegral.integral_comp_div_sub Real.smoothTransition hne (t₀ / (t₁ - t₀))
    (a := t₀) (b := t₁)
  simp only [← sub_div, sub_self, div_self hne] at hcomp
  rw [hcomp, smul_eq_mul, integral_smoothTransition_Icc]
  ring

/-- Reversed transition cap integral over `[0, t₁]` for `0 ≤ t₀ < t₁`:
`∫ t in (0 : ℝ)..t₁, (1 - smoothStep t₀ t₁ t) = (t₀ + t₁) / 2`. -/
theorem integral_one_sub_smoothStep {t₀ t₁ : ℝ} (h₀ : 0 ≤ t₀) (h : t₀ < t₁) :
    ∫ t in (0 : ℝ)..t₁, (1 - smoothStep t₀ t₁ t) = (t₀ + t₁) / 2 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ 1 - smoothStep t₀ t₁ t) volume a b :=
    fun a b ↦
      (continuous_const.sub (contDiff_smoothStep t₀ t₁ (n := 0)).continuous).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 t₀) (hint t₀ t₁)]
  have hleft : ∫ t in (0 : ℝ)..t₀, (1 - smoothStep t₀ t₁ t) = t₀ := by
    have hcongr : EqOn (fun t ↦ 1 - smoothStep t₀ t₁ t) (fun _ ↦ (1 : ℝ)) [[(0 : ℝ), t₀]] := by
      intro t ht
      rw [uIcc_of_le h₀] at ht
      dsimp only
      rw [smoothStep_eq_zero_of_le h ht.2, sub_zero]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hright : ∫ t in t₀..t₁, (1 - smoothStep t₀ t₁ t) = (t₁ - t₀) / 2 := by
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume t₀ t₁ :=
      continuous_const.intervalIntegrable t₀ t₁
    have h2 : IntervalIntegrable (smoothStep t₀ t₁) volume t₀ t₁ :=
      (contDiff_smoothStep t₀ t₁ (n := 0)).continuous.intervalIntegrable t₀ t₁
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const, smul_eq_mul,
      integral_smoothStep h]
    ring
  rw [hleft, hright]
  ring

end SmoothStep

/-! ### 3. Smooth Window `smoothWindow` -/

section SmoothWindow

/-- Smooth localized window $\Pi(t; t_0, t_1, t_2, t_3) := S(t; t_0, t_1) - S(t; t_2, t_3)$
ramping from `0` to `1` on `[t₀, t₁]`, equalling `1` on `[t₁, t₂]`, and ramping back to `0` on
`[t₂, t₃]`. -/
def smoothWindow (t₀ t₁ t₂ t₃ t : ℝ) : ℝ :=
  smoothStep t₀ t₁ t - smoothStep t₂ t₃ t

/-- Definitional expansion of `smoothWindow`. -/
theorem smoothWindow_def (t₀ t₁ t₂ t₃ t : ℝ) :
    smoothWindow t₀ t₁ t₂ t₃ t = smoothStep t₀ t₁ t - smoothStep t₂ t₃ t := by
  rw [smoothWindow]

/-- `smoothWindow t₀ t₁ t₂ t₃` is `C^∞` (and `C^n` for every `n : ℕ∞`) on `ℝ`. -/
@[fun_prop]
theorem contDiff_smoothWindow (t₀ t₁ t₂ t₃ : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (smoothWindow t₀ t₁ t₂ t₃) :=
  (contDiff_smoothStep t₀ t₁).sub (contDiff_smoothStep t₂ t₃)

/-- `smoothWindow t₀ t₁ t₂ t₃ t ∈ [0, 1]` when `t₀ < t₁`, `t₁ ≤ t₂`, and `t₂ < t₃`. -/
theorem smoothWindow_mem_Icc {t₀ t₁ t₂ t₃ : ℝ} (h₀₁ : t₀ < t₁) (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ < t₃)
    (t : ℝ) : smoothWindow t₀ t₁ t₂ t₃ t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [smoothWindow_def]
  rcases le_total t t₁ with ht₁ | ht₁
  · have ht₂ : t ≤ t₂ := ht₁.trans h₁₂
    rw [smoothStep_eq_zero_of_le h₂₃ ht₂, sub_zero]
    exact smoothStep_mem_Icc t₀ t₁ t
  · rw [smoothStep_eq_one_of_ge h₀₁ ht₁]
    exact ⟨sub_nonneg.mpr (smoothStep_le_one t₂ t₃ t),
      sub_le_self 1 (smoothStep_nonneg t₂ t₃ t)⟩

/-- `0 ≤ smoothWindow t₀ t₁ t₂ t₃ t` when `t₀ < t₁`, `t₁ ≤ t₂`, and `t₂ < t₃`. -/
theorem smoothWindow_nonneg {t₀ t₁ t₂ t₃ : ℝ} (h₀₁ : t₀ < t₁) (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ < t₃)
    (t : ℝ) : 0 ≤ smoothWindow t₀ t₁ t₂ t₃ t :=
  (smoothWindow_mem_Icc h₀₁ h₁₂ h₂₃ t).1

/-- `smoothWindow t₀ t₁ t₂ t₃ t ≤ 1` when `t₀ < t₁`, `t₁ ≤ t₂`, and `t₂ < t₃`. -/
theorem smoothWindow_le_one {t₀ t₁ t₂ t₃ : ℝ} (h₀₁ : t₀ < t₁) (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ < t₃)
    (t : ℝ) : smoothWindow t₀ t₁ t₂ t₃ t ≤ 1 :=
  (smoothWindow_mem_Icc h₀₁ h₁₂ h₂₃ t).2

/-- `smoothWindow t₀ t₁ t₂ t₃ t = 1` on the plateau `[t₁, t₂]` when `t₀ < t₁` and `t₂ < t₃`. -/
theorem smoothWindow_eq_one_of_mem_Icc {t₀ t₁ t₂ t₃ : ℝ} (h₀₁ : t₀ < t₁) (h₂₃ : t₂ < t₃)
    {t : ℝ} (ht : t ∈ Set.Icc t₁ t₂) : smoothWindow t₀ t₁ t₂ t₃ t = 1 := by
  rw [smoothWindow_def, smoothStep_eq_one_of_ge h₀₁ ht.1, smoothStep_eq_zero_of_le h₂₃ ht.2,
    sub_zero]

/-- `smoothWindow t₀ t₁ t₂ t₃ t = 0` for `t ≤ t₀` when `t₀ < t₁ ≤ t₂ < t₃`. -/
theorem smoothWindow_eq_zero_of_le {t₀ t₁ t₂ t₃ : ℝ} (h₀₁ : t₀ < t₁) (h₁₂ : t₁ ≤ t₂)
    (h₂₃ : t₂ < t₃) {t : ℝ} (ht : t ≤ t₀) : smoothWindow t₀ t₁ t₂ t₃ t = 0 := by
  rw [smoothWindow_def, smoothStep_eq_zero_of_le h₀₁ ht,
    smoothStep_eq_zero_of_le h₂₃ (ht.trans (h₀₁.le.trans h₁₂)), sub_self]

/-- `smoothWindow t₀ t₁ t₂ t₃ t = 0` for `t₃ ≤ t` when `t₀ < t₁ ≤ t₂ < t₃`. -/
theorem smoothWindow_eq_zero_of_ge {t₀ t₁ t₂ t₃ : ℝ} (h₀₁ : t₀ < t₁) (h₁₂ : t₁ ≤ t₂)
    (h₂₃ : t₂ < t₃) {t : ℝ} (ht : t₃ ≤ t) : smoothWindow t₀ t₁ t₂ t₃ t = 0 := by
  rw [smoothWindow_def, smoothStep_eq_one_of_ge h₀₁ ((h₁₂.trans h₂₃.le).trans ht),
    smoothStep_eq_one_of_ge h₂₃ ht, sub_self]

/-- `smoothWindow t₀ t₁ t₂ t₃ t = 0` outside `(t₀, t₃)` when `t₀ < t₁ ≤ t₂ < t₃`. -/
theorem smoothWindow_eq_zero_of_not_mem_Ioo {t₀ t₁ t₂ t₃ : ℝ} (h₀₁ : t₀ < t₁) (h₁₂ : t₁ ≤ t₂)
    (h₂₃ : t₂ < t₃) {t : ℝ} (ht : t ∉ Set.Ioo t₀ t₃) :
    smoothWindow t₀ t₁ t₂ t₃ t = 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
  rcases ht with ht0 | ht3
  · exact smoothWindow_eq_zero_of_le h₀₁ h₁₂ h₂₃ ht0
  · exact smoothWindow_eq_zero_of_ge h₀₁ h₁₂ h₂₃ ht3

private lemma iteratedDeriv_smoothWindow_eq_sub (t₀ t₁ t₂ t₃ : ℝ) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (smoothWindow t₀ t₁ t₂ t₃) t =
      iteratedDeriv m (smoothStep t₀ t₁) t - iteratedDeriv m (smoothStep t₂ t₃) t := by
  have heq : smoothWindow t₀ t₁ t₂ t₃ = smoothStep t₀ t₁ - smoothStep t₂ t₃ :=
    funext fun x ↦ smoothWindow_def t₀ t₁ t₂ t₃ x
  rw [heq]
  exact iteratedDeriv_sub (contDiff_smoothStep t₀ t₁ (n := (m : ℕ∞))).contDiffAt
    (contDiff_smoothStep t₂ t₃ (n := (m : ℕ∞))).contDiffAt

/-- Every positive-order derivative of `smoothWindow t₀ t₁ t₂ t₃` vanishes outside
`(t₀, t₁) ∪ (t₂, t₃)`. -/
theorem iteratedDeriv_smoothWindow_eq_zero {t₀ t₁ t₂ t₃ : ℝ} (h₀₁ : t₀ < t₁)
    (h₂₃ : t₂ < t₃) {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∉ Set.Ioo t₀ t₁ ∪ Set.Ioo t₂ t₃) :
    iteratedDeriv m (smoothWindow t₀ t₁ t₂ t₃) t = 0 := by
  rw [mem_union, not_or] at ht
  rw [iteratedDeriv_smoothWindow_eq_sub,
    iteratedDeriv_smoothStep_eq_zero_of_not_mem_Ioo h₀₁ hm ht.1,
    iteratedDeriv_smoothStep_eq_zero_of_not_mem_Ioo h₂₃ hm ht.2, sub_self]

/-- Pointwise bound on the `m`-th derivative (`m ≥ 1`) of `smoothWindow t₀ t₁ t₂ t₃`:
`|iteratedDeriv m (smoothWindow t₀ t₁ t₂ t₃) t| ≤
  smoothSwitchDerivBound m / (min (t₁ - t₀) (t₃ - t₂)) ^ m`. -/
theorem abs_iteratedDeriv_smoothWindow_le {t₀ t₁ t₂ t₃ : ℝ} (h₀₁ : t₀ < t₁) (h₁₂ : t₁ ≤ t₂)
    (h₂₃ : t₂ < t₃) {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    |iteratedDeriv m (smoothWindow t₀ t₁ t₂ t₃) t| ≤
      smoothSwitchDerivBound m / (min (t₁ - t₀) (t₃ - t₂)) ^ m := by
  have hmin_pos : 0 < min (t₁ - t₀) (t₃ - t₂) := lt_min (sub_pos.mpr h₀₁) (sub_pos.mpr h₂₃)
  have hmin_pow : 0 < (min (t₁ - t₀) (t₃ - t₂)) ^ m := pow_pos hmin_pos m
  have hC : 0 ≤ smoothSwitchDerivBound m := smoothSwitchDerivBound_nonneg m
  rw [iteratedDeriv_smoothWindow_eq_sub]
  by_cases ht1 : t ∈ Set.Ioo t₀ t₁
  · have ht2 : t ∉ Set.Ioo t₂ t₃ := fun h ↦ by linarith [ht1.2, h.1, h₁₂]
    rw [iteratedDeriv_smoothStep_eq_zero_of_not_mem_Ioo h₂₃ hm ht2, sub_zero]
    refine (abs_iteratedDeriv_smoothStep_le h₀₁ m t).trans ?_
    exact div_le_div_of_nonneg_left hC hmin_pow
      (pow_le_pow_left₀ hmin_pos.le (min_le_left _ _) m)
  · rw [iteratedDeriv_smoothStep_eq_zero_of_not_mem_Ioo h₀₁ hm ht1, zero_sub, abs_neg]
    refine (abs_iteratedDeriv_smoothStep_le h₂₃ m t).trans ?_
    exact div_le_div_of_nonneg_left hC hmin_pow
      (pow_le_pow_left₀ hmin_pos.le (min_le_right _ _) m)

/-- Total mass of `smoothWindow t₀ t₁ t₂ t₃` over `[t₀, t₃]` when `t₀ < t₁ ≤ t₂ < t₃`:
`∫ t in t₀..t₃, smoothWindow t₀ t₁ t₂ t₃ t = (t₂ + t₃) / 2 - (t₀ + t₁) / 2`. -/
theorem integral_smoothWindow_Icc {t₀ t₁ t₂ t₃ : ℝ} (h₀₁ : t₀ < t₁) (h₁₂ : t₁ ≤ t₂)
    (h₂₃ : t₂ < t₃) :
    ∫ t in t₀..t₃, smoothWindow t₀ t₁ t₂ t₃ t = (t₂ + t₃) / 2 - (t₀ + t₁) / 2 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (smoothWindow t₀ t₁ t₂ t₃) volume a b :=
    fun a b ↦ (contDiff_smoothWindow t₀ t₁ t₂ t₃ (n := 0)).continuous.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint t₀ t₁) (hint t₁ t₃),
    ← intervalIntegral.integral_add_adjacent_intervals (hint t₁ t₂) (hint t₂ t₃)]
  have h1 : ∫ t in t₀..t₁, smoothWindow t₀ t₁ t₂ t₃ t = (t₁ - t₀) / 2 := by
    have hc : EqOn (smoothWindow t₀ t₁ t₂ t₃) (smoothStep t₀ t₁) [[t₀, t₁]] := by
      intro t ht
      rw [uIcc_of_le h₀₁.le] at ht
      rw [smoothWindow_def, smoothStep_eq_zero_of_le h₂₃ (ht.2.trans h₁₂), sub_zero]
    rw [intervalIntegral.integral_congr hc, integral_smoothStep h₀₁]
  have h2 : ∫ t in t₁..t₂, smoothWindow t₀ t₁ t₂ t₃ t = t₂ - t₁ := by
    have hc : EqOn (smoothWindow t₀ t₁ t₂ t₃) (fun _ ↦ (1 : ℝ)) [[t₁, t₂]] := by
      intro t ht
      rw [uIcc_of_le h₁₂] at ht
      exact smoothWindow_eq_one_of_mem_Icc h₀₁ h₂₃ ht
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have h3 : ∫ t in t₂..t₃, smoothWindow t₀ t₁ t₂ t₃ t = (t₃ - t₂) / 2 := by
    have hc : EqOn (smoothWindow t₀ t₁ t₂ t₃) (fun t ↦ 1 - smoothStep t₂ t₃ t) [[t₂, t₃]] := by
      intro t ht
      rw [uIcc_of_le h₂₃.le] at ht
      rw [smoothWindow_def, smoothStep_eq_one_of_ge h₀₁ (h₁₂.trans ht.1)]
    rw [intervalIntegral.integral_congr hc]
    have h1i : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume t₂ t₃ :=
      continuous_const.intervalIntegrable t₂ t₃
    have h2i : IntervalIntegrable (smoothStep t₂ t₃) volume t₂ t₃ :=
      (contDiff_smoothStep t₂ t₃ (n := 0)).continuous.intervalIntegrable t₂ t₃
    rw [intervalIntegral.integral_sub h1i h2i, intervalIntegral.integral_const, smul_eq_mul,
      integral_smoothStep h₂₃]
    ring
  rw [h1, h2, h3]
  ring

/-- Global mass of `smoothWindow t₀ t₁ t₂ t₃` on `ℝ` when `t₀ < t₁ ≤ t₂ < t₃`:
`∫ t, smoothWindow t₀ t₁ t₂ t₃ t = (t₂ + t₃) / 2 - (t₀ + t₁) / 2`. -/
theorem integral_smoothWindow {t₀ t₁ t₂ t₃ : ℝ} (h₀₁ : t₀ < t₁) (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ < t₃) :
    ∫ t, smoothWindow t₀ t₁ t₂ t₃ t = (t₂ + t₃) / 2 - (t₀ + t₁) / 2 := by
  have hsupp : Function.support (smoothWindow t₀ t₁ t₂ t₃) ⊆ Set.Ioc t₀ t₃ := by
    intro t ht
    by_contra hnot
    by_cases hle : t ≤ t₀
    · exact ht (smoothWindow_eq_zero_of_le h₀₁ h₁₂ h₂₃ hle)
    · have hgt : t₃ < t := by
        rw [mem_Ioc, not_and_or, not_lt, not_le] at hnot
        rcases hnot with h1 | h2
        · exact absurd h1 hle
        · exact h2
      exact ht (smoothWindow_eq_zero_of_ge h₀₁ h₁₂ h₂₃ hgt.le)
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp,
    integral_smoothWindow_Icc h₀₁ h₁₂ h₂₃]

/-- Reflection symmetry of the symmetric spike window (`t₁ = t₂`, `Δ > 0`):
`smoothWindow (t₁ - Δ) t₁ t₁ (t₁ + Δ) (t₁ + u) = smoothWindow (t₁ - Δ) t₁ t₁ (t₁ + Δ) (t₁ - u)`. -/
theorem smoothWindow_spike_symm {t₁ Δ : ℝ} (hΔ : 0 < Δ) (u : ℝ) :
    smoothWindow (t₁ - Δ) t₁ t₁ (t₁ + Δ) (t₁ + u) =
      smoothWindow (t₁ - Δ) t₁ t₁ (t₁ + Δ) (t₁ - u) := by
  have h01 : t₁ - Δ < t₁ := sub_lt_self t₁ hΔ
  have h23 : t₁ < t₁ + Δ := lt_add_of_pos_right t₁ hΔ
  wlog hu : 0 ≤ u generalizing u
  · have hsym := this (-u) (neg_nonneg.mpr (le_of_not_ge hu))
    simpa [sub_neg_eq_add, sub_eq_add_neg] using hsym.symm
  rw [smoothWindow_def, smoothWindow_def]
  rw [smoothStep_eq_one_of_ge h01 (le_add_of_nonneg_right hu)]
  rw [smoothStep_eq_zero_of_le h23 (sub_le_self t₁ hu)]
  rw [sub_zero, smoothStep_def, smoothStep_def]
  have h1 : (t₁ + u - t₁) / (t₁ + Δ - t₁) = u / Δ := by ring
  have h2 : (t₁ - u - (t₁ - Δ)) / (t₁ - (t₁ - Δ)) = 1 - u / Δ := by
    field_simp [hΔ.ne']
    ring
  rw [h1, h2, smoothTransition_symm]

/-- Global mass of the symmetric spike window centered at `t₁` of half-width `Δ > 0`. -/
theorem integral_smoothWindow_spike {t₁ Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ t, smoothWindow (t₁ - Δ) t₁ t₁ (t₁ + Δ) t = Δ := by
  rw [integral_smoothWindow (sub_lt_self t₁ hΔ) le_rfl (lt_add_of_pos_right t₁ hΔ)]
  ring

/-- Interval mass of the symmetric spike window over `[t₁ - Δ, t₁ + Δ]` for `Δ > 0`. -/
theorem integral_smoothWindow_spike_Icc {t₁ Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ t in (t₁ - Δ)..(t₁ + Δ), smoothWindow (t₁ - Δ) t₁ t₁ (t₁ + Δ) t = Δ := by
  rw [integral_smoothWindow_Icc (sub_lt_self t₁ hΔ) le_rfl (lt_add_of_pos_right t₁ hΔ)]
  ring

/-- First moment (centroid) of the symmetric spike window over `[t₁ - Δ, t₁ + Δ]` for `Δ > 0`. -/
theorem integral_mul_smoothWindow_spike_Icc {t₁ Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ t in (t₁ - Δ)..(t₁ + Δ), t * smoothWindow (t₁ - Δ) t₁ t₁ (t₁ + Δ) t = t₁ * Δ := by
  let w : ℝ → ℝ := smoothWindow (t₁ - Δ) t₁ t₁ (t₁ + Δ)
  have hw_cont : Continuous w :=
    (contDiff_smoothWindow (t₁ - Δ) t₁ t₁ (t₁ + Δ) (n := 0)).continuous
  have hi_w : IntervalIntegrable w volume (t₁ - Δ) (t₁ + Δ) :=
    hw_cont.intervalIntegrable _ _
  have hdecomp : (fun t ↦ t * w t) = fun t ↦ t₁ * w t + (t - t₁) * w t := funext fun t ↦ by ring
  have h1 : ∫ t in (t₁ - Δ)..(t₁ + Δ), t₁ * w t = t₁ * Δ := by
    rw [intervalIntegral.integral_const_mul, integral_smoothWindow_spike_Icc hΔ]
  have h2_shift : ∫ t in (t₁ - Δ)..(t₁ + Δ), (t - t₁) * w t =
      ∫ u in (-Δ)..Δ, u * w (t₁ + u) := by
    have hcomp := intervalIntegral.integral_comp_add_left (fun t ↦ (t - t₁) * w t) t₁
      (a := -Δ) (b := Δ)
    simp only [add_sub_cancel_left] at hcomp
    rw [hcomp]
    congr 1
  have h2_even : ∫ u in (-Δ)..Δ, u * w (t₁ + u) = 0 := by
    have hneg := intervalIntegral.integral_comp_neg (fun u ↦ u * w (t₁ + u)) (a := -Δ) (b := Δ)
    have hsimp : (fun u ↦ -u * w (t₁ + -u)) = fun u ↦ -(u * w (t₁ + u)) := by
      ext u
      have hsym : w (t₁ + -u) = w (t₁ + u) := by
        dsimp only [w]
        rw [← sub_eq_add_neg, ← smoothWindow_spike_symm hΔ u]
      rw [hsym]
      ring
    simp only [neg_neg, hsimp, intervalIntegral.integral_neg] at hneg
    linarith
  have hi1 : IntervalIntegrable (fun t ↦ t₁ * w t) volume (t₁ - Δ) (t₁ + Δ) :=
    hi_w.const_mul t₁
  have hi2 : IntervalIntegrable (fun t ↦ (t - t₁) * w t) volume (t₁ - Δ) (t₁ + Δ) :=
    ((continuous_id.sub continuous_const).mul hw_cont).intervalIntegrable _ _
  have hadd := intervalIntegral.integral_add hi1 hi2
  change ∫ t in (t₁ - Δ)..(t₁ + Δ), (t₁ * w t + (t - t₁) * w t) =
      (∫ t in (t₁ - Δ)..(t₁ + Δ), t₁ * w t) + ∫ t in (t₁ - Δ)..(t₁ + Δ), (t - t₁) * w t at hadd
  rw [hdecomp, hadd, h1, h2_shift, h2_even, add_zero]

/-- Global first moment (centroid) of the symmetric spike window on `ℝ` for `Δ > 0`. -/
theorem integral_mul_smoothWindow_spike {t₁ Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ t, t * smoothWindow (t₁ - Δ) t₁ t₁ (t₁ + Δ) t = t₁ * Δ := by
  have h01 : t₁ - Δ < t₁ := sub_lt_self t₁ hΔ
  have h23 : t₁ < t₁ + Δ := lt_add_of_pos_right t₁ hΔ
  have hsupp : Function.support (fun t ↦ t * smoothWindow (t₁ - Δ) t₁ t₁ (t₁ + Δ) t) ⊆
      Set.Ioc (t₁ - Δ) (t₁ + Δ) := by
    intro t ht
    by_contra hnot
    apply ht
    dsimp only
    by_cases hle : t ≤ t₁ - Δ
    · rw [smoothWindow_eq_zero_of_le h01 le_rfl h23 hle, mul_zero]
    · have hgt : t₁ + Δ < t := by
        rw [mem_Ioc, not_and_or, not_lt, not_le] at hnot
        rcases hnot with h1 | h2
        · exact absurd h1 hle
        · exact h2
      rw [smoothWindow_eq_zero_of_ge h01 le_rfl h23 hgt.le, mul_zero]
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp,
    integral_mul_smoothWindow_spike_Icc hΔ]

/-- First-derivative bound for `smoothWindow t₀ t₁ t₂ t₃` (`t₀ < t₁ ≤ t₂ < t₃`). -/
theorem abs_deriv_smoothWindow_le {t₀ t₁ t₂ t₃ : ℝ} (h₀₁ : t₀ < t₁) (h₁₂ : t₁ ≤ t₂)
    (h₂₃ : t₂ < t₃) (t : ℝ) :
    |deriv (smoothWindow t₀ t₁ t₂ t₃) t| ≤
      smoothSwitchDerivBound 1 / min (t₁ - t₀) (t₃ - t₂) := by
  simpa only [iteratedDeriv_one, pow_one] using
    abs_iteratedDeriv_smoothWindow_le h₀₁ h₁₂ h₂₃ le_rfl t

/-- Second-derivative bound for `smoothWindow t₀ t₁ t₂ t₃` (`t₀ < t₁ ≤ t₂ < t₃`). -/
theorem abs_deriv_deriv_smoothWindow_le {t₀ t₁ t₂ t₃ : ℝ} (h₀₁ : t₀ < t₁) (h₁₂ : t₁ ≤ t₂)
    (h₂₃ : t₂ < t₃) (t : ℝ) :
    |deriv (deriv (smoothWindow t₀ t₁ t₂ t₃)) t| ≤
      smoothSwitchDerivBound 2 / (min (t₁ - t₀) (t₃ - t₂)) ^ 2 := by
  have h2 : deriv (deriv (smoothWindow t₀ t₁ t₂ t₃)) t =
      iteratedDeriv 2 (smoothWindow t₀ t₁ t₂ t₃) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2]
  exact abs_iteratedDeriv_smoothWindow_le h₀₁ h₁₂ h₂₃ (by decide) t

end SmoothWindow

end

end Papers.arxiv_2609_09686
