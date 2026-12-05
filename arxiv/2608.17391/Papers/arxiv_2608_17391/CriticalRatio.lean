module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abd AlRahman R. AlMomani,
"Scale Partitioning by Incremental Nested Entropy: A Measure-Oriented Theory of Multiscale
Structure", arXiv:2608.17391 (v1), https://arxiv.org/abs/2608.17391.
Original paper copyright (c) 2026 Abd AlRahman R. AlMomani, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Entropy-Effective Critical Ratio and Finite-Size Asymptotics

Analytic theory of the one-step Shannon entropy balance function
`criticalBalanceFun x ρ = ρ * Real.log ρ - (x + ρ) * Real.log (1 + ρ / x)`, its unique critical
root `criticalRatio x > 1` for effective prefix size `1 < x`, the finite-size approach of
`criticalRatio x` from above to `e = Real.exp 1` with first-order correction
`e + e ^ 2 / (2 * x) + O(x ^ (-2))`, and the binary-entropy-per-mass slope `binEntropySlope`.

## Main declarations

- `InformationTheory.criticalBalanceFun`: critical balance function
  `F_x(ρ) = ρ ln ρ - (x + ρ) ln(1 + ρ / x)`.
- `InformationTheory.hasDerivAt_criticalBalanceFun`,
  `InformationTheory.strictAntiOn_criticalBalanceFun`,
  `InformationTheory.strictMonoOn_criticalBalanceFun`,
  `InformationTheory.strictConvexOn_criticalBalanceFun`,
  `InformationTheory.tendsto_criticalBalanceFun_atTop`: calculus, convexity, and growth of `F_x`.
- `InformationTheory.existsUnique_criticalRatio`, `InformationTheory.criticalRatio`: unique root
  `ρ⋆(x) > 1` of the critical balance equation for `1 < x`, together with sign trichotomy lemmas
  `InformationTheory.criticalBalanceFun_lt_zero_iff`,
  `InformationTheory.criticalBalanceFun_gt_zero_iff`, and exact anchor
  `InformationTheory.criticalRatio_four`.
- `InformationTheory.exp_one_lt_criticalRatio`, `InformationTheory.strictAntiOn_criticalRatio`,
  `InformationTheory.tendsto_criticalRatio_atTop`,
  `InformationTheory.isBigO_criticalRatio_sub_first_correction`,
  `InformationTheory.isBigO_criticalRatio_sub_first_correction_inv_sq`: finite-size monotonicity,
  lower bound `e < ρ⋆(x)`, limit `e`, and `O(x⁻²)` first-correction asymptotics.
- `InformationTheory.binEntropySlope`, `InformationTheory.strictAntiOn_binEntropySlope`,
  `InformationTheory.binEntropySlope_criticalMassFrac`,
  `InformationTheory.binEntropy_div_log_two_sub_mul_logb`,
  `InformationTheory.binEntropySlope_div_add_sub_logb`: binary-entropy-per-mass slope `h₂(q) / q`
  and its algebraic link to `criticalBalanceFun` and `criticalRatio`.

## Source correspondence

In `main.tex` (`arXiv:2608.17391v1`):
- , , : `criticalBalanceFun`,
  `criticalBalanceFun_def`, `criticalBalanceFun_zero_right`, `hasDerivAt_criticalBalanceFun`,
  `strictAntiOn_criticalBalanceFun`, `strictMonoOn_criticalBalanceFun`,
  `strictConvexOn_criticalBalanceFun`, `criticalBalanceFun_neg_of_le`,
  `tendsto_criticalBalanceFun_atTop`, `existsUnique_criticalRatio`, `criticalRatio`,
  `criticalRatio_def`, `one_lt_criticalRatio`, `criticalRatio_pos`, `criticalRatio_gt_stationary`,
  `criticalRatio_eq_law`, `criticalBalanceFun_criticalRatio`, `eq_criticalRatio_iff`,
  `eq_criticalRatio_iff_of_pos`, `criticalBalanceFun_lt_zero_iff`,
  `criticalBalanceFun_gt_zero_iff`, `binEntropy_div_log_two_sub_mul_logb`.
- , , : `criticalRatio_four`,
  `exp_one_lt_criticalRatio`, `strictAntiOn_criticalRatio`, `tendsto_criticalRatio_atTop`,
  `isBigO_criticalRatio_sub_first_correction`,
  `isBigO_criticalRatio_sub_first_correction_inv_sq`.
-  (binary-entropy slope step): `binEntropySlope`, `binEntropySlope_def`,
  `strictAntiOn_binEntropySlope`, `binEntropySlope_div_add_sub_logb`,
  `binEntropySlope_criticalMassFrac`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Set

namespace InformationTheory

/-! ### Critical balance function -/

/-- The critical balance function `F_x(ρ) = ρ ln ρ - (x + ρ) ln(1 + ρ / x)` governing the sign of
the one-step Shannon entropy increment at effective prefix size `x` and incoming scale ratio `ρ`. -/
def criticalBalanceFun (x ρ : ℝ) : ℝ :=
  ρ * Real.log ρ - (x + ρ) * Real.log (1 + ρ / x)

/-- Definitional unfolding of `criticalBalanceFun`. -/
lemma criticalBalanceFun_def (x ρ : ℝ) :
    criticalBalanceFun x ρ = ρ * Real.log ρ - (x + ρ) * Real.log (1 + ρ / x) :=
  rfl

/-- At incoming ratio `ρ = 0`, `criticalBalanceFun x 0 = 0` for every `x : ℝ`. -/
@[simp]
theorem criticalBalanceFun_zero_right (x : ℝ) : criticalBalanceFun x 0 = 0 := by
  simp [criticalBalanceFun]

private lemma continuousOn_criticalBalanceFun {x : ℝ} (hx : 0 < x) :
    ContinuousOn (criticalBalanceFun x) (Set.Ici 0) := by
  refine Real.continuous_mul_log.continuousOn.sub ?_
  refine (continuousOn_const.add continuousOn_id).mul ?_
  refine ContinuousOn.log (continuousOn_const.add (continuousOn_id.div_const x)) ?_
  intro ρ (hρ0 : 0 ≤ ρ)
  positivity

/-- For `0 < x` and `0 < ρ`, `criticalBalanceFun x` has derivative `ln(x ρ / (x + ρ))` at `ρ`. -/
theorem hasDerivAt_criticalBalanceFun {x ρ : ℝ} (hx : 0 < x) (hρ : 0 < ρ) :
    HasDerivAt (criticalBalanceFun x) (Real.log (x * ρ / (x + ρ))) ρ := by
  have hx0 : x ≠ 0 := hx.ne'
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hxρ : 0 < x + ρ := by positivity
  have h1 : 0 < 1 + ρ / x := by positivity
  have hd1 : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (1 * Real.log ρ + ρ * ρ⁻¹) ρ :=
    (hasDerivAt_id' ρ).mul (Real.hasDerivAt_log hρ0)
  have hd_inner : HasDerivAt (fun t : ℝ ↦ 1 + t / x) (1 / x) ρ := by
    simpa using ((hasDerivAt_id' ρ).div_const x).const_add 1
  have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t / x)) ((1 / x) / (1 + ρ / x)) ρ :=
    hd_inner.log h1.ne'
  have hd_lin : HasDerivAt (fun t : ℝ ↦ x + t) 1 ρ := by
    simpa using (hasDerivAt_id' ρ).const_add x
  have hd2 : HasDerivAt (fun t : ℝ ↦ (x + t) * Real.log (1 + t / x))
      (1 * Real.log (1 + ρ / x) + (x + ρ) * ((1 / x) / (1 + ρ / x))) ρ :=
    hd_lin.mul hd_log
  refine (hd1.fun_sub hd2).congr_deriv ?_
  have h1_eq : 1 + ρ / x = (x + ρ) / x := by field_simp
  have hcancel : (x + ρ) * ((1 / x) / (1 + ρ / x)) = 1 := by
    rw [h1_eq]
    field_simp [hxρ.ne']
  have hlog : Real.log (x * ρ / (x + ρ)) = Real.log ρ - Real.log ((x + ρ) / x) := by
    have hdiv : x * ρ / (x + ρ) = ρ / ((x + ρ) / x) := by field_simp [hxρ.ne']
    rw [hdiv, Real.log_div hρ0 (div_pos hxρ hx).ne']
  rw [hlog, hcancel, h1_eq, mul_inv_cancel₀ hρ0]
  ring

private lemma deriv_criticalBalanceFun {x ρ : ℝ} (hx : 0 < x) (hρ : 0 < ρ) :
    deriv (criticalBalanceFun x) ρ = Real.log (x * ρ / (x + ρ)) :=
  (hasDerivAt_criticalBalanceFun hx hρ).deriv

/-- For `1 < x`, `criticalBalanceFun x` is strictly decreasing on `[0, x / (x - 1)]`. -/
theorem strictAntiOn_criticalBalanceFun {x : ℝ} (hx : 1 < x) :
    StrictAntiOn (criticalBalanceFun x) (Set.Icc 0 (x / (x - 1))) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hx1 : 0 < x - 1 := sub_pos.mpr hx
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    ((continuousOn_criticalBalanceFun hx0).mono Icc_subset_Ici_self) ?_
  rw [interior_Icc]
  intro ρ hρ
  rw [deriv_criticalBalanceFun hx0 hρ.1]
  have hlt : ρ * (x - 1) < x := (lt_div_iff₀ hx1).mp hρ.2
  have hfrac_pos : 0 < x * ρ / (x + ρ) := by
    have : 0 < ρ := hρ.1
    positivity
  have hfrac_lt : x * ρ / (x + ρ) < 1 := by
    rw [div_lt_one (by linarith [hρ.1])]
    linarith
  exact Real.log_neg hfrac_pos hfrac_lt

/-- For `1 < x`, `criticalBalanceFun x` is strictly increasing on `[x / (x - 1), ∞)`. -/
theorem strictMonoOn_criticalBalanceFun {x : ℝ} (hx : 1 < x) :
    StrictMonoOn (criticalBalanceFun x) (Set.Ici (x / (x - 1))) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hx1 : 0 < x - 1 := sub_pos.mpr hx
  have hstat_pos : 0 < x / (x - 1) := div_pos hx0 hx1
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    ((continuousOn_criticalBalanceFun hx0).mono (Ici_subset_Ici.mpr hstat_pos.le)) ?_
  rw [interior_Ici]
  intro ρ (hρ : x / (x - 1) < ρ)
  have hρ0 : 0 < ρ := hstat_pos.trans hρ
  rw [deriv_criticalBalanceFun hx0 hρ0]
  have hgt : x < ρ * (x - 1) := (div_lt_iff₀ hx1).mp hρ
  have hfrac_gt : 1 < x * ρ / (x + ρ) := by
    rw [one_lt_div (by positivity)]
    linarith
  exact Real.log_pos hfrac_gt

/-- For `0 < x`, `criticalBalanceFun x` is strictly convex on `(0, ∞)`. -/
theorem strictConvexOn_criticalBalanceFun {x : ℝ} (hx : 0 < x) :
    StrictConvexOn ℝ (Set.Ioi 0) (criticalBalanceFun x) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0)
    ((continuousOn_criticalBalanceFun hx).mono Ioi_subset_Ici_self) ?_
  rw [interior_Ioi]
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  rw [deriv_criticalBalanceFun hx ha, deriv_criticalBalanceFun hx hb]
  refine Real.log_lt_log (by positivity) ?_
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  nlinarith

/-- For `1 < x` and `0 < ρ ≤ x / (x - 1)`, `criticalBalanceFun x ρ < 0`. -/
theorem criticalBalanceFun_neg_of_le {x ρ : ℝ} (hx : 1 < x) (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ x / (x - 1)) : criticalBalanceFun x ρ < 0 := by
  have hstat : 0 ≤ x / (x - 1) := div_nonneg (zero_lt_one.trans hx).le (sub_pos.mpr hx).le
  simpa using strictAntiOn_criticalBalanceFun hx ⟨le_rfl, hstat⟩ ⟨hρ0.le, hρ1⟩ hρ0

/-- For `1 < x`, `criticalBalanceFun x ρ → ∞` as `ρ → ∞`. -/
theorem tendsto_criticalBalanceFun_atTop {x : ℝ} (hx : 1 < x) :
    Filter.Tendsto (criticalBalanceFun x) Filter.atTop Filter.atTop := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hx1 : 0 < x - 1 := sub_pos.mpr hx
  let ρ₁ : ℝ := x * (x + 1) / (x - 1)
  have hρ₁_pos : 0 < ρ₁ := by positivity
  let c : ℝ := Real.log ((x + 1) / 2)
  have hc_pos : 0 < c := Real.log_pos (by linarith)
  let g : ℝ → ℝ := fun ρ ↦ criticalBalanceFun x ρ - c * ρ
  have hg_cont : ContinuousOn g (Set.Ici ρ₁) :=
    ((continuousOn_criticalBalanceFun hx0).mono (Ici_subset_Ici.mpr hρ₁_pos.le)).sub
      (continuousOn_const.mul continuousOn_id)
  have hderiv_g : ∀ ρ, ρ₁ < ρ → HasDerivAt g (Real.log (x * ρ / (x + ρ)) - c) ρ := by
    intro ρ hρ
    have hd_lin : HasDerivAt (fun t : ℝ ↦ c * t) c ρ := by
      simpa using (hasDerivAt_id' ρ).const_mul c
    exact (hasDerivAt_criticalBalanceFun hx0 (hρ₁_pos.trans hρ)).fun_sub hd_lin
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Ici ρ₁)) := by
    rw [interior_Ici]
    exact fun ρ hρ ↦ (hderiv_g ρ hρ).differentiableAt.differentiableWithinAt
  have hg_mono : MonotoneOn g (Set.Ici ρ₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici ρ₁) hg_cont hg_diff ?_
    rw [interior_Ici]
    intro ρ (hρ : ρ₁ < ρ)
    have hρ0 : 0 < ρ := hρ₁_pos.trans hρ
    rw [(hderiv_g ρ hρ).deriv, sub_nonneg]
    refine Real.log_le_log (by linarith) ?_
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hρ_mul : x * (x + 1) < ρ * (x - 1) := (div_lt_iff₀ hx1).mp hρ
    linarith
  have hlin : Tendsto (fun ρ : ℝ ↦ g ρ₁ + c * ρ) atTop atTop :=
    tendsto_atTop_add_const_left atTop (g ρ₁) (Tendsto.const_mul_atTop hc_pos tendsto_id)
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop ρ₁] with ρ hρ
  have hle : g ρ₁ ≤ g ρ := hg_mono (le_rfl : ρ₁ ≤ ρ₁) hρ hρ
  dsimp [g] at hle
  linarith

/-! ### Unique critical ratio -/

/-- For every effective prefix size `1 < x`, there exists a unique incoming ratio `1 < ρ` solving
the critical balance law `ρ ln ρ = (x + ρ) ln(1 + ρ / x)`. -/
theorem existsUnique_criticalRatio {x : ℝ} (hx : 1 < x) :
    ∃! ρ : ℝ, 1 < ρ ∧ ρ * Real.log ρ = (x + ρ) * Real.log (1 + ρ / x) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hx1 : 0 < x - 1 := sub_pos.mpr hx
  let ρ₀ : ℝ := x / (x - 1)
  have h1_lt_ρ₀ : 1 < ρ₀ := by
    rw [one_lt_div hx1]
    linarith
  have hρ₀_pos : 0 < ρ₀ := zero_lt_one.trans h1_lt_ρ₀
  have hF_ρ₀ : criticalBalanceFun x ρ₀ < 0 :=
    criticalBalanceFun_neg_of_le hx hρ₀_pos le_rfl
  have hev : ∀ᶠ ρ in atTop, ρ₀ ≤ ρ ∧ 0 ≤ criticalBalanceFun x ρ :=
    (eventually_ge_atTop ρ₀).and
      ((tendsto_criticalBalanceFun_atTop hx).eventually (eventually_ge_atTop 0))
  obtain ⟨ρ₂, hρ₀₂, hF_ρ₂⟩ := hev.exists
  have hcont_Icc : ContinuousOn (criticalBalanceFun x) (Set.Icc ρ₀ ρ₂) :=
    (continuousOn_criticalBalanceFun hx0).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hρ₀_pos.le))
  obtain ⟨ρ, hρ_mem, hF_ρ⟩ :=
    intermediate_value_Icc hρ₀₂ hcont_Icc ⟨hF_ρ₀.le, hF_ρ₂⟩
  refine ⟨ρ, ⟨h1_lt_ρ₀.trans_le hρ_mem.1, sub_eq_zero.mp hF_ρ⟩, ?_⟩
  rintro ρ' ⟨h1_ρ', hlaw'⟩
  have hF_ρ' : criticalBalanceFun x ρ' = 0 := sub_eq_zero.mpr hlaw'
  have hρ'_ge : ρ₀ ≤ ρ' := by
    by_contra! hlt
    exact (criticalBalanceFun_neg_of_le hx (zero_lt_one.trans h1_ρ') hlt.le).ne hF_ρ'
  exact (strictMonoOn_criticalBalanceFun hx).injOn hρ'_ge hρ_mem.1 (hF_ρ'.trans hF_ρ.symm)

/-- The entropy-effective critical ratio `ρ⋆(x)` for `1 < x` (defaulting to `Real.exp 1` for
`x ≤ 1`), defined as the unique solution `1 < ρ` to `ρ ln ρ = (x + ρ) ln(1 + ρ / x)`. -/
def criticalRatio (x : ℝ) : ℝ :=
  if hx : 1 < x then (existsUnique_criticalRatio hx).choose else Real.exp 1

/-- Definitional unfolding of `criticalRatio`. -/
lemma criticalRatio_def (x : ℝ) :
    criticalRatio x =
      if hx : 1 < x then (existsUnique_criticalRatio hx).choose else Real.exp 1 :=
  rfl

/-- For `1 < x`, the critical ratio satisfies `1 < criticalRatio x`. -/
theorem one_lt_criticalRatio {x : ℝ} (hx : 1 < x) : 1 < criticalRatio x := by
  simp only [criticalRatio_def, hx, ↓reduceDIte]
  exact (existsUnique_criticalRatio hx).choose_spec.1.1

/-- For `1 < x`, the critical ratio is strictly positive. -/
theorem criticalRatio_pos {x : ℝ} (hx : 1 < x) : 0 < criticalRatio x :=
  zero_lt_one.trans (one_lt_criticalRatio hx)

/-- For `1 < x`, `criticalRatio x` satisfies the critical balance law
`ρ⋆(x) ln ρ⋆(x) = (x + ρ⋆(x)) ln(1 + ρ⋆(x) / x)`. -/
theorem criticalRatio_eq_law {x : ℝ} (hx : 1 < x) :
    criticalRatio x * Real.log (criticalRatio x) =
      (x + criticalRatio x) * Real.log (1 + criticalRatio x / x) := by
  simp only [criticalRatio_def, hx, ↓reduceDIte]
  exact (existsUnique_criticalRatio hx).choose_spec.1.2

/-- For `1 < x`, `criticalBalanceFun x` vanishes at `criticalRatio x`. -/
theorem criticalBalanceFun_criticalRatio {x : ℝ} (hx : 1 < x) :
    criticalBalanceFun x (criticalRatio x) = 0 := by
  rw [criticalBalanceFun_def, sub_eq_zero]
  exact criticalRatio_eq_law hx

/-- For `1 < x`, the critical ratio strictly exceeds the stationary point `x / (x - 1)` of
`criticalBalanceFun x`. -/
theorem criticalRatio_gt_stationary {x : ℝ} (hx : 1 < x) : x / (x - 1) < criticalRatio x := by
  by_contra! hle
  exact (criticalBalanceFun_neg_of_le hx (criticalRatio_pos hx) hle).ne
    (criticalBalanceFun_criticalRatio hx)

/-- For `1 < x` and `1 < ρ`, `ρ` satisfies the critical balance law if and only if
`ρ = criticalRatio x`. -/
theorem eq_criticalRatio_iff {x ρ : ℝ} (hx : 1 < x) (hρ : 1 < ρ) :
    ρ * Real.log ρ = (x + ρ) * Real.log (1 + ρ / x) ↔ ρ = criticalRatio x := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · exact (existsUnique_criticalRatio hx).unique ⟨hρ, h⟩
      ⟨one_lt_criticalRatio hx, criticalRatio_eq_law hx⟩
  · rintro rfl
    exact criticalRatio_eq_law hx

/-- For `1 < x` and `0 < ρ`, `criticalBalanceFun x ρ = 0` if and only if `ρ = criticalRatio x`. -/
theorem eq_criticalRatio_iff_of_pos {x ρ : ℝ} (hx : 1 < x) (hρ : 0 < ρ) :
    criticalBalanceFun x ρ = 0 ↔ ρ = criticalRatio x := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hstat : x / (x - 1) < ρ := by
      by_contra! hle
      exact (criticalBalanceFun_neg_of_le hx hρ hle).ne h
    have h1_stat : 1 < x / (x - 1) := by
      rw [one_lt_div (sub_pos.mpr hx)]
      linarith
    exact (eq_criticalRatio_iff hx (h1_stat.trans hstat)).mp (sub_eq_zero.mp h)
  · rintro rfl
    exact criticalBalanceFun_criticalRatio hx

/-- For `1 < x` and `0 < ρ`, `criticalBalanceFun x ρ < 0` if and only if `ρ < criticalRatio x`. -/
theorem criticalBalanceFun_lt_zero_iff {x ρ : ℝ} (hx : 1 < x) (hρ : 0 < ρ) :
    criticalBalanceFun x ρ < 0 ↔ ρ < criticalRatio x := by
  have hcrit_stat : x / (x - 1) < criticalRatio x := criticalRatio_gt_stationary hx
  by_cases hle : ρ ≤ x / (x - 1)
  · exact ⟨fun _ ↦ hle.trans_lt hcrit_stat, fun _ ↦ criticalBalanceFun_neg_of_le hx hρ hle⟩
  · push Not at hle
    have hmono := (strictMonoOn_criticalBalanceFun hx).lt_iff_lt hle.le hcrit_stat.le
    rwa [criticalBalanceFun_criticalRatio hx] at hmono

/-- For `1 < x` and `0 < ρ`, `0 < criticalBalanceFun x ρ` if and only if `criticalRatio x < ρ`. -/
theorem criticalBalanceFun_gt_zero_iff {x ρ : ℝ} (hx : 1 < x) (hρ : 0 < ρ) :
    0 < criticalBalanceFun x ρ ↔ criticalRatio x < ρ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases lt_trichotomy ρ (criticalRatio x) with hlt | rfl | hgt
    · exact absurd h ((criticalBalanceFun_lt_zero_iff hx hρ).mpr hlt).not_gt
    · exact absurd (criticalBalanceFun_criticalRatio hx) h.ne'
    · exact hgt
  · have hstat : x / (x - 1) ≤ criticalRatio x := (criticalRatio_gt_stationary hx).le
    simpa [criticalBalanceFun_criticalRatio hx] using
      strictMonoOn_criticalBalanceFun hx hstat (hstat.trans h.le) h

/-- Exact finite-size anchor: at effective prefix size `x = 4`, `criticalRatio 4 = 4`. -/
@[simp]
theorem criticalRatio_four : criticalRatio 4 = 4 := by
  symm
  refine (eq_criticalRatio_iff (by norm_num) (by norm_num)).mp ?_
  have h1 : (1 : ℝ) + 4 / 4 = 2 := by norm_num
  have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
  rw [h1, h4, Real.log_pow]
  ring

/-! ### Finite-size behavior and asymptotic appearance of `e` -/

private def auxPsi (u : ℝ) : ℝ :=
  (1 + u) * Real.log (1 + u) / u

private lemma criticalBalanceFun_eq_mul_log_sub_auxPsi {x ρ : ℝ} (hx : 0 < x) (hρ : 0 < ρ) :
    criticalBalanceFun x ρ = ρ * (Real.log ρ - auxPsi (ρ / x)) := by
  have hx0 : x ≠ 0 := hx.ne'
  have hρ0 : ρ ≠ 0 := hρ.ne'
  rw [criticalBalanceFun_def, auxPsi]
  field_simp

private lemma log_criticalRatio_eq_auxPsi {x : ℝ} (hx : 1 < x) :
    Real.log (criticalRatio x) = auxPsi (criticalRatio x / x) := by
  have h := criticalBalanceFun_criticalRatio hx
  rw [criticalBalanceFun_eq_mul_log_sub_auxPsi (zero_lt_one.trans hx) (criticalRatio_pos hx),
    mul_eq_zero] at h
  rcases h with hρ | hsub
  · exact absurd hρ (criticalRatio_pos hx).ne'
  · exact sub_eq_zero.mp hsub

private lemma log_one_add_lt_self {u : ℝ} (hu : 0 < u) : Real.log (1 + u) < u := by
  have h1 : 0 < 1 + u := by linarith
  have hne : 1 + u ≠ 1 := by linarith
  linarith [Real.log_lt_sub_one_of_pos h1 hne]

private lemma one_lt_auxPsi {u : ℝ} (hu : 0 < u) : 1 < auxPsi u := by
  rw [auxPsi, one_lt_div hu]
  have h := Real.self_sub_one_lt_mul_log (by linarith : 0 ≤ 1 + u) (by linarith : 1 + u ≠ 1)
  linarith

private lemma auxPsi_lt_one_add {u : ℝ} (hu : 0 < u) : auxPsi u < 1 + u := by
  rw [auxPsi, div_lt_iff₀ hu]
  nlinarith [log_one_add_lt_self hu]

private lemma strictMonoOn_auxPsi : StrictMonoOn auxPsi (Set.Ioi 0) := by
  have hcont : ContinuousOn auxPsi (Set.Ioi 0) := by
    refine ((continuousOn_const.add continuousOn_id).mul ?_).div continuousOn_id
      (fun u (hu : 0 < u) ↦ hu.ne')
    exact ContinuousOn.log (by fun_prop) (fun u (hu : 0 < u) ↦ by linarith)
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont ?_
  rw [interior_Ioi]
  intro u (hu : 0 < u)
  have hu1 : 0 < 1 + u := by linarith
  have hd_lin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 u := by
    simpa using (hasDerivAt_id' u).const_add 1
  have hd_num : HasDerivAt (fun s : ℝ ↦ (1 + s) * Real.log (1 + s))
      (1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u))) u :=
    hd_lin.mul (hd_lin.log hu1.ne')
  have hd : HasDerivAt auxPsi
      (((1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u))) * u -
        (1 + u) * Real.log (1 + u) * 1) / u ^ 2) u :=
    hd_num.div (hasDerivAt_id' u) hu.ne'
  rw [hd.deriv]
  have hcanc : (1 + u) * (1 / (1 + u)) = 1 := by field_simp [hu1.ne']
  rw [hcanc]
  have hnum : (1 * Real.log (1 + u) + 1) * u - (1 + u) * Real.log (1 + u) * 1 =
      u - Real.log (1 + u) := by ring
  rw [hnum]
  exact div_pos (sub_pos.mpr (log_one_add_lt_self hu)) (sq_pos_of_pos hu)

/-- For every finite effective prefix size `1 < x`, `Real.exp 1 < criticalRatio x`. -/
theorem exp_one_lt_criticalRatio {x : ℝ} (hx : 1 < x) : Real.exp 1 < criticalRatio x := by
  have hu : 0 < criticalRatio x / x := div_pos (criticalRatio_pos hx) (zero_lt_one.trans hx)
  have hlog : 1 < Real.log (criticalRatio x) := by
    rw [log_criticalRatio_eq_auxPsi hx]
    exact one_lt_auxPsi hu
  rw [← Real.exp_log (criticalRatio_pos hx)]
  exact Real.exp_lt_exp.mpr hlog

/-- `criticalRatio` is strictly decreasing on `(1, ∞)`. -/
theorem strictAntiOn_criticalRatio : StrictAntiOn criticalRatio (Set.Ioi 1) := by
  intro x₁ (hx₁ : 1 < x₁) x₂ (hx₂ : 1 < x₂) hx12
  have hx₁_pos : 0 < x₁ := zero_lt_one.trans hx₁
  have hx₂_pos : 0 < x₂ := zero_lt_one.trans hx₂
  have hρ₁_pos : 0 < criticalRatio x₁ := criticalRatio_pos hx₁
  have hdiv_lt : criticalRatio x₁ / x₂ < criticalRatio x₁ / x₁ :=
    div_lt_div_of_pos_left hρ₁_pos hx₁_pos hx12
  have hpsi_lt : auxPsi (criticalRatio x₁ / x₂) < Real.log (criticalRatio x₁) := by
    rw [log_criticalRatio_eq_auxPsi hx₁]
    exact strictMonoOn_auxPsi (div_pos hρ₁_pos hx₂_pos) (div_pos hρ₁_pos hx₁_pos) hdiv_lt
  have hF_pos : 0 < criticalBalanceFun x₂ (criticalRatio x₁) := by
    rw [criticalBalanceFun_eq_mul_log_sub_auxPsi hx₂_pos hρ₁_pos]
    exact mul_pos hρ₁_pos (sub_pos.mpr hpsi_lt)
  exact (criticalBalanceFun_gt_zero_iff hx₂ hρ₁_pos).mp hF_pos

/-- As the effective prefix size `x → ∞`, `criticalRatio x` converges to `Real.exp 1`. -/
theorem tendsto_criticalRatio_atTop :
    Filter.Tendsto criticalRatio Filter.atTop (nhds (Real.exp 1)) := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (criticalRatio x)) atTop (nhds 1) := by
    have hupper : Tendsto (fun x : ℝ ↦ (1 : ℝ) + (4 : ℝ) / x) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop tendsto_id)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_gt_atTop 1] with x hx
      rw [log_criticalRatio_eq_auxPsi hx]
      exact (one_lt_auxPsi (div_pos (criticalRatio_pos hx) (zero_lt_one.trans hx))).le
    · filter_upwards [eventually_ge_atTop 4] with x hx4
      have hx1 : 1 < x := by linarith
      have hx_pos : 0 < x := by linarith
      have hle4 : criticalRatio x ≤ 4 := by
        simpa [criticalRatio_four] using
          strictAntiOn_criticalRatio.antitoneOn (by norm_num : (4 : ℝ) ∈ Set.Ioi 1) hx1 hx4
      have hu_pos : 0 < criticalRatio x / x := div_pos (criticalRatio_pos hx1) hx_pos
      have hu_le : criticalRatio x / x ≤ 4 / x := div_le_div_of_nonneg_right hle4 hx_pos.le
      rw [log_criticalRatio_eq_auxPsi hx1]
      exact (auxPsi_lt_one_add hu_pos).le.trans (by linarith)
  have heq : (fun x : ℝ ↦ Real.exp (Real.log (criticalRatio x))) =ᶠ[atTop] criticalRatio := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact Real.exp_log (criticalRatio_pos hx)
  exact (Real.continuous_exp.tendsto 1).comp hlog |>.congr' heq

private lemma pos_of_deriv_pos_Ici_zero (f f' : ℝ → ℝ) (hf0 : f 0 = 0)
    (hcont : ContinuousOn f (Set.Ici 0)) (hderiv : ∀ t, 0 < t → HasDerivAt f (f' t) t)
    (hpos : ∀ t, 0 < t → 0 < f' t) {u : ℝ} (hu : 0 < u) : 0 < f u := by
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont ?_
    rw [interior_Ici]
    intro t (ht : 0 < t)
    rw [(hderiv t ht).deriv]
    exact hpos t ht
  rw [← hf0]
  exact hmono (le_rfl : (0 : ℝ) ≤ 0) hu.le hu

private lemma continuousOn_log_one_add :
    ContinuousOn (fun t : ℝ ↦ Real.log (1 + t)) (Set.Ici 0) :=
  ContinuousOn.log (by fun_prop) (fun _ (ht : 0 ≤ _) ↦ by linarith)

private lemma hasDerivAt_log_one_add {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
  have hd_lin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
    simpa using (hasDerivAt_id' t).const_add 1
  exact hd_lin.log (by linarith)

private lemma sub_sq_div_two_lt_log_one_add {u : ℝ} (hu : 0 < u) :
    u - u ^ 2 / 2 < Real.log (1 + u) := by
  have hpos : 0 < Real.log (1 + u) - (u - u ^ 2 / 2) := by
    refine pos_of_deriv_pos_Ici_zero
      (fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)) (fun t ↦ 1 / (1 + t) - (1 - t))
      (by simp) (continuousOn_log_one_add.fun_sub (by fun_prop))
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) hu
    · have hd_poly : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t := by
        refine ((hasDerivAt_id' t).fun_sub (((hasDerivAt_id' t).pow 2).div_const 2)).congr_deriv ?_
        norm_num
      exact (hasDerivAt_log_one_add ht).fun_sub hd_poly
    · have ht1 : 0 < 1 + t := by linarith
      have hval : 1 / (1 + t) - (1 - t) = t ^ 2 / (1 + t) := by
        field_simp [ht1.ne']
        ring
      rw [hval]
      positivity
  linarith

private lemma log_one_add_lt_cubic {u : ℝ} (hu : 0 < u) :
    Real.log (1 + u) < u - u ^ 2 / 2 + u ^ 3 / 3 := by
  have hpos : 0 < (u - u ^ 2 / 2 + u ^ 3 / 3) - Real.log (1 + u) := by
    refine pos_of_deriv_pos_Ici_zero
      (fun t ↦ (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t))
      (fun t ↦ (1 - t + t ^ 2) - 1 / (1 + t))
      (by simp)
      ((by fun_prop : ContinuousOn (fun t : ℝ ↦ t - t ^ 2 / 2 + t ^ 3 / 3) (Set.Ici 0)).fun_sub
        continuousOn_log_one_add)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) hu
    · have hd_poly : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2 + s ^ 3 / 3) (1 - t + t ^ 2) t := by
        refine (((hasDerivAt_id' t).fun_sub (((hasDerivAt_id' t).pow 2).div_const 2)).fun_add
          (((hasDerivAt_id' t).pow 3).div_const 3)).congr_deriv ?_
        norm_num
      exact hd_poly.fun_sub (hasDerivAt_log_one_add ht)
    · have ht1 : 0 < 1 + t := by linarith
      have hval : (1 - t + t ^ 2) - 1 / (1 + t) = t ^ 3 / (1 + t) := by
        field_simp [ht1.ne']
        ring
      rw [hval]
      positivity
  linarith

private lemma abs_auxPsi_sub_one_add_half_le {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    |auxPsi u - (1 + u / 2)| ≤ u ^ 2 / 2 := by
  have hlow : 1 + u / 2 - u ^ 2 / 2 < auxPsi u := by
    have hmul := mul_lt_mul_of_pos_left (sub_sq_div_two_lt_log_one_add hu0)
      (by linarith : 0 < 1 + u)
    have hdiv := (div_lt_div_iff_of_pos_right hu0).mpr hmul
    have hsimp : (1 + u) * (u - u ^ 2 / 2) / u = 1 + u / 2 - u ^ 2 / 2 := by
      field_simp [hu0.ne']
      ring
    rw [hsimp, ← auxPsi] at hdiv
    exact hdiv
  have hhigh : auxPsi u < 1 + u / 2 + u ^ 2 / 6 := by
    have hmul := mul_lt_mul_of_pos_left (log_one_add_lt_cubic hu0) (by linarith : 0 < 1 + u)
    have hdiv := (div_lt_div_iff_of_pos_right hu0).mpr hmul
    have hsimp : (1 + u) * (u - u ^ 2 / 2 + u ^ 3 / 3) / u =
        1 + u / 2 - u ^ 2 / 6 + u ^ 3 / 3 := by
      field_simp [hu0.ne']
      ring
    rw [hsimp, ← auxPsi] at hdiv
    have hu3 : u ^ 3 ≤ u ^ 2 := by nlinarith
    linarith
  rw [abs_le]
  constructor <;> nlinarith

private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  simpa [criticalRatio_four] using exp_one_lt_criticalRatio (x := 4) (by norm_num)

private lemma exp_sub_one_sub_le_two_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t - (1 + t) ≤ 2 * t ^ 2 := by
  let h₁ : ℝ → ℝ := fun s ↦ 1 + 4 * s - Real.exp s
  have hh₁_mono : StrictMonoOn h₁ (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (by fun_prop) ?_
    rw [interior_Icc]
    intro s hs
    have hd : HasDerivAt h₁ (4 - Real.exp s) s := by
      refine (((hasDerivAt_id' s).const_mul 4 |>.const_add 1).fun_sub
        (Real.hasDerivAt_exp s)).congr_deriv ?_
      ring
    rw [hd.deriv]
    have hexp_s : Real.exp s < 4 := (Real.exp_lt_exp.mpr hs.2).trans exp_one_lt_four
    linarith
  let h₂ : ℝ → ℝ := fun s ↦ 1 + s + 2 * s ^ 2 - Real.exp s
  have hh₂_mono : MonotoneOn h₂ (Set.Icc 0 1) := by
    refine (strictMonoOn_of_deriv_pos (convex_Icc 0 1) (by fun_prop) ?_).monotoneOn
    rw [interior_Icc]
    intro s hs
    have hd : HasDerivAt h₂ (h₁ s) s := by
      refine ((((hasDerivAt_id' s).const_add 1).fun_add
        (((hasDerivAt_id' s).pow 2).const_mul 2)).fun_sub
        (Real.hasDerivAt_exp s)).congr_deriv ?_
      dsimp [h₁]
      norm_num
      ring
    rw [hd.deriv]
    have h0 : (0 : ℝ) = h₁ 0 := by simp [h₁]
    rw [h0]
    exact hh₁_mono ⟨le_rfl, zero_le_one⟩ ⟨hs.1.le, hs.2.le⟩ hs.1
  have hle : h₂ 0 ≤ h₂ t := hh₂_mono ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
  have h0 : h₂ 0 = 0 := by simp [h₂]
  dsimp [h₂] at hle
  linarith

private lemma abs_criticalRatio_sub_first_correction_le {x : ℝ} (hx4 : 4 ≤ x) :
    |criticalRatio x - (Real.exp 1 + Real.exp 1 ^ 2 / (2 * x))| ≤ 256 * (1 / x ^ 2) := by
  have hx1 : 1 < x := by linarith
  have hx_pos : 0 < x := by linarith
  set e : ℝ := Real.exp 1
  have he_pos : 0 < e := Real.exp_pos 1
  have he_lt4 : e < 4 := exp_one_lt_four
  set ρ : ℝ := criticalRatio x
  have hρ_gt_e : e < ρ := exp_one_lt_criticalRatio hx1
  have hρ_le4 : ρ ≤ 4 := by
    simpa [ρ, criticalRatio_four] using
      strictAntiOn_criticalRatio.antitoneOn (by norm_num : (4 : ℝ) ∈ Set.Ioi 1) hx1 hx4
  set u : ℝ := ρ / x
  have hu_pos : 0 < u := div_pos (criticalRatio_pos hx1) hx_pos
  have hu_le_4x : u ≤ 4 / x := div_le_div_of_nonneg_right hρ_le4 hx_pos.le
  have h4x_le1 : 4 / x ≤ 1 := (div_le_one hx_pos).mpr hx4
  have hu_le1 : u ≤ 1 := hu_le_4x.trans h4x_le1
  set t : ℝ := auxPsi u - 1
  have ht_pos : 0 < t := sub_pos.mpr (one_lt_auxPsi hu_pos)
  have ht_lt_u : t < u := by
    dsimp [t]
    linarith [auxPsi_lt_one_add hu_pos]
  have ht_le_4x : t ≤ 4 / x := ht_lt_u.le.trans hu_le_4x
  have ht_le1 : t ≤ 1 := ht_lt_u.le.trans hu_le1
  have hρ_eq : ρ = e * Real.exp t := by
    have hlog : Real.log ρ = 1 + t := by
      dsimp [t, u, ρ]
      linarith [log_criticalRatio_eq_auxPsi hx1]
    calc
      ρ = Real.exp (Real.log ρ) := (Real.exp_log (criticalRatio_pos hx1)).symm
      _ = Real.exp (1 + t) := by rw [hlog]
      _ = e * Real.exp t := Real.exp_add 1 t
  have hexp_low : 0 ≤ Real.exp t - (1 + t) := by linarith [Real.add_one_le_exp t]
  have hexp_high : Real.exp t - (1 + t) ≤ 2 * t ^ 2 :=
    exp_sub_one_sub_le_two_sq ht_pos.le ht_le1
  have ht_sq_le : t ^ 2 ≤ (4 / x) ^ 2 := sq_le_sq' (by linarith) ht_le_4x
  have hu_sq_le : u ^ 2 ≤ (4 / x) ^ 2 := sq_le_sq' (by linarith) hu_le_4x
  have hρ_sub_e_le : ρ - e ≤ 48 / x := by
    have ht2_le_t : t ^ 2 ≤ t := by nlinarith
    have hexp_sub1 : Real.exp t - 1 ≤ 3 * t := by linarith
    have hprod : e * (Real.exp t - 1) ≤ 4 * (3 * (4 / x)) := by
      have h1 : e * (Real.exp t - 1) ≤ e * (3 * t) :=
        mul_le_mul_of_nonneg_left hexp_sub1 he_pos.le
      have h2 : e * (3 * t) ≤ 4 * (3 * (4 / x)) := by nlinarith
      exact h1.trans h2
    calc
      ρ - e = e * (Real.exp t - 1) := by rw [hρ_eq]; ring
      _ ≤ 4 * (3 * (4 / x)) := hprod
      _ = 48 / x := by ring
  have hterm1 : |ρ - e * (1 + t)| ≤ 128 * (1 / x ^ 2) := by
    have hdiff_nonneg : 0 ≤ ρ - e * (1 + t) := by
      rw [hρ_eq]
      nlinarith
    rw [abs_of_nonneg hdiff_nonneg, hρ_eq]
    calc
      e * Real.exp t - e * (1 + t) = e * (Real.exp t - (1 + t)) := by ring
      _ ≤ 4 * (2 * (4 / x) ^ 2) := by nlinarith
      _ = 128 * (1 / x ^ 2) := by ring
  have hterm2 : |e * (t - u / 2)| ≤ 32 * (1 / x ^ 2) := by
    have hpsi : |t - u / 2| ≤ u ^ 2 / 2 := by
      have heq : t - u / 2 = auxPsi u - (1 + u / 2) := by dsimp [t]; ring
      rw [heq]
      exact abs_auxPsi_sub_one_add_half_le hu_pos hu_le1
    rw [abs_mul, abs_of_pos he_pos]
    calc
      e * |t - u / 2| ≤ 4 * ((4 / x) ^ 2 / 2) := by nlinarith [abs_nonneg (t - u / 2)]
      _ = 32 * (1 / x ^ 2) := by ring
  have hterm3 : |e * (u / 2 - e / (2 * x))| ≤ 96 * (1 / x ^ 2) := by
    have hdiff_eq : u / 2 - e / (2 * x) = (ρ - e) / (2 * x) := by
      dsimp [u]
      field_simp [hx_pos.ne']
    have hdiff_nonneg : 0 ≤ (ρ - e) / (2 * x) :=
      div_nonneg (sub_nonneg.mpr hρ_gt_e.le) (by positivity)
    have hdiff_le : (ρ - e) / (2 * x) ≤ (48 / x) / (2 * x) :=
      div_le_div_of_nonneg_right hρ_sub_e_le (by positivity)
    rw [hdiff_eq, abs_mul, abs_of_pos he_pos, abs_of_nonneg hdiff_nonneg]
    calc
      e * ((ρ - e) / (2 * x)) ≤ 4 * ((48 / x) / (2 * x)) := by nlinarith
      _ = 96 * (1 / x ^ 2) := by field_simp [hx_pos.ne']; ring
  have hsplit : ρ - (e + e ^ 2 / (2 * x)) =
      (ρ - e * (1 + t)) + e * (t - u / 2) + e * (u / 2 - e / (2 * x)) := by ring
  rw [hsplit]
  calc
    |(ρ - e * (1 + t)) + e * (t - u / 2) + e * (u / 2 - e / (2 * x))|
        ≤ |(ρ - e * (1 + t)) + e * (t - u / 2)| + |e * (u / 2 - e / (2 * x))| :=
      abs_add_le _ _
    _ ≤ |ρ - e * (1 + t)| + |e * (t - u / 2)| + |e * (u / 2 - e / (2 * x))| := by
      linarith [abs_add_le (ρ - e * (1 + t)) (e * (t - u / 2))]
    _ ≤ 128 * (1 / x ^ 2) + 32 * (1 / x ^ 2) + 96 * (1 / x ^ 2) := by
      linarith
    _ = 256 * (1 / x ^ 2) := by ring

/-- First finite-size asymptotic expansion of `criticalRatio` in `1 / x ^ 2` form:
`criticalRatio x - (e + e ^ 2 / (2 * x)) = O(1 / x ^ 2)` as `x → ∞`. -/
theorem isBigO_criticalRatio_sub_first_correction_inv_sq :
    (fun x : ℝ ↦ criticalRatio x - (Real.exp 1 + Real.exp 1 ^ 2 / (2 * x))) =O[Filter.atTop]
      (fun x : ℝ ↦ 1 / x ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨256, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with x hx4
  have hx_pos : 0 < x := by linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / x ^ 2)]
  exact abs_criticalRatio_sub_first_correction_le hx4

/-- First finite-size asymptotic expansion of `criticalRatio` in `x ^ (-2 : ℝ)` form:
`criticalRatio x - (e + e ^ 2 / (2 * x)) = O(x ^ (-2))` as `x → ∞`. -/
theorem isBigO_criticalRatio_sub_first_correction :
    (fun x : ℝ ↦ criticalRatio x - (Real.exp 1 + Real.exp 1 ^ 2 / (2 * x))) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ (-2 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨256, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with x hx4
  have hx_pos : 0 < x := by linarith
  have hrpow : x ^ (-2 : ℝ) = 1 / x ^ 2 := by
    rw [Real.rpow_neg hx_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      one_div]
  rw [Real.norm_eq_abs, hrpow, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / x ^ 2)]
  exact abs_criticalRatio_sub_first_correction_le hx4

/-! ### Binary-entropy-per-mass slope -/

/-- The binary-entropy-per-mass slope `g(q) = h₂(q) / q = (binEntropy q / ln 2) / q` (in bits per
unit mass fraction). -/
def binEntropySlope (q : ℝ) : ℝ :=
  (Real.binEntropy q / Real.log 2) / q

/-- Definitional unfolding of `binEntropySlope`. -/
lemma binEntropySlope_def (q : ℝ) :
    binEntropySlope q = (Real.binEntropy q / Real.log 2) / q :=
  rfl

/-- `binEntropySlope` is strictly decreasing on `(0, 1)`. -/
theorem strictAntiOn_binEntropySlope : StrictAntiOn binEntropySlope (Set.Ioo 0 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcont : ContinuousOn binEntropySlope (Set.Ioo 0 1) := by
    refine (Real.binEntropy_continuous.continuousOn.div_const (Real.log 2)).div
      continuousOn_id ?_
    intro q hq
    exact hq.1.ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) hcont ?_
  rw [interior_Ioo]
  intro q hq
  have hq0 : q ≠ 0 := hq.1.ne'
  have hq1 : q ≠ 1 := hq.2.ne
  have hd_ent : HasDerivAt (fun s : ℝ ↦ Real.binEntropy s / Real.log 2)
      ((Real.log (1 - q) - Real.log q) / Real.log 2) q :=
    (Real.hasDerivAt_binEntropy hq0 hq1).div_const (Real.log 2)
  have hd : HasDerivAt binEntropySlope
      ((((Real.log (1 - q) - Real.log q) / Real.log 2) * q -
        (Real.binEntropy q / Real.log 2) * 1) / q ^ 2) q :=
    hd_ent.div (hasDerivAt_id' q) hq0
  rw [hd.deriv]
  have hnum : ((Real.log (1 - q) - Real.log q) / Real.log 2) * q -
      (Real.binEntropy q / Real.log 2) * 1 = Real.log (1 - q) / Real.log 2 := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
    field_simp [hlog2.ne']
    ring
  rw [hnum]
  have hlog_neg : Real.log (1 - q) < 0 := Real.log_neg (by linarith [hq.2]) (by linarith [hq.1])
  exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos hlog_neg hlog2) (sq_pos_of_pos hq.1)

/-- For `0 < x` and `0 < ρ`, the one-step binary-entropy increment at mass fraction
`q = ρ / (x + ρ)` satisfies `h₂(q) - q log₂ x = -F_x(ρ) / ((x + ρ) ln 2)`. -/
theorem binEntropy_div_log_two_sub_mul_logb {x ρ : ℝ} (hx : 0 < x) (hρ : 0 < ρ) :
    Real.binEntropy (ρ / (x + ρ)) / Real.log 2 - ρ / (x + ρ) * Real.logb 2 x =
      -criticalBalanceFun x ρ / ((x + ρ) * Real.log 2) := by
  have hxρ : 0 < x + ρ := by positivity
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h1_sub : 1 - ρ / (x + ρ) = x / (x + ρ) := by
    field_simp [hxρ.ne']
    ring
  have h1_add : 1 + ρ / x = (x + ρ) / x := by field_simp [hx.ne']
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, h1_sub, Real.negMulLog, Real.negMulLog,
    Real.log_div hρ.ne' hxρ.ne', Real.log_div hx.ne' hxρ.ne',
    Real.logb, criticalBalanceFun_def, h1_add, Real.log_div hxρ.ne' hx.ne']
  field_simp [hxρ.ne', hlog2]
  ring

/-- For `0 < x` and `0 < ρ`, the binary-entropy-per-mass slope at `q = ρ / (x + ρ)` satisfies
`g(ρ / (x + ρ)) - log₂ x = -F_x(ρ) / (ρ ln 2)`. -/
theorem binEntropySlope_div_add_sub_logb {x ρ : ℝ} (hx : 0 < x) (hρ : 0 < ρ) :
    binEntropySlope (ρ / (x + ρ)) - Real.logb 2 x =
      -criticalBalanceFun x ρ / (ρ * Real.log 2) := by
  have hxρ : 0 < x + ρ := by positivity
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h := binEntropy_div_log_two_sub_mul_logb hx hρ
  rw [binEntropySlope_def]
  have hq : ρ / (x + ρ) ≠ 0 := (div_pos hρ hxρ).ne'
  apply mul_right_cancel₀ hq
  calc
    ((Real.binEntropy (ρ / (x + ρ)) / Real.log 2) / (ρ / (x + ρ)) - Real.logb 2 x) *
        (ρ / (x + ρ))
        = Real.binEntropy (ρ / (x + ρ)) / Real.log 2 - ρ / (x + ρ) * Real.logb 2 x := by
      field_simp [hq]
    _ = -criticalBalanceFun x ρ / ((x + ρ) * Real.log 2) := h
    _ = (-criticalBalanceFun x ρ / (ρ * Real.log 2)) * (ρ / (x + ρ)) := by
      field_simp [hxρ.ne', hρ.ne', hlog2]

/-- At the critical incoming mass fraction `q⋆ = ρ⋆(x) / (x + ρ⋆(x))` for `1 < x`, the
binary-entropy-per-mass slope equals `log₂ x`. -/
theorem binEntropySlope_criticalMassFrac {x : ℝ} (hx : 1 < x) :
    binEntropySlope (criticalRatio x / (x + criticalRatio x)) = Real.logb 2 x := by
  have h := binEntropySlope_div_add_sub_logb (zero_lt_one.trans hx) (criticalRatio_pos hx)
  rw [criticalBalanceFun_criticalRatio hx, neg_zero, zero_div, sub_eq_zero] at h
  exact h

end InformationTheory

end
