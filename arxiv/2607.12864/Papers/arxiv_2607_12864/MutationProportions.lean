module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Luiz de Oliveira Madeira, Marcel
   Ortgiese, Sarah Penington, "Can deleterious mutations surf deterministic population waves?",
   arXiv:2607.12864, https://arxiv.org/abs/2607.12864. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12864.FeynmanKacCoords
public import Papers.arxiv_2607_12864.LowerPropSeq
public import Papers.arxiv_2607_12864.UpperErrorSeq

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Spatial Muller's Ratchet: Uniform Evolution of Mutation Proportions (Theorem 2.4)

Spatially uniform two-sided bounds on $u_k(T, x) / u_0(T, x)$ via `lowerPropLp` and
`upperPropLp`, uniform total-mass equivalence $u_0(T, x) \le \|u(T, x)\|_{\ell_1} \le
(1 + A) u_0(T, x)$, $\ell_1$ convergence to the bounding mutational equilibria, and uniform ratio
convergence when $\mathfrak{Q}_{\min} = \mathfrak{Q}_{\max}$ (`arXiv:2607.12864`).

## Main declarations

* `lowerPropSeq_mul_u_zero_le`: coordinatewise lower bound $\underline{\pi}_k(T) u_0(T, x) \le
  u_k(T, x)$.
* `upperPropCoord`, `uniform_evolution_mutation_proportions`,
  `exists_total_mass_le_const_mul_u_zero`: coordinatewise upper-bound profile
  $\overline{\pi}_k(T)$, uniform two-sided proportion bounds, and uniform total-mass equivalence
  (`Corollary 7.7`).
* `lowerEquilibriumLp`, `upperEquilibriumLp`, `lowerPropLp`, `upperPropLp`,
  `tendsto_lowerPropLp`, `tendsto_upperPropLp`, `exists_mutation_proportion_bounds`,
  `tendsto_unif_ratio_of_birthMin_eq_birthMax`: $\ell_1$-valued bounding profiles, $\ell_1$
  convergence (`Theorem 2.4`), and constant-$q_+$ specialization (`Remark 2.5(ii)`).

## Source correspondence

* `main.tex` (`arXiv:2607.12864`):
  * `\label{Paper02_uniform_evolution_proportion_over_space_fkpp_case}`,
    `\label{Paper02_not_so_narrow_control_over_the_proportions_PTW_case_k_1}`:
    `lowerPropSeq_mul_u_zero_le`, `uniform_evolution_mutation_proportions`.
  * `\label{Paper02_same_speed_u_0_total_mass}`: `exists_total_mass_le_const_mul_u_zero`.
  * `\label{Paper02_prop_control_proportions}`, `\label{Paper02_final_control_prop_eq_determ}`,
    `\label{Paper02_very_good_control_proportions_FKPP}`: `lowerEquilibriumLp`,
    `upperEquilibriumLp`, `lowerPropLp`, `upperPropLp`, `mutation_proportion_bounds_all_coords`,
    `exists_mutation_proportion_bounds`, `tendsto_unif_ratio_of_birthMin_eq_birthMax`.

-/

public section

noncomputable section

namespace Papers.arxiv_2607_12864

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology lp Polynomial

private lemma summable_alphaSeq_mul_pow {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun k : ℕ ↦ alphaSeq μ s k * r ^ k) := by
  refine ((memℓp_alphaSeq_mul_pow hmono.fitness hmono.strictAnti hmono.mu_mem r).summable
    (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).congr fun k ↦ ?_
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  exact abs_of_nonneg (mul_nonneg (hmono.alphaSeq_pos k).le (pow_nonneg hr k))

/-- Spatially uniform lower bound $\underline{\pi}_k(T) u_0(T, x) \le u_k(T, x)$. -/
theorem lowerPropSeq_mul_u_zero_le {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f)
    (k : ℕ) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    lowerPropSeq s qPos μ k T * continuousMildSolution m s qPos qNeg μ f T x 0 ≤
      continuousMildSolution m s qPos qNeg μ f T x k := by
  have hs := hmono.fitness; have hq := hmono.poly
  have hμ : μ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmono.mu_mem; have hfi := hf.initial
  induction k generalizing T x with
  | zero => simp
  | succ k ih =>
    have hfk := feynman_kac_u_pos hm hs hq hμ hfi (Nat.le_add_left 1 k) hT.le x
    rw [Nat.add_sub_cancel] at hfk; rw [hfk]
    have hinit_nn : 0 ≤ ∫ ω, f (brownianCoord T ω) (k + 1) * exp (∫ t in Icc (0 : ℝ) T,
        (s (k + 1) * (1 - μ) *
            qPos.eval ‖continuousMildSolution m s qPos qNeg μ f (T - t) (brownianCoord t ω)‖ -
          qNeg.eval ‖continuousMildSolution m s qPos qNeg μ f (T - t) (brownianCoord t ω)‖))
        ∂brownianMeasure m x :=
      integral_nonneg fun _ ↦ mul_nonneg (hfi.nonneg _ _) (exp_pos _).le
    have hsrc := (fkSource_bounds_of_coord hm hmono hf k hT x).1
      (continuous_lowerPropSeq s qPos μ k) (fun S hS y ↦ ih hS y)
    have hrec : lowerPropSeq s qPos μ (k + 1) T =
        ∫ t in Icc (0 : ℝ) T, s k * μ * birthMin qPos * lowerPropSeq s qPos μ k (T - t) *
          exp (-t * (birthMax qPos * (1 - s (k + 1)) * (1 - μ))) := by
      rw [lowerPropSeq_succ_rate hs qPos μ k T, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by ring
    change _ ≤ _ + fkMutantInflux m s qPos qNeg μ f k T x
    rw [hrec]; linarith

/-- Coordinate $\overline{\pi}_k(T)$ of the upper-bound mutational profile ($\pi_0 = 1$). -/
def upperPropCoord (s : ℕ → ℝ) (qPos : Polynomial ℝ) (μ : ℝ) (piHat : ℓ¹(ℕ, ℝ))
    (k : ℕ) (T : ℝ) : ℝ :=
  if k = 0 then 1
  else piHat k * exp (-T * birthMin qPos * (1 - s k) * (1 - μ)) +
    upperErrorCoord s qPos μ piHat k T + alphaSeq μ s k * (birthMax qPos / birthMin qPos) ^ k

@[simp] theorem upperPropCoord_zero (s : ℕ → ℝ) (qPos : Polynomial ℝ) (μ : ℝ) (piHat : ℓ¹(ℕ, ℝ))
    (T : ℝ) : upperPropCoord s qPos μ piHat 0 T = 1 := by simp [upperPropCoord]

theorem upperPropCoord_of_pos (s : ℕ → ℝ) (qPos : Polynomial ℝ) (μ : ℝ) (piHat : ℓ¹(ℕ, ℝ))
    {k : ℕ} (hk : 1 ≤ k) (T : ℝ) :
    upperPropCoord s qPos μ piHat k T =
      piHat k * exp (-T * birthMin qPos * (1 - s k) * (1 - μ)) +
        upperErrorCoord s qPos μ piHat k T +
        alphaSeq μ s k * (birthMax qPos / birthMin qPos) ^ k := by
  rw [upperPropCoord, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

private lemma continuous_upperPropCoord (s : ℕ → ℝ) (qPos : Polynomial ℝ) (μ : ℝ)
    (piHat : ℓ¹(ℕ, ℝ)) (k : ℕ) : Continuous (upperPropCoord s qPos μ piHat k) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · exact continuous_const.congr fun _ ↦ (upperPropCoord_zero _ _ _ _ _).symm
  · have hc_err := continuous_upperErrorCoord s qPos μ piHat k
    exact (by fun_prop : Continuous fun T : ℝ ↦ _).congr fun T ↦
      (upperPropCoord_of_pos s qPos μ piHat hk T).symm

private lemma upperPropCoord_nonneg {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) {piHat : ℓ¹(ℕ, ℝ)} (hpi : IsNonnegSeq piHat)
    (k : ℕ) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ upperPropCoord s qPos μ piHat k T := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  · rw [upperPropCoord_of_pos s qPos μ piHat hk]
    exact add_nonneg (add_nonneg (mul_nonneg (hpi k) (exp_pos _).le)
      (upperErrorCoord_nonneg hmono.fitness hmono.birthMax_pos.le hmono.mu_mem.1.le hpi k hT))
      (mul_nonneg (hmono.alphaSeq_pos k).le
        (pow_nonneg (div_nonneg hmono.birthMax_pos.le hmono.birthMin_pos.le) k))

private lemma u_le_upperPropCoord_mul_u_zero {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f)
    {piHat : ℓ¹(ℕ, ℝ)} (hpi : IsNonnegSeq piHat)
    (hratio : ∀ j : ℕ, 1 ≤ j → ∀ᵐ y ∂volume, f y j ≤ piHat j * f y 0)
    (k : ℕ) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    continuousMildSolution m s qPos qNeg μ f T x k ≤
      upperPropCoord s qPos μ piHat k T * continuousMildSolution m s qPos qNeg μ f T x 0 := by
  have hs := hmono.fitness; have hq := hmono.poly
  have hμ : μ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmono.mu_mem; have hfi := hf.initial
  induction k generalizing T x with
  | zero => simp
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
    have hfk := feynman_kac_u_pos hm hs hq hμ hfi hk1 hT.le x
    rw [Nat.add_sub_cancel] at hfk; rw [hfk, upperPropCoord_of_pos s qPos μ piHat hk1]
    have hinit := fkInit_le_piHat_mul hm hmono hf hpi hratio hk1 hT x
    have hsrc := (fkSource_bounds_of_coord hm hmono hf k hT x).2
      (continuous_upperPropCoord s qPos μ piHat k)
      (fun S hS ↦ upperPropCoord_nonneg hmono hpi k hS.le) (fun S hS y ↦ ih hS y)
    let aMin := birthMin qPos * (1 - s (k + 1)) * (1 - μ)
    let Ak := alphaSeq μ s k * (birthMax qPos / birthMin qPos) ^ k
    have ha_pos : 0 < aMin := mul_pos (mul_pos hmono.birthMin_pos (hmono.one_sub_s_pos hk1))
      (sub_pos.mpr hmono.mu_mem.2)
    have hAk_step : (s k * μ * birthMax qPos * Ak) * (∫ t in Icc (0 : ℝ) T, exp (-t * aMin)) ≤
        alphaSeq μ s (k + 1) * (birthMax qPos / birthMin qPos) ^ (k + 1) := by
      rw [integral_Icc_exp_neg_mul ha_pos.ne' hT.le]
      have hdiv := div_le_div_of_nonneg_right (by linarith [exp_pos (-T * aMin)] :
        1 - exp (-T * aMin) ≤ 1) ha_pos.le
      have hc_nn := mul_nonneg (mul_nonneg (mul_nonneg (hs.nonneg k) hμ.1) hmono.birthMax_pos.le)
        (mul_nonneg (hmono.alphaSeq_pos k).le
          (pow_nonneg (div_nonneg hmono.birthMax_pos.le hmono.birthMin_pos.le) k))
      refine (mul_le_mul_of_nonneg_left hdiv hc_nn).trans_eq ?_
      dsimp only [Ak, aMin]; rw [alphaSeq_succ, pow_succ]
      field_simp [(sub_pos.mpr hmono.mu_mem.2).ne', (hmono.one_sub_s_pos hk1).ne',
        hmono.birthMin_pos.ne']
    have hint_bound : (∫ t in Icc (0 : ℝ) T, s k * μ * birthMax qPos *
          upperPropCoord s qPos μ piHat k (T - t) * exp (-t * aMin)) ≤
        upperErrorCoord s qPos μ piHat (k + 1) T +
          alphaSeq μ s (k + 1) * (birthMax qPos / birthMin qPos) ^ (k + 1) := by
      rcases k.eq_zero_or_pos with rfl | hk
      · simp only [upperPropCoord_zero, mul_one, upperErrorCoord_one, zero_add]
        have heq : (∫ t in Icc (0 : ℝ) T, s 0 * μ * birthMax qPos * exp (-t * aMin)) =
            (s 0 * μ * birthMax qPos * Ak) * ∫ t in Icc (0 : ℝ) T, exp (-t * aMin) := by
          rw [← integral_const_mul]; dsimp only [Ak]; simp [alphaSeq_zero]
        exact heq ▸ hAk_step
      · let g₁ : ℝ → ℝ := fun t ↦ (μ * birthMax qPos * s k * piHat k) *
          exp (-t * birthMin qPos * (1 - s (k + 1)) * (1 - μ) -
            (T - t) * birthMin qPos * (1 - s k) * (1 - μ))
        let g₂ : ℝ → ℝ := fun t ↦ (μ * birthMax qPos * s k) *
          (exp (-t * birthMin qPos * (1 - s (k + 1)) * (1 - μ)) *
            upperErrorCoord s qPos μ piHat k (T - t))
        let g₃ : ℝ → ℝ := fun t ↦ (s k * μ * birthMax qPos * Ak) * exp (-t * aMin)
        have hc_err := continuous_upperErrorCoord s qPos μ piHat k
        have hc₁ : Continuous g₁ := by dsimp [g₁]; fun_prop
        have hc₂ : Continuous g₂ := by dsimp [g₂]; fun_prop
        have hc₃ : Continuous g₃ := by dsimp [g₃]; fun_prop
        have hpt : (∫ t in Icc (0 : ℝ) T, s k * μ * birthMax qPos *
              upperPropCoord s qPos μ piHat k (T - t) * exp (-t * aMin)) =
            (∫ t in Icc (0 : ℝ) T, g₁ t) + (∫ t in Icc (0 : ℝ) T, g₂ t) +
              (∫ t in Icc (0 : ℝ) T, g₃ t) := by
          rw [← integral_add hc₁.integrableOn_Icc hc₂.integrableOn_Icc]
          simp only [← Pi.add_apply]
          rw [← integral_add (hc₁.integrableOn_Icc.add hc₂.integrableOn_Icc) hc₃.integrableOn_Icc]
          refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
          simp only [Pi.add_apply]; rw [upperPropCoord_of_pos s qPos μ piHat hk]
          dsimp only [g₁, g₂, g₃, aMin, Ak]
          have he1 : exp (-(T - t) * birthMin qPos * (1 - s k) * (1 - μ)) *
              exp (-t * (birthMin qPos * (1 - s (k + 1)) * (1 - μ))) =
              exp (-t * birthMin qPos * (1 - s (k + 1)) * (1 - μ) -
                (T - t) * birthMin qPos * (1 - s k) * (1 - μ)) := by
            rw [← exp_add]; congr 1; ring
          have he2 : exp (-t * (birthMin qPos * (1 - s (k + 1)) * (1 - μ))) =
              exp (-t * birthMin qPos * (1 - s (k + 1)) * (1 - μ)) := by congr 1; ring
          have hbig : s k * μ * birthMax qPos *
              (piHat k * exp (-(T - t) * birthMin qPos * (1 - s k) * (1 - μ)) +
                upperErrorCoord s qPos μ piHat k (T - t) +
                alphaSeq μ s k * (birthMax qPos / birthMin qPos) ^ k) *
              exp (-t * (birthMin qPos * (1 - s (k + 1)) * (1 - μ))) =
            (μ * birthMax qPos * s k * piHat k) *
                (exp (-(T - t) * birthMin qPos * (1 - s k) * (1 - μ)) *
                  exp (-t * (birthMin qPos * (1 - s (k + 1)) * (1 - μ)))) +
              (μ * birthMax qPos * s k) *
                (exp (-t * (birthMin qPos * (1 - s (k + 1)) * (1 - μ))) *
                  upperErrorCoord s qPos μ piHat k (T - t)) +
              (s k * μ * birthMax qPos * (alphaSeq μ s k * (birthMax qPos / birthMin qPos) ^ k)) *
                exp (-t * (birthMin qPos * (1 - s (k + 1)) * (1 - μ))) := by ring
          rw [hbig, he1, he2]
        rw [hpt]; dsimp only [g₁, g₂, g₃]
        rw [integral_const_mul, integral_const_mul, integral_const_mul]
        exact add_le_add (upperErrorCoord_conv_step hmono hpi hk hT.le) hAk_step
    have hu0_nn := (continuousMildSolution_zero_pos hm hmono hf hT x).le
    change _ + fkMutantInflux m s qPos qNeg μ f k T x ≤ _
    linarith [hsrc.trans (mul_le_mul_of_nonneg_right hint_bound hu0_nn)]

/-- Spatially uniform two-sided bounds on $u_k(T, x)$ ($k \ge 1$) relative to $u_0(T, x)$. -/
theorem uniform_evolution_mutation_proportions {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f)
    {piHat : ℓ¹(ℕ, ℝ)} (hpi : IsNonnegSeq piHat)
    (hratio : ∀ j : ℕ, 1 ≤ j → ∀ᵐ y ∂volume, f y j ≤ piHat j * f y 0)
    {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    lowerPropSeq s qPos μ k T * continuousMildSolution m s qPos qNeg μ f T x 0 ≤
        continuousMildSolution m s qPos qNeg μ f T x k ∧
      continuousMildSolution m s qPos qNeg μ f T x k ≤
        (piHat k * exp (-T * birthMin qPos * (1 - s k) * (1 - μ)) +
          upperErrorCoord s qPos μ piHat k T +
          alphaSeq μ s k * (birthMax qPos / birthMin qPos) ^ k) *
          continuousMildSolution m s qPos qNeg μ f T x 0 :=
  ⟨lowerPropSeq_mul_u_zero_le hm hmono hf k hT x,
    upperPropCoord_of_pos s qPos μ piHat hk T ▸
      u_le_upperPropCoord_mul_u_zero hm hmono hf hpi hratio k hT x⟩

/-- Uniform equivalence $u_0(T, x) \le \|u(T, x)\|_{\ell_1} \le (1 + A) u_0(T, x)$ for $T > 0$. -/
theorem exists_total_mass_le_const_mul_u_zero {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f) :
    ∃ A : ℝ, 0 < A ∧ ∀ T : ℝ, 0 < T → ∀ x : ℝ,
      continuousMildSolution m s qPos qNeg μ f T x 0 ≤
        ‖continuousMildSolution m s qPos qNeg μ f T x‖ ∧
      ‖continuousMildSolution m s qPos qNeg μ f T x‖ ≤
        (1 + A) * continuousMildSolution m s qPos qNeg μ f T x 0 := by
  obtain ⟨piHat, hpi, hratio0⟩ := hf.ratio_control
  have hratio : ∀ j : ℕ, 1 ≤ j → ∀ᵐ y ∂volume, f y j ≤ piHat j * f y 0 :=
    fun j hj ↦ (hratio0 j hj).mono fun _ h ↦ h.2
  obtain ⟨B, _, hB⟩ := exists_norm_upperErrorSeq_le hmono hpi
  let r := birthMax qPos / birthMin qPos
  have hr_nn : 0 ≤ r := div_nonneg hmono.birthMax_pos.le hmono.birthMin_pos.le
  have hα_sum := summable_alphaSeq_mul_pow hmono hr_nn
  let Sα := ∑' k : ℕ, alphaSeq μ s k * r ^ k; let A := max 1 (‖piHat‖ + B + Sα)
  have hshift {w : ℕ → ℝ} (hw : Summable w) (hnn : ∀ j, 0 ≤ w j) (N : ℕ) :
      (∑ k ∈ Finset.range N, w (k + 1)) ≤ ∑' j, w j := by
    refine (((summable_nat_add_iff 1).mpr hw).sum_le_tsum (Finset.range N)
      fun k _ ↦ hnn (k + 1)).trans ?_
    have h1 := hw.sum_add_tsum_nat_add 1; simp only [Finset.sum_range_one] at h1; linarith [hnn 0]
  refine ⟨A, zero_lt_one.trans_le (le_max_left _ _), fun T hT x ↦ ⟨apply_le_norm_lp_one _ 0, ?_⟩⟩
  let u := continuousMildSolution m s qPos qNeg μ f
  have hu_nn := continuousMildSolution_nonneg hm hmono.fitness hmono.poly
    (Ioo_subset_Icc_self hmono.mu_mem) hf.initial hT.le x
  have hu0_nn := hu_nn 0; rw [hu_nn.norm_eq_tsum]
  refine Real.tsum_le_of_sum_range_le hu_nn fun N ↦ ?_
  rcases N with _ | N
  · simp only [Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg (by linarith [zero_lt_one.trans_le (le_max_left 1 (‖piHat‖ + B + Sα))])
      hu0_nn
  · rw [Finset.sum_range_succ']
    have hterm (k : ℕ) : u T x (k + 1) ≤ (piHat (k + 1) + upperErrorSeq s qPos μ piHat T (k + 1) +
        alphaSeq μ s (k + 1) * r ^ (k + 1)) * u T x 0 := by
      have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
      have hexp1 : exp (-T * birthMin qPos * (1 - s (k + 1)) * (1 - μ)) ≤ 1 := exp_le_one_iff.mpr
        (by
          have := mul_nonneg (mul_nonneg (mul_nonneg hT.le hmono.birthMin_pos.le)
            (hmono.one_sub_s_pos hk1).le) (sub_nonneg.mpr hmono.mu_mem.2.le)
          linarith)
      rw [upperErrorSeq_apply hmono.fitness]
      exact (uniform_evolution_mutation_proportions hm hmono hf hpi hratio hk1 hT x).2.trans
        (mul_le_mul_of_nonneg_right (add_le_add (add_le_add
          (mul_le_of_le_one_right (hpi (k + 1)) hexp1) le_rfl) le_rfl) hu0_nn)
    have herr_nn := isNonnegSeq_upperErrorSeq hmono hpi hT.le
    have hsum_pi : (∑ k ∈ Finset.range N, piHat (k + 1)) ≤ ‖piHat‖ :=
      hpi.norm_eq_tsum ▸ hshift (summable_lp_one piHat) hpi N
    have hsum_err : (∑ k ∈ Finset.range N, upperErrorSeq s qPos μ piHat T (k + 1)) ≤ B :=
      (herr_nn.norm_eq_tsum ▸ hshift (summable_lp_one _) herr_nn N).trans (hB T hT.le)
    have hsum_α : (∑ k ∈ Finset.range N, alphaSeq μ s (k + 1) * r ^ (k + 1)) ≤ Sα :=
      hshift hα_sum (fun j ↦ mul_nonneg (hmono.alphaSeq_pos j).le (pow_nonneg hr_nn j)) N
    have hsum_all : (∑ k ∈ Finset.range N, u T x (k + 1)) ≤ A * u T x 0 := by
      refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
      rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_right ((add_le_add (add_le_add hsum_pi hsum_err) hsum_α).trans
        (le_max_right 1 _)) hu0_nn
    linarith

/-- Asymptotic lower-bound mutational equilibrium $\underline{\pi}_\infty \in \ell_1$. -/
def lowerEquilibriumLp (s : ℕ → ℝ) (qPos : Polynomial ℝ) (μ : ℝ) : ℓ¹(ℕ, ℝ) :=
  let := Classical.dec
    (Memℓp (fun k : ℕ ↦ alphaSeq μ s k * (birthMin qPos / birthMax qPos) ^ k) 1)
  if h : Memℓp (fun k : ℕ ↦ alphaSeq μ s k * (birthMin qPos / birthMax qPos) ^ k) 1 then ⟨_, h⟩
  else 0

/-- Asymptotic upper-bound mutational equilibrium $\overline{\pi}_\infty \in \ell_1$. -/
def upperEquilibriumLp (s : ℕ → ℝ) (qPos : Polynomial ℝ) (μ : ℝ) : ℓ¹(ℕ, ℝ) :=
  let := Classical.dec
    (Memℓp (fun k : ℕ ↦ alphaSeq μ s k * (birthMax qPos / birthMin qPos) ^ k) 1)
  if h : Memℓp (fun k : ℕ ↦ alphaSeq μ s k * (birthMax qPos / birthMin qPos) ^ k) 1 then ⟨_, h⟩
  else 0

@[simp] theorem lowerEquilibriumLp_apply {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) (k : ℕ) :
    lowerEquilibriumLp s qPos μ k = alphaSeq μ s k * (birthMin qPos / birthMax qPos) ^ k := by
  have hm := memℓp_alphaSeq_mul_pow hmono.fitness hmono.strictAnti hmono.mu_mem
    (birthMin qPos / birthMax qPos)
  classical simp [lowerEquilibriumLp, hm]

@[simp] theorem upperEquilibriumLp_apply {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) (k : ℕ) :
    upperEquilibriumLp s qPos μ k = alphaSeq μ s k * (birthMax qPos / birthMin qPos) ^ k := by
  have hm := memℓp_alphaSeq_mul_pow hmono.fitness hmono.strictAnti hmono.mu_mem
    (birthMax qPos / birthMin qPos)
  classical simp [upperEquilibriumLp, hm]

theorem memℓp_lowerPropSeq {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) (T : ℝ) :
    Memℓp (fun k : ℕ ↦ lowerPropSeq s qPos μ k T) 1 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun k ↦ (abs_of_nonneg (lowerPropSeq_nonneg hmono k T)).trans_le
      (lowerPropSeq_le_limit hmono k T))
    (summable_alphaSeq_mul_pow hmono (div_nonneg hmono.birthMin_pos.le hmono.birthMax_pos.le))

theorem memℓp_upperPropCoord {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) (piHat : ℓ¹(ℕ, ℝ)) (T : ℝ) :
    Memℓp (fun k : ℕ ↦ upperPropCoord s qPos μ piHat k T) 1 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  let b := |T * birthMin qPos * (1 - μ)|
  have hs2 : Summable (fun k : ℕ ↦ |upperErrorCoord s qPos μ piHat k T|) := by
    simpa [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using
      (memℓp_upperErrorCoord hmono.fitness qPos μ piHat T).summable
        (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
  have hmaj : Summable (fun k : ℕ ↦ (if k = 0 then (1 : ℝ) else 0) +
      (exp b * |piHat k| + |upperErrorCoord s qPos μ piHat k T| +
        alphaSeq μ s k * (birthMax qPos / birthMin qPos) ^ k)) :=
    (summable_of_ne_finset_zero (s := {0}) fun k hk ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (by simpa using hk)).add
      ((((summable_abs_lp_one piHat).mul_left _).add hs2).add
        (summable_alphaSeq_mul_pow hmono
          (div_nonneg hmono.birthMax_pos.le hmono.birthMin_pos.le)))
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hmaj
  rcases k.eq_zero_or_pos with rfl | hk
  · simp only [upperPropCoord_zero, abs_one, ↓reduceIte, upperErrorCoord_zero, abs_zero,
      add_zero, alphaSeq_zero, pow_zero, mul_one, le_add_iff_nonneg_right]
    positivity
  · rw [upperPropCoord_of_pos s qPos μ piHat hk, ite_eq_right_iff.mpr (absurd · hk.ne'), zero_add]
    have hexp : |piHat k * exp (-T * birthMin qPos * (1 - s k) * (1 - μ))| ≤
        exp b * |piHat k| := by
      rw [abs_mul, abs_of_pos (exp_pos _), mul_comm]
      refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ((le_abs_self _).trans ?_)) (abs_nonneg _)
      have h1s : |1 - s k| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (hmono.fitness.le_one k))]
        linarith [hmono.fitness.nonneg k]
      rw [show -T * birthMin qPos * (1 - s k) * (1 - μ) =
        (T * birthMin qPos * (1 - μ)) * (-(1 - s k)) by ring, abs_mul, abs_neg]
      exact (mul_le_mul_of_nonneg_left h1s (abs_nonneg _)).trans_eq (mul_one b)
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hexp le_rfl))
      (le_of_eq (abs_of_nonneg (mul_nonneg (hmono.alphaSeq_pos k).le
        (pow_nonneg (div_nonneg hmono.birthMax_pos.le hmono.birthMin_pos.le) k)))))

/-- Time-dependent $\ell_1$-valued lower-bound mutational profile $\underline{\pi}(T)$. -/
def lowerPropLp (s : ℕ → ℝ) (qPos : Polynomial ℝ) (μ : ℝ) (T : ℝ) : ℓ¹(ℕ, ℝ) :=
  let := Classical.dec (Memℓp (fun k : ℕ ↦ lowerPropSeq s qPos μ k T) 1)
  if h : Memℓp (fun k : ℕ ↦ lowerPropSeq s qPos μ k T) 1 then ⟨_, h⟩ else 0

/-- Time-dependent $\ell_1$-valued upper-bound mutational profile $\overline{\pi}(T)$. -/
def upperPropLp (s : ℕ → ℝ) (qPos : Polynomial ℝ) (μ : ℝ) (piHat : ℓ¹(ℕ, ℝ)) (T : ℝ) :
    ℓ¹(ℕ, ℝ) :=
  let := Classical.dec (Memℓp (fun k : ℕ ↦ upperPropCoord s qPos μ piHat k T) 1)
  if h : Memℓp (fun k : ℕ ↦ upperPropCoord s qPos μ piHat k T) 1 then ⟨_, h⟩ else 0

@[simp] theorem lowerPropLp_apply {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) (T : ℝ) (k : ℕ) :
    lowerPropLp s qPos μ T k = lowerPropSeq s qPos μ k T := by
  have hm := memℓp_lowerPropSeq hmono T; classical simp [lowerPropLp, hm]

@[simp] theorem upperPropLp_apply {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) (piHat : ℓ¹(ℕ, ℝ)) (T : ℝ) (k : ℕ) :
    upperPropLp s qPos μ piHat T k = upperPropCoord s qPos μ piHat k T := by
  have hm := memℓp_upperPropCoord hmono piHat T; classical simp [upperPropLp, hm]

@[simp] theorem lowerPropLp_zero_coord {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) (T : ℝ) :
    lowerPropLp s qPos μ T 0 = 1 := by simp [lowerPropLp_apply hmono]

@[simp] theorem upperPropLp_zero_coord {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) (piHat : ℓ¹(ℕ, ℝ)) (T : ℝ) :
    upperPropLp s qPos μ piHat T 0 = 1 := by simp [upperPropLp_apply hmono]

theorem isNonnegSeq_lowerPropLp {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) (T : ℝ) :
    IsNonnegSeq (lowerPropLp s qPos μ T) := fun k ↦ by
  rw [lowerPropLp_apply hmono]; exact lowerPropSeq_nonneg hmono k T

theorem isNonnegSeq_upperPropLp {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) {piHat : ℓ¹(ℕ, ℝ)} (hpi : IsNonnegSeq piHat)
    {T : ℝ} (hT : 0 ≤ T) : IsNonnegSeq (upperPropLp s qPos μ piHat T) := fun k ↦ by
  rw [upperPropLp_apply hmono]; exact upperPropCoord_nonneg hmono hpi k hT

private lemma tendsto_lp_one_of_dominated {g : ℝ → ℓ¹(ℕ, ℝ)} {L : ℓ¹(ℕ, ℝ)} {M : ℕ → ℝ}
    (hM_sum : Summable M) (hM_nn : ∀ k, 0 ≤ M k)
    (hbdd : ∀ᶠ T in atTop, ∀ k, |g T k - L k| ≤ M k)
    (hlim : ∀ k, Tendsto (fun T ↦ g T k) atTop (𝓝 (L k))) : Tendsto g atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hM_sum.hasSum.tendsto_sum_nat (ε / 2) (half_pos hε)
  have htail_M : (∑' k : ℕ, M (k + N)) < ε / 2 := by
    have hNN := hN N le_rfl; rw [Real.dist_eq, abs_sub_comm] at hNN
    linarith [le_abs_self ((∑' k, M k) - ∑ k ∈ Finset.range N, M k),
      hM_sum.sum_add_tsum_nat_add N]
  have hk0 (k : ℕ) : Tendsto (fun T ↦ |g T k - L k|) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp (hlim k)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hbdd
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_sum_zero (Finset.range N) fun k _ ↦ hk0 k) (ε / 2) (half_pos hε)
  refine ⟨max T₀ T₁, fun T hT ↦ ?_⟩
  rw [dist_eq_norm, norm_lp_one_eq_tsum_abs,
    ← (summable_abs_lp_one (g T - L)).sum_add_tsum_nat_add N]
  have hd := hT₁ T ((le_max_right T₀ T₁).trans hT)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hd
  have hhead : (∑ k ∈ Finset.range N, |(g T - L) k|) < ε / 2 := hd
  have htail : (∑' k : ℕ, |(g T - L) (k + N)|) ≤ ∑' k : ℕ, M (k + N) :=
    Real.tsum_le_of_sum_range_le (fun _ ↦ abs_nonneg _) fun m ↦
      (Finset.sum_le_sum fun k _ ↦ hT₀ T ((le_max_left T₀ T₁).trans hT) (k + N)).trans
        (((summable_nat_add_iff N).mpr hM_sum).sum_le_tsum (Finset.range m)
          fun k _ ↦ hM_nn (k + N))
  linarith

/-- Convergence $\underline{\pi}(T) \to \underline{\pi}_\infty$ in $\ell_1$ as $T \to \infty$. -/
theorem tendsto_lowerPropLp {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) :
    Tendsto (lowerPropLp s qPos μ) atTop (𝓝 (lowerEquilibriumLp s qPos μ)) := by
  refine tendsto_lp_one_of_dominated
    (summable_alphaSeq_mul_pow hmono (div_nonneg hmono.birthMin_pos.le hmono.birthMax_pos.le))
    (fun k ↦ mul_nonneg (hmono.alphaSeq_pos k).le
      (pow_nonneg (div_nonneg hmono.birthMin_pos.le hmono.birthMax_pos.le) k))
    (Eventually.of_forall fun T k ↦ ?_) (fun k ↦ ?_)
  · rw [lowerPropLp_apply hmono, lowerEquilibriumLp_apply hmono, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (lowerPropSeq_le_limit hmono k T))]
    linarith [lowerPropSeq_nonneg hmono k T]
  · rw [lowerEquilibriumLp_apply hmono]
    exact (tendsto_lowerPropSeq hmono k).1.congr fun T ↦ (lowerPropLp_apply hmono T k).symm

/-- Convergence $\overline{\pi}(T) \to \overline{\pi}_\infty$ in $\ell_1$ as $T \to \infty$. -/
theorem tendsto_upperPropLp {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) {piHat : ℓ¹(ℕ, ℝ)} (hpi : IsNonnegSeq piHat) :
    Tendsto (upperPropLp s qPos μ piHat) atTop (𝓝 (upperEquilibriumLp s qPos μ)) := by
  let g : ℝ → ℓ¹(ℕ, ℝ) := fun T ↦ upperPropLp s qPos μ piHat T - upperErrorSeq s qPos μ piHat T
  have hg : Tendsto g atTop (𝓝 (upperEquilibriumLp s qPos μ)) := by
    refine tendsto_lp_one_of_dominated (summable_abs_lp_one piHat) (fun _ ↦ abs_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun T hT k ↦ ?_) (fun k ↦ ?_)
    · change |(upperPropLp s qPos μ piHat T k - upperErrorSeq s qPos μ piHat T k) -
          upperEquilibriumLp s qPos μ k| ≤ |piHat k|
      rw [upperPropLp_apply hmono, upperErrorSeq_apply hmono.fitness,
        upperEquilibriumLp_apply hmono]
      rcases k.eq_zero_or_pos with rfl | hk
      · simp
      · rw [upperPropCoord_of_pos s qPos μ piHat hk,
          show (piHat k * exp (-T * birthMin qPos * (1 - s k) * (1 - μ)) +
              upperErrorCoord s qPos μ piHat k T +
              alphaSeq μ s k * (birthMax qPos / birthMin qPos) ^ k -
              upperErrorCoord s qPos μ piHat k T) -
            alphaSeq μ s k * (birthMax qPos / birthMin qPos) ^ k =
            piHat k * exp (-T * birthMin qPos * (1 - s k) * (1 - μ)) by ring,
          abs_mul, abs_of_pos (exp_pos _)]
        refine mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr ?_)
        have := mul_nonneg (mul_nonneg (mul_nonneg hT hmono.birthMin_pos.le)
          (hmono.one_sub_s_pos hk).le) (sub_nonneg.mpr hmono.mu_mem.2.le)
        linarith
    · rw [upperEquilibriumLp_apply hmono]; rcases k.eq_zero_or_pos with rfl | hk
      · simp only [alphaSeq_zero, pow_zero, mul_one]
        refine tendsto_const_nhds.congr fun T ↦ ?_
        change (1 : ℝ) = upperPropLp s qPos μ piHat T 0 - upperErrorSeq s qPos μ piHat T 0
        simp [upperPropLp_apply hmono, upperErrorSeq_apply hmono.fitness]
      · let r := birthMin qPos * (1 - s k) * (1 - μ)
        have hr_pos : 0 < r := mul_pos (mul_pos hmono.birthMin_pos (hmono.one_sub_s_pos hk))
          (sub_pos.mpr hmono.mu_mem.2)
        have hexp : Tendsto (fun T : ℝ ↦ exp (-T * r)) atTop (𝓝 0) :=
          (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
            (Filter.tendsto_id.atTop_mul_const hr_pos))).congr fun T ↦ by simp [neg_mul]
        have h1 : Tendsto (fun T : ℝ ↦ piHat k * exp (-T * r) +
            alphaSeq μ s k * (birthMax qPos / birthMin qPos) ^ k) atTop
            (𝓝 (alphaSeq μ s k * (birthMax qPos / birthMin qPos) ^ k)) := by
          simpa using (tendsto_const_nhds.mul hexp).add tendsto_const_nhds
        refine h1.congr fun T ↦ ?_
        change piHat k * exp (-T * r) + alphaSeq μ s k * (birthMax qPos / birthMin qPos) ^ k =
          upperPropLp s qPos μ piHat T k - upperErrorSeq s qPos μ piHat T k
        rw [upperPropLp_apply hmono, upperErrorSeq_apply hmono.fitness,
          upperPropCoord_of_pos s qPos μ piHat hk]
        have hexp_eq : exp (-T * r) = exp (-T * birthMin qPos * (1 - s k) * (1 - μ)) := by
          dsimp only [r]; congr 1; ring
        rw [hexp_eq]; ring
  simpa using (hg.add (tendsto_upperErrorSeq_zero hmono hpi)).congr fun T ↦ sub_add_cancel _ _

theorem mutation_proportion_bounds_all_coords {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f)
    {piHat : ℓ¹(ℕ, ℝ)} (hpi : IsNonnegSeq piHat)
    (hratio : ∀ j : ℕ, 1 ≤ j → ∀ᵐ y ∂volume, f y j ≤ piHat j * f y 0)
    (k : ℕ) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    lowerPropLp s qPos μ T k * continuousMildSolution m s qPos qNeg μ f T x 0 ≤
        continuousMildSolution m s qPos qNeg μ f T x k ∧
      continuousMildSolution m s qPos qNeg μ f T x k ≤
        upperPropLp s qPos μ piHat T k * continuousMildSolution m s qPos qNeg μ f T x 0 := by
  rw [lowerPropLp_apply hmono, upperPropLp_apply hmono]
  exact ⟨lowerPropSeq_mul_u_zero_le hm hmono hf k hT x,
    u_le_upperPropCoord_mul_u_zero hm hmono hf hpi hratio k hT x⟩

/-- **Theorem 2.4** (`\label{Paper02_prop_control_proportions}`): existence of non-negative
$\ell_1$-valued bounding mutational profiles $\underline{\pi}(T)$ and $\overline{\pi}(T)$
converging in $\ell_1$ to the lower and upper mutational equilibria and sandwiching every
subpopulation $u_k(T, x)$ relative to $u_0(T, x)$ uniformly over $x \in \mathbb{R}$. -/
theorem exists_mutation_proportion_bounds {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f) :
    ∃ (πLow πUp : ℝ → ℓ¹(ℕ, ℝ)),
      (∀ T : ℝ, 0 ≤ T → IsNonnegSeq (πLow T) ∧ IsNonnegSeq (πUp T)) ∧
      Tendsto πLow atTop (𝓝 (lowerEquilibriumLp s qPos μ)) ∧
      Tendsto πUp atTop (𝓝 (upperEquilibriumLp s qPos μ)) ∧
      (∀ T : ℝ, πLow T 0 = 1 ∧ πUp T 0 = 1) ∧
      ∀ k : ℕ, ∀ T : ℝ, 0 < T → ∀ x : ℝ,
        πLow T k * continuousMildSolution m s qPos qNeg μ f T x 0 ≤
          continuousMildSolution m s qPos qNeg μ f T x k ∧
        continuousMildSolution m s qPos qNeg μ f T x k ≤
          πUp T k * continuousMildSolution m s qPos qNeg μ f T x 0 := by
  obtain ⟨piHat, hpi, hratio0⟩ := hf.ratio_control
  have hratio : ∀ j : ℕ, 1 ≤ j → ∀ᵐ y ∂volume, f y j ≤ piHat j * f y 0 :=
    fun j hj ↦ (hratio0 j hj).mono fun _ h ↦ h.2
  exact ⟨lowerPropLp s qPos μ, upperPropLp s qPos μ piHat,
    fun T hT ↦ ⟨isNonnegSeq_lowerPropLp hmono T, isNonnegSeq_upperPropLp hmono hpi hT⟩,
    tendsto_lowerPropLp hmono, tendsto_upperPropLp hmono hpi,
    fun T ↦ ⟨lowerPropLp_zero_coord hmono T, upperPropLp_zero_coord hmono piHat T⟩,
    fun k T hT x ↦ mutation_proportion_bounds_all_coords hm hmono hf hpi hratio k hT x⟩

/-- Spatially uniform convergence $\lim_{T \to \infty} \sup_{x \in \mathbb{R}} |u_k(T, x) /
u_0(T, x) - \alpha_k| = 0$ when $\mathfrak{Q}_{\min} = \mathfrak{Q}_{\max}$. -/
theorem tendsto_unif_ratio_of_birthMin_eq_birthMax {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f)
    (hEq : birthMin qPos = birthMax qPos) (k : ℕ) :
    Tendsto (fun T : ℝ ↦ ⨆ x : ℝ,
      |continuousMildSolution m s qPos qNeg μ f T x k /
          continuousMildSolution m s qPos qNeg μ f T x 0 - alphaSeq μ s k|) atTop (𝓝 0) := by
  obtain ⟨piHat, hpi, hratio0⟩ := hf.ratio_control
  have hratio : ∀ j : ℕ, 1 ≤ j → ∀ᵐ y ∂volume, f y j ≤ piHat j * f y 0 :=
    fun j hj ↦ (hratio0 j hj).mono fun _ h ↦ h.2
  let E : ℝ → ℝ := fun T ↦ max |lowerPropLp s qPos μ T k - alphaSeq μ s k|
    |upperPropLp s qPos μ piHat T k - alphaSeq μ s k|
  have hcoord {g : ℝ → ℓ¹(ℕ, ℝ)} {L : ℓ¹(ℕ, ℝ)} (hg : Tendsto g atTop (𝓝 L))
      (hL : L k = alphaSeq μ s k) :
      Tendsto (fun T : ℝ ↦ |g T k - alphaSeq μ s k|) atTop (𝓝 0) := by
    have h1 := ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k).continuous.tendsto L).comp hg
    have h2 : Tendsto (fun T : ℝ ↦ g T k) atTop (𝓝 (alphaSeq μ s k)) :=
      (show (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k) L = alphaSeq μ s k from hL) ▸ h1
    simpa only [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp h2
  have hbm_ne := hmono.birthMax_pos.ne'
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    simpa [E] using (hcoord (tendsto_lowerPropLp hmono)
      (by rw [lowerEquilibriumLp_apply hmono, hEq, div_self hbm_ne, one_pow, mul_one])).max
      (hcoord (tendsto_upperPropLp hmono hpi)
        (by rw [upperEquilibriumLp_apply hmono, hEq, div_self hbm_ne, one_pow, mul_one]))
  have hpt {T : ℝ} (hT : 0 < T) (x : ℝ) :
      |continuousMildSolution m s qPos qNeg μ f T x k /
          continuousMildSolution m s qPos qNeg μ f T x 0 - alphaSeq μ s k| ≤ E T := by
    have hu0_pos := continuousMildSolution_zero_pos hm hmono hf hT x
    obtain ⟨h1, h2⟩ := mutation_proportion_bounds_all_coords hm hmono hf hpi hratio k hT x
    have hdiv1 := (le_div_iff₀ hu0_pos).mpr h1; have hdiv2 := (div_le_iff₀ hu0_pos).mpr h2
    have hlow_abs := neg_abs_le (lowerPropLp s qPos μ T k - alphaSeq μ s k)
    have hup_abs := le_abs_self (upperPropLp s qPos μ piHat T k - alphaSeq μ s k)
    have hmax1 : -E T ≤ -|lowerPropLp s qPos μ T k - alphaSeq μ s k| :=
      neg_le_neg (le_max_left _ _)
    have hmax2 : |upperPropLp s qPos μ piHat T k - alphaSeq μ s k| ≤ E T := le_max_right _ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine squeeze_zero' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
    ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ciSup_le fun x ↦ hpt hT x) hE_lim
  exact (abs_nonneg _).trans (le_ciSup ⟨E T, forall_mem_range.mpr fun x ↦ hpt hT x⟩ (0 : ℝ))

end Papers.arxiv_2607_12864
