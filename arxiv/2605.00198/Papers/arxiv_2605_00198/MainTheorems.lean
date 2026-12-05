module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Sarantsev, "Fast Convergence for
   Weighted Least Squares Estimates", arXiv:2605.00198, https://arxiv.org/abs/2605.00198.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00198.RegularVariationAux
public import Papers.arxiv_2605_00198.WlsAndFisher
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Tight

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Main Asymptotic Theorems for WLS and Gaussian MLE (`thm:main` and `thm:general`)

This module proves the two main theorems of `arXiv:2605.00198` ("Fast Convergence for Weighted
Least Squares Estimates" by Andrey Sarantsev) under standard Lean axioms:

- **Theorem 1 (`thm:main`)**:
  - Part (A) (repaired limit `V / √U_β`, see `README.md#formalization-notes`): when `Z_0 ~ N(0, 1)`,
    `β ∈ (0, 1)`,
    and `G` is regularly varying of index `β` at `0⁺`,
    `√B(n) * (μ̂_n - μ) ⟶^d V / √U_β` for independent `V ~ N(0, 1)` and `U_β ~ stableSubLaw β`.
  - Part (B): when `Z_0 ~ N(0, 1)` and `G` is regularly varying of index `1` at `0⁺`,
    `√A(n) * (μ̂_n - μ) ⟶^d V` (`E[1/W] = ∞` is redundant for Part (B), just as in Theorem 2).
- **Theorem 2 (`thm:general`)**:
  - For general noise `Z` with `E[Z] = 0`, `E[Z^2] = 1`, both the `o(B(n))` / `o(A(n))`
    sub-rate concentration limits (`sts-review.tex:370`) and tightness (`IsTightMeasureSet`) of
    `{√B(n) (μ̂_n - μ)}` (`β ∈ (0, 1)`) and `{√A(n) (μ̂_n - μ)}` (`β = 1`).

## Source correspondence

Corresponds to `sts-review.tex` (`arXiv:2605.00198`):
- Theorem 1:
  `tendstoInDistribution_sqrt_scaleB_mul_wlsEstimate_sub`,
  `tendstoInDistribution_sqrt_scaleB_mul_wlsEstimate_sub_prod`,
  `tendstoInDistribution_sqrt_scaleA_mul_wlsEstimate_sub`.
- Theorem 2 (`\label{thm:general}`, `sts-review.tex:370`):
  `tendsto_measureReal_sqrt_mul_wlsEstimate_sub_ge_of_lt_one`,
  `tendsto_measureReal_sqrt_mul_wlsEstimate_sub_ge_of_beta_one`,
  `isTightMeasureSet_sqrt_scaleB_mul_wlsEstimate_sub`,
  `isTightMeasureSet_sqrt_scaleA_mul_wlsEstimate_sub`.

## Formalization Notes

See `README.md#formalization-notes` for Theorem 1(A)'s repaired limit `V / √U_β` (vs `U_β V`
at `sts-review.tex:286`).
-/

public section

namespace Papers.arxiv_2605_00198

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology Asymptotics BoundedContinuousFunction

/-! ### 1. Cutoff and Subordinator Boundary Helpers -/

private noncomputable def bumpCutoffUp (a b : ℝ) :
    BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun u ↦ max 0 (min 1 ((u - a) / (b - a))),
      continuous_const.max
        (continuous_const.min ((continuous_id.sub continuous_const).div_const _))⟩
    2 (fun x y ↦ by
      dsimp only [ContinuousMap.coe_mk]
      have hx0 : 0 ≤ max (0 : ℝ) (min 1 ((x - a) / (b - a))) := le_max_left _ _
      have hx1 : max (0 : ℝ) (min 1 ((x - a) / (b - a))) ≤ 1 :=
        max_le zero_le_one (min_le_left _ _)
      have hy0 : 0 ≤ max (0 : ℝ) (min 1 ((y - a) / (b - a))) := le_max_left _ _
      have hy1 : max (0 : ℝ) (min 1 ((y - a) / (b - a))) ≤ 1 :=
        max_le zero_le_one (min_le_left _ _)
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith)

private lemma bumpCutoffUp_apply (a b u : ℝ) :
    bumpCutoffUp a b u = max 0 (min 1 ((u - a) / (b - a))) := rfl

private lemma bumpCutoffUp_nonneg (a b u : ℝ) :
    0 ≤ bumpCutoffUp a b u := by
  rw [bumpCutoffUp_apply]
  exact le_max_left _ _

private lemma bumpCutoffUp_le_one (a b u : ℝ) :
    bumpCutoffUp a b u ≤ 1 := by
  rw [bumpCutoffUp_apply]
  exact max_le zero_le_one (min_le_left _ _)

private lemma bumpCutoffUp_eq_zero {a b : ℝ} (hab : a < b) {u : ℝ} (hu : u ≤ a) :
    bumpCutoffUp a b u = 0 := by
  rw [bumpCutoffUp_apply]
  have hle : (u - a) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (sub_pos.mpr hab).le
  exact max_eq_left ((min_le_right _ _).trans hle)

private lemma bumpCutoffUp_eq_one {a b : ℝ} (hab : a < b) {u : ℝ} (hu : b ≤ u) :
    bumpCutoffUp a b u = 1 := by
  rw [bumpCutoffUp_apply]
  have hge : 1 ≤ (u - a) / (b - a) := (one_le_div (sub_pos.mpr hab)).mpr (by linarith)
  rw [min_eq_left hge, max_eq_right zero_le_one]

private noncomputable def bumpCutoffDown (a b : ℝ) :
    BoundedContinuousFunction ℝ ℝ :=
  1 - bumpCutoffUp a b

private lemma bumpCutoffDown_apply (a b u : ℝ) :
    bumpCutoffDown a b u = 1 - bumpCutoffUp a b u := rfl

private lemma bumpCutoffDown_nonneg (a b u : ℝ) :
    0 ≤ bumpCutoffDown a b u := by
  rw [bumpCutoffDown_apply]
  linarith [bumpCutoffUp_le_one a b u]

private lemma bumpCutoffDown_le_one (a b u : ℝ) :
    bumpCutoffDown a b u ≤ 1 := by
  rw [bumpCutoffDown_apply]
  linarith [bumpCutoffUp_nonneg a b u]

private lemma bumpCutoffDown_eq_one {a b : ℝ} (hab : a < b) {u : ℝ} (hu : u ≤ a) :
    bumpCutoffDown a b u = 1 := by
  rw [bumpCutoffDown_apply, bumpCutoffUp_eq_zero hab hu, sub_zero]

private lemma bumpCutoffDown_eq_zero {a b : ℝ} (hab : a < b) {u : ℝ} (hu : b ≤ u) :
    bumpCutoffDown a b u = 0 := by
  rw [bumpCutoffDown_apply, bumpCutoffUp_eq_one hab hu, sub_self]

private lemma exists_stableSubLaw_Iic_lt {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, (stableSubLaw β).real (Iic (2 * δ)) < ε := by
  have : IsProbabilityMeasure (stableSubLaw β) := isProbabilityMeasure_stableSubLaw hβ0 hβ1
  let s : ℕ → Set ℝ := fun k ↦ Iic ((1 : ℝ) / ((k : ℝ) + 1))
  have hs_meas : ∀ k, NullMeasurableSet (s k) (stableSubLaw β) :=
    fun k ↦ measurableSet_Iic.nullMeasurableSet
  have hs_anti : Antitone s := fun m n hmn ↦ Iic_subset_Iic.mpr
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1))
  have hs_inter : ⋂ k : ℕ, s k = Iic (0 : ℝ) := by
    ext x
    simp only [s, mem_iInter, mem_Iic]
    refine ⟨fun h ↦ le_of_forall_pos_le_add fun r hr ↦ ?_, fun hx k ↦ hx.trans (by positivity)⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
    have hk' := h k
    linarith
  have htend := tendsto_measure_iInter_atTop hs_meas hs_anti ⟨0, measure_ne_top _ _⟩
  rw [hs_inter, stableSubLaw_Iic_zero hβ0 hβ1] at htend
  have htend_real : Tendsto (fun k ↦ (stableSubLaw β).real (s k)) atTop (𝓝 0) :=
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend).congr fun _ ↦ rfl
  obtain ⟨k, hk⟩ := (htend_real.eventually (eventually_lt_nhds hε)).exists
  refine ⟨1 / (2 * ((k : ℝ) + 1)), by positivity, ?_⟩
  rwa [show 2 * (1 / (2 * ((k : ℝ) + 1))) = 1 / ((k : ℝ) + 1) by field_simp]

private lemma eventually_measureReal_invWeightSum_div_scaleB_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X W Z : ℕ → Ω → ℝ} {gZ gW : ℝ → ℝ} {μ β : ℝ}
    (hbasic : IsBasicAssumption P (Z 0) (W 0) gZ gW) (hiid : IsIidSample P X W Z μ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) β)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ n in atTop, P.real {ω | invWeightSum W n ω / scaleB gW n ≤ δ} < η := by
  have : IsProbabilityMeasure (stableSubLaw β) := isProbabilityMeasure_stableSubLaw hβ0 hβ1
  obtain ⟨δ, hδ, hmass⟩ := exists_stableSubLaw_Iic_lt hβ0 hβ1 (half_pos hη)
  let cut : BoundedContinuousFunction ℝ ℝ := bumpCutoffDown δ (2 * δ)
  have hmain := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ ((measurable_invWeightSum hiid.measurable_W n).div_const _).aemeasurable)
    aemeasurable_id).mp
      (tendstoInDistribution_invWeightSum_div_scaleB hbasic hiid hβ0 hβ1 hrv) cut
  have hcut_lim_le : ∫ s : ℝ, cut s ∂(stableSubLaw β) ≤
      (stableSubLaw β).real (Iic (2 * δ)) := by
    have hint_cut : Integrable (fun s : ℝ ↦ cut s) (stableSubLaw β) := cut.integrable _
    have hint_ind : Integrable ((Iic (2 * δ)).indicator fun _ : ℝ ↦ (1 : ℝ)) (stableSubLaw β) :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Iic
    have hpt : ∀ s : ℝ, cut s ≤ (Iic (2 * δ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) s := fun s ↦ by
      by_cases hs : s ≤ 2 * δ
      · rw [indicator_of_mem (mem_Iic.mpr hs)]; exact bumpCutoffDown_le_one δ (2 * δ) s
      · rw [indicator_of_notMem (by simpa [mem_Iic] using hs),
          bumpCutoffDown_eq_zero (by linarith) (not_le.mp hs).le]
    calc ∫ s : ℝ, cut s ∂(stableSubLaw β)
        ≤ ∫ s : ℝ, (Iic (2 * δ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) s ∂(stableSubLaw β) :=
          integral_mono hint_cut hint_ind hpt
      _ = (stableSubLaw β).real (Iic (2 * δ)) := by
          rw [integral_indicator measurableSet_Iic, integral_const, smul_eq_mul, mul_one,
            measureReal_restrict_apply MeasurableSet.univ, univ_inter]
  have hlim_lt : ∫ s : ℝ, cut (id s) ∂(stableSubLaw β) < η / 2 :=
    lt_of_le_of_lt hcut_lim_le hmass
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hmain.eventually (eventually_lt_nhds (by linarith :
    ∫ s, cut (id s) ∂(stableSubLaw β) < η / 2 + (η / 2) / 2))] with n hn
  have hmeas_n : Measurable (fun ω ↦ invWeightSum W n ω / scaleB gW n) :=
    (measurable_invWeightSum hiid.measurable_W n).div_const _
  have hset_le : P.real {ω | invWeightSum W n ω / scaleB gW n ≤ δ} ≤
      ∫ ω, cut (invWeightSum W n ω / scaleB gW n) ∂P := by
    let A : Set Ω := {ω | invWeightSum W n ω / scaleB gW n ≤ δ}
    have hA : MeasurableSet A := measurableSet_le hmeas_n measurable_const
    have hint_ind : Integrable (A.indicator fun _ : Ω ↦ (1 : ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator hA
    have hint_cut : Integrable (fun ω ↦ cut (invWeightSum W n ω / scaleB gW n)) P :=
      Integrable.of_bound (cut.continuous.measurable.comp hmeas_n).aestronglyMeasurable
        ‖cut‖ (ae_of_all _ fun _ ↦ cut.norm_coe_le_norm _)
    have hpt : ∀ ω, A.indicator (fun _ : Ω ↦ (1 : ℝ)) ω ≤
        cut (invWeightSum W n ω / scaleB gW n) := fun ω ↦ by
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω, bumpCutoffDown_eq_one (by linarith) (mem_ofPred_eq.mp hω)]
      · rw [indicator_of_notMem hω]; exact bumpCutoffDown_nonneg δ (2 * δ) _
    calc P.real A = ∫ ω, A.indicator (fun _ : Ω ↦ (1 : ℝ)) ω ∂P := by
          rw [integral_indicator hA, integral_const, smul_eq_mul, mul_one,
            measureReal_restrict_apply MeasurableSet.univ, univ_inter]
      _ ≤ ∫ ω, cut (invWeightSum W n ω / scaleB gW n) ∂P :=
          integral_mono hint_ind hint_cut hpt
  linarith

/-! ### 2. Theorem 1 (`thm:main`): Asymptotic Limits for Gaussian Noise -/

private lemma measurable_wlsScaled {Ω : Type*} [MeasurableSpace Ω] {X W : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hW : ∀ i, Measurable (W i)) (μ : ℝ) (c : ℕ → ℝ) (n : ℕ) :
    Measurable (fun ω ↦ √(c n) * (wlsEstimate X W n ω - μ)) :=
  measurable_const.mul ((measurable_wlsEstimate hX hW n).sub measurable_const)

private lemma wlsScaled_eq_stdNormal_div_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X W Z : ℕ → Ω → ℝ} {μ : ℝ} (hiid : IsIidSample P X W Z μ)
    {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    √c * (wlsEstimate X W n ω - μ) =
      stdNormalScaleError Z W n ω / √(invWeightSum W n ω / c) := by
  have hSpos : 0 < invWeightSum W n ω := invWeightSum_pos hiid.pos_W hn ω
  rw [wlsEstimate_sub_eq_div_sqrt hiid hn ω, Real.sqrt_div hSpos.le]
  have hsc : √c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hsS : √(invWeightSum W n ω) ≠ 0 := (Real.sqrt_pos.mpr hSpos).ne'
  field_simp [hsc, hsS]

private lemma continuousAt_gaussianIntegral_div_sqrt (φ : BoundedContinuousFunction ℝ ℝ)
    {u₀ : ℝ} (hu₀ : 0 < u₀) :
    ContinuousAt (fun u : ℝ ↦ ∫ v : ℝ, φ (v / √u) ∂(gaussianReal 0 1)) u₀ := by
  let F : ℝ → ℝ → ℝ := fun u v ↦ φ (v / √u)
  have hF_meas : ∀ᶠ u in 𝓝 u₀, AEStronglyMeasurable (F u) (gaussianReal 0 1) :=
    Eventually.of_forall fun u ↦
      (φ.continuous.measurable.comp (measurable_id.div_const (√u))).aestronglyMeasurable
  have hF_bd : ∀ᶠ u in 𝓝 u₀, ∀ᵐ v ∂(gaussianReal 0 1), ‖F u v‖ ≤ ‖φ‖ :=
    Eventually.of_forall fun u ↦ ae_of_all _ fun v ↦ φ.norm_coe_le_norm _
  have hF_lim : ∀ᵐ v ∂(gaussianReal 0 1), Tendsto (fun u ↦ F u v) (𝓝 u₀) (𝓝 (F u₀ v)) := by
    refine ae_of_all _ fun v ↦ ?_
    exact φ.continuous.continuousAt.tendsto.comp
      (tendsto_const_nhds.div Real.continuous_sqrt.continuousAt.tendsto
        (Real.sqrt_pos.mpr hu₀).ne')
  exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖φ‖) hF_meas hF_bd
    (integrable_const _) hF_lim

private lemma tendstoInDistribution_sqrt_scaleB_mul_wlsEstimate_sub_aux
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X W Z : ℕ → Ω → ℝ} {gZ gW : ℝ → ℝ} {μ β : ℝ}
    (hbasic : IsBasicAssumption P (Z 0) (W 0) gZ gW) (hiid : IsIidSample P X W Z μ)
    (hZgauss : HasLaw (Z 0) (gaussianReal 0 1) P) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) β) (φ : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ ω, φ (√(scaleB gW n) * (wlsEstimate X W n ω - μ)) ∂P) atTop
      (𝓝 (∫ p : ℝ × ℝ, φ (p.1 / √p.2) ∂((gaussianReal 0 1).prod (stableSubLaw β)))) := by
  have : IsProbabilityMeasure (stableSubLaw β) := isProbabilityMeasure_stableSubLaw hβ0 hβ1
  let ψ : ℝ → ℝ := fun u ↦ ∫ v : ℝ, φ (v / √u) ∂(gaussianReal 0 1)
  have hψ_bd : ∀ u : ℝ, |ψ u| ≤ ‖φ‖ := fun u ↦ by
    calc |ψ u| = ‖∫ v : ℝ, φ (v / √u) ∂(gaussianReal 0 1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ v : ℝ, ‖φ (v / √u)‖ ∂(gaussianReal 0 1) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ, ‖φ‖ ∂(gaussianReal 0 1) := by
          refine integral_mono ?_ (integrable_const ‖φ‖) (fun v ↦ φ.norm_coe_le_norm _)
          exact (Integrable.of_bound
            (φ.continuous.measurable.comp (measurable_id.div_const (√u))).aestronglyMeasurable
            ‖φ‖ (ae_of_all _ fun v ↦ φ.norm_coe_le_norm _)).norm
      _ = ‖φ‖ := by simp
  have hψ_prod : ∀ {ν : Measure ℝ} [IsProbabilityMeasure ν],
      ∫ p : ℝ × ℝ, φ (p.1 / √p.2) ∂((gaussianReal 0 1).prod ν) = ∫ u : ℝ, ψ u ∂ν := by
    intro ν hν
    have hint : Integrable (fun p : ℝ × ℝ ↦ φ (p.1 / √p.2)) ((gaussianReal 0 1).prod ν) :=
      Integrable.of_bound
        (φ.continuous.measurable.comp
          (measurable_fst.div measurable_snd.sqrt)).aestronglyMeasurable
        ‖φ‖ (ae_of_all _ fun _ ↦ φ.norm_coe_le_norm _)
    exact integral_prod_symm _ hint
  have h_lhs : ∀ n : ℕ, 2 ≤ n →
      ∫ ω, φ (√(scaleB gW n) * (wlsEstimate X W n ω - μ)) ∂P =
        ∫ u : ℝ, ψ u ∂(P.map (fun ω ↦ invWeightSum W n ω / scaleB gW n)) := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have hn1r : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hBp : 0 < scaleB gW n := scaleB_pos (fun _ hw ↦ hbasic.pos_gW hw)
      hbasic.integrableOn_gW hbasic.integral_gW hn1r
    have hVlaw := (hasLaw_and_indepFun_stdNormalScaleError hbasic hiid hZgauss hn1).1
    have hVind := (indepFun_stdNormalScaleError_invWeightSum hbasic hiid hZgauss hn1).comp
      measurable_id (measurable_id.div_const (scaleB gW n))
    have hmU : Measurable (fun ω ↦ invWeightSum W n ω / scaleB gW n) :=
      (measurable_invWeightSum hiid.measurable_W n).div_const _
    have hUlaw : HasLaw (fun ω ↦ invWeightSum W n ω / scaleB gW n)
        (P.map (fun ω ↦ invWeightSum W n ω / scaleB gW n)) P := ⟨hmU.aemeasurable, rfl⟩
    have hjoint := (indepFun_iff_hasLaw_prodMk_prod hVlaw hUlaw).mp hVind
    have heq : (fun ω ↦ φ (√(scaleB gW n) * (wlsEstimate X W n ω - μ))) =
        fun ω ↦ φ ((stdNormalScaleError Z W n ω) / √(invWeightSum W n ω / scaleB gW n)) := by
      ext ω; rw [wlsScaled_eq_stdNormal_div_sqrt hiid hBp hn1 ω]
    rw [heq]
    have hm_pair : Measurable (fun ω ↦
        (stdNormalScaleError Z W n ω, invWeightSum W n ω / scaleB gW n)) :=
      (measurable_stdNormalScaleError hiid.measurable_Z hiid.measurable_W n).prodMk hmU
    have hm_f : Measurable (fun p : ℝ × ℝ ↦ φ (p.1 / √p.2)) :=
      φ.continuous.measurable.comp (measurable_fst.div measurable_snd.sqrt)
    change ∫ ω, (fun p : ℝ × ℝ ↦ φ (p.1 / √p.2))
      (stdNormalScaleError Z W n ω, invWeightSum W n ω / scaleB gW n) ∂P = _
    rw [← integral_map hm_pair.aemeasurable hm_f.aestronglyMeasurable, hjoint.map_eq, hψ_prod]
  rw [hψ_prod, Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := ‖φ‖ + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨δ, hδ, h_n_tail⟩ := eventually_measureReal_invWeightSum_div_scaleB_le
    hbasic hiid hβ0 hβ1 hrv (show 0 < ε / (8 * M) by positivity)
  obtain ⟨δ', hδ', h_sub_tail⟩ := exists_stableSubLaw_Iic_lt hβ0 hβ1
    (show 0 < ε / (8 * M) by positivity)
  let δ₀ : ℝ := min δ δ'
  have hδ₀ : 0 < δ₀ := lt_min hδ hδ'
  let χ : BoundedContinuousFunction ℝ ℝ := bumpCutoffUp (δ₀ / 2) δ₀
  have hψχ_cont : Continuous (fun u ↦ χ u * ψ u) := by
    rw [continuous_iff_continuousAt]
    intro u
    rcases lt_or_ge u (δ₀ / 2) with hu | hu
    · have hev : (fun t ↦ χ t * ψ t) =ᶠ[𝓝 u] 0 := by
        filter_upwards [eventually_lt_nhds hu] with t ht
        dsimp only [Pi.zero_apply]
        rw [bumpCutoffUp_eq_zero (by linarith) ht.le, zero_mul]
      exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm
    · have hu_pos : 0 < u := lt_of_lt_of_le (half_pos hδ₀) hu
      exact χ.continuous.continuousAt.mul (continuousAt_gaussianIntegral_div_sqrt φ hu_pos)
  let ψ_cut : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨fun u ↦ χ u * ψ u, hψχ_cont⟩
      (2 * ‖φ‖) (fun x y ↦ by
        dsimp only [ContinuousMap.coe_mk]
        have hx : |χ x * ψ x| ≤ ‖φ‖ := by
          rw [abs_mul, abs_of_nonneg (bumpCutoffUp_nonneg (δ₀ / 2) δ₀ x)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (bumpCutoffUp_le_one (δ₀ / 2) δ₀ x)).trans
            (hψ_bd x)
        have hy : |χ y * ψ y| ≤ ‖φ‖ := by
          rw [abs_mul, abs_of_nonneg (bumpCutoffUp_nonneg (δ₀ / 2) δ₀ y)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (bumpCutoffUp_le_one (δ₀ / 2) δ₀ y)).trans
            (hψ_bd y)
        rw [Real.dist_eq, abs_le]; constructor <;> linarith [abs_le.mp hx, abs_le.mp hy])
  have h_cut_lim := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ ((measurable_invWeightSum hiid.measurable_W n).div_const _).aemeasurable)
    aemeasurable_id).mp (tendstoInDistribution_invWeightSum_div_scaleB hbasic hiid hβ0 hβ1 hrv)
    ψ_cut
  have h_diff_bd : ∀ {ν : Measure ℝ} [IsProbabilityMeasure ν],
      ν.real (Iic δ₀) < ε / (8 * M) →
      |∫ u : ℝ, ψ u ∂ν - ∫ u : ℝ, ψ_cut u ∂ν| < ε / 4 := by
    intro ν hν_prob hν
    have hm_ψ : Measurable ψ := by
      have hm_cont : ContinuousOn ψ (Ioi 0) :=
        fun u hu ↦ (continuousAt_gaussianIntegral_div_sqrt φ (mem_Ioi.mp hu)).continuousWithinAt
      have heq : ψ = (Ioi (0 : ℝ)).piecewise ψ (fun _ ↦ ψ 0) := by
        ext u; by_cases hu : 0 < u
        · simp [Set.piecewise, hu]
        · have hsqrt : √u = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.mp hu)
          simp [Set.piecewise, hu, ψ, hsqrt]
      rw [heq]
      exact hm_cont.measurable_piecewise continuousOn_const measurableSet_Ioi
    have hint_ψ : Integrable ψ ν :=
      Integrable.of_bound hm_ψ.aestronglyMeasurable ‖φ‖ (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs]; exact hψ_bd u)
    have hint_cut : Integrable (fun u ↦ ψ_cut u) ν := ψ_cut.integrable ν
    have hint_ind : Integrable ((Iic δ₀).indicator fun _ : ℝ ↦ ‖φ‖) ν :=
      (integrable_const ‖φ‖).indicator measurableSet_Iic
    have hpt : ∀ u : ℝ, |ψ u - ψ_cut u| ≤ (Iic δ₀).indicator (fun _ : ℝ ↦ ‖φ‖) u := fun u ↦ by
      change |ψ u - χ u * ψ u| ≤ _
      by_cases hu : u ≤ δ₀
      · rw [indicator_of_mem (mem_Iic.mpr hu),
          show ψ u - χ u * ψ u = (1 - χ u) * ψ u by ring, abs_mul,
          abs_of_nonneg (sub_nonneg.mpr (bumpCutoffUp_le_one (δ₀ / 2) δ₀ u))]
        exact (mul_le_of_le_one_left (abs_nonneg _)
          (by linarith [bumpCutoffUp_nonneg (δ₀ / 2) δ₀ u])).trans (hψ_bd u)
      · rw [indicator_of_notMem (by simpa [mem_Iic] using hu),
          bumpCutoffUp_eq_one (by linarith) (not_le.mp hu).le, one_mul, sub_self, abs_zero]
    have h_abs : |∫ u : ℝ, ψ u ∂ν - ∫ u : ℝ, ψ_cut u ∂ν| ≤ ‖φ‖ * ν.real (Iic δ₀) := by
      rw [← integral_sub hint_ψ hint_cut, ← Real.norm_eq_abs]
      calc ‖∫ u : ℝ, (ψ u - ψ_cut u) ∂ν‖
          ≤ ∫ u : ℝ, ‖ψ u - ψ_cut u‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ u : ℝ, (Iic δ₀).indicator (fun _ : ℝ ↦ ‖φ‖) u ∂ν :=
            integral_mono (hint_ψ.sub hint_cut).norm hint_ind fun u ↦ by
              rw [Real.norm_eq_abs]; exact hpt u
        _ = ‖φ‖ * ν.real (Iic δ₀) := by
            rw [integral_indicator measurableSet_Iic, integral_const, smul_eq_mul,
              measureReal_restrict_apply MeasurableSet.univ, univ_inter, mul_comm]
    have hφM : ‖φ‖ < M := lt_add_one _
    calc |∫ u : ℝ, ψ u ∂ν - ∫ u : ℝ, ψ_cut u ∂ν|
        ≤ ‖φ‖ * ν.real (Iic δ₀) := h_abs
      _ ≤ M * ν.real (Iic δ₀) := mul_le_mul_of_nonneg_right hφM.le measureReal_nonneg
      _ < M * (ε / (8 * M)) := mul_lt_mul_of_pos_left hν hM_pos
      _ = ε / 8 := by field_simp [hM_pos.ne']
      _ < ε / 4 := by linarith
  have h_sub_tail' : (stableSubLaw β).real (Iic δ₀) < ε / (8 * M) :=
    (measureReal_mono (Iic_subset_Iic.mpr
      (by linarith [min_le_right δ δ']))).trans_lt h_sub_tail
  have h_sub_err := h_diff_bd h_sub_tail'
  filter_upwards [eventually_ge_atTop 2, h_n_tail,
    h_cut_lim.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))]
    with n hn h_tail h_lim
  rw [h_lhs n hn]
  have h_map_prob : IsProbabilityMeasure (P.map (fun ω ↦ invWeightSum W n ω / scaleB gW n)) :=
    (Measure.isProbabilityMeasure_map_iff
      ((measurable_invWeightSum hiid.measurable_W n).div_const _).aemeasurable).mpr inferInstance
  have h_map_tail :
      (P.map (fun ω ↦ invWeightSum W n ω / scaleB gW n)).real (Iic δ₀) < ε / (8 * M) := by
    have hmU : Measurable (fun ω ↦ invWeightSum W n ω / scaleB gW n) :=
      (measurable_invWeightSum hiid.measurable_W n).div_const _
    rw [Measure.real, Measure.map_apply hmU measurableSet_Iic, ← Measure.real]
    have hsub_le : {ω | invWeightSum W n ω / scaleB gW n ≤ δ₀} ⊆
        {ω | invWeightSum W n ω / scaleB gW n ≤ δ} :=
      fun _ hω ↦ le_trans hω (min_le_left δ δ')
    exact (measureReal_mono hsub_le).trans_lt h_tail
  have h_n_err := h_diff_bd h_map_tail
  have h_map_int : ∫ u, ψ_cut u ∂(P.map (fun ω ↦ invWeightSum W n ω / scaleB gW n)) =
      ∫ ω, ψ_cut (invWeightSum W n ω / scaleB gW n) ∂P :=
    integral_map ((measurable_invWeightSum hiid.measurable_W n).div_const _).aemeasurable
      ψ_cut.continuous.aestronglyMeasurable
  have h_sub_int : ∫ u, ψ_cut u ∂(stableSubLaw β) =
      ∫ s, ψ_cut (id s) ∂(stableSubLaw β) := rfl
  rw [← h_map_int, ← h_sub_int, Real.dist_eq] at h_lim
  rw [Real.dist_eq]
  have h1 := abs_sub_le (∫ u, ψ u ∂(P.map (fun ω ↦ invWeightSum W n ω / scaleB gW n)))
    (∫ u, ψ_cut u ∂(P.map (fun ω ↦ invWeightSum W n ω / scaleB gW n)))
    (∫ u, ψ u ∂(stableSubLaw β))
  have h2 := abs_sub_le (∫ u, ψ_cut u ∂(P.map (fun ω ↦ invWeightSum W n ω / scaleB gW n)))
    (∫ u, ψ_cut u ∂(stableSubLaw β)) (∫ u, ψ u ∂(stableSubLaw β))
  rw [abs_sub_comm (∫ u, ψ_cut u ∂(stableSubLaw β)) (∫ u, ψ u ∂(stableSubLaw β))] at h2
  linarith

/-- Theorem 1(A) (`thm:main`, repaired `eq:beta<1` — see `README.md#formalization-notes`): under
`Z_0 ~ N(0, 1)`,
`β ∈ (0, 1)`, and `cdfW gW` regularly varying of index `β` at `0⁺`, for any independent
`V ~ N(0, 1)` and `U ~ stableSubLaw β` on `(Ω', P')`, `√B(n) * (μ̂_n - μ) →^d V / √U`. -/
theorem tendstoInDistribution_sqrt_scaleB_mul_wlsEstimate_sub
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X W Z : ℕ → Ω → ℝ} {gZ gW : ℝ → ℝ} {μ β : ℝ} {V U : Ω' → ℝ}
    (hbasic : IsBasicAssumption P (Z 0) (W 0) gZ gW)
    (hiid : IsIidSample P X W Z μ)
    (hZgauss : HasLaw (Z 0) (gaussianReal 0 1) P)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) β)
    (hV : HasLaw V (gaussianReal 0 1) P')
    (hU : HasLaw U (stableSubLaw β) P')
    (hVU : IndepFun V U P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(scaleB gW n) * (wlsEstimate X W n ω - μ)) atTop
      (fun ω' ↦ V ω' / √(U ω')) (fun _ ↦ P) P' := by
  have hmVLS : ∀ n : ℕ,
      AEMeasurable (fun ω ↦ √(scaleB gW n) * (wlsEstimate X W n ω - μ)) P :=
    fun n ↦ (measurable_wlsScaled hiid.measurable_X hiid.measurable_W μ
      (scaleB gW ∘ Nat.cast) n).aemeasurable
  have hmLim : AEMeasurable (fun ω' ↦ V ω' / √(U ω')) P' :=
    hV.aemeasurable.div hU.aemeasurable.sqrt
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hmVLS hmLim).mpr fun φ ↦ ?_
  have hjoint := (indepFun_iff_hasLaw_prodMk_prod hV hU).mp hVU
  have hm_f : Measurable (fun p : ℝ × ℝ ↦ φ (p.1 / √p.2)) :=
    φ.continuous.measurable.comp (measurable_fst.div measurable_snd.sqrt)
  have h_eq : ∫ ω', φ (V ω' / √(U ω')) ∂P' =
      ∫ p : ℝ × ℝ, φ (p.1 / √p.2) ∂((gaussianReal 0 1).prod (stableSubLaw β)) := by
    change ∫ ω', (fun p : ℝ × ℝ ↦ φ (p.1 / √p.2)) (V ω', U ω') ∂P' = _
    rw [← integral_map (hV.aemeasurable.prodMk hU.aemeasurable) hm_f.aestronglyMeasurable,
      hjoint.map_eq]
  rw [h_eq]
  exact tendstoInDistribution_sqrt_scaleB_mul_wlsEstimate_sub_aux hbasic hiid hZgauss hβ0 hβ1
    hrv φ

/-- Theorem 1(A) (`thm:main`, canonical product-space target on
`(gaussianReal 0 1).prod (stableSubLaw β)`). -/
theorem tendstoInDistribution_sqrt_scaleB_mul_wlsEstimate_sub_prod
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X W Z : ℕ → Ω → ℝ} {gZ gW : ℝ → ℝ} {μ β : ℝ}
    (hbasic : IsBasicAssumption P (Z 0) (W 0) gZ gW)
    (hiid : IsIidSample P X W Z μ)
    (hZgauss : HasLaw (Z 0) (gaussianReal 0 1) P)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) β) :
    @TendstoInDistribution ℕ ℝ (ℝ × ℝ) (fun _ ↦ Ω) _ _ _ _ _
      (fun (n : ℕ) ω ↦ √(scaleB gW n) * (wlsEstimate X W n ω - μ)) atTop
      (fun p : ℝ × ℝ ↦ p.1 / √p.2) (fun _ ↦ P) (fun _ ↦ inferInstance)
      ((gaussianReal 0 1).prod (stableSubLaw β))
      (@Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _
        inferInstance (isProbabilityMeasure_stableSubLaw hβ0 hβ1)) := by
  have : IsProbabilityMeasure (stableSubLaw β) := isProbabilityMeasure_stableSubLaw hβ0 hβ1
  have hV : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 1)
      ((gaussianReal 0 1).prod (stableSubLaw β)) := by
    refine ⟨measurable_fst.aemeasurable, ?_⟩
    simp
  have hU : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (stableSubLaw β)
      ((gaussianReal 0 1).prod (stableSubLaw β)) := by
    refine ⟨measurable_snd.aemeasurable, ?_⟩
    simp
  have hVU : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ)
      ((gaussianReal 0 1).prod (stableSubLaw β)) :=
    (indepFun_iff_hasLaw_prodMk_prod hV hU).mpr HasLaw.id
  exact tendstoInDistribution_sqrt_scaleB_mul_wlsEstimate_sub hbasic hiid hZgauss hβ0 hβ1 hrv
    hV hU hVU

/-- Theorem 1(B) (`thm:main`, `eq:beta=1`): under `Z_0 ~ N(0, 1)` and `cdfW gW` regularly
varying of index `1` at `0⁺`, `√A(n) * (μ̂_n - μ) →^d V` for any `V ~ N(0, 1)`. Notice that
`E[1/W] = ∞` (`asmp:infty`) is redundant here, just as in Theorem 2(B). -/
theorem tendstoInDistribution_sqrt_scaleA_mul_wlsEstimate_sub
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X W Z : ℕ → Ω → ℝ} {gZ gW : ℝ → ℝ} {μ : ℝ} {V : Ω' → ℝ}
    (hbasic : IsBasicAssumption P (Z 0) (W 0) gZ gW)
    (hiid : IsIidSample P X W Z μ)
    (hZgauss : HasLaw (Z 0) (gaussianReal 0 1) P)
    (hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) 1)
    (hV : HasLaw V (gaussianReal 0 1) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(scaleA gW n) * (wlsEstimate X W n ω - μ)) atTop
      V (fun _ ↦ P) P' := by
  let V_seq : ℕ → Ω → ℝ := fun n ω ↦ stdNormalScaleError Z W n ω
  let s_seq : ℕ → Ω → ℝ := fun n ω ↦ √(invWeightSum W n ω / scaleA gW n)
  have hV_aem : ∀ n, AEMeasurable (V_seq n) P :=
    fun n ↦ (measurable_stdNormalScaleError hiid.measurable_Z hiid.measurable_W n).aemeasurable
  have hs_aem : ∀ n, AEMeasurable (s_seq n) P :=
    fun n ↦ ((measurable_invWeightSum hiid.measurable_W n).div_const _).sqrt.aemeasurable
  have hV_tend :
      TendstoInDistribution V_seq atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
    refine ⟨hV_aem, aemeasurable_id, ?_⟩
    let gProb : ProbabilityMeasure ℝ := ⟨(gaussianReal 0 1).map id, inferInstance⟩
    have hconst : Tendsto (fun _ : ℕ ↦ gProb) atTop (𝓝 gProb) := tendsto_const_nhds
    refine hconst.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact ProbabilityMeasure.toMeasure_injective
      ((hasLaw_and_indepFun_stdNormalScaleError hbasic hiid hZgauss hn).1.map_eq.trans
        Measure.map_id.symm).symm
  have hs_lim : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ |s_seq n ω - 1|}) atTop (𝓝 0) := by
    intro ε hε
    have hU := (tendstoInMeasure_iff_measureReal_dist.mp
      (tendstoInMeasure_invWeightSum_div_scaleA hbasic hiid hrv)) ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_) hU
    intro ω hω
    simp only [mem_ofPred_eq, s_seq] at hω ⊢
    rw [Real.dist_eq]
    have hy_nn : 0 ≤ invWeightSum W n ω / scaleA gW n :=
      div_nonneg (invWeightSum_nonneg hiid.pos_W n ω) (scaleA_nonneg gW (Nat.cast_nonneg n))
    have hsum_ge : 1 ≤ √(invWeightSum W n ω / scaleA gW n) + 1 :=
      le_add_of_nonneg_left (Real.sqrt_nonneg _)
    have hprod : |√(invWeightSum W n ω / scaleA gW n) - 1| ≤
        |invWeightSum W n ω / scaleA gW n - 1| := by
      have hsq : (√(invWeightSum W n ω / scaleA gW n) + 1) *
          (√(invWeightSum W n ω / scaleA gW n) - 1) =
          invWeightSum W n ω / scaleA gW n - 1 := by
        rw [← sq_sub_sq, one_pow, Real.sq_sqrt hy_nn]
      have h_abs : |√(invWeightSum W n ω / scaleA gW n) - 1| *
          (√(invWeightSum W n ω / scaleA gW n) + 1) =
          |invWeightSum W n ω / scaleA gW n - 1| := by
        rw [← abs_of_pos (zero_lt_one.trans_le hsum_ge), mul_comm, ← abs_mul, hsq]
      nlinarith [abs_nonneg (√(invWeightSum W n ω / scaleA gW n) - 1)]
    exact hω.trans hprod
  have hZ_law : HasLaw (id : ℝ → ℝ) (gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩)
      (gaussianReal 0 1) := by
    have hv : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; simp
    rw [hv]; exact HasLaw.id
  have hdiv := tendstoInDistribution_div_gaussianReal_std zero_lt_one hV_tend hZ_law hV
    hs_aem hs_lim
  refine ⟨fun n ↦ (measurable_wlsScaled hiid.measurable_X hiid.measurable_W μ
    (scaleA gW ∘ Nat.cast) n).aemeasurable, hV.aemeasurable, ?_⟩
  refine hdiv.tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : 1 ≤ n := by omega
  have hn1r : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hAp : 0 < scaleA gW n := scaleA_pos (fun _ hw ↦ hbasic.pos_gW hw)
    hbasic.integrableOn_gW hbasic.integral_gW hn1r
  have heq : (fun ω ↦ V_seq n ω / s_seq n ω) =
      fun ω ↦ √(scaleA gW n) * (wlsEstimate X W n ω - μ) := by
    ext ω; exact (wlsScaled_eq_stdNormal_div_sqrt hiid hAp hn1 ω).symm
  exact ProbabilityMeasure.toMeasure_injective (by simp [heq])

/-! ### 3. Theorem 2 (`thm:general`): Sub-Rate Concentration and Tightness for General `Z` -/

/-- Theorem 2 (`thm:general`), `sts-review.tex:370` for `β ∈ (0, 1)`: for general noise `Z` with
`E[Z] = 0`, `E[Z^2] = 1` and any positive sequence `C(n) = o(B(n))`,
`P(√C(n) |μ̂_n - μ| ≥ ε) → 0`. -/
theorem tendsto_measureReal_sqrt_mul_wlsEstimate_sub_ge_of_lt_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X W Z : ℕ → Ω → ℝ} {gZ gW : ℝ → ℝ} {μ β : ℝ}
    (hbasic : IsBasicAssumption P (Z 0) (W 0) gZ gW)
    (hiid : IsIidSample P X W Z μ)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) β)
    {C : ℕ → ℝ} (hC_pos : ∀ᶠ n in atTop, 0 < C n)
    (hC_o : Tendsto (fun n ↦ C n / scaleB gW n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε ≤ √(C n) * |wlsEstimate X W n ω - μ|}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ, hδ, h_tail⟩ := eventually_measureReal_invWeightSum_div_scaleB_le hbasic hiid hβ0 hβ1
    hrv (half_pos hη)
  let δ_split : ℝ := (η / 2) * ε ^ 2
  have hδ_split : 0 < δ_split := by positivity
  filter_upwards [eventually_ge_atTop 2, hC_pos, h_tail,
    hC_o.eventually (eventually_lt_nhds (mul_pos hδ_split hδ))] with n hn hCn htail hCo
  have hn1 : 1 ≤ n := by omega
  have hn1r : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hBp : 0 < scaleB gW n := scaleB_pos (fun _ hw ↦ hbasic.pos_gW hw)
    hbasic.integrableOn_gW hbasic.integral_gW hn1r
  have hsplit := measureReal_abs_sub_ge_split hbasic hiid hn1 hCn hδ_split hε
  have hsub : {ω | δ_split < C n / invWeightSum W n ω} ⊆
      {ω | invWeightSum W n ω / scaleB gW n ≤ δ} := fun ω hω ↦ by
    have hSpos : 0 < invWeightSum W n ω := invWeightSum_pos hiid.pos_W hn1 ω
    simp only [mem_ofPred_eq] at hω ⊢
    have h1 : δ_split * invWeightSum W n ω < C n := (lt_div_iff₀ hSpos).mp hω
    have h2 : C n ≤ δ_split * δ * scaleB gW n := ((div_le_iff₀ hBp).mp hCo.le).trans_eq (by ring)
    have h3 : δ_split * invWeightSum W n ω < δ_split * (δ * scaleB gW n) := by linarith
    exact (div_le_iff₀ hBp).mpr ((mul_lt_mul_iff_right₀ hδ_split).mp h3).le
  have h1 : P.real {ω | δ_split < C n / invWeightSum W n ω} < η / 2 :=
    (measureReal_mono hsub).trans_lt htail
  have h2 : δ_split / ε ^ 2 = η / 2 := by dsimp only [δ_split]; field_simp [hε.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

/-- Theorem 2 (`thm:general`), `sts-review.tex:370` for `β = 1`: for general noise `Z` with
`E[Z] = 0`, `E[Z^2] = 1` and any positive sequence `C(n) = o(A(n))`,
`P(√C(n) |μ̂_n - μ| ≥ ε) → 0`. -/
theorem tendsto_measureReal_sqrt_mul_wlsEstimate_sub_ge_of_beta_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X W Z : ℕ → Ω → ℝ} {gZ gW : ℝ → ℝ} {μ : ℝ}
    (hbasic : IsBasicAssumption P (Z 0) (W 0) gZ gW)
    (hiid : IsIidSample P X W Z μ)
    (hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) 1)
    {C : ℕ → ℝ} (hC_pos : ∀ᶠ n in atTop, 0 < C n)
    (hC_o : Tendsto (fun n ↦ C n / scaleA gW n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε ≤ √(C n) * |wlsEstimate X W n ω - μ|}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have h_in_meas := (tendstoInMeasure_iff_measureReal_dist.mp
    (tendstoInMeasure_invWeightSum_div_scaleA hbasic hiid hrv)) (1 / 2) (by norm_num)
  let δ_split : ℝ := (η / 2) * ε ^ 2
  have hδ_split : 0 < δ_split := by positivity
  filter_upwards [eventually_ge_atTop 2, hC_pos,
    h_in_meas.eventually (eventually_lt_nhds (half_pos hη)),
    hC_o.eventually (eventually_lt_nhds (mul_pos hδ_split (by norm_num : (0 : ℝ) < 1 / 2)))]
    with n hn hCn h_tail hCo
  have hn1 : 1 ≤ n := by omega
  have hn1r : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hAp : 0 < scaleA gW n := scaleA_pos (fun _ hw ↦ hbasic.pos_gW hw)
    hbasic.integrableOn_gW hbasic.integral_gW hn1r
  have hsplit := measureReal_abs_sub_ge_split hbasic hiid hn1 hCn hδ_split hε
  have hsub : {ω | δ_split < C n / invWeightSum W n ω} ⊆
      {ω | (1 / 2 : ℝ) ≤ dist (invWeightSum W n ω / scaleA gW n) 1} := fun ω hω ↦ by
    have hSpos : 0 < invWeightSum W n ω := invWeightSum_pos hiid.pos_W hn1 ω
    simp only [mem_ofPred_eq] at hω ⊢
    have h1 : δ_split * invWeightSum W n ω < C n := (lt_div_iff₀ hSpos).mp hω
    have h2 : C n ≤ δ_split * (1 / 2) * scaleA gW n :=
      ((div_le_iff₀ hAp).mp hCo.le).trans_eq (by ring)
    have h3 : δ_split * invWeightSum W n ω < δ_split * ((1 / 2) * scaleA gW n) := by linarith
    have h4 : invWeightSum W n ω / scaleA gW n ≤ 1 / 2 :=
      (div_le_iff₀ hAp).mpr ((mul_lt_mul_iff_right₀ hδ_split).mp h3).le
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  have h1 : P.real {ω | δ_split < C n / invWeightSum W n ω} < η / 2 :=
    (measureReal_mono hsub).trans_lt h_tail
  have h2 : δ_split / ε ^ 2 = η / 2 := by dsimp only [δ_split]; field_simp [hε.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

private lemma isTightMeasureSet_of_eventually_measureReal_abs_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ M > 0, ∃ N : ℕ, ∀ n ≥ N, P.real {ω | M ≤ |Y n ω|} ≤ ε) :
    IsTightMeasureSet (Set.range fun n : ℕ ↦ P.map (Y n)) := by
  have h_empty : IsTightMeasureSet (∅ : Set (Measure ℝ)) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    exact fun _ _ ↦ ⟨∅, isCompact_empty, fun _ h ↦ False.elim h⟩
  have h_fin : ∀ N : ℕ, IsTightMeasureSet (⋃ n ∈ Finset.range N, {P.map (Y n)}) := by
    intro N
    induction N with
    | zero => simpa using h_empty
    | succ N ih =>
        have hsplit : (⋃ n ∈ Finset.range (N + 1), ({P.map (Y n)} : Set (Measure ℝ))) =
            {P.map (Y N)} ∪ ⋃ n ∈ Finset.range N, ({P.map (Y n)} : Set (Measure ℝ)) := by
          ext μ
          simp only [mem_iUnion, mem_singleton_iff, mem_union, Finset.mem_range, Nat.lt_succ_iff]
          constructor
          · rintro ⟨n, hn, rfl⟩
            rcases eq_or_lt_of_le hn with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨n, hlt, rfl⟩
          · rintro (rfl | ⟨n, hn, rfl⟩)
            · exact ⟨N, le_rfl, rfl⟩
            · exact ⟨n, hn.le, rfl⟩
        rw [hsplit]
        have : IsProbabilityMeasure (P.map (Y N)) :=
          (Measure.isProbabilityMeasure_map_iff (hY N).aemeasurable).mpr inferInstance
        exact isTightMeasureSet_singleton.union ih
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  let ε' : ℝ≥0∞ := min 1 ε
  have hε'_pos : 0 < ε' := lt_min one_pos hε
  have hε'_lt_top : ε' < ⊤ := lt_of_le_of_lt (min_le_left _ _) ENNReal.one_lt_top
  obtain ⟨M, hM, N, hN⟩ := htail ε'.toReal (ENNReal.toReal_pos hε'_pos.ne' hε'_lt_top.ne)
  have h_fin_tight := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (h_fin N))
    ε hε
  obtain ⟨K₁, hK₁_comp, hK₁_le⟩ := h_fin_tight
  let K : Set ℝ := K₁ ∪ Icc (-M) M
  refine ⟨K, hK₁_comp.union isCompact_Icc, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n < N
  · refine (measure_mono (compl_subset_compl.mpr subset_union_left)).trans ?_
    exact hK₁_le (P.map (Y n)) (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩)
  · have hn_ge : N ≤ n := not_lt.mp hn
    have hcomp_sub : Kᶜ ⊆ (Icc (-M) M)ᶜ := compl_subset_compl.mpr subset_union_right
    have hpre : (Y n) ⁻¹' (Icc (-M) M)ᶜ ⊆ {ω | M ≤ |Y n ω|} := fun ω hω ↦ by
      rw [mem_preimage, mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hω
      rw [mem_ofPred_eq]
      rcases hω with h | h
      · exact ((lt_neg.mp h).trans_le (neg_le_abs _)).le
      · exact (h.trans_le (le_abs_self _)).le
    calc (P.map (Y n)) Kᶜ ≤ (P.map (Y n)) (Icc (-M) M)ᶜ := measure_mono hcomp_sub
      _ = P ((Y n) ⁻¹' (Icc (-M) M)ᶜ) :=
          Measure.map_apply (hY n) measurableSet_Icc.compl
      _ ≤ P {ω | M ≤ |Y n ω|} := measure_mono hpre
      _ = ENNReal.ofReal (P.real {ω | M ≤ |Y n ω|}) := by
          rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]
      _ ≤ ENNReal.ofReal ε'.toReal := ENNReal.ofReal_le_ofReal (hN n hn_ge)
      _ = ε' := ENNReal.ofReal_toReal hε'_lt_top.ne
      _ ≤ ε := min_le_right _ _

/-- Theorem 2(A) (`thm:general`): for general noise `Z` with `E[Z] = 0`, `E[Z^2] = 1` and
`β ∈ (0, 1)`, the sequence of laws of `√B(n) * (μ̂_n - μ)` is tight (`IsTightMeasureSet`). -/
theorem isTightMeasureSet_sqrt_scaleB_mul_wlsEstimate_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X W Z : ℕ → Ω → ℝ} {gZ gW : ℝ → ℝ} {μ β : ℝ}
    (hbasic : IsBasicAssumption P (Z 0) (W 0) gZ gW)
    (hiid : IsIidSample P X W Z μ)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) β) :
    IsTightMeasureSet
      (Set.range fun n : ℕ ↦ P.map (fun ω ↦ √(scaleB gW n) * (wlsEstimate X W n ω - μ))) := by
  refine isTightMeasureSet_of_eventually_measureReal_abs_ge
    (measurable_wlsScaled hiid.measurable_X hiid.measurable_W μ (scaleB gW ∘ Nat.cast))
    fun ε hε ↦ ?_
  obtain ⟨δ, hδ, h_tail⟩ := eventually_measureReal_invWeightSum_div_scaleB_le hbasic hiid hβ0 hβ1
    hrv (half_pos hε)
  let M : ℝ := √(2 / (δ * ε))
  have hM : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have hM_sq : M ^ 2 = 2 / (δ * ε) := Real.sq_sqrt (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_ge_atTop 2 |>.and h_tail)
  refine ⟨M, hM, N, fun n hn ↦ ?_⟩
  obtain ⟨hn2, h_n_tail⟩ := hN n hn
  have hn1 : 1 ≤ n := by omega
  have hn1r : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hBp : 0 < scaleB gW n := scaleB_pos (fun _ hw ↦ hbasic.pos_gW hw)
    hbasic.integrableOn_gW hbasic.integral_gW hn1r
  have hsplit := measureReal_abs_sub_ge_split hbasic hiid hn1 hBp (inv_pos.mpr hδ) hM
  have hsub : {ω | δ⁻¹ < scaleB gW n / invWeightSum W n ω} ⊆
      {ω | invWeightSum W n ω / scaleB gW n ≤ δ} := fun ω hω ↦ by
    have hSpos : 0 < invWeightSum W n ω := invWeightSum_pos hiid.pos_W hn1 ω
    simp only [mem_ofPred_eq] at hω ⊢
    have h1 : δ⁻¹ * invWeightSum W n ω < scaleB gW n := (lt_div_iff₀ hSpos).mp hω
    have h2 := mul_lt_mul_of_pos_left h1 hδ
    rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul, mul_comm] at h2
    exact (div_le_iff₀ hBp).mpr (by linarith)
  have h_abs_eq : {ω | M ≤ |√(scaleB gW n) * (wlsEstimate X W n ω - μ)|} =
      {ω | M ≤ √(scaleB gW n) * |wlsEstimate X W n ω - μ|} := by
    ext ω; simp only [mem_ofPred_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : P.real {ω | δ⁻¹ < scaleB gW n / invWeightSum W n ω} ≤ ε / 2 :=
    (measureReal_mono hsub).trans h_n_tail.le
  have h2 : δ⁻¹ / M ^ 2 = ε / 2 := by rw [hM_sq]; field_simp [hδ.ne', hε.ne']
  rw [h_abs_eq]
  linarith

/-- Theorem 2(B) (`thm:general`): for general noise `Z` with `E[Z] = 0`, `E[Z^2] = 1` and
`β = 1`, the sequence of laws of `√A(n) * (μ̂_n - μ)` is tight (`IsTightMeasureSet`). -/
theorem isTightMeasureSet_sqrt_scaleA_mul_wlsEstimate_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X W Z : ℕ → Ω → ℝ} {gZ gW : ℝ → ℝ} {μ : ℝ}
    (hbasic : IsBasicAssumption P (Z 0) (W 0) gZ gW)
    (hiid : IsIidSample P X W Z μ)
    (hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) 1) :
    IsTightMeasureSet
      (Set.range fun n : ℕ ↦ P.map (fun ω ↦ √(scaleA gW n) * (wlsEstimate X W n ω - μ))) := by
  refine isTightMeasureSet_of_eventually_measureReal_abs_ge
    (measurable_wlsScaled hiid.measurable_X hiid.measurable_W μ (scaleA gW ∘ Nat.cast))
    fun ε hε ↦ ?_
  have h_in_meas := (tendstoInMeasure_iff_measureReal_dist.mp
    (tendstoInMeasure_invWeightSum_div_scaleA hbasic hiid hrv)) (1 / 2) (by norm_num)
  let M : ℝ := √(4 / ε)
  have hM : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have hM_sq : M ^ 2 = 4 / ε := Real.sq_sqrt (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 2).and (h_in_meas.eventually (eventually_lt_nhds (half_pos hε))))
  refine ⟨M, hM, N, fun n hn ↦ ?_⟩
  obtain ⟨hn2, h_n_tail⟩ := hN n hn
  have hn1 : 1 ≤ n := by omega
  have hn1r : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hAp : 0 < scaleA gW n := scaleA_pos (fun _ hw ↦ hbasic.pos_gW hw)
    hbasic.integrableOn_gW hbasic.integral_gW hn1r
  have hsplit := measureReal_abs_sub_ge_split hbasic hiid hn1 hAp two_pos hM
  have hsub : {ω | (2 : ℝ) < scaleA gW n / invWeightSum W n ω} ⊆
      {ω | (1 / 2 : ℝ) ≤ dist (invWeightSum W n ω / scaleA gW n) 1} := fun ω hω ↦ by
    have hSpos : 0 < invWeightSum W n ω := invWeightSum_pos hiid.pos_W hn1 ω
    simp only [mem_ofPred_eq] at hω ⊢
    have h1 : 2 * invWeightSum W n ω < scaleA gW n := (lt_div_iff₀ hSpos).mp hω
    have h4 : invWeightSum W n ω / scaleA gW n < 1 / 2 := (div_lt_iff₀ hAp).mpr (by linarith)
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  have h_abs_eq : {ω | M ≤ |√(scaleA gW n) * (wlsEstimate X W n ω - μ)|} =
      {ω | M ≤ √(scaleA gW n) * |wlsEstimate X W n ω - μ|} := by
    ext ω; simp only [mem_ofPred_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : P.real {ω | (2 : ℝ) < scaleA gW n / invWeightSum W n ω} ≤ ε / 2 :=
    (measureReal_mono hsub).trans h_n_tail.le
  have h2 : (2 : ℝ) / M ^ 2 = ε / 2 := by rw [hM_sq]; field_simp [hε.ne']; norm_num
  rw [h_abs_eq]
  linarith

end Papers.arxiv_2605_00198
