module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bangyan Liao, Chenglei Yu, Yuchen Yang,
   Chuanrui Wang, Zhisheng Song, Peidong Liu, Tailin Wu, "Path Integral Value Matching for
   Linear Quadratic Stochastic Optimal Control", arXiv:2608.10777 (v1),
   https://arxiv.org/abs/2608.10777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
public import Papers.arxiv_2608_10777.Defs

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.Probability.Finance.SimpleStrategy.Approximation

/-!
# Post-`t₀` Controlled Diffusions, Time-Shifted Space-Time Itô Formula, and Wiener Realizations

This module resolves post-initial-time SDE admissibility on `[t₀, 1]` for `arXiv:2608.10777v1`
under standard Lean axioms:

* `IsControlledDiffusionFrom prob t₀ hB u X`: strong SDE solution on `[t₀, 1]` driven by
  `(Set.Ioc t₀ 1).indicator` coefficients, compatible with `IsControlledDiffusion` via
  `IsControlledDiffusion.toFrom` and restriction `IsControlledDiffusionFrom.mono`.
* `IsControlledDiffusionFrom.ito_formula_sub`: space-time `C^{1,2}` Itô increment formula on
  `Set.Ioc t s` for any `t₀ ≤ t ≤ s ≤ 1`, proved via filtration & Brownian time-shift `t₀ + r`
  and `IsFilteredIndepPreBrownian.ito_formula_spacetime_multidim_sub`.
* `isFilteredIndepPreBrownian_multiWiener` and
  `isControlledDiffusionFrom_wienerShiftedTrajectory`: canonical `MultiWienerSpace (Fin d)`
  instantiation of the uncontrolled shifted trajectory `X_r = x + (W_{max r t₀} - W_{t₀})`.

## Main declarations

* `Papers.arxiv_2608_10777.IsControlledDiffusionFrom`
* `Papers.arxiv_2608_10777.IsControlledDiffusion.toFrom`
* `Papers.arxiv_2608_10777.IsControlledDiffusionFrom.mono`
* `Papers.arxiv_2608_10777.IsControlledDiffusionFrom.ito_formula_sub`
* `Papers.arxiv_2608_10777.isFilteredIndepPreBrownian_multiWiener`
* `Papers.arxiv_2608_10777.isControlledDiffusionFrom_zero_shift`

## Source correspondence

* `chapters/2_preliminaries.tex`: post-`t₀` Markovian diffusion starting at `X_{t₀} = x`.
* `chapters/3_method.tex`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2608_10777

private lemma Ioc_ae_eq_Iic_nnvolume (t : ℝ≥0) : Set.Ioc 0 t =ᵐ[nnvolume] Set.Iic t := by
  rw [eventuallyEqSet_iff]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ≥0))] with s hs
  simp only [mem_compl_iff, mem_singleton_iff, Set.mem_Ioc, Set.mem_Iic] at hs ⊢
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨pos_of_ne_zero hs, h⟩⟩

private lemma integral_Iic_eq_Ioc_nnvolume (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫ s in Set.Iic t, f s ∂nnvolume = ∫ s in Set.Ioc 0 t, f s ∂nnvolume :=
  (setIntegral_congr_set (Ioc_ae_eq_Iic_nnvolume t)).symm

private lemma integrableOn_Iic_iff_Ioc_nnvolume (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    IntegrableOn f (Set.Iic t) nnvolume ↔ IntegrableOn f (Set.Ioc 0 t) nnvolume :=
  (integrableOn_congr_set_ae (Ioc_ae_eq_Iic_nnvolume t)).symm

section PostT0Diffusion

variable {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P_u : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}

/-- Strong solution realization of the controlled LQ-SOC SDE
`dX_t = (b(X_t, t) + σ(t) u(X_t, t)) dt + σ(t) dB_t` on `[t₀, 1]` driven by `hB`. -/
def IsControlledDiffusionFrom (prob : LQOptimalControl d m) (t₀ : ℝ≥0)
    (hB : IsFilteredIndepPreBrownian ℱ B P_u)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  t₀ ≤ 1 ∧
  (∀ r : Fin m, ∀ᵐ ω ∂P_u, Continuous (fun t ↦ B r t ω)) ∧
  IsStronglyPredictable ℱ X ∧
  (∀ᵐ ω ∂P_u, Continuous (fun t ↦ X t ω)) ∧
  (∀ (i : Fin d) (r : Fin m), LocallyBrownianIntegrable ℱ P_u (fun s _ ↦ prob.σ (s : ℝ) i r)) ∧
  (∀ i : Fin d, ∀ᵐ ω ∂P_u,
    IntegrableOn (fun s ↦ controlledDrift prob u (X s ω) (s : ℝ) i) (Set.Ioc t₀ 1) nnvolume) ∧
  (∀ᵐ ω ∂P_u, ∀ t ∈ Set.Icc t₀ 1, ∀ i : Fin d,
    X t ω i = X t₀ ω i +
      multiLocalItoIntegral hB (fun r s _ ↦
        (Set.Ioc t₀ 1).indicator (fun _ ↦ prob.σ (s : ℝ) i r) s) t ω +
      ∫ s in Set.Ioc t₀ t, controlledDrift prob u (X s ω) (s : ℝ) i ∂nnvolume)

/-- Definitional unfolding of `IsControlledDiffusionFrom`. -/
@[simp, grind =] theorem isControlledDiffusionFrom_iff (prob : LQOptimalControl d m) (t₀ : ℝ≥0)
    (hB : IsFilteredIndepPreBrownian ℱ B P_u)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    IsControlledDiffusionFrom prob t₀ hB u X ↔
      t₀ ≤ 1 ∧
      (∀ r : Fin m, ∀ᵐ ω ∂P_u, Continuous (fun t ↦ B r t ω)) ∧
      IsStronglyPredictable ℱ X ∧
      (∀ᵐ ω ∂P_u, Continuous (fun t ↦ X t ω)) ∧
      (∀ (i : Fin d) (r : Fin m),
        LocallyBrownianIntegrable ℱ P_u (fun s _ ↦ prob.σ (s : ℝ) i r)) ∧
      (∀ i : Fin d, ∀ᵐ ω ∂P_u,
        IntegrableOn (fun s ↦ controlledDrift prob u (X s ω) (s : ℝ) i) (Set.Ioc t₀ 1) nnvolume) ∧
      (∀ᵐ ω ∂P_u, ∀ t ∈ Set.Icc t₀ 1, ∀ i : Fin d,
        X t ω i = X t₀ ω i +
          multiLocalItoIntegral hB (fun r s _ ↦
            (Set.Ioc t₀ 1).indicator (fun _ ↦ prob.σ (s : ℝ) i r) s) t ω +
          ∫ s in Set.Ioc t₀ t, controlledDrift prob u (X s ω) (s : ℝ) i ∂nnvolume) := by rfl

private lemma indicator_Ioc_locallyBrownianIntegrable_from
    {H : ℝ≥0 → Ω → ℝ} (hH : LocallyBrownianIntegrable ℱ P_u H) {t₀ s : ℝ≥0} (hts : t₀ ≤ s) :
    LocallyBrownianIntegrable ℱ P_u (fun τ ω ↦ (Set.Ioc t₀ s).indicator (fun _ ↦ H τ ω) τ) := by
  have heq : (fun τ ω ↦ (Set.Ioc t₀ s).indicator (fun _ ↦ H τ ω) τ) =
      (fun τ ω ↦ if τ ≤ s then H τ ω else 0) - (fun τ ω ↦ if τ ≤ t₀ then H τ ω else 0) := by
    ext τ ω; dsimp only [Pi.sub_apply]
    by_cases h1 : τ ≤ t₀
    · rw [Set.indicator_of_notMem (fun (h : τ ∈ Set.Ioc t₀ s) ↦ h1.not_gt h.1),
        ite_eq_left_iff.mpr fun (h : ¬ τ ≤ s) ↦ absurd (h1.trans hts) h,
        ite_eq_left_iff.mpr fun (h : ¬ τ ≤ t₀) ↦ absurd h1 h, sub_self]
    · by_cases h2 : τ ≤ s
      · rw [Set.indicator_of_mem (show τ ∈ Set.Ioc t₀ s from ⟨lt_of_not_ge h1, h2⟩),
          ite_eq_left_iff.mpr fun (h : ¬ τ ≤ s) ↦ absurd h2 h,
          ite_eq_right_iff.mpr fun (h : τ ≤ t₀) ↦ absurd h h1, sub_zero]
      · rw [Set.indicator_of_notMem (fun (h : τ ∈ Set.Ioc t₀ s) ↦ h2 h.2),
          ite_eq_right_iff.mpr fun (h : τ ≤ s) ↦ absurd h h2,
          ite_eq_right_iff.mpr fun (h : τ ≤ t₀) ↦ absurd h h1, sub_self]
  rw [heq]; exact (hH.ite_le_const s).sub (hH.ite_le_const t₀)

private lemma multiLocalItoIntegral_indicator_Ioc_eq_sub
    (hB : IsFilteredIndepPreBrownian ℱ B P_u)
    (hcB : ∀ r : Fin m, ∀ᵐ ω ∂P_u, Continuous (fun τ ↦ B r τ ω))
    {H : Fin m → ℝ≥0 → Ω → ℝ} (hH : ∀ r : Fin m, LocallyBrownianIntegrable ℱ P_u (H r))
    {t₀ s : ℝ≥0} (hts : t₀ ≤ s) :
    ∀ᵐ ω ∂P_u, ∀ t ∈ Set.Icc t₀ s,
      multiLocalItoIntegral hB
        (fun r τ ω' ↦ (Set.Ioc t₀ s).indicator (fun _ ↦ H r τ ω') τ) t ω =
      multiLocalItoIntegral hB H t ω - multiLocalItoIntegral hB H t₀ ω := by
  have hcoord (r : Fin m) :
      (hB.coord_isFilteredPreBrownianReal r).localItoIntegral
        (fun τ ω' ↦ (Set.Ioc t₀ s).indicator (fun _ ↦ H r τ ω') τ) ≡ᵐ[P_u]
      fun t ω ↦
        if t ≤ s then
          if t₀ ≤ t then
            (hB.coord_isFilteredPreBrownianReal r).localItoIntegral (H r) t ω -
            (hB.coord_isFilteredPreBrownianReal r).localItoIntegral (H r) t₀ ω
          else 0
        else
          (hB.coord_isFilteredPreBrownianReal r).localItoIntegral (H r) s ω -
          (hB.coord_isFilteredPreBrownianReal r).localItoIntegral (H r) t₀ ω := by
    let hW := hB.coord_isFilteredPreBrownianReal r
    let hsStop := isStoppingTime_const ℱ s
    let ht₀Stop := isStoppingTime_const ℱ t₀
    have heq : (fun (τ : ℝ≥0) ω' ↦ (Set.Ioc t₀ s).indicator (fun _ ↦ H r τ ω') τ) =
        (fun (τ : ℝ≥0) ω' ↦ if (τ : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0) then H r τ ω' else 0) -
        (fun (τ : ℝ≥0) ω' ↦ if (τ : WithTop ℝ≥0) ≤ (t₀ : WithTop ℝ≥0) then H r τ ω' else 0) := by
      ext τ ω'; dsimp only [Pi.sub_apply]; simp only [WithTop.coe_le_coe]
      by_cases h1 : τ ≤ t₀
      · rw [Set.indicator_of_notMem (fun (h : τ ∈ Set.Ioc t₀ s) ↦ h1.not_gt h.1),
          ite_eq_left (h1.trans hts), ite_eq_left h1, sub_self]
      · by_cases h2 : τ ≤ s
        · rw [Set.indicator_of_mem (show τ ∈ Set.Ioc t₀ s from ⟨lt_of_not_ge h1, h2⟩),
            ite_eq_left h2, ite_eq_right h1, sub_zero]
        · rw [Set.indicator_of_notMem (fun (h : τ ∈ Set.Ioc t₀ s) ↦ h2 h.2),
            ite_eq_right h2, ite_eq_right h1, sub_self]
    have hsub := hW.localItoIntegral_sub_indist (hcB r)
      ((hH r).ite_le hsStop) ((hH r).ite_le ht₀Stop)
    have h1 := hW.localItoIntegral_ite_le_indist (hcB r) (hH r) hsStop
    have h2 := hW.localItoIntegral_ite_le_indist (hcB r) (hH r) ht₀Stop
    filter_upwards [hsub, h1, h2] with ω hs e1 e2 t
    rw [heq]
    have hs_eval := hs t
    dsimp only [Pi.sub_apply] at hs_eval
    rw [hs_eval, e1 t, e2 t]
    by_cases hts1 : t ≤ s
    · rw [ite_eq_left hts1,
        stoppedProcess_eq_of_le (τ := fun _ : Ω ↦ (s : WithTop ℝ≥0))
          (WithTop.coe_le_coe.mpr hts1)]
      by_cases ht0 : t₀ ≤ t
      · rw [ite_eq_left ht0,
          stoppedProcess_eq_of_ge (τ := fun _ : Ω ↦ (t₀ : WithTop ℝ≥0))
            (WithTop.coe_le_coe.mpr ht0), WithTop.untopA_eq_untop WithTop.coe_ne_top,
            WithTop.untop_coe]
      · rw [ite_eq_right ht0,
          stoppedProcess_eq_of_le (τ := fun _ : Ω ↦ (t₀ : WithTop ℝ≥0))
            (WithTop.coe_le_coe.mpr (le_of_not_ge ht0)), sub_self]
    · rw [ite_eq_right hts1,
        stoppedProcess_eq_of_ge (τ := fun _ : Ω ↦ (s : WithTop ℝ≥0))
          (WithTop.coe_le_coe.mpr (le_of_not_ge hts1)),
        stoppedProcess_eq_of_ge (τ := fun _ : Ω ↦ (t₀ : WithTop ℝ≥0))
          (WithTop.coe_le_coe.mpr (hts.trans (le_of_not_ge hts1))),
        WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe,
        WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω t ht
  simp only [multiLocalItoIntegral_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hr := hω r t
  simpa [ht.1, ht.2] using hr

/-- Every full `[0, 1]` controlled diffusion restricts to a post-`t₀` controlled diffusion for any
`t₀ ≤ 1`. -/
theorem IsControlledDiffusion.toFrom {prob : LQOptimalControl d m}
    {hB : IsFilteredIndepPreBrownian ℱ B P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsControlledDiffusion prob hB u X)
    {t₀ : ℝ≥0} (ht₀ : t₀ ≤ 1) : IsControlledDiffusionFrom prob t₀ hB u X := by
  obtain ⟨hcB, hX_pred, hcX, hσ, hb, hsde⟩ := (isControlledDiffusion_iff prob hB u X).mp hX
  have hIoc_sub : Set.Ioc t₀ 1 ⊆ Set.Iic 1 := Set.Ioc_subset_Iic_self
  have hStoch (i : Fin d) : ∀ᵐ ω ∂P_u, ∀ t ∈ Set.Icc t₀ 1,
      multiLocalItoIntegral hB (fun r s _ ↦
        (Set.Ioc t₀ 1).indicator (fun _ ↦ prob.σ (s : ℝ) i r) s) t ω =
      multiLocalItoIntegral hB (fun r s _ ↦ prob.σ (s : ℝ) i r) t ω -
      multiLocalItoIntegral hB (fun r s _ ↦ prob.σ (s : ℝ) i r) t₀ ω :=
    multiLocalItoIntegral_indicator_Ioc_eq_sub hB hcB (fun r ↦ hσ i r) ht₀
  refine ⟨ht₀, hcB, hX_pred, hcX, hσ,
    fun i ↦ (hb i).mono fun ω hω ↦ hω.mono_set hIoc_sub, ?_⟩
  filter_upwards [hsde, ae_all_iff.mpr hStoch, ae_all_iff.mpr hb] with ω hω hst hbω t ht i
  have ht_eq := hω t ht.2 i
  have ht0_eq := hω t₀ ht₀ i
  have hsplit :
      ∫ s in Set.Iic t, controlledDrift prob u (X s ω) (s : ℝ) i ∂nnvolume =
      ∫ s in Set.Iic t₀, controlledDrift prob u (X s ω) (s : ℝ) i ∂nnvolume +
      ∫ s in Set.Ioc t₀ t, controlledDrift prob u (X s ω) (s : ℝ) i ∂nnvolume := by
    have hDt : IntegrableOn (fun s ↦ controlledDrift prob u (X s ω) (s : ℝ) i)
        (Set.Ioc 0 t) nnvolume :=
      (integrableOn_Iic_iff_Ioc_nnvolume _ t).mp ((hbω i).mono_set (Set.Iic_subset_Iic.mpr ht.2))
    rw [integral_Iic_eq_Ioc_nnvolume, integral_Iic_eq_Ioc_nnvolume,
      ← Set.Ioc_union_Ioc_eq_Ioc (show (0 : ℝ≥0) ≤ t₀ from bot_le) ht.1,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hDt.mono_set (Set.Ioc_subset_Ioc_right ht.1))
        (hDt.mono_set (Set.Ioc_subset_Ioc_left (show (0 : ℝ≥0) ≤ t₀ from bot_le)))]
  rw [hst i t ht, ht_eq, ht0_eq, hsplit]
  ring

/-- A post-`t₀` controlled diffusion restricts to any later start time `t₁ ∈ [t₀, 1]`. -/
theorem IsControlledDiffusionFrom.mono {prob : LQOptimalControl d m} {t₀ t₁ : ℝ≥0}
    {hB : IsFilteredIndepPreBrownian ℱ B P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsControlledDiffusionFrom prob t₀ hB u X)
    (ht01 : t₀ ≤ t₁) (ht11 : t₁ ≤ 1) : IsControlledDiffusionFrom prob t₁ hB u X := by
  obtain ⟨_, hcB, hX_pred, hcX, hσ, hb, hsde⟩ := hX
  have hStoch (i : Fin d) : ∀ᵐ ω ∂P_u, ∀ t ∈ Set.Icc t₁ 1,
      multiLocalItoIntegral hB (fun r s _ ↦
        (Set.Ioc t₁ 1).indicator (fun _ ↦ prob.σ (s : ℝ) i r) s) t ω =
      multiLocalItoIntegral hB (fun r s _ ↦
        (Set.Ioc t₀ 1).indicator (fun _ ↦ prob.σ (s : ℝ) i r) s) t ω -
      multiLocalItoIntegral hB (fun r s _ ↦
        (Set.Ioc t₀ 1).indicator (fun _ ↦ prob.σ (s : ℝ) i r) s) t₁ ω := by
    have hind_eq :
        (fun r (s : ℝ≥0) (_ : Ω) ↦ (Set.Ioc t₁ 1).indicator (fun _ ↦ prob.σ (s : ℝ) i r) s) =
        fun r (s : ℝ≥0) (_ : Ω) ↦ (Set.Ioc t₁ 1).indicator
          (fun _ ↦ (Set.Ioc t₀ 1).indicator (fun _ ↦ prob.σ (s : ℝ) i r) s) s := by
      ext r s _; by_cases hs : s ∈ Set.Ioc t₁ 1
      · have hs0 : s ∈ Set.Ioc t₀ 1 := ⟨ht01.trans_lt hs.1, hs.2⟩
        simp [hs, hs0]
      · simp [hs]
    have hsub := multiLocalItoIntegral_indicator_Ioc_eq_sub hB hcB
      (fun r ↦ indicator_Ioc_locallyBrownianIntegrable_from (hσ i r) (ht01.trans ht11)) ht11
    filter_upwards [hsub] with ω hω t ht
    have h1 := hω t ht
    simpa only [← hind_eq] using h1
  refine ⟨ht11, hcB, hX_pred, hcX, hσ,
    fun i ↦ (hb i).mono fun ω hω ↦ hω.mono_set (Set.Ioc_subset_Ioc_left ht01), ?_⟩
  filter_upwards [hsde, ae_all_iff.mpr hStoch, ae_all_iff.mpr hb] with ω hω hst hbω t ht i
  have ht_eq := hω t ⟨ht01.trans ht.1, ht.2⟩ i
  have ht1_eq := hω t₁ ⟨ht01, ht11⟩ i
  have hsplit :
      ∫ s in Set.Ioc t₀ t, controlledDrift prob u (X s ω) (s : ℝ) i ∂nnvolume =
      ∫ s in Set.Ioc t₀ t₁, controlledDrift prob u (X s ω) (s : ℝ) i ∂nnvolume +
      ∫ s in Set.Ioc t₁ t, controlledDrift prob u (X s ω) (s : ℝ) i ∂nnvolume := by
    have hDt : IntegrableOn (fun s ↦ controlledDrift prob u (X s ω) (s : ℝ) i)
        (Set.Ioc t₀ t) nnvolume :=
      (hbω i).mono_set (Set.Ioc_subset_Ioc_right ht.2)
    rw [← Set.Ioc_union_Ioc_eq_Ioc ht01 ht.1,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hDt.mono_set (Set.Ioc_subset_Ioc_right ht.1))
        (hDt.mono_set (Set.Ioc_subset_Ioc_left ht01))]
  rw [hst i t ht, ht_eq, ht1_eq, hsplit]
  ring

section TimeShiftIto

/-- Time-shifted filtration `ℱ_shift u = ℱ (t₀ + u)` for `u : ℝ≥0`. -/
private def shiftFiltration (ℱ : Filtration ℝ≥0 mΩ) (t₀ : ℝ≥0) : Filtration ℝ≥0 mΩ where
  seq u := ℱ (t₀ + u)
  mono' _ _ huv := ℱ.mono (add_le_add_right huv t₀)
  le' u := ℱ.le (t₀ + u)

private lemma comap_shiftFiltration_le (ℱ : Filtration ℝ≥0 mΩ) (t₀ : ℝ≥0) :
    MeasurableSpace.comap (fun p : ℝ≥0 × Ω ↦ (t₀ + p.1, p.2)) ℱ.predictable ≤
      (shiftFiltration ℱ t₀).predictable := by
  let ℱ' := shiftFiltration ℱ t₀
  rw [Filtration.predictable_eq_generateFrom_elementarySets, MeasurableSpace.comap_generateFrom]
  refine MeasurableSpace.generateFrom_le ?_
  rintro S ⟨E, hE, rfl⟩
  rw [Filtration.mem_elementarySets_iff] at hE
  rcases hE with ⟨A, hA, rfl⟩ | ⟨s, t, A, hA, rfl⟩
  · have hpre : (fun p : ℝ≥0 × Ω ↦ (t₀ + p.1, p.2)) ⁻¹' ({⊥} ×ˢ A) =
        if t₀ = 0 then {(⊥ : ℝ≥0)} ×ˢ A else ∅ := by
      ext ⟨u, ω⟩
      by_cases ht0 : t₀ = 0 <;> simp [ht0]
    rw [hpre]
    by_cases ht0 : t₀ = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht0 h]
      refine ℱ'.measurableSet_predictable_of_mem_elementarySets
        (ℱ'.singleton_bot_prod_mem_elementarySets ?_)
      change MeasurableSet[ℱ (t₀ + ⊥)] A
      rw [ht0, NNReal.bot_eq_zero, add_zero]
      exact hA
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht0]
      exact @MeasurableSet.empty _ ℱ'.predictable
  · by_cases hst : s < t
    swap
    · have hpre : (fun p : ℝ≥0 × Ω ↦ (t₀ + p.1, p.2)) ⁻¹' (Set.Ioc s t ×ˢ A) = ∅ := by
        ext ⟨u, ω⟩; simp [Set.Ioc_eq_empty hst]
      rw [hpre]; exact @MeasurableSet.empty _ ℱ'.predictable
    rcases lt_trichotomy t t₀ with htt0 | htt0 | htt0
    · have hpre : (fun p : ℝ≥0 × Ω ↦ (t₀ + p.1, p.2)) ⁻¹' (Set.Ioc s t ×ˢ A) = ∅ := by
        ext ⟨u, ω⟩
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioc, Set.mem_empty_iff_false,
          iff_false, not_and]
        rintro ⟨_, hut⟩ _
        exact htt0.not_ge (le_self_add.trans hut)
      rw [hpre]; exact @MeasurableSet.empty _ ℱ'.predictable
    · have hpre : (fun p : ℝ≥0 × Ω ↦ (t₀ + p.1, p.2)) ⁻¹' (Set.Ioc s t ×ˢ A) =
          {(⊥ : ℝ≥0)} ×ˢ A := by
        ext ⟨u, ω⟩
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioc, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨_, hut⟩, hω⟩
          rw [htt0] at hut
          have hu0 : u = 0 :=
            nonpos_iff_eq_zero.mp ((add_le_add_iff_left t₀).mp (by simpa using hut))
          exact ⟨hu0, hω⟩
        · rintro ⟨hu0, hω⟩
          rw [hu0, NNReal.bot_eq_zero, add_zero, ← htt0]
          exact ⟨⟨hst, le_rfl⟩, hω⟩
      rw [hpre]
      refine ℱ'.measurableSet_predictable_of_mem_elementarySets
        (ℱ'.singleton_bot_prod_mem_elementarySets ?_)
      change MeasurableSet[ℱ (t₀ + ⊥)] A
      rw [← htt0]
      exact ℱ.mono (hst.le.trans (by simp)) A hA
    · rcases lt_trichotomy s t₀ with hst0 | hst0 | hst0
      · have hpre : (fun p : ℝ≥0 × Ω ↦ (t₀ + p.1, p.2)) ⁻¹' (Set.Ioc s t ×ˢ A) =
            ({(⊥ : ℝ≥0)} ×ˢ A) ∪ (Set.Ioc (0 : ℝ≥0) (t - t₀) ×ˢ A) := by
          ext ⟨u, ω⟩
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioc, Set.mem_union,
            Set.mem_singleton_iff]
          constructor
          · rintro ⟨⟨_, hut⟩, hω⟩
            by_cases hu0 : u = 0
            · exact Or.inl ⟨hu0, hω⟩
            · exact Or.inr ⟨⟨pos_iff_ne_zero.mpr hu0,
                le_tsub_of_add_le_left hut⟩, hω⟩
          · rintro (⟨hu0, hω⟩ | ⟨⟨_, hut⟩, hω⟩)
            · rw [hu0, NNReal.bot_eq_zero, add_zero]
              exact ⟨⟨hst0, htt0.le⟩, hω⟩
            · exact ⟨⟨hst0.trans_le le_self_add,
                (add_le_add le_rfl hut).trans_eq (add_tsub_cancel_of_le htt0.le)⟩, hω⟩
        rw [hpre]
        refine MeasurableSet.union ?_ ?_
        · refine ℱ'.measurableSet_predictable_of_mem_elementarySets
            (ℱ'.singleton_bot_prod_mem_elementarySets ?_)
          change MeasurableSet[ℱ (t₀ + ⊥)] A
          exact ℱ.mono (hst0.le.trans (by simp)) A hA
        · refine ℱ'.measurableSet_predictable_of_mem_elementarySets
            (ℱ'.Ioc_prod_mem_elementarySets (0 : ℝ≥0) (t - t₀) ?_)
          change MeasurableSet[ℱ (t₀ + 0)] A
          exact ℱ.mono (hst0.le.trans (by simp)) A hA
      · have hpre : (fun p : ℝ≥0 × Ω ↦ (t₀ + p.1, p.2)) ⁻¹' (Set.Ioc s t ×ˢ A) =
            Set.Ioc (0 : ℝ≥0) (t - t₀) ×ˢ A := by
          ext ⟨u, ω⟩
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioc]
          constructor
          · rintro ⟨⟨hsu, hut⟩, hω⟩
            rw [hst0] at hsu
            exact ⟨⟨(lt_add_iff_pos_right t₀).mp hsu, le_tsub_of_add_le_left hut⟩, hω⟩
          · rintro ⟨⟨hu0, hut⟩, hω⟩
            exact ⟨⟨hst0 ▸ lt_add_of_pos_right t₀ hu0,
              (add_le_add le_rfl hut).trans_eq (add_tsub_cancel_of_le htt0.le)⟩, hω⟩
        rw [hpre]
        refine ℱ'.measurableSet_predictable_of_mem_elementarySets
          (ℱ'.Ioc_prod_mem_elementarySets (0 : ℝ≥0) (t - t₀) ?_)
        change MeasurableSet[ℱ (t₀ + 0)] A
        rw [add_zero, ← hst0]
        exact hA
      · have hpre : (fun p : ℝ≥0 × Ω ↦ (t₀ + p.1, p.2)) ⁻¹' (Set.Ioc s t ×ˢ A) =
            Set.Ioc (s - t₀) (t - t₀) ×ˢ A := by
          ext ⟨u, ω⟩
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioc]
          constructor
          · rintro ⟨⟨hsu, hut⟩, hω⟩
            exact ⟨⟨(tsub_lt_iff_left hst0.le).mpr (add_comm u t₀ ▸ hsu),
              le_tsub_of_add_le_left hut⟩, hω⟩
          · rintro ⟨⟨hsu, hut⟩, hω⟩
            have hlt : s < t₀ + u := by
              have h1 := (tsub_lt_iff_left hst0.le).mp hsu
              exact add_comm u t₀ ▸ h1
            exact ⟨⟨hlt, (add_le_add le_rfl hut).trans_eq (add_tsub_cancel_of_le htt0.le)⟩, hω⟩
        rw [hpre]
        refine ℱ'.measurableSet_predictable_of_mem_elementarySets
          (ℱ'.Ioc_prod_mem_elementarySets (s - t₀) (t - t₀) ?_)
        change MeasurableSet[ℱ (t₀ + (s - t₀))] A
        rw [add_tsub_cancel_of_le hst0.le]
        exact hA

private lemma isStronglyPredictable_shift {E : Type*} [TopologicalSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} (t₀ : ℝ≥0) {H : ℝ≥0 → Ω → E} (hH : IsStronglyPredictable ℱ H) :
    IsStronglyPredictable (shiftFiltration ℱ t₀) (fun u ω ↦ H (t₀ + u) ω) := by
  let mC : MeasurableSpace (ℝ≥0 × Ω) :=
    MeasurableSpace.comap (fun p : ℝ≥0 × Ω ↦ (t₀ + p.1, p.2)) ℱ.predictable
  have hm : @Measurable (ℝ≥0 × Ω) (ℝ≥0 × Ω) mC ℱ.predictable
      (fun p : ℝ≥0 × Ω ↦ (t₀ + p.1, p.2)) :=
    comap_measurable (fun p : ℝ≥0 × Ω ↦ (t₀ + p.1, p.2))
  exact (hH.comp_measurable hm).mono (comap_shiftFiltration_le ℱ t₀)

private lemma ae_continuous_add_left {W : ℝ≥0 → Ω → ℝ}
    (hc : ∀ᵐ ω ∂P_u, Continuous (fun t ↦ W t ω)) (t₀ : ℝ≥0) :
    ∀ᵐ ω ∂P_u, Continuous (fun u ↦ W (t₀ + u) ω - W t₀ ω) :=
  hc.mono fun _ hω ↦ (hω.comp (continuous_const.add continuous_id)).sub continuous_const

private lemma isFilteredIndepPreBrownian_shift {ι : Type*}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P_u) (t₀ : ℝ≥0) :
    IsFilteredIndepPreBrownian (shiftFiltration ℱ t₀)
      (fun i u ω ↦ B i (t₀ + u) ω - B i t₀ ω) P_u := by
  refine ⟨hB.1, fun i ↦ (hB.2.1 i).shift t₀, fun i u ↦ ?_, fun u v huv ↦ ?_⟩
  · have h1 := hB.2.2.1 i (t₀ + u)
    have h2 : Measurable[(shiftFiltration ℱ t₀) u] (B i t₀) :=
      (hB.2.2.1 i t₀).mono (ℱ.mono le_self_add) le_rfl
    exact h1.sub h2
  · have hst : t₀ + u ≤ t₀ + v := add_le_add_right huv t₀
    have hind := hB.2.2.2 hst
    have heq : (fun ω i ↦ (B i (t₀ + v) ω - B i t₀ ω) - (B i (t₀ + u) ω - B i t₀ ω)) =
        fun ω i ↦ B i (t₀ + v) ω - B i (t₀ + u) ω := by
      ext ω i; ring
    have heq' : (fun i ω ↦ (B i (t₀ + v) ω - B i t₀ ω) - (B i (t₀ + u) ω - B i t₀ ω)) =
        fun i ω ↦ B i (t₀ + v) ω - B i (t₀ + u) ω := by
      ext i ω; ring
    rw [heq', heq]
    exact ⟨hind.1, hind.2⟩

private lemma measurable_add_left_nnreal (t₀ : ℝ≥0) :
    Measurable (fun u : ℝ≥0 ↦ t₀ + u) :=
  (continuous_const.add continuous_id).measurable

private lemma map_add_left_nnvolume (t₀ : ℝ≥0) :
    nnvolume.map (fun u : ℝ≥0 ↦ t₀ + u) = nnvolume.restrict (Set.Ici t₀) := by
  have hm_add : Measurable (fun u : ℝ≥0 ↦ t₀ + u) := measurable_add_left_nnreal t₀
  ext s hs
  rw [Measure.map_apply hm_add hs, Measure.restrict_apply hs, nnvolume_apply, nnvolume_apply]
  have himg : ((↑) : ℝ≥0 → ℝ) '' (s ∩ Set.Ici t₀) =
      ((fun r : ℝ ↦ -((t₀ : ℝ)) + r) ⁻¹'
        (((↑) : ℝ≥0 → ℝ) '' ((fun u : ℝ≥0 ↦ t₀ + u) ⁻¹' s))) := by
    ext x; simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, Set.mem_Ici]
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      refine ⟨y - t₀, ?_, ?_⟩
      · simpa [add_tsub_cancel_of_le hy2] using hy1
      · simp only [NNReal.coe_sub hy2]; ring
    · rintro ⟨u, hu, hux⟩
      refine ⟨t₀ + u, ⟨hu, le_self_add⟩, ?_⟩
      have h1 : (t₀ : ℝ) + (u : ℝ) = x := by linarith
      simpa [NNReal.coe_add] using h1
  have hme_coe : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  rw [himg, ← Measure.map_apply (measurable_const_add (-((t₀ : ℝ))))
    (hme_coe.measurableSet_image.mpr (hs.preimage hm_add)),
    MeasureTheory.map_add_left_eq_self]

private lemma integrableOn_add_left_nnvolume {f : ℝ≥0 → ℝ} {t₀ a b : ℝ≥0}
    (hf : IntegrableOn f (Set.Ioc (t₀ + a) (t₀ + b)) nnvolume) :
    IntegrableOn (fun u ↦ f (t₀ + u)) (Set.Ioc a b) nnvolume ∧
    ∫ u in Set.Ioc a b, f (t₀ + u) ∂nnvolume = ∫ s in Set.Ioc (t₀ + a) (t₀ + b), f s ∂nnvolume := by
  have hm_add : Measurable (fun u : ℝ≥0 ↦ t₀ + u) := measurable_add_left_nnreal t₀
  have hsub : Set.Ioc (t₀ + a) (t₀ + b) ⊆ Set.Ici t₀ :=
    fun s hs ↦ (le_self_add : t₀ ≤ t₀ + a).trans hs.1.le
  have hpre : (fun u : ℝ≥0 ↦ t₀ + u) ⁻¹' Set.Ioc (t₀ + a) (t₀ + b) = Set.Ioc a b := by
    ext u; simp
  have hmap := map_add_left_nnvolume t₀
  have hres : (nnvolume.restrict (Set.Ioc a b)).map (fun u : ℝ≥0 ↦ t₀ + u) =
      nnvolume.restrict (Set.Ioc (t₀ + a) (t₀ + b)) := by
    calc (nnvolume.restrict (Set.Ioc a b)).map (fun u : ℝ≥0 ↦ t₀ + u)
        = (nnvolume.restrict ((fun u : ℝ≥0 ↦ t₀ + u) ⁻¹' Set.Ioc (t₀ + a) (t₀ + b))).map
            (fun u : ℝ≥0 ↦ t₀ + u) := by rw [hpre]
      _ = (nnvolume.map (fun u : ℝ≥0 ↦ t₀ + u)).restrict (Set.Ioc (t₀ + a) (t₀ + b)) :=
          (Measure.restrict_map hm_add measurableSet_Ioc).symm
      _ = nnvolume.restrict (Set.Ioc (t₀ + a) (t₀ + b)) := by
          rw [hmap, Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
  have hint_map : Integrable f ((nnvolume.restrict (Set.Ioc a b)).map (fun u ↦ t₀ + u)) := by
    rw [hres]; exact hf
  have hin := (integrable_map_measure hint_map.aestronglyMeasurable hm_add.aemeasurable).mp hint_map
  refine ⟨hin, ?_⟩
  have heq_map := integral_map hm_add.aemeasurable hint_map.aestronglyMeasurable
  rw [hres] at heq_map
  exact heq_map.symm

private lemma locallyBrownianIntegrable_shift
    {ℱ : Filtration ℝ≥0 mΩ} (t₀ : ℝ≥0) {H : ℝ≥0 → Ω → ℝ}
    (hH : LocallyBrownianIntegrable ℱ P_u H) :
    LocallyBrownianIntegrable (shiftFiltration ℱ t₀) P_u (fun u ω ↦ H (t₀ + u) ω) := by
  refine ⟨isStronglyPredictable_shift t₀ hH.isStronglyPredictable, ?_⟩
  filter_upwards [hH.ae_integrableOn_sq] with ω hsq T
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hsm : AEStronglyMeasurable (fun u : ℝ≥0 ↦ H (t₀ + u) ω)
      (nnvolume.restrict (Set.Ioc 0 T)) :=
    (((isStronglyPredictable_shift t₀ hH.isStronglyPredictable).mono
      (shiftFiltration ℱ t₀).predictable_le_prod).measurable.comp
      (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hsm).mpr ?_
  have hint : IntegrableOn (fun s ↦ (H s ω) ^ 2) (Set.Ioc (t₀ + 0) (t₀ + T)) nnvolume := by
    rw [add_zero]
    exact (hsq (t₀ + T)).mono_set (Set.Ioc_subset_Ioc_left bot_le)
  exact (integrableOn_add_left_nnvolume hint).1

private lemma itoIntegral_shift_indist {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P_u) (hc : ∀ᵐ ω ∂P_u, Continuous (fun t ↦ W t ω))
    (t₀ : ℝ≥0) {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P_u H) :
    let ℱ' := shiftFiltration ℱ t₀
    let W' : ℝ≥0 → Ω → ℝ := fun u ω ↦ W (t₀ + u) ω - W t₀ ω
    let hW' : IsFilteredPreBrownianReal ℱ' W' P_u :=
      { toIsPreBrownianReal := hW.toIsPreBrownianReal.shift t₀
        adapted := fun u ↦ (hW.adapted (t₀ + u)).sub
          ((hW.adapted t₀).mono (ℱ.mono le_self_add) le_rfl)
        indep_sub := fun u v huv ↦ by
          have heq : (W' v - W' u : Ω → ℝ) = fun ω ↦ W (t₀ + v) ω - W (t₀ + u) ω := by
            ext ω; dsimp only [Pi.sub_apply, W']; ring
          rw [heq]
          exact hW.indep_sub (add_le_add_right huv t₀) }
    ∀ T : ℝ≥0,
      hW'.itoIntegral (fun u ω ↦ H (t₀ + u) ω) T =ᵐ[P_u]
        hW.itoIntegral (fun r ω ↦ (Set.Ioc t₀ (t₀ + T)).indicator (fun _ ↦ H r ω) r) (t₀ + T) := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro ℱ' W' hW' T
  have hc' := ae_continuous_add_left hc t₀
  have hm_add : Measurable (fun u : ℝ≥0 ↦ t₀ + u) := measurable_add_left_nnreal t₀
  have hmap_time (S : ℝ≥0) :
      (timeMeasure S).map (fun u : ℝ≥0 ↦ t₀ + u) =
        (nnvolume.restrict (Set.Ioc t₀ (t₀ + S))) := by
    rw [timeMeasure_def, ← nnvolume_def]
    have hpre : (fun u : ℝ≥0 ↦ t₀ + u) ⁻¹' Set.Ioc t₀ (t₀ + S) = Set.Ioc 0 S := by
      ext u; simp
    have hsub : Set.Ioc t₀ (t₀ + S) ⊆ Set.Ici t₀ :=
      fun (s : ℝ≥0) (h : s ∈ Set.Ioc t₀ (t₀ + S)) ↦ h.1.le
    calc (nnvolume.restrict (Set.Ioc 0 S)).map (fun u : ℝ≥0 ↦ t₀ + u)
        = (nnvolume.restrict ((fun u : ℝ≥0 ↦ t₀ + u) ⁻¹' Set.Ioc t₀ (t₀ + S))).map
            (fun u : ℝ≥0 ↦ t₀ + u) := by rw [hpre]
      _ = (nnvolume.map (fun u : ℝ≥0 ↦ t₀ + u)).restrict (Set.Ioc t₀ (t₀ + S)) :=
          (Measure.restrict_map hm_add measurableSet_Ioc).symm
      _ = nnvolume.restrict (Set.Ioc t₀ (t₀ + S)) := by
          rw [map_add_left_nnvolume t₀, Measure.restrict_restrict measurableSet_Ioc,
            Set.inter_eq_left.mpr hsub]
  have hmap_prod (S : ℝ≥0) :
      ((timeMeasure S).prod P_u).map (fun p : ℝ≥0 × Ω ↦ (t₀ + p.1, p.2)) =
        (nnvolume.restrict (Set.Ioc t₀ (t₀ + S))).prod P_u := by
    have heq : (fun p : ℝ≥0 × Ω ↦ (t₀ + p.1, p.2)) = Prod.map (fun u : ℝ≥0 ↦ t₀ + u) id := rfl
    rw [heq, ← Measure.map_prod_map (timeMeasure S) P_u hm_add measurable_id,
      hmap_time S, Measure.map_id]
  have hres_le (S : ℝ≥0) :
      nnvolume.restrict (Set.Ioc t₀ (t₀ + S)) ≤ timeMeasure (t₀ + S) := by
    rw [timeMeasure_def, ← nnvolume_def]
    exact Measure.restrict_mono (Set.Ioc_subset_Ioc_left (show (0 : ℝ≥0) ≤ t₀ from bot_le)) le_rfl
  have hH' : BrownianIntegrable ℱ' P_u (fun u ω ↦ H (t₀ + u) ω) := by
    refine ⟨isStronglyPredictable_shift t₀ hH.isStronglyPredictable, fun S ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    have hmem : MemLp (Function.uncurry H) 2 (((timeMeasure S).prod P_u).map
        (fun p : ℝ≥0 × Ω ↦ (t₀ + p.1, p.2))) := by
      rw [hmap_prod S]
      exact (hH.memLp_timeMeasure (t₀ + S)).mono_measure (Measure.prod_mono (hres_le S) le_rfl)
    have hm : Measurable (fun p : ℝ≥0 × Ω ↦ (t₀ + p.1, p.2)) :=
      hm_add.comp measurable_fst |>.prodMk measurable_snd
    have hsm_H : AEStronglyMeasurable (Function.uncurry H)
        (((timeMeasure S).prod P_u).map (fun p : ℝ≥0 × Ω ↦ (t₀ + p.1, p.2))) :=
      hmem.aestronglyMeasurable
    exact (memLp_map_measure_iff hsm_H hm.aemeasurable).mp hmem
  have hH_ind : BrownianIntegrable ℱ P_u
      (fun r ω ↦ (Set.Ioc t₀ (t₀ + T)).indicator (fun _ ↦ H r ω) r) := by
    have heq : (fun (r : ℝ≥0) ω ↦ (Set.Ioc t₀ (t₀ + T)).indicator (fun _ ↦ H r ω) r) =
        (fun (r : ℝ≥0) ω ↦
          if (r : WithTop ℝ≥0) ≤ ((t₀ + T : ℝ≥0) : WithTop ℝ≥0) then H r ω else 0) -
        (fun (r : ℝ≥0) ω ↦
          if (r : WithTop ℝ≥0) ≤ (t₀ : WithTop ℝ≥0) then H r ω else 0) := by
      ext r ω; dsimp only [Pi.sub_apply]; simp only [WithTop.coe_le_coe]
      by_cases h1 : r ≤ t₀
      · rw [Set.indicator_of_notMem (fun (h : r ∈ Set.Ioc t₀ (t₀ + T)) ↦ h1.not_gt h.1),
          ite_eq_left (h1.trans le_self_add), ite_eq_left h1, sub_self]
      · by_cases h2 : r ≤ t₀ + T
        · rw [Set.indicator_of_mem (show r ∈ Set.Ioc t₀ (t₀ + T) from ⟨lt_of_not_ge h1, h2⟩),
            ite_eq_left h2, ite_eq_right h1, sub_zero]
        · rw [Set.indicator_of_notMem (fun (h : r ∈ Set.Ioc t₀ (t₀ + T)) ↦ h2 h.2),
            ite_eq_right h2, ite_eq_right h1, sub_self]
    rw [heq]
    exact (hH.ite_le (isStoppingTime_const ℱ (t₀ + T))).sub
      (hH.ite_le (isStoppingTime_const ℱ t₀))
  obtain ⟨n, τ, a, C, -, hτ, ha, ha₂, herr⟩ := hH'.exists_seq_simpleHolding_tendsto_eLpNorm
  have herr_T : Tendsto (fun m ↦ eLpNorm
      (fun p ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H (t₀ + p.1) p.2) 2
        ((timeMeasure T).prod P_u)) atTop (𝓝 0) := herr T
  have hτ_mono (m : ℕ) : MonotoneOn (τ m) (Set.Iic (n m)) := (hτ m).monotoneOn
  have ha_lp (m j : ℕ) (hj : j < n m) : MemLp (a m j) 2 P_u :=
    MemLp.of_bound ((ha m j hj).mono (ℱ'.le _)).aestronglyMeasurable (C m)
      (.of_forall fun ω ↦ ha₂ m j hj ω)
  have ht₁ := (hW'.isBrownianItoIntegral_itoIntegral hc' hH').tendsto_simpleGains
    T n τ a hτ_mono ha ha_lp herr_T
  let τ' (m j : ℕ) : ℝ≥0 := t₀ + min (τ m j) T
  let a' (m j : ℕ) (ω : Ω) : ℝ := if τ m j ≤ T then a m j ω else 0
  have hτ' (m : ℕ) : MonotoneOn (τ' m) (Set.Iic (n m)) := fun j₁ h₁ j₂ h₂ hj ↦
    add_le_add_right (min_le_min_right T (hτ_mono m h₁ h₂ hj)) t₀
  have ha' (m j : ℕ) (hj : j < n m) : StronglyMeasurable[ℱ (τ' m j)] (a' m j) := by
    dsimp only [a', τ']
    by_cases hjt : τ m j ≤ T
    · have ha_eq : (fun ω ↦ if τ m j ≤ T then a m j ω else 0) = a m j := by
        ext ω; exact ite_eq_left hjt
      rw [ha_eq]
      exact (ha m j hj).mono (ℱ.mono (le_of_eq (by dsimp only [τ']; rw [min_eq_left hjt])))
    · have ha_eq : (fun ω ↦ if τ m j ≤ T then a m j ω else 0) = 0 := by
        ext ω; exact ite_eq_right hjt
      rw [ha_eq]
      exact stronglyMeasurable_zero
  have ha₂' (m j : ℕ) (hj : j < n m) : MemLp (a' m j) 2 P_u := by
    dsimp only [a']
    by_cases hjt : τ m j ≤ T
    · have ha_eq : (fun ω ↦ if τ m j ≤ T then a m j ω else 0) = a m j := by
        ext ω; exact ite_eq_left hjt
      rw [ha_eq]; exact ha_lp m j hj
    · have ha_eq : (fun ω ↦ if τ m j ≤ T then a m j ω else 0) = 0 := by
        ext ω; exact ite_eq_right hjt
      rw [ha_eq]; exact MemLp.zero
  have hhold_eq (m : ℕ) (r : ℝ≥0) (ω : Ω) :
      simpleHolding (τ' m) (n m) (a' m) r ω =
        if t₀ < r ∧ r ≤ t₀ + T then simpleHolding (τ m) (n m) (a m) (r - t₀) ω else 0 := by
    simp only [simpleHolding_def, τ', a']
    by_cases hr : t₀ < r ∧ r ≤ t₀ + T
    · simp only [hr, and_self, ↓reduceIte]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjt : τ m j ≤ T
      · simp only [hjt, ↓reduceIte, min_eq_left hjt]
        by_cases h1 : r ∈ Set.Ioc (t₀ + τ m j) (t₀ + min (τ m (j + 1)) T)
        · have ht0r : t₀ ≤ r := le_self_add.trans h1.1.le
          have h2 : r - t₀ ∈ Set.Ioc (τ m j) (τ m (j + 1)) := by
            refine ⟨?_, ?_⟩
            · rw [← NNReal.coe_lt_coe, NNReal.coe_sub ht0r]
              have h1' : (t₀ : ℝ) + (τ m j : ℝ) < (r : ℝ) := by
                exact_mod_cast h1.1
              linarith
            · refine le_trans ?_ (min_le_left (τ m (j + 1)) T)
              rw [← NNReal.coe_le_coe, NNReal.coe_sub ht0r]
              have h2' : (r : ℝ) ≤ (t₀ : ℝ) + ((min (τ m (j + 1)) T : ℝ≥0) : ℝ) := by
                exact_mod_cast h1.2
              linarith
          simp [h1, h2]
        · have h2 : r - t₀ ∉ Set.Ioc (τ m j) (τ m (j + 1)) := by
            intro hmem; apply h1
            have ht0r : t₀ ≤ r := hr.1.le
            have h1l : ((τ m j : ℝ≥0) : ℝ) < (r : ℝ) - (t₀ : ℝ) := by
              simpa [NNReal.coe_sub ht0r] using NNReal.coe_lt_coe.mpr hmem.1
            have h2l : (r : ℝ) - (t₀ : ℝ) ≤ (τ m (j + 1) : ℝ) := by
              simpa [NNReal.coe_sub ht0r] using NNReal.coe_le_coe.mpr hmem.2
            refine ⟨by rw [← NNReal.coe_lt_coe, NNReal.coe_add]; linarith, ?_⟩
            rw [add_min]
            refine le_min ?_ hr.2
            rw [← NNReal.coe_le_coe, NNReal.coe_add]; linarith
          simp [h1, h2]
      · simp only [hjt, ↓reduceIte]
        have hnot : r ∉ Set.Ioc (t₀ + T) (t₀ + min (τ m (j + 1)) T) := by
          intro hmem
          have hT : T < min (τ m (j + 1)) T :=
            (add_lt_add_iff_left t₀).mp (hmem.1.trans_le hmem.2)
          exact hT.not_ge (min_le_right _ _)
        have hnot2 : r - t₀ ∉ Set.Ioc (τ m j) (τ m (j + 1)) := by
          intro hmem
          have ht0r : t₀ ≤ r := hr.1.le
          have hle : r - t₀ ≤ T := by
            rw [← NNReal.coe_le_coe, NNReal.coe_sub ht0r]
            have hr2 : (r : ℝ) ≤ (t₀ : ℝ) + (T : ℝ) := by exact_mod_cast hr.2
            linarith
          exact hjt (hmem.1.le.trans hle)
        rw [min_eq_right (le_of_not_ge hjt), Set.indicator_of_notMem hnot,
          Set.indicator_of_notMem hnot2]
    · simp only [hr, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hjt : τ m j ≤ T
      · simp only [hjt, ↓reduceIte]
        refine Set.indicator_of_notMem (fun hmem ↦ hr ⟨?_, ?_⟩) _
        · exact (le_self_add (a := t₀) (b := min (τ m j) T)).trans_lt hmem.1
        · exact hmem.2.trans (add_le_add_right (min_le_right _ _) t₀)
      · simp [hjt]
  have hgains_eq (m : ℕ) (ω : Ω) :
      simpleGains (τ' m) (n m) (a' m) W (t₀ + T) ω =
        simpleGains (τ m) (n m) (a m) W' T ω := by
    simp only [simpleGains_def, τ', a']
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < n m := Finset.mem_range.mp hj
    by_cases hjt : τ m j ≤ T
    · simp only [hjt, ↓reduceIte, min_eq_left hjt,
        min_eq_left (add_le_add_right (min_le_right _ _) t₀),
        min_eq_left (add_le_add_right hjt t₀)]
      dsimp only [W']
      ring
    · have h1 : min (τ m j) T = T := min_eq_right (le_of_not_ge hjt)
      have h2 : min (τ m (j + 1)) T = T :=
        min_eq_right ((le_of_not_ge hjt).trans
          (hτ_mono m hj_lt.le (Nat.succ_le_of_lt hj_lt) (Nat.le_succ j)))
      simp only [hjt, ↓reduceIte, h1, h2, sub_self, mul_zero]
  have herr_T' : Tendsto (fun m ↦ eLpNorm
      (fun p ↦ simpleHolding (τ' m) (n m) (a' m) p.1 p.2 -
        (Set.Ioc t₀ (t₀ + T)).indicator (fun _ ↦ H p.1 p.2) p.1) 2
          ((timeMeasure (t₀ + T)).prod P_u)) atTop (𝓝 0) := by
    have hnorm (m : ℕ) :
        eLpNorm (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ' m) (n m) (a' m) p.1 p.2 -
          (Set.Ioc t₀ (t₀ + T)).indicator (fun _ ↦ H p.1 p.2) p.1) 2
            ((timeMeasure (t₀ + T)).prod P_u) =
        eLpNorm (fun p : ℝ≥0 × Ω ↦
          simpleHolding (τ m) (n m) (a m) p.1 p.2 - H (t₀ + p.1) p.2) 2
            ((timeMeasure T).prod P_u) := by
      have hres_ind (m : ℕ) :
          (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ' m) (n m) (a' m) p.1 p.2 -
            (Set.Ioc t₀ (t₀ + T)).indicator (fun _ ↦ H p.1 p.2) p.1) =
          ((Set.Ioc t₀ (t₀ + T)) ×ˢ (Set.univ : Set Ω)).indicator
            (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ' m) (n m) (a' m) p.1 p.2 - H p.1 p.2) := by
        ext ⟨r, ω⟩
        by_cases hmem : r ∈ Set.Ioc t₀ (t₀ + T)
        · have hmem' : (r, ω) ∈ Set.Ioc t₀ (t₀ + T) ×ˢ (Set.univ : Set Ω) := ⟨hmem, Set.mem_univ _⟩
          simp [hmem, hmem']
        · have hmem' : (r, ω) ∉ Set.Ioc t₀ (t₀ + T) ×ˢ (Set.univ : Set Ω) := fun h ↦ hmem h.1
          have hz1 : simpleHolding (τ' m) (n m) (a' m) r ω = 0 := by
            have hnot : ¬(t₀ < r ∧ r ≤ t₀ + T) := hmem
            rw [hhold_eq, ite_eq_right (fun h ↦ absurd h hnot)]
          simp [hmem, hmem', hz1]
      have heq_sub : eLpNorm (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ' m) (n m) (a' m) p.1 p.2 -
          (Set.Ioc t₀ (t₀ + T)).indicator (fun _ ↦ H p.1 p.2) p.1) 2
            ((timeMeasure (t₀ + T)).prod P_u) =
          eLpNorm (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ' m) (n m) (a' m) p.1 p.2 - H p.1 p.2) 2
            ((nnvolume.restrict (Set.Ioc t₀ (t₀ + T))).prod P_u) := by
        have hms : NullMeasurableSet (Set.Ioc t₀ (t₀ + T) ×ˢ (Set.univ : Set Ω))
            ((timeMeasure (t₀ + T)).prod P_u) :=
          (measurableSet_Ioc.prod MeasurableSet.univ).nullMeasurableSet
        rw [hres_ind m, eLpNorm_indicator_eq_eLpNorm_restrict hms]
        congr 1
        rw [← Measure.restrict_prod_eq_prod_univ]
        congr 1
        rw [timeMeasure_def, ← nnvolume_def, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_left (show (0 : ℝ≥0) ≤ t₀ from bot_le))]
      rw [heq_sub, ← hmap_prod T, eLpNorm_map_measure]
      · refine eLpNorm_congr_ae ?_
        have hnull : ((timeMeasure T).prod P_u)
            ((Set.Ioc 0 T)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
          rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
            Set.compl_inter_self, measure_empty, zero_mul]
        filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp
        have hpIoc : p.1 ∈ Set.Ioc 0 T := by simpa using hp
        dsimp only [Function.comp_def]
        have hmem : t₀ < t₀ + p.1 ∧ t₀ + p.1 ≤ t₀ + T :=
          ⟨lt_add_of_pos_right t₀ hpIoc.1, add_le_add_right hpIoc.2 t₀⟩
        rw [hhold_eq]
        simp [hmem]
      · exact ((((isStronglyPredictable_simpleHolding (ha' m)).mono
          ℱ.predictable_le_prod).sub
          (hH.isStronglyPredictable.mono ℱ.predictable_le_prod)).aestronglyMeasurable)
      · exact (hm_add.comp measurable_fst |>.prodMk measurable_snd).aemeasurable
    simpa [hnorm] using herr_T
  have ht₂ := (hW.isBrownianItoIntegral_itoIntegral hc hH_ind).tendsto_simpleGains
    (t₀ + T) n τ' a' hτ' ha' ha₂' herr_T'
  have ht₂' : Tendsto (fun m ↦ eLpNorm
      (simpleGains (τ m) (n m) (a m) W' T -
        hW.itoIntegral (fun r ω ↦ (Set.Ioc t₀ (t₀ + T)).indicator (fun _ ↦ H r ω) r) (t₀ + T))
      2 P_u) atTop (𝓝 0) := by
    have heq (m : ℕ) :
        simpleGains (τ m) (n m) (a m) W' T -
          hW.itoIntegral (fun r ω ↦ (Set.Ioc t₀ (t₀ + T)).indicator (fun _ ↦ H r ω) r) (t₀ + T) =
        simpleGains (τ' m) (n m) (a' m) W (t₀ + T) -
          hW.itoIntegral (fun r ω ↦ (Set.Ioc t₀ (t₀ + T)).indicator (fun _ ↦ H r ω) r) (t₀ + T) :=
      by ext ω; simp only [Pi.sub_apply, hgains_eq m ω]
    simpa [heq] using ht₂
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ hW'.memLp_simpleGains (hτ_mono m) (ha m) (ha_lp m) T)
    (hW'.memLp_itoIntegral hc' hH' T)
    (hW.memLp_itoIntegral hc hH_ind (t₀ + T))
    ht₁ ht₂'

private lemma localItoIntegral_shift_indist {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P_u) (hc : ∀ᵐ ω ∂P_u, Continuous (fun t ↦ W t ω))
    (t₀ : ℝ≥0) {H : ℝ≥0 → Ω → ℝ} (hH : LocallyBrownianIntegrable ℱ P_u H) :
    let ℱ' := shiftFiltration ℱ t₀
    let W' : ℝ≥0 → Ω → ℝ := fun u ω ↦ W (t₀ + u) ω - W t₀ ω
    let hW' : IsFilteredPreBrownianReal ℱ' W' P_u :=
      { toIsPreBrownianReal := hW.toIsPreBrownianReal.shift t₀
        adapted := fun u ↦ (hW.adapted (t₀ + u)).sub
          ((hW.adapted t₀).mono (ℱ.mono le_self_add) le_rfl)
        indep_sub := fun u v huv ↦ by
          have heq : (W' v - W' u : Ω → ℝ) = fun ω ↦ W (t₀ + v) ω - W (t₀ + u) ω := by
            ext ω; dsimp only [Pi.sub_apply, W']; ring
          rw [heq]
          exact hW.indep_sub (add_le_add_right huv t₀) }
    ∀ T : ℝ≥0,
      hW'.localItoIntegral (fun u ω ↦ H (t₀ + u) ω) T =ᵐ[P_u]
        hW.localItoIntegral (fun r ω ↦ (Set.Ioc t₀ (t₀ + T)).indicator (fun _ ↦ H r ω) r)
          (t₀ + T) := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro ℱ' W' hW' T
  have hc' := ae_continuous_add_left hc t₀
  have hm_add : Measurable (fun u : ℝ≥0 ↦ t₀ + u) := measurable_add_left_nnreal t₀
  have hH' := locallyBrownianIntegrable_shift t₀ hH
  have hH_ind : LocallyBrownianIntegrable ℱ P_u
      (fun r ω ↦ (Set.Ioc t₀ (t₀ + T)).indicator (fun _ ↦ H r ω) r) :=
    indicator_Ioc_locallyBrownianIntegrable_from hH le_self_add
  obtain ⟨τ, hτ_loc, hτ_mono, _, hτ_bi⟩ := hH.exists_isLocalizingSequence_brownianIntegrable
  let Hτ (n : ℕ) (r : ℝ≥0) (ω : Ω) : ℝ := if (r : WithTop ℝ≥0) ≤ τ n ω then H r ω else 0
  have hsh_eq (n : ℕ) := itoIntegral_shift_indist hW hc t₀ (hτ_bi n) T
  have hbi'_n (n : ℕ) : BrownianIntegrable ℱ' P_u (fun u ω ↦ Hτ n (t₀ + u) ω) := by
    refine ⟨isStronglyPredictable_shift t₀ (hτ_bi n).isStronglyPredictable, fun S ↦ ?_⟩
    have hmap_time (S : ℝ≥0) :
        (timeMeasure S).map (fun u : ℝ≥0 ↦ t₀ + u) =
          (nnvolume.restrict (Set.Ioc t₀ (t₀ + S))) := by
      rw [timeMeasure_def, ← nnvolume_def]
      have hpre : (fun u : ℝ≥0 ↦ t₀ + u) ⁻¹' Set.Ioc t₀ (t₀ + S) = Set.Ioc 0 S := by
        ext u; simp
      have hsub : Set.Ioc t₀ (t₀ + S) ⊆ Set.Ici t₀ :=
        fun (s : ℝ≥0) (h : s ∈ Set.Ioc t₀ (t₀ + S)) ↦ h.1.le
      calc (nnvolume.restrict (Set.Ioc 0 S)).map (fun u : ℝ≥0 ↦ t₀ + u)
          = (nnvolume.restrict ((fun u : ℝ≥0 ↦ t₀ + u) ⁻¹' Set.Ioc t₀ (t₀ + S))).map
              (fun u : ℝ≥0 ↦ t₀ + u) := by rw [hpre]
        _ = (nnvolume.map (fun u : ℝ≥0 ↦ t₀ + u)).restrict (Set.Ioc t₀ (t₀ + S)) :=
            (Measure.restrict_map hm_add measurableSet_Ioc).symm
        _ = nnvolume.restrict (Set.Ioc t₀ (t₀ + S)) := by
            rw [map_add_left_nnvolume t₀, Measure.restrict_restrict measurableSet_Ioc,
              Set.inter_eq_left.mpr hsub]
    have hmap_prod :
        ((timeMeasure S).prod P_u).map (fun p : ℝ≥0 × Ω ↦ (t₀ + p.1, p.2)) =
          (nnvolume.restrict (Set.Ioc t₀ (t₀ + S))).prod P_u := by
      have heq : (fun p : ℝ≥0 × Ω ↦ (t₀ + p.1, p.2)) = Prod.map (fun u : ℝ≥0 ↦ t₀ + u) id := rfl
      rw [heq, ← Measure.map_prod_map (timeMeasure S) P_u hm_add measurable_id,
        hmap_time S, Measure.map_id]
    have hres_le : nnvolume.restrict (Set.Ioc t₀ (t₀ + S)) ≤ timeMeasure (t₀ + S) := by
      rw [timeMeasure_def, ← nnvolume_def]
      exact Measure.restrict_mono (Set.Ioc_subset_Ioc_left (show (0 : ℝ≥0) ≤ t₀ from bot_le)) le_rfl
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    have hmem : MemLp (Function.uncurry (Hτ n)) 2 (((timeMeasure S).prod P_u).map
        (fun p : ℝ≥0 × Ω ↦ (t₀ + p.1, p.2))) := by
      rw [hmap_prod]
      exact ((hτ_bi n).memLp_timeMeasure (t₀ + S)).mono_measure (Measure.prod_mono hres_le le_rfl)
    have hm : Measurable (fun p : ℝ≥0 × Ω ↦ (t₀ + p.1, p.2)) :=
      hm_add.comp measurable_fst |>.prodMk measurable_snd
    exact (memLp_map_measure_iff hmem.aestronglyMeasurable hm.aemeasurable).mp hmem
  have hbi_ind_n (n : ℕ) : BrownianIntegrable ℱ P_u
      (fun r ω ↦ (Set.Ioc t₀ (t₀ + T)).indicator (fun _ ↦ Hτ n r ω) r) := by
    have heq : (fun (r : ℝ≥0) ω ↦ (Set.Ioc t₀ (t₀ + T)).indicator (fun _ ↦ Hτ n r ω) r) =
        (fun (r : ℝ≥0) ω ↦
          if (r : WithTop ℝ≥0) ≤ ((t₀ + T : ℝ≥0) : WithTop ℝ≥0) then Hτ n r ω else 0) -
        (fun (r : ℝ≥0) ω ↦
          if (r : WithTop ℝ≥0) ≤ (t₀ : WithTop ℝ≥0) then Hτ n r ω else 0) := by
      ext r ω; dsimp only [Pi.sub_apply]; simp only [WithTop.coe_le_coe]
      by_cases h1 : r ≤ t₀
      · rw [Set.indicator_of_notMem (fun (h : r ∈ Set.Ioc t₀ (t₀ + T)) ↦ h1.not_gt h.1),
          ite_eq_left (h1.trans le_self_add), ite_eq_left h1, sub_self]
      · by_cases h2 : r ≤ t₀ + T
        · rw [Set.indicator_of_mem (show r ∈ Set.Ioc t₀ (t₀ + T) from ⟨lt_of_not_ge h1, h2⟩),
            ite_eq_left h2, ite_eq_right h1, sub_zero]
        · rw [Set.indicator_of_notMem (fun (h : r ∈ Set.Ioc t₀ (t₀ + T)) ↦ h2 h.2),
            ite_eq_right h2, ite_eq_right h1, sub_self]
    rw [heq]
    exact ((hτ_bi n).ite_le (isStoppingTime_const ℱ (t₀ + T))).sub
      ((hτ_bi n).ite_le (isStoppingTime_const ℱ t₀))
  filter_upwards [hτ_loc.tendsto_top,
    ae_all_iff.mpr fun n ↦ hW'.localItoIntegral_eq_itoIntegral_on_event_ae hc' hH' (hbi'_n n) T,
    ae_all_iff.mpr fun n ↦
      hW.localItoIntegral_eq_itoIntegral_on_event_ae hc hH_ind (hbi_ind_n n) (t₀ + T),
    ae_all_iff.mpr hsh_eq] with ω htop hev1 hev2 hito
  obtain ⟨n, hn⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top (t₀ + T)))).exists
  have h1 := hev1 n fun u hu ↦ by
    have hle : ((t₀ + u : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω :=
      (WithTop.coe_le_coe.mpr (add_le_add_right hu.2 t₀)).trans hn.le
    dsimp only [Hτ]; rw [ite_eq_left hle]
  have h2 := hev2 n fun r hr ↦ by
    have hle : (r : WithTop ℝ≥0) ≤ τ n ω := (WithTop.coe_le_coe.mpr hr.2).trans hn.le
    by_cases hmem : r ∈ Set.Ioc t₀ (t₀ + T)
    · dsimp only [Hτ, Set.indicator_of_mem hmem]; rw [ite_eq_left hle]
    · simp [hmem]
  exact h1.trans ((hito n).trans h2.symm)

end TimeShiftIto

section PostT0ItoFormula

variable {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P_u : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}

private lemma integrableOn_finset_sum_from {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (I : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ I, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ I, f i x) s μ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a I)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma locallyBrownianIntegrable_finset_sum_from {ι : Type*} (I : Finset ι)
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i ∈ I, LocallyBrownianIntegrable ℱ P_u (H i)) :
    LocallyBrownianIntegrable ℱ P_u (fun τ ω ↦ ∑ i ∈ I, H i τ ω) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (⟨stronglyMeasurable_zero, Eventually.of_forall fun _ _ ↦ MemLp.zero⟩ :
        LocallyBrownianIntegrable ℱ P_u (fun _ _ ↦ 0))
  | @insert a I ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hH a (Finset.mem_insert_self a I)).add (ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi))

/-- Increment space-time Itô formula on `Ioc t s` (`t₀ ≤ t ≤ s ≤ 1`) along a post-`t₀`
controlled diffusion `IsControlledDiffusionFrom prob t₀ hB u X`. -/
theorem IsControlledDiffusionFrom.ito_formula_sub {prob : LQOptimalControl d m} {t₀ : ℝ≥0}
    {hB : IsFilteredIndepPreBrownian ℱ B P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsControlledDiffusionFrom prob t₀ hB u X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsSpaceTimeC12 (fun r y ↦ V y r))
    {t s : ℝ≥0} (ht0t : t₀ ≤ t) (hts : t ≤ s) (hs1 : s ≤ 1) :
    ∀ᵐ ω ∂P_u, V (X s ω) (s : ℝ) - V (X t ω) (t : ℝ) =
      multiLocalItoIntegral hB (fun r τ ω' ↦ (Set.Ioc t s).indicator (fun _ ↦
        ∑ i : Fin d, spaceTimeGradCoord (fun r' y ↦ V y r') i (τ : ℝ) (X τ ω') *
          prob.σ (τ : ℝ) i r) τ) s ω +
      ∫ τ in Set.Ioc t s, (timeDeriv V (X τ ω) (τ : ℝ) +
        ⟪spaceGrad V (X τ ω) (τ : ℝ), controlledDrift prob u (X τ ω) (τ : ℝ)⟫_ℝ +
        (1 / 2) * diffusionHessianTrace prob.σ V (X τ ω) (τ : ℝ)) ∂nnvolume := by
  have := hB.isProbabilityMeasure
  obtain ⟨ht01, hcB, hX_pred, hcX, hσ, hb, hsde⟩ := hX
  let ℱ' := shiftFiltration ℱ t₀
  let B' : Fin m → ℝ≥0 → Ω → ℝ := fun r v ω ↦ B r (t₀ + v) ω - B r t₀ ω
  let hB' : IsFilteredIndepPreBrownian ℱ' B' P_u :=
    isFilteredIndepPreBrownian_shift (ι := Fin m) hB t₀
  have hcB' (r : Fin m) : ∀ᵐ ω ∂P_u, Continuous (fun v ↦ B' r v ω) :=
    ae_continuous_add_left (hcB r) t₀
  let X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun v ω ↦ X (t₀ + v) ω
  have hX'_pred : IsStronglyPredictable ℱ' X' := isStronglyPredictable_shift t₀ hX_pred
  have hX'_cont : ∀ᵐ ω ∂P_u, Continuous (fun v ↦ X' v ω) :=
    hcX.mono fun _ hω ↦ hω.comp (continuous_const.add continuous_id)
  let σ' : Fin d → Fin m → ℝ≥0 → Ω → ℝ := fun i r v _ ↦ prob.σ ((t₀ + v : ℝ≥0) : ℝ) i r
  have hσ' (i : Fin d) (r : Fin m) : LocallyBrownianIntegrable ℱ' P_u (σ' i r) :=
    locallyBrownianIntegrable_shift t₀ (hσ i r)
  let b' : Fin d → ℝ≥0 → Ω → ℝ := fun i v ω ↦
    controlledDrift prob u (X' v ω) ((t₀ + v : ℝ≥0) : ℝ) i
  let T : ℝ≥0 := 1 - t₀
  have hT_eq : t₀ + T = 1 := add_tsub_cancel_of_le ht01
  have hb' (i : Fin d) : ∀ᵐ ω ∂P_u, IntegrableOn (fun v ↦ b' i v ω) (Set.Iic T) nnvolume := by
    filter_upwards [hb i] with ω hω
    rw [integrableOn_Iic_iff_Ioc_nnvolume]
    have hsub : Set.Ioc (t₀ + 0) (t₀ + T) ⊆ Set.Ioc t₀ 1 := by
      rw [add_zero, hT_eq]
    exact (integrableOn_add_left_nnvolume (hω.mono_set hsub)).1
  have hσ_loc (i : Fin d) (r : Fin m) (v : ℝ≥0) (hv : v ≤ T) :
      (hB'.coord_isFilteredPreBrownianReal r).localItoIntegral (σ' i r) v =ᵐ[P_u]
      (hB.coord_isFilteredPreBrownianReal r).localItoIntegral
        (fun τ _ ↦ (Set.Ioc t₀ 1).indicator (fun _ ↦ prob.σ (τ : ℝ) i r) τ) (t₀ + v) := by
    have hsh := localItoIntegral_shift_indist (hB.coord_isFilteredPreBrownianReal r) (hcB r) t₀
      (hσ i r) v
    have h_ind_eq :
        (fun (τ : ℝ≥0) (_ : Ω) ↦ (Set.Ioc t₀ (t₀ + v)).indicator
          (fun _ ↦ prob.σ (τ : ℝ) i r) τ) =
        fun (τ : ℝ≥0) (_ : Ω) ↦
          if (τ : WithTop ℝ≥0) ≤ ((t₀ + v : ℝ≥0) : WithTop ℝ≥0) then
            (Set.Ioc t₀ 1).indicator (fun _ ↦ prob.σ (τ : ℝ) i r) τ else 0 := by
      ext τ _; simp only [WithTop.coe_le_coe]
      by_cases h1 : τ ≤ t₀ + v
      · have hle1 : τ ≤ 1 := h1.trans (hT_eq ▸ add_le_add_right hv t₀)
        rw [ite_eq_left h1]
        by_cases h0 : t₀ < τ
        · simp [h0, h1, hle1]
        · simp [h0]
      · rw [ite_eq_right h1]; simp [show ¬(t₀ < τ ∧ τ ≤ t₀ + v) from fun h ↦ h1 h.2]
    have h_stop := ((hB.coord_isFilteredPreBrownianReal r).localItoIntegral_ite_le_indist (hcB r)
      (indicator_Ioc_locallyBrownianIntegrable_from (hσ i r) ht01)
      (isStoppingTime_const ℱ (t₀ + v))).ae_eq_eval (t₀ + v)
    filter_upwards [hsh, h_stop] with ω e1 e2
    dsimp only [σ'] at e1 ⊢
    rw [e1, h_ind_eq, e2,
      stoppedProcess_eq_of_le (τ := fun _ : Ω ↦ ((t₀ + v : ℝ≥0) : WithTop ℝ≥0)) le_rfl]
  have hσ_indist (i : Fin d) (r : Fin m) :
      (fun v ω ↦ (hB'.coord_isFilteredPreBrownianReal r).localItoIntegral (σ' i r)
        (min v T) ω) ≡ᵐ[P_u]
      fun v ω ↦ (hB.coord_isFilteredPreBrownianReal r).localItoIntegral
        (fun (τ : ℝ≥0) (_ : Ω) ↦
          (Set.Ioc t₀ 1).indicator (fun _ ↦ prob.σ (τ : ℝ) i r) τ) (t₀ + min v T) ω := by
    have hcL :=
      (hB'.coord_isFilteredPreBrownianReal r).ae_continuous_localItoIntegral (hcB' r) (hσ' i r)
    have hcR := (hB.coord_isFilteredPreBrownianReal r).ae_continuous_localItoIntegral (hcB r)
      (indicator_Ioc_locallyBrownianIntegrable_from (hσ i r) ht01)
    have hind := (indist_iff_forall_ae_eq
      (hcL.mono fun _ hω ↦ hω.comp (continuous_id.min continuous_const))
      (hcR.mono fun _ hω ↦ hω.comp (continuous_const.add
        (continuous_id.min continuous_const)))).mpr
      fun v ↦ hσ_loc i r (min v T) (min_le_right v T)
    exact hind
  have hX'_sde : ∀ᵐ ω ∂P_u, ∀ v ≤ T, ∀ i : Fin d,
      X' v ω i = X' 0 ω i + multiLocalItoIntegral hB' (σ' i) v ω +
        ∫ w in Set.Iic v, b' i w ω ∂nnvolume := by
    filter_upwards [hsde, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun r ↦ hσ_indist i r,
      ae_all_iff.mpr hb] with ω hω hsω hbω v hv i
    have hmem : t₀ + v ∈ Set.Icc t₀ 1 :=
      ⟨le_self_add, hT_eq ▸ add_le_add_right hv t₀⟩
    have h1 := hω (t₀ + v) hmem i
    have hsto : multiLocalItoIntegral hB' (σ' i) v ω =
        multiLocalItoIntegral hB (fun r s _ ↦ (Set.Ioc t₀ 1).indicator
          (fun _ ↦ prob.σ (s : ℝ) i r) s) (t₀ + v) ω := by
      simp only [multiLocalItoIntegral_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hsr := hsω i r v
      simpa [min_eq_left hv] using hsr
    have hdrift : ∫ w in Set.Iic v, b' i w ω ∂nnvolume =
        ∫ s in Set.Ioc t₀ (t₀ + v), controlledDrift prob u (X s ω) (s : ℝ) i ∂nnvolume := by
      have hsub : Set.Ioc (t₀ + 0) (t₀ + v) ⊆ Set.Ioc t₀ 1 := by
        rw [add_zero]; exact Set.Ioc_subset_Ioc_right hmem.2
      have hin := integrableOn_add_left_nnvolume ((hbω i).mono_set hsub)
      rw [integral_Iic_eq_Ioc_nnvolume]
      simpa only [add_zero, b', X'] using hin.2
    rw [show X' v ω i = X (t₀ + v) ω i from rfl, show X' 0 ω i = X t₀ ω i from by simp [X'],
      h1, hsto, hdrift]
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun v y ↦ V y ((t₀ : ℝ) + v)
  have hF' : IsSpaceTimeC12 F' := by
    refine ⟨fun x ↦ (hV.1 x).comp (differentiable_id.const_add (t₀ : ℝ)), ?_,
      fun r ↦ hV.2.2.1 ((t₀ : ℝ) + r), ?_, ?_⟩
    · have heq : (Function.uncurry fun r x ↦ deriv (fun w ↦ F' w x) r) =
          fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
            spaceTimeTimeDeriv (fun s y ↦ V y s) ((t₀ : ℝ) + p.1) p.2 := by
        ext ⟨r, x⟩; dsimp only [F', Function.uncurry_apply_pair, spaceTimeTimeDeriv_apply]
        have hd : HasDerivAt (fun w ↦ V x ((t₀ : ℝ) + w))
            (deriv (fun s ↦ V x s) ((t₀ : ℝ) + r) * 1) r :=
          (hV.1 x ((t₀ : ℝ) + r)).hasDerivAt.comp r ((hasDerivAt_id r).const_add (t₀ : ℝ))
        simpa using hd.deriv
      rw [heq]
      exact hV.continuous_spaceTimeTimeDeriv.comp
        ((continuous_const.add continuous_fst).prodMk continuous_snd)
    · exact hV.2.2.2.1.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)
    · exact hV.2.2.2.2.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)
  let t' : ℝ≥0 := t - t₀
  let s' : ℝ≥0 := s - t₀
  have hts' : t' ≤ s' := tsub_le_tsub_right hts t₀
  have hsT' : s' ≤ T := tsub_le_tsub_right hs1 t₀
  have ht_eq : t₀ + t' = t := add_tsub_cancel_of_le ht0t
  have hs_eq : t₀ + s' = s := add_tsub_cancel_of_le (ht0t.trans hts)
  let H_ito' : Fin m → ℝ≥0 → Ω → ℝ := fun r v ω' ↦
    ∑ i : Fin d, spaceTimeGradCoord F' i (v : ℝ) (X' v ω') * σ' i r v ω'
  have hH_ito_loc' (r : Fin m) : LocallyBrownianIntegrable ℱ' P_u (H_ito' r) := by
    refine locallyBrownianIntegrable_finset_sum_from Finset.univ fun i _ ↦ ?_
    have hcoe_pred : IsStronglyPredictable ℱ' (fun (v : ℝ≥0) (_ : Ω) ↦ (v : ℝ)) :=
      MeasureTheory.StronglyAdapted.isStronglyPredictable_of_continuous
        (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ NNReal.continuous_coe)
    have hg_pred : IsStronglyPredictable ℱ'
        (fun v ω' ↦ spaceTimeGradCoord F' i (v : ℝ) (X' v ω')) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ'.predictable
      exact (hF'.continuous_spaceTimeGradCoord i).stronglyMeasurable.comp_measurable
        (hcoe_pred.measurable.prodMk hX'_pred.measurable)
    exact (hσ' i r).mul_continuous_predictable hg_pred (hX'_cont.mono fun ω hcω ↦
      (hF'.continuous_spaceTimeGradCoord i).comp (NNReal.continuous_coe.prodMk hcω))
  let H_ito : Fin m → ℝ≥0 → Ω → ℝ := fun r τ ω' ↦
    ∑ i : Fin d, spaceTimeGradCoord (fun r' y ↦ V y r') i (τ : ℝ) (X τ ω') *
      prob.σ (τ : ℝ) i r
  have hH_ito_loc (r : Fin m) : LocallyBrownianIntegrable ℱ P_u (H_ito r) := by
    refine locallyBrownianIntegrable_finset_sum_from Finset.univ fun i _ ↦ ?_
    have hcoe_pred : IsStronglyPredictable ℱ (fun (τ : ℝ≥0) (_ : Ω) ↦ (τ : ℝ)) :=
      MeasureTheory.StronglyAdapted.isStronglyPredictable_of_continuous
        (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ NNReal.continuous_coe)
    have hg_pred : IsStronglyPredictable ℱ
        (fun τ ω' ↦ spaceTimeGradCoord (fun r' y ↦ V y r') i (τ : ℝ) (X τ ω')) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact (hV.continuous_spaceTimeGradCoord i).stronglyMeasurable.comp_measurable
        (hcoe_pred.measurable.prodMk hX_pred.measurable)
    exact (hσ i r).mul_continuous_predictable hg_pred (hcX.mono fun ω hcω ↦
      (hV.continuous_spaceTimeGradCoord i).comp (NNReal.continuous_coe.prodMk hcω))
  have hH_ito_shift (r : Fin m) :
      (fun v ω' ↦ H_ito r (t₀ + v) ω') = H_ito' r := by
    ext v ω'
    simp only [H_ito, H_ito', σ', X', F', spaceTimeGradCoord_apply, NNReal.coe_add]
  have hsto_match :
      multiLocalItoIntegral hB' (fun r v ω' ↦ (Set.Ioc t' s').indicator
        (fun _ ↦ H_ito' r v ω') v) s' =ᵐ[P_u]
      multiLocalItoIntegral hB (fun r τ ω' ↦ (Set.Ioc t s).indicator
        (fun _ ↦ H_ito r τ ω') τ) s := by
    have hcoord (r : Fin m) :
        (hB'.coord_isFilteredPreBrownianReal r).localItoIntegral
          (fun v ω' ↦ (Set.Ioc t' s').indicator (fun _ ↦ H_ito' r v ω') v) s' =ᵐ[P_u]
        (hB.coord_isFilteredPreBrownianReal r).localItoIntegral
          (fun τ ω' ↦ (Set.Ioc t s).indicator (fun _ ↦ H_ito r τ ω') τ) s := by
      let H_ind : ℝ≥0 → Ω → ℝ := fun τ ω' ↦ (Set.Ioc t s).indicator (fun _ ↦ H_ito r τ ω') τ
      have hH_ind : LocallyBrownianIntegrable ℱ P_u H_ind :=
        indicator_Ioc_locallyBrownianIntegrable_from (hH_ito_loc r) hts
      have hsh := localItoIntegral_shift_indist (hB.coord_isFilteredPreBrownianReal r) (hcB r) t₀
        hH_ind s'
      have h_eq1 : (fun v ω' ↦ H_ind (t₀ + v) ω') =
          fun v ω' ↦ (Set.Ioc t' s').indicator (fun _ ↦ H_ito' r v ω') v := by
        ext v ω'; dsimp only [H_ind]
        rw [← hH_ito_shift r]
        have hmem : t₀ + v ∈ Set.Ioc t s ↔ v ∈ Set.Ioc t' s' := by
          rw [← ht_eq, ← hs_eq]
          simp [Set.mem_Ioc, add_lt_add_iff_left, add_le_add_iff_left]
        by_cases hv : v ∈ Set.Ioc t' s'
        · have hv' : t₀ + v ∈ Set.Ioc t s := hmem.mpr hv
          simp [hv, hv']
        · have hv' : t₀ + v ∉ Set.Ioc t s := fun h ↦ hv (hmem.mp h)
          simp [hv, hv']
      have h_eq2 : (fun r' ω' ↦ (Set.Ioc t₀ s).indicator (fun _ ↦ H_ind r' ω') r') = H_ind := by
        ext r' ω'; dsimp only [H_ind]
        by_cases hr' : r' ∈ Set.Ioc t s
        · exact Set.indicator_of_mem (⟨ht0t.trans_lt hr'.1, hr'.2⟩ : r' ∈ Set.Ioc t₀ s) _
        · simp [hr']
      rw [hs_eq] at hsh
      have hsh' : (hB'.coord_isFilteredPreBrownianReal r).localItoIntegral
            (fun v ω' ↦ H_ind (t₀ + v) ω') s' =ᵐ[P_u]
          (hB.coord_isFilteredPreBrownianReal r).localItoIntegral H_ind s := by
        refine hsh.mono fun ω hω ↦ ?_
        simpa only [h_eq2] using hω
      rw [← h_eq1]
      exact hsh'
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω
    simp only [multiLocalItoIntegral_apply]
    exact Finset.sum_congr rfl fun r _ ↦ hω r
  have hito := hB'.ito_formula_spacetime_multidim_sub hcB' hF' hts' hsT' hX'_pred hX'_cont hσ' hb'
    hX'_sde
  filter_upwards [hito, hsto_match, ae_all_iff.mpr hb,
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun r ↦ (hσ i r).ae_integrableOn_sq, hcX]
    with ω hitoω hstoω hbω hσsqω hcXω
  have hL : F' (s' : ℝ) (X' s' ω) - F' (t' : ℝ) (X' t' ω) =
      V (X s ω) (s : ℝ) - V (X t ω) (t : ℝ) := by
    dsimp only [F', X']
    rw [← NNReal.coe_add, hs_eq, ← NNReal.coe_add, ht_eq]
  rw [hL] at hitoω
  let D : ℝ≥0 → ℝ := fun τ ↦
    timeDeriv V (X τ ω) (τ : ℝ) +
    ⟪spaceGrad V (X τ ω) (τ : ℝ), controlledDrift prob u (X τ ω) (τ : ℝ)⟫_ℝ +
    (1 / 2) * diffusionHessianTrace prob.σ V (X τ ω) (τ : ℝ)
  have hD_int : IntegrableOn D (Set.Ioc t s) nnvolume := by
    have hpath : Continuous (fun τ : ℝ≥0 ↦ ((τ : ℝ), X τ ω)) := NNReal.continuous_coe.prodMk hcXω
    have ht_int : IntegrableOn (fun τ : ℝ≥0 ↦ timeDeriv V (X τ ω) (τ : ℝ))
        (Set.Ioc t s) nnvolume := by
      simp_rw [timeDeriv_eq_spaceTimeTimeDeriv]
      exact ((hV.continuous_spaceTimeTimeDeriv.comp hpath).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    have hgrad_int : IntegrableOn (fun τ : ℝ≥0 ↦
        ⟪spaceGrad V (X τ ω) (τ : ℝ), controlledDrift prob u (X τ ω) (τ : ℝ)⟫_ℝ)
        (Set.Ioc t s) nnvolume := by
      simp_rw [inner_spaceGrad_eq_sum]
      refine integrableOn_finset_sum_from Finset.univ fun i _ ↦ ?_
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hV.continuous_spaceTimeGradCoord i).comp hpath).continuousOn (s := Set.Icc t s)
      have hbi := (hbω i).mono_set (Set.Ioc_subset_Ioc ht0t hs1)
      exact (hbi.norm.const_mul C).mono'
        (((hV.continuous_spaceTimeGradCoord i).comp hpath).aestronglyMeasurable.mul
          hbi.aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (by simpa [Real.norm_eq_abs] using hC τ (Set.Ioc_subset_Icc_self hτ)) (abs_nonneg _))
    have hhess_int : IntegrableOn (fun τ : ℝ≥0 ↦
        (1 / 2) * diffusionHessianTrace prob.σ V (X τ ω) (τ : ℝ)) (Set.Ioc t s) nnvolume := by
      simp_rw [diffusionHessianTrace_eq_sum_hessCoord]
      refine Integrable.const_mul (integrableOn_finset_sum_from Finset.univ fun i _ ↦
        integrableOn_finset_sum_from Finset.univ fun j _ ↦ ?_) (1 / 2)
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hV.continuous_spaceTimeHessCoord i j).comp hpath).continuousOn (s := Set.Icc t s)
      have hcross : IntegrableOn
          (fun τ : ℝ≥0 ↦ ∑ r : Fin m, prob.σ (τ : ℝ) i r * prob.σ (τ : ℝ) j r)
          (Set.Ioc t s) nnvolume := by
        refine integrableOn_finset_sum_from Finset.univ fun r _ ↦ ?_
        have hsub : Set.Ioc t s ⊆ Set.Ioc 0 1 := Set.Ioc_subset_Ioc bot_le hs1
        have hmeas : AEStronglyMeasurable
            (fun τ : ℝ≥0 ↦ prob.σ (τ : ℝ) i r * prob.σ (τ : ℝ) j r)
            (nnvolume.restrict (Set.Ioc t s)) :=
          (((hσ i r).isStronglyPredictable.mul (hσ j r).isStronglyPredictable).mono
            ℱ.predictable_le_prod).measurable.comp
            (measurable_id.prodMk (measurable_const (a := ω))) |>.aestronglyMeasurable
        exact (((hσsqω i r 1).mono_set hsub).add ((hσsqω j r 1).mono_set hsub)).mono' hmeas
          (.of_forall fun τ ↦ by
            rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
            nlinarith [sq_nonneg (|prob.σ (τ : ℝ) i r| - |prob.σ (τ : ℝ) j r|),
              sq_abs (prob.σ (τ : ℝ) i r), sq_abs (prob.σ (τ : ℝ) j r)])
      exact (hcross.norm.const_mul C).mono'
        (((hV.continuous_spaceTimeHessCoord i j).comp hpath).aestronglyMeasurable.mul
          hcross.aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (by simpa [Real.norm_eq_abs] using hC τ (Set.Ioc_subset_Icc_self hτ)) (abs_nonneg _))
    exact (ht_int.add hgrad_int).add hhess_int
  have hD_add := integrableOn_add_left_nnvolume (t₀ := t₀) (a := t') (b := s') (f := D)
    (by simpa only [ht_eq, hs_eq] using hD_int)
  have hD_pt : ∀ v : ℝ≥0,
      spaceTimeTimeDeriv F' (v : ℝ) (X' v ω) +
        ∑ i : Fin d, spaceTimeGradCoord F' i (v : ℝ) (X' v ω) * b' i v ω +
        (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
          spaceTimeHessCoord F' i j (v : ℝ) (X' v ω) * ∑ r : Fin m, σ' i r v ω * σ' j r v ω =
      D (t₀ + v) := fun v ↦ by
    dsimp only [D, F', X', b', σ']
    have htime : spaceTimeTimeDeriv (fun r y ↦ V y ((t₀ : ℝ) + r)) (v : ℝ) (X (t₀ + v) ω) =
        timeDeriv V (X (t₀ + v) ω) ((t₀ + v : ℝ≥0) : ℝ) := by
      rw [spaceTimeTimeDeriv_apply, timeDeriv_apply, NNReal.coe_add]
      have hd : HasDerivAt (fun w ↦ V (X (t₀ + v) ω) ((t₀ : ℝ) + w))
          (deriv (fun s ↦ V (X (t₀ + v) ω) s) ((t₀ : ℝ) + (v : ℝ)) * 1) (v : ℝ) :=
        (hV.1 (X (t₀ + v) ω) ((t₀ : ℝ) + (v : ℝ))).hasDerivAt.comp (v : ℝ)
          ((hasDerivAt_id (v : ℝ)).const_add (t₀ : ℝ))
      simpa using hd.deriv
    have hgrad :
        ∑ i : Fin d, spaceTimeGradCoord (fun r y ↦ V y ((t₀ : ℝ) + r)) i (v : ℝ) (X (t₀ + v) ω) *
          controlledDrift prob u (X (t₀ + v) ω) ((t₀ + v : ℝ≥0) : ℝ) i =
        ⟪spaceGrad V (X (t₀ + v) ω) ((t₀ + v : ℝ≥0) : ℝ),
          controlledDrift prob u (X (t₀ + v) ω) ((t₀ + v : ℝ≥0) : ℝ)⟫_ℝ := by
      rw [inner_spaceGrad_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [spaceTimeGradCoord_apply, NNReal.coe_add]
    have hhess :
        ∑ i : Fin d, ∑ j : Fin d,
          spaceTimeHessCoord (fun r y ↦ V y ((t₀ : ℝ) + r)) i j (v : ℝ) (X (t₀ + v) ω) *
            ∑ r : Fin m, prob.σ ((t₀ + v : ℝ≥0) : ℝ) i r * prob.σ ((t₀ + v : ℝ≥0) : ℝ) j r =
        diffusionHessianTrace prob.σ V (X (t₀ + v) ω) ((t₀ + v : ℝ≥0) : ℝ) := by
      rw [diffusionHessianTrace_eq_sum_hessCoord]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [spaceTimeHessCoord_apply, NNReal.coe_add]
    rw [htime, hgrad, hhess]
  have hD_eq :
      ∫ v in Set.Ioc t' s',
        (spaceTimeTimeDeriv F' (v : ℝ) (X' v ω) +
          ∑ i : Fin d, spaceTimeGradCoord F' i (v : ℝ) (X' v ω) * b' i v ω +
          (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
            spaceTimeHessCoord F' i j (v : ℝ) (X' v ω) *
              ∑ r : Fin m, σ' i r v ω * σ' j r v ω) ∂nnvolume =
      ∫ τ in Set.Ioc t s, D τ ∂nnvolume := by
    simp_rw [hD_pt]
    simpa only [ht_eq, hs_eq] using hD_add.2
  rw [hitoω, hD_eq, ← hstoω]

/-- **`ℱ s`-strong measurability of `segmentWork prob X t s`** from `IsControlledDiffusionFrom`
alone (using `IsStronglyPredictable ℱ X`). -/
theorem stronglyMeasurable_segmentWork_of_isControlledDiffusionFrom (prob : LQOptimalControl d m)
    {t₀ : ℝ≥0} {hB : IsFilteredIndepPreBrownian ℱ B P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsControlledDiffusionFrom prob t₀ hB u X)
    (hf_cont : Continuous (Function.uncurry prob.f)) {t s : ℝ≥0} :
    StronglyMeasurable[ℱ s] (segmentWork prob X t s) := by
  have hX_pred : IsStronglyPredictable ℱ X := hX.2.2.1
  let : MeasurableSpace Ω := ℱ s
  have hinc : @Measurable (Ω × Set.Iic s) (ℝ≥0 × Ω)
      ((ℱ s).prod Subtype.instMeasurableSpace) ℱ.predictable (fun p ↦ ((p.2 : ℝ≥0), p.1)) :=
    measurable_inclusion_predictable.comp measurable_swap
  have hX_prod : StronglyMeasurable[(ℱ s).prod Subtype.instMeasurableSpace]
      (fun p : Ω × Set.Iic s ↦ X (p.2 : ℝ≥0) p.1) :=
    hX_pred.comp_measurable hinc
  have hcoe_prod : StronglyMeasurable[(ℱ s).prod Subtype.instMeasurableSpace]
      (fun p : Ω × Set.Iic s ↦ ((p.2 : ℝ≥0) : ℝ)) :=
    (NNReal.continuous_coe.comp continuous_subtype_val).stronglyMeasurable.comp_measurable
      measurable_snd
  have hf_prod : StronglyMeasurable[(ℱ s).prod Subtype.instMeasurableSpace]
      (fun p : Ω × Set.Iic s ↦ prob.f (X (p.2 : ℝ≥0) p.1) ((p.2 : ℝ≥0) : ℝ)) :=
    hf_cont.comp_stronglyMeasurable (hX_prod.prodMk hcoe_prod)
  let ν : Measure (Set.Iic s) := Measure.comap Subtype.val (nnvolume.restrict (Set.Ioc t s))
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    have hme : MeasurableEmbedding (Subtype.val : Set.Iic s → ℝ≥0) :=
      MeasurableEmbedding.subtype_coe measurableSet_Iic
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ hme.measurableSet_image.mpr hs) _ MeasurableSet.univ,
      Set.image_univ, Subtype.range_val]
    refine (measure_mono (Set.subset_univ (Set.Iic s))).trans_lt ?_
    rw [Measure.restrict_apply_univ]
    by_cases hts : t < s
    · rw [nnvolume_Ioc]; exact ENNReal.ofReal_lt_top
    · rw [Set.Ioc_eq_empty hts, measure_empty]; simp
  have hint_sm : StronglyMeasurable[ℱ s]
      (fun ω ↦ ∫ r : Set.Iic s, prob.f (X (r : ℝ≥0) ω) ((r : ℝ≥0) : ℝ) ∂ν) :=
    hf_prod.integral_prod_right
  have heq : segmentWork prob X t s =
      fun ω ↦ ∫ r : Set.Iic s, prob.f (X (r : ℝ≥0) ω) ((r : ℝ≥0) : ℝ) ∂ν := by
    ext ω
    have hcomap := MeasureTheory.integral_subtype_comap
      (μ := nnvolume.restrict (Set.Ioc t s)) (s := Set.Iic s) (measurableSet_Iic (a := s))
      (fun r ↦ prob.f (X r ω) (r : ℝ))
    rw [Measure.restrict_restrict measurableSet_Iic,
      Set.inter_eq_right.mpr Set.Ioc_subset_Iic_self] at hcomap
    exact (segmentWork_apply prob X t s ω).trans hcomap.symm
  rw [heq]; exact hint_sm

end PostT0ItoFormula

section MultiWienerShift

/-- `MultiWienerSpace (Fin d)` equipped with `multiWienerFiltration (Fin d)`, `multiWienerCoord`,
and `multiWienerMeasure (Fin d)` forms a filtered independent pre-Brownian family. -/
theorem isFilteredIndepPreBrownian_multiWiener (d : ℕ) :
    IsFilteredIndepPreBrownian (multiWienerFiltration (Fin d))
      (fun k : Fin d ↦ multiWienerCoord k) (multiWienerMeasure (Fin d)) := by
  refine ⟨inferInstance, fun k ↦ (isFilteredPreBrownianReal_multiWienerCoord k).toIsPreBrownianReal,
    fun k t ↦ adapted_multiWienerCoord k t, fun s t hst ↦ ?_⟩
  have hind : Indep (MeasurableSpace.comap
        (fun ω (k : Fin d) ↦ multiWienerCoord k t ω - multiWienerCoord k s ω) inferInstance)
      (multiWienerFiltration (Fin d) s) (multiWienerMeasure (Fin d)) := by
    have hpi : (inferInstance : MeasurableSpace (Fin d → ℝ)) =
        ⨆ k : Fin d, MeasurableSpace.comap (fun y : Fin d → ℝ ↦ y k) inferInstance := rfl
    have hcomap : MeasurableSpace.comap
        (fun ω (k : Fin d) ↦ multiWienerCoord k t ω - multiWienerCoord k s ω) inferInstance =
        ⨆ k : Fin d, MeasurableSpace.comap
          (multiWienerCoord k t - multiWienerCoord k s) inferInstance := by
      rw [hpi, MeasurableSpace.comap_iSup]
      refine iSup_congr fun k ↦ ?_
      rw [MeasurableSpace.comap_comp]
      rfl
    rw [hcomap]
    exact indep_iSup_comap_sub_multiWienerFiltration hst
  exact ⟨iIndepFun_sub_multiWienerCoord, hind⟩

/-- Any uncontrolled `(b = 0, σ = I)` pathwise-continuous shifted trajectory
`X r ω = x + (B (max r t₀) ω - B t₀ ω)` satisfies `IsControlledDiffusionFrom prob t₀ hB 0 X`
for every `t₀ ≤ 1`. -/
theorem isControlledDiffusionFrom_zero_shift {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB_all : ∀ (k : Fin d) (ω : Ω), Continuous (fun r ↦ B k r ω))
    {prob : LQOptimalControl d d} (hb0 : prob.b = 0) (hσ1 : prob.σ = fun _ ↦ 1)
    {t₀ : ℝ≥0} (ht₀ : t₀ ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun r ω ↦
      x + WithLp.toLp 2 (fun i ↦ B i (max r t₀) ω - B i t₀ ω)
    IsControlledDiffusionFrom prob t₀ hB 0 X := by
  have := hB.isProbabilityMeasure
  have hcB : ∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun r ↦ B k r ω) :=
    fun k ↦ .of_forall (hcB_all k)
  intro X
  have hX_pred : IsStronglyPredictable ℱ X := by
    have hX_ad : StronglyAdapted ℱ X := fun r ↦ by
      have hm : Measurable[ℱ r] (fun ω (i : Fin d) ↦ B i (max r t₀) ω - B i t₀ ω) := by
        let : MeasurableSpace Ω := ℱ r
        refine measurable_pi_iff.mpr fun i _ hs ↦ ?_
        by_cases hr : t₀ ≤ r
        · rw [max_eq_left hr]
          exact ((hB.coord_isFilteredPreBrownianReal i).adapted r |>.sub
            (((hB.coord_isFilteredPreBrownianReal i).adapted t₀).mono (ℱ.mono hr) le_rfl)) hs
        · have hrt : r ≤ t₀ := le_of_not_ge hr
          have hzero : (fun ω ↦ B i (max r t₀) ω - B i t₀ ω) = fun _ ↦ (0 : ℝ) := by
            ext ω; simp [max_eq_right hrt]
          rw [hzero]
          exact measurable_const hs
      exact ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).stronglyMeasurable.comp_measurable
        hm).const_add x
    refine hX_ad.isStronglyPredictable_of_continuous fun ω ↦ continuous_const.add
      ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp <| continuous_pi fun i ↦
        ((hcB_all i ω).comp (continuous_id.max continuous_const)).sub continuous_const)
  have hσ_loc (i r : Fin d) :
      LocallyBrownianIntegrable ℱ P (fun s (_ : Ω) ↦ prob.σ (s : ℝ) i r) := by
    have heq : (fun (s : ℝ≥0) (_ : Ω) ↦ prob.σ (s : ℝ) i r) =
        fun _ (_ : Ω) ↦ (1 : Matrix (Fin d) (Fin d) ℝ) i r := by
      ext s _; rw [hσ1]
    rw [heq]
    exact (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P)
      (ξ := fun _ : Ω ↦ (1 : Matrix (Fin d) (Fin d) ℝ) i r)).mpr stronglyMeasurable_const
  have hb_int (i : Fin d) : ∀ᵐ ω ∂P,
      IntegrableOn (fun s ↦ controlledDrift prob 0 (X s ω) (s : ℝ) i) (Set.Ioc t₀ 1) nnvolume := by
    refine .of_forall fun ω ↦ ?_
    simp [hb0]
  have hIto (i : Fin d) :
      (fun t ω ↦ multiLocalItoIntegral hB (fun r s _ ↦
        (Set.Ioc t₀ 1).indicator (fun _ ↦ prob.σ (s : ℝ) i r) s) t ω) ≡ᵐ[P]
      fun t ω ↦ B i (min (max t t₀) 1) ω - B i t₀ ω := by
    have hcoord (r : Fin d) :
        (hB.coord_isFilteredPreBrownianReal r).localItoIntegral
          (fun s _ ↦ (Set.Ioc t₀ 1).indicator (fun _ ↦ prob.σ (s : ℝ) i r) s) ≡ᵐ[P]
        fun t ω ↦ if i = r then B r (min (max t t₀) 1) ω - B r t₀ ω else 0 := by
      by_cases hir : i = r
      · subst hir
        let hW := hB.coord_isFilteredPreBrownianReal i
        have h1_loc : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
          (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P) (ξ := fun _ ↦ (1 : ℝ))).mpr
            stronglyMeasurable_const
        have heq : (fun (s : ℝ≥0) (_ : Ω) ↦
            (Set.Ioc t₀ 1).indicator (fun _ ↦ prob.σ (s : ℝ) i i) s) =
            (fun (s : ℝ≥0) (ω' : Ω) ↦
              if (s : WithTop ℝ≥0) ≤ ((1 : ℝ≥0) : WithTop ℝ≥0) then
                (1 : ℝ≥0 → Ω → ℝ) s ω' else 0) -
            (fun (s : ℝ≥0) (ω' : Ω) ↦
              if (s : WithTop ℝ≥0) ≤ (t₀ : WithTop ℝ≥0) then
                (1 : ℝ≥0 → Ω → ℝ) s ω' else 0) := by
          ext s _; dsimp only [Pi.sub_apply, Pi.one_apply]
          simp only [WithTop.coe_le_coe, hσ1, Matrix.one_apply_eq]
          by_cases h1 : s ≤ t₀
          · simp [h1, h1.trans ht₀]
          · by_cases h2 : s ≤ 1
            · simp [Set.indicator_of_mem (show s ∈ Set.Ioc t₀ 1 from ⟨lt_of_not_ge h1, h2⟩), h1, h2]
            · simp [h1, h2]
        have hsub := hW.localItoIntegral_sub_indist (hcB i)
          (h1_loc.ite_le (isStoppingTime_const ℱ 1)) (h1_loc.ite_le (isStoppingTime_const ℱ t₀))
        have h1 := hW.localItoIntegral_ite_le_indist (hcB i) h1_loc (isStoppingTime_const ℱ 1)
        have h2 := hW.localItoIntegral_ite_le_indist (hcB i) h1_loc (isStoppingTime_const ℱ t₀)
        have hone := hW.localItoIntegral_one_indist (hcB i)
        filter_upwards [hsub, h1, h2, hone] with ω hs e1 e2 eone t
        rw [heq]
        have hs_t := hs t
        dsimp only [Pi.sub_apply] at hs_t
        rw [hs_t, e1 t, e2 t]
        have heq_if : (if i = i then B i (min (max t t₀) 1) ω - B i t₀ ω else 0) =
            B i (min (max t t₀) 1) ω - B i t₀ ω := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
        rw [heq_if]
        by_cases h1t : t ≤ 1
        · rw [stoppedProcess_eq_of_le (τ := fun _ : Ω ↦ ((1 : ℝ≥0) : WithTop ℝ≥0))
              (WithTop.coe_le_coe.mpr h1t)]
          by_cases h0t : t₀ ≤ t
          · rw [stoppedProcess_eq_of_ge (τ := fun _ : Ω ↦ (t₀ : WithTop ℝ≥0))
                (WithTop.coe_le_coe.mpr h0t), WithTop.untopA_eq_untop WithTop.coe_ne_top,
                WithTop.untop_coe, max_eq_left h0t, min_eq_left h1t, eone t, eone t₀]
          · have ht0 : t ≤ t₀ := le_of_not_ge h0t
            rw [stoppedProcess_eq_of_le (τ := fun _ : Ω ↦ (t₀ : WithTop ℝ≥0))
                (WithTop.coe_le_coe.mpr ht0),
              max_eq_right ht0, min_eq_left ht₀, sub_self, sub_self]
        · have h1le : (1 : ℝ≥0) ≤ t := le_of_not_ge h1t
          rw [stoppedProcess_eq_of_ge (τ := fun _ : Ω ↦ ((1 : ℝ≥0) : WithTop ℝ≥0))
              (WithTop.coe_le_coe.mpr h1le),
            stoppedProcess_eq_of_ge (τ := fun _ : Ω ↦ (t₀ : WithTop ℝ≥0))
              (WithTop.coe_le_coe.mpr (ht₀.trans h1le)),
            WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe,
            WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe,
            max_eq_left (ht₀.trans h1le), min_eq_right h1le, eone 1, eone t₀]
      · have heq : (fun (s : ℝ≥0) (_ : Ω) ↦
            (Set.Ioc t₀ 1).indicator (fun _ ↦ prob.σ (s : ℝ) i r) s) = 0 := by
          ext s _; simp [hσ1, Matrix.one_apply_ne hir]
        rw [heq]
        have hif : (fun t ω ↦ if i = r then B r (min (max t t₀) 1) ω - B r t₀ ω else 0) = 0 := by
          ext t ω; simp [hir]
        rw [hif]
        exact (hB.coord_isFilteredPreBrownianReal r).localItoIntegral_zero_indist (hcB r)
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω t
    rw [multiLocalItoIntegral_apply]
    have hsub (r : Fin d) :
        (hB.coord_isFilteredPreBrownianReal r).localItoIntegral
          (fun s _ ↦ (Set.Ioc t₀ 1).indicator (fun _ ↦ prob.σ (s : ℝ) i r) s) t ω =
        if i = r then B r (min (max t t₀) 1) ω - B r t₀ ω else 0 := hω r t
    simp_rw [hsub]
    simp
  refine ⟨ht₀, hcB, hX_pred,
    (ae_all_iff.mpr hcB).mono (fun ω hω ↦ continuous_const.add
      ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp <| continuous_pi fun i ↦
        ((hω i).comp (continuous_id.max continuous_const)).sub continuous_const)),
    hσ_loc, hb_int, ?_⟩
  filter_upwards [ae_all_iff.mpr hIto] with ω hω t ht i
  have h1 := hω i t
  simp only [X, PiLp.add_apply, controlledDrift_zero, hb0, Pi.zero_apply, PiLp.zero_apply]
  rw [h1, max_eq_right le_rfl, sub_self, add_zero, max_eq_left ht.1, min_eq_left ht.2,
    integral_zero, add_zero]

/-- On `MultiWienerSpace (Fin d)` with `prob.b = 0` and `prob.σ = fun _ ↦ 1`, the uncontrolled
shifted Brownian trajectory `X r ω = x + (W_{max r t₀} ω - W_{t₀} ω)` satisfies
`IsControlledDiffusionFrom prob t₀ (isFilteredIndepPreBrownian_multiWiener d) 0 X`
for every `t₀ ≤ 1`. -/
theorem isControlledDiffusionFrom_multiWiener_zero_shift {d : ℕ} {prob : LQOptimalControl d d}
    (hb0 : prob.b = 0) (hσ1 : prob.σ = fun _ ↦ 1) {t₀ : ℝ≥0} (ht₀ : t₀ ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    let X : ℝ≥0 → MultiWienerSpace (Fin d) → EuclideanSpace ℝ (Fin d) := fun r ω ↦
      x + WithLp.toLp 2 (fun i ↦
        multiWienerCoord i (max r t₀) ω - multiWienerCoord i t₀ ω)
    IsControlledDiffusionFrom prob t₀ (isFilteredIndepPreBrownian_multiWiener d) 0 X :=
  isControlledDiffusionFrom_zero_shift (isFilteredIndepPreBrownian_multiWiener d)
    (fun k ω ↦ continuous_multiWienerCoord k ω) hb0 hσ1 ht₀ x

end MultiWienerShift

end PostT0Diffusion

end Papers.arxiv_2608_10777
end

