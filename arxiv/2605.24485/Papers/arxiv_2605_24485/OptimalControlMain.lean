/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qin Li, Sixu Li, Eitan Tadmor, Emmanuel
   Trélat, "Optimal drift optimizer for non-convex optimization", arXiv:2605.24485,
   https://arxiv.org/abs/2605.24485v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24485.Benchmarks
public import Papers.arxiv_2605_24485.OptimalBrownianLaw
public import Papers.arxiv_2605_24485.StochasticVerification

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Optimal Feedback Control Attainment (`Theorem \ref{main_value}`)

Assembles the end-to-end admissibility and exact attainment theorem for `Theorem \ref{main_value}`
of Qin Li, Sixu Li, Eitan Tadmor, and Emmanuel Trélat, *Optimal drift optimizer for non-convex
optimization* (`arXiv:2605.24485`, `LLTT_optimal_optimizer.tex`, lines 298–315): the Girsanov
controlled diffusion `(optProcess, optControl, optBrownian, optWienerMeasure)` is admissible and
attains the infimum `V_λ(t₀, x) = inf_u J^λ_{t₀, x}(u)` over all admissible controlled diffusions,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

Inside `namespace Papers.arxiv_2605_24485`:
* `isAdmissibleControlledDiffusion_optProcess`: admissibility of `(optProcess, optControl)` driven
  by `optBrownian` under `optWienerMeasure`.
* `optAdmissibleControlData`: bundled `AdmissibleControlData` witness realizing the optimal
  feedback control.
* `finiteHorizonCost_optProcess_eq_valueFunClosed`: exact attainment
  `J^λ_{t₀, x}(u^*) = V_λ(t₀, x)`.
* `valueFunClosed_eq_iInf_finiteHorizonCost`: variational value-function identity
  `V_λ(t₀, x) = ⨅ data, J^λ_{t₀, x}(data)`.
* `main_value_nonvacuity_quadObj`: unconditional non-degenerate benchmark instantiation on
  `quadObj 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_24485

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory

section OptimalControlMain

variable {d : ℕ}

private lemma measurable_optimalDrift_trunc_main {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      if q.1 < T then optimalDrift f T β lam q.1 q.2 else 0) := by
  classical
  have hopen : IsOpen (Iio T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    isOpen_Iio.prod isOpen_univ
  refine measurable_of_isOpen fun U hU ↦ ?_
  rw [show (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        if q.1 < T then optimalDrift f T β lam q.1 q.2 else 0) ⁻¹' U =
      ((Iio T ×ˢ univ) ∩ Function.uncurry (optimalDrift f T β lam) ⁻¹' U) ∪
        (if (0 : EuclideanSpace ℝ (Fin d)) ∈ U then (Iio T ×ˢ univ)ᶜ else ∅) by
    ext q; by_cases hq : q.1 < T
    · have hmem : q ∈ Iio T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) := ⟨hq, trivial⟩
      simp [hq, hmem, Function.uncurry]
    · have hmem : q ∉ Iio T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) := fun h ↦ hq h.1
      by_cases h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ U <;> simp [hq, hmem, h0]]
  refine MeasurableSet.union
    ((continuousOn_optimalDrift_uncurry hf hT hβ hlam).isOpen_inter_preimage hopen hU).measurableSet
    (by split_ifs; exacts [hopen.measurableSet.compl, MeasurableSet.empty])

private lemma map_coe_timeMeasure_main (δ : ℝ≥0) :
    (TauCeti.Probability.timeMeasure δ).map ((↑) : ℝ≥0 → ℝ) =
      (volume : Measure ℝ).restrict (Ioc (0 : ℝ) (δ : ℝ)) := by
  ext s hs
  rw [Measure.map_apply NNReal.continuous_coe.measurable hs,
    TauCeti.Probability.timeMeasure_apply δ (NNReal.continuous_coe.measurable hs),
    Measure.restrict_apply hs]
  congr 1; ext x; simp only [mem_image, mem_inter_iff, mem_preimage, mem_Ioc]
  exact ⟨fun ⟨τ, ⟨hτs, h0, hδ⟩, h⟩ ↦ h ▸ ⟨hτs, NNReal.coe_pos.2 h0, NNReal.coe_le_coe.2 hδ⟩,
    fun ⟨hxs, hx0, hxδ⟩ ↦ ⟨⟨x, hx0.le⟩, ⟨hxs, hx0, hxδ⟩, rfl⟩⟩

private lemma integral_timeMeasure_eq_intervalIntegral_main {t₀ T₀ : ℝ≥0} (htT : t₀ ≤ T₀)
    (g : ℝ → ℝ) (hg : AEStronglyMeasurable (fun τ : ℝ≥0 ↦ g ((t₀ : ℝ) + (τ : ℝ)))
      (TauCeti.Probability.timeMeasure (T₀ - t₀))) :
    ∫ τ : ℝ≥0, g ((t₀ : ℝ) + (τ : ℝ)) ∂TauCeti.Probability.timeMeasure (T₀ - t₀) =
      ∫ s in (t₀ : ℝ)..(T₀ : ℝ), g s := by
  let δ : ℝ≥0 := T₀ - t₀; obtain ⟨h, hh_sm, hh_ae⟩ := hg
  have hmeas_g : AEStronglyMeasurable (fun x : ℝ ↦ g ((t₀ : ℝ) + x))
      ((TauCeti.Probability.timeMeasure δ).map ((↑) : ℝ≥0 → ℝ)) := by
    refine ⟨fun x ↦ h x.toNNReal, hh_sm.comp_measurable continuous_real_toNNReal.measurable, ?_⟩
    obtain ⟨t, hsub, ht_meas, ht0⟩ := exists_measurable_superset_of_null (ae_iff.1 hh_ae)
    let s' : Set ℝ := Real.toNNReal ⁻¹' t ∪ (Ici (0 : ℝ))ᶜ
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (t := s') (fun x hx ↦ by
      by_cases h0 : 0 ≤ x
      · exact Or.inl (hsub (by simpa [Real.coe_toNNReal x h0] using hx))
      · exact Or.inr h0) ?_
    rwa [Measure.map_apply NNReal.continuous_coe.measurable
        ((continuous_real_toNNReal.measurable ht_meas).union measurableSet_Ici.compl),
      show ((↑) : ℝ≥0 → ℝ) ⁻¹' s' = t from by ext τ; simp [s']]
  have hint := integral_map NNReal.continuous_coe.measurable.aemeasurable hmeas_g
  rw [map_coe_timeMeasure_main δ] at hint
  rw [← hint, ← intervalIntegral.integral_of_le (NNReal.coe_nonneg δ),
    intervalIntegral.integral_comp_add_left g (t₀ : ℝ), add_zero,
    show (t₀ : ℝ) + (δ : ℝ) = (T₀ : ℝ) by dsimp only [δ]; rw [NNReal.coe_sub htT]; ring]

/-- The Girsanov-tilted optimal trajectory `optProcess` paired with the Markov feedback control
`optControl` is an admissible controlled diffusion driven by `optBrownian` under
`optWienerMeasure`. -/
theorem isAdmissibleControlledDiffusion_optProcess
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {β lam : ℝ} {t₀ T₀ : ℝ≥0} (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (htT : t₀ ≤ T₀) (x : EuclideanSpace ℝ (Fin d)) :
    IsAdmissibleControlledDiffusion (canonWienerFiltration d)
      (optBrownian f β lam t₀ T₀ x) (optWienerMeasure f β lam t₀ T₀ x)
      (isIndepFilteredBrownian_optBrownian hf hT hβ hlam htT x) β t₀ T₀ x
      (optProcess β t₀ x) (optControl f β lam t₀ T₀ x) := by
  have hX_cont_all : ∀ ω : CanonWienerSpace d,
      Continuous (fun r : ℝ≥0 ↦ optProcess β t₀ x ((t₀ : ℝ) + (r : ℝ)) ω) := fun ω ↦ by
    rw [show (fun r : ℝ≥0 ↦ optProcess β t₀ x ((t₀ : ℝ) + (r : ℝ)) ω) =
        fun r ↦ x + √(2 * β) • WithLp.toLp 2 (fun j : Fin d ↦ canonBrownian j r ω) from
      funext fun r ↦ optProcess_add β t₀ x r ω]
    exact continuous_const.add
      ((continuous_const_smul (√(2 * β))).comp
        ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
          (continuous_pi fun j ↦ continuous_canonBrownian j ω)))
  have hX_adapted : StronglyAdapted (canonWienerFiltration d)
      (fun r ω ↦ optProcess β t₀ x ((t₀ : ℝ) + (r : ℝ)) ω) :=
    fun r ↦ (measurable_optProcess_filtration β t₀ x r).stronglyMeasurable
  have hX_pred : IsStronglyPredictable (canonWienerFiltration d)
      (fun r ω ↦ optProcess β t₀ x ((t₀ : ℝ) + (r : ℝ)) ω) :=
    hX_adapted.isStronglyPredictable_of_continuous hX_cont_all
  refine
    { htT := htT
      hu_pred := fun i ↦ by
        let mP := (canonWienerFiltration d).predictable
        have ht_m : Measurable[mP] (fun p : ℝ≥0 × CanonWienerSpace d ↦ (t₀ : ℝ) + (p.1 : ℝ)) :=
          (measurable_const.add NNReal.continuous_coe.measurable).comp
            (canonWienerFiltration d).measurable_fst_predictable
        have hpair : Measurable[mP] (fun p : ℝ≥0 × CanonWienerSpace d ↦
            ((t₀ : ℝ) + (p.1 : ℝ), optProcess β t₀ x ((t₀ : ℝ) + (p.1 : ℝ)) p.2)) := by
          let _ : MeasurableSpace (ℝ≥0 × CanonWienerSpace d) := mP
          exact ht_m.prodMk hX_pred.measurable
        have hm : Measurable[mP] (fun p : ℝ≥0 × CanonWienerSpace d ↦
            optControl f β lam t₀ T₀ x ((t₀ : ℝ) + (p.1 : ℝ)) p.2 i) := by
          rw [show (fun p : ℝ≥0 × CanonWienerSpace d ↦
                optControl f β lam t₀ T₀ x ((t₀ : ℝ) + (p.1 : ℝ)) p.2 i) =
              (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) ∘
                (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
                  if q.1 < (T₀ : ℝ) then optimalDrift f (T₀ : ℝ) β lam q.1 q.2 else 0) ∘
                (fun p : ℝ≥0 × CanonWienerSpace d ↦
                  ((t₀ : ℝ) + (p.1 : ℝ), optProcess β t₀ x ((t₀ : ℝ) + (p.1 : ℝ)) p.2)) from
            funext fun p ↦ by simp only [Function.comp_apply, optControl_apply]]
          exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
            (measurable_optimalDrift_trunc_main hf hT hβ hlam)).comp hpair
        exact hm.stronglyMeasurable
      hu_L2 := fun i ↦ by
        have hm : Measurable (fun p : ℝ≥0 × CanonWienerSpace d ↦
            (optControl f β lam t₀ T₀ x ((t₀ : ℝ) + (p.1 : ℝ)) p.2 i) ^ 2) :=
          (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
            (measurable_optControl_prod hf hT hβ hlam x)).pow_const 2)
        refine (integrable_optControl_norm_sq hf hT hβ hlam htT x).1.mono' hm.aestronglyMeasurable
          (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle := PiLp.norm_apply_le (optControl f β lam t₀ T₀ x ((t₀ : ℝ) + (p.1 : ℝ)) p.2) i
        rw [Real.norm_eq_abs] at hle
        calc (optControl f β lam t₀ T₀ x ((t₀ : ℝ) + (p.1 : ℝ)) p.2 i) ^ 2
            = |optControl f β lam t₀ T₀ x ((t₀ : ℝ) + (p.1 : ℝ)) p.2 i| ^ 2 := (sq_abs _).symm
          _ ≤ ‖optControl f β lam t₀ T₀ x ((t₀ : ℝ) + (p.1 : ℝ)) p.2‖ ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hle 2
      hX_pred := hX_pred
      hX_cont := ae_of_all _ fun ω ↦ by
        rw [show (fun r : ℝ ↦ optProcess β t₀ x ((t₀ : ℝ) + r) ω) =
            fun r ↦ x + √(2 * β) • WithLp.toLp 2
              (fun j : Fin d ↦ canonBrownian j (Real.toNNReal r) ω) from
          funext fun r ↦ by simp [optProcess_apply]]
        exact continuous_const.add
          ((continuous_const_smul (√(2 * β))).comp
            ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
              (continuous_pi fun j ↦ (continuous_canonBrownian j ω).comp continuous_real_toNNReal)))
      hX_sde := ae_of_all _ fun ω r hr i ↦ by
        have hsqrt : 0 < √(2 * β) := Real.sqrt_pos.2 (by positivity)
        have hcongr : (∫ s in Ioc (0 : ℝ≥0) r,
              (if s < T₀ - t₀ then
                optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (s : ℝ))
                  (optProcess β t₀ x ((t₀ : ℝ) + (s : ℝ)) ω) i
              else 0) ∂TauCeti.nnvolume) =
            ∫ s in Ioc (0 : ℝ≥0) r,
              optControl f β lam t₀ T₀ x ((t₀ : ℝ) + (s : ℝ)) ω i ∂TauCeti.nnvolume := by
          refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
          have hlt : s < T₀ - t₀ ↔ (t₀ : ℝ) + (s : ℝ) < (T₀ : ℝ) := by
            rw [← NNReal.coe_lt_coe, NNReal.coe_sub htT]
            exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
          rw [optControl_apply]; split_ifs with h1 h2 h2
          · rfl
          · exact absurd (hlt.1 h1) h2
          · exact absurd (hlt.2 h2) h1
          · simp
        rw [optProcess_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, optBrownian_apply,
          min_eq_left hr, hcongr]
        change x i + √(2 * β) * canonBrownian i r ω = _
        field_simp [hsqrt.ne']
        ring }

/-- Bundled `AdmissibleControlData` witness realizing the optimal Markov feedback control
`optControl` and trajectory `optProcess` on `CanonWienerSpace d`. -/
@[expose] def optAdmissibleControlData
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {β lam : ℝ} {t₀ T₀ : ℝ≥0} (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (htT : t₀ ≤ T₀) (x : EuclideanSpace ℝ (Fin d)) :
    AdmissibleControlData f β t₀ T₀ x where
  Ω := CanonWienerSpace d
  mΩ := inferInstance
  ℱ := canonWienerFiltration d
  B := optBrownian f β lam t₀ T₀ x
  P := optWienerMeasure f β lam t₀ T₀ x
  hB := isIndepFilteredBrownian_optBrownian hf hT hβ hlam htT x
  X := optProcess β t₀ x
  u := optControl f β lam t₀ T₀ x
  admissible := isAdmissibleControlledDiffusion_optProcess hf hT hβ hlam htT x
  hfX := integrable_f_optProcess_optWienerMeasure hf hT hβ hlam htT x

/-- State trajectory projection of `optAdmissibleControlData`. -/
@[simp]
theorem optAdmissibleControlData_X
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {β lam : ℝ} {t₀ T₀ : ℝ≥0} (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (htT : t₀ ≤ T₀) (x : EuclideanSpace ℝ (Fin d)) :
    (optAdmissibleControlData hf hT hβ hlam htT x).X = optProcess β t₀ x := rfl

/-- Control projection of `optAdmissibleControlData`. -/
@[simp]
theorem optAdmissibleControlData_u
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {β lam : ℝ} {t₀ T₀ : ℝ≥0} (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (htT : t₀ ≤ T₀) (x : EuclideanSpace ℝ (Fin d)) :
    (optAdmissibleControlData hf hT hβ hlam htT x).u = optControl f β lam t₀ T₀ x := rfl

/-- Probability measure projection of `optAdmissibleControlData`. -/
@[simp]
theorem optAdmissibleControlData_P
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {β lam : ℝ} {t₀ T₀ : ℝ≥0} (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (htT : t₀ ≤ T₀) (x : EuclideanSpace ℝ (Fin d)) :
    (optAdmissibleControlData hf hT hβ hlam htT x).P = optWienerMeasure f β lam t₀ T₀ x := rfl

/-- Exact value-function attainment by the optimal feedback control (`Theorem \ref{main_value}`).
Under `BasicAssumptions f`, the finite-horizon cost of `(optProcess, optControl)` under
`optWienerMeasure` equals `valueFunClosed f T₀ β lam t₀ x`. -/
theorem finiteHorizonCost_optProcess_eq_valueFunClosed
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {β lam : ℝ} {t₀ T₀ : ℝ≥0} (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (htT : t₀ ≤ T₀) (x : EuclideanSpace ℝ (Fin d)) :
    finiteHorizonCost f (T₀ : ℝ) lam (t₀ : ℝ)
      (optProcess β t₀ x) (optControl f β lam t₀ T₀ x)
      (optWienerMeasure f β lam t₀ T₀ x) =
    valueFunClosed f (T₀ : ℝ) β lam (t₀ : ℝ) x := by
  have hprob := isProbabilityMeasure_optWienerMeasure hf t₀ hT hβ hlam x
  have hge : valueFunClosed f (T₀ : ℝ) β lam (t₀ : ℝ) x ≤
      finiteHorizonCost f (T₀ : ℝ) lam (t₀ : ℝ)
        (optProcess β t₀ x) (optControl f β lam t₀ T₀ x)
        (optWienerMeasure f β lam t₀ T₀ x) :=
    valueFunClosed_le_finiteHorizonCost hf hT hβ hlam x
      (isIndepFilteredBrownian_optBrownian hf hT hβ hlam htT x)
      (isAdmissibleControlledDiffusion_optProcess hf hT hβ hlam htT x)
      (integrable_f_optProcess_optWienerMeasure hf hT hβ hlam htT x)
  refine le_antisymm ?_ hge
  rcases htT.eq_or_lt with rfl | hlt
  · rw [finiteHorizonCost_def, valueFunClosed_T]
    have hconst : (fun ω : CanonWienerSpace d ↦ f (optProcess β t₀ x (t₀ : ℝ) ω) +
          (lam / (2 * (t₀ : ℝ))) * ∫ s in (t₀ : ℝ)..(t₀ : ℝ),
            ‖optControl f β lam t₀ t₀ x s ω‖ ^ 2) = fun _ ↦ f x := funext fun ω ↦ by
      have hz : WithLp.toLp 2 (fun _ : Fin d ↦ (0 : ℝ)) = 0 := by ext i; simp
      simp [optProcess_apply, hz]
    rw [hconst, integral_const, probReal_univ, one_smul]
  · set Q := optWienerMeasure f β lam t₀ T₀ x
    set μδ := TauCeti.Probability.timeMeasure (T₀ - t₀)
    obtain ⟨hH_int, hH_le⟩ := integrable_optControl_norm_sq hf hT hβ hlam htT x
    have henergy_le := hH_le hlt
    have hslice_eq : ∀ ω : CanonWienerSpace d,
        (∫ r : ℝ≥0, ‖optControl f β lam t₀ T₀ x ((t₀ : ℝ) + (r : ℝ)) ω‖ ^ 2 ∂μδ) =
          ∫ s in (t₀ : ℝ)..(T₀ : ℝ), ‖optControl f β lam t₀ T₀ x s ω‖ ^ 2 := fun ω ↦ by
      have hm : Measurable (fun r : ℝ≥0 ↦
          ‖optControl f β lam t₀ T₀ x ((t₀ : ℝ) + (r : ℝ)) ω‖ ^ 2) :=
        (((measurable_optControl_prod hf hT hβ hlam x).comp
          (measurable_id.prodMk measurable_const)).norm).pow_const 2
      exact integral_timeMeasure_eq_intervalIntegral_main htT
        (fun s ↦ ‖optControl f β lam t₀ T₀ x s ω‖ ^ 2) hm.aestronglyMeasurable
    have hrun_int : Integrable (fun ω : CanonWienerSpace d ↦
        ∫ s in (t₀ : ℝ)..(T₀ : ℝ), ‖optControl f β lam t₀ T₀ x s ω‖ ^ 2) Q := by
      rw [show (fun ω : CanonWienerSpace d ↦
            ∫ s in (t₀ : ℝ)..(T₀ : ℝ), ‖optControl f β lam t₀ T₀ x s ω‖ ^ 2) =
          fun ω ↦ ∫ r : ℝ≥0, ‖optControl f β lam t₀ T₀ x ((t₀ : ℝ) + (r : ℝ)) ω‖ ^ 2 ∂μδ from
        funext fun ω ↦ (hslice_eq ω).symm]
      exact hH_int.integral_prod_right
    have hrun_eq : (∫ ω : CanonWienerSpace d,
          (∫ s in (t₀ : ℝ)..(T₀ : ℝ), ‖optControl f β lam t₀ T₀ x s ω‖ ^ 2) ∂Q) =
        ∫ p : ℝ≥0 × CanonWienerSpace d,
          ‖optControl f β lam t₀ T₀ x ((t₀ : ℝ) + (p.1 : ℝ)) p.2‖ ^ 2 ∂(μδ.prod Q) := by
      simp_rw [← hslice_eq]
      exact (integral_prod_symm _ hH_int).symm
    have hfX_int := integrable_f_optProcess_optWienerMeasure hf hT hβ hlam htT x
    rw [finiteHorizonCost_def,
      integral_add hfX_int (hrun_int.const_mul (lam / (2 * (T₀ : ℝ)))),
      integral_const_mul, hrun_eq]
    have hlog := integral_log_optRadonNikodym hf hT hβ hlam hlt x
    have hcoef_nn : 0 ≤ lam / (2 * (T₀ : ℝ)) := by positivity
    calc (∫ ω, f (optProcess β t₀ x (T₀ : ℝ) ω) ∂Q) +
            (lam / (2 * (T₀ : ℝ))) *
              ∫ p : ℝ≥0 × CanonWienerSpace d,
                ‖optControl f β lam t₀ T₀ x ((t₀ : ℝ) + (p.1 : ℝ)) p.2‖ ^ 2 ∂(μδ.prod Q)
        ≤ (∫ ω, f (optProcess β t₀ x (T₀ : ℝ) ω) ∂Q) +
            (lam / (2 * (T₀ : ℝ))) *
              (4 * β * ∫ ω, Real.log (optRadonNikodym f β lam t₀ T₀ x ω) ∂Q) := by
          gcongr
      _ = valueFun f (T₀ : ℝ) β lam (t₀ : ℝ) x := by
          rw [hlog, invTemp_def]
          field_simp [hT.ne', hβ.ne', hlam.ne']
          ring
      _ = valueFunClosed f (T₀ : ℝ) β lam (t₀ : ℝ) x :=
          (valueFunClosed_eq_of_lt f (NNReal.coe_lt_coe.2 hlt) x).symm

/-- **Variational value-function identity (`Theorem \ref{main_value}`).**
Under `BasicAssumptions f`, `V_λ(t₀, x)` equals the infimum of the finite-horizon control cost
`J^λ_{t₀, x}(u)` over all admissible controlled diffusions `data : AdmissibleControlData`. -/
theorem valueFunClosed_eq_iInf_finiteHorizonCost
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {β lam : ℝ} {t₀ T₀ : ℝ≥0} (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (htT : t₀ ≤ T₀) (x : EuclideanSpace ℝ (Fin d)) :
    valueFunClosed f (T₀ : ℝ) β lam (t₀ : ℝ) x =
      ⨅ data : AdmissibleControlData f β t₀ T₀ x,
        let := data.mΩ
        finiteHorizonCost f (T₀ : ℝ) lam (t₀ : ℝ) data.X data.u data.P := by
  let optData : AdmissibleControlData f β t₀ T₀ x :=
    optAdmissibleControlData hf hT hβ hlam htT x
  have _ : Nonempty (AdmissibleControlData f β t₀ T₀ x) := ⟨optData⟩
  refine le_antisymm ?_ ?_
  · exact le_ciInf fun data ↦ valueFunClosed_le_finiteHorizonCost_data hf hT hβ hlam x data
  · refine (ciInf_le (bddBelow_finiteHorizonCost_range hf hT hβ hlam x) optData).trans_eq ?_
    exact finiteHorizonCost_optProcess_eq_valueFunClosed hf hT hβ hlam htT x

/-- Unconditional non-degenerate benchmark instantiation of `Theorem \ref{main_value}` on the
1-dimensional quadratic objective `quadObj 1` with `T₀ = 1`, `β = 1`, `lam = 1`, `t₀ = 0`,
`x = 0`, witnessing nonemptiness of `AdmissibleControlData` and exact attainment of the infimum. -/
theorem main_value_nonvacuity_quadObj :
    BasicAssumptions (quadObj 1) ∧
      Nonempty (AdmissibleControlData (quadObj 1) 1 0 1 0) ∧
      finiteHorizonCost (quadObj 1) ((1 : ℝ≥0) : ℝ) 1 ((0 : ℝ≥0) : ℝ)
        (optProcess 1 0 0) (optControl (quadObj 1) 1 1 0 1 0)
        (optWienerMeasure (quadObj 1) 1 1 0 1 0) =
      valueFunClosed (quadObj 1) ((1 : ℝ≥0) : ℝ) 1 1 ((0 : ℝ≥0) : ℝ) 0 ∧
      valueFunClosed (quadObj 1) ((1 : ℝ≥0) : ℝ) 1 1 ((0 : ℝ≥0) : ℝ) 0 =
        ⨅ data : AdmissibleControlData (quadObj 1) 1 0 1 0,
          let := data.mΩ
          finiteHorizonCost (quadObj 1) ((1 : ℝ≥0) : ℝ) 1 ((0 : ℝ≥0) : ℝ) data.X data.u data.P :=
  ⟨basicAssumptions_quadObj 1,
    ⟨optAdmissibleControlData (basicAssumptions_quadObj 1)
      (t₀ := (0 : ℝ≥0)) (T₀ := (1 : ℝ≥0)) zero_lt_one zero_lt_one zero_lt_one zero_le_one 0⟩,
    finiteHorizonCost_optProcess_eq_valueFunClosed (basicAssumptions_quadObj 1)
      (t₀ := (0 : ℝ≥0)) (T₀ := (1 : ℝ≥0)) zero_lt_one zero_lt_one zero_lt_one zero_le_one 0,
    valueFunClosed_eq_iInf_finiteHorizonCost (basicAssumptions_quadObj 1)
      (t₀ := (0 : ℝ≥0)) (T₀ := (1 : ℝ≥0)) zero_lt_one zero_lt_one zero_lt_one zero_le_one 0⟩

end OptimalControlMain

end Papers.arxiv_2605_24485

end
