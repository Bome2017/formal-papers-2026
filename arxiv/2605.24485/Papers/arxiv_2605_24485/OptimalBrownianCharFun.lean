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

public import Papers.arxiv_2605_24485.OptimalBrownianOneStep
public import Papers.arxiv_2605_24485.OptimalEnergy

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration

/-!
# Characteristic-Function Telescoping for `optBrownian` under `optWienerMeasure`

Establishes basic path and measurability properties of `optBrownian f β lam t₀ T₀ x`, independent
increment conditioning on `CanonWienerSpace d`, and the discrete-grid characteristic-function
telescoping identity on `[0, T₀ - t₀)` via `exists_oneStep_charFun_bound`, under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

Inside `namespace Papers.arxiv_2605_24485`:
* `optBrownian_zero`: initial condition `B̃^i_0 = 0`.
* `measurable_optProcess_filtration`: adapted measurability of `optProcess` at elapsed time `r`.
* `adapted_optBrownian`: adaptedness of each coordinate `B̃^i` to `canonWienerFiltration d`.
* `ae_continuous_optBrownian`: `Q^*`-a.s. sample-path continuity of each coordinate `B̃^i`.
* `measurable_indicator_cexp_optBrownian`: `ℱ_t`-measurability of indicator-weighted increment
  characteristic integrands.
* `integral_comp_indep_canonBrownian`: Gaussian conditioning formula for independent Brownian
  increments on `CanonWienerSpace d`.
* `integral_indicator_cexp_optBrownian_sub_of_lt_delta`: exact conditional characteristic function
  of `optBrownian` increments for `0 ≤ s < t < T₀ - t₀`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_24485

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory RealInnerProductSpace

/-! ### 0. Small Continuity, Limit, and Filtration-Measurability Helpers -/

section Helpers

private lemma continuous_sum_finset {X ι R : Type*} [TopologicalSpace X] [TopologicalSpace R]
    [AddCommMonoid R] [ContinuousAdd R] (s : Finset ι) {f : ι → X → R}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset {α ι R : Type*} {l : Filter α} [TopologicalSpace R]
    [AddCommMonoid R] [ContinuousAdd R] (s : Finset ι) {f : ι → α → R} {b : ι → R}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma meas_prodMk {Ω α β : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace β] {f : Ω → α} {g : Ω → β}
    (hf : Measurable[m] f) (hg : Measurable[m] g) : Measurable[m] (fun ω ↦ (f ω, g ω)) := by
  let _ : MeasurableSpace Ω := m; exact hf.prodMk hg

private lemma meas_sub_real {Ω : Type*} {m : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : Measurable[m] f) (hg : Measurable[m] g) : Measurable[m] (fun ω ↦ f ω - g ω) :=
  continuous_sub.measurable.comp (meas_prodMk hf hg)

private lemma meas_mul_complex {Ω : Type*} {m : MeasurableSpace Ω} {f g : Ω → ℂ}
    (hf : Measurable[m] f) (hg : Measurable[m] g) : Measurable[m] (fun ω ↦ f ω * g ω) :=
  continuous_mul.measurable.comp (meas_prodMk hf hg)

private lemma meas_sum_real {Ω ι : Type*} {m : MeasurableSpace Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable[m] (f i)) :
    Measurable[m] (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact @measurable_const ℝ Ω _ m 0
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact continuous_add.measurable.comp (meas_prodMk (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma meas_sum_complex {Ω ι : Type*} {m : MeasurableSpace Ω} (s : Finset ι)
    {f : ι → Ω → ℂ} (hf : ∀ i ∈ s, Measurable[m] (f i)) :
    Measurable[m] (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact @measurable_const ℂ Ω _ m 0
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact continuous_add.measurable.comp (meas_prodMk (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma meas_prod_complex {Ω ι : Type*} {m : MeasurableSpace Ω} (s : Finset ι)
    {f : ι → Ω → ℂ} (hf : ∀ i ∈ s, Measurable[m] (f i)) :
    Measurable[m] (fun ω ↦ ∏ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact @measurable_const ℂ Ω _ m 1
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact meas_mul_complex (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma meas_indicator_one_complex {Ω : Type*} {m : MeasurableSpace Ω}
    {A : Set Ω} (hA : MeasurableSet[m] A) :
    Measurable[m] (A.indicator (fun _ : Ω ↦ (1 : ℂ))) :=
  (@measurable_const ℂ Ω _ m 1).indicator hA

private lemma norm_indicator_one_le {Ω : Type*} (A : Set Ω) (ω : Ω) :
    ‖A.indicator (fun _ ↦ (1 : ℂ)) ω‖ ≤ 1 := by
  by_cases hω : ω ∈ A <;> simp [hω]

private lemma norm_indicator_mul_cexp_I_le {Ω : Type*} (A : Set Ω) {ι : Type*} (s : Finset ι)
    (ξ g : ι → ℝ) (ω : Ω) :
    ‖A.indicator (fun _ ↦ (1 : ℂ)) ω *
      Complex.exp (Complex.I * ∑ j ∈ s, (ξ j : ℂ) * (g j : ℂ))‖ ≤ 1 := by
  have hsum : Complex.I * ∑ j ∈ s, (ξ j : ℂ) * (g j : ℂ) =
      ((∑ j ∈ s, ξ j * g j : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [norm_mul, hsum, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact norm_indicator_one_le A ω

end Helpers

/-! ### 1. Initial Condition, Adaptedness, and Sample-Path Continuity of `optBrownian` -/

section BasicProperties

variable {d : ℕ}

/-- Every coordinate of `optBrownian` starts at `0` at elapsed time `0`. -/
theorem optBrownian_zero (f : EuclideanSpace ℝ (Fin d) → ℝ) (β lam : ℝ) (t₀ T₀ : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (ω : CanonWienerSpace d) :
    optBrownian f β lam t₀ T₀ x i 0 ω = 0 := by
  simp [optBrownian_apply]

/-- At elapsed time `r`, `optProcess β t₀ x (t₀ + r)` is `canonWienerFiltration d r`-measurable.
-/
theorem measurable_optProcess_filtration (β : ℝ) (t₀ : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ≥0) :
    Measurable[canonWienerFiltration d r] (optProcess β t₀ x ((t₀ : ℝ) + (r : ℝ))) := by
  have hB : Measurable[canonWienerFiltration d r]
      (fun ω : CanonWienerSpace d ↦ fun j : Fin d ↦ canonBrownian j r ω) :=
    (@measurable_pi_iff _ _ _ (canonWienerFiltration d r) _ _).mpr fun j ↦
      ((isIndepFilteredBrownian_canonBrownian d).coord j).adapted r
  have haff : Continuous (fun w : Fin d → ℝ ↦ x + √(2 * β) • WithLp.toLp 2 w) :=
    continuous_const.add ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).const_smul (√(2 * β)))
  rw [show optProcess β t₀ x ((t₀ : ℝ) + (r : ℝ)) =
      (fun w : Fin d → ℝ ↦ x + √(2 * β) • WithLp.toLp 2 w) ∘
        (fun ω : CanonWienerSpace d ↦ fun j : Fin d ↦ canonBrownian j r ω) from
    funext (optProcess_add β t₀ x r)]
  exact haff.measurable.comp hB

private lemma measurable_floor_mul_nnreal (n : ℕ) :
    Measurable (fun s : ℝ≥0 ↦ ⌊((n + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊) := by
  refine measurable_to_countable' fun k ↦ ?_
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hpre : (fun s : ℝ≥0 ↦ ⌊((n + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊) ⁻¹' {k} =
      (fun s : ℝ≥0 ↦ ((n + 1 : ℕ) : ℝ) * (s : ℝ)) ⁻¹' Ico (k : ℝ) ((k : ℝ) + 1) := by
    ext s; simp only [mem_preimage, mem_singleton_iff, mem_Ico]
    exact ⟨fun h ↦ ⟨h ▸ Nat.floor_le (mul_nonneg hn.le s.coe_nonneg), h ▸ Nat.lt_floor_add_one _⟩,
      fun ⟨h1, h2⟩ ↦ (Nat.floor_eq_iff (mul_nonneg hn.le s.coe_nonneg)).2 ⟨h1, h2⟩⟩
  rw [hpre]; exact (measurable_const.mul NNReal.continuous_coe.measurable) measurableSet_Ico

private lemma tendsto_floor_div_nnreal (s : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ (⌊((n + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0))
      atTop (𝓝 s) := by
  rw [← NNReal.tendsto_coe]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun n : ℕ ↦ (s : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (s : ℝ)) by
      simpa using (tendsto_const_nhds (x := (s : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ ?_)
  · have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
    calc (s : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)
        = (((n + 1 : ℕ) : ℝ) * (s : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) := by field_simp [hn.ne']
      _ ≤ (⌊((n + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          gcongr; linarith [Nat.lt_floor_add_one (((n + 1 : ℕ) : ℝ) * (s : ℝ))]
  · have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
    exact (div_le_iff₀ hn).2 (by linarith [Nat.floor_le (mul_nonneg hn.le s.coe_nonneg)])

private lemma stronglyMeasurable_uncurry_of_continuous {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous (fun s ↦ X s ω))
    (hmeas : ∀ s, Measurable[mΩ] (X s)) :
    StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ X p.1 p.2) := by
  let φ : ℕ → ℝ≥0 → ℝ≥0 := fun n s ↦
    (⌊((n + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)
  have hmeas_n : ∀ n : ℕ, StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ X (φ n p.1) p.2) := fun n ↦ by
    refine Measurable.stronglyMeasurable ?_
    let g : ℕ × Ω → ℝ := fun q ↦ X ((q.1 : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) q.2
    have hg : Measurable g := fun U hU ↦ by
      rw [show g ⁻¹' U =
          ⋃ k : ℕ, ({k} : Set ℕ) ×ˢ {ω | X ((k : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) ω ∈ U} by
        ext ⟨k, ω⟩; simp [g]]
      exact MeasurableSet.iUnion fun k ↦ (measurableSet_singleton k).prod (hmeas _ hU)
    exact hg.comp (((measurable_floor_mul_nnreal n).comp measurable_fst).prodMk measurable_snd)
  refine stronglyMeasurable_of_tendsto atTop hmeas_n (tendsto_pi_nhds.2 fun p ↦ ?_)
  exact ((hcont p.2).tendsto p.1).comp (tendsto_floor_div_nnreal p.1)

private lemma stronglyMeasurable_canonBrownian_min (j : Fin d) (r : ℝ≥0) :
    @StronglyMeasurable (ℝ≥0 × CanonWienerSpace d) ℝ _
      (MeasurableSpace.prod inferInstance (canonWienerFiltration d r))
      (fun p ↦ canonBrownian j (min p.1 r) p.2) :=
  @stronglyMeasurable_uncurry_of_continuous (CanonWienerSpace d) (canonWienerFiltration d r)
    (fun s ω ↦ canonBrownian j (min s r) ω)
    (fun ω ↦ (continuous_canonBrownian j ω).comp (continuous_id.min continuous_const))
    (fun s ↦ (((isIndepFilteredBrownian_canonBrownian d).coord j).adapted (min s r)).mono
      ((canonWienerFiltration d).mono (min_le_right _ _)) le_rfl)

private lemma measurable_optimalDrift_trunc {f : EuclideanSpace ℝ (Fin d) → ℝ}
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

/-- Each coordinate of `optBrownian` is adapted to `canonWienerFiltration d`. -/
theorem adapted_optBrownian {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {β lam : ℝ} {t₀ T₀ : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam) (htT : t₀ ≤ T₀)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    Adapted (canonWienerFiltration d) (optBrownian f β lam t₀ T₀ x i) := by
  intro r
  let mProd : MeasurableSpace (ℝ≥0 × CanonWienerSpace d) :=
    MeasurableSpace.prod inferInstance (canonWienerFiltration d r)
  set δ : ℝ≥0 := T₀ - t₀
  set a : ℝ≥0 := min r δ
  have hX_stop : @Measurable (ℝ≥0 × CanonWienerSpace d) (EuclideanSpace ℝ (Fin d)) mProd _
      (fun p ↦ optProcess β t₀ x ((t₀ : ℝ) + ((min p.1 r : ℝ≥0) : ℝ)) p.2) := by
    have hB_stop : @Measurable (ℝ≥0 × CanonWienerSpace d) (Fin d → ℝ) mProd _
        (fun p j ↦ canonBrownian j (min p.1 r) p.2) :=
      (@measurable_pi_iff _ _ _ mProd _ _).mpr fun j ↦
        (stronglyMeasurable_canonBrownian_min j r).measurable
    rw [show (fun p : ℝ≥0 × CanonWienerSpace d ↦
          optProcess β t₀ x ((t₀ : ℝ) + ((min p.1 r : ℝ≥0) : ℝ)) p.2) =
        (fun w : Fin d → ℝ ↦ x + √(2 * β) • WithLp.toLp 2 w) ∘
          (fun p : ℝ≥0 × CanonWienerSpace d ↦ fun j : Fin d ↦ canonBrownian j (min p.1 r) p.2) from
      funext fun p ↦ optProcess_add β t₀ x (min p.1 r) p.2]
    exact (continuous_const.add
      ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).const_smul (√(2 * β)))).measurable.comp hB_stop
  let H : ℝ≥0 → CanonWienerSpace d → ℝ := fun s ω ↦
    if (t₀ : ℝ) + (s : ℝ) < (T₀ : ℝ) then
      optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (s : ℝ))
        (optProcess β t₀ x ((t₀ : ℝ) + ((min s r : ℝ≥0) : ℝ)) ω) i else 0
  have hH_sm : @StronglyMeasurable (ℝ≥0 × CanonWienerSpace d) ℝ _ mProd (Function.uncurry H) := by
    have hpair : @Measurable (ℝ≥0 × CanonWienerSpace d) (ℝ × EuclideanSpace ℝ (Fin d)) mProd _
        (fun p ↦ ((t₀ : ℝ) + (p.1 : ℝ),
          optProcess β t₀ x ((t₀ : ℝ) + ((min p.1 r : ℝ≥0) : ℝ)) p.2)) :=
      meas_prodMk ((measurable_const.add NNReal.continuous_coe.measurable).comp
        (@measurable_fst ℝ≥0 (CanonWienerSpace d) inferInstance (canonWienerFiltration d r)))
        hX_stop
    have hEq : Function.uncurry H = fun p ↦
        (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          if q.1 < (T₀ : ℝ) then optimalDrift f (T₀ : ℝ) β lam q.1 q.2 else 0)
        ((t₀ : ℝ) + (p.1 : ℝ), optProcess β t₀ x ((t₀ : ℝ) + ((min p.1 r : ℝ≥0) : ℝ)) p.2) i := by
      ext ⟨s, ω⟩; dsimp only [Function.uncurry, H]; split_ifs <;> simp
    exact Measurable.stronglyMeasurable (mα := mProd) (by
      rw [hEq]
      exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
        (measurable_optimalDrift_trunc hf hT hβ hlam)).comp hpair)
  have _ : IsFiniteMeasure (TauCeti.nnvolume.restrict (Ioc (0 : ℝ≥0) a)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hint_m : Measurable[canonWienerFiltration d r] (fun ω : CanonWienerSpace d ↦
      ∫ s in Ioc (0 : ℝ≥0) a, H s ω ∂TauCeti.nnvolume) :=
    (@StronglyMeasurable.integral_prod_left ℝ≥0 (CanonWienerSpace d) ℝ _
      (canonWienerFiltration d r) (TauCeti.nnvolume.restrict (Ioc 0 a)) _ _ _ H hH_sm).measurable
  have hEq : optBrownian f β lam t₀ T₀ x i r =
      (fun q : ℝ × ℝ ↦ q.1 - (1 / √(2 * β)) * q.2) ∘
        (fun ω ↦ (canonBrownian i r ω, ∫ s in Ioc (0 : ℝ≥0) a, H s ω ∂TauCeti.nnvolume)) := by
    funext ω; rw [optBrownian_apply]
    have hcongr : (∫ s in Ioc (0 : ℝ≥0) a, (if s < δ then
          optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (s : ℝ))
            (optProcess β t₀ x ((t₀ : ℝ) + (s : ℝ)) ω) i else 0) ∂TauCeti.nnvolume) =
        ∫ s in Ioc (0 : ℝ≥0) a, H s ω ∂TauCeti.nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        have hsr : min s r = s := min_eq_left (hs.2.trans (min_le_left r δ))
        have hlt : s < δ ↔ (t₀ : ℝ) + (s : ℝ) < (T₀ : ℝ) := by
          rw [← NNReal.coe_lt_coe, NNReal.coe_sub htT]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
        dsimp only [H]; simp [hsr, hlt]
    rw [hcongr]; rfl
  rw [hEq]
  exact (continuous_fst.sub (continuous_const.mul continuous_snd)).measurable.comp
    (meas_prodMk (((isIndepFilteredBrownian_canonBrownian d).coord i).adapted r) hint_m)

private lemma continuous_setIntegral_Ioc_min {δ : ℝ≥0} {g : ℝ≥0 → ℝ}
    (hg : IntegrableOn g (Ioc (0 : ℝ≥0) δ) TauCeti.nnvolume) :
    Continuous (fun r : ℝ≥0 ↦ ∫ s in Ioc (0 : ℝ≥0) (min r δ), g s ∂TauCeti.nnvolume) := by
  rw [continuous_iff_continuousAt]; intro r
  set μ := TauCeti.nnvolume.restrict (Ioc (0 : ℝ≥0) δ)
  have hrew : ∀ r' : ℝ≥0, ∫ s in Ioc (0 : ℝ≥0) (min r' δ), g s ∂TauCeti.nnvolume =
      ∫ s, (Ioc (0 : ℝ≥0) (min r' δ)).indicator g s ∂μ := fun r' ↦ by
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Ioc_inter_Ioc, max_self, min_eq_left (min_le_right r' δ)]
  simp_rw [hrew]
  refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖g s‖)
    (Filter.Eventually.of_forall fun r' ↦ hg.aestronglyMeasurable.indicator measurableSet_Ioc)
    (Filter.Eventually.of_forall fun r' ↦ ae_of_all _ fun s ↦ by
      by_cases hs : s ∈ Ioc (0 : ℝ≥0) (min r' δ) <;> simp [hs])
    hg.norm ?_
  have hnull : μ ({min r δ} : Set ℝ≥0) = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton _)
  filter_upwards [ae_iff.2 (by simp [hnull] : μ {s | ¬s ≠ min r δ} = 0)] with s hs
  have hmin_tend : Tendsto (fun r' : ℝ≥0 ↦ min r' δ) (𝓝 r) (𝓝 (min r δ)) :=
    (continuous_id.min continuous_const).continuousAt
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · refine tendsto_const_nhds.congr'
      ((hmin_tend.eventually (Ioi_mem_nhds hlt)).mono fun r' hr' ↦ ?_)
    dsimp only; by_cases h0 : 0 < s
    · have hm1 : s ∈ Ioc (0 : ℝ≥0) (min r δ) := ⟨h0, hlt.le⟩
      have hm2 : s ∈ Ioc (0 : ℝ≥0) (min r' δ) := ⟨h0, hr'.le⟩
      rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
    · have hm1 : s ∉ Ioc (0 : ℝ≥0) (min r δ) := fun h ↦ h0 h.1
      have hm2 : s ∉ Ioc (0 : ℝ≥0) (min r' δ) := fun h ↦ h0 h.1
      rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
  · refine tendsto_const_nhds.congr'
      ((hmin_tend.eventually (Iio_mem_nhds hgt)).mono fun r' hr' ↦ ?_)
    dsimp only
    have hm1 : s ∉ Ioc (0 : ℝ≥0) (min r δ) := fun h ↦ not_lt.2 h.2 hgt
    have hm2 : s ∉ Ioc (0 : ℝ≥0) (min r' δ) := fun h ↦ not_lt.2 h.2 hr'
    rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]

/-- Every coordinate of `optBrownian` has `optWienerMeasure`-a.s. continuous sample paths. -/
theorem ae_continuous_optBrownian {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {β lam : ℝ} {t₀ T₀ : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam) (htT : t₀ ≤ T₀)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ∀ᵐ ω ∂(optWienerMeasure f β lam t₀ T₀ x),
      Continuous (fun r : ℝ≥0 ↦ optBrownian f β lam t₀ T₀ x i r ω) := by
  have _ := isProbabilityMeasure_optWienerMeasure hf t₀ hT hβ hlam x
  set δ : ℝ≥0 := T₀ - t₀
  filter_upwards [(integrable_optControl_norm_sq hf hT hβ hlam htT x).1.prod_left_ae] with ω hω
  rw [show TauCeti.Probability.timeMeasure δ = TauCeti.nnvolume.restrict (Ioc (0 : ℝ≥0) δ) by
    rw [TauCeti.Probability.timeMeasure_def, TauCeti.nnvolume_def]] at hω
  have hval : ∀ s : ℝ≥0,
      (if s < δ then optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (s : ℝ))
        (optProcess β t₀ x ((t₀ : ℝ) + (s : ℝ)) ω) i else 0) =
      optControl f β lam t₀ T₀ x ((t₀ : ℝ) + (s : ℝ)) ω i := fun s ↦ by
    have hlt : s < δ ↔ (t₀ : ℝ) + (s : ℝ) < (T₀ : ℝ) := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_sub htT]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [optControl_apply]; split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hlt.1 h1) h2
    · exact absurd (hlt.2 h2) h1
    · simp
  have hint_g : IntegrableOn (fun s : ℝ≥0 ↦ if s < δ then
      optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (s : ℝ))
        (optProcess β t₀ x ((t₀ : ℝ) + (s : ℝ)) ω) i else 0)
      (Ioc (0 : ℝ≥0) δ) TauCeti.nnvolume := by
    have hdom :=
      (integrableOn_const (C := (1 : ℝ))
        (by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top)).add hω
    have hm : Measurable (fun s : ℝ≥0 ↦ optControl f β lam t₀ T₀ x ((t₀ : ℝ) + (s : ℝ)) ω i) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
        (measurable_optControl_prod hf hT hβ hlam x)).comp (measurable_id.prodMk measurable_const)
    refine hdom.mono' (by rw [show _ = _ from funext hval]; exact hm.aestronglyMeasurable)
      (ae_of_all _ fun s ↦ by
        rw [hval s]; dsimp only [Pi.add_apply]
        have hc := PiLp.norm_apply_le (optControl f β lam t₀ T₀ x ((t₀ : ℝ) + (s : ℝ)) ω) i
        nlinarith [sq_nonneg (‖optControl f β lam t₀ T₀ x ((t₀ : ℝ) + (s : ℝ)) ω‖ - 1)])
  rw [show (fun r : ℝ≥0 ↦ optBrownian f β lam t₀ T₀ x i r ω) = fun r ↦
      canonBrownian i r ω - (1 / √(2 * β)) * ∫ s in Ioc (0 : ℝ≥0) (min r δ),
        (if s < δ then optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (s : ℝ))
          (optProcess β t₀ x ((t₀ : ℝ) + (s : ℝ)) ω) i else 0) ∂TauCeti.nnvolume from
    funext fun r ↦ optBrownian_apply _ _ _ _ _ _ _ _ _]
  exact (continuous_canonBrownian i ω).sub
    (continuous_const.mul (continuous_setIntegral_Ioc_min hint_g))

/-- For `A ∈ ℱ_s` and `s ≤ t`, the indicator-weighted complex exponential of the increment
`optBrownian t - optBrownian s` is `canonWienerFiltration d t`-measurable. -/
theorem measurable_indicator_cexp_optBrownian {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {β lam : ℝ} {t₀ T₀ s t : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam) (htT : t₀ ≤ T₀) (hst : s ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) {A : Set (CanonWienerSpace d)}
    (hA : MeasurableSet[canonWienerFiltration d s] A) (ξ : Fin d → ℝ) :
    Measurable[canonWienerFiltration d t] (fun ω ↦ A.indicator (fun _ ↦ (1 : ℂ)) ω *
      Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) *
        ((optBrownian f β lam t₀ T₀ x j t ω - optBrownian f β lam t₀ T₀ x j s ω : ℝ) : ℂ))) :=
  meas_mul_complex ((meas_indicator_one_complex hA).mono
      ((canonWienerFiltration d).mono hst) le_rfl)
    ((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
      (meas_sum_complex _ fun j _ ↦
        (continuous_const.mul Complex.continuous_ofReal).measurable.comp
          (meas_sub_real (adapted_optBrownian hf hT hβ hlam htT x j t)
            ((adapted_optBrownian hf hT hβ hlam htT x j s).mono
              ((canonWienerFiltration d).mono hst) le_rfl))))

end BasicProperties

/-! ### 2. Independent-Increment Conditioning and Filtering `Q*` to `ℱ t` -/

section Conditioning

variable {d : ℕ}

private lemma map_canonBrownian_sub_eq_gaussianPi {s t : ℝ≥0} (hst : s ≤ t) :
    (canonWienerMeasure d).map
        (fun ω : CanonWienerSpace d ↦ fun j : Fin d ↦ canonBrownian j t ω - canonBrownian j s ω) =
      Measure.pi fun _ : Fin d ↦ gaussianReal 0 (t - s) := by
  have _ := isProbabilityMeasure_canonWienerMeasure d
  have hind := (iIndepFun_iff_map_fun_eq_pi_map (fun j : Fin d ↦
    ((measurable_canonBrownian j t).sub (measurable_canonBrownian j s)).aemeasurable)).mp
    ((isIndepFilteredBrownian_canonBrownian d).iIndep_sub hst)
  change (canonWienerMeasure d).map (fun ω j ↦ (canonBrownian j t - canonBrownian j s) ω) = _
  rw [hind]; congr 1; funext j
  exact (((isIndepFilteredBrownian_canonBrownian d).coord j).hasLaw_sub_of_le hst).map_eq

/-- Conditioning formula for an `ℱ_s`-measurable random variable `Y` paired with the independent
canonical Brownian increment `B_t - B_s` under `canonWienerMeasure d`. -/
theorem integral_comp_indep_canonBrownian {α : Type*} [MeasurableSpace α]
    {s t : ℝ≥0} (hst : s ≤ t) {Y : CanonWienerSpace d → α}
    (hY : Measurable[canonWienerFiltration d s] Y)
    {Φ : α → (Fin d → ℝ) → ℂ} (hΦ_sm : StronglyMeasurable (Function.uncurry Φ))
    (hInt : Integrable
      (fun ω : CanonWienerSpace d ↦
        Φ (Y ω) (fun j : Fin d ↦ canonBrownian j t ω - canonBrownian j s ω))
      (canonWienerMeasure d)) :
    ∫ ω, Φ (Y ω) (fun j : Fin d ↦ canonBrownian j t ω - canonBrownian j s ω)
        ∂(canonWienerMeasure d) =
      ∫ ω, (∫ w : Fin d → ℝ, Φ (Y ω) w
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 (t - s)))
        ∂(canonWienerMeasure d) := by
  have _ := isProbabilityMeasure_canonWienerMeasure d
  set P := canonWienerMeasure d
  set W : CanonWienerSpace d → (Fin d → ℝ) := fun ω j ↦ canonBrownian j t ω - canonBrownian j s ω
  have hY_m : Measurable Y := hY.mono ((canonWienerFiltration d).le s) le_rfl
  have hW_m : Measurable W :=
    measurable_pi_iff.mpr fun j ↦ (measurable_canonBrownian j t).sub (measurable_canonBrownian j s)
  have hmap_prod : P.map (fun ω ↦ (Y ω, W ω)) = (P.map Y).prod (P.map W) :=
    (indepFun_iff_map_prod_eq_prod_map_map hY_m.aemeasurable hW_m.aemeasurable).mp
      (indep_of_indep_of_le_right
        ((isIndepFilteredBrownian_canonBrownian d).indep_sub_past hst) hY.comap_le).symm
  have hmap_W : P.map W = Measure.pi fun _ : Fin d ↦ gaussianReal 0 (t - s) :=
    map_canonBrownian_sub_eq_gaussianPi hst
  have hprod_int : Integrable (Function.uncurry Φ) ((P.map Y).prod (P.map W)) := by
    rw [← hmap_prod]
    exact (integrable_map_measure hΦ_sm.aestronglyMeasurable
      (hY_m.prodMk hW_m).aemeasurable).mpr hInt
  have hinner_sm : StronglyMeasurable (fun y : α ↦ ∫ w : Fin d → ℝ, Φ y w ∂(P.map W)) := by
    have _ : IsProbabilityMeasure (P.map W) := by rw [hmap_W]; infer_instance
    exact hΦ_sm.integral_prod_right
  calc ∫ ω, Φ (Y ω) (W ω) ∂P
      = ∫ p, Function.uncurry Φ p ∂(P.map (fun ω ↦ (Y ω, W ω))) :=
        (integral_map (hY_m.prodMk hW_m).aemeasurable hΦ_sm.aestronglyMeasurable).symm
    _ = ∫ p, Function.uncurry Φ p ∂((P.map Y).prod (P.map W)) := by rw [hmap_prod]
    _ = ∫ y, (∫ w, Φ y w ∂(P.map W)) ∂(P.map Y) := integral_prod _ hprod_int
    _ = ∫ ω, (∫ w, Φ (Y ω) w ∂(P.map W)) ∂P :=
        integral_map hY_m.aemeasurable hinner_sm.aestronglyMeasurable
    _ = ∫ ω, (∫ w, Φ (Y ω) w ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 (t - s))) ∂P := by
        rw [hmap_W]

private lemma optProcess_add_eq_add_increment (β : ℝ) (t₀ r₁ r₂ : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (ω : CanonWienerSpace d) :
    optProcess β t₀ x ((t₀ : ℝ) + (r₂ : ℝ)) ω =
      optProcess β t₀ x ((t₀ : ℝ) + (r₁ : ℝ)) ω +
        √(2 * β) • WithLp.toLp 2 (fun j : Fin d ↦ canonBrownian j r₂ ω - canonBrownian j r₁ ω) := by
  ext j; simp only [optProcess_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma integral_optWienerMeasure_eq_hLambda {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {β lam : ℝ} {t₀ T₀ t : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (htT : t₀ < T₀) (ht : t < T₀ - t₀) (x : EuclideanSpace ℝ (Fin d))
    {Z : CanonWienerSpace d → ℂ} (hZ_m : Measurable[canonWienerFiltration d t] Z)
    {M : ℝ} (hZ_bd : ∀ ω, ‖Z ω‖ ≤ M) :
    ∫ ω, Z ω ∂(optWienerMeasure f β lam t₀ T₀ x) =
      ((hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x : ℂ)⁻¹) *
        ∫ ω, Z ω * (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (t : ℝ))
          (optProcess β t₀ x ((t₀ : ℝ) + (t : ℝ)) ω) : ℂ) ∂(canonWienerMeasure d) := by
  have _ := isProbabilityMeasure_canonWienerMeasure d
  set P := canonWienerMeasure d; set δ : ℝ≥0 := T₀ - t₀
  have hδ_coe : (t₀ : ℝ) + (δ : ℝ) = (T₀ : ℝ) := by rw [NNReal.coe_sub htT.le]; ring
  have ht_lt_T : (t₀ : ℝ) + (t : ℝ) < (T₀ : ℝ) := by
    have := NNReal.coe_lt_coe.2 ht; rw [NNReal.coe_sub htT.le] at this; linarith
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hZ_bd (fun _ ↦ Classical.arbitrary SingleCanonSpace))
  have hRN_meas : Measurable (fun ω ↦ ENNReal.ofReal (optRadonNikodym f β lam t₀ T₀ x ω)) :=
    ENNReal.measurable_ofReal.comp (measurable_optRadonNikodym hf β lam t₀ T₀ x)
  rw [optWienerMeasure_def, integral_withDensity_eq_integral_toReal_smul hRN_meas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [show (fun ω ↦ (ENNReal.ofReal (optRadonNikodym f β lam t₀ T₀ x ω)).toReal • Z ω) =
      fun ω ↦ ((hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x : ℂ)⁻¹) *
        (Z ω * (gibbsDensity f (T₀ : ℝ) β lam
          (optProcess β t₀ x ((t₀ : ℝ) + (t : ℝ)) ω + √(2 * β) • WithLp.toLp 2
            (fun j : Fin d ↦ canonBrownian j δ ω - canonBrownian j t ω)) : ℂ)) from
    funext fun ω ↦ by
      rw [ENNReal.toReal_ofReal (optRadonNikodym_pos hf hT hβ hlam x ω).le,
        optRadonNikodym_of_lt f β lam htT, Complex.real_smul, Complex.ofReal_div,
        ← optProcess_add_eq_add_increment β t₀ t δ x ω, hδ_coe]; ring,
    integral_const_mul]; congr 1
  set B : ℝ := Real.exp (-invTemp (T₀ : ℝ) β lam * minVal f) / partitionFunc f (T₀ : ℝ) β lam
  let Y : CanonWienerSpace d → ℂ × EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ (Z ω, optProcess β t₀ x ((t₀ : ℝ) + (t : ℝ)) ω)
  have hY_m : Measurable[canonWienerFiltration d t] Y :=
    meas_prodMk hZ_m (measurable_optProcess_filtration β t₀ x t)
  let Φ : (ℂ × EuclideanSpace ℝ (Fin d)) → (Fin d → ℝ) → ℂ := fun p w ↦
    p.1 * (gibbsDensity f (T₀ : ℝ) β lam (p.2 + √(2 * β) • WithLp.toLp 2 w) : ℂ)
  have hΦ_cont : Continuous (Function.uncurry Φ) :=
    (continuous_fst.comp continuous_fst).mul (Complex.continuous_ofReal.comp
      (((Real.continuous_exp.comp (continuous_const.mul hf.contDiff.continuous)).div_const _).comp
        ((continuous_snd.comp continuous_fst).add
          ((continuous_const_smul (√(2 * β))).comp
            ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp continuous_snd)))))
  have hInt : Integrable
      (fun ω ↦ Φ (Y ω) (fun j ↦ canonBrownian j δ ω - canonBrownian j t ω)) P :=
    (integrable_const (M * B)).mono'
      (hΦ_cont.measurable.comp ((hY_m.mono ((canonWienerFiltration d).le t) le_rfl).prodMk
        (measurable_pi_iff.mpr fun j ↦
          (measurable_canonBrownian j δ).sub (measurable_canonBrownian j t)))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        dsimp only [Φ, Y]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gibbsDensity_pos hf hT hβ hlam _).le]
        exact mul_le_mul (hZ_bd ω) (gibbsDensity_le hf hT hβ hlam _)
          (gibbsDensity_pos hf hT hβ hlam _).le hM_nn)
  rw [show _ = fun ω ↦ Φ (Y ω) (fun j ↦ canonBrownian j δ ω - canonBrownian j t ω) from rfl,
    integral_comp_indep_canonBrownian ht.le hY_m hΦ_cont.stronglyMeasurable hInt]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Φ, Y]; rw [integral_const_mul, integral_complex_ofReal]; congr 2
  rw [show δ - t = Real.toNNReal ((T₀ : ℝ) - ((t₀ : ℝ) + (t : ℝ))) by
    ext; rw [NNReal.coe_sub ht.le, Real.coe_toNNReal _ (sub_nonneg.2 ht_lt_T.le),
      NNReal.coe_sub htT.le]; ring]
  simp_rw [fun w : Fin d → ℝ ↦ show gibbsDensity f (T₀ : ℝ) β lam
        (optProcess β t₀ x ((t₀ : ℝ) + (t : ℝ)) ω + √(2 * β) • WithLp.toLp 2 w) =
      hLambdaClosed f (T₀ : ℝ) β lam (T₀ : ℝ)
        (optProcess β t₀ x ((t₀ : ℝ) + (t : ℝ)) ω + √(2 * β) • WithLp.toLp 2 w) by
    rw [hLambdaClosed_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]]
  exact integral_hLambdaClosed_gaussianPi hf hT hβ hlam ht_lt_T le_rfl _

end Conditioning

/-! ### 3. Discrete-Grid Riemann Sum and Telescoping Characteristic Function on `[0, δ)` -/

section Telescoping

variable {d : ℕ}

private lemma setIntegral_Ioc_eq_sum_grid {s t : ℝ≥0} (hst : s < t) (N : ℕ)
    {g : ℝ≥0 → ℝ} (hg : IntegrableOn g (Ioc s t) TauCeti.nnvolume) :
    let h : ℝ≥0 := (t - s) / ((N + 1 : ℕ) : ℝ≥0)
    let r : ℕ → ℝ≥0 := fun k ↦ s + (k : ℝ≥0) * h
    ∫ u in Ioc s t, g u ∂TauCeti.nnvolume =
      ∑ k ∈ Finset.range (N + 1), ∫ u in Ioc (r k) (r (k + 1)), g u ∂TauCeti.nnvolume := by
  intro h r
  have hr_mono : ∀ k₁ k₂, k₁ ≤ k₂ → r k₁ ≤ r k₂ := fun k₁ k₂ hk ↦
    add_le_add_right (mul_le_mul_left (Nat.cast_le.2 hk) h) s
  have hr_N : r (N + 1) = t := by
    have hN : ((N + 1 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero N)
    dsimp only [r, h]; rw [mul_div_cancel₀ _ hN, add_tsub_cancel_of_le hst.le]
  have hr_le : ∀ m ≤ N + 1, r m ≤ t := fun m hm ↦ (hr_mono m (N + 1) hm).trans_eq hr_N
  suffices ∀ m ≤ N + 1, ∫ u in Ioc s (r m), g u ∂TauCeti.nnvolume =
      ∑ k ∈ Finset.range m, ∫ u in Ioc (r k) (r (k + 1)), g u ∂TauCeti.nnvolume by
    simpa [hr_N] using this (N + 1) le_rfl
  intro m hm; induction m with
  | zero => simp [r]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm)]
    have hle1 : s ≤ r m := by simp [r]
    rw [← Ioc_union_Ioc_eq_Ioc hle1 (hr_mono m (m + 1) (Nat.le_succ m)),
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hg.mono_set (Ioc_subset_Ioc_right (hr_le m (Nat.le_of_succ_le hm))))
        (hg.mono_set (Ioc_subset_Ioc hle1 (hr_le (m + 1) hm)))]

private lemma tendsto_leftRiemannSum_nnvolume {s t : ℝ≥0} (hst : s < t)
    {g : ℝ≥0 → ℝ} (hg : ContinuousOn g (Icc s t)) :
    Tendsto (fun N : ℕ ↦
        let h : ℝ≥0 := (t - s) / ((N + 1 : ℕ) : ℝ≥0)
        ∑ k ∈ Finset.range (N + 1), (h : ℝ) * g (s + (k : ℝ≥0) * h))
      atTop (𝓝 (∫ u in Ioc s t, g u ∂TauCeti.nnvolume)) := by
  have hts_pos : 0 < (t : ℝ) - (s : ℝ) := sub_pos.2 (NNReal.coe_lt_coe.2 hst)
  have hg_int : IntegrableOn g (Ioc s t) TauCeti.nnvolume :=
    (hg.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg)
    (ε / (2 * ((t : ℝ) - (s : ℝ)))) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((t : ℝ) - (s : ℝ)) / η)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  set h : ℝ≥0 := (t - s) / ((N + 1 : ℕ) : ℝ≥0)
  let r : ℕ → ℝ≥0 := fun k ↦ s + (k : ℝ≥0) * h
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hh_coe : (h : ℝ) = ((t : ℝ) - (s : ℝ)) / ((N + 1 : ℕ) : ℝ) := by
    dsimp only [h]; rw [NNReal.coe_div, NNReal.coe_sub hst.le, NNReal.coe_natCast]
  have hh_lt : (h : ℝ) < η := by
    rw [hh_coe, div_lt_iff₀ hN1_pos]
    have : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hN
    linarith [(div_lt_iff₀ hη_pos).1 (by push_cast; linarith :
      ((t : ℝ) - (s : ℝ)) / η < ((N + 1 : ℕ) : ℝ))]
  have hr_N : r (N + 1) = t := by
    have hN_ne : ((N + 1 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero N)
    dsimp only [r, h]; rw [mul_div_cancel₀ _ hN_ne, add_tsub_cancel_of_le hst.le]
  have hr_mono : ∀ k₁ k₂, k₁ ≤ k₂ → r k₁ ≤ r k₂ := fun k₁ k₂ hk ↦
    add_le_add_right (mul_le_mul_left (Nat.cast_le.2 hk) h) s
  have hsub_eq : ∀ k : ℕ, r (k + 1) - r k = h := fun k ↦ by
    ext; rw [NNReal.coe_sub (hr_mono k (k + 1) (Nat.le_succ k))]
    change ((s + ((k + 1 : ℕ) : ℝ≥0) * h : ℝ≥0) : ℝ) - ((s + (k : ℝ≥0) * h : ℝ≥0) : ℝ) = (h : ℝ)
    push_cast; ring
  have hconst_int : ∀ (k : ℕ) (c : ℝ),
      ∫ _ in Ioc (r k) (r (k + 1)), c ∂TauCeti.nnvolume = (h : ℝ) * c := fun k c ↦ by
    rw [setIntegral_const, Measure.real_def, TauCeti.nnvolume_Ioc, hsub_eq k,
      ENNReal.coe_toReal, smul_eq_mul]
  rw [Real.dist_eq, setIntegral_Ioc_eq_sum_grid hst N hg_int, ← Finset.sum_sub_distrib]
  have hle_sum : |∑ k ∈ Finset.range (N + 1),
        ((h : ℝ) * g (r k) - ∫ u in Ioc (r k) (r (k + 1)), g u ∂TauCeti.nnvolume)| ≤
      ∑ _k ∈ Finset.range (N + 1), (h : ℝ) * (ε / (2 * ((t : ℝ) - (s : ℝ)))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hk_lt : k < N + 1 := Finset.mem_range.1 hk
    have hrk_mem : r k ∈ Icc s t := ⟨by simp [r], (hr_mono k (N + 1) hk_lt.le).trans_eq hr_N⟩
    have hsub_k : Ioc (r k) (r (k + 1)) ⊆ Ioc s t :=
      Ioc_subset_Ioc hrk_mem.1 ((hr_mono (k + 1) (N + 1) hk_lt).trans_eq hr_N)
    have hfin : IntegrableOn (fun _ : ℝ≥0 ↦ g (r k)) (Ioc (r k) (r (k + 1))) TauCeti.nnvolume :=
      integrableOn_const (by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top)
    rw [← hconst_int k (g (r k)), ← integral_sub hfin (hg_int.mono_set hsub_k)]
    calc |∫ u in Ioc (r k) (r (k + 1)), (g (r k) - g u) ∂TauCeti.nnvolume|
        = ‖∫ u in Ioc (r k) (r (k + 1)), (g (r k) - g u) ∂TauCeti.nnvolume‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ u in Ioc (r k) (r (k + 1)), ‖g (r k) - g u‖ ∂TauCeti.nnvolume :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioc (r k) (r (k + 1)), (ε / (2 * ((t : ℝ) - (s : ℝ)))) ∂TauCeti.nnvolume := by
          refine setIntegral_mono_on (hfin.sub (hg_int.mono_set hsub_k)).norm
            (integrableOn_const (by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top))
            measurableSet_Ioc fun u hu ↦
              (hη (r k) hrk_mem u (Ioc_subset_Icc_self (hsub_k hu)) ?_).le
          rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 hu.1.le)), neg_sub]
          have h1 := NNReal.coe_le_coe.2 hu.2
          have h2 : (r (k + 1) : ℝ) = (r k : ℝ) + (h : ℝ) := by
            change ((s + ((k + 1 : ℕ) : ℝ≥0) * h : ℝ≥0) : ℝ) =
              ((s + (k : ℝ≥0) * h : ℝ≥0) : ℝ) + (h : ℝ); push_cast; ring
          linarith
      _ = (h : ℝ) * (ε / (2 * ((t : ℝ) - (s : ℝ)))) := hconst_int k _
  calc _ ≤ ∑ _k ∈ Finset.range (N + 1), (h : ℝ) * (ε / (2 * ((t : ℝ) - (s : ℝ)))) := hle_sum
    _ = ((N + 1 : ℕ) : ℝ) * ((h : ℝ) * (ε / (2 * ((t : ℝ) - (s : ℝ))))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ε / 2 := by rw [hh_coe]; field_simp [hN1_pos.ne', hts_pos.ne']
    _ < ε := half_lt_self hε

private lemma continuousOn_optDrift_coord {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {β lam : ℝ} {t₀ T₀ t : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (htT : t₀ < T₀) (htδ : t < T₀ - t₀) (x : EuclideanSpace ℝ (Fin d))
    (j : Fin d) (ω : CanonWienerSpace d) :
    ContinuousOn (fun r : ℝ≥0 ↦
        optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r : ℝ))
          (optProcess β t₀ x ((t₀ : ℝ) + (r : ℝ)) ω) j) (Icc 0 t) := by
  have hX_cont : Continuous (fun r : ℝ≥0 ↦ optProcess β t₀ x ((t₀ : ℝ) + (r : ℝ)) ω) := by
    rw [show (fun r : ℝ≥0 ↦ optProcess β t₀ x ((t₀ : ℝ) + (r : ℝ)) ω) =
        fun r ↦ x + √(2 * β) • WithLp.toLp 2 (fun k : Fin d ↦ canonBrownian k r ω) from
      funext fun r ↦ optProcess_add β t₀ x r ω]
    exact continuous_const.add (((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
      (continuous_pi fun k ↦ continuous_canonBrownian k ω)).const_smul (√(2 * β)))
  have hmaps : MapsTo (fun r : ℝ≥0 ↦
        ((t₀ : ℝ) + (r : ℝ), optProcess β t₀ x ((t₀ : ℝ) + (r : ℝ)) ω))
      (Icc 0 t) (Iio (T₀ : ℝ) ×ˢ univ) := fun r hr ↦ by
    refine ⟨Set.mem_Iio.2 ?_, trivial⟩
    have h1 := NNReal.coe_le_coe.2 hr.2
    have h2 : (t : ℝ) < (T₀ : ℝ) - (t₀ : ℝ) := by
      have := NNReal.coe_lt_coe.2 htδ; rwa [NNReal.coe_sub htT.le] at this
    linarith
  have hvec : ContinuousOn (fun r : ℝ≥0 ↦
      Function.uncurry (optimalDrift f (T₀ : ℝ) β lam)
        ((t₀ : ℝ) + (r : ℝ), optProcess β t₀ x ((t₀ : ℝ) + (r : ℝ)) ω)) (Icc 0 t) :=
    (continuousOn_optimalDrift_uncurry hf hT hβ hlam).comp
      ((continuous_const.add NNReal.continuous_coe).prodMk hX_cont).continuousOn hmaps
  exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp_continuousOn hvec

private lemma optBrownian_sub_eq_of_lt_delta {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {β lam : ℝ} {t₀ T₀ s t : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (htT : t₀ < T₀) (hst : s ≤ t) (htδ : t < T₀ - t₀)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (ω : CanonWienerSpace d) :
    optBrownian f β lam t₀ T₀ x j t ω - optBrownian f β lam t₀ T₀ x j s ω =
      (canonBrownian j t ω - canonBrownian j s ω) -
        (1 / √(2 * β)) * ∫ r in Ioc s t, optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r : ℝ))
          (optProcess β t₀ x ((t₀ : ℝ) + (r : ℝ)) ω) j ∂TauCeti.nnvolume := by
  set δ : ℝ≥0 := T₀ - t₀
  rw [optBrownian_apply, optBrownian_apply, min_eq_left htδ.le,
    min_eq_left (hst.trans_lt htδ).le]
  let g : ℝ≥0 → ℝ := fun r ↦ optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r : ℝ))
    (optProcess β t₀ x ((t₀ : ℝ) + (r : ℝ)) ω) j
  have hg_int : IntegrableOn g (Ioc 0 t) TauCeti.nnvolume :=
    ((continuousOn_optDrift_coord hf hT hβ hlam htT htδ x j ω).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hcongr_t : ∫ r in Ioc 0 t, (if r < δ then g r else 0) ∂TauCeti.nnvolume =
      ∫ r in Ioc 0 t, g r ∂TauCeti.nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun r hr ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (hr.2.trans_lt htδ) h
  have hcongr_s : ∫ r in Ioc 0 s, (if r < δ then g r else 0) ∂TauCeti.nnvolume =
      ∫ r in Ioc 0 s, g r ∂TauCeti.nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun r hr ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (hr.2.trans_lt (hst.trans_lt htδ)) h
  have h0s : (0 : ℝ≥0) ≤ s := by exact_mod_cast s.coe_nonneg
  have hsplit : ∫ r in Ioc 0 t, g r ∂TauCeti.nnvolume =
      (∫ r in Ioc 0 s, g r ∂TauCeti.nnvolume) + (∫ r in Ioc s t, g r ∂TauCeti.nnvolume) := by
    rw [← Ioc_union_Ioc_eq_Ioc h0s hst]
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hg_int.mono_set (Ioc_subset_Ioc_right hst)) (hg_int.mono_set (Ioc_subset_Ioc_left h0s))
  dsimp only [g] at hcongr_t hcongr_s hsplit
  rw [hcongr_t, hcongr_s, hsplit]; ring

private lemma measurable_drift_inner_filtration {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {β lam : ℝ} {t₀ T₀ r₁ : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (hr₁_lt_T : (t₀ : ℝ) + (r₁ : ℝ) < (T₀ : ℝ)) (x : EuclideanSpace ℝ (Fin d))
    (ξ : Fin d → ℝ) (scale : ℝ) :
    Measurable[canonWienerFiltration d r₁] (fun ω : CanonWienerSpace d ↦
      scale * ∑ j : Fin d, ξ j * optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₁ : ℝ))
        (optProcess β t₀ x ((t₀ : ℝ) + (r₁ : ℝ)) ω) j) := by
  have hu_cont : Continuous (optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₁ : ℝ))) := by
    have hh_cd : ContDiff ℝ 2 (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₁ : ℝ))) :=
      (contDiff_hLambda_space hf hT hβ hlam hr₁_lt_T).of_le (WithTop.coe_le_coe.2 le_top)
    rw [show optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₁ : ℝ)) =
        fun y ↦ (2 * β) • gradient (fun z ↦ Real.log (hLambda f (T₀ : ℝ) β lam
          ((t₀ : ℝ) + (r₁ : ℝ)) z)) y from funext fun y ↦ optimalDrift_def _ _ _ _ _ y]
    exact (((hh_cd.log fun y ↦ (hLambda_pos hf hT hβ hlam hr₁_lt_T y).ne').gradient_right
      (m := 1) (by norm_num)).continuous).const_smul (2 * β)
  exact (continuous_const.mul (continuous_sum_finset _ fun j _ ↦
    continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp
      hu_cont))).measurable.comp (measurable_optProcess_filtration β t₀ x r₁)

private lemma oneStep_telescoping_bound {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {β lam : ℝ} {t₀ T₀ t r₁ r₂ : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (htT : t₀ < T₀) (hr₁₂ : r₁ < r₂) (hr₂t : r₂ ≤ t) (htδ : t < T₀ - t₀)
    (x : EuclideanSpace ℝ (Fin d)) (ξ : Fin d → ℝ)
    {C_step : ℝ} (hC_step : ∀ y : EuclideanSpace ℝ (Fin d),
      let h : ℝ≥0 := r₂ - r₁
      let α : ℝ := ((h : ℝ) / √(2 * β)) *
        ∑ i : Fin d, ξ i * optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₁ : ℝ)) y i
      let c : ℝ := (h : ℝ) * (∑ i : Fin d, (ξ i) ^ 2) / 2
      ‖Complex.exp (-Complex.I * (α : ℂ) + (c : ℂ)) *
          (∫ w : Fin d → ℝ,
            Complex.exp (Complex.I * ∑ i : Fin d, (ξ i : ℂ) * (w i : ℂ)) *
              (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₂ : ℝ))
                (y + √(2 * β) • WithLp.toLp 2 w) : ℂ)
            ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 h)) -
        (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₁ : ℝ)) y : ℂ)‖ ≤
        C_step * (h : ℝ) ^ (3 / 2 : ℝ))
    {Pref : CanonWienerSpace d → ℂ} (hPref_m : Measurable[canonWienerFiltration d r₁] Pref)
    {M : ℝ} (hM_nn : 0 ≤ M) (hPref_bd : ∀ ω, ‖Pref ω‖ ≤ M) :
    let h : ℝ≥0 := r₂ - r₁
    let α : CanonWienerSpace d → ℝ := fun ω ↦ ((h : ℝ) / √(2 * β)) *
      ∑ j : Fin d, ξ j * optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₁ : ℝ))
        (optProcess β t₀ x ((t₀ : ℝ) + (r₁ : ℝ)) ω) j
    let c : ℝ := (h : ℝ) * (∑ j : Fin d, (ξ j) ^ 2) / 2
    ‖(∫ ω, Pref ω * Complex.exp (Complex.I *
          (((∑ j : Fin d, ξ j * (canonBrownian j r₂ ω - canonBrownian j r₁ ω) : ℝ) - α ω : ℝ) : ℂ) +
          (c : ℂ)) *
        (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₂ : ℝ))
          (optProcess β t₀ x ((t₀ : ℝ) + (r₂ : ℝ)) ω) : ℂ) ∂(canonWienerMeasure d)) -
      (∫ ω, Pref ω * (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₁ : ℝ))
        (optProcess β t₀ x ((t₀ : ℝ) + (r₁ : ℝ)) ω) : ℂ) ∂(canonWienerMeasure d))‖ ≤
      M * (C_step * (h : ℝ) ^ (3 / 2 : ℝ)) := by
  have _ := isProbabilityMeasure_canonWienerMeasure d
  intro h α c
  set P := canonWienerMeasure d; set μh := Measure.pi fun _ : Fin d ↦ gaussianReal 0 h
  set B : ℝ := Real.exp (-invTemp (T₀ : ℝ) β lam * minVal f) / partitionFunc f (T₀ : ℝ) β lam
  have ht_lt_T : (t₀ : ℝ) + (t : ℝ) < (T₀ : ℝ) := by
    have := NNReal.coe_lt_coe.2 htδ; rw [NNReal.coe_sub htT.le] at this; linarith
  have hr₁_lt_T : (t₀ : ℝ) + (r₁ : ℝ) < (T₀ : ℝ) := by
    linarith [NNReal.coe_le_coe.2 (hr₁₂.le.trans hr₂t)]
  have hr₂_lt_T : (t₀ : ℝ) + (r₂ : ℝ) < (T₀ : ℝ) := by linarith [NNReal.coe_le_coe.2 hr₂t]
  let Z₁ : CanonWienerSpace d → ℂ := fun ω ↦ Pref ω * Complex.exp (-Complex.I * (α ω : ℂ) + (c : ℂ))
  let Y : CanonWienerSpace d → ℂ × EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ (Z₁ ω, optProcess β t₀ x ((t₀ : ℝ) + (r₁ : ℝ)) ω)
  have hY_m : Measurable[canonWienerFiltration d r₁] Y :=
    meas_prodMk (meas_mul_complex hPref_m ((Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).add continuous_const)).measurable.comp
      (measurable_drift_inner_filtration hf hT hβ hlam hr₁_lt_T x ξ ((h : ℝ) / √(2 * β)))))
      (measurable_optProcess_filtration β t₀ x r₁)
  let Φ : (ℂ × EuclideanSpace ℝ (Fin d)) → (Fin d → ℝ) → ℂ := fun p w ↦
    p.1 * (Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (w j : ℂ)) *
      (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₂ : ℝ)) (p.2 + √(2 * β) • WithLp.toLp 2 w) : ℂ))
  have hΦ_cont : Continuous (Function.uncurry Φ) :=
    (continuous_fst.comp continuous_fst).mul
      ((Complex.continuous_exp.comp (continuous_const.mul (continuous_sum_finset _ fun j _ ↦
        continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_apply j).comp continuous_snd))))).mul
      (Complex.continuous_ofReal.comp
        ((contDiff_hLambda_space hf hT hβ hlam hr₂_lt_T).continuous.comp
          ((continuous_snd.comp continuous_fst).add
            ((continuous_const_smul (√(2 * β))).comp
              ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp continuous_snd))))))
  have hrew_lhs : (fun ω ↦ Pref ω * Complex.exp (Complex.I *
        (((∑ j : Fin d, ξ j * (canonBrownian j r₂ ω - canonBrownian j r₁ ω) : ℝ) - α ω : ℝ) : ℂ) +
        (c : ℂ)) * (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₂ : ℝ))
          (optProcess β t₀ x ((t₀ : ℝ) + (r₂ : ℝ)) ω) : ℂ)) =
      fun ω ↦ Φ (Y ω) (fun j ↦ canonBrownian j r₂ ω - canonBrownian j r₁ ω) := funext fun ω ↦ by
    dsimp only [Φ, Y, Z₁]; rw [← optProcess_add_eq_add_increment β t₀ r₁ r₂ x ω]
    have hexp : Complex.exp (Complex.I *
          (((∑ j : Fin d, ξ j * (canonBrownian j r₂ ω - canonBrownian j r₁ ω) : ℝ) - α ω : ℝ) : ℂ) +
          (c : ℂ)) = Complex.exp (-Complex.I * (α ω : ℂ) + (c : ℂ)) *
          Complex.exp (Complex.I * ∑ j : Fin d,
            (ξ j : ℂ) * ((canonBrownian j r₂ ω - canonBrownian j r₁ ω : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  have hnorm_Φ_le : ∀ ω w, ‖Φ (Y ω) w‖ ≤ M * Real.exp c * B := fun ω w ↦ by
    dsimp only [Φ, Y, Z₁]
    have hsum : Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (w j : ℂ) =
        ((∑ j : Fin d, ξ j * w j : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hpe : ‖Complex.exp (-Complex.I * (α ω : ℂ) + (c : ℂ))‖ = Real.exp c := by
      rw [Complex.exp_add, norm_mul, show -Complex.I * (α ω : ℂ) = ((-α ω : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp_ofReal]
    rw [norm_mul, norm_mul, norm_mul, hpe, hsum, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (hLambda_pos hf hT hβ hlam hr₂_lt_T _).le]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hPref_bd ω) (Real.exp_pos c).le)
      (hLambda_le hf hT hβ hlam hr₂_lt_T _)
      (hLambda_pos hf hT hβ hlam hr₂_lt_T _).le (mul_nonneg hM_nn (Real.exp_pos c).le)
  have hInt1 : Integrable (fun ω ↦ Φ (Y ω) (fun j ↦ canonBrownian j r₂ ω -
    canonBrownian j r₁ ω)) P :=
    (integrable_const (M * Real.exp c * B)).mono'
      (hΦ_cont.measurable.comp ((hY_m.mono ((canonWienerFiltration d).le r₁) le_rfl).prodMk
        (measurable_pi_iff.mpr fun j ↦
          (measurable_canonBrownian j r₂).sub
            (measurable_canonBrownian j r₁)))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ hnorm_Φ_le ω _)
  have hInt2 : Integrable (fun ω ↦ Pref ω * (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₁ : ℝ))
      (optProcess β t₀ x ((t₀ : ℝ) + (r₁ : ℝ)) ω) : ℂ)) P :=
    (integrable_const (M * B)).mono'
      ((hPref_m.mono ((canonWienerFiltration d).le r₁) le_rfl).mul
        (Complex.continuous_ofReal.measurable.comp
          ((contDiff_hLambda_space hf hT hβ hlam hr₁_lt_T).continuous.measurable.comp
            (measurable_optProcess β t₀ x _)))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hLambda_pos hf hT hβ hlam hr₁_lt_T _).le]
        exact mul_le_mul (hPref_bd ω) (hLambda_le hf hT hβ hlam hr₁_lt_T _)
          (hLambda_pos hf hT hβ hlam hr₁_lt_T _).le hM_nn)
  have hInt1_cond : Integrable (fun ω ↦ ∫ w : Fin d → ℝ, Φ (Y ω) w ∂μh) P :=
    (integrable_const (M * Real.exp c * B)).mono'
      ((hΦ_cont.stronglyMeasurable.integral_prod_right).comp_measurable
        (hY_m.mono ((canonWienerFiltration d).le r₁) le_rfl)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        calc ‖∫ w, Φ (Y ω) w ∂μh‖ ≤ ∫ w, ‖Φ (Y ω) w‖ ∂μh := norm_integral_le_integral_norm _
          _ ≤ ∫ _w : Fin d → ℝ, M * Real.exp c * B ∂μh :=
              integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
                (ae_of_all _ fun w ↦ hnorm_Φ_le ω w)
          _ = M * Real.exp c * B := by simp [μh])
  rw [hrew_lhs, integral_comp_indep_canonBrownian hr₁₂.le hY_m hΦ_cont.stronglyMeasurable hInt1,
    ← integral_sub hInt1_cond hInt2]
  calc ‖∫ ω, ((∫ w, Φ (Y ω) w ∂μh) - Pref ω * (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₁ : ℝ))
          (optProcess β t₀ x ((t₀ : ℝ) + (r₁ : ℝ)) ω) : ℂ)) ∂P‖
      ≤ ∫ ω, ‖(∫ w, Φ (Y ω) w ∂μh) - Pref ω * (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₁ : ℝ))
          (optProcess β t₀ x ((t₀ : ℝ) + (r₁ : ℝ)) ω) : ℂ)‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ _ω, M * (C_step * (h : ℝ) ^ (3 / 2 : ℝ)) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
          (ae_of_all _ fun ω ↦ by
            dsimp only
            have hfac : (∫ w, Φ (Y ω) w ∂μh) - Pref ω * (hLambda f (T₀ : ℝ) β lam
                  ((t₀ : ℝ) + (r₁ : ℝ)) (optProcess β t₀ x ((t₀ : ℝ) + (r₁ : ℝ)) ω) : ℂ) =
                Pref ω * (Complex.exp (-Complex.I * (α ω : ℂ) + (c : ℂ)) *
                  (∫ w : Fin d → ℝ, Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (w j : ℂ)) *
                    (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₂ : ℝ))
                      (optProcess β t₀ x ((t₀ : ℝ) + (r₁ : ℝ)) ω + √(2 * β) • WithLp.toLp 2 w) : ℂ)
                    ∂μh) - (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r₁ : ℝ))
                    (optProcess β t₀ x ((t₀ : ℝ) + (r₁ : ℝ)) ω) : ℂ)) := by
              dsimp only [Φ, Y, Z₁]; rw [integral_const_mul]; ring
            rw [hfac, norm_mul]
            exact mul_le_mul (hPref_bd ω) (hC_step (optProcess β t₀ x ((t₀ : ℝ) + (r₁ : ℝ)) ω))
              (norm_nonneg _) hM_nn)
    _ = M * (C_step * (h : ℝ) ^ (3 / 2 : ℝ)) := by simp

private def gridPref (f : EuclideanSpace ℝ (Fin d) → ℝ) (β lam : ℝ) (t₀ T₀ s t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (A : Set (CanonWienerSpace d)) (ξ : Fin d → ℝ)
    (N m : ℕ) (ω : CanonWienerSpace d) : ℂ :=
  let h : ℝ≥0 := (t - s) / ((N + 1 : ℕ) : ℝ≥0)
  let r : ℕ → ℝ≥0 := fun k ↦ s + (k : ℝ≥0) * h
  let c : ℝ := (h : ℝ) * (∑ j : Fin d, (ξ j) ^ 2) / 2
  A.indicator (fun _ ↦ (1 : ℂ)) ω *
    ∏ k ∈ Finset.range m, Complex.exp (Complex.I *
      (((∑ j : Fin d, ξ j * (canonBrownian j (r (k + 1)) ω - canonBrownian j (r k) ω) : ℝ) -
        ((h : ℝ) / √(2 * β)) * ∑ j : Fin d, ξ j *
          optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r k : ℝ))
            (optProcess β t₀ x ((t₀ : ℝ) + (r k : ℝ)) ω) j : ℝ) : ℂ) + (c : ℂ))

private lemma norm_gridPref_le (f : EuclideanSpace ℝ (Fin d) → ℝ) (β lam : ℝ) {t₀ T₀ s t : ℝ≥0}
    (hst : s < t) (x : EuclideanSpace ℝ (Fin d)) (A : Set (CanonWienerSpace d)) (ξ : Fin d → ℝ)
    (N : ℕ) {m : ℕ} (hm : m ≤ N + 1) (ω : CanonWienerSpace d) :
    ‖gridPref f β lam t₀ T₀ s t x A ξ N m ω‖ ≤
      Real.exp (((t : ℝ) - (s : ℝ)) * (∑ j : Fin d, (ξ j) ^ 2) / 2) := by
  dsimp only [gridPref]
  set h : ℝ≥0 := (t - s) / ((N + 1 : ℕ) : ℝ≥0)
  set Ξ₂ : ℝ := ∑ j : Fin d, (ξ j) ^ 2; set c : ℝ := (h : ℝ) * Ξ₂ / 2
  have h2 : ‖∏ k ∈ Finset.range m, Complex.exp (Complex.I *
        (((∑ j : Fin d, ξ j *
            (canonBrownian j (s + ((k + 1 : ℕ) : ℝ≥0) * h) ω -
              canonBrownian j (s + (k : ℝ≥0) * h) ω) : ℝ) -
          ((h : ℝ) / √(2 * β)) * ∑ j : Fin d, ξ j *
            optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + ((s + (k : ℝ≥0) * h : ℝ≥0) : ℝ))
              (optProcess β t₀ x ((t₀ : ℝ) + ((s + (k : ℝ≥0) * h : ℝ≥0) : ℝ)) ω) j : ℝ) : ℂ) +
        (c : ℂ))‖ = Real.exp ((m : ℝ) * c) := by
    rw [norm_prod, Finset.prod_congr rfl fun k _ ↦ by
      rw [Complex.exp_add, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
        one_mul, Complex.norm_exp_ofReal],
      Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]
  rw [norm_mul, h2]
  have hh_coe : (h : ℝ) = ((t : ℝ) - (s : ℝ)) / ((N + 1 : ℕ) : ℝ) := by
    dsimp only [h]; rw [NNReal.coe_div, NNReal.coe_sub hst.le, NNReal.coe_natCast]
  have hm_le : (m : ℝ) * c ≤ ((t : ℝ) - (s : ℝ)) * Ξ₂ / 2 := by
    have hΞ_nn : 0 ≤ Ξ₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
    calc (m : ℝ) * c ≤ ((N + 1 : ℕ) : ℝ) * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hm) hc_nn
      _ = ((t : ℝ) - (s : ℝ)) * Ξ₂ / 2 := by
          dsimp only [c]; rw [hh_coe]; have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hN1]
  simpa using mul_le_mul (norm_indicator_one_le A ω) (Real.exp_le_exp.2 hm_le)
    (Real.exp_pos _).le zero_le_one

private lemma measurable_gridPref {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {β lam : ℝ} {t₀ T₀ s t : ℝ≥0} (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (htT : t₀ < T₀) (hst : s < t) (htδ : t < T₀ - t₀) (x : EuclideanSpace ℝ (Fin d))
    {A : Set (CanonWienerSpace d)} (hA : MeasurableSet[canonWienerFiltration d s] A)
    (ξ : Fin d → ℝ) (N : ℕ) {m : ℕ} (hm : m ≤ N + 1) :
    Measurable[canonWienerFiltration d (s + (m : ℝ≥0) * ((t - s) / ((N + 1 : ℕ) : ℝ≥0)))]
      (gridPref f β lam t₀ T₀ s t x A ξ N m) := by
  set h : ℝ≥0 := (t - s) / ((N + 1 : ℕ) : ℝ≥0)
  let r : ℕ → ℝ≥0 := fun k ↦ s + (k : ℝ≥0) * h
  have hr_mono : ∀ k₁ k₂, k₁ ≤ k₂ → r k₁ ≤ r k₂ := fun k₁ k₂ hk ↦
    add_le_add_right (mul_le_mul_left (Nat.cast_le.2 hk) h) s
  have hr_N : r (N + 1) = t := by
    have hne : ((N + 1 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero N)
    dsimp only [r, h]; rw [mul_div_cancel₀ _ hne, add_tsub_cancel_of_le hst.le]
  have ht_lt_T : (t₀ : ℝ) + (t : ℝ) < (T₀ : ℝ) := by
    have := NNReal.coe_lt_coe.2 htδ; rw [NNReal.coe_sub htT.le] at this; linarith
  refine meas_mul_complex ((meas_indicator_one_complex hA).mono
    ((canonWienerFiltration d).mono (by simp)) le_rfl) (meas_prod_complex _ fun k hk ↦ ?_)
  have hk_lt : k < m := Finset.mem_range.1 hk
  have hrk_le : r k ≤ r m := hr_mono k m hk_lt.le
  have hrk_lt_T : (t₀ : ℝ) + (r k : ℝ) < (T₀ : ℝ) := by
    linarith [NNReal.coe_le_coe.2 ((hr_mono k (N + 1) (hk_lt.le.trans hm)).trans_eq hr_N)]
  have hsum_m : Measurable[canonWienerFiltration d (r m)]
      (fun ω ↦ ∑ j : Fin d, ξ j * (canonBrownian j (r (k + 1)) ω - canonBrownian j (r k) ω)) :=
    meas_sum_real _ fun j _ ↦ (continuous_const.mul continuous_id).measurable.comp
      (meas_sub_real
        ((((isIndepFilteredBrownian_canonBrownian d).coord j).adapted (r (k + 1))).mono
          ((canonWienerFiltration d).mono (hr_mono (k + 1) m hk_lt)) le_rfl)
        ((((isIndepFilteredBrownian_canonBrownian d).coord j).adapted (r k)).mono
          ((canonWienerFiltration d).mono hrk_le) le_rfl))
  have hα_m := (measurable_drift_inner_filtration hf hT hβ hlam hrk_lt_T x ξ
    ((h : ℝ) / √(2 * β))).mono ((canonWienerFiltration d).mono hrk_le) le_rfl
  exact (Complex.continuous_exp.comp
    ((continuous_const.mul Complex.continuous_ofReal).add continuous_const)).measurable.comp
    (meas_sub_real hsum_m hα_m)

private lemma gridPref_full_eq (f : EuclideanSpace ℝ (Fin d) → ℝ) (β lam : ℝ) {t₀ T₀ s t : ℝ≥0}
    (hst : s < t) (x : EuclideanSpace ℝ (Fin d)) (A : Set (CanonWienerSpace d)) (ξ : Fin d → ℝ)
    (N : ℕ) (ω : CanonWienerSpace d) :
    let h : ℝ≥0 := (t - s) / ((N + 1 : ℕ) : ℝ≥0)
    let r : ℕ → ℝ≥0 := fun k ↦ s + (k : ℝ≥0) * h
    gridPref f β lam t₀ T₀ s t x A ξ N (N + 1) ω =
      A.indicator (fun _ ↦ (1 : ℂ)) ω *
        Complex.exp (Complex.I * (((∑ j : Fin d, ξ j *
            ((canonBrownian j t ω - canonBrownian j s ω) - (1 / √(2 * β)) *
              ∑ k ∈ Finset.range (N + 1), (h : ℝ) *
                optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r k : ℝ))
                  (optProcess β t₀ x ((t₀ : ℝ) + (r k : ℝ)) ω) j) : ℝ) : ℂ)) +
          ((((t : ℝ) - (s : ℝ)) * (∑ j : Fin d, (ξ j) ^ 2) / 2 : ℝ) : ℂ)) := by
  intro h r
  have hh_coe : (h : ℝ) = ((t : ℝ) - (s : ℝ)) / ((N + 1 : ℕ) : ℝ) := by
    dsimp only [h]; rw [NNReal.coe_div, NNReal.coe_sub hst.le, NNReal.coe_natCast]
  have hr_N : r (N + 1) = t := by
    have hne : ((N + 1 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero N)
    dsimp only [r, h]; rw [mul_div_cancel₀ _ hne, add_tsub_cancel_of_le hst.le]
  dsimp only [gridPref]; rw [← Complex.exp_sum]; congr 2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hc_sum : ∑ _k ∈ Finset.range (N + 1),
      (((h : ℝ) * (∑ j : Fin d, (ξ j) ^ 2) / 2 : ℝ) : ℂ) =
      ((((t : ℝ) - (s : ℝ)) * (∑ j : Fin d, (ξ j) ^ 2) / 2 : ℝ) : ℂ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hh_coe]
    have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    exact_mod_cast (by field_simp [hN1] :
      ((N + 1 : ℕ) : ℝ) *
          (((t : ℝ) - (s : ℝ)) / ((N + 1 : ℕ) : ℝ) * (∑ j : Fin d, (ξ j) ^ 2) / 2) =
        ((t : ℝ) - (s : ℝ)) * (∑ j : Fin d, (ξ j) ^ 2) / 2)
  rw [hc_sum]; congr 2; rw [← Complex.ofReal_sum]; congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  have hB_tel : ∑ j : Fin d, ∑ k ∈ Finset.range (N + 1),
      ξ j * (canonBrownian j (r (k + 1)) ω - canonBrownian j (r k) ω) =
      ∑ j : Fin d, ξ j * (canonBrownian j t ω - canonBrownian j s ω) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ canonBrownian j (r k) ω) (N + 1), hr_N]
      simp [r]
  have hα_sum : ∑ k ∈ Finset.range (N + 1), ((h : ℝ) / √(2 * β)) * ∑ j : Fin d, ξ j *
        optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r k : ℝ))
          (optProcess β t₀ x ((t₀ : ℝ) + (r k : ℝ)) ω) j =
      ∑ j : Fin d, ξ j * ((1 / √(2 * β)) * ∑ k ∈ Finset.range (N + 1), (h : ℝ) *
        optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (r k : ℝ))
          (optProcess β t₀ x ((t₀ : ℝ) + (r k : ℝ)) ω) j) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hB_tel, hα_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Conditional characteristic function of the Girsanov-shifted increment
`optBrownian t - optBrownian s` under `optWienerMeasure` for `0 ≤ s < t < T₀ - t₀`. -/
theorem integral_indicator_cexp_optBrownian_sub_of_lt_delta
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {β lam : ℝ} {t₀ T₀ s t : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (htT : t₀ < T₀) (hst : s < t) (htδ : t < T₀ - t₀)
    (x : EuclideanSpace ℝ (Fin d))
    {A : Set (CanonWienerSpace d)} (hA : MeasurableSet[canonWienerFiltration d s] A)
    (ξ : Fin d → ℝ) :
    ∫ ω, A.indicator (fun _ ↦ (1 : ℂ)) ω *
        Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) *
          ((optBrownian f β lam t₀ T₀ x j t ω - optBrownian f β lam t₀ T₀ x j s ω : ℝ) : ℂ))
      ∂(optWienerMeasure f β lam t₀ T₀ x) =
      ((optWienerMeasure f β lam t₀ T₀ x).real A : ℂ) *
        Complex.exp (-((((t - s : ℝ≥0) : ℝ) * (∑ j : Fin d, (ξ j) ^ 2) / 2 : ℝ) : ℂ)) := by
  have _ := isProbabilityMeasure_canonWienerMeasure d
  have _ := isProbabilityMeasure_optWienerMeasure hf t₀ hT hβ hlam x
  set P := canonWienerMeasure d; set Q := optWienerMeasure f β lam t₀ T₀ x
  set Ξ₂ : ℝ := ∑ j : Fin d, (ξ j) ^ 2; set E_max : ℝ := Real.exp (((t : ℝ) - (s : ℝ)) * Ξ₂ / 2)
  set B : ℝ := Real.exp (-invTemp (T₀ : ℝ) β lam * minVal f) / partitionFunc f (T₀ : ℝ) β lam
  have hts_pos : 0 < (t : ℝ) - (s : ℝ) := sub_pos.2 (NNReal.coe_lt_coe.2 hst)
  have ht_lt_T : (t₀ : ℝ) + (t : ℝ) < (T₀ : ℝ) := by
    have := NNReal.coe_lt_coe.2 htδ; rw [NNReal.coe_sub htT.le] at this; linarith
  have hh0_pos : 0 < hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x :=
    hLambda_pos hf hT hβ hlam (NNReal.coe_lt_coe.2 htT) x
  obtain ⟨C_step, _, hC_step⟩ := exists_oneStep_charFun_bound hf hT hβ hlam ht_lt_T ξ
  let hN : ℕ → ℝ≥0 := fun N ↦ (t - s) / ((N + 1 : ℕ) : ℝ≥0)
  let rN : ℕ → ℕ → ℝ≥0 := fun N k ↦ s + (k : ℝ≥0) * hN N
  let GN : ℕ → ℕ → CanonWienerSpace d → ℂ := fun N m ω ↦
    gridPref f β lam t₀ T₀ s t x A ξ N m ω *
      (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (rN N m : ℝ))
        (optProcess β t₀ x ((t₀ : ℝ) + (rN N m : ℝ)) ω) : ℂ)
  have hhN_coe : ∀ N, (hN N : ℝ) = ((t : ℝ) - (s : ℝ)) / ((N + 1 : ℕ) : ℝ) := fun N ↦ by
    dsimp only [hN]; rw [NNReal.coe_div, NNReal.coe_sub hst.le, NNReal.coe_natCast]
  have hrN_N : ∀ N, rN N (N + 1) = t := fun N ↦ by
    have hne : ((N + 1 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero N)
    dsimp only [rN, hN]; rw [mul_div_cancel₀ _ hne, add_tsub_cancel_of_le hst.le]
  have hrN_mono : ∀ N k₁ k₂, k₁ ≤ k₂ → rN N k₁ ≤ rN N k₂ := fun N k₁ k₂ hk ↦
    add_le_add_right (mul_le_mul_left (Nat.cast_le.2 hk) (hN N)) s
  have hrN_lt : ∀ N k, rN N k < rN N (k + 1) := fun N k ↦ by
    rw [← NNReal.coe_lt_coe]; have hpos : 0 < (hN N : ℝ) := by rw [hhN_coe N]; positivity
    change ((s + (k : ℝ≥0) * hN N : ℝ≥0) : ℝ) < ((s + ((k + 1 : ℕ) : ℝ≥0) * hN N : ℝ≥0) : ℝ)
    push_cast; linarith
  have hrN_sub : ∀ N k, rN N (k + 1) - rN N k = hN N := fun N k ↦ by
    ext; rw [NNReal.coe_sub (hrN_lt N k).le]
    change ((s + ((k + 1 : ℕ) : ℝ≥0) * hN N : ℝ≥0) : ℝ) -
      ((s + (k : ℝ≥0) * hN N : ℝ≥0) : ℝ) = (hN N : ℝ); push_cast; ring
  have htelescope_tend : Tendsto (fun N : ℕ ↦ ∫ ω, GN N (N + 1) ω ∂P) atTop
      (𝓝 (∫ ω, GN 0 0 ω ∂P)) := by
    have hG0_eq : ∀ N, (∫ ω, GN N 0 ω ∂P) = ∫ ω, GN 0 0 ω ∂P := fun N ↦ by
      congr 1; funext ω; simp [GN, gridPref, rN]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) (by
      simpa using (tendsto_const_nhds
        (x := E_max * C_step * ((t : ℝ) - (s : ℝ)) ^ (3 / 2 : ℝ))).div_atTop
        (Real.tendsto_sqrt_atTop.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))
    rw [← hG0_eq N, ← Finset.sum_range_sub (fun m ↦ ∫ ω, GN N m ω ∂P) (N + 1)]
    calc ‖∑ m ∈ Finset.range (N + 1), ((∫ ω, GN N (m + 1) ω ∂P) - ∫ ω, GN N m ω ∂P)‖
        ≤ ∑ m ∈ Finset.range (N + 1), ‖(∫ ω, GN N (m + 1) ω ∂P) - ∫ ω, GN N m ω ∂P‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.range (N + 1), E_max * (C_step * (hN N : ℝ) ^ (3 / 2 : ℝ)) :=
          Finset.sum_le_sum fun m hm ↦ by
            have hm_lt : m < N + 1 := Finset.mem_range.1 hm
            have hm1_le : rN N (m + 1) ≤ t :=
              (hrN_mono N (m + 1) (N + 1) hm_lt).trans_eq (hrN_N N)
            simpa only [GN, gridPref, Finset.prod_range_succ, hrN_sub N m, rN, hN, Ξ₂, mul_assoc]
              using oneStep_telescoping_bound hf hT hβ hlam htT (hrN_lt N m) hm1_le htδ x ξ
                (hC_step (hrN_lt N m) hm1_le)
                (measurable_gridPref hf hT hβ hlam htT hst htδ x hA ξ N hm_lt.le)
                (Real.exp_pos _).le (norm_gridPref_le f β lam hst x A ξ N hm_lt.le)
      _ = ((N + 1 : ℕ) : ℝ) * (E_max * (C_step * (hN N : ℝ) ^ (3 / 2 : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = E_max * C_step * ((t : ℝ) - (s : ℝ)) ^ (3 / 2 : ℝ) / √((N : ℝ) + 1) := by
          have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
          rw [hhN_coe N, Real.div_rpow hts_pos.le hN1_pos.le, show ((N + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) =
              ((N + 1 : ℕ) : ℝ) * √((N + 1 : ℕ) : ℝ) by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hN1_pos.le (by norm_num)]; norm_num]
          have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; rfl
          rw [← hcast]
          field_simp [hN1_pos.ne', (Real.sqrt_pos.2 hN1_pos).ne']
  let G_lim : CanonWienerSpace d → ℂ := fun ω ↦
    A.indicator (fun _ ↦ (1 : ℂ)) ω *
      Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) *
        ((optBrownian f β lam t₀ T₀ x j t ω - optBrownian f β lam t₀ T₀ x j s ω : ℝ) : ℂ) +
        ((((t : ℝ) - (s : ℝ)) * Ξ₂ / 2 : ℝ) : ℂ)) *
      (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (t : ℝ))
        (optProcess β t₀ x ((t₀ : ℝ) + (t : ℝ)) ω) : ℂ)
  have hdct_tend : Tendsto (fun N : ℕ ↦ ∫ ω, GN N (N + 1) ω ∂P) atTop (𝓝 (∫ ω, G_lim ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ E_max * B)
      (fun N ↦ by
        have hmeas : Measurable (GN N (N + 1)) := by
          dsimp only [GN]; rw [hrN_N N]
          exact ((measurable_gridPref hf hT hβ hlam htT hst htδ x hA ξ N le_rfl).mono
            ((canonWienerFiltration d).le _) le_rfl).mul
            (Complex.continuous_ofReal.measurable.comp
              ((contDiff_hLambda_space hf hT hβ hlam ht_lt_T).continuous.measurable.comp
                (measurable_optProcess β t₀ x _)))
        exact hmeas.aestronglyMeasurable)
      (integrable_const _) (fun N ↦ ae_of_all _ fun ω ↦ by
        dsimp only [GN]; rw [hrN_N N, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hLambda_pos hf hT hβ hlam ht_lt_T _).le]
        exact mul_le_mul (norm_gridPref_le f β lam hst x A ξ N le_rfl ω)
          (hLambda_le hf hT hβ hlam ht_lt_T _)
          (hLambda_pos hf hT hβ hlam ht_lt_T _).le (Real.exp_pos _).le)
      (ae_of_all _ fun ω ↦ by
        have hGN_eq : ∀ N : ℕ, GN N (N + 1) ω =
            A.indicator (fun _ ↦ (1 : ℂ)) ω *
              Complex.exp (Complex.I * (((∑ j : Fin d, ξ j *
                ((canonBrownian j t ω - canonBrownian j s ω) - (1 / √(2 * β)) *
                  ∑ k ∈ Finset.range (N + 1), (hN N : ℝ) *
                    optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (rN N k : ℝ))
                      (optProcess β t₀ x ((t₀ : ℝ) + (rN N k : ℝ)) ω) j) : ℝ) : ℂ)) +
                ((((t : ℝ) - (s : ℝ)) * Ξ₂ / 2 : ℝ) : ℂ)) *
              (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (t : ℝ))
                (optProcess β t₀ x ((t₀ : ℝ) + (t : ℝ)) ω) : ℂ) := fun N ↦ by
          dsimp only [GN]; rw [hrN_N N, gridPref_full_eq f β lam hst x A ξ N ω]
        simp_rw [hGN_eq]
        have hsum_tend : Tendsto (fun N : ℕ ↦ ∑ j : Fin d, ξ j *
              ((canonBrownian j t ω - canonBrownian j s ω) - (1 / √(2 * β)) *
                ∑ k ∈ Finset.range (N + 1), (hN N : ℝ) *
                  optimalDrift f (T₀ : ℝ) β lam ((t₀ : ℝ) + (rN N k : ℝ))
                    (optProcess β t₀ x ((t₀ : ℝ) + (rN N k : ℝ)) ω) j))
            atTop (𝓝 (∑ j : Fin d, ξ j *
              (optBrownian f β lam t₀ T₀ x j t ω - optBrownian f β lam t₀ T₀ x j s ω))) :=
          tendsto_sum_finset Finset.univ fun j _ ↦ by
            rw [optBrownian_sub_eq_of_lt_delta hf hT hβ hlam htT hst.le htδ x j ω]
            have hriem := tendsto_leftRiemannSum_nnvolume hst
              ((continuousOn_optDrift_coord hf hT hβ hlam htT htδ x j ω).mono
                (Icc_subset_Icc_left (by exact_mod_cast s.coe_nonneg : (0 : ℝ≥0) ≤ s)))
            exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hriem))
        have hG_eq : G_lim ω = A.indicator (fun _ ↦ (1 : ℂ)) ω *
            Complex.exp (Complex.I * ((∑ j : Fin d, ξ j *
              (optBrownian f β lam t₀ T₀ x j t ω - optBrownian f β lam t₀ T₀ x j s ω) : ℝ) : ℂ) +
              ((((t : ℝ) - (s : ℝ)) * Ξ₂ / 2 : ℝ) : ℂ)) *
            (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (t : ℝ))
              (optProcess β t₀ x ((t₀ : ℝ) + (t : ℝ)) ω) : ℂ) := by
          dsimp only [G_lim]; push_cast; rfl
        rw [hG_eq]
        exact (tendsto_const_nhds.mul ((Complex.continuous_exp.tendsto _).comp
          ((tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
            hsum_tend)).add tendsto_const_nhds))).mul tendsto_const_nhds)
  have heq_int : ∫ ω, G_lim ω ∂P = ∫ ω, GN 0 0 ω ∂P :=
    tendsto_nhds_unique hdct_tend htelescope_tend
  have hne_h : (hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 hh0_pos.ne'
  have hG0_eval : ∫ ω, GN 0 0 ω ∂P =
      (hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x : ℂ) * (Q.real A : ℂ) := by
    have hflt := integral_optWienerMeasure_eq_hLambda hf hT hβ hlam htT (hst.trans htδ) x
      (meas_indicator_one_complex hA) (norm_indicator_one_le A)
    rw [integral_indicator ((canonWienerFiltration d).le s A hA), setIntegral_const,
      Complex.real_smul, mul_one] at hflt
    rw [show (fun ω ↦ GN 0 0 ω) = fun ω ↦ A.indicator (fun _ ↦ (1 : ℂ)) ω *
        (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (s : ℝ))
          (optProcess β t₀ x ((t₀ : ℝ) + (s : ℝ)) ω) : ℂ) from
      funext fun ω ↦ by simp [GN, gridPref, rN]]
    calc _ = (hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x : ℂ) *
            (((hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x : ℂ)⁻¹) * _) := by
          rw [← mul_assoc, mul_inv_cancel₀ hne_h, one_mul]
      _ = (hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x : ℂ) * (Q.real A : ℂ) := by rw [← hflt]
  let Z_fin : CanonWienerSpace d → ℂ := fun ω ↦
    A.indicator (fun _ ↦ (1 : ℂ)) ω *
      Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) *
        ((optBrownian f β lam t₀ T₀ x j t ω - optBrownian f β lam t₀ T₀ x j s ω : ℝ) : ℂ))
  rw [show (fun ω ↦ G_lim ω) = fun ω ↦ Complex.exp ((((t : ℝ) - (s : ℝ)) * Ξ₂ / 2 : ℝ) : ℂ) *
      (Z_fin ω * (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (t : ℝ))
        (optProcess β t₀ x ((t₀ : ℝ) + (t : ℝ)) ω) : ℂ)) from
    funext fun ω ↦ by dsimp only [G_lim, Z_fin]; rw [Complex.exp_add]; ring,
    integral_const_mul, hG0_eval] at heq_int
  have hsolve : ∫ ω, Z_fin ω * (hLambda f (T₀ : ℝ) β lam ((t₀ : ℝ) + (t : ℝ))
        (optProcess β t₀ x ((t₀ : ℝ) + (t : ℝ)) ω) : ℂ) ∂P =
      (hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x : ℂ) * (Q.real A : ℂ) *
        Complex.exp (-((((t : ℝ) - (s : ℝ)) * Ξ₂ / 2 : ℝ) : ℂ)) := by
    have h1 := congrArg (fun z ↦ Complex.exp (-((((t : ℝ) - (s : ℝ)) * Ξ₂ / 2 : ℝ) : ℂ)) * z)
      heq_int
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul] at h1
    rw [h1]; ring
  rw [NNReal.coe_sub hst.le]
  change ∫ ω, Z_fin ω ∂Q = _
  rw [integral_optWienerMeasure_eq_hLambda hf hT hβ hlam htT htδ x
      (measurable_indicator_cexp_optBrownian hf hT hβ hlam htT.le hst.le x hA ξ)
      (fun ω ↦ norm_indicator_mul_cexp_I_le A Finset.univ ξ _ ω), hsolve]
  field_simp [hne_h]

end Telescoping

end Papers.arxiv_2605_24485

end
