module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kijung Jeon, Thuy-Duong Vuong, Molei Tao,
   "VGB for Masked Diffusion Model: Efficient Test-time Scaling for Reward Satisfaction and
   Sample Editing", arXiv:2606.28301 (v1), https://arxiv.org/abs/2606.28301. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28301.MaskedStates

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Monte Carlo Rollout Regression Optimality for `V*`

Measure-theoretic optimality and `P`-almost-everywhere uniqueness of the ideal completion value
`V*(x, z)` under the population mean-squared-error rollout regression objective `L_reg(W)` on an
arbitrary measurable context space `X`, together with its finite-context discrete specialization.

## Main declarations

- `Papers.«arxiv-2606.28301».mcRegressionLoss`: population MSE rollout objective `L_reg(W)`.
- `Papers.«arxiv-2606.28301».mc_regression_recovers_value`: optimality and `P`-a.e. uniqueness of
  `V*` over arbitrary measurable context spaces `X`.
- `Papers.«arxiv-2606.28301».mc_regression_recovers_value_of_finite`: specialized discrete-atom
  corollary for finite `X`.

## Source correspondence

From `arXiv:2606.28301v1`:
- `appendix/shared_setup_verifier_training.tex` (`\label{prop:mc_regression_recovers_value}`):
  `mcRegressionLoss`, `mc_regression_recovers_value`, `mc_regression_recovers_value_of_finite`.
-/

public section

open MeasureTheory Finset

namespace Papers.arxiv_2606_28301

/-! ### Monte Carlo Rollout Regression Recovers `V*` -/

section Regression

/-- Population MSE regression objective `L_reg(W) = E[(W(x, z) - τ(x, Y))^2]` under a
joint rollout measure `P` on `X × Z × Y`. -/
noncomputable def mcRegressionLoss {n : ℕ} {X V : Type*}
    [MeasurableSpace (X × MaskedState n V × LeafSeq n V)]
    (P : Measure (X × MaskedState n V × LeafSeq n V))
    (tau : X → LeafSeq n V → ℝ) (W : X → MaskedState n V → ℝ) : ℝ :=
  ∫ t : X × MaskedState n V × LeafSeq n V, (W t.1 t.2.1 - tau t.1 t.2.2) ^ 2 ∂P

theorem mcRegressionLoss_def {n : ℕ} {X V : Type*}
    [MeasurableSpace (X × MaskedState n V × LeafSeq n V)]
    (P : Measure (X × MaskedState n V × LeafSeq n V))
    (tau : X → LeafSeq n V → ℝ) (W : X → MaskedState n V → ℝ) :
    mcRegressionLoss P tau W =
      ∫ t : X × MaskedState n V × LeafSeq n V,
        (W t.1 t.2.1 - tau t.1 t.2.2) ^ 2 ∂P := by rfl

private lemma measurable_prod_of_countable {X Z Y : Type*} [MeasurableSpace X]
    [Countable Z] [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace Y]
    {f : X × Z → Y} (hf : ∀ z, Measurable fun x ↦ f (x, z)) : Measurable f := by
  intro s hs
  have hpre : f ⁻¹' s = ⋃ z : Z, (Prod.fst ⁻¹' ((fun x ↦ f (x, z)) ⁻¹' s)) ∩
      (Prod.snd ⁻¹' ({z} : Set Z)) := by
    ext ⟨x, z⟩
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun z ↦
    ((hf z hs).preimage measurable_fst).inter ((measurableSet_singleton z).preimage measurable_snd)

private noncomputable def condLeafProb {n : ℕ} {X V : Type*} [Fintype V] [DecidableEq V]
    (piRef : X → LeafSeq n V → ℝ) (y : LeafSeq n V) (p : X × MaskedState n V) : ℝ :=
  if y ∈ compatCompletions p.2 then piRef p.1 y / refMass (piRef p.1) p.2 else 0

private lemma condLeafProb_nonneg {n : ℕ} {X V : Type*} [Fintype V] [DecidableEq V]
    {piRef : X → LeafSeq n V → ℝ} (hpi : ∀ x y, 0 ≤ piRef x y)
    (y : LeafSeq n V) (p : X × MaskedState n V) :
    0 ≤ condLeafProb piRef y p := by
  dsimp [condLeafProb]
  split_ifs
  · exact div_nonneg (hpi p.1 y) (refMass_nonneg (hpi p.1) p.2)
  · exact le_rfl

private lemma measurable_condLeafProb {n : ℕ} {X V : Type*} [MeasurableSpace X]
    [Fintype V] [DecidableEq V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef : X → LeafSeq n V → ℝ} (hpi_meas : ∀ y, Measurable fun x ↦ piRef x y)
    (y : LeafSeq n V) :
    Measurable (condLeafProb piRef y) := by
  refine measurable_prod_of_countable fun z ↦ ?_
  by_cases hy : y ∈ compatCompletions z
  · simp only [condLeafProb, hy, ↓reduceIte]
    have href : Measurable fun x ↦ refMass (piRef x) z := by
      simp_rw [refMass_def]
      exact Finset.measurable_sum (compatCompletions z) fun y' _ ↦ hpi_meas y'
    exact (hpi_meas y).div href
  · simp only [condLeafProb, hy, ↓reduceIte]
    exact measurable_const

private lemma sum_condLeafProb_eq_one {n : ℕ} {X V : Type*} [Fintype V] [DecidableEq V]
    {piRef : X → LeafSeq n V → ℝ} {p : X × MaskedState n V}
    (hp : p.2 ∈ reachableStates (piRef p.1)) :
    ∑ y : LeafSeq n V, condLeafProb piRef y p = 1 := by
  have hM : refMass (piRef p.1) p.2 ≠ 0 := (mem_reachableStates_iff.mp hp).ne'
  simp only [condLeafProb, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.sum_div, ← refMass_def]
  exact div_self hM

private lemma sum_condLeafProb_mul_tau {n : ℕ} {X V : Type*} [Fintype V] [DecidableEq V]
    {piRef tau : X → LeafSeq n V → ℝ} {p : X × MaskedState n V}
    (hp : p.2 ∈ reachableStates (piRef p.1)) :
    ∑ y : LeafSeq n V, condLeafProb piRef y p * tau p.1 y =
      idealValue (piRef p.1) (tau p.1) p.2 := by
  have hM : refMass (piRef p.1) p.2 ≠ 0 := (mem_reachableStates_iff.mp hp).ne'
  have hite : ∀ y : LeafSeq n V,
      condLeafProb piRef y p * tau p.1 y =
        if y ∈ compatCompletions p.2 then (piRef p.1 y * tau p.1 y) / refMass (piRef p.1) p.2
        else 0 := fun y ↦ by
    dsimp [condLeafProb]
    split_ifs <;> ring
  simp_rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.sum_div, ← tiltedMass_def, ← idealValue_eq_div hM]

private lemma regression_cond_formula {n : ℕ} {X V : Type*}
    [MeasurableSpace X] [Fintype V] [DecidableEq V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    [MeasurableSpace (LeafSeq n V)] [MeasurableSingletonClass (LeafSeq n V)]
    (P : Measure (X × MaskedState n V × LeafSeq n V))
    (piRef : X → LeafSeq n V → ℝ)
    (hpi_nn : ∀ x y, 0 ≤ piRef x y)
    (hpi_meas : ∀ y, Measurable fun x ↦ piRef x y)
    (hcons : ∀ (y : LeafSeq n V) (A : Set (X × MaskedState n V)), MeasurableSet A →
      P {t | (t.1, t.2.1) ∈ A ∧ t.2.2 = y} =
        ∫⁻ p in A, ENNReal.ofReal (condLeafProb piRef y p)
          ∂(P.map fun t ↦ (t.1, t.2.1)))
    (F : X × MaskedState n V → LeafSeq n V → ℝ)
    (hF_meas : ∀ y, AEStronglyMeasurable (fun p ↦ F p y) (P.map fun t ↦ (t.1, t.2.1)))
    (hF_int : Integrable (fun t : X × MaskedState n V × LeafSeq n V ↦ F (t.1, t.2.1) t.2.2) P) :
    (∀ y : LeafSeq n V,
      Integrable (fun p ↦ condLeafProb piRef y p * F p y) (P.map fun t ↦ (t.1, t.2.1))) ∧
    ∫ t, F (t.1, t.2.1) t.2.2 ∂P =
      ∫ p, (∑ y : LeafSeq n V, condLeafProb piRef y p * F p y) ∂(P.map fun t ↦ (t.1, t.2.1)) := by
  let πXZ : X × MaskedState n V × LeafSeq n V → X × MaskedState n V := fun t ↦ (t.1, t.2.1)
  have hπXZ : Measurable πXZ := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  let P_XZ : Measure (X × MaskedState n V) := P.map πXZ
  let qNN : LeafSeq n V → X × MaskedState n V → NNReal :=
    fun y p ↦ Real.toNNReal (condLeafProb piRef y p)
  have hqNN_meas : ∀ y, Measurable (qNN y) :=
    fun y ↦ (measurable_condLeafProb hpi_meas y).real_toNNReal
  have hqNN_coe : ∀ y p, ((qNN y p : NNReal) : ℝ) = condLeafProb piRef y p :=
    fun y p ↦ Real.coe_toNNReal _ (condLeafProb_nonneg hpi_nn y p)
  let S : LeafSeq n V → Set (X × MaskedState n V × LeafSeq n V) := fun y ↦ {t | t.2.2 = y}
  have hS_meas : ∀ y, MeasurableSet (S y) :=
    fun y ↦ (measurableSet_singleton y).preimage (measurable_snd.comp measurable_snd)
  have hmap_eq : ∀ y,
      (P.restrict (S y)).map πXZ = P_XZ.withDensity fun p ↦ (qNN y p : ENNReal) := fun y ↦ by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply hπXZ hA, Measure.restrict_apply (hπXZ hA), withDensity_apply _ hA]
    have hset : πXZ ⁻¹' A ∩ S y = {t | (t.1, t.2.1) ∈ A ∧ t.2.2 = y} := rfl
    rw [hset, hcons y A hA]
    rfl
  have hFy_wd : ∀ y, AEStronglyMeasurable (fun p ↦ F p y) ((P.restrict (S y)).map πXZ) :=
    fun y ↦ by
      rw [hmap_eq y]
      exact (hF_meas y).mono_ac (withDensity_absolutelyContinuous _ _)
  have hInt_y : ∀ y, Integrable (fun p ↦ condLeafProb piRef y p * F p y) P_XZ := fun y ↦ by
    have hF_restr : Integrable (fun t ↦ F (t.1, t.2.1) y) (P.restrict (S y)) := by
      refine hF_int.integrableOn.congr_fun_ae ?_
      filter_upwards [ae_restrict_mem (hS_meas y)] with t ht
      exact congrArg (F (t.1, t.2.1)) ht
    have hF_wd : Integrable (fun p ↦ F p y) (P_XZ.withDensity fun p ↦ (qNN y p : ENNReal)) := by
      rw [← hmap_eq y]
      exact (integrable_map_measure (hFy_wd y) hπXZ.aemeasurable).mpr hF_restr
    have hsmul : Integrable (fun p ↦ qNN y p • F p y) P_XZ :=
      (integrable_withDensity_iff_integrable_smul (hqNN_meas y)).mp hF_wd
    refine hsmul.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    simp [NNReal.smul_def, smul_eq_mul, hqNN_coe]
  refine ⟨hInt_y, ?_⟩
  let G : X × MaskedState n V × LeafSeq n V → ℝ := fun t ↦ F (t.1, t.2.1) t.2.2
  have hG_sum : G = fun t ↦ ∑ y : LeafSeq n V, (S y).indicator G t := by
    ext t
    rw [← Set.indicator_of_mem (show t ∈ S t.2.2 from rfl) G]
    exact (Finset.sum_eq_single t.2.2
      (fun y _ hne ↦ Set.indicator_of_notMem (fun hmem : t.2.2 = y ↦ hne hmem.symm) G)
      fun hm ↦ False.elim (hm (Finset.mem_univ _))).symm
  have hpiece : ∀ y : LeafSeq n V,
      ∫ t, (S y).indicator G t ∂P = ∫ p, condLeafProb piRef y p * F p y ∂P_XZ := fun y ↦ by
    rw [integral_indicator (hS_meas y)]
    have hcongr : ∫ t in S y, G t ∂P = ∫ t, F (t.1, t.2.1) y ∂(P.restrict (S y)) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (hS_meas y)] with t ht
      exact congrArg (F (t.1, t.2.1)) ht
    rw [hcongr, ← integral_map hπXZ.aemeasurable (hFy_wd y), hmap_eq y,
      integral_withDensity_eq_integral_smul (hqNN_meas y)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    simp [NNReal.smul_def, smul_eq_mul, hqNN_coe]
  calc ∫ t, G t ∂P
      = ∫ t, (∑ y : LeafSeq n V, (S y).indicator G t) ∂P := by
        conv_lhs => rw [hG_sum]
    _ = ∑ y : LeafSeq n V, ∫ t, (S y).indicator G t ∂P :=
        integral_finsetSum Finset.univ fun y _ ↦ hF_int.indicator (hS_meas y)
    _ = ∑ y : LeafSeq n V, ∫ p, condLeafProb piRef y p * F p y ∂P_XZ := by
        refine Finset.sum_congr rfl fun y _ ↦ hpiece y
    _ = ∫ p, (∑ y : LeafSeq n V, condLeafProb piRef y p * F p y) ∂P_XZ :=
        (integral_finsetSum Finset.univ fun y _ ↦ hInt_y y).symm

/-- **Proposition (`prop:mc_regression_recovers_value`)**: under a reference-consistent
population rollout law `P` over triples `(x, z, y)` on an arbitrary measurable context space `X`
(so `z ∈ Z_reach(x)` for `(P.map πXZ)`-almost every `(x, z)`, and
`P((x, z) ∈ A, Y = y) = ∫_{(x, z) ∈ A} π_ref(y | x, Y ∈ C(z)) d(P.map πXZ)`), `V*` minimizes
`L_reg` globally among `L²(P)` predictors, and any minimizer agrees with `V*` `P`-almost
everywhere. -/
theorem mc_regression_recovers_value {n : ℕ} {X V : Type*}
    [MeasurableSpace X] [Fintype V] [DecidableEq V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    [MeasurableSpace (LeafSeq n V)] [MeasurableSingletonClass (LeafSeq n V)]
    (P : Measure (X × MaskedState n V × LeafSeq n V))
    (piRef tau : X → LeafSeq n V → ℝ)
    (hpi_nn : ∀ x y, 0 ≤ piRef x y)
    (hpi_meas : ∀ y, Measurable fun x ↦ piRef x y)
    (htau_meas : ∀ y, Measurable fun x ↦ tau x y)
    (htau_l2 : Integrable (fun t : X × MaskedState n V × LeafSeq n V ↦ tau t.1 t.2.2 ^ 2) P)
    (hcons : ∀ (y : LeafSeq n V) (A : Set (X × MaskedState n V)), MeasurableSet A →
      P {t | (t.1, t.2.1) ∈ A ∧ t.2.2 = y} =
        ∫⁻ p in A, ENNReal.ofReal
          (if y ∈ compatCompletions p.2 then piRef p.1 y / refMass (piRef p.1) p.2 else 0)
          ∂(P.map fun t ↦ (t.1, t.2.1)))
    (hreach : ∀ᵐ p ∂(P.map fun t ↦ (t.1, t.2.1)), p.2 ∈ reachableStates (piRef p.1)) :
    let Vstar : X → MaskedState n V → ℝ := fun x z ↦ idealValue (piRef x) (tau x) z
    Measurable (fun p : X × MaskedState n V ↦ Vstar p.1 p.2) ∧
    Integrable (fun t : X × MaskedState n V × LeafSeq n V ↦
      (Vstar t.1 t.2.1 - tau t.1 t.2.2) ^ 2) P ∧
    (∀ W : X → MaskedState n V → ℝ,
      AEStronglyMeasurable (fun t : X × MaskedState n V × LeafSeq n V ↦ W t.1 t.2.1) P →
      Integrable
        (fun t : X × MaskedState n V × LeafSeq n V ↦ (W t.1 t.2.1 - tau t.1 t.2.2) ^ 2) P →
      mcRegressionLoss P tau Vstar ≤ mcRegressionLoss P tau W) ∧
    (∀ W : X → MaskedState n V → ℝ,
      AEStronglyMeasurable (fun t : X × MaskedState n V × LeafSeq n V ↦ W t.1 t.2.1) P →
      Integrable
        (fun t : X × MaskedState n V × LeafSeq n V ↦ (W t.1 t.2.1 - tau t.1 t.2.2) ^ 2) P →
      (mcRegressionLoss P tau W = mcRegressionLoss P tau Vstar ↔
        ∀ᵐ t ∂P, W t.1 t.2.1 = Vstar t.1 t.2.1)) := by
  classical
  intro Vstar
  let πXZ : X × MaskedState n V × LeafSeq n V → X × MaskedState n V := fun t ↦ (t.1, t.2.1)
  have hπXZ : Measurable πXZ := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  let P_XZ : Measure (X × MaskedState n V) := P.map πXZ
  have hcons' : ∀ (y : LeafSeq n V) (A : Set (X × MaskedState n V)), MeasurableSet A →
      P {t | (t.1, t.2.1) ∈ A ∧ t.2.2 = y} =
        ∫⁻ p in A, ENNReal.ofReal (condLeafProb piRef y p) ∂P_XZ := hcons
  have hVstar_meas : Measurable fun p : X × MaskedState n V ↦ Vstar p.1 p.2 := by
    refine measurable_prod_of_countable fun z ↦ ?_
    have href : Measurable fun x ↦ refMass (piRef x) z := by
      simp_rw [refMass_def]
      exact Finset.measurable_sum (compatCompletions z) fun y _ ↦ hpi_meas y
    have htilted : Measurable fun x ↦ tiltedMass (piRef x) (tau x) z := by
      simp_rw [tiltedMass_def]
      exact Finset.measurable_sum (compatCompletions z) fun y _ ↦ (hpi_meas y).mul (htau_meas y)
    have hdiv : Measurable fun x ↦ tiltedMass (piRef x) (tau x) z / refMass (piRef x) z :=
      htilted.div href
    have hzero : MeasurableSet {x : X | refMass (piRef x) z = 0} :=
      (measurableSet_singleton (0 : ℝ)).preimage href
    have hite : (fun x ↦ Vstar x z) =
        fun x ↦ if refMass (piRef x) z = 0 then (0 : ℝ)
          else tiltedMass (piRef x) (tau x) z / refMass (piRef x) z :=
      funext fun x ↦ idealValue_def _ _ _
    rw [hite]
    exact Measurable.ite hzero measurable_const hdiv
  have htau_prod_meas : Measurable fun t : X × MaskedState n V × LeafSeq n V ↦ tau t.1 t.2.2 := by
    let g : (X × MaskedState n V) × LeafSeq n V → ℝ := fun s ↦ tau s.1.1 s.2
    have hg : Measurable g := measurable_prod_of_countable fun y ↦ (htau_meas y).comp measurable_fst
    exact hg.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  have htau2_cond := regression_cond_formula P piRef hpi_nn hpi_meas hcons'
    (fun p y ↦ tau p.1 y ^ 2)
    (fun y ↦ (((htau_meas y).comp measurable_fst).pow_const 2).aestronglyMeasurable) htau_l2
  have hVstar_l2_xz : Integrable (fun p : X × MaskedState n V ↦ Vstar p.1 p.2 ^ 2) P_XZ := by
    refine Integrable.mono' (integrable_finsetSum Finset.univ fun y _ ↦ htau2_cond.1 y)
      (hVstar_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hreach] with p hp
    have h1 : ∑ y : LeafSeq n V, condLeafProb piRef y p = 1 := sum_condLeafProb_eq_one hp
    have h2 : ∑ y : LeafSeq n V, condLeafProb piRef y p * tau p.1 y = Vstar p.1 p.2 :=
      sum_condLeafProb_mul_tau hp
    have hdiff : 0 ≤ ∑ y : LeafSeq n V,
        condLeafProb piRef y p * (tau p.1 y - Vstar p.1 p.2) ^ 2 :=
      Finset.sum_nonneg fun y _ ↦ mul_nonneg (condLeafProb_nonneg hpi_nn y p) (sq_nonneg _)
    have hexpand : ∑ y : LeafSeq n V,
        condLeafProb piRef y p * (tau p.1 y - Vstar p.1 p.2) ^ 2 =
        (∑ y : LeafSeq n V, condLeafProb piRef y p * tau p.1 y ^ 2) - Vstar p.1 p.2 ^ 2 := by
      have hid : ∀ y : LeafSeq n V,
          condLeafProb piRef y p * (tau p.1 y - Vstar p.1 p.2) ^ 2 =
            condLeafProb piRef y p * tau p.1 y ^ 2 -
              2 * Vstar p.1 p.2 * (condLeafProb piRef y p * tau p.1 y) +
              Vstar p.1 p.2 ^ 2 * condLeafProb piRef y p := fun y ↦ by ring
      simp_rw [hid, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
      ring
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    linarith
  have hVstar_l2_P :
      Integrable (fun t : X × MaskedState n V × LeafSeq n V ↦ Vstar t.1 t.2.1 ^ 2) P :=
    hVstar_l2_xz.comp_measurable hπXZ
  have hVstar_loss_int : Integrable (fun t : X × MaskedState n V × LeafSeq n V ↦
      (Vstar t.1 t.2.1 - tau t.1 t.2.2) ^ 2) P := by
    refine Integrable.mono' ((hVstar_l2_P.const_mul 2).add (htau_l2.const_mul 2)) ?_ ?_
    · exact (((hVstar_meas.comp hπXZ).sub htau_prod_meas).pow_const 2).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (Vstar t.1 t.2.1 + tau t.1 t.2.2)]
  have hdecomp : ∀ W : X → MaskedState n V → ℝ,
      AEStronglyMeasurable (fun t : X × MaskedState n V × LeafSeq n V ↦ W t.1 t.2.1) P →
      Integrable (fun t : X × MaskedState n V × LeafSeq n V ↦ (W t.1 t.2.1 - tau t.1 t.2.2) ^ 2) P →
      Integrable (fun t : X × MaskedState n V × LeafSeq n V ↦
        (W t.1 t.2.1 - Vstar t.1 t.2.1) ^ 2) P ∧
      mcRegressionLoss P tau W = mcRegressionLoss P tau Vstar +
        ∫ t : X × MaskedState n V × LeafSeq n V, (W t.1 t.2.1 - Vstar t.1 t.2.1) ^ 2 ∂P :=
    fun W hW_meas_P hW_loss_int ↦ by
      have hW_l2_P :
          Integrable (fun t : X × MaskedState n V × LeafSeq n V ↦ W t.1 t.2.1 ^ 2) P := by
        refine Integrable.mono' ((hW_loss_int.const_mul 2).add (htau_l2.const_mul 2))
          (hW_meas_P.pow 2) (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (W t.1 t.2.1 - 2 * tau t.1 t.2.2)]
      have hDiff_l2_P : Integrable (fun t : X × MaskedState n V × LeafSeq n V ↦
          (W t.1 t.2.1 - Vstar t.1 t.2.1) ^ 2) P := by
        refine Integrable.mono' ((hW_l2_P.const_mul 2).add (hVstar_l2_P.const_mul 2)) ?_ ?_
        · exact ((hW_meas_P.sub (hVstar_meas.comp hπXZ).aestronglyMeasurable).pow 2)
        · refine Filter.Eventually.of_forall fun t ↦ ?_
          dsimp only [Pi.add_apply]
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [sq_nonneg (W t.1 t.2.1 + Vstar t.1 t.2.1)]
      have hCross_int_P : Integrable (fun t : X × MaskedState n V × LeafSeq n V ↦
          (W t.1 t.2.1 - Vstar t.1 t.2.1) * (Vstar t.1 t.2.1 - tau t.1 t.2.2)) P := by
        refine Integrable.mono' (hDiff_l2_P.add hVstar_loss_int) ?_ ?_
        · exact (hW_meas_P.sub (hVstar_meas.comp hπXZ).aestronglyMeasurable).mul
            ((hVstar_meas.comp hπXZ).aestronglyMeasurable.sub htau_prod_meas.aestronglyMeasurable)
        · refine Filter.Eventually.of_forall fun t ↦ ?_
          dsimp only [Pi.add_apply]
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> nlinarith [sq_nonneg ((W t.1 t.2.1 - Vstar t.1 t.2.1) +
            (Vstar t.1 t.2.1 - tau t.1 t.2.2)), sq_nonneg ((W t.1 t.2.1 - Vstar t.1 t.2.1) -
            (Vstar t.1 t.2.1 - tau t.1 t.2.2))]
      have hW_meas_xz : AEStronglyMeasurable (fun p : X × MaskedState n V ↦ W p.1 p.2) P_XZ := by
        let f := hW_meas_P.mk (fun t : X × MaskedState n V × LeafSeq n V ↦ W t.1 t.2.1)
        have hf_sm : StronglyMeasurable f := hW_meas_P.stronglyMeasurable_mk
        have hnull : P {t : X × MaskedState n V × LeafSeq n V | W t.1 t.2.1 ≠ f t} = 0 :=
          ae_iff.mp hW_meas_P.ae_eq_mk
        obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull
        have hNy_ae : ∀ᵐ p ∂P_XZ, ∀ y : LeafSeq n V,
            (p.1, p.2, y) ∈ N → condLeafProb piRef y p = 0 := by
          rw [ae_all_iff]
          intro y
          let Ny : Set (X × MaskedState n V) := {p | (p.1, p.2, y) ∈ N}
          have hNy_meas : MeasurableSet Ny :=
            hN_meas.preimage (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
          have hP_Ny : P {t | (t.1, t.2.1) ∈ Ny ∧ t.2.2 = y} = 0 := by
            refine measure_mono_null (fun t ht ↦ ?_) hN_zero
            have ht1 : (t.1, t.2.1, y) ∈ N := ht.1
            rw [← ht.2] at ht1
            exact ht1
          have hlint0 : ∫⁻ p in Ny, ENNReal.ofReal (condLeafProb piRef y p) ∂P_XZ = 0 := by
            rw [← hcons' y Ny hNy_meas, hP_Ny]
          have hae0 : ∀ᵐ p ∂(P_XZ.restrict Ny),
              ENNReal.ofReal (condLeafProb piRef y p) = 0 :=
            (lintegral_eq_zero_iff (measurable_condLeafProb hpi_meas y).ennreal_ofReal).mp hlint0
          filter_upwards [ae_imp_of_ae_restrict hae0] with p hp hpNy
          exact le_antisymm (ENNReal.ofReal_eq_zero.mp (hp hpNy))
            (condLeafProb_nonneg hpi_nn y p)
        let g : X × MaskedState n V → ℝ := fun p ↦
          ∑ y : LeafSeq n V, condLeafProb piRef y p * f (p.1, p.2, y)
        have hg_meas : Measurable g := by
          refine Finset.measurable_sum Finset.univ fun y _ ↦ ?_
          exact (measurable_condLeafProb hpi_meas y).mul
            (hf_sm.measurable.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
        refine ⟨g, hg_meas.stronglyMeasurable, ?_⟩
        filter_upwards [hreach, hNy_ae] with p hp hNy
        have hterm : ∀ y : LeafSeq n V,
            condLeafProb piRef y p * W p.1 p.2 = condLeafProb piRef y p * f (p.1, p.2, y) := by
          intro y
          by_cases hq : condLeafProb piRef y p = 0
          · simp [hq]
          · have hnotN : (p.1, p.2, y) ∉ N := fun hmem ↦ hq (hNy y hmem)
            have heq : W p.1 p.2 = f (p.1, p.2, y) := by
              by_contra hne
              exact hnotN (hN_sub hne)
            rw [heq]
        calc W p.1 p.2 = (∑ y : LeafSeq n V, condLeafProb piRef y p) * W p.1 p.2 := by
              rw [sum_condLeafProb_eq_one hp, one_mul]
          _ = ∑ y : LeafSeq n V, condLeafProb piRef y p * W p.1 p.2 := Finset.sum_mul ..
          _ = ∑ y : LeafSeq n V, condLeafProb piRef y p * f (p.1, p.2, y) :=
              Finset.sum_congr rfl fun y _ ↦ hterm y
      have hCross_formula := regression_cond_formula P piRef hpi_nn hpi_meas hcons'
        (fun p y ↦ (W p.1 p.2 - Vstar p.1 p.2) * (Vstar p.1 p.2 - tau p.1 y))
        (fun y ↦ (hW_meas_xz.sub hVstar_meas.aestronglyMeasurable).mul
          (hVstar_meas.aestronglyMeasurable.sub
            ((htau_meas y).comp measurable_fst).aestronglyMeasurable))
        hCross_int_P
      have hCross_zero : ∫ t : X × MaskedState n V × LeafSeq n V,
          (W t.1 t.2.1 - Vstar t.1 t.2.1) * (Vstar t.1 t.2.1 - tau t.1 t.2.2) ∂P = 0 := by
        rw [hCross_formula.2]
        trans ∫ _ : X × MaskedState n V, (0 : ℝ) ∂P_XZ
        · refine integral_congr_ae ?_
          filter_upwards [hreach] with p hp
          have hsum_id : ∑ y : LeafSeq n V,
              condLeafProb piRef y p * ((W p.1 p.2 - Vstar p.1 p.2) * (Vstar p.1 p.2 - tau p.1 y)) =
              (W p.1 p.2 - Vstar p.1 p.2) *
                ((∑ y : LeafSeq n V, condLeafProb piRef y p) * Vstar p.1 p.2 -
                  ∑ y : LeafSeq n V, condLeafProb piRef y p * tau p.1 y) := by
            have hid : ∀ y : LeafSeq n V,
                condLeafProb piRef y p *
                    ((W p.1 p.2 - Vstar p.1 p.2) * (Vstar p.1 p.2 - tau p.1 y)) =
                  (W p.1 p.2 - Vstar p.1 p.2) *
                    (condLeafProb piRef y p * Vstar p.1 p.2 - condLeafProb piRef y p * tau p.1 y) :=
              fun y ↦ by ring
            simp_rw [hid, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
          rw [hsum_id, sum_condLeafProb_eq_one hp, one_mul, sum_condLeafProb_mul_tau hp, sub_self,
            mul_zero]
        · simp only [integral_zero]
      refine ⟨hDiff_l2_P, ?_⟩
      have hsplit : (fun t : X × MaskedState n V × LeafSeq n V ↦
          (W t.1 t.2.1 - tau t.1 t.2.2) ^ 2) =
          fun t ↦ ((Vstar t.1 t.2.1 - tau t.1 t.2.2) ^ 2 + (W t.1 t.2.1 - Vstar t.1 t.2.1) ^ 2) +
            2 * ((W t.1 t.2.1 - Vstar t.1 t.2.1) * (Vstar t.1 t.2.1 - tau t.1 t.2.2)) := by
        ext t
        ring
      have hSum_int : Integrable (fun t : X × MaskedState n V × LeafSeq n V ↦
          (Vstar t.1 t.2.1 - tau t.1 t.2.2) ^ 2 + (W t.1 t.2.1 - Vstar t.1 t.2.1) ^ 2) P :=
        hVstar_loss_int.add hDiff_l2_P
      rw [mcRegressionLoss_def, mcRegressionLoss_def, hsplit,
        integral_add hSum_int (hCross_int_P.const_mul 2),
        integral_add hVstar_loss_int hDiff_l2_P, integral_const_mul, hCross_zero, mul_zero,
        add_zero]
  refine ⟨hVstar_meas, hVstar_loss_int, fun W hW_meas hW_int ↦ ?_, fun W hW_meas hW_int ↦ ?_⟩
  · rw [(hdecomp W hW_meas hW_int).2]
    exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)
  · obtain ⟨hDiff_int, heq⟩ := hdecomp W hW_meas hW_int
    rw [heq, add_eq_left, integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hDiff_int]
    constructor
    · intro h
      filter_upwards [h] with t ht
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ht)
    · intro h
      filter_upwards [h] with t ht
      simp [ht]

/-- Specialized corollary of `mc_regression_recovers_value` when the context space `X` is finite
with measurable singletons: atom-level reference consistency and positive-marginal reachability
recover `V*` as the unique `P`-a.e. global minimizer over all `W : X → MaskedState n V → ℝ`. -/
theorem mc_regression_recovers_value_of_finite {n : ℕ} {X V : Type*}
    [Finite X] [Fintype V] [DecidableEq V]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    [MeasurableSpace (LeafSeq n V)] [MeasurableSingletonClass (LeafSeq n V)]
    (P : Measure (X × MaskedState n V × LeafSeq n V)) [IsFiniteMeasure P]
    (piRef tau : X → LeafSeq n V → ℝ)
    (hpi_nn : ∀ x y, 0 ≤ piRef x y)
    (hcons : ∀ x z y,
      P.real {(x, z, y)} =
        (∑ y' : LeafSeq n V, P.real {(x, z, y')}) *
          if y ∈ compatCompletions z then piRef x y / refMass (piRef x) z else 0)
    (hreach : ∀ x z, 0 < ∑ y' : LeafSeq n V, P.real {(x, z, y')} →
      z ∈ reachableStates (piRef x)) :
    let Vstar : X → MaskedState n V → ℝ := fun x z ↦ idealValue (piRef x) (tau x) z
    (∀ W : X → MaskedState n V → ℝ,
      mcRegressionLoss P tau Vstar ≤ mcRegressionLoss P tau W) ∧
    (∀ W : X → MaskedState n V → ℝ,
      mcRegressionLoss P tau W = mcRegressionLoss P tau Vstar ↔
        ∀ᵐ t ∂P, W t.1 t.2.1 = Vstar t.1 t.2.1) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  let πXZ : X × MaskedState n V × LeafSeq n V → X × MaskedState n V := fun t ↦ (t.1, t.2.1)
  have hπXZ : Measurable πXZ := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  let P_XZ : Measure (X × MaskedState n V) := P.map πXZ
  have hP_XZ_singleton : ∀ p : X × MaskedState n V,
      P_XZ {p} = ∑ y' : LeafSeq n V, P {(p.1, p.2, y')} := fun p ↦ by
    rw [Measure.map_apply hπXZ (measurableSet_singleton p)]
    have hpre : πXZ ⁻¹' {p} = ⋃ y' ∈ (Finset.univ : Finset (LeafSeq n V)), {(p.1, p.2, y')} := by
      ext ⟨x, z, y'⟩
      constructor
      · intro h
        exact Set.mem_iUnion₂.mpr ⟨y', Finset.mem_univ _, by rw [← h]; rfl⟩
      · intro h
        obtain ⟨_, _, hmem⟩ := Set.mem_iUnion₂.mp h
        rw [Set.mem_singleton_iff] at hmem
        exact Prod.ext (Prod.mk.inj hmem).1 (Prod.mk.inj (Prod.mk.inj hmem).2).1
    rw [hpre]
    exact measure_biUnion_finset
      (fun a _ b _ hne ↦ Set.disjoint_singleton.mpr fun h ↦ hne (congrArg (fun t ↦ t.2.2) h))
      fun y' _ ↦ measurableSet_singleton (p.1, p.2, y')
  have hP_XZ_real : ∀ p : X × MaskedState n V,
      (P_XZ {p}).toReal = ∑ y' : LeafSeq n V, P.real {(p.1, p.2, y')} := fun p ↦ by
    rw [hP_XZ_singleton p, ENNReal.toReal_sum fun y' _ ↦ measure_ne_top P _]
    rfl
  have hcons_meas : ∀ (y : LeafSeq n V) (A : Set (X × MaskedState n V)), MeasurableSet A →
      P {t | (t.1, t.2.1) ∈ A ∧ t.2.2 = y} =
        ∫⁻ p in A, ENNReal.ofReal
          (if y ∈ compatCompletions p.2 then piRef p.1 y / refMass (piRef p.1) p.2 else 0)
          ∂P_XZ := fun y A _ ↦ by
    let F : Finset (X × MaskedState n V) := A.toFinset
    have hF : (F : Set (X × MaskedState n V)) = A := by simp [F]
    have hset : {t : X × MaskedState n V × LeafSeq n V | (t.1, t.2.1) ∈ A ∧ t.2.2 = y} =
        ⋃ p ∈ F, {(p.1, p.2, y)} := by
      ext ⟨x, z, y'⟩
      simp [F, Prod.ext_iff]
    have hU : P (⋃ p ∈ F, {(p.1, p.2, y)}) = ∑ p ∈ F, P {(p.1, p.2, y)} :=
      measure_biUnion_finset
        (fun a _ b _ hne ↦ Set.disjoint_singleton.mpr fun h ↦
          hne (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1))
        fun p _ ↦ measurableSet_singleton _
    rw [hset, hU, ← hF, lintegral_finset]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top P {(p.1, p.2, y)}), ← Measure.real_def,
      hcons p.1 p.2 y, ← hP_XZ_real p, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top P_XZ {p}), mul_comm]
  have hreach_ae : ∀ᵐ p ∂P_XZ, p.2 ∈ reachableStates (piRef p.1) := by
    rw [ae_iff]
    let S : Finset (X × MaskedState n V) :=
      Finset.univ.filter fun p ↦ p.2 ∉ reachableStates (piRef p.1)
    have hset : {p : X × MaskedState n V | ¬ p.2 ∈ reachableStates (piRef p.1)} =
        ⋃ p ∈ S, {p} := by
      ext p
      simp [S]
    rw [hset, measure_biUnion_finset (fun a _ b _ hne ↦ Set.disjoint_singleton.mpr hne)
      fun p _ ↦ measurableSet_singleton p]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hnot : p.2 ∉ reachableStates (piRef p.1) := (Finset.mem_filter.mp hp).2
    have hsum0 : ∑ y' : LeafSeq n V, P.real {(p.1, p.2, y')} = 0 := by
      by_contra hne
      have hpos : 0 < ∑ y' : LeafSeq n V, P.real {(p.1, p.2, y')} :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Ne.symm hne)
      exact hnot (hreach p.1 p.2 hpos)
    rw [← hP_XZ_real p, ENNReal.toReal_eq_zero_iff] at hsum0
    exact hsum0.resolve_right (measure_ne_top P_XZ {p})
  have hmain := mc_regression_recovers_value P piRef tau hpi_nn
    (fun y ↦ Measurable.of_discrete) (fun y ↦ Measurable.of_discrete) Integrable.of_finite
    hcons_meas hreach_ae
  exact ⟨fun W ↦ hmain.2.2.1 W StronglyMeasurable.of_discrete.aestronglyMeasurable
      Integrable.of_finite,
    fun W ↦ hmain.2.2.2 W StronglyMeasurable.of_discrete.aestronglyMeasurable
      Integrable.of_finite⟩

end Regression

end Papers.arxiv_2606_28301
