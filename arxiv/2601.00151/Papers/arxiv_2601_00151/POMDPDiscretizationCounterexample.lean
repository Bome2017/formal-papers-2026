module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Devran Kara, "Reinforcement Learning
   with Function Approximation for Non-Markov Processes", arXiv:2601.00151 (v1),
   https://arxiv.org/abs/2601.00151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00151.POMDPDiscretization

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# Counterexample for Theorem 4 Part 2 (Section 4.5)

Constructs the concrete finite-action compact-observation POMDP counterexample
`exists_counterexample_thm4_part2` satisfying all hypotheses of Assumption 9 (`IsPartialQAssump`),
with normalized reference measure $\lambda_{\mathds{Y}}(\mathds{Y}) = 1$, $M = 1$ observation bin
$B_0 = \mathds{Y} = [0, 1]$ of diameter $L_{\mathds{Y}} = 1$, Lipschitz density
$g(0, y) = 2(1 - y)$, $g(1, y) = 2y$ ($\alpha_{\mathds{Y}} = 2$), memory $N = 0$,
$\|c\|_\infty = 1$, $\beta = 1/100$, and $\mu_0 = \pi_X$ so $\hat{L}_t = 0$ for all $t$, yet
$\mathbb{E}[|J_\beta(Z_0, \gamma^N) - J_\beta^*(Z_0)|] \ge \frac{1}{4(1 - \beta)} >
\frac{2\beta}{(1 - \beta)^2}$, refuting the published Theorem 4 Part 2 upper bound of
`arXiv:2601.00151v1` Section 4.5 under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_00151.exists_counterexample_thm4_part2`: concrete POMDP counterexample
  refuting the published Theorem 4 Part 2 bound in `arXiv:2601.00151v1`.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 4.5,
  Theorem 4 Part 2.

## Formalization notes

Refutes the unnormalized and missing-$t=0$ bound in Section 4.5 Theorem 4 Part 2; see
`POMDPDiscretizationPerturb` for the sharp repaired bounds and
`Papers/arxiv_2601_00151/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped ENNReal NNReal Interval

section CounterexampleHelpers

private abbrev UnitIcc : Type := Set.Icc (0 : ℝ) 1

private noncomputable def unitIccMeasure : Measure UnitIcc :=
  Measure.comap Subtype.val (volume.restrict (Set.Icc (0 : ℝ) 1))

private lemma map_val_unitIccMeasure :
    unitIccMeasure.map Subtype.val = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  have hme : MeasurableEmbedding (Subtype.val : UnitIcc → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  rw [unitIccMeasure, hme.map_comap, Subtype.range_val,
    Measure.restrict_restrict measurableSet_Icc, Set.inter_self]

private instance instIsProbabilityMeasure_unitIccMeasure :
    IsProbabilityMeasure unitIccMeasure := by
  refine ⟨?_⟩
  have h0 : (Set.univ : Set UnitIcc) = Subtype.val ⁻¹' Set.Icc 0 1 := by ext y; simp
  rw [h0, ← Measure.map_apply measurable_subtype_coe measurableSet_Icc, map_val_unitIccMeasure,
    Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one]

private lemma integral_unitIccMeasure (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ y : UnitIcc, f y.1 ∂unitIccMeasure = ∫ t in (0 : ℝ)..1, f t := by
  rw [← integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable,
    map_val_unitIccMeasure, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]

private lemma integral_unitIccMeasure_two_mul :
    ∫ y : UnitIcc, 2 * y.1 ∂unitIccMeasure = 1 := by
  rw [integral_unitIccMeasure (fun t : ℝ ↦ 2 * t) (by fun_prop),
    intervalIntegral.integral_const_mul, integral_id]
  norm_num

private lemma integral_unitIccMeasure_one_sub :
    ∫ y : UnitIcc, 2 * (1 - y.1) ∂unitIccMeasure = 1 := by
  have hi : Integrable (fun y : UnitIcc ↦ 2 * y.1) unitIccMeasure :=
    Integrable.of_bound (by fun_prop : Measurable fun y : UnitIcc ↦ 2 * y.1).aestronglyMeasurable
      2 (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [y.2.1])]
        linarith [y.2.2])
  rw [show (fun y : UnitIcc ↦ 2 * (1 - y.1)) = fun y ↦ 2 - 2 * y.1 by ext y; ring,
    integral_sub (integrable_const 2) hi, integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_unitIccMeasure_two_mul]
  norm_num

private lemma integral_unitIccMeasure_id :
    ∫ y : UnitIcc, y.1 ∂unitIccMeasure = 1 / 2 := by
  rw [show (fun y : UnitIcc ↦ y.1) = fun y ↦ (1 / 2 : ℝ) * (2 * y.1) by ext y; ring,
    integral_const_mul, integral_unitIccMeasure_two_mul, mul_one]

private lemma integral_unitIccMeasure_min :
    ∫ y : UnitIcc, min y.1 (1 - y.1) ∂unitIccMeasure = 1 / 4 := by
  rw [integral_unitIccMeasure (fun t : ℝ ↦ min t (1 - t))
    (measurable_id.min (measurable_const.sub measurable_id))]
  let f : ℝ → ℝ := fun t ↦ min t (1 - t)
  have hci1 : IntervalIntegrable f volume 0 (1 / 2) :=
    (continuous_id.min (continuous_const.sub continuous_id)).intervalIntegrable 0 (1 / 2)
  have hci2 : IntervalIntegrable f volume (1 / 2) 1 :=
    (continuous_id.min (continuous_const.sub continuous_id)).intervalIntegrable (1 / 2) 1
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hci1 hci2).symm
  have h1 : ∫ t in (0 : ℝ)..1 / 2, f t = ∫ t in (0 : ℝ)..1 / 2, t :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at ht; exact min_eq_left (by linarith [ht.1, ht.2])
  have h2 : ∫ t in (1 / 2 : ℝ)..1, f t = ∫ t in (1 / 2 : ℝ)..1, (1 - t) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at ht; exact min_eq_right (by linarith [ht.1, ht.2])
  have h2' : ∫ t in (1 / 2 : ℝ)..1, (1 - t) =
      (∫ _ in (1 / 2 : ℝ)..1, (1 : ℝ)) - ∫ t in (1 / 2 : ℝ)..1, t :=
    intervalIntegral.integral_sub intervalIntegrable_const (continuous_id.intervalIntegrable _ _)
  rw [show (fun t : ℝ ↦ min t (1 - t)) = f from rfl, hsplit, h1, h2, h2',
    intervalIntegral.integral_const, integral_id, integral_id]
  norm_num

private noncomputable def halfProbFin2 : ProbabilityMeasure (Fin 2) :=
  ⟨(1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1,
    ⟨by simp [smul_eq_mul, ENNReal.inv_two_add_inv_two]⟩⟩

private lemma halfProbFin2_toMeasure :
    (halfProbFin2 : Measure (Fin 2)) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := rfl

private lemma measure_fin2_eq_of_apply_zero {μ ν : Measure (Fin 2)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h0 : μ {0} = ν {0}) : μ = ν := by
  have hu : ({0} : Set (Fin 2))ᶜ = {1} := by ext y; fin_cases y <;> simp
  have hsumμ := prob_add_prob_compl (μ := μ) (measurableSet_singleton (0 : Fin 2))
  have hsumν := prob_add_prob_compl (μ := ν) (measurableSet_singleton (0 : Fin 2))
  rw [hu, h0] at hsumμ; rw [hu] at hsumν
  have h1 : μ {1} = ν {1} :=
    (ENNReal.add_right_inj (measure_ne_top ν {0})).mp (hsumμ.trans hsumν.symm)
  ext s _
  by_cases hs0 : (0 : Fin 2) ∈ s <;> by_cases hs1 : (1 : Fin 2) ∈ s
  · have hs : s = Set.univ := by ext y; fin_cases y <;> simp [hs0, hs1]
    rw [hs, measure_univ, measure_univ]
  · have hs : s = {0} := by ext y; fin_cases y <;> simp [hs0, hs1]
    rw [hs, h0]
  · have hs : s = {1} := by ext y; fin_cases y <;> simp [hs0, hs1]
    rw [hs, h1]
  · have hs : s = ∅ := by ext y; fin_cases y <;> simp [hs0, hs1]
    rw [hs, measure_empty, measure_empty]

private lemma probFin2_eq_half_iff (μ : ProbabilityMeasure (Fin 2)) :
    μ = halfProbFin2 ↔ (μ : Measure (Fin 2)) {0} = 1 / 2 :=
  ⟨fun h ↦ by subst h; simp [halfProbFin2_toMeasure], fun h0 ↦
    Subtype.ext (@measure_fin2_eq_of_apply_zero (μ : Measure (Fin 2))
      (halfProbFin2 : Measure (Fin 2)) μ.prop halfProbFin2.prop
      (by simpa [halfProbFin2_toMeasure] using h0))⟩

private lemma measurableSet_eq_halfProbFin2 :
    MeasurableSet ({halfProbFin2} : Set (ProbabilityMeasure (Fin 2))) := by
  rw [show ({halfProbFin2} : Set (ProbabilityMeasure (Fin 2))) =
      (fun μ : ProbabilityMeasure (Fin 2) ↦ (μ : Measure (Fin 2)) {0}) ⁻¹' {1 / 2} by
    ext μ; simp [probFin2_eq_half_iff] ]
  exact (measurableSet_singleton _).preimage
    ((Measure.measurable_coe (measurableSet_singleton 0)).comp measurable_subtype_coe)

private lemma const_kernel_pow_apply {E : Type*} [MeasurableSpace E] (π : Measure E)
    [IsProbabilityMeasure π] (n : ℕ) (hn : 1 ≤ n) (x : E) :
    ((Kernel.const E π) ^ n) x = π := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  clear hn
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change ((Kernel.const E π) ∘ₖ ((Kernel.const E π) ^ (k + 1))) x = π
    rw [Kernel.comp_apply]
    ext A hA
    rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
    have hcon : ∀ y : E, (Kernel.const E π y) A = π A := fun y ↦ by simp
    simp_rw [hcon, lintegral_const, measure_univ, mul_one]

private noncomputable def cexDensity (x : Fin 2) (y : UnitIcc) : ℝ :=
  if x = 0 then 2 * (1 - y.1) else 2 * y.1

private lemma cexDensity_nonneg (x : Fin 2) (y : UnitIcc) : 0 ≤ cexDensity x y := by
  fin_cases x <;> simp [cexDensity]
  · linarith [y.2.2]
  · linarith [y.2.1]

private lemma cexDensity_meas : Measurable (Function.uncurry cexDensity) :=
  Measurable.ite (measurableSet_eq.preimage measurable_fst)
    (measurable_const.mul (measurable_const.sub (measurable_subtype_coe.comp measurable_snd)))
    (measurable_const.mul (measurable_subtype_coe.comp measurable_snd))

private lemma cexDensity_int (x : Fin 2) : Integrable (cexDensity x) unitIccMeasure :=
  Integrable.of_bound (cexDensity_meas.comp measurable_prodMk_left).aestronglyMeasurable 2
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (cexDensity_nonneg x y)]
      fin_cases x <;> simp [cexDensity]
      · linarith [y.2.1]
      · linarith [y.2.2])

private lemma cexDensity_integral_eq_one (x : Fin 2) :
    ∫ y, cexDensity x y ∂unitIccMeasure = 1 := by
  fin_cases x <;> dsimp [cexDensity]
  · exact integral_unitIccMeasure_one_sub
  · exact integral_unitIccMeasure_two_mul

private noncomputable def cexObsKernel : Kernel (Fin 2) UnitIcc :=
  let : IsFiniteKernel (Kernel.const (Fin 2) unitIccMeasure) := ⟨⟨1, ENNReal.one_lt_top, fun _ ↦ by
    simp⟩⟩
  Kernel.withDensity (Kernel.const (Fin 2) unitIccMeasure)
    (fun x y ↦ ENNReal.ofReal (cexDensity x y))

private lemma cexObsKernel_apply (x : Fin 2) :
    cexObsKernel x = unitIccMeasure.withDensity (fun y ↦ ENNReal.ofReal (cexDensity x y)) := by
  have hm : Measurable (Function.uncurry fun x' y' ↦ ENNReal.ofReal (cexDensity x' y')) :=
    ENNReal.measurable_ofReal.comp cexDensity_meas
  let : IsFiniteKernel (Kernel.const (Fin 2) unitIccMeasure) := ⟨⟨1, ENNReal.one_lt_top, fun _ ↦ by
    simp⟩⟩
  rw [cexObsKernel, Kernel.withDensity_apply _ hm, Kernel.const_apply]

private instance instIsMarkovKernel_cexObsKernel : IsMarkovKernel cexObsKernel := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [cexObsKernel_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (cexDensity_int x)
      (ae_of_all _ (cexDensity_nonneg x)), cexDensity_integral_eq_one x, ENNReal.ofReal_one]

private noncomputable def cexPOMDP : POMDP (Fin 2) UnitIcc (Fin 2) where
  T := Kernel.const (Fin 2 × Fin 2) (halfProbFin2 : Measure (Fin 2))
  O := cexObsKernel
  c x u := if x = u then 0 else 1
  measurable_c := measurable_of_countable _
  β := 1 / 100
  hβ_nonneg := by norm_num
  hβ_lt_one := by norm_num

private lemma cexPOMDP_O_bind_half :
    cexPOMDP.O ∘ₘ (halfProbFin2 : Measure (Fin 2)) = unitIccMeasure := by
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
  change ∫⁻ x, cexObsKernel x A ∂(halfProbFin2 : Measure (Fin 2)) = unitIccMeasure A
  rw [halfProbFin2_toMeasure, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' 0 (cexObsKernel.measurable_coe hA),
    lintegral_dirac' 1 (cexObsKernel.measurable_coe hA),
    cexObsKernel_apply 0, cexObsKernel_apply 1,
    withDensity_apply _ hA, withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal (cexDensity_int 0).integrableOn
      (ae_of_all _ (cexDensity_nonneg 0)),
    ← ofReal_integral_eq_lintegral_ofReal (cexDensity_int 1).integrableOn
      (ae_of_all _ (cexDensity_nonneg 1)),
    show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
    smul_eq_mul, smul_eq_mul,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (integral_nonneg fun y ↦ cexDensity_nonneg 0 y))
      (mul_nonneg (by norm_num) (integral_nonneg fun y ↦ cexDensity_nonneg 1 y)),
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((cexDensity_int 0).integrableOn.const_mul _)
      ((cexDensity_int 1).integrableOn.const_mul _)]
  have hsum : (∫ y in A, ((1 / 2 : ℝ) * cexDensity 0 y + (1 / 2 : ℝ) * cexDensity 1 y)
      ∂unitIccMeasure) = unitIccMeasure.real A := by
    have h1 : ∀ y : UnitIcc, (1 / 2 : ℝ) * cexDensity 0 y + (1 / 2 : ℝ) * cexDensity 1 y = 1 :=
      fun y ↦ by simp [cexDensity]
    simp_rw [h1, setIntegral_const, smul_eq_mul, mul_one]
  rw [hsum, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private noncomputable def cexB : Fin 1 → Set UnitIcc := fun _ ↦ Set.univ

private lemma cexB_part : IsMeasurablePartition cexB :=
  isMeasurablePartition_iff.mpr ⟨fun _ ↦ MeasurableSet.univ, fun i j hij ↦ by
    fin_cases i; fin_cases j; exact absurd rfl hij, by ext y; simp [cexB]⟩

private noncomputable def cexPiAug : Measure (FinMemHistory UnitIcc (Fin 2) 0 × Fin 2 × Fin 2) :=
  ((((halfProbFin2 : Measure (Fin 2)) ⊗ₘ cexObsKernel).map
      fun p : Fin 2 × UnitIcc ↦ ((fun _ : Fin 1 ↦ p.2, Fin.elim0), p.1)) ⊗ₘ
    Kernel.const (FinMemHistory UnitIcc (Fin 2) 0 × Fin 2) (halfProbFin2 : Measure (Fin 2))).map
    fun q ↦ (q.1.1, (q.1.2, q.2))

private instance instIsProbabilityMeasure_cexPiAug : IsProbabilityMeasure cexPiAug := by
  rw [cexPiAug]; exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private noncomputable def cexGammaExp : Kernel (FinMemHistory UnitIcc (Fin 2) 0) (Fin 2) :=
  Kernel.const _ (halfProbFin2 : Measure (Fin 2))

private instance instIsMarkovKernel_cexGammaExp : IsMarkovKernel cexGammaExp := by
  rw [cexGammaExp]; infer_instance

private lemma cex_augFinMemKernel_eq_const :
    augFinMemKernel cexPOMDP 0 cexGammaExp = Kernel.const _ cexPiAug := by
  ext e A hA
  have hm_out : Measurable fun q : (FinMemHistory UnitIcc (Fin 2) 0 × Fin 2) × Fin 2 ↦
      (q.1.1, (q.1.2, q.2)) := by fun_prop
  have hm1 : Measurable fun q : (FinMemHistory UnitIcc (Fin 2) 0 × Fin 2 × Fin 2) ×
      (Fin 2 × UnitIcc) ↦ (shiftHistory q.1.1 q.1.2.2 q.2.2, q.2.1) :=
    (measurable_shiftHistory.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_snd)))).prodMk (measurable_fst.comp measurable_snd)
  have hst : ((stateObsStepKernel cexPOMDP).comap
      (fun p : FinMemHistory UnitIcc (Fin 2) 0 × Fin 2 × Fin 2 ↦ (p.2.1, p.2.2)) (by fun_prop) e) =
      (halfProbFin2 : Measure (Fin 2)) ⊗ₘ cexObsKernel := by
    ext B hB
    rw [Kernel.comap_apply, stateObsStepKernel_def, Kernel.comp_apply' _ _ _ hB,
      Measure.compProd_apply hB]
    change ∫⁻ x', ((Kernel.id ×ₖ cexObsKernel) x') B ∂(halfProbFin2 : Measure (Fin 2)) = _
    refine lintegral_congr_ae (.of_forall fun x' ↦ ?_)
    dsimp only
    rw [Kernel.id_prod_apply' cexObsKernel x' hB]
  have hsh : ∀ y' : UnitIcc, shiftHistory e.1 e.2.2 y' = (fun _ : Fin 1 ↦ y', Fin.elim0) :=
    fun y' ↦ by
      rw [shiftHistory_def]
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ Fin.elim0 i)
      fin_cases i; simp [Fin.tail, Fin.snoc]
  have hnext : (((Kernel.id ×ₖ (stateObsStepKernel cexPOMDP).comap
      (fun p : FinMemHistory UnitIcc (Fin 2) 0 × Fin 2 × Fin 2 ↦ (p.2.1, p.2.2)) (by fun_prop)).map
      fun q ↦ (shiftHistory q.1.1 q.1.2.2 q.2.2, q.2.1)) e) =
      ((halfProbFin2 : Measure (Fin 2)) ⊗ₘ cexObsKernel).map
        fun p : Fin 2 × UnitIcc ↦ ((fun _ : Fin 1 ↦ p.2, Fin.elim0), p.1) := by
    rw [Kernel.map_apply _ hm1]
    have hprod : (Kernel.id ×ₖ (stateObsStepKernel cexPOMDP).comap
        (fun p : FinMemHistory UnitIcc (Fin 2) 0 × Fin 2 × Fin 2 ↦ (p.2.1, p.2.2))
          (by fun_prop)) e =
        ((halfProbFin2 : Measure (Fin 2)) ⊗ₘ cexObsKernel).map (Prod.mk e) := by
      ext B hB
      rw [Kernel.id_prod_apply' _ e hB, Measure.map_apply measurable_prodMk_left hB, hst]
    rw [hprod, Measure.map_map hm1 measurable_prodMk_left]
    congr 1; funext ⟨x', y'⟩
    exact Prod.ext (Prod.ext (funext fun i ↦ by fin_cases i; simp [hsh y'])
      (funext fun i ↦ Fin.elim0 i)) rfl
  rw [augFinMemKernel_def, Kernel.map_apply _ hm_out, Measure.map_apply hm_out hA,
    Kernel.compProd_apply (hm_out hA), Kernel.const_apply, cexPiAug,
    Measure.map_apply hm_out hA, Measure.compProd_apply (hm_out hA), hnext]
  refine lintegral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [Kernel.const_apply]; rfl

private lemma cexPiAug_apply_u (u : Fin 2) :
    cexPiAug {e | e.2.2 = u} = 1 / 2 := by
  let f : (FinMemHistory UnitIcc (Fin 2) 0 × Fin 2) × Fin 2 →
      FinMemHistory UnitIcc (Fin 2) 0 × Fin 2 × Fin 2 := fun q ↦ (q.1.1, (q.1.2, q.2))
  have hm : Measurable f := by fun_prop
  have hS : MeasurableSet ({e : FinMemHistory UnitIcc (Fin 2) 0 × Fin 2 × Fin 2 | e.2.2 = u}) :=
    measurableSet_eq.preimage (measurable_snd.comp measurable_snd)
  change (cexPiAug) {e | e.2.2 = u} = 1 / 2
  rw [cexPiAug, show (fun q : (FinMemHistory UnitIcc (Fin 2) 0 × Fin 2) × Fin 2 ↦
    (q.1.1, (q.1.2, q.2))) = f from rfl, Measure.map_apply hm hS, Measure.compProd_apply (hm hS)]
  have hrow : ∀ p : FinMemHistory UnitIcc (Fin 2) 0 × Fin 2,
      (Kernel.const (FinMemHistory UnitIcc (Fin 2) 0 × Fin 2) (halfProbFin2 : Measure (Fin 2)) p)
        (Prod.mk p ⁻¹' (f ⁻¹' {e | e.2.2 = u})) = 1 / 2 := fun p ↦ by
    rw [Kernel.const_apply]
    have hpre : Prod.mk p ⁻¹' (f ⁻¹' {e | e.2.2 = u}) = {u} := by ext v; simp [f]
    rw [hpre]; fin_cases u <;> simp [halfProbFin2]
  simp_rw [hrow, lintegral_const, measure_univ, mul_one]

private lemma cex_isPartialQAssump :
    IsPartialQAssump cexPOMDP cexB (isMeasurablePartition_iff.mp cexB_part).2.2 0
      cexGammaExp cexPiAug cexPiAug 1 where
  hc_bdd x u := by dsimp [cexPOMDP]; split_ifs <;> norm_num
  hinv := by
    rw [cex_augFinMemKernel_eq_const]
    ext A hA
    rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
    simp [lintegral_const]
  hharris := by
    have hκ := cex_augFinMemKernel_eq_const
    simp_rw [hκ]
    refine Kernel.isHarrisRecurrent_of_tendsto_tvDist ?_ fun x ↦ ?_
    · ext A hA; rw [Measure.bind_apply hA (Kernel.aemeasurable _)]; simp
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [const_kernel_pow_apply cexPiAug n hn x, tvDist_self]
  hio h_q u := by
    have hκ := cex_augFinMemKernel_eq_const
    have hinv' : (Kernel.const _ cexPiAug).Invariant cexPiAug := by
      ext A hA; rw [Measure.bind_apply hA (Kernel.aemeasurable _)]; simp
    have hharris' : (Kernel.const _ cexPiAug).IsHarrisRecurrent cexPiAug := by
      refine Kernel.isHarrisRecurrent_of_tendsto_tvDist hinv' fun x ↦
        tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [const_kernel_pow_apply cexPiAug n hn x, tvDist_self]
    have := hharris'.isIrreducible
    let A : Set (FinMemHistory UnitIcc (Fin 2) 0 × Fin 2 × Fin 2) :=
      {e | (quantizeFinMemHistory cexB (isMeasurablePartition_iff.mp cexB_part).2.2 e.1,
        e.2.2) = (h_q, u)}
    have hsub : ∀ e : FinMemHistory UnitIcc (Fin 2) 0 × Fin 2 × Fin 2,
        quantizeFinMemHistory cexB (isMeasurablePartition_iff.mp cexB_part).2.2 e.1 = h_q :=
      fun e ↦ Prod.ext (funext fun i ↦ Subsingleton.elim _ _) (funext fun i ↦ Fin.elim0 i)
    have hA_eq : A = {e | e.2.2 = u} := by ext e; simp [A, hsub e]
    have hA_meas : MeasurableSet A := by
      rw [hA_eq]; exact measurableSet_eq.preimage (measurable_snd.comp measurable_snd)
    have hpos : 0 < cexPiAug A := by
      rw [hA_eq, cexPiAug_apply_u]; exact ENNReal.div_pos one_ne_zero (by norm_num)
    have h1 := hinv'.markovChainLaw_frequently_eq_one_of_isIrreducible hA_meas hpos
    simp_rw [hκ]
    change 0 < markovChainLaw cexPiAug (Kernel.const _ cexPiAug) {ω | ∃ᶠ t in atTop, ω t ∈ A}
    rw [h1]; exact zero_lt_one

private lemma cex_statQ_greedy :
    let hcov := (isMeasurablePartition_iff.mp cexB_part).2.2
    let π_stat' :=
      (quantizedStatJointLaw cexPOMDP cexB hcov 0 cexGammaExp cexPiAug).map discJointSwap
    ∀ (h_q : FinMemHistory (Fin 1) (Fin 2) 0) (u : Fin 2),
      optQValue (statStageCost π_stat') (statTransKernel π_stat')
        cexPOMDP.hβ_nonneg cexPOMDP.hβ_lt_one h_q 0 ≤
      optQValue (statStageCost π_stat') (statTransKernel π_stat')
        cexPOMDP.hβ_nonneg cexPOMDP.hβ_lt_one h_q u := by
  intro hcov π_stat'
  let q := quantizeFinMemHistory cexB hcov (U := Fin 2) (N := 0)
  have hq_sub : Subsingleton (FinMemHistory (Fin 1) (Fin 2) 0) := ⟨fun a b ↦
    Prod.ext (funext fun i ↦ Subsingleton.elim _ _) (funext fun i ↦ Fin.elim0 i)⟩
  let qLaw := quantizedStatJointLaw cexPOMDP cexB hcov 0 cexGammaExp cexPiAug
  have hprob_q : IsProbabilityMeasure qLaw :=
    isProbabilityMeasure_quantizedStatJointLaw cexPOMDP cexB_part 0 cexGammaExp cexPiAug
  have hprob_st : IsProbabilityMeasure π_stat' :=
    (Measure.isProbabilityMeasure_map_iff measurable_discJointSwap.aemeasurable).mpr inferInstance
  let Φ : (FinMemHistory UnitIcc (Fin 2) 0 × Fin 2 × Fin 2) ×
      (FinMemHistory UnitIcc (Fin 2) 0 × Fin 2 × Fin 2) →
      FinMemHistory (Fin 1) (Fin 2) 0 × FinMemHistory (Fin 1) (Fin 2) 0 × Fin 2 × ℝ :=
    fun p ↦ (q p.2.1, q p.1.1, p.1.2.2, cexPOMDP.c p.1.2.1 p.1.2.2)
  have hm_Φ : Measurable Φ :=
    ((measurable_quantizeFinMemHistory cexB_part).comp (measurable_fst.comp measurable_snd)).prodMk
      (((measurable_quantizeFinMemHistory cexB_part).comp
          (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
          (cexPOMDP.measurable_c.comp
            ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
              (measurable_snd.comp (measurable_snd.comp measurable_fst))))))
  have hq_eq : qLaw = (cexPiAug ⊗ₘ augFinMemKernel cexPOMDP 0 cexGammaExp).map Φ :=
    quantizedStatJointLaw_def cexPOMDP cexB hcov 0 cexGammaExp cexPiAug
  have hc_const : ∀ h_q u, statStageCost π_stat' h_q u = 1 / 2 := fun h_q u ↦ by
    have hq_ae : ∀ᵐ z ∂qLaw, |z.2.2.2| ≤ (1 : ℝ) := by
      have hbad_m : MeasurableSet
          ({z : FinMemHistory (Fin 1) (Fin 2) 0 × FinMemHistory (Fin 1) (Fin 2) 0 × Fin 2 × ℝ |
            |z.2.2.2| ≤ (1 : ℝ)}ᶜ) :=
        (measurableSet_le (continuous_abs.measurable.comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd))) measurable_const).compl
      have hset : qLaw {z | |z.2.2.2| ≤ (1 : ℝ)}ᶜ = 0 := by
        rw [hq_eq, Measure.map_apply hm_Φ hbad_m]
        have hpre : Φ ⁻¹' {z | |z.2.2.2| ≤ (1 : ℝ)}ᶜ = ∅ := by
          ext ⟨e₀, e₁⟩; simp only [Φ, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false, not_not]
          dsimp [cexPOMDP]; split_ifs <;> norm_num
        rw [hpre, measure_empty]
      exact ae_iff.mpr hset
    have hmul := statStateActionMarginal_discJointSwap_real_mul_statStageCost hq_ae h_q u
    have hmarg : qLaw.real (Set.univ ×ˢ ({h_q} : Set _) ×ˢ ({u} : Set (Fin 2)) ×ˢ Set.univ) =
        1 / 2 := by
      have hS_meas : MeasurableSet ({e : FinMemHistory UnitIcc (Fin 2) 0 × Fin 2 × Fin 2 |
          e.2.2 = u}) := measurableSet_eq.preimage (measurable_snd.comp measurable_snd)
      have hpre : Φ ⁻¹' (Set.univ ×ˢ ({h_q} : Set _) ×ˢ ({u} : Set (Fin 2)) ×ˢ Set.univ) =
          {e | e.2.2 = u} ×ˢ Set.univ := by
        ext ⟨e₀, e₁⟩; simp [Φ, Subsingleton.elim (q e₀.1) h_q]
      rw [Measure.real, hq_eq, Measure.map_apply hm_Φ (by measurability), hpre,
        Measure.compProd_apply_prod hS_meas MeasurableSet.univ]
      simp_rw [measure_univ, lintegral_one, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter]
      rw [cexPiAug_apply_u]; norm_num
    have hint_rhs : ∫ z, (if z.2.1 = h_q ∧ z.2.2.1 = u then max (-1) (min 1 z.2.2.2) else 0) ∂qLaw =
        1 / 4 := by
      let g_fn : FinMemHistory (Fin 1) (Fin 2) 0 × FinMemHistory (Fin 1) (Fin 2) 0 ×
          Fin 2 × ℝ → ℝ :=
        fun z ↦ if z.2.1 = h_q ∧ z.2.2.1 = u then max (-1) (min 1 z.2.2.2) else 0
      have hg_m : Measurable g_fn := Measurable.ite ((measurableSet_singleton h_q |>.preimage
        (measurable_fst.comp measurable_snd)).inter (measurableSet_singleton u |>.preimage
          (measurable_fst.comp (measurable_snd.comp measurable_snd))))
        ((measurable_const (a := (-1 : ℝ))).max ((measurable_const (a := (1 : ℝ))).min
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))) measurable_const
      change ∫ z, g_fn z ∂qLaw = 1 / 4
      rw [hq_eq, integral_map hm_Φ.aemeasurable hg_m.aestronglyMeasurable]
      have hcomp_eq : (fun p : (FinMemHistory UnitIcc (Fin 2) 0 × Fin 2 × Fin 2) ×
          (FinMemHistory UnitIcc (Fin 2) 0 × Fin 2 × Fin 2) ↦ g_fn (Φ p)) =
          fun p ↦ if p.1.2.2 = u then cexPOMDP.c p.1.2.1 p.1.2.2 else 0 := by
        ext ⟨e₀, e₁⟩
        have hc1 : max (-1 : ℝ) (min 1 (cexPOMDP.c e₀.2.1 e₀.2.2)) = cexPOMDP.c e₀.2.1 e₀.2.2 := by
          dsimp [cexPOMDP]; split_ifs <;> norm_num
        simp [g_fn, Φ, Subsingleton.elim (q e₀.1) h_q, hc1]
      change ∫ p, g_fn (Φ p) ∂(cexPiAug ⊗ₘ augFinMemKernel cexPOMDP 0 cexGammaExp) = 1 / 4
      have hint_p : Integrable (fun p : (FinMemHistory UnitIcc (Fin 2) 0 × Fin 2 × Fin 2) ×
          (FinMemHistory UnitIcc (Fin 2) 0 × Fin 2 × Fin 2) ↦
            if p.1.2.2 = u then cexPOMDP.c p.1.2.1 p.1.2.2 else 0)
          (cexPiAug ⊗ₘ augFinMemKernel cexPOMDP 0 cexGammaExp) :=
        Integrable.of_bound ((Measurable.ite (measurableSet_eq.preimage (measurable_snd.comp
          (measurable_snd.comp measurable_fst))) (cexPOMDP.measurable_c.comp
          ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_fst)))) measurable_const
          ).aestronglyMeasurable) 1 (ae_of_all _ fun ⟨e₀, _⟩ ↦ by
            rw [Real.norm_eq_abs]; split_ifs <;> [dsimp [cexPOMDP]; norm_num]
            split_ifs <;> norm_num)
      rw [hcomp_eq, Measure.integral_compProd hint_p]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      let f_e : FinMemHistory UnitIcc (Fin 2) 0 × Fin 2 × Fin 2 → ℝ :=
        fun e ↦ if e.2.2 = u then cexPOMDP.c e.2.1 e.2.2 else 0
      have hf_e : Measurable f_e := Measurable.ite
        (measurableSet_eq.preimage (measurable_snd.comp measurable_snd))
        (cexPOMDP.measurable_c.comp ((measurable_fst.comp measurable_snd).prodMk
          (measurable_snd.comp measurable_snd))) measurable_const
      let g_cex : (FinMemHistory UnitIcc (Fin 2) 0 × Fin 2) × Fin 2 →
          FinMemHistory UnitIcc (Fin 2) 0 × Fin 2 × Fin 2 := fun q ↦ (q.1.1, (q.1.2, q.2))
      have hm_cex : Measurable g_cex := by fun_prop
      have hi_cex : Integrable (fun q ↦ f_e (g_cex q))
          ((((halfProbFin2 : Measure (Fin 2)) ⊗ₘ cexObsKernel).map
            fun p : Fin 2 × UnitIcc ↦ ((fun _ : Fin 1 ↦ p.2, Fin.elim0), p.1)) ⊗ₘ
            Kernel.const (FinMemHistory UnitIcc (Fin 2) 0 × Fin 2)
              (halfProbFin2 : Measure (Fin 2))) :=
        Integrable.of_bound (hf_e.comp hm_cex).aestronglyMeasurable 1 (ae_of_all _ fun q ↦ by
          rw [Real.norm_eq_abs]; dsimp [f_e, g_cex]; split_ifs <;> [dsimp [cexPOMDP]; norm_num]
          split_ifs <;> norm_num)
      rw [show (fun e ↦ if e.2.2 = u then cexPOMDP.c e.2.1 e.2.2 else 0) = f_e from rfl,
        cexPiAug, show (fun q : (FinMemHistory UnitIcc (Fin 2) 0 × Fin 2) × Fin 2 ↦
          (q.1.1, (q.1.2, q.2))) = g_cex from rfl,
        integral_map hm_cex.aemeasurable hf_e.aestronglyMeasurable]
      change ∫ q, f_e (g_cex q) ∂(_ ⊗ₘ _) = 1 / 4
      rw [Measure.integral_compProd hi_cex]
      have hinner : ∀ p : FinMemHistory UnitIcc (Fin 2) 0 × Fin 2,
          (∫ v : Fin 2, f_e (g_cex (p, v))
            ∂(Kernel.const _ (halfProbFin2 : Measure (Fin 2)) p)) =
            (1 / 2 : ℝ) * cexPOMDP.c p.2 u := fun p ↦ by
        rw [Kernel.const_apply, halfProbFin2_toMeasure, integral_add_measure, integral_smul_measure,
          integral_smul_measure, integral_dirac, integral_dirac]
        · simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
          fin_cases u <;> simp [f_e, g_cex, cexPOMDP]
        · exact (Integrable.of_finite).smul_measure (by norm_num)
        · exact (Integrable.of_finite).smul_measure (by norm_num)
      dsimp only [g_cex] at hinner
      simp_rw [g_cex, hinner]
      let g_p : Fin 2 × UnitIcc → FinMemHistory UnitIcc (Fin 2) 0 × Fin 2 :=
        fun p ↦ ((fun _ : Fin 1 ↦ p.2, Fin.elim0), p.1)
      have hm_p : Measurable g_p := by fun_prop
      let fc : FinMemHistory UnitIcc (Fin 2) 0 × Fin 2 → ℝ :=
        fun a ↦ (1 / 2 : ℝ) * cexPOMDP.c a.2 u
      have hm_fc : Measurable fc := measurable_const.mul
        (cexPOMDP.measurable_c.comp (measurable_snd.prodMk measurable_const))
      rw [show (fun p : Fin 2 × UnitIcc ↦ ((fun _ : Fin 1 ↦ p.2, Fin.elim0), p.1)) = g_p from rfl]
      change ∫ a, fc a ∂Measure.map g_p (↑halfProbFin2 ⊗ₘ cexObsKernel) = 1 / 4
      rw [integral_map hm_p.aemeasurable hm_fc.aestronglyMeasurable]
      change ∫ q : Fin 2 × UnitIcc, fc (g_p q) ∂((halfProbFin2 : Measure (Fin 2)) ⊗ₘ cexObsKernel) =
        1 / 4
      have hi_p : Integrable (fun q : Fin 2 × UnitIcc ↦ fc (g_p q))
          ((halfProbFin2 : Measure (Fin 2)) ⊗ₘ cexObsKernel) :=
        Integrable.of_bound (hm_fc.comp hm_p).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
          rw [Real.norm_eq_abs]; dsimp [fc, g_p, cexPOMDP]; split_ifs <;> norm_num)
      rw [Measure.integral_compProd hi_p]
      simp only [fc, g_p, integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [halfProbFin2_toMeasure, integral_add_measure, integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac]
      · simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
        fin_cases u <;> simp [cexPOMDP] <;> ring
      · exact (Integrable.of_finite).smul_measure (by norm_num)
      · exact (Integrable.of_finite).smul_measure (by norm_num)
    rw [hmarg, hint_rhs] at hmul; linarith
  let Q_const : FinMemHistory (Fin 1) (Fin 2) 0 → Fin 2 → ℝ :=
    fun _ _ ↦ (1 / 2 : ℝ) / (1 - cexPOMDP.β)
  have hfp : optQBellmanFun (statStageCost π_stat') (statTransKernel π_stat') cexPOMDP.β
      (Function.uncurry Q_const) = Function.uncurry Q_const := by
    ext ⟨h_q, u⟩
    rw [optQBellmanFun_apply, Function.uncurry_apply_pair, hc_const h_q u]
    have hinf : ∀ s₁ : FinMemHistory (Fin 1) (Fin 2) 0,
        sInf (Set.range fun v : Fin 2 ↦ Function.uncurry Q_const (s₁, v)) =
          (1 / 2 : ℝ) / (1 - cexPOMDP.β) := fun s₁ ↦ by simp [Q_const]
    simp_rw [hinf, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hne : 1 - cexPOMDP.β ≠ 0 := (sub_pos.mpr cexPOMDP.hβ_lt_one).ne'
    dsimp [Q_const]; field_simp [hne]; ring
  have hQ_eq := optQValue_unique (statStageCost π_stat') (statTransKernel π_stat')
    cexPOMDP.hβ_nonneg cexPOMDP.hβ_lt_one hfp
  intro h_q u
  rw [← hQ_eq]

private lemma halfProbFin2_predictorUpdate_ae (P : POMDP (Fin 2) UnitIcc (Fin 2))
    (hT : P.T = Kernel.const (Fin 2 × Fin 2) (halfProbFin2 : Measure (Fin 2)))
    (hO : P.O ∘ₘ (halfProbFin2 : Measure (Fin 2)) = unitIccMeasure) :
    ∀ᵐ y ∂unitIccMeasure, ∀ u : Fin 2, predictorUpdateMap P halfProbFin2 y u = halfProbFin2 := by
  have h1 : ∀ u : Fin 2, ∀ᵐ y ∂unitIccMeasure,
      predictorUpdateMap P halfProbFin2 y u = halfProbFin2 := fun u ↦ by
    let initXU : Kernel (ProbabilityMeasure (Fin 2) × Fin 2) (Fin 2 × Fin 2) :=
      (TauCeti.Probability.samplingKernel (Fin 2)).comap Prod.fst measurable_fst ×ₖ
        Kernel.deterministic Prod.snd measurable_snd
    let κ₀ : Kernel (ProbabilityMeasure (Fin 2) × Fin 2) (UnitIcc × Fin 2) :=
      (P.O.comap Prod.fst measurable_fst ×ₖ P.T) ∘ₖ initXU
    have hκ₀_eq : κ₀ (halfProbFin2, u) =
        unitIccMeasure ⊗ₘ Kernel.const UnitIcc (halfProbFin2 : Measure (Fin 2)) := by
      ext B hB
      dsimp only [κ₀]
      rw [Kernel.comp_apply' _ _ _ hB, Measure.compProd_apply hB]
      have hinit : initXU (halfProbFin2, u) =
          (halfProbFin2 : Measure (Fin 2)).prod (Measure.dirac u) := by
        ext S hS
        simp [initXU, Kernel.prod_apply, Kernel.comap_apply,
          TauCeti.Probability.samplingKernel_apply, Kernel.deterministic_apply]
      rw [hinit, lintegral_prod _ (Kernel.measurable_coe _ hB).aemeasurable]
      have hrow : ∀ x : Fin 2, ∫⁻ v : Fin 2,
          ((P.O.comap Prod.fst measurable_fst ×ₖ P.T) (x, v)) B ∂Measure.dirac u =
          ((P.O x).prod (halfProbFin2 : Measure (Fin 2))) B := fun x ↦ by
        have hm_row : Measurable fun v : Fin 2 ↦
            ((P.O.comap Prod.fst measurable_fst ×ₖ P.T) (x, v)) B :=
          (Kernel.measurable_coe _ hB).comp measurable_prodMk_left
        rw [lintegral_dirac' u hm_row, Kernel.prod_apply, Kernel.comap_apply, hT,
          Kernel.const_apply]
      have hprod_k (x : Fin 2) : ((P.O x).prod (halfProbFin2 : Measure (Fin 2))) B =
          ((P.O ×ₖ Kernel.const (Fin 2) (halfProbFin2 : Measure (Fin 2))) x) B := by
        rw [Kernel.prod_apply, Kernel.const_apply]
      simp_rw [hrow, hprod_k]
      rw [← Measure.bind_apply hB (P.O ×ₖ Kernel.const (Fin 2)
        (halfProbFin2 : Measure (Fin 2)) |>.aemeasurable)]
      have hbind : (P.O ×ₖ Kernel.const (Fin 2) (halfProbFin2 : Measure (Fin 2))) ∘ₘ
          (halfProbFin2 : Measure (Fin 2)) =
          unitIccMeasure.prod (halfProbFin2 : Measure (Fin 2)) := by
        ext S hS
        rw [Measure.bind_apply hS (Kernel.aemeasurable _)]
        have hpr (x : Fin 2) :
            ((P.O ×ₖ Kernel.const (Fin 2) (halfProbFin2 : Measure (Fin 2))) x) S =
              ∫⁻ y : UnitIcc, (halfProbFin2 : Measure (Fin 2)) (Prod.mk y ⁻¹' S) ∂(P.O x) := by
          rw [Kernel.prod_apply, Kernel.const_apply, Measure.prod_apply hS]
        simp_rw [hpr]
        rw [← Measure.lintegral_bind P.O.aemeasurable
            (measurable_measure_prodMk_left hS).aemeasurable,
          hO, Measure.prod_apply hS]
      rw [hbind, ← Measure.compProd_const, Measure.compProd_apply hB]
    have hae1 := Kernel.condKernel_apply_eq_condKernel κ₀ (halfProbFin2, u)
    have hfst : (κ₀ (halfProbFin2, u)).fst = unitIccMeasure := by
      rw [hκ₀_eq]; exact Measure.fst_compProd _ _
    have hκ₀_eq' : κ₀ (halfProbFin2, u) = (κ₀ (halfProbFin2, u)).fst ⊗ₘ
        Kernel.const UnitIcc (halfProbFin2 : Measure (Fin 2)) := by
      rw [hfst, hκ₀_eq]
    have hae2 := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd
      (Kernel.const UnitIcc (halfProbFin2 : Measure (Fin 2))) hκ₀_eq'
    change (fun b ↦ κ₀.condKernel ((halfProbFin2, u), b)) =ᵐ[(κ₀ (halfProbFin2, u)).fst]
      ⇑(κ₀ (halfProbFin2, u)).condKernel at hae1
    rw [hfst] at hae1 hae2
    filter_upwards [hae1, hae2] with y hy1 hy2
    have h_eq : (predictorUpdateMap P halfProbFin2 y u : Measure (Fin 2)) =
        (halfProbFin2 : Measure (Fin 2)) := by
      rw [predictorUpdateMap_toMeasure, predictorUpdateKernel_def]
      change κ₀.condKernel ((halfProbFin2, u), y) = (halfProbFin2 : Measure (Fin 2))
      rw [hy1, ← hy2, Kernel.const_apply]
    exact Subtype.ext h_eq
  exact ae_all_iff.mpr h1

private lemma halfProbFin2_nextObsKernel_eq (P : POMDP (Fin 2) UnitIcc (Fin 2))
    (hT : P.T = Kernel.const (Fin 2 × Fin 2) (halfProbFin2 : Measure (Fin 2)))
    (hO : P.O ∘ₘ (halfProbFin2 : Measure (Fin 2)) = unitIccMeasure)
    (z : BelState (Fin 2) UnitIcc (Fin 2) 0) (u : Fin 2) :
    nextObsKernel P 0 (z, u) = unitIccMeasure := by
  ext A hA
  rw [nextObsKernel_def, Kernel.comp_apply' _ _ _ hA]
  have hrow : ∀ x : Fin 2 × Fin 2, ((P.O ∘ₖ P.T) x) A = unitIccMeasure A := fun x ↦ by
    rw [Kernel.comp_apply' _ _ _ hA, hT]
    simp_rw [Kernel.const_apply]
    rw [← Measure.bind_apply hA P.O.aemeasurable, hO]
  simp_rw [hrow, lintegral_const, measure_univ, mul_one]

private noncomputable def cexPOMDPTilde : POMDP (Fin 2) UnitIcc (Fin 2) where
  T := cexPOMDP.T
  O := binAvgObsKernel cexB (isMeasurablePartition_iff.mp cexB_part).2.2 unitIccMeasure cexDensity
  isMarkovKernel_O := isMarkovKernel_binAvgObsKernel cexB_part unitIccMeasure cexDensity_meas
    cexDensity_nonneg cexDensity_integral_eq_one cexDensity_int
  c := cexPOMDP.c
  measurable_c := cexPOMDP.measurable_c
  β := cexPOMDP.β
  hβ_nonneg := cexPOMDP.hβ_nonneg
  hβ_lt_one := cexPOMDP.hβ_lt_one

private lemma cexPOMDPTilde_O_apply (x : Fin 2) :
    cexPOMDPTilde.O x = unitIccMeasure := by
  have hcov := (isMeasurablePartition_iff.mp cexB_part).2.2
  have hbin : ∀ y : UnitIcc, binAvgDensity cexB hcov unitIccMeasure cexDensity x y = 1 := fun y ↦ by
    rw [binAvgDensity_def]; dsimp only
    have hi : quantizeIndex cexB hcov y = 0 := Subsingleton.elim _ _
    rw [hi, show cexB 0 = Set.univ from rfl, measure_univ, probReal_univ]
    simp only [zero_lt_one, ↓reduceIte, Measure.restrict_univ, div_one,
      cexDensity_integral_eq_one x]
  change binAvgObsKernel cexB hcov unitIccMeasure cexDensity x = unitIccMeasure
  rw [binAvgObsKernel_apply cexB_part unitIccMeasure cexDensity_meas x]
  simp_rw [hbin, ENNReal.ofReal_one]
  exact withDensity_one

private lemma cex_filterStabilityCoeff_zero (t : ℕ) :
    filterStabilityCoeff cexPOMDPTilde 0 halfProbFin2 halfProbFin2 t = 0 := by
  have hO_bind : cexPOMDPTilde.O ∘ₘ (halfProbFin2 : Measure (Fin 2)) = unitIccMeasure := by
    ext A hA
    rw [Measure.bind_apply hA cexPOMDPTilde.O.aemeasurable]
    simp_rw [cexPOMDPTilde_O_apply, lintegral_const, measure_univ, mul_one]
  have hae_pred := halfProbFin2_predictorUpdate_ae cexPOMDPTilde rfl hO_bind
  let S_pred : Set UnitIcc :=
    {y : UnitIcc | ∀ u : Fin 2, predictorUpdateMap cexPOMDPTilde halfProbFin2 y u = halfProbFin2}
  have hS_meas : MeasurableSet S_pred := by
    have hS_eq : S_pred = ⋂ u : Fin 2,
        (fun y : UnitIcc ↦ predictorUpdateMap cexPOMDPTilde halfProbFin2 y u) ⁻¹'
          {halfProbFin2} := by
      ext y; simp [S_pred]
    rw [hS_eq]
    exact MeasurableSet.iInter fun u ↦ measurableSet_eq_halfProbFin2.preimage
      ((measurable_predictorUpdateMap cexPOMDPTilde).comp
        (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
  let E_good : Set (BelState (Fin 2) UnitIcc (Fin 2) 0) :=
    {z | z.1 = halfProbFin2 ∧ z.2.1 0 ∈ S_pred}
  have hE_meas : MeasurableSet E_good :=
    (measurableSet_eq_halfProbFin2.preimage measurable_fst).inter
      (hS_meas.preimage ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)))
  have hnextObs := halfProbFin2_nextObsKernel_eq cexPOMDPTilde rfl hO_bind
  have hae_good : ∀ (p : InitPolicy UnitIcc (Fin 2) 0 ×
      HistPolicy (BelState (Fin 2) UnitIcc (Fin 2) 0) (Fin 2)),
      ∀ᵐ ω ∂(mdpHistLaw (finMemBelKernel cexPOMDPTilde 0)
        (initBelLaw cexPOMDPTilde 0 halfProbFin2 p.1) p.2), (ω t).1 ∈ E_good := by
    intro p
    let Q := mdpHistLaw (finMemBelKernel cexPOMDPTilde 0)
      (initBelLaw cexPOMDPTilde 0 halfProbFin2 p.1) p.2
    induction t with
    | zero =>
      have hm0 : Measurable (fun ω : ℕ → BelState (Fin 2) UnitIcc (Fin 2) 0 × Fin 2 ↦
          (ω 0).1) := (measurable_pi_apply 0).fst
      have h0 : ∀ᵐ z ∂(Q.map fun ω ↦ (ω 0).1), z ∈ E_good := by
        let g0 : Fin 2 × UnitIcc → BelState (Fin 2) UnitIcc (Fin 2) 0 :=
          fun p ↦ (halfProbFin2, (fun _ : Fin 1 ↦ p.2, Fin.elim0))
        have hg0_m : Measurable g0 := by fun_prop
        rw [show (fun ω : ℕ → BelState (Fin 2) UnitIcc (Fin 2) 0 × Fin 2 ↦ (ω 0).1) =
            (fun ω ↦ (ω 0).1) from rfl,
          mdpHistLaw_map_eval_zero, initBelLaw_def, initObsLaw_zero,
          Measure.map_map measurable_prodMk_left (by fun_prop),
          show (Prod.mk halfProbFin2 ∘ fun p : Fin 2 × UnitIcc ↦
            (fun _ : Fin 1 ↦ p.2, (Fin.elim0 : Fin 0 → Fin 2))) = g0 from rfl]
        refine (ae_map_iff hg0_m.aemeasurable hE_meas).mpr ?_
        refine (Measure.ae_compProd_iff (hE_meas.preimage hg0_m)).mpr ?_
        refine ae_of_all _ fun x ↦ ?_
        rw [cexPOMDPTilde_O_apply x]
        filter_upwards [hae_pred] with y hy
        exact ⟨rfl, hy⟩
      exact (ae_map_iff hm0.aemeasurable hE_meas).mp h0
    | succ k ih =>
      have hpair := mdpHistLaw_map_pair_succ (finMemBelKernel cexPOMDPTilde 0)
        (initBelLaw cexPOMDPTilde 0 halfProbFin2 p.1) p.2 k
      have hae_pair : ∀ᵐ q ∂(Q.map (fun ω ↦ (ω k, (ω (k + 1)).1))), q.2 ∈ E_good := by
        rw [hpair, Measure.ae_compProd_iff (hE_meas.preimage measurable_snd)]
        have ih' : ∀ᵐ s ∂(Q.map (fun ω ↦ ω k)), s.1 ∈ E_good :=
          (ae_map_iff (measurable_pi_apply k).aemeasurable
            (hE_meas.preimage measurable_fst)).mpr ih
        filter_upwards [ih'] with ⟨z, u⟩ hz
        rw [finMemBelKernel_def, Kernel.map_apply _ (measurable_nextBelState cexPOMDPTilde 0)]
        refine (ae_map_iff (measurable_nextBelState cexPOMDPTilde 0).aemeasurable hE_meas).mpr ?_
        have hprod : (Kernel.id ×ₖ nextObsKernel cexPOMDPTilde 0) (z, u) =
            unitIccMeasure.map (Prod.mk (z, u)) := by
          ext B hB
          rw [Kernel.id_prod_apply' _ (z, u) hB, hnextObs z u,
            Measure.map_apply measurable_prodMk_left hB]
        rw [hprod]
        refine (ae_map_iff measurable_prodMk_left.aemeasurable
          (hE_meas.preimage (measurable_nextBelState cexPOMDPTilde 0))).mpr ?_
        filter_upwards [hae_pred] with y' hy'
        rw [nextBelState_def]
        have hsnoc : (Fin.snoc (α := fun _ ↦ Fin 2) z.2.2 u) 0 = u := by simp [Fin.snoc]
        have hsh : (shiftHistory z.2 u y').1 0 = y' := by
          rw [shiftHistory_def]; simp [Fin.tail, Fin.snoc]
        refine ⟨?_, ?_⟩
        · rw [hz.1, hsnoc, hz.2 u]
        · rw [hsh]; exact hy'
      exact (ae_map_iff ((measurable_pi_apply k).prodMk
        (measurable_fst.comp (measurable_pi_apply (k + 1)))).aemeasurable
        (hE_meas.preimage measurable_snd)).mp hae_pair
  rw [filterStabilityCoeff_def]
  have hall : ∀ p : InitPolicy UnitIcc (Fin 2) 0 ×
      HistPolicy (BelState (Fin 2) UnitIcc (Fin 2) 0) (Fin 2),
      ∫ ω, tvDist (filterBelief cexPOMDPTilde 0 (ω t).1.1 (ω t).1.2 : Measure (Fin 2))
        (filterBelief cexPOMDPTilde 0 halfProbFin2 (ω t).1.2 : Measure (Fin 2))
        ∂(mdpHistLaw (finMemBelKernel cexPOMDPTilde 0)
          (initBelLaw cexPOMDPTilde 0 halfProbFin2 p.1) p.2) = 0 := fun p ↦ by
    refine integral_eq_zero_of_ae ((hae_good p).mono fun ω hω ↦ ?_)
    dsimp only
    rw [hω.1, tvDist_self]; rfl
  have : Nonempty (InitPolicy UnitIcc (Fin 2) 0 ×
      HistPolicy (BelState (Fin 2) UnitIcc (Fin 2) 0) (Fin 2)) :=
    ⟨⟨⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩,
      ⟨fun _ ↦ Kernel.deterministic (fun _ ↦ (0 : Fin 2)) measurable_const, fun _ ↦ inferInstance⟩⟩⟩
  simp_rw [hall]
  exact ciSup_const

private noncomputable def postPredProb (y : UnitIcc) : ProbabilityMeasure (Fin 2) :=
  ⟨ENNReal.ofReal (1 - y.1) • Measure.dirac 0 + ENNReal.ofReal y.1 • Measure.dirac 1,
    ⟨by
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr y.2.2) y.2.1]
      norm_num⟩⟩

private lemma cex_filterBelief_ae :
    ∀ᵐ y ∂unitIccMeasure,
      filterBelief cexPOMDP 0 halfProbFin2 (fun _ : Fin 1 ↦ y, Fin.elim0) = postPredProb y := by
  let κ_post : Kernel (Fin 1 → UnitIcc) (Fin 2) :=
    { toFun := fun h ↦ (postPredProb (h 0) : Measure (Fin 2))
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
        have hm0 : Measurable (fun h : Fin 1 → UnitIcc ↦ (h 0).1) :=
          measurable_subtype_coe.comp (measurable_pi_apply (0 : Fin 1))
        have hsum : (fun h : Fin 1 → UnitIcc ↦ (postPredProb (h 0) : Measure (Fin 2)) s) =
            fun h ↦ ENNReal.ofReal (1 - (h 0).1) * Measure.dirac (0 : Fin 2) s +
              ENNReal.ofReal (h 0).1 * Measure.dirac (1 : Fin 2) s := by
          ext h; simp [postPredProb]
        rw [hsum]
        exact ((ENNReal.measurable_ofReal.comp (measurable_const.sub hm0)).mul
          measurable_const).add ((ENNReal.measurable_ofReal.comp hm0).mul measurable_const) }
  have hMarkov_post : IsMarkovKernel κ_post := ⟨fun h ↦ (postPredProb (h 0)).prop⟩
  have hcomp : openLoopLastKernel cexPOMDP 0 (halfProbFin2, (Fin.elim0 : Fin 0 → Fin 2)) =
      (unitIccMeasure.map (fun y : UnitIcc ↦ fun _ : Fin 1 ↦ y)) ⊗ₘ κ_post := by
    let sK : Kernel (ProbabilityMeasure (Fin 2) × (Fin 0 → Fin 2)) (Fin 2) :=
      (TauCeti.Probability.samplingKernel (Fin 2)).comap Prod.fst measurable_fst
    have hcomp_prod : (((Kernel.id ×ₖ cexPOMDP.O) ∘ₖ sK)
        (halfProbFin2, (Fin.elim0 : Fin 0 → Fin 2))) =
        (halfProbFin2 : Measure (Fin 2)) ⊗ₘ cexPOMDP.O := by
      ext B hB
      rw [Kernel.comp_apply' _ _ _ hB, Kernel.comap_apply,
        TauCeti.Probability.samplingKernel_apply, Measure.compProd_apply hB]
      refine lintegral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [Kernel.id_prod_apply' cexPOMDP.O x hB]
    rw [openLoopLastKernel_def, Kernel.map_apply _ (by fun_prop), openLoopStateObsKernel_zero,
      Kernel.map_apply _ (by fun_prop), show ((Kernel.id ×ₖ cexPOMDP.O) ∘ₖ
        (TauCeti.Probability.samplingKernel (Fin 2)).comap Prod.fst measurable_fst) =
        (Kernel.id ×ₖ cexPOMDP.O) ∘ₖ sK from rfl, hcomp_prod,
      Measure.map_map (by fun_prop) (by fun_prop)]
    ext A hA
    have hm_outer : Measurable fun p : Fin 2 × UnitIcc ↦ (fun _ : Fin 1 ↦ p.2, p.1) := by
      fun_prop
    change (Measure.map ((fun p : (Fin 1 → Fin 2) × (Fin 1 → UnitIcc) ↦
        (p.2, p.1 (Fin.last 0))) ∘
        fun p : Fin 2 × UnitIcc ↦ (fun _ : Fin 1 ↦ p.1, fun _ : Fin 1 ↦ p.2))
        ((halfProbFin2 : Measure (Fin 2)) ⊗ₘ cexPOMDP.O)) A = _
    have hcomp_fn2 : ((fun p : (Fin 1 → Fin 2) × (Fin 1 → UnitIcc) ↦ (p.2, p.1 (Fin.last 0))) ∘
        fun p : Fin 2 × UnitIcc ↦ (fun _ : Fin 1 ↦ p.1, fun _ : Fin 1 ↦ p.2)) =
        fun p : Fin 2 × UnitIcc ↦ (fun _ : Fin 1 ↦ p.2, p.1) := rfl
    rw [hcomp_fn2, Measure.map_apply hm_outer hA, Measure.compProd_apply (hm_outer hA),
      Measure.compProd_apply hA, lintegral_map (Kernel.measurable_kernel_prodMk_left hA)
        (by fun_prop)]
    rw [halfProbFin2_toMeasure, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
    · simp only [smul_eq_mul]
      have hm_ind (x : Fin 2) : Measurable fun y : UnitIcc ↦
          Set.indicator A (fun _ ↦ (1 : ℝ≥0∞)) (fun _ : Fin 1 ↦ y, x) :=
        (measurable_const.indicator hA).comp (by fun_prop)
      have hsec (x : Fin 2) : (cexPOMDP.O x) (Prod.mk x ⁻¹'
          ((fun p : Fin 2 × UnitIcc ↦ (fun _ : Fin 1 ↦ p.2, p.1)) ⁻¹' A)) =
          ∫⁻ y : UnitIcc, Set.indicator A (fun _ ↦ (1 : ℝ≥0∞)) (fun _ : Fin 1 ↦ y, x)
            ∂(cexPOMDP.O x) := by
        rw [← lintegral_indicator_one (measurable_prodMk_left (hm_outer hA))]
        rfl
      rw [hsec 0, hsec 1]
      have hO (x : Fin 2) : cexPOMDP.O x =
          unitIccMeasure.withDensity (fun y ↦ ENNReal.ofReal (cexDensity x y)) :=
        cexObsKernel_apply x
      have hcd (x : Fin 2) : Measurable (fun y : UnitIcc ↦ ENNReal.ofReal (cexDensity x y)) :=
        ENNReal.measurable_ofReal.comp
          (cexDensity_meas.comp (measurable_const.prodMk measurable_id))
      rw [hO 0, hO 1,
        lintegral_withDensity_eq_lintegral_mul₀ (hcd 0).aemeasurable (hm_ind 0).aemeasurable,
        lintegral_withDensity_eq_lintegral_mul₀ (hcd 1).aemeasurable (hm_ind 1).aemeasurable]
      rw [← lintegral_const_mul _ ((hcd 0).mul (hm_ind 0)),
        ← lintegral_const_mul _ ((hcd 1).mul (hm_ind 1)),
        ← lintegral_add_left (Measurable.const_mul ((hcd 0).mul (hm_ind 0)) _)]
      refine lintegral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      have hκ_y : κ_post (fun _ : Fin 1 ↦ y) (Prod.mk (fun _ : Fin 1 ↦ y) ⁻¹' A) =
          ENNReal.ofReal (1 - y.1) * Set.indicator A (fun _ ↦ (1 : ℝ≥0∞)) (fun _ : Fin 1 ↦ y, 0) +
          ENNReal.ofReal y.1 * Set.indicator A (fun _ ↦ (1 : ℝ≥0∞)) (fun _ : Fin 1 ↦ y, 1) := by
        dsimp only [κ_post, Kernel.coe_mk]
        rw [show (postPredProb y : Measure (Fin 2)) = ENNReal.ofReal (1 - y.1) • Measure.dirac 0 +
          ENNReal.ofReal y.1 • Measure.dirac 1 from rfl]
        rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
          Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          Measure.dirac_apply' _ (measurable_prodMk_left hA),
          Measure.dirac_apply' _ (measurable_prodMk_left hA)]
        rfl
      rw [hκ_y]
      have h0 : (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (cexDensity 0 y) = ENNReal.ofReal (1 - y.1) := by
        rw [show cexDensity 0 y = 2 * (1 - y.1) by simp [cexDensity],
          show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
            rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
      have h1 : (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (cexDensity 1 y) = ENNReal.ofReal y.1 := by
        rw [show cexDensity 1 y = 2 * y.1 by simp [cexDensity],
          show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
            rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
      simp only [Pi.mul_apply]
      rw [← mul_assoc (1 / 2 : ℝ≥0∞) (ENNReal.ofReal (cexDensity 0 y)), h0,
        ← mul_assoc (1 / 2 : ℝ≥0∞) (ENNReal.ofReal (cexDensity 1 y)), h1]
  have hae1 := Kernel.condKernel_apply_eq_condKernel (openLoopLastKernel cexPOMDP 0)
    (halfProbFin2, (Fin.elim0 : Fin 0 → Fin 2))
  have hfst : (openLoopLastKernel cexPOMDP 0 (halfProbFin2, (Fin.elim0 : Fin 0 → Fin 2))).fst =
      unitIccMeasure.map (fun y : UnitIcc ↦ fun _ : Fin 1 ↦ y) := by
    rw [hcomp]; exact Measure.fst_compProd _ _
  have hcomp' : openLoopLastKernel cexPOMDP 0 (halfProbFin2, (Fin.elim0 : Fin 0 → Fin 2)) =
      (openLoopLastKernel cexPOMDP 0 (halfProbFin2, (Fin.elim0 : Fin 0 → Fin 2))).fst ⊗ₘ
        κ_post := by
    rw [hfst, hcomp]
  have hae2 := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ_post hcomp'
  change (fun b ↦ (openLoopLastKernel cexPOMDP 0).condKernel
      ((halfProbFin2, Fin.elim0), b)) =ᵐ[(openLoopLastKernel cexPOMDP 0
      (halfProbFin2, (Fin.elim0 : Fin 0 → Fin 2))).fst]
    ⇑((openLoopLastKernel cexPOMDP 0
      (halfProbFin2, (Fin.elim0 : Fin 0 → Fin 2))).condKernel) at hae1
  rw [hfst] at hae1 hae2
  have hae_zero : ∀ᵐ h ∂(unitIccMeasure.map (fun y : UnitIcc ↦ fun _ : Fin 1 ↦ y)),
      (filterKernel cexPOMDP 0 ((halfProbFin2, Fin.elim0), h)).real {0} =
        (κ_post h).real {0} := by
    filter_upwards [hae1, hae2] with h hy1 hy2
    rw [filterKernel_def, hy1, ← hy2]
  let S_h : Set (Fin 1 → UnitIcc) :=
    {h | (filterKernel cexPOMDP 0 ((halfProbFin2, Fin.elim0), h)).real {0} = (κ_post h).real {0}}
  have hS_h : MeasurableSet S_h := measurableSet_eq_fun
    ((((filterKernel cexPOMDP 0).measurable_coe (measurableSet_singleton 0)).comp
      ((measurable_const (a := (halfProbFin2, (Fin.elim0 : Fin 0 → Fin 2)))).prodMk
        measurable_id)).ennreal_toReal)
    ((κ_post.measurable_coe (measurableSet_singleton 0)).ennreal_toReal)
  have hae_y : ∀ᵐ y ∂unitIccMeasure, (fun _ : Fin 1 ↦ y) ∈ S_h :=
    (ae_map_iff (by fun_prop) hS_h).mp hae_zero
  filter_upwards [hae_y] with y hy
  have hreal : (filterKernel cexPOMDP 0 ((halfProbFin2, Fin.elim0), fun _ : Fin 1 ↦ y)).real {0} =
      (postPredProb y : Measure (Fin 2)).real {0} := hy
  rw [Measure.real, Measure.real] at hreal
  have h0_eq : (filterBelief cexPOMDP 0 halfProbFin2 (fun _ : Fin 1 ↦ y, Fin.elim0) :
      Measure (Fin 2)) {0} = (postPredProb y : Measure (Fin 2)) {0} := by
    rw [filterBelief_toMeasure]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  exact Subtype.ext (@measure_fin2_eq_of_apply_zero
    (filterBelief cexPOMDP 0 halfProbFin2 (fun _ : Fin 1 ↦ y, Fin.elim0) : Measure (Fin 2))
    (postPredProb y : Measure (Fin 2))
    (filterBelief cexPOMDP 0 halfProbFin2 (fun _ : Fin 1 ↦ y, Fin.elim0)).prop
    (postPredProb y).prop h0_eq)

private lemma cex_finMemBelCost_eq (y : UnitIcc)
    (hfb : filterBelief cexPOMDP 0 halfProbFin2 (fun _ : Fin 1 ↦ y, Fin.elim0) = postPredProb y)
    (u : Fin 2) :
    finMemBelCost cexPOMDP 0 (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0)) u =
      if u = 0 then y.1 else 1 - y.1 := by
  rw [finMemBelCost_apply, hfb]
  rw [show (postPredProb y : Measure (Fin 2)) =
      ENNReal.ofReal (1 - y.1) • Measure.dirac 0 + ENNReal.ofReal y.1 • Measure.dirac 1 from rfl,
    integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, ENNReal.toReal_ofReal (sub_nonneg.mpr y.2.2), ENNReal.toReal_ofReal y.2.1,
    smul_eq_mul, smul_eq_mul]
  · fin_cases u <;> simp [cexPOMDP]
  · exact (Integrable.of_finite).smul_measure ENNReal.ofReal_ne_top
  · exact (Integrable.of_finite).smul_measure ENNReal.ofReal_ne_top

private lemma cex_initBelLaw_eq (γInit : InitPolicy UnitIcc (Fin 2) 0) :
    initBelLaw cexPOMDP 0 halfProbFin2 γInit =
      unitIccMeasure.map fun y : UnitIcc ↦ (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0)) := by
  rw [initBelLaw_def, initObsLaw_zero, Measure.map_map measurable_prodMk_left (by fun_prop)]
  change ((halfProbFin2 : Measure (Fin 2)) ⊗ₘ cexPOMDP.O).map
      (fun p : Fin 2 × UnitIcc ↦
        (halfProbFin2, (fun _ : Fin 1 ↦ p.2, (Fin.elim0 : Fin 0 → Fin 2)))) = _
  have hcomp : (fun p : Fin 2 × UnitIcc ↦
      (halfProbFin2, (fun _ : Fin 1 ↦ p.2, (Fin.elim0 : Fin 0 → Fin 2)))) =
      (fun y : UnitIcc ↦ (halfProbFin2, (fun _ : Fin 1 ↦ y, (Fin.elim0 : Fin 0 → Fin 2)))) ∘
        Prod.snd := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) measurable_snd]
  have hsnd : (((halfProbFin2 : Measure (Fin 2)) ⊗ₘ cexPOMDP.O).map Prod.snd) =
      unitIccMeasure := by
    rw [← Measure.snd, Measure.snd_compProd, cexPOMDP_O_bind_half]
  rw [hsnd]

private lemma cex_coupledStateKernel_pow_succ
    (γ : Kernel (BelState (Fin 2) UnitIcc (Fin 2) 0) (Fin 2)) [IsMarkovKernel γ]
    (hpred : ∀ᵐ y ∂unitIccMeasure, ∀ u : Fin 2,
      predictorUpdateMap cexPOMDP halfProbFin2 y u = halfProbFin2)
    (z₀ : BelState (Fin 2) UnitIcc (Fin 2) 0)
    (hz₀_1 : z₀.1 = halfProbFin2)
    (hz₀_2 : ∀ u : Fin 2, predictorUpdateMap cexPOMDP halfProbFin2 (z₀.2.1 0) u = halfProbFin2)
    (k : ℕ) :
    ((coupledStateKernel (finMemBelKernel cexPOMDP 0) γ ^ (k + 1)) z₀) =
      unitIccMeasure.map fun y : UnitIcc ↦ (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0)) := by
  let ν : Measure (BelState (Fin 2) UnitIcc (Fin 2) 0) :=
    unitIccMeasure.map fun y : UnitIcc ↦ (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0))
  have hstep : ∀ z : BelState (Fin 2) UnitIcc (Fin 2) 0,
      z.1 = halfProbFin2 →
      (∀ u : Fin 2, predictorUpdateMap cexPOMDP halfProbFin2 (z.2.1 0) u = halfProbFin2) →
      coupledStateKernel (finMemBelKernel cexPOMDP 0) γ z = ν := fun z hz1 hz2 ↦ by
    have hfin (u : Fin 2) : finMemBelKernel cexPOMDP 0 (z, u) = ν := by
      have hm := measurable_nextBelState cexPOMDP 0
      have hprod : (Kernel.id ×ₖ nextObsKernel cexPOMDP 0) (z, u) =
          unitIccMeasure.map (Prod.mk (z, u)) := by
        ext B hB
        rw [Kernel.id_prod_apply' _ (z, u) hB,
          halfProbFin2_nextObsKernel_eq cexPOMDP rfl cexPOMDP_O_bind_half z u,
          Measure.map_apply measurable_prodMk_left hB]
      rw [finMemBelKernel_def, Kernel.map_apply _ hm, hprod,
        Measure.map_map hm measurable_prodMk_left]
      dsimp only [ν]
      refine congrArg (unitIccMeasure.map ·) (funext fun y' ↦ ?_)
      rw [Function.comp_apply, nextBelState_def, hz1]
      have h1 : predictorUpdateMap cexPOMDP halfProbFin2 (z.2.1 0)
          ((Fin.snoc (α := fun _ ↦ Fin 2) z.2.2 u) 0) = halfProbFin2 := hz2 _
      have h2 : shiftHistory z.2 u y' = (fun _ : Fin 1 ↦ y', Fin.elim0) :=
        Prod.ext (funext fun i ↦ by fin_cases i; simp [shiftHistory_def, Fin.tail, Fin.snoc])
          (funext fun i ↦ Fin.elim0 i)
      exact Prod.ext h1 h2
    ext A hA
    rw [coupledStateKernel_def, Kernel.comp_apply' _ _ _ hA, id_prod_kernel_apply,
      lintegral_map (Kernel.measurable_coe _ hA) measurable_prodMk_left]
    have hcon : ∀ u : Fin 2, (finMemBelKernel cexPOMDP 0 (z, u)) A = ν A := fun u ↦ by rw [hfin u]
    simp_rw [hcon, lintegral_const, measure_univ, mul_one]
  have hbind : coupledStateKernel (finMemBelKernel cexPOMDP 0) γ ∘ₘ ν = ν := by
    ext A hA
    rw [Measure.bind_apply hA (Kernel.aemeasurable _),
      lintegral_map (Kernel.measurable_coe _ hA) (by fun_prop)]
    have hae : ∀ᵐ y ∂unitIccMeasure,
        (coupledStateKernel (finMemBelKernel cexPOMDP 0) γ
          (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0))) A = ν A := by
      filter_upwards [hpred] with y hy
      rw [hstep (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0)) rfl hy]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  induction k with
  | zero => rw [pow_one]; exact hstep z₀ hz₀_1 hz₀_2
  | succ k ih =>
    rw [show coupledStateKernel (finMemBelKernel cexPOMDP 0) γ ^ (k + 1 + 1) =
      coupledStateKernel (finMemBelKernel cexPOMDP 0) γ ∘ₖ
        (coupledStateKernel (finMemBelKernel cexPOMDP 0) γ ^ (k + 1)) from pow_succ' _ _,
      Kernel.comp_apply, ih]
    exact hbind

private lemma cex_belPolicyValue_det_eq
    (uSel : BelState (Fin 2) UnitIcc (Fin 2) 0 → Fin 2) (huSel : Measurable uSel)
    (hpred : ∀ᵐ y ∂unitIccMeasure, ∀ u : Fin 2,
      predictorUpdateMap cexPOMDP halfProbFin2 y u = halfProbFin2)
    (y₀ : UnitIcc)
    (hy₀ : ∀ u : Fin 2, predictorUpdateMap cexPOMDP halfProbFin2 y₀ u = halfProbFin2) :
    let γ := Kernel.deterministic uSel huSel
    let z₀ : BelState (Fin 2) UnitIcc (Fin 2) 0 := (halfProbFin2, (fun _ : Fin 1 ↦ y₀, Fin.elim0))
    belPolicyValue cexPOMDP 0 γ z₀ =
      finMemBelCost cexPOMDP 0 z₀ (uSel z₀) +
        (cexPOMDP.β / (1 - cexPOMDP.β)) *
          ∫ y : UnitIcc, finMemBelCost cexPOMDP 0 (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0))
            (uSel (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0))) ∂unitIccMeasure := by
  intro γ z₀
  have hc_bdd : ∀ x u, |cexPOMDP.c x u| ≤ (1 : ℝ) := fun x u ↦ by
    dsimp [cexPOMDP]; split_ifs <;> norm_num
  let cBar : BelState (Fin 2) UnitIcc (Fin 2) 0 → ℝ :=
    fun z ↦ ∫ u, finMemBelCost cexPOMDP 0 z u ∂(γ z)
  have hcBar_eq : ∀ z, cBar z = finMemBelCost cexPOMDP 0 z (uSel z) := fun z ↦ by
    dsimp only [cBar, γ]
    rw [Kernel.deterministic_apply, integral_dirac]
  have hcBar_m : Measurable cBar := by
    rw [funext hcBar_eq]
    exact (measurable_finMemBelCost cexPOMDP 0 hc_bdd).comp (measurable_id.prodMk huSel)
  have hcBar_b : ∀ z, |cBar z| ≤ 1 := fun z ↦ by
    rw [hcBar_eq]; exact abs_finMemBelCost_le cexPOMDP 0 hc_bdd z (uSel z)
  have hterm_b : ∀ t : ℕ, ‖cexPOMDP.β ^ t * ∫ z, cBar z ∂(((coupledStateKernel
      (finMemBelKernel cexPOMDP 0) γ) ^ t) z₀)‖ ≤ 1 * cexPOMDP.β ^ t := fun t ↦ by
    have := isMarkovKernel_coupledStateKernel_pow (finMemBelKernel cexPOMDP 0) γ t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg cexPOMDP.hβ_nonneg t), one_mul,
      mul_comm]
    refine (mul_le_mul_of_nonneg_right
      (abs_integral_le_of_ae_le (ae_of_all _ hcBar_b)) (pow_nonneg cexPOMDP.hβ_nonneg t)).trans_eq
      ?_
    rw [one_mul]
  have hsum : Summable fun t : ℕ ↦ cexPOMDP.β ^ t * ∫ z, cBar z ∂(((coupledStateKernel
      (finMemBelKernel cexPOMDP 0) γ) ^ t) z₀) :=
    ((summable_geometric_of_lt_one cexPOMDP.hβ_nonneg
      cexPOMDP.hβ_lt_one).mul_left 1).of_norm_bounded hterm_b
  rw [belPolicyValue_def, mdpPolicyValue_apply]
  change ∑' t : ℕ, cexPOMDP.β ^ t * ∫ z, cBar z ∂(((coupledStateKernel
    (finMemBelKernel cexPOMDP 0) γ) ^ t) z₀) = _
  rw [hsum.tsum_eq_zero_add, pow_zero, one_mul, pow_zero]
  have h0 : ∫ z, cBar z ∂((1 : Kernel _ _) z₀) = finMemBelCost cexPOMDP 0 z₀ (uSel z₀) := by
    change ∫ z, cBar z ∂(Kernel.id z₀) = _
    rw [Kernel.id_apply, integral_dirac' _ _ hcBar_m.stronglyMeasurable, hcBar_eq]
  have hsucc : ∀ k : ℕ, ∫ z, cBar z ∂(((coupledStateKernel
      (finMemBelKernel cexPOMDP 0) γ) ^ (k + 1)) z₀) =
      ∫ y : UnitIcc, finMemBelCost cexPOMDP 0 (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0))
        (uSel (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0))) ∂unitIccMeasure := fun k ↦ by
    rw [cex_coupledStateKernel_pow_succ γ hpred z₀ rfl hy₀ k,
      integral_map (by fun_prop) hcBar_m.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun y ↦ hcBar_eq _)
  simp_rw [hsucc, pow_succ', mul_assoc, tsum_mul_left, tsum_mul_right,
    tsum_geometric_of_lt_one cexPOMDP.hβ_nonneg cexPOMDP.hβ_lt_one]
  rw [h0, div_eq_mul_inv]; ring

/-- Concrete finite-action compact-observation POMDP counterexample (`Y = [0, 1]`,
`λ_Y = volume.restrict [0, 1]` with `λ_Y(Y) = 1`, `M = 1`, `B 0 = univ`, `L_Y = 1`,
`g(0, y) = 2(1 - y)`, `g(1, y) = 2y` (`α_Y = 2`), `N = 0`, `X = U = Fin 2`,
`T(·|x,u) = (1/2)δ_0 + (1/2)δ_1`, `c(x,u) = 1_{x ≠ u}`, `β = 1/100`, `μ₀ = (1/2, 1/2)`)
satisfying all hypotheses of Assumption 9 (`IsPartialQAssump`) with `L̂_t = 0` for all `t`, yet
failing the published Theorem 4 Part 2 bound of `arXiv:2601.00151v1` Section 4.5. -/
theorem exists_counterexample_thm4_part2 :
    ∃ (P : POMDP (Fin 2) (Set.Icc (0 : ℝ) 1) (Fin 2))
      (P_tilde : POMDP (Fin 2) (Set.Icc (0 : ℝ) 1) (Fin 2))
      (ν_Y : Measure (Set.Icc (0 : ℝ) 1)) (_ : IsProbabilityMeasure ν_Y)
      (g : Fin 2 → Set.Icc (0 : ℝ) 1 → ℝ)
      (B : Fin 1 → Set (Set.Icc (0 : ℝ) 1)) (hB : IsMeasurablePartition B)
      (γExp : Kernel (FinMemHistory (Set.Icc (0 : ℝ) 1) (Fin 2) 0) (Fin 2))
      (_ : IsMarkovKernel γExp)
      (μ₀ π_aug : Measure (FinMemHistory (Set.Icc (0 : ℝ) 1) (Fin 2) 0 × Fin 2 × Fin 2))
      (_ : IsProbabilityMeasure μ₀) (_ : IsProbabilityMeasure π_aug)
      (π_X : ProbabilityMeasure (Fin 2)) (γInit : InitPolicy (Set.Icc (0 : ℝ) 1) (Fin 2) 0)
      (γN : Kernel (FinMemHistory (Set.Icc (0 : ℝ) 1) (Fin 2) 0) (Fin 2))
      (_ : IsMarkovKernel γN)
      (M_c α_Y L_Y : ℝ),
      0 < M_c ∧ (∀ x u, |P.c x u| ≤ M_c) ∧
      Measurable (Function.uncurry g) ∧ (∀ x y, 0 ≤ g x y) ∧ (∀ x, ∫ y, g x y ∂ν_Y = 1) ∧
      (∀ x, P.O x = ν_Y.withDensity (fun y ↦ ENNReal.ofReal (g x y))) ∧
      0 ≤ α_Y ∧ (∀ x y y', |g x y - g x y'| ≤ α_Y * dist y y') ∧
      (∀ i, ∀ y ∈ B i, ∀ y' ∈ B i, dist y y' ≤ L_Y) ∧
      P.β = 1 / 100 ∧ ν_Y.real Set.univ = 1 ∧ M_c = 1 ∧ α_Y = 2 ∧ L_Y = 1 ∧
      P_tilde.T = P.T ∧ P_tilde.c = P.c ∧ P_tilde.β = P.β ∧
      P_tilde.O = binAvgObsKernel B (isMeasurablePartition_iff.mp hB).2.2 ν_Y g ∧
      IsPartialQAssump P B (isMeasurablePartition_iff.mp hB).2.2 0 γExp μ₀ π_aug M_c ∧
      (∀ h_q u,
        optQValue (statStageCost ((quantizedStatJointLaw P B
            (isMeasurablePartition_iff.mp hB).2.2 0 γExp π_aug).map discJointSwap))
            (statTransKernel ((quantizedStatJointLaw P B
            (isMeasurablePartition_iff.mp hB).2.2 0 γExp π_aug).map discJointSwap))
            P.hβ_nonneg P.hβ_lt_one h_q 0 ≤
        optQValue (statStageCost ((quantizedStatJointLaw P B
            (isMeasurablePartition_iff.mp hB).2.2 0 γExp π_aug).map discJointSwap))
            (statTransKernel ((quantizedStatJointLaw P B
            (isMeasurablePartition_iff.mp hB).2.2 0 γExp π_aug).map discJointSwap))
            P.hβ_nonneg P.hβ_lt_one h_q u) ∧
      γN = Kernel.deterministic (fun _ ↦ (0 : Fin 2)) measurable_const ∧
      (∀ t : ℕ, filterStabilityCoeff P_tilde 0 π_X π_X t = 0) ∧
      1 / (4 * (1 - P.β)) ≤
        ∫ z, |belPolicyValue P 0 (γN.comap Prod.snd measurable_snd) z - belOptValue P 0 z|
          ∂(initBelLaw P 0 π_X γInit) ∧
      (2 * M_c / (1 - P.β)) * ∑' t : ℕ, P.β ^ t * filterStabilityCoeff P_tilde 0 π_X π_X t +
          (P.β / (1 - P.β) ^ 2) * M_c * α_Y * L_Y <
        1 / (4 * (1 - P.β)) := by
  let γInit : InitPolicy UnitIcc (Fin 2) 0 :=
    ⟨fun k hk ↦ absurd hk (Nat.not_lt_zero k), fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
  let γN : Kernel (FinMemHistory UnitIcc (Fin 2) 0) (Fin 2) :=
    Kernel.deterministic (fun _ ↦ (0 : Fin 2)) measurable_const
  refine ⟨cexPOMDP, cexPOMDPTilde, unitIccMeasure, inferInstance, cexDensity, cexB, cexB_part,
    cexGammaExp, inferInstance, cexPiAug, cexPiAug, inferInstance, inferInstance, halfProbFin2,
    γInit, γN, inferInstance, 1, 2, 1, zero_lt_one, ?_, cexDensity_meas, cexDensity_nonneg,
    cexDensity_integral_eq_one, cexObsKernel_apply, by norm_num, ?_, ?_, rfl, ?_, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, cex_isPartialQAssump, cex_statQ_greedy, rfl,
    cex_filterStabilityCoeff_zero, ?_, ?_⟩
  · intro x u; dsimp [cexPOMDP]; split_ifs <;> norm_num
  · intro x y y'
    fin_cases x <;> dsimp [cexDensity]
    · rw [show 2 * (1 - y.1) - 2 * (1 - y'.1) = -(2 * (y.1 - y'.1)) by ring, abs_neg, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      rfl
    · rw [show 2 * y.1 - 2 * y'.1 = 2 * (y.1 - y'.1) by ring, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      rfl
  · intro _ y _ y' _
    rw [Subtype.dist_eq, Real.dist_eq]
    exact abs_le.mpr ⟨by linarith [y.2.1, y'.2.2], by linarith [y.2.2, y'.2.1]⟩
  · exact probReal_univ
  · have hpred := halfProbFin2_predictorUpdate_ae cexPOMDP rfl cexPOMDP_O_bind_half
    have hfb := cex_filterBelief_ae
    have hγN_comap : (γN.comap Prod.snd measurable_snd :
        Kernel (BelState (Fin 2) UnitIcc (Fin 2) 0) (Fin 2)) =
        Kernel.deterministic (fun _ : BelState (Fin 2) UnitIcc (Fin 2) 0 ↦ (0 : Fin 2))
          measurable_const := by
      ext z A hA
      rw [Kernel.comap_apply, Kernel.deterministic_apply, Kernel.deterministic_apply]
    let uOpt : BelState (Fin 2) UnitIcc (Fin 2) 0 → Fin 2 :=
      fun z ↦ if z.2.1 0 ≤ (1 / 2 : ℝ) then 0 else 1
    have huOpt_m : Measurable uOpt := Measurable.ite
      (measurableSet_le (measurable_subtype_coe.comp ((measurable_pi_apply 0).comp
        (measurable_fst.comp measurable_snd))) measurable_const)
      measurable_const measurable_const
    let γOpt : Kernel (BelState (Fin 2) UnitIcc (Fin 2) 0) (Fin 2) :=
      Kernel.deterministic uOpt huOpt_m
    have hc_bdd : ∀ x u, |cexPOMDP.c x u| ≤ (1 : ℝ) := fun x u ↦ by
      dsimp [cexPOMDP]; split_ifs <;> norm_num
    have hopt_le : ∀ z, belOptValue cexPOMDP 0 z ≤ belPolicyValue cexPOMDP 0 γOpt z := fun z ↦ by
      rw [belOptValue_def, belPolicyValue_def,
        ← mdpHistValue_ofStationary_eq (measurable_finMemBelCost cexPOMDP 0 hc_bdd)
          (abs_finMemBelCost_le cexPOMDP 0 hc_bdd) (finMemBelKernel cexPOMDP 0) γOpt cexPOMDP.β z]
      refine ciInf_le ⟨-(1 / (1 - cexPOMDP.β)), Set.forall_mem_range.mpr fun γ' ↦ ?_⟩
        (HistPolicy.ofStationary γOpt)
      have hterm : ∀ t : ℕ, ‖cexPOMDP.β ^ t * ∫ ω, finMemBelCost cexPOMDP 0 (ω t).1 (ω t).2
          ∂(mdpHistLaw (finMemBelKernel cexPOMDP 0) (Measure.dirac z) γ')‖ ≤
          1 * cexPOMDP.β ^ t := fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg cexPOMDP.hβ_nonneg t), one_mul,
          mul_comm]
        refine (mul_le_mul_of_nonneg_right (abs_integral_le_of_ae_le (ae_of_all _ fun ω ↦
          abs_finMemBelCost_le cexPOMDP 0 hc_bdd _ _)) (pow_nonneg cexPOMDP.hβ_nonneg t)).trans_eq
          ?_
        rw [one_mul]
      have hsum : Summable fun t : ℕ ↦ cexPOMDP.β ^ t *
          ∫ ω, finMemBelCost cexPOMDP 0 (ω t).1 (ω t).2
            ∂(mdpHistLaw (finMemBelKernel cexPOMDP 0) (Measure.dirac z) γ') :=
        ((summable_geometric_of_lt_one cexPOMDP.hβ_nonneg cexPOMDP.hβ_lt_one).mul_left
          1).of_norm_bounded hterm
      rw [mdpHistValue_apply]
      have hbound : |∑' t : ℕ, cexPOMDP.β ^ t * ∫ ω, finMemBelCost cexPOMDP 0 (ω t).1 (ω t).2
          ∂(mdpHistLaw (finMemBelKernel cexPOMDP 0) (Measure.dirac z) γ')| ≤
          1 / (1 - cexPOMDP.β) := by
        rw [← Real.norm_eq_abs]
        refine (norm_tsum_le_tsum_norm hsum.norm).trans
          (((summable_geometric_of_lt_one cexPOMDP.hβ_nonneg cexPOMDP.hβ_lt_one).mul_left
            1 |> Summable.tsum_le_tsum hterm hsum.norm).trans_eq ?_)
        rw [tsum_mul_left, tsum_geometric_of_lt_one cexPOMDP.hβ_nonneg cexPOMDP.hβ_lt_one,
          div_eq_mul_inv]
      exact (abs_le.mp hbound).1
    have hint_y : ∫ y : UnitIcc,
        finMemBelCost cexPOMDP 0 (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0)) 0
        ∂unitIccMeasure = 1 / 2 := by
      have hae : ∀ᵐ y ∂unitIccMeasure,
          finMemBelCost cexPOMDP 0 (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0)) 0 = y.1 := by
        filter_upwards [hfb] with y hy; simpa using cex_finMemBelCost_eq y hy 0
      rw [integral_congr_ae hae, integral_unitIccMeasure_id]
    have hint_min : ∫ y : UnitIcc,
        finMemBelCost cexPOMDP 0 (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0))
          (uOpt (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0))) ∂unitIccMeasure = 1 / 4 := by
      have hae : ∀ᵐ y ∂unitIccMeasure,
          finMemBelCost cexPOMDP 0 (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0))
            (uOpt (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0))) = min y.1 (1 - y.1) := by
        filter_upwards [hfb] with y hy
        rw [cex_finMemBelCost_eq y hy]
        by_cases hle : y.1 ≤ 1 / 2
        · have hu : uOpt (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0)) = 0 :=
            ite_eq_left_iff.mpr fun h' ↦ absurd hle h'
          rw [hu, ite_eq_left_iff.mpr fun h' ↦ absurd rfl h', min_eq_left (by linarith)]
        · have hu : uOpt (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0)) = 1 :=
            ite_eq_right_iff.mpr fun h' ↦ absurd h' hle
          rw [hu, ite_eq_right_iff.mpr fun h' ↦ absurd h' (by decide : ¬ (1 : Fin 2) = 0),
            min_eq_right (by linarith)]
      rw [integral_congr_ae hae, integral_unitIccMeasure_min]
    have hlow_ae : ∀ᵐ y ∂unitIccMeasure,
        (y.1 - min y.1 (1 - y.1)) + (cexPOMDP.β / (1 - cexPOMDP.β)) * (1 / 4) ≤
          |belPolicyValue cexPOMDP 0 (γN.comap Prod.snd measurable_snd)
              (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0)) -
            belOptValue cexPOMDP 0 (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0))| := by
      filter_upwards [hpred, hfb] with y hypred hyfb
      have h0 := cex_belPolicyValue_det_eq (fun _ ↦ (0 : Fin 2)) measurable_const hpred y hypred
      have hopt := cex_belPolicyValue_det_eq uOpt huOpt_m hpred y hypred
      dsimp only at h0 hopt
      rw [← hγN_comap] at h0
      rw [cex_finMemBelCost_eq y hyfb 0, hint_y] at h0
      simp only [↓reduceIte] at h0
      have hc_opt : finMemBelCost cexPOMDP 0 (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0))
          (uOpt (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0))) = min y.1 (1 - y.1) := by
        rw [cex_finMemBelCost_eq y hyfb]
        by_cases h : y.1 ≤ 1 / 2
        · have hu : uOpt (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0)) = 0 :=
            ite_eq_left_iff.mpr fun h' ↦ absurd h h'
          rw [hu, ite_eq_left_iff.mpr fun h' ↦ absurd rfl h', min_eq_left (by linarith)]
        · have hu : uOpt (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0)) = 1 :=
            ite_eq_right_iff.mpr fun h' ↦ absurd h' h
          rw [hu, ite_eq_right_iff.mpr fun h' ↦ absurd h' (by decide : ¬ (1 : Fin 2) = 0),
            min_eq_right (by linarith)]
      rw [hc_opt, hint_min] at hopt
      have hle_opt := hopt_le (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0))
      calc (y.1 - min y.1 (1 - y.1)) + (cexPOMDP.β / (1 - cexPOMDP.β)) * (1 / 4)
          = belPolicyValue cexPOMDP 0 (γN.comap Prod.snd measurable_snd)
              (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0)) -
            belPolicyValue cexPOMDP 0 γOpt (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0)) := by
              rw [h0, hopt]; ring
        _ ≤ belPolicyValue cexPOMDP 0 (γN.comap Prod.snd measurable_snd)
              (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0)) -
            belOptValue cexPOMDP 0 (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0)) :=
              sub_le_sub_left hle_opt _
        _ ≤ |belPolicyValue cexPOMDP 0 (γN.comap Prod.snd measurable_snd)
              (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0)) -
            belOptValue cexPOMDP 0 (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0))| :=
              le_abs_self _
    have hl_int : Integrable (fun y : UnitIcc ↦
        (y.1 - min y.1 (1 - y.1)) + (cexPOMDP.β / (1 - cexPOMDP.β)) * (1 / 4)) unitIccMeasure :=
      Integrable.of_bound
        (((measurable_subtype_coe.sub (measurable_subtype_coe.min
          (measurable_const.sub measurable_subtype_coe))).add
          measurable_const).aestronglyMeasurable)
        (2 + |cexPOMDP.β / (1 - cexPOMDP.β)| * (1 / 4)) (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · have hmin_b : |min y.1 (1 - y.1)| ≤ 1 := abs_le.mpr
              ⟨le_min (by linarith [y.2.1]) (by linarith [y.2.2]),
                (min_le_left _ _).trans y.2.2⟩
            exact (abs_sub _ _).trans (by linarith [abs_of_nonneg y.2.1, y.2.2, hmin_b])
          · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)])
    have hR_m : Measurable (fun z : BelState (Fin 2) UnitIcc (Fin 2) 0 ↦
        |belPolicyValue cexPOMDP 0 (γN.comap Prod.snd measurable_snd) z -
          belOptValue cexPOMDP 0 z|) := by
      refine continuous_abs.measurable.comp ?_
      rw [show (fun z : BelState (Fin 2) UnitIcc (Fin 2) 0 ↦
          belPolicyValue cexPOMDP 0 (γN.comap Prod.snd measurable_snd) z -
            belOptValue cexPOMDP 0 z) =
          fun z ↦ mdpPolicyValue (finMemBelCost cexPOMDP 0) (finMemBelKernel cexPOMDP 0)
            (γN.comap Prod.snd measurable_snd) cexPOMDP.β z -
          mdpOptValue (finMemBelCost cexPOMDP 0) (finMemBelKernel cexPOMDP 0) cexPOMDP.β z from
        (funext fun z ↦ by rw [belPolicyValue_def, belOptValue_def, ← mdpOptValue_def])]
      exact (measurable_mdpPolicyValue (measurable_finMemBelCost cexPOMDP 0 hc_bdd)
        (abs_finMemBelCost_le cexPOMDP 0 hc_bdd) cexPOMDP.hβ_nonneg cexPOMDP.hβ_lt_one).sub
        (measurable_mdpOptValue (finMemBelCost cexPOMDP 0) (finMemBelKernel cexPOMDP 0)
          (measurable_finMemBelCost cexPOMDP 0 hc_bdd) (abs_finMemBelCost_le cexPOMDP 0 hc_bdd)
          cexPOMDP.hβ_nonneg cexPOMDP.hβ_lt_one)
    have hR_int : Integrable (fun z : BelState (Fin 2) UnitIcc (Fin 2) 0 ↦
        |belPolicyValue cexPOMDP 0 (γN.comap Prod.snd measurable_snd) z -
          belOptValue cexPOMDP 0 z|) (initBelLaw cexPOMDP 0 halfProbFin2 γInit) :=
      Integrable.of_bound hR_m.aestronglyMeasurable (2 * (1 / (1 - cexPOMDP.β)))
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          have h1 : |belPolicyValue cexPOMDP 0 (γN.comap Prod.snd measurable_snd) z| ≤
              1 / (1 - cexPOMDP.β) := by
            rw [belPolicyValue_def]
            exact abs_mdpPolicyValue_le (abs_finMemBelCost_le cexPOMDP 0 hc_bdd)
              cexPOMDP.hβ_nonneg cexPOMDP.hβ_lt_one z
          have h2 : |belOptValue cexPOMDP 0 z| ≤ 1 / (1 - cexPOMDP.β) := by
            rw [belOptValue_def, ← mdpOptValue_def]
            exact abs_mdpOptValue_le (abs_finMemBelCost_le cexPOMDP 0 hc_bdd)
              cexPOMDP.hβ_nonneg cexPOMDP.hβ_lt_one z
          exact (abs_sub _ _).trans (by linarith))
    have hR_eq : ∫ z, |belPolicyValue cexPOMDP 0 (γN.comap Prod.snd measurable_snd) z -
        belOptValue cexPOMDP 0 z| ∂(initBelLaw cexPOMDP 0 halfProbFin2 γInit) =
        ∫ y : UnitIcc, |belPolicyValue cexPOMDP 0 (γN.comap Prod.snd measurable_snd)
            (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0)) -
          belOptValue cexPOMDP 0 (halfProbFin2, (fun _ : Fin 1 ↦ y, Fin.elim0))|
          ∂unitIccMeasure := by
      rw [cex_initBelLaw_eq, integral_map (by fun_prop) hR_m.aestronglyMeasurable]
    have hl_val : ∫ y : UnitIcc,
        ((y.1 - min y.1 (1 - y.1)) + (cexPOMDP.β / (1 - cexPOMDP.β)) * (1 / 4))
        ∂unitIccMeasure = 1 / (4 * (1 - cexPOMDP.β)) := by
      have hi_id : Integrable (fun y : UnitIcc ↦ y.1) unitIccMeasure :=
        Integrable.of_bound measurable_subtype_coe.aestronglyMeasurable 1
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_of_nonneg y.2.1]; exact y.2.2)
      have hi_min : Integrable (fun y : UnitIcc ↦ min y.1 (1 - y.1)) unitIccMeasure :=
        Integrable.of_bound (measurable_subtype_coe.min
          (measurable_const.sub measurable_subtype_coe)).aestronglyMeasurable 1
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨le_min (by linarith [y.2.1])
              (by linarith [y.2.2]), (min_le_left _ _).trans y.2.2⟩)
      change ∫ y : UnitIcc,
          (((fun y' : UnitIcc ↦ y'.1) - (fun y' : UnitIcc ↦ min y'.1 (1 - y'.1))) y +
            (cexPOMDP.β / (1 - cexPOMDP.β)) * (1 / 4)) ∂unitIccMeasure = _
      rw [integral_add (hi_id.sub hi_min) (integrable_const _)]
      dsimp only [Pi.sub_apply]
      rw [integral_sub hi_id hi_min, integral_unitIccMeasure_id, integral_unitIccMeasure_min,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
      dsimp [cexPOMDP]; norm_num
    rw [hR_eq, ← hl_val]
    refine integral_mono_ae hl_int ?_ hlow_ae
    rw [cex_initBelLaw_eq γInit] at hR_int
    exact (integrable_map_measure hR_m.aestronglyMeasurable (by fun_prop)).mp hR_int
  · simp_rw [cex_filterStabilityCoeff_zero, mul_zero, tsum_zero, mul_zero, zero_add]
    dsimp [cexPOMDP]; norm_num

end CounterexampleHelpers

end Papers.arxiv_2601_00151
