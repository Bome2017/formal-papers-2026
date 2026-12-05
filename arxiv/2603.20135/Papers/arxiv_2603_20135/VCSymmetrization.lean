module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-Yu Hsu, Shubhanshu Shekhar,
   "Classifier-Based Nonparametric Sequential Hypothesis Testing", arXiv:2603.20135 (v1),
   https://arxiv.org/abs/2603.20135v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Shattering
public import Papers.arxiv_2603_20135.TrainingDefs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Vapnik–Chervonenkis Double-Sample Symmetrization and Empirical Confusion Concentration

Vapnik–Chervonenkis double-sample symmetrization (`4 s(\mathcal{C}, 2N) e^{-N \gamma^2 / 8}`) for
countable nonempty families of measurable subsets via Chebyshev ghost-sample desymmetrization and
Rademacher coordinate-swap Hoeffding concentration, together with its specialization to single-cell
empirical confusion probabilities under `offlineMeasure P N` for both countable and countably
approximated (`IsCountablyApproximatedClass`) classifier families, from Appendix D of Chia-Yu Hsu
and Shubhanshu Shekhar, *Classifier-Based Nonparametric Sequential Hypothesis Testing*
(`arXiv:2603.20135v1`), formalized under standard Lean axioms.

## Main declarations

* Vapnik–Chervonenkis double-sample symmetrization inequality:
  `Papers.arxiv_2603_20135.vc_symmetrization_indicator_tail_le`,
  `Papers.arxiv_2603_20135.vc_symmetrization_tail_le`.
* Single-cell empirical confusion concentration under `offlineMeasure P N`:
  `offlineMeasure_exists_abs_empiricalConfusionProb_sub_gt_le`,
  `offlineMeasure_exists_abs_empiricalConfusionProb_sub_gt_le_of_approximated`.

## Source correspondence

* Appendix D (`\label{proof:assumption}`, Wasserman Theorem 22.18):
  `vc_symmetrization_indicator_tail_le`, `vc_symmetrization_tail_le`,
  `offlineMeasure_exists_abs_empiricalConfusionProb_sub_gt_le`,
  `offlineMeasure_exists_abs_empiricalConfusionProb_sub_gt_le_of_approximated`.

## Formalization Notes

* In Appendix D (`\label{eq:ve_assumption_5}` and Proposition D.1, `arXiv:2603.20135v1`), uniform VC
  concentration over uncountable measurable families $\mathcal{G}$ requires a
  pointwise-measurability (`IsCountablyApproximatedClass 𝒢`) regularity condition; see
  `README.md#formalization-notes`
  and `Papers/arxiv_2603_20135/ErrataAndWitnesses.lean` for an uncountable VC-1 counterexample.
-/

@[expose] public section

namespace Papers.arxiv_2603_20135

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

/-! ### Vapnik–Chervonenkis Double-Sample Symmetrization Inequality -/

section VCSymmetrization

private noncomputable def empSetProb {𝒳 : Type*} (N : ℕ) (x : Fin N → 𝒳) (C : Set 𝒳) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, C.indicator (1 : 𝒳 → ℝ) (x i)

private lemma empSetProb_eq_empiricalExpectation {𝒳 : Type*} (N : ℕ) (x : Fin N → 𝒳)
    (C : Set 𝒳) : empSetProb N x C = empiricalExpectation x (C.indicator (1 : 𝒳 → ℝ)) := by
  rw [empSetProb, empiricalExpectation_def, Fintype.card_fin]

private lemma measurable_empSetProb {𝒳 : Type*} [MeasurableSpace 𝒳] {N : ℕ} {C : Set 𝒳}
    (hC : MeasurableSet C) : Measurable (fun x : Fin N → 𝒳 ↦ empSetProb N x C) := by
  simp_rw [empSetProb_eq_empiricalExpectation]
  exact measurable_empiricalExpectation (measurable_one.indicator hC)

private lemma measureReal_abs_empSetProb_sub_le_half_ge_half {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) {C : Set 𝒳}
    (hC : MeasurableSet C) {γ : ℝ} (hγ : 0 < γ) (hNγ : 2 ≤ (N : ℝ) * γ ^ 2) :
    (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin N ↦ μ).real
      {x' : Fin N → 𝒳 | |empSetProb N x' C - μ.real C| ≤ γ / 2} := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let μN : Measure (Fin N → 𝒳) := Measure.pi fun _ : Fin N ↦ μ
  let f : 𝒳 → ℝ := C.indicator (1 : 𝒳 → ℝ)
  have hf_meas : Measurable f := measurable_one.indicator hC
  have hf_mem : MemLp f 2 μ := MemLp.of_bound hf_meas.aestronglyMeasurable 1
    (ae_of_all μ fun a ↦ by dsimp [f]; by_cases ha : a ∈ C <;> simp [ha])
  have hf_int_val : ∫ a, f a ∂μ = μ.real C := integral_indicator_one hC
  have hvar_le : Var[f; μ] ≤ 1 / 4 := by
    rw [variance_eq_integral hf_mem.aemeasurable, hf_int_val]
    set p : ℝ := μ.real C
    have hpt : (fun a ↦ (f a - p) ^ 2) = fun a ↦ (1 - 2 * p) * f a + p ^ 2 := by
      ext a; dsimp [f]; (by_cases ha : a ∈ C <;> simp [ha]); ring
    rw [hpt, integral_add ((hf_mem.integrable one_le_two).const_mul _) (integrable_const _),
      integral_const_mul, hf_int_val, integral_const, probReal_univ, one_smul]
    nlinarith [sq_nonneg (p - 1 / 2)]
  let sqDev : (Fin N → 𝒳) → ℝ := fun x' ↦ (empSetProb N x' C - μ.real C) ^ 2
  have hsq_eq : sqDev = fun x' ↦ (empiricalExpectation x' f - ∫ a, f a ∂μ) ^ 2 := by
    ext x'; dsimp only [sqDev]; rw [empSetProb_eq_empiricalExpectation, hf_int_val]
  have hsq_int_able : Integrable sqDev μN := by
    rw [hsq_eq]
    exact ((memLp_empiricalExpectation (fun i ↦ measurable_pi_apply i)
      (fun i ↦ (measurePreserving_eval (fun _ : Fin N ↦ μ) i).map_eq) hf_mem).sub
      (memLp_const _)).integrable_sq
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmse : ∫ x', sqDev x' ∂μN ≤ 1 / (4 * (N : ℝ)) := by
    rw [hsq_eq, integral_sq_empiricalExpectation_sub (fun i ↦ measurable_pi_apply i)
      (fun i ↦ (measurePreserving_eval (fun _ : Fin N ↦ μ) i).map_eq)
      (fun _ _ hij ↦ (iIndepFun_pi (μ := fun _ : Fin N ↦ μ) fun _ ↦ aemeasurable_id).indepFun hij)
      hf_mem, Fintype.card_fin]
    exact (div_le_div_of_nonneg_right hvar_le hN_pos.le).trans_eq (by ring)
  let G : Set (Fin N → 𝒳) := {x' | |empSetProb N x' C - μ.real C| ≤ γ / 2}
  have hG_meas : MeasurableSet G := measurableSet_le
    (continuous_abs.measurable.comp ((measurable_empSetProb hC).sub measurable_const))
    measurable_const
  have hmarkov : (γ / 2) ^ 2 * μN.real Gᶜ ≤ 1 / (4 * (N : ℝ)) := by
    calc (γ / 2) ^ 2 * μN.real Gᶜ
        = ∫ _ in Gᶜ, (γ / 2) ^ 2 ∂μN := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x' in Gᶜ, sqDev x' ∂μN := setIntegral_mono_on integrableOn_const
          hsq_int_able.integrableOn hG_meas.compl fun x' hx' ↦ by
            have hlt : γ / 2 < |empSetProb N x' C - μ.real C| := not_le.mp hx'
            dsimp [sqDev]
            nlinarith [sq_abs (empSetProb N x' C - μ.real C)]
      _ ≤ ∫ x', sqDev x' ∂μN :=
          setIntegral_le_integral hsq_int_able (ae_of_all _ fun _ ↦ sq_nonneg _)
      _ ≤ 1 / (4 * (N : ℝ)) := hmse
  have hGc_le : μN.real Gᶜ ≤ 1 / 2 := by
    have h1 : μN.real Gᶜ * ((N : ℝ) * γ ^ 2) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left hmarkov (by positivity : (0 : ℝ) ≤ 4 * (N : ℝ))
      have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
      have hrhs : 4 * (N : ℝ) * (1 / (4 * (N : ℝ))) = 1 := by field_simp
      linarith [show 4 * (N : ℝ) * ((γ / 2) ^ 2 * μN.real Gᶜ) =
        μN.real Gᶜ * ((N : ℝ) * γ ^ 2) by ring]
    nlinarith [(measureReal_nonneg : 0 ≤ μN.real Gᶜ)]
  have hsum : μN.real G + μN.real Gᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hG_meas.compl, Set.union_compl_self, probReal_univ]
  linarith

private lemma measureReal_bad_le_two_mul_double_bad {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) [IsProbabilityMeasure μ] {𝒞 : Set (Set 𝒳)} (h𝒞_cnt : 𝒞.Countable)
    (h𝒞_ne : 𝒞.Nonempty) (h𝒞_meas : ∀ C ∈ 𝒞, MeasurableSet C) {N : ℕ} (hN : 1 ≤ N)
    {γ : ℝ} (hγ : 0 < γ) (hNγ : 2 ≤ (N : ℝ) * γ ^ 2) :
    MeasurableSet {p : (Fin N → 𝒳) × (Fin N → 𝒳) |
        ∃ C ∈ 𝒞, γ / 2 < |empSetProb N p.1 C - empSetProb N p.2 C|} ∧
      (Measure.pi fun _ : Fin N ↦ μ).real
          {x : Fin N → 𝒳 | ∃ C ∈ 𝒞, γ < |empSetProb N x C - μ.real C|} ≤
        2 * ((Measure.pi fun _ : Fin N ↦ μ).prod (Measure.pi fun _ : Fin N ↦ μ)).real
          {p : (Fin N → 𝒳) × (Fin N → 𝒳) |
            ∃ C ∈ 𝒞, γ / 2 < |empSetProb N p.1 C - empSetProb N p.2 C|} := by
  classical
  let μN : Measure (Fin N → 𝒳) := Measure.pi fun _ : Fin N ↦ μ
  obtain ⟨cSeq, rfl⟩ := h𝒞_cnt.exists_eq_range h𝒞_ne
  have hc_meas : ∀ n, MeasurableSet (cSeq n) := fun n ↦ h𝒞_meas _ (mem_range_self n)
  let E : ℕ → Set (Fin N → 𝒳) := fun n ↦ {x | γ < |empSetProb N x (cSeq n) - μ.real (cSeq n)|}
  let G : ℕ → Set (Fin N → 𝒳) :=
    fun n ↦ {x' | |empSetProb N x' (cSeq n) - μ.real (cSeq n)| ≤ γ / 2}
  let D : ℕ → Set (Fin N → 𝒳) := fun n ↦ E n \ ⋃ m ∈ Finset.range n, E m
  let F : Set ((Fin N → 𝒳) × (Fin N → 𝒳)) :=
    {p | ∃ C ∈ range cSeq, γ / 2 < |empSetProb N p.1 C - empSetProb N p.2 C|}
  have hF_eq : F = ⋃ n : ℕ,
      {p : (Fin N → 𝒳) × (Fin N → 𝒳) |
        γ / 2 < |empSetProb N p.1 (cSeq n) - empSetProb N p.2 (cSeq n)|} := by
    ext p; simp [F]
  have hF_meas : MeasurableSet F := by
    rw [hF_eq]
    exact MeasurableSet.iUnion fun n ↦ measurableSet_lt measurable_const
      (continuous_abs.measurable.comp
        (((measurable_empSetProb (hc_meas n)).comp measurable_fst).sub
          ((measurable_empSetProb (hc_meas n)).comp measurable_snd)))
  refine ⟨hF_meas, ?_⟩
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦ measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((measurable_empSetProb (hc_meas n)).sub measurable_const))
  have hG_meas : ∀ n, MeasurableSet (G n) := fun n ↦ measurableSet_le
    (continuous_abs.measurable.comp ((measurable_empSetProb (hc_meas n)).sub measurable_const))
    measurable_const
  have hD_meas : ∀ n, MeasurableSet (D n) := fun n ↦
    (hE_meas n).diff (Finset.measurableSet_biUnion _ fun m _ ↦ hE_meas m)
  have hD_disj : Pairwise fun i j ↦ Disjoint (D i) (D j) := fun i j hij ↦ by
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.disjoint_left.mpr fun x hxi hxj ↦
        hxj.2 (Set.mem_biUnion (Finset.mem_range.mpr hlt) hxi.1)
    · exact Disjoint.symm (Set.disjoint_left.mpr fun x hxj hxi ↦
        hxi.2 (Set.mem_biUnion (Finset.mem_range.mpr hgt) hxj.1))
  have hD_union : (⋃ n : ℕ, D n) = {x | ∃ C ∈ range cSeq, γ < |empSetProb N x C - μ.real C|} := by
    ext x; simp only [mem_iUnion, mem_range, exists_exists_eq_and, mem_ofPred_eq]
    refine ⟨fun ⟨n, hx⟩ ↦ ⟨n, hx.1⟩, fun hex ↦ ⟨Nat.find hex, Nat.find_spec hex, ?_⟩⟩
    intro hmem
    simp only [mem_iUnion, Finset.mem_range] at hmem
    obtain ⟨m, hm, hxm⟩ := hmem
    exact Nat.find_min hex hm hxm
  have hDG_disj : Pairwise fun i j ↦ Disjoint (D i ×ˢ G i) (D j ×ˢ G j) := fun i j hij ↦
    Set.disjoint_left.mpr fun p hpi hpj ↦ Set.disjoint_left.mp (hD_disj hij) hpi.1 hpj.1
  have hDG_sub : (⋃ n : ℕ, D n ×ˢ G n) ⊆ F := by
    rintro ⟨x, x'⟩ hx
    obtain ⟨n, hxD, hx'G⟩ := mem_iUnion.mp hx
    have h1 : γ < |empSetProb N x (cSeq n) - μ.real (cSeq n)| := hxD.1
    have h2 : |empSetProb N x' (cSeq n) - μ.real (cSeq n)| ≤ γ / 2 := hx'G
    refine ⟨cSeq n, mem_range_self n, ?_⟩
    have htri := abs_sub_le (empSetProb N x (cSeq n)) (empSetProb N x' (cSeq n))
      (μ.real (cSeq n))
    linarith
  have hG_half : ∀ n, ENNReal.ofReal (1 / 2 : ℝ) ≤ μN (G n) := fun n ↦
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μN _)).mpr
      (measureReal_abs_empSetProb_sub_le_half_ge_half μ hN (hc_meas n) hγ hNγ)
  have hprod_ge : μN {x | ∃ C ∈ range cSeq, γ < |empSetProb N x C - μ.real C|} *
      ENNReal.ofReal (1 / 2 : ℝ) ≤ (μN.prod μN) F := by
    calc μN {x | ∃ C ∈ range cSeq, γ < |empSetProb N x C - μ.real C|} *
            ENNReal.ofReal (1 / 2 : ℝ)
        = (∑' n : ℕ, μN (D n)) * ENNReal.ofReal (1 / 2 : ℝ) := by
          rw [← hD_union, measure_iUnion hD_disj hD_meas]
      _ = ∑' n : ℕ, μN (D n) * ENNReal.ofReal (1 / 2 : ℝ) := ENNReal.tsum_mul_right.symm
      _ ≤ ∑' n : ℕ, μN (D n) * μN (G n) := tsum_le_tsum fun n ↦ by gcongr; exact hG_half n
      _ = ∑' n : ℕ, (μN.prod μN) (D n ×ˢ G n) := by simp_rw [Measure.prod_prod]
      _ = (μN.prod μN) (⋃ n : ℕ, D n ×ˢ G n) :=
          (measure_iUnion hDG_disj fun n ↦ (hD_meas n).prod (hG_meas n)).symm
      _ ≤ (μN.prod μN) F := measure_mono hDG_sub
  have hreal := ENNReal.toReal_mono (measure_ne_top (μN.prod μN) F) hprod_ge
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hreal
  change μN.real _ * (1 / 2) ≤ (μN.prod μN).real F at hreal
  linarith

private lemma card_inv_sum_rademacher_gt_le_two_mul_exp {N : ℕ} (hN : 1 ≤ N) {v : Fin N → ℝ}
    (hv : ∀ i, |v i| ≤ 1) {γ : ℝ} (hγ : 0 < γ) :
    ((Fintype.card (Fin N → Bool) : ℝ)⁻¹) *
        (∑ ε : Fin N → Bool,
          {ε' : Fin N → Bool |
            γ / 2 < |(N : ℝ)⁻¹ * ∑ i : Fin N, cond (ε' i) (v i) (-v i)|}.indicator
            (1 : (Fin N → Bool) → ℝ) ε) ≤
      2 * Real.exp (-(N : ℝ) * γ ^ 2 / 8) := by
  let t : ℝ := γ / 2
  have ht : 0 < t := half_pos hγ
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let flip : (Fin N → Bool) ≃ (Fin N → Bool) :=
    { toFun := fun ε i ↦ !ε i
      invFun := fun ε i ↦ !ε i
      left_inv := fun ε ↦ by ext i; simp
      right_inv := fun ε ↦ by ext i; simp }
  let Ev : Set (Fin N → Bool) :=
    {ε' | γ / 2 < |(N : ℝ)⁻¹ * ∑ i : Fin N, cond (ε' i) (v i) (-v i)|}
  have hpt : ∀ ε : Fin N → Bool,
      Ev.indicator (1 : (Fin N → Bool) → ℝ) ε ≤
        Real.exp (t * ((∑ i : Fin N, cond (ε i) (v i) (-v i)) - (N : ℝ) * (γ / 2))) +
          Real.exp (t * ((∑ i : Fin N, cond (flip ε i) (v i) (-v i)) - (N : ℝ) * (γ / 2))) := by
    intro ε
    by_cases hlt : ε ∈ Ev
    · rw [indicator_of_mem hlt, Pi.one_apply]
      change γ / 2 < |(N : ℝ)⁻¹ * ∑ i : Fin N, cond (ε i) (v i) (-v i)| at hlt
      rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)] at hlt
      have hmul : (N : ℝ) * (γ / 2) < |∑ i : Fin N, cond (ε i) (v i) (-v i)| := by
        have := mul_lt_mul_of_pos_left hlt hN_pos
        rwa [mul_inv_cancel_left₀ hN_pos.ne'] at this
      rcases lt_abs.mp hmul with hpos | hneg
      · have h1 : 1 ≤ Real.exp (t * ((∑ i, cond (ε i) (v i) (-v i)) - (N : ℝ) * (γ / 2))) :=
          Real.one_le_exp (mul_nonneg ht.le (sub_nonneg.mpr hpos.le))
        linarith [Real.exp_pos (t * ((∑ i, cond (flip ε i) (v i) (-v i)) - (N : ℝ) * (γ / 2)))]
      · have hfl : (∑ i : Fin N, cond (flip ε i) (v i) (-v i)) =
            -∑ i : Fin N, cond (ε i) (v i) (-v i) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by dsimp [flip]; cases ε i <;> simp
        have hneg' : (N : ℝ) * (γ / 2) < ∑ i : Fin N, cond (flip ε i) (v i) (-v i) := by linarith
        have h2 : 1 ≤ Real.exp (t * ((∑ i, cond (flip ε i) (v i) (-v i)) - (N : ℝ) * (γ / 2))) :=
          Real.one_le_exp (mul_nonneg ht.le (sub_nonneg.mpr hneg'.le))
        linarith [Real.exp_pos (t * ((∑ i, cond (ε i) (v i) (-v i)) - (N : ℝ) * (γ / 2)))]
    · rw [indicator_of_notMem hlt]; positivity
  have hneg_sum : (∑ ε : Fin N → Bool,
        Real.exp (t * ((∑ i : Fin N, cond (flip ε i) (v i) (-v i)) - (N : ℝ) * (γ / 2)))) =
      ∑ ε : Fin N → Bool,
        Real.exp (t * ((∑ i : Fin N, cond (ε i) (v i) (-v i)) - (N : ℝ) * (γ / 2))) :=
    Fintype.sum_equiv flip _ _ fun _ ↦ rfl
  have hsum_le : (∑ ε : Fin N → Bool, Ev.indicator (1 : (Fin N → Bool) → ℝ) ε) ≤
      2 * Real.exp (-t * ((N : ℝ) * (γ / 2))) *
        ∑ ε : Fin N → Bool, Real.exp (t * ∑ i : Fin N, cond (ε i) (v i) (-v i)) := by
    refine (Finset.sum_le_sum fun ε _ ↦ hpt ε).trans_eq ?_
    rw [Finset.sum_add_distrib, hneg_sum, ← two_mul, mul_assoc,
      Finset.mul_sum Finset.univ _ (Real.exp (-t * ((N : ℝ) * (γ / 2))))]
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun ε _ ↦ ?_)
    rw [← Real.exp_add]; congr 1; ring
  have hmgf : (∑ ε : Fin N → Bool, Real.exp (t * ∑ i : Fin N, cond (ε i) (v i) (-v i))) ≤
      ((Fintype.card (Fin N → Bool) : ℝ)) * Real.exp ((N : ℝ) * (t ^ 2 / 2)) := by
    have hprod : (∑ ε : Fin N → Bool, Real.exp (t * ∑ i : Fin N, cond (ε i) (v i) (-v i))) =
        ∏ i : Fin N, (2 * Real.cosh (t * v i)) := by
      simp_rw [Finset.mul_sum, Real.exp_sum]
      rw [show (∑ ε : Fin N → Bool, ∏ i : Fin N, Real.exp (t * cond (ε i) (v i) (-v i))) =
          ∏ i : Fin N, ∑ b : Bool, Real.exp (t * cond b (v i) (-v i)) by
        simpa only [Fintype.piFinset_univ] using
          (Finset.prod_univ_sum (t := fun _ : Fin N ↦ Finset.univ)
            (f := fun i (b : Bool) ↦ Real.exp (t * cond b (v i) (-v i)))).symm]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_bool, Real.cosh_eq]
      simp [mul_neg]; ring
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
      show (Fintype.card (Fin N → Bool) : ℝ) = (2 : ℝ) ^ N by simp]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∏ i : Fin N, Real.cosh (t * v i)
        ≤ ∏ i : Fin N, Real.exp ((t * v i) ^ 2 / 2) := by
          gcongr with i; exact Real.cosh_le_exp_half_sq (t * v i)
      _ = Real.exp (∑ i : Fin N, (t * v i) ^ 2 / 2) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp ((N : ℝ) * (t ^ 2 / 2)) := by
          refine Real.exp_le_exp.mpr ((Finset.sum_le_sum (g := fun _ ↦ t ^ 2 / 2)
            fun i _ ↦ ?_).trans_eq ?_)
          · obtain ⟨h1, h2⟩ := abs_le.mp (hv i)
            have hv2 : (v i) ^ 2 ≤ 1 := by nlinarith
            nlinarith [sq_nonneg t, mul_pow t (v i) 2]
          · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < Fintype.card (Fin N → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  calc ((Fintype.card (Fin N → Bool) : ℝ)⁻¹) *
          (∑ ε : Fin N → Bool, Ev.indicator (1 : (Fin N → Bool) → ℝ) ε)
      ≤ ((Fintype.card (Fin N → Bool) : ℝ)⁻¹) *
          (2 * Real.exp (-t * ((N : ℝ) * (γ / 2))) *
            (((Fintype.card (Fin N → Bool) : ℝ)) * Real.exp ((N : ℝ) * (t ^ 2 / 2)))) :=
        mul_le_mul_of_nonneg_left
          (hsum_le.trans (mul_le_mul_of_nonneg_left hmgf (by positivity)))
          (inv_nonneg.mpr hcard_pos.le)
    _ = 2 * (Real.exp (-t * ((N : ℝ) * (γ / 2))) * Real.exp ((N : ℝ) * (t ^ 2 / 2))) := by
        have hne := hcard_pos.ne'; field_simp
    _ = 2 * Real.exp (-(N : ℝ) * γ ^ 2 / 8) := by
        rw [← Real.exp_add]; congr 2; dsimp [t]; ring

private def pairCoordSwap {𝒳 : Type*} {N : ℕ} (ε : Fin N → Bool)
    (p : (Fin N → 𝒳) × (Fin N → 𝒳)) : (Fin N → 𝒳) × (Fin N → 𝒳) :=
  (fun i ↦ cond (ε i) (p.1 i) (p.2 i), fun i ↦ cond (ε i) (p.2 i) (p.1 i))

private lemma measurePreserving_pairCoordSwap {𝒳 : Type*} [MeasurableSpace 𝒳] {N : ℕ}
    (μ : Measure 𝒳) [IsProbabilityMeasure μ] (ε : Fin N → Bool) :
    MeasurePreserving (pairCoordSwap (𝒳 := 𝒳) ε)
      ((Measure.pi fun _ : Fin N ↦ μ).prod (Measure.pi fun _ : Fin N ↦ μ))
      ((Measure.pi fun _ : Fin N ↦ μ).prod (Measure.pi fun _ : Fin N ↦ μ)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow 𝒳 𝒳 (Fin N)
  let f (i : Fin N) : 𝒳 × 𝒳 → 𝒳 × 𝒳 := cond (ε i) id Prod.swap
  have mp_f : ∀ i : Fin N, MeasurePreserving (f i) (μ.prod μ) (μ.prod μ) := fun i ↦ by
    dsimp [f]; cases ε i <;> simp [MeasurePreserving.id, Measure.measurePreserving_swap]
  have mp2 := measurePreserving_arrowProdEquivProdArrow 𝒳 𝒳 (Fin N) (fun _ ↦ μ) (fun _ ↦ μ)
  rw [← show (e1 ∘ (fun (z : Fin N → 𝒳 × 𝒳) i ↦ f i (z i)) ∘ e1.symm) = pairCoordSwap ε by
    ext p i <;> cases hε : ε i <;> simp [e1, f, pairCoordSwap, hε,
      MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]]
  exact mp2.comp ((measurePreserving_pi _ _ mp_f).comp mp2.symm)

/-- **Vapnik–Chervonenkis double-sample symmetrization inequality** (`Set.indicator` form): for any
probability measure `μ` on `𝒳`, countable nonempty family `𝒞` of measurable subsets, sample size
`1 ≤ N`, and threshold `0 < γ`, the uniform empirical deviation probability over `𝒞` is bounded by
`4 * growthFunction 𝒞 (2 * N) * exp (- N * γ^2 / 8)`. -/
theorem vc_symmetrization_indicator_tail_le {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] {𝒞 : Set (Set 𝒳)} (h𝒞_cnt : 𝒞.Countable) (h𝒞_ne : 𝒞.Nonempty)
    (h𝒞_meas : ∀ C ∈ 𝒞, MeasurableSet C) {N : ℕ} (hN : 1 ≤ N) {γ : ℝ} (hγ : 0 < γ) :
    (Measure.pi fun _ : Fin N ↦ μ).real
        {x : Fin N → 𝒳 | ∃ C ∈ 𝒞,
          γ < |(N : ℝ)⁻¹ * (∑ i : Fin N, C.indicator (1 : 𝒳 → ℝ) (x i)) - μ.real C|} ≤
      4 * (growthFunction 𝒞 (2 * N) : ℝ) * Real.exp (-(N : ℝ) * γ ^ 2 / 8) := by
  classical
  let μN : Measure (Fin N → 𝒳) := Measure.pi fun _ : Fin N ↦ μ
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hgf_pos : (1 : ℝ) ≤ (growthFunction 𝒞 (2 * N) : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (card_tupleTrace_pos h𝒞_ne fun _ : Fin (2 * N) ↦ x₀)).trans
      (card_tupleTrace_le_growthFunction 𝒞 _)
  rcases lt_or_ge ((N : ℝ) * γ ^ 2) 2 with hsmall | hNγ
  · have hexp : (3 / 4 : ℝ) ≤ Real.exp (-(N : ℝ) * γ ^ 2 / 8) := by
      linarith [Real.add_one_le_exp (-(N : ℝ) * γ ^ 2 / 8)]
    have hlhs : μN.real {x : Fin N → 𝒳 | ∃ C ∈ 𝒞,
        γ < |(N : ℝ)⁻¹ * (∑ i : Fin N, C.indicator (1 : 𝒳 → ℝ) (x i)) - μ.real C|} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    nlinarith [Real.exp_pos (-(N : ℝ) * γ ^ 2 / 8)]
  · obtain ⟨hF_meas, hdesym⟩ :=
      measureReal_bad_le_two_mul_double_bad μ h𝒞_cnt h𝒞_ne h𝒞_meas hN hγ hNγ
    let F : Set ((Fin N → 𝒳) × (Fin N → 𝒳)) :=
      {p | ∃ C ∈ 𝒞, γ / 2 < |empSetProb N p.1 C - empSetProb N p.2 C|}
    let oneF : ((Fin N → 𝒳) × (Fin N → 𝒳)) → ℝ := 1
    let dbl (p : (Fin N → 𝒳) × (Fin N → 𝒳)) : Fin (2 * N) → 𝒳 :=
      Fin.append p.1 p.2 ∘ Fin.cast (Nat.two_mul N)
    let inlIdx (i : Fin N) : Fin (2 * N) := Fin.cast (Nat.two_mul N).symm (Fin.castAdd N i)
    let inrIdx (i : Fin N) : Fin (2 * N) := Fin.cast (Nat.two_mul N).symm (Fin.natAdd N i)
    let diffVec (s : Finset (Fin (2 * N))) (i : Fin N) : ℝ :=
      (if inlIdx i ∈ s then (1 : ℝ) else 0) - (if inrIdx i ∈ s then (1 : ℝ) else 0)
    have hdiff_bdd : ∀ s i, |diffVec s i| ≤ 1 := fun s i ↦ by
      dsimp [diffVec]; split_ifs <;> norm_num
    let badSign (s : Finset (Fin (2 * N))) : Set (Fin N → Bool) :=
      {ε' | γ / 2 < |(N : ℝ)⁻¹ * ∑ i : Fin N, cond (ε' i) (diffVec s i) (-diffVec s i)|}
    let avgInd (p : (Fin N → 𝒳) × (Fin N → 𝒳)) : ℝ :=
      ((Fintype.card (Fin N → Bool) : ℝ)⁻¹) *
        ∑ ε : Fin N → Bool, F.indicator oneF (pairCoordSwap ε p)
    have hpt_avg : ∀ p, avgInd p ≤
        2 * (growthFunction 𝒞 (2 * N) : ℝ) * Real.exp (-(N : ℝ) * γ ^ 2 / 8) := fun p ↦ by
      have hind_le : ∀ ε : Fin N → Bool, F.indicator oneF (pairCoordSwap ε p) ≤
          ∑ s ∈ tupleTrace 𝒞 (dbl p),
            (badSign s).indicator (1 : (Fin N → Bool) → ℝ) ε := fun ε ↦ by
        by_cases hpF : pairCoordSwap ε p ∈ F
        · rw [indicator_of_mem hpF]; dsimp only [oneF, Pi.one_apply]
          obtain ⟨C, hC, hgt⟩ := hpF
          let sC : Finset (Fin (2 * N)) := Finset.univ.filter fun k ↦ dbl p k ∈ C
          have hsC : sC ∈ tupleTrace 𝒞 (dbl p) := filter_mem_tupleTrace hC (dbl p)
          have hswap_eq : empSetProb N (pairCoordSwap ε p).1 C -
              empSetProb N (pairCoordSwap ε p).2 C =
              (N : ℝ)⁻¹ * ∑ i : Fin N, cond (ε i) (diffVec sC i) (-diffVec sC i) := by
            rw [empSetProb, empSetProb, ← mul_sub, ← Finset.sum_sub_distrib]
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hl : (inlIdx i ∈ sC) ↔ p.1 i ∈ C := by
              simp only [sC, Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp only [dbl, inlIdx, Function.comp_apply]
              rw [Fin.cast_cast, Fin.cast_eq_self, Fin.append_left]
            have hr : (inrIdx i ∈ sC) ↔ p.2 i ∈ C := by
              simp only [sC, Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp only [dbl, inrIdx, Function.comp_apply]
              rw [Fin.cast_cast, Fin.cast_eq_self, Fin.append_right]
            cases hε : ε i <;>
              by_cases h1 : p.1 i ∈ C <;> by_cases h2 : p.2 i ∈ C <;>
              simp [pairCoordSwap, diffVec, hε, hl, hr, h1, h2]
          have hmem_sign : ε ∈ badSign sC := by
            change γ / 2 < |(N : ℝ)⁻¹ * ∑ i : Fin N, cond (ε i) (diffVec sC i) (-diffVec sC i)|
            rwa [← hswap_eq]
          refine (show (1 : ℝ) = (badSign sC).indicator (1 : (Fin N → Bool) → ℝ) ε by
              rw [indicator_of_mem hmem_sign, Pi.one_apply]).trans_le ?_
          exact Finset.single_le_sum
            (f := fun s ↦ (badSign s).indicator (1 : (Fin N → Bool) → ℝ) ε)
            (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) ε) hsC
        · rw [indicator_of_notMem hpF]
          exact Finset.sum_nonneg fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) ε
      have hcard_nn : 0 ≤ ((Fintype.card (Fin N → Bool) : ℝ)⁻¹) := by positivity
      calc avgInd p
          ≤ ((Fintype.card (Fin N → Bool) : ℝ)⁻¹) * ∑ ε : Fin N → Bool, ∑ s ∈ tupleTrace 𝒞 (dbl p),
              (badSign s).indicator (1 : (Fin N → Bool) → ℝ) ε :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ hind_le ε) hcard_nn
        _ = ∑ s ∈ tupleTrace 𝒞 (dbl p), (((Fintype.card (Fin N → Bool) : ℝ)⁻¹) *
              ∑ ε : Fin N → Bool, (badSign s).indicator (1 : (Fin N → Bool) → ℝ) ε) := by
            rw [Finset.sum_comm, Finset.mul_sum]
        _ ≤ ∑ _s ∈ tupleTrace 𝒞 (dbl p), 2 * Real.exp (-(N : ℝ) * γ ^ 2 / 8) :=
            Finset.sum_le_sum fun s _ ↦
              card_inv_sum_rademacher_gt_le_two_mul_exp hN (hdiff_bdd s) hγ
        _ = ((tupleTrace 𝒞 (dbl p)).card : ℝ) * (2 * Real.exp (-(N : ℝ) * γ ^ 2 / 8)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (growthFunction 𝒞 (2 * N) : ℝ) * Real.exp (-(N : ℝ) * γ ^ 2 / 8) := by
            have hle_gf : ((tupleTrace 𝒞 (dbl p)).card : ℝ) ≤ (growthFunction 𝒞 (2 * N) : ℝ) := by
              exact_mod_cast card_tupleTrace_le_growthFunction 𝒞 (dbl p)
            linarith [mul_le_mul_of_nonneg_right hle_gf
              (by positivity : 0 ≤ 2 * Real.exp (-(N : ℝ) * γ ^ 2 / 8))]
    have hcomp_int : ∀ ε : Fin N → Bool,
        Integrable (fun p ↦ F.indicator oneF (pairCoordSwap ε p)) (μN.prod μN) := fun ε ↦
      Integrable.of_bound
        ((measurable_one.indicator hF_meas).comp
          (measurePreserving_pairCoordSwap μ ε).measurable).aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ by dsimp [oneF]; by_cases hp : pairCoordSwap ε p ∈ F <;> simp [hp])
    have hint_avg_eq : ∫ p, avgInd p ∂(μN.prod μN) = (μN.prod μN).real F := by
      dsimp [avgInd]
      rw [integral_const_mul, integral_finsetSum _ fun ε _ ↦ hcomp_int ε]
      have hterm : ∀ ε : Fin N → Bool,
          ∫ p, F.indicator oneF (pairCoordSwap ε p) ∂(μN.prod μN) = (μN.prod μN).real F :=
        fun ε ↦ by
          have hmp := measurePreserving_pairCoordSwap μ ε
          have hmF : Measurable (F.indicator oneF) := measurable_one.indicator hF_meas
          calc ∫ p, F.indicator oneF (pairCoordSwap ε p) ∂(μN.prod μN)
              = ∫ p, F.indicator oneF p ∂((μN.prod μN).map (pairCoordSwap ε)) :=
                (integral_map hmp.measurable.aemeasurable hmF.aestronglyMeasurable).symm
            _ = ∫ p, F.indicator oneF p ∂(μN.prod μN) := by rw [hmp.map_eq]
            _ = (μN.prod μN).real F := integral_indicator_one hF_meas
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _
    have hF_le : (μN.prod μN).real F ≤
        2 * (growthFunction 𝒞 (2 * N) : ℝ) * Real.exp (-(N : ℝ) * γ ^ 2 / 8) := by
      rw [← hint_avg_eq]
      refine (integral_mono ((integrable_finsetSum _ fun ε _ ↦ hcomp_int ε).const_mul _)
        (integrable_const _) hpt_avg).trans_eq ?_
      rw [integral_const, probReal_univ, one_smul]
    change μN.real {x | ∃ C ∈ 𝒞, γ < |empSetProb N x C - μ.real C|} ≤ _
    linarith

/-- **Vapnik–Chervonenkis double-sample symmetrization inequality** (`if-then-else` form): for any
probability measure `μ` on `𝒳`, countable nonempty family `𝒞` of measurable subsets, sample size
`1 ≤ N`, and threshold `0 < γ`, the uniform empirical deviation probability over `𝒞` is bounded by
`4 * growthFunction 𝒞 (2 * N) * exp (- N * γ^2 / 8)`. -/
theorem vc_symmetrization_tail_le {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] {𝒞 : Set (Set 𝒳)} (h𝒞_cnt : 𝒞.Countable) (h𝒞_ne : 𝒞.Nonempty)
    (h𝒞_meas : ∀ C ∈ 𝒞, MeasurableSet C) {N : ℕ} (hN : 1 ≤ N) {γ : ℝ} (hγ : 0 < γ) :
    let _ := Classical.propDecidable
    (Measure.pi fun _ : Fin N ↦ μ).real
        {x : Fin N → 𝒳 | ∃ C ∈ 𝒞,
          γ < |(N : ℝ)⁻¹ * (∑ i : Fin N, if x i ∈ C then (1 : ℝ) else 0) - μ.real C|} ≤
      4 * (growthFunction 𝒞 (2 * N) : ℝ) * Real.exp (-(N : ℝ) * γ ^ 2 / 8) := by
  dsimp only; classical
  have heq : {x : Fin N → 𝒳 | ∃ C ∈ 𝒞,
        γ < |(N : ℝ)⁻¹ * (∑ i : Fin N, if x i ∈ C then (1 : ℝ) else 0) - μ.real C|} =
      {x : Fin N → 𝒳 | ∃ C ∈ 𝒞,
        γ < |(N : ℝ)⁻¹ * (∑ i : Fin N, C.indicator (1 : 𝒳 → ℝ) (x i)) - μ.real C|} := by
    ext x
    exact exists_congr fun C ↦ and_congr_right fun _ ↦ by
      have hsum : (∑ i : Fin N, if x i ∈ C then (1 : ℝ) else 0) =
          ∑ i : Fin N, C.indicator (1 : 𝒳 → ℝ) (x i) :=
        Finset.sum_congr rfl fun i _ ↦ by by_cases hi : x i ∈ C <;> simp [hi]
      rw [hsum]
  rw [heq]
  exact vc_symmetrization_indicator_tail_le μ h𝒞_cnt h𝒞_ne h𝒞_meas hN hγ

/-- Single-cell empirical confusion tail bound under `offlineMeasure P N` via
`vc_symmetrization_indicator_tail_le` on `labelPreimageFamily 𝒢 m`. -/
theorem offlineMeasure_exists_abs_empiricalConfusionProb_sub_gt_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    {L N : ℕ} (hN : 1 ≤ N) {𝒢 : Set (𝒳 → Fin (L + 1))} (h𝒢_cnt : 𝒢.Countable)
    (h𝒢_ne : 𝒢.Nonempty) (h𝒢_meas : ∀ g ∈ 𝒢, Measurable g) (P : Fin (L + 1) → Measure 𝒳)
    [∀ θ, IsProbabilityMeasure (P θ)] (θ m : Fin (L + 1)) {γ : ℝ} (hγ : 0 < γ) :
    (offlineMeasure P N).real
        {T : Fin (L + 1) → Fin N → 𝒳 |
          ∃ g ∈ 𝒢, γ < |empiricalConfusionProb T g θ m - confusionProb P g θ m|} ≤
      4 * (growthFunction (labelPreimageFamily 𝒢 m) (2 * N) : ℝ) *
        Real.exp (-(N : ℝ) * γ ^ 2 / 8) := by
  let 𝒞 := labelPreimageFamily 𝒢 m
  have h𝒞_cnt : 𝒞.Countable := h𝒢_cnt.image _
  have h𝒞_ne : 𝒞.Nonempty := h𝒢_ne.image _
  have h𝒞_meas : ∀ C ∈ 𝒞, MeasurableSet C := by
    rintro _ ⟨g, hg, rfl⟩
    exact (h𝒢_meas g hg) (measurableSet_singleton m)
  let B : Set (Fin N → 𝒳) := {x | ∃ C ∈ 𝒞,
    γ < |(N : ℝ)⁻¹ * (∑ i : Fin N, C.indicator (1 : 𝒳 → ℝ) (x i)) - (P θ).real C|}
  have hB_meas : MeasurableSet B := by
    have hB_eq : B = ⋃ C ∈ 𝒞,
        {x : Fin N → 𝒳 | γ < |empSetProb N x C - (P θ).real C|} := by
      ext x; simp [B, empSetProb]
    rw [hB_eq]
    exact MeasurableSet.biUnion h𝒞_cnt fun C hC ↦ measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((measurable_empSetProb (h𝒞_meas C hC)).sub measurable_const))
  have hpre : {T : Fin (L + 1) → Fin N → 𝒳 |
      ∃ g ∈ 𝒢, γ < |empiricalConfusionProb T g θ m - confusionProb P g θ m|} =
      (fun T : Fin (L + 1) → Fin N → 𝒳 ↦ T θ) ⁻¹' B := by
    ext T
    simp only [mem_ofPred_eq, mem_preimage, B, 𝒞, mem_labelPreimageFamily_iff,
      exists_exists_and_eq_and, empiricalConfusionProb_def, confusionProb_def]
    refine exists_congr fun g ↦ and_congr_right fun _ ↦ ?_
    have hsum : (∑ i : Fin N, if g (T θ i) = m then (1 : ℝ) else 0) =
        ∑ i : Fin N, ({x : 𝒳 | g x = m}).indicator (1 : 𝒳 → ℝ) (T θ i) :=
      Finset.sum_congr rfl fun i _ ↦ by by_cases h : g (T θ i) = m <;> simp [h]
    rw [hsum]
  rw [hpre, offlineMeasure_def]
  have hmp := measurePreserving_eval (fun θ' : Fin (L + 1) ↦ Measure.pi fun _ : Fin N ↦ P θ') θ
  have hmap : (Measure.pi fun θ' : Fin (L + 1) ↦ Measure.pi fun _ : Fin N ↦ P θ').real
      ((fun T ↦ T θ) ⁻¹' B) = (Measure.pi fun _ : Fin N ↦ P θ).real B := by
    rw [← map_measureReal_apply (measurable_pi_apply θ) hB_meas, hmp.map_eq]
  rw [hmap]
  exact vc_symmetrization_indicator_tail_le (P θ) h𝒞_cnt h𝒞_ne h𝒞_meas hN hγ

private lemma tendsto_confusionProb_of_eventually_eq {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ}
    (P : Fin (L + 1) → Measure 𝒳) [∀ θ, IsProbabilityMeasure (P θ)] (θ m : Fin (L + 1))
    {u : ℕ → 𝒳 → Fin (L + 1)} {g : 𝒳 → Fin (L + 1)} (hu_meas : ∀ k, Measurable (u k))
    (hg_meas : Measurable g) (hlim : ∀ x, ∀ᶠ k in atTop, u k x = g x) :
    Tendsto (fun k ↦ confusionProb P (u k) θ m) atTop (𝓝 (confusionProb P g θ m)) := by
  have hint_eq (h : 𝒳 → Fin (L + 1)) (hh : Measurable h) :
      confusionProb P h θ m = ∫ x, ({z : 𝒳 | h z = m}).indicator (1 : 𝒳 → ℝ) x ∂(P θ) := by
    have hm : MeasurableSet {z : 𝒳 | h z = m} := hh (measurableSet_singleton m)
    rw [confusionProb_def, ← integral_indicator_one hm]
  simp_rw [fun k ↦ hint_eq (u k) (hu_meas k), hint_eq g hg_meas]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun k ↦ by
      have hm : MeasurableSet {z : 𝒳 | u k z = m} := (hu_meas k) (measurableSet_singleton m)
      exact (measurable_one.indicator hm).aestronglyMeasurable)
    (integrable_const 1)
    (fun k ↦ ae_of_all _ fun x ↦ by
      by_cases hx : u k x = m <;> simp [Set.indicator, hx])
    (ae_of_all _ fun x ↦ tendsto_nhds_of_eventually_eq ((hlim x).mono fun k hk ↦ by
      simp [Set.indicator, hk]))

/-- Single-cell empirical confusion tail bound under `offlineMeasure P N` for any countably
approximated (`IsCountablyApproximatedClass`) measurable classifier family `𝒢`. -/
theorem offlineMeasure_exists_abs_empiricalConfusionProb_sub_gt_le_of_approximated {𝒳 : Type*}
    [MeasurableSpace 𝒳] {L N : ℕ} (hN : 1 ≤ N) {𝒢 : Set (𝒳 → Fin (L + 1))}
    (h𝒢_approx : IsCountablyApproximatedClass 𝒢) (h𝒢_ne : 𝒢.Nonempty)
    (h𝒢_meas : ∀ g ∈ 𝒢, Measurable g) (P : Fin (L + 1) → Measure 𝒳)
    [∀ θ, IsProbabilityMeasure (P θ)] (θ m : Fin (L + 1)) {γ : ℝ} (hγ : 0 < γ) :
    (offlineMeasure P N).real
        {T : Fin (L + 1) → Fin N → 𝒳 |
          ∃ g ∈ 𝒢, γ < |empiricalConfusionProb T g θ m - confusionProb P g θ m|} ≤
      4 * (growthFunction (labelPreimageFamily 𝒢 m) (2 * N) : ℝ) *
        Real.exp (-(N : ℝ) * γ ^ 2 / 8) := by
  obtain ⟨𝒢₀, hsub, hcnt, happr⟩ := h𝒢_approx
  obtain ⟨g₁, hg₁⟩ := h𝒢_ne
  obtain ⟨u₁, hu₁_mem, _⟩ := happr g₁ hg₁
  have h𝒢₀_ne : 𝒢₀.Nonempty := ⟨u₁ 0, hu₁_mem 0⟩
  have h𝒢₀_meas : ∀ g ∈ 𝒢₀, Measurable g := fun g hg ↦ h𝒢_meas g (hsub hg)
  have hevent_eq :
      {T : Fin (L + 1) → Fin N → 𝒳 |
        ∃ g ∈ 𝒢, γ < |empiricalConfusionProb T g θ m - confusionProb P g θ m|} =
      {T : Fin (L + 1) → Fin N → 𝒳 |
        ∃ g ∈ 𝒢₀, γ < |empiricalConfusionProb T g θ m - confusionProb P g θ m|} := by
    ext T
    simp only [mem_ofPred_eq]
    refine ⟨?_, fun ⟨g, hg, hgt⟩ ↦ ⟨g, hsub hg, hgt⟩⟩
    rintro ⟨g, hg, hgt⟩
    obtain ⟨u, hu_mem, hlim⟩ := happr g hg
    have hemp_ev : ∀ᶠ k in atTop,
        empiricalConfusionProb T (u k) θ m = empiricalConfusionProb T g θ m := by
      have hall : ∀ᶠ k in atTop, ∀ i : Fin N, u k (T θ i) = g (T θ i) :=
        eventually_all.mpr fun i ↦ hlim (T θ i)
      exact hall.mono fun k hk ↦ by simp only [empiricalConfusionProb_def, hk]
    have hpop_tend : Tendsto (fun k ↦ confusionProb P (u k) θ m) atTop
        (𝓝 (confusionProb P g θ m)) :=
      tendsto_confusionProb_of_eventually_eq P θ m (fun k ↦ h𝒢₀_meas (u k) (hu_mem k))
        (h𝒢_meas g hg) hlim
    have habs_tend : Tendsto
        (fun k ↦ |empiricalConfusionProb T (u k) θ m - confusionProb P (u k) θ m|) atTop
        (𝓝 |empiricalConfusionProb T g θ m - confusionProb P g θ m|) :=
      continuous_abs.continuousAt.tendsto.comp
        ((tendsto_nhds_of_eventually_eq hemp_ev).sub hpop_tend)
    obtain ⟨k, hk⟩ := ((tendsto_order.mp habs_tend).1 γ hgt).exists
    exact ⟨u k, hu_mem k, hk⟩
  have hgf_le : (growthFunction (labelPreimageFamily 𝒢₀ m) (2 * N) : ℝ) ≤
      (growthFunction (labelPreimageFamily 𝒢 m) (2 * N) : ℝ) :=
    Nat.cast_le.mpr (growthFunction_mono (image_mono hsub) (2 * N))
  rw [hevent_eq]
  exact (offlineMeasure_exists_abs_empiricalConfusionProb_sub_gt_le hN hcnt h𝒢₀_ne h𝒢₀_meas P
    θ m hγ).trans (by gcongr)

end VCSymmetrization

end Papers.arxiv_2603_20135
