module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Luka Radić, Vikrant Singhal, Amartya Sanyal,
"Why Forget-Only Unlearning Needs Memorization", arXiv:2610.10519 (v1),
https://arxiv.org/abs/2610.10519. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2610.10519/README.md.
-/

public import Papers.arxiv_2610_10519.ConditionalSupportBound

/-!
# Conditional-Support Lower Bound Non-Vacuity Witness

Provides an unconditional joint non-vacuity witness
(`Papers.«arxiv-2610.10519».exists_conditionalSupportBound_nonvacuous_witness`) instantiating
`Papers.«arxiv-2610.10519».markov_conditional_support_lb_of_uniform_ennreal` on the uncountable
state space `W_mem = ℝ × ℝ` and infinite model space `W = ℝ`.

## Main declarations

* `Papers.«arxiv-2610.10519».exists_conditionalSupportBound_nonvacuous_witness`: unconditional joint
  non-vacuity witness on infinite `W = ℝ` and `W_mem = ℝ × ℝ`.

## Source correspondence

* `section_examples-disc.tex`:
  - Lines 11–38 (conditional-support Fano refinement, including infinite model spaces).

## Formalization notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal
open InformationTheory
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2610_10519

section ConditionalSupportWitness

/-- Unconditional joint non-vacuity witness for
`Papers.«arxiv-2610.10519».markov_conditional_support_lb_of_uniform_ennreal` on infinite
model space `W = ℝ` and infinite internal state space `W_mem = ℝ × ℝ`: exhibits a uniform ensemble
`sampleOf : Fin 2 → Multiset (Fin 2)`, deterministic readout `f : Multiset (Fin 2) → ℝ`,
stateful learner `learn : Multiset (Fin 2) → Measure (ℝ × ℝ)`, forget-only unlearning
kernel `unlearn : Multiset (Fin 2) → Kernel (ℝ × ℝ) ℝ` satisfying `(2, 2)`-Rényi unlearning and
`η = 1 / 4` empty-request utility, and positive mutual information `I(M; S) > 0`. -/
theorem exists_conditionalSupportBound_nonvacuous_witness :
    ∃ (sampleOf : Fin 2 → Multiset (Fin 2))
      (f : Multiset (Fin 2) → ℝ)
      (reqOf : Fin 1 → Fin 2 → Multiset (Fin 2))
      (learn : Multiset (Fin 2) → Measure (ℝ × ℝ)) (_ : ∀ D, IsProbabilityMeasure (learn D))
      (unlearn : Multiset (Fin 2) → Kernel (ℝ × ℝ) ℝ) (_ : ∀ U, IsMarkovKernel (unlearn U))
      (cand : Fin 1 → ((Fin 0 → ℝ) × (Fin 1 → {u : Multiset (Fin 2) // ∃ k ω, reqOf k ω = u})) →
        Fin 2 → ℝ),
      (∀ ω : Fin 2, (sampleOf ω).card = 1) ∧
      (∀ (i : Fin 1) (ω : Fin 2), reqOf i ω ≤ sampleOf ω ∧ (reqOf i ω).card ≤ 0) ∧
      (∀ D : Multiset (Fin 2), (learn D).real (Prod.fst ⁻¹' {f D}) = 1) ∧
      IsStatefulRenyiUnlearningAtSize 1 0 2 2 learn unlearn ∧
      (∀ m_mem : ℝ × ℝ, (unlearn 0 m_mem).real {w' : ℝ | w' ≠ m_mem.1} ≤ 1 / 4) ∧
      (∀ (i : Fin 1) (ω : Fin 2),
        f (retainedDataset (sampleOf ω) (reqOf i ω)) ∈
          Set.range (cand i
            (fun j : Fin 0 ↦ f (retainedDataset (sampleOf ω)
                (reqOf ⟨j.val, lt_of_lt_of_le j.isLt (Nat.zero_le 1)⟩ ω)),
             fun j : Fin 1 ↦ ⟨reqOf j ω, ⟨j, ω, rfl⟩⟩))) ∧
      0 < (mutualInfoRV Prod.snd Prod.fst (sampleModelMeasure sampleOf learn)).toReal := by
  classical
  let sampleOf : Fin 2 → Multiset (Fin 2) := fun ω ↦ {ω}
  let f : Multiset (Fin 2) → ℝ := fun D ↦ if (0 : Fin 2) ∈ D then 0 else 10
  let reqOf : Fin 1 → Fin 2 → Multiset (Fin 2) := fun _ _ ↦ 0
  let learn : Multiset (Fin 2) → Measure (ℝ × ℝ) := fun D ↦ (Measure.dirac (f D)).prod
    (Measure.dirac 0)
  have hlearn_prob : ∀ D, IsProbabilityMeasure (learn D) := fun D ↦ inferInstance
  let μ0 : Measure ℝ := (3 / 4 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac 10
  let μ10 : Measure ℝ := (1 / 4 : ℝ≥0∞) • Measure.dirac 0 + (3 / 4 : ℝ≥0∞) • Measure.dirac 10
  have h34_of : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have h14_of : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have h3414 : (3 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) = 1 := by
    rw [h34_of, h14_of, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hμ0_prob : IsProbabilityMeasure μ0 := ⟨by
    simp only [μ0, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
      smul_eq_mul, mul_one]
    exact h3414⟩
  have hμ10_prob : IsProbabilityMeasure μ10 := ⟨by
    simp only [μ10, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
      smul_eq_mul, mul_one]
    rw [add_comm]; exact h3414⟩
  let κ0 : Kernel (ℝ × ℝ) ℝ :=
    { toFun := fun m_mem ↦
        (3 / 4 : ℝ≥0∞) • Measure.dirac m_mem.1 +
          (1 / 4 : ℝ≥0∞) • (if m_mem.1 = 0 then Measure.dirac 10 else Measure.dirac 0)
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
        have hdir : Measurable fun x : ℝ ↦ Measure.dirac x E := by
          have hind : Measurable (E.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞))) :=
            measurable_const.indicator hE
          simp_rw [Measure.dirac_apply' _ hE]
          exact hind
        have h1 : Measurable fun m_mem : ℝ × ℝ ↦ (3 / 4 : ℝ≥0∞) * Measure.dirac m_mem.1 E :=
          (hdir.comp measurable_fst).const_mul (3 / 4 : ℝ≥0∞)
        have h2 : Measurable fun m_mem : ℝ × ℝ ↦ (1 / 4 : ℝ≥0∞) *
            (if m_mem.1 = 0 then Measure.dirac (10 : ℝ) E else Measure.dirac (0 : ℝ) E) :=
          (Measurable.ite ((measurableSet_singleton (0 : ℝ)).preimage measurable_fst)
            measurable_const measurable_const).const_mul (1 / 4 : ℝ≥0∞)
        simp_rw [add_apply, smul_apply, smul_eq_mul, apply_ite (fun μ : Measure ℝ ↦ μ E)]
        exact h1.add h2 }
  have hκ0_markov : IsMarkovKernel κ0 := ⟨fun m_mem ↦ ⟨by
    by_cases hw : m_mem.1 = 0 <;>
    · simp only [κ0, Kernel.coe_mk, hw, ↓reduceIte, FunLike.coe_add, FunLike.coe_smul,
        Pi.add_apply, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
        Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
      exact h3414⟩⟩
  let unlearn : Multiset (Fin 2) → Kernel (ℝ × ℝ) ℝ := fun _ ↦ κ0
  have hunlearn_markov : ∀ U, IsMarkovKernel (unlearn U) := fun _ ↦ hκ0_markov
  let cand : Fin 1 → ((Fin 0 → ℝ) × (Fin 1 → {u : Multiset (Fin 2) // ∃ k ω, reqOf k ω = u})) →
      Fin 2 → ℝ := fun _ _ c ↦ if c = 0 then 0 else 10
  have hproj_eq : ∀ D : Multiset (Fin 2), (learn D).real (Prod.fst ⁻¹' {f D}) = 1 := fun D ↦ by
    dsimp [learn]
    have hpre : (Prod.fst ⁻¹' {f D} : Set (ℝ × ℝ)) = ({f D} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
      ext ⟨x, y⟩; simp
    rw [Measure.real, hpre, Measure.prod_prod, measure_univ, mul_one,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, ENNReal.toReal_one]
  have hf_val : ∀ D : Multiset (Fin 2), f D = 0 ∨ f D = 10 := fun D ↦ by
    dsimp [f]; split_ifs <;> simp
  have hκ_out : ∀ D : Multiset (Fin 2), κ0 ∘ₘ learn D = μ0 ∨ κ0 ∘ₘ learn D = μ10 := fun D ↦ by
    have hdir : learn D = Measure.dirac (f D, (0 : ℝ)) := by
      dsimp [learn]
      rw [Measure.dirac_prod, Measure.map_dirac' measurable_prodMk_left]
    rw [hdir, Measure.dirac_bind κ0.measurable]
    rcases hf_val D with h0 | h10
    · left; simp [κ0, μ0, h0]
    · right; simp [κ0, μ10, h10, add_comm]
  have h3_le_exp2 : (3 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp 2) := by
    have hlt : (3 : ℝ) ≤ Real.exp 2 := by
      linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    exact (by norm_num : (3 : ℝ≥0∞) = ENNReal.ofReal 3) ▸ ENNReal.ofReal_le_ofReal hlt
  have h34_eq : (3 / 4 : ℝ≥0∞) = (3 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) := by
    rw [h34_of, h14_of, (by norm_num : (3 : ℝ≥0∞) = ENNReal.ofReal 3),
      ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have h14_le : (1 / 4 : ℝ≥0∞) ≤ (3 : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) := by
    rw [h34_of, h14_of, (by norm_num : (3 : ℝ≥0∞) = ENNReal.ofReal 3),
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hle_exp2_of : ∀ {A B : Measure ℝ},
      (∀ E, A E ≤ (3 : ℝ≥0∞) * B E) → A ≤ ENNReal.ofReal (Real.exp 2) • B := fun hAB ↦
    Measure.le_iff.2 fun E _ ↦ by
      rw [smul_apply, smul_eq_mul]
      exact (hAB E).trans (mul_le_mul_of_nonneg_right h3_le_exp2 zero_le)
  have hμ_le_01 : μ0 ≤ ENNReal.ofReal (Real.exp 2) • μ10 := hle_exp2_of fun E ↦ by
    simp only [μ0, μ10, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mul_add, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right h34_eq.le zero_le)
      (mul_le_mul_of_nonneg_right h14_le zero_le)
  have hμ_le_10 : μ10 ≤ ENNReal.ofReal (Real.exp 2) • μ0 := hle_exp2_of fun E ↦ by
    simp only [μ0, μ10, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mul_add, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right h14_le zero_le)
      (mul_le_mul_of_nonneg_right h34_eq.le zero_le)
  have hru : IsStatefulRenyiUnlearningAtSize 1 0 2 2 learn unlearn := by
    rw [isStatefulRenyiUnlearningAtSize_iff]
    intro D _ U _ _
    have hmax01 : maxDiv μ0 μ10 ≤ ENNReal.ofReal 2 :=
      (maxDiv_le_ofReal_iff (by norm_num)).2 hμ_le_01
    have hmax10 : maxDiv μ10 μ0 ≤ ENNReal.ofReal 2 :=
      (maxDiv_le_ofReal_iff (by norm_num)).2 hμ_le_10
    have hdiv_pair : ∀ A B : Measure ℝ, (A = μ0 ∨ A = μ10) → (B = μ0 ∨ B = μ10) →
        symMaxRenyiDiv 2 A B ≤ ENNReal.ofReal 2 := fun A B hA hB ↦ by
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · simp [symMaxRenyiDiv_self]
      · exact symMaxRenyiDiv_le_iff.2
          ⟨(renyiDiv_le_renyiDiv le_top).trans (by rw [renyiDiv_top]; exact hmax01),
           (renyiDiv_le_renyiDiv le_top).trans (by rw [renyiDiv_top]; exact hmax10)⟩
      · exact symMaxRenyiDiv_le_iff.2
          ⟨(renyiDiv_le_renyiDiv le_top).trans (by rw [renyiDiv_top]; exact hmax10),
           (renyiDiv_le_renyiDiv le_top).trans (by rw [renyiDiv_top]; exact hmax01)⟩
      · simp [symMaxRenyiDiv_self]
    exact hdiv_pair _ _ (hκ_out D) (hκ_out (retainedDataset D U))
  have hutil : ∀ m_mem : ℝ × ℝ, (unlearn 0 m_mem).real {w' : ℝ | w' ≠ m_mem.1} ≤ 1 / 4 := by
    intro m_mem
    have hset_meas : MeasurableSet {w' : ℝ | w' ≠ m_mem.1} := (measurableSet_singleton _).compl
    have hdirac_m : Measure.dirac m_mem.1 {w' : ℝ | w' ≠ m_mem.1} = 0 := by
      rw [Measure.dirac_apply' _ hset_meas, Set.indicator_of_notMem (by simp)]
    dsimp [unlearn, κ0]
    rw [Measure.real, FunLike.coe_add, Pi.add_apply, smul_apply, smul_apply,
      hdirac_m, smul_eq_mul, mul_zero, zero_add, smul_eq_mul, ENNReal.toReal_mul]
    have hprob_le : ((if m_mem.1 = 0 then Measure.dirac (10 : ℝ) else Measure.dirac (0 : ℝ))
        {w' : ℝ | w' ≠ m_mem.1}).toReal ≤ 1 := by
      split_ifs
      · rw [Measure.dirac_apply' _ hset_meas]
        by_cases hx : (10 : ℝ) ∈ {w' : ℝ | w' ≠ m_mem.1} <;> simp [hx]
      · rw [Measure.dirac_apply' _ hset_meas]
        by_cases hx : (0 : ℝ) ∈ {w' : ℝ | w' ≠ m_mem.1} <;> simp [hx]
    have hq_eq : (1 / 4 : ℝ≥0∞).toReal = 1 / 4 := by
      rw [ENNReal.toReal_div, ENNReal.toReal_one]; norm_num
    rw [hq_eq]; nlinarith
  have hsupp : ∀ (i : Fin 1) (ω : Fin 2),
      f (retainedDataset (sampleOf ω) (reqOf i ω)) ∈
        Set.range (cand i
          (fun j : Fin 0 ↦ f (retainedDataset (sampleOf ω)
              (reqOf ⟨j.val, lt_of_lt_of_le j.isLt (Nat.zero_le 1)⟩ ω)),
           fun j : Fin 1 ↦ ⟨reqOf j ω, ⟨j, ω, rfl⟩⟩)) := fun i ω ↦ by
    fin_cases ω
    · refine ⟨0, ?_⟩
      change _ = f (retainedDataset (sampleOf 0) (reqOf i 0))
      rw [retainedDataset_eq_sub]
      simp [cand, reqOf, sampleOf, f]
    · refine ⟨1, ?_⟩
      change _ = f (retainedDataset (sampleOf 1) (reqOf i 1))
      rw [retainedDataset_eq_sub]
      simp [cand, reqOf, sampleOf, f]
  let cand' : ∀ i : Fin 1,
      ((Fin i.val → ℝ) × (Fin (i.val + 1) → {u : Multiset (Fin 2) // ∃ k ω, reqOf k ω = u})) →
      Fin 2 → ℝ := fun _ _ c ↦ if c = 0 then 0 else 10
  have hsupp' : ∀ (i : Fin 1) (ω : Fin 2),
      f (retainedDataset (sampleOf ω) (reqOf i ω)) ∈
        Set.range (cand' i
          (fun j : Fin i.val ↦ f (retainedDataset (sampleOf ω)
              (reqOf ⟨j.val, j.isLt.trans i.isLt⟩ ω)),
           fun j : Fin (i.val + 1) ↦ ⟨reqOf ⟨j.val, Nat.lt_of_lt_of_le j.isLt
             (Nat.succ_le_of_lt i.isLt)⟩ ω,
             ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt i.isLt)⟩, ω, rfl⟩⟩)) :=
      fun i ω ↦ by
    fin_cases ω
    · refine ⟨0, ?_⟩
      change _ = f (retainedDataset (sampleOf 0) (reqOf i 0))
      rw [retainedDataset_eq_sub]
      simp [cand', reqOf, sampleOf, f]
    · refine ⟨1, ?_⟩
      change _ = f (retainedDataset (sampleOf 1) (reqOf i 1))
      rw [retainedDataset_eq_sub]
      simp [cand', reqOf, sampleOf, f]
  have hMI_pos :
      0 < (mutualInfoRV Prod.snd Prod.fst (sampleModelMeasure sampleOf learn)).toReal := by
    let unlearn₀ : Multiset (Fin 2) → Kernel (ℝ × ℝ) ℝ :=
      fun _ ↦ Kernel.deterministic Prod.fst measurable_fst
    have hru₀ : IsStatefulRenyiUnlearningAtSize 1 0 2 0 learn unlearn₀ := by
      rw [isStatefulRenyiUnlearningAtSize_iff]
      intro S _ U _ hUm
      have hU0 : U = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hUm)
      subst hU0
      rw [retainedDataset_zero, symMaxRenyiDiv_self]
      exact zero_le
    have hutil₀ : ∀ m_mem : ℝ × ℝ, (unlearn₀ 0 m_mem).real {w' : ℝ | w' ≠ m_mem.1} ≤ 0 := by
      intro m_mem
      simp [unlearn₀, Kernel.deterministic_apply, Measure.real]
    have hlb₀ := markov_conditional_support_lb_of_uniform
      (n := 1) (m := 0) (K := 1) (α := 2) (ε := 0) (η := 0) (by norm_num) (by norm_num)
      sampleOf (fun ω ↦ by simp [sampleOf]) f reqOf (fun _ _ ↦ by simp [reqOf])
      (fun _ _ ↦ by simp [reqOf]) Prod.fst measurable_fst learn hproj_eq unlearn₀ hru₀
      (by norm_num) hutil₀ (fun _ ↦ 2) (fun _ ↦ by decide) cand' hsupp'
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      le_refl, ↓reduceIte, mul_zero, Real.exp_zero, one_mul] at hlb₀
    have hzero_rpow : (0 : ℝ) ^ (((2 : ℝ) - 1) / 2) = 0 :=
      Real.zero_rpow (by norm_num)
    rw [hzero_rpow] at hlb₀
    have hpen0 : fanoPenalty 2 (clippedRecoveryError 2 (min 1 (0 : ℝ))) = 0 := by
      norm_num [fanoPenalty_def, clippedRecoveryError_def]
    rw [hpen0, sub_zero] at hlb₀
    let embedFin : Fin 2 → CollapsedTarget sampleOf reqOf f :=
      fun ω ↦ collapsedTargetVal sampleOf reqOf f 0 ω
    have hembedFin_inj : Function.Injective embedFin := by
      intro a b hab
      have hval : f (retainedDataset (sampleOf a) (reqOf 0 a)) =
          f (retainedDataset (sampleOf b) (reqOf 0 b)) := by
        have h1 : collapseTarget sampleOf reqOf f
            (f (retainedDataset (sampleOf a) (reqOf 0 a))) =
            collapsedTargetVal sampleOf reqOf f 0 b := by
          rw [collapseTarget_target]; exact hab
        exact (collapseTarget_eq_collapsedTargetVal_iff sampleOf reqOf f 0 b _).1 h1
      fin_cases a <;> fin_cases b <;> simp_all [retainedDataset_eq_sub, sampleOf, reqOf, f]
    let c₀ : (Fin (0 : Fin 1).val → CollapsedTarget sampleOf reqOf f) ×
        (Fin ((0 : Fin 1).val + 1) → CollapsedRequest reqOf) :=
      (fun j ↦ Fin.elim0 j, fun _ ↦ collapsedRequestVal reqOf 0 0)
    have hH_const : (fun ω : Fin 2 ↦
          (strictPrefixTuple (Equiv.refl (Fin 1))
            (fun k ↦ collapsedTargetVal sampleOf reqOf f k ω) 0,
           inclusivePrefixTuple (Equiv.refl (Fin 1)) (fun k ↦ collapsedRequestVal reqOf k ω) 0)) =
        fun _ : Fin 2 ↦ c₀ := by
      funext ω
      ext1
      · ext j; exact Fin.elim0 j
      · ext j
        simp only [inclusivePrefixTuple_apply, Equiv.refl_apply, c₀]
        change CollapsedRequest.val (reqOf ⟨j.val, Nat.lt_of_lt_of_le j.isLt
          (Nat.succ_le_of_lt (0 : Fin 1).isLt)⟩ ω) _ = CollapsedRequest.val (reqOf 0 0) _
        congr 1
    rw [hH_const] at hlb₀
    have hent_eq : condEntropyRVReal (collapsedTargetVal sampleOf reqOf f 0)
        (fun _ : Fin 2 ↦ c₀) (PMF.uniformFintype (Fin 2)).toMeasure = Real.log 2 := by
      change condEntropyRVReal (embedFin ∘ id) (fun _ : Fin 2 ↦ c₀)
        (PMF.uniformFintype (Fin 2)).toMeasure = Real.log 2
      rw [condEntropyRVReal_eq_of_injective_comp (PMF.uniformFintype (Fin 2)).toMeasure
          id (fun _ : Fin 2 ↦ c₀) embedFin hembedFin_inj,
        condEntropyRVReal_const_right c₀ Measurable.of_discrete.aemeasurable,
        shannonEntropyRVReal_def, Measure.map_id, shannonEntropyReal_def]
      have hsing : ∀ x : Fin 2, ((PMF.uniformFintype (Fin 2)).toMeasure).real {x} = 1 / 2 := by
        intro x
        rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          PMF.uniformFintype_apply, Fintype.card_fin]
        norm_num
      simp [hsing, Real.negMulLog]
    rw [hent_eq] at hlb₀
    exact lt_of_lt_of_le (Real.log_pos one_lt_two) hlb₀
  exact ⟨sampleOf, f, reqOf, learn, hlearn_prob, unlearn, hunlearn_markov, cand,
    fun ω ↦ by simp [sampleOf], fun _ _ ↦ ⟨by simp [reqOf], by simp [reqOf]⟩,
    hproj_eq, hru, hutil, hsupp, hMI_pos⟩

end ConditionalSupportWitness

end Papers.arxiv_2610_10519
