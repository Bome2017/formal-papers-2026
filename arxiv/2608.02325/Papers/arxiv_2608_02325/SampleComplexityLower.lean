module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbiao Wang, Yuxuan Du, Dacheng Tao,
   "Learnable yet not simulable: a quantum resource theory of learning models",
   arXiv:2608.02325, https://arxiv.org/abs/2608.02325. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02325.Defs
public import Papers.arxiv_2608_02325.HardCircuitFamily
public import Papers.arxiv_2608_02325.SampleComplexityUpper
public import Papers.arxiv_2608_02325.SurrogateBound

import CslibFrontier.Foundations.MeasureTheory.Integral.Pi
import CslibFrontier.Probability.Divergence.Pi
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information-Theoretic Sample Complexity Lower Bound and Full Lemma 1 (`arXiv:2608.02325`)

This module proves the information-theoretic sample-complexity lower bound of Lemma 1
(`mt:thm:general_ML_complexity`, Eq. (6), `main.tex` L282–295) via conditional Fano's inequality
and KL tensorization (`Cslib.Probability.PMF`) on the purified hard circuit family of
`HardCircuitFamily`, and combines it with `SampleComplexityUpper` into the full two-sided Lemma 1
(`lemma_general_ML_complexity`).

## Main definitions

* `Papers.arxiv_2608_02325.condShotPMF`: conditional finite `PMF` of the $n \times m$ binary
  measurement matrix given realized inputs $(\bx^{(1)}, \dots, \bx^{(n)})$.
* `Papers.arxiv_2608_02325.fairShotPMF`: reference uniform `PMF` of $n \times m$ fair coin flips.

## Main results

* `lemma_sample_complexity_lower_bound`: for $\epsilon < \nu_f / 4$, any measurable
  $L^2$-integrable learner succeeding with probability $\ge 1 - \delta$ requires
  $n \ge ((1 - \delta) 2^k / 8 - \ln 2) / (m \nu_f)$.
* `lemma_general_ML_complexity`: combined two-sided Lemma 1 (`mt:thm:general_ML_complexity`).
* `witness_lemma_general_ML_complexity`: unconditional non-degenerate joint-hypothesis witness.
-/

public section

namespace Papers.arxiv_2608_02325

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-! ### 1. Conditional finite-PMF bridge and KL tensorization -/

/-- Conditional finite `PMF` of the $n \times m$ binary measurement matrix given realized inputs
$\bx = (\bx^{(1)}, \dots, \bx^{(n)})$. -/
noncomputable def condShotPMF {d m n : ℕ} (f : (Fin d → ℝ) → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (xs : Fin n → Fin d → ℝ) : PMF (Fin n → Fin m → Bool) :=
  Cslib.Probability.PMF.piFin fun i : Fin n =>
    Cslib.Probability.PMF.iid
      (Cslib.Probability.PMF.coin ⟨(1 + f (xs i)) / 2,
        ⟨by linarith [(abs_le.mp (hf (xs i))).1], by linarith [(abs_le.mp (hf (xs i))).2]⟩⟩) m

/-- Reference `PMF` of $n \times m$ i.i.d. fair coin flips. -/
noncomputable def fairShotPMF (m n : ℕ) : PMF (Fin n → Fin m → Bool) :=
  Cslib.Probability.PMF.piFin fun _ : Fin n =>
    Cslib.Probability.PMF.iid
      (Cslib.Probability.PMF.coin ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩) m

private theorem condShotPMF_support_subset {d m n : ℕ} (f : (Fin d → ℝ) → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (xs : Fin n → Fin d → ℝ) :
    (condShotPMF (m := m) f hf xs).support ⊆ (fairShotPMF m n).support := by
  intro B _
  rw [fairShotPMF, Cslib.Probability.PMF.mem_support_piFin_iff]
  intro i
  rw [Cslib.Probability.PMF.mem_support_iid_iff]
  intro t
  rw [PMF.mem_support_iff, Cslib.Probability.PMF.coin_apply]
  cases B i t <;> simp; norm_num

private theorem klDiv_condShotPMF_le {d m n : ℕ} (f : (Fin d → ℝ) → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (xs : Fin n → Fin d → ℝ) :
    (InformationTheory.klDiv (condShotPMF (m := m) f hf xs).toMeasure
      (fairShotPMF m n).toMeasure).toReal ≤
      (m : ℝ) * ∑ i : Fin n, f (xs i) ^ 2 := by
  let p (i : Fin n) : PMF (Fin m → Bool) :=
    Cslib.Probability.PMF.iid
      (Cslib.Probability.PMF.coin ⟨(1 + f (xs i)) / 2,
        ⟨by linarith [(abs_le.mp (hf (xs i))).1], by linarith [(abs_le.mp (hf (xs i))).2]⟩⟩) m
  let q (_i : Fin n) : PMF (Fin m → Bool) :=
    Cslib.Probability.PMF.iid
      (Cslib.Probability.PMF.coin ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩) m
  have hpq_supp : ∀ i : Fin n, (p i).support ⊆ (q i).support := fun i b _ => by
    rw [Cslib.Probability.PMF.mem_support_iid_iff]; intro t
    rw [PMF.mem_support_iff, Cslib.Probability.PMF.coin_apply]
    cases b t <;> simp; norm_num
  have hpi_p : condShotPMF (m := m) f hf xs = Cslib.Probability.PMF.pi p := by
    ext B; rw [condShotPMF, Cslib.Probability.PMF.piFin_apply, Cslib.Probability.PMF.pi_apply]
  have hpi_q : fairShotPMF m n = Cslib.Probability.PMF.pi q := by
    ext B; rw [fairShotPMF, Cslib.Probability.PMF.piFin_apply, Cslib.Probability.PMF.pi_apply]
  rw [hpi_p, hpi_q, Cslib.Probability.PMF.toReal_klDiv_pi hpq_supp, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1_supp : (Cslib.Probability.PMF.coin ⟨(1 + f (xs i)) / 2,
      ⟨by linarith [(abs_le.mp (hf (xs i))).1], by linarith [(abs_le.mp (hf (xs i))).2]⟩⟩).support ⊆
      (Cslib.Probability.PMF.coin ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩).support := by
    intro b _; rw [PMF.mem_support_iff, Cslib.Probability.PMF.coin_apply]
    cases b <;> simp; norm_num
  rw [Cslib.Probability.PMF.toReal_klDiv_iid h1_supp m]
  exact mul_le_mul_of_nonneg_left (klDiv_coin_uniform_le (hf (xs i))) (Nat.cast_nonneg m)

private theorem measurable_condShotPMF_event {d m n : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f) (hf_bd : ∀ x, |f x| ≤ 1)
    (E : (Fin n → Fin d → ℝ) → (Fin n → Fin m → Bool) → Prop)
    (hE_meas : ∀ B : Fin n → Fin m → Bool, MeasurableSet {xs | E xs B}) :
    Measurable fun xs : Fin n → Fin d → ℝ =>
      ((condShotPMF f hf_bd xs).toOuterMeasure {B | E xs B}).toReal := by
  classical
  have heq : (fun xs : Fin n → Fin d → ℝ =>
      ((condShotPMF f hf_bd xs).toOuterMeasure {B | E xs B}).toReal) =
      fun xs => ∑ B : Fin n → Fin m → Bool,
        if E xs B then (condShotPMF f hf_bd xs B).toReal else 0 := by
    funext xs
    refine (Cslib.Probability.PMF.toOuterMeasure_apply_toReal
      (condShotPMF f hf_bd xs) {B | E xs B}).trans ?_
    refine Finset.sum_congr rfl fun B _ => ?_
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun B _ => Measurable.ite (hE_meas B) ?_ measurable_const
  have hprod : (fun xs : Fin n → Fin d → ℝ => (condShotPMF f hf_bd xs B).toReal) =
      fun xs => ∏ i : Fin n, ∏ t : Fin m,
        if B i t then (1 + f (xs i)) / 2 else 1 - (1 + f (xs i)) / 2 := by
    funext xs
    rw [condShotPMF, Cslib.Probability.PMF.piFin_apply, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [Cslib.Probability.PMF.coin_apply_toReal]
  rw [hprod]
  refine Finset.measurable_prod Finset.univ fun i _ =>
    Finset.measurable_prod Finset.univ fun t _ => ?_
  cases B i t
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact measurable_const.sub
      ((measurable_const.add (hf_meas.comp (measurable_pi_apply i))).div_const 2)
  · simp only [↓reduceIte]
    exact (measurable_const.add (hf_meas.comp (measurable_pi_apply i))).div_const 2

private theorem pmf_toOuterMeasure_le_one {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply]
  calc
    ∑' x, s.indicator p x ≤ ∑' x, p x :=
      tsum_le_tsum (fun x => Set.indicator_le_self' (fun _ _ => zero_le) x)
    _ = 1 := p.tsum_coe

/-- Product-space Fubini identity connecting `trainingMeasure d m n` to the expectation over
inputs `xs` of `condShotPMF f hf xs`. -/
private theorem trainingMeasure_eq_integral_condShotPMF {d m n : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f) (hf_bd : ∀ x, |f x| ≤ 1)
    (E : (Fin n → Fin d → ℝ) → (Fin n → Fin m → Bool) → Prop)
    (hE_meas : ∀ B : Fin n → Fin m → Bool, MeasurableSet {xs | E xs B}) :
    (trainingMeasure d m n {T : Fin n → SamplePoint d m |
        E (fun i => (T i).1) (fun i t => shotBit f (T i).1 ((T i).2 t))}).toReal =
      ∫ xs, ((condShotPMF f hf_bd xs).toOuterMeasure {B | E xs B}).toReal
        ∂(Measure.pi fun _ : Fin n => unifBoxMeasure d) := by
  classical
  let μX : Measure (Fin n → Fin d → ℝ) := Measure.pi fun _ : Fin n => unifBoxMeasure d
  let μU : Measure (Fin n → Fin m → ℝ) := Measure.pi fun _ : Fin n => shotNoiseMeasure m
  let e : (Fin n → SamplePoint d m) ≃ᵐ (Fin n → Fin d → ℝ) × (Fin n → Fin m → ℝ) :=
    { toFun := fun T => (fun i => (T i).1, fun i => (T i).2)
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun T => by funext i; exact Prod.ext rfl rfl
      right_inv := fun p => by exact Prod.ext rfl rfl
      measurable_toFun :=
        (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
          (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i))
      measurable_invFun :=
        Measurable.of_eval fun i =>
          ((measurable_pi_apply i).comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd) }
  have hmp : MeasurePreserving e (trainingMeasure d m n) (μX.prod μU) := by
    refine ⟨e.measurable, ?_⟩
    symm
    refine Measure.prod_eq fun s t hs ht => ?_
    have hsymm : Measure.map e.symm (μX.prod μU) = trainingMeasure d m n := by
      symm
      rw [trainingMeasure_eq]
      refine Measure.pi_eq fun A hA => ?_
      rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hA),
        Measure.prod_apply (e.symm.measurable (MeasurableSet.univ_pi hA))]
      have hsec : ∀ xs : Fin n → Fin d → ℝ,
          μU (Prod.mk xs ⁻¹' (e.symm ⁻¹' Set.univ.pi A)) =
            ∏ i : Fin n, shotNoiseMeasure m (Prod.mk (xs i) ⁻¹' A i) := fun xs => by
        have hset : Prod.mk xs ⁻¹' (e.symm ⁻¹' Set.univ.pi A) =
            Set.univ.pi fun i : Fin n => Prod.mk (xs i) ⁻¹' A i := by
          ext us; simp [e]
        rw [hset, Measure.pi_pi]
      simp_rw [hsec]
      rw [MeasureTheory.lintegral_fintype_prod_eq_prod
        (f := fun (i : Fin n) (x : Fin d → ℝ) => shotNoiseMeasure m (Prod.mk x ⁻¹' A i))
        (fun i => measurable_measure_prodMk_left (hA i))]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [singleSampleMeasure_eq, Measure.prod_apply (hA i)]
    have hprod_eq : Measure.map e (trainingMeasure d m n) = μX.prod μU := by
      calc
        Measure.map e (trainingMeasure d m n)
          = Measure.map e (Measure.map e.symm (μX.prod μU)) := by rw [hsymm]
        _ = Measure.map (e ∘ e.symm) (μX.prod μU) :=
            Measure.map_map e.measurable e.symm.measurable
        _ = μX.prod μU := by simp
    rw [hprod_eq, Measure.prod_prod]
  let S : Set (Fin n → SamplePoint d m) :=
    {T | E (fun i => (T i).1) (fun i t => shotBit f (T i).1 ((T i).2 t))}
  let SB (B : Fin n → Fin m → Bool) : Set ((Fin n → Fin d → ℝ) × (Fin n → Fin m → ℝ)) :=
    {p | E p.1 B ∧ (fun i t => shotBit f (p.1 i) (p.2 i t)) = B}
  have hSB_meas : ∀ B : Fin n → Fin m → Bool, MeasurableSet (SB B) := fun B => by
    have hbit_meas : ∀ (i : Fin n) (t : Fin m),
        Measurable fun p : (Fin n → Fin d → ℝ) × (Fin n → Fin m → ℝ) =>
          shotBit f (p.1 i) (p.2 i t) := fun i t =>
      show Measurable ((fun q : (Fin d → ℝ) × ℝ => shotBit f q.1 q.2) ∘
          fun p : (Fin n → Fin d → ℝ) × (Fin n → Fin m → ℝ) => (p.1 i, p.2 i t)) from
        (measurable_shotBit hf_meas).comp
          (((measurable_pi_apply i).comp measurable_fst).prodMk
            ((measurable_pi_apply t).comp ((measurable_pi_apply i).comp measurable_snd)))
    have hEq_meas : MeasurableSet
        {p : (Fin n → Fin d → ℝ) × (Fin n → Fin m → ℝ) |
          (fun i t => shotBit f (p.1 i) (p.2 i t)) = B} := by
      have hrew : {p : (Fin n → Fin d → ℝ) × (Fin n → Fin m → ℝ) |
            (fun i t => shotBit f (p.1 i) (p.2 i t)) = B} =
          ⋂ i : Fin n, ⋂ t : Fin m, {p | shotBit f (p.1 i) (p.2 i t) = B i t} := by
        ext p; simp [funext_iff]
      rw [hrew]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun t =>
        (hbit_meas i t) (measurableSet_singleton (B i t))
    exact (measurable_fst (hE_meas B)).inter hEq_meas
  have hS_eq : S = e ⁻¹' (⋃ B : Fin n → Fin m → Bool, SB B) := by
    ext T
    simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iUnion, SB, e,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    exact ⟨fun h => ⟨fun i t => shotBit f (T i).1 ((T i).2 t), h, rfl⟩,
      fun ⟨B, hE, hB⟩ => hB.symm ▸ hE⟩
  have hdisj : Pairwise (Function.onFun Disjoint SB) := by
    intro B₁ B₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro p h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hmeas_S : trainingMeasure d m n S =
      ∫⁻ xs, (condShotPMF f hf_bd xs).toOuterMeasure {B | E xs B} ∂μX := by
    rw [hS_eq, hmp.measure_preimage (MeasurableSet.iUnion hSB_meas).nullMeasurableSet,
      measure_iUnion hdisj hSB_meas, tsum_fintype]
    have htermB : ∀ B : Fin n → Fin m → Bool,
        (μX.prod μU) (SB B) =
          ∫⁻ xs, (if E xs B then condShotPMF f hf_bd xs B else 0) ∂μX := fun B => by
      rw [Measure.prod_apply (hSB_meas B)]
      refine lintegral_congr fun xs => ?_
      by_cases hEx : E xs B
      · simp only [hEx, ↓reduceIte]
        have hsec : Prod.mk xs ⁻¹' SB B =
            Set.univ.pi fun i : Fin n =>
              {u : Fin m → ℝ | (fun t => shotBit f (xs i) (u t)) = B i} := by
          ext us; simp [SB, hEx, funext_iff]
        rw [hsec, Measure.pi_pi, condShotPMF, Cslib.Probability.PMF.piFin_apply]
        refine Finset.prod_congr rfl fun i _ =>
          shotNoiseMeasure_shotBit_eq_iid_coin (hf_bd (xs i)) (B i)
      · simp only [hEx, ↓reduceIte]
        have hemp : Prod.mk xs ⁻¹' SB B = ∅ := by ext us; simp [SB, hEx]
        rw [hemp, measure_empty]
    simp_rw [htermB]
    have hmeas_fB : ∀ B : Fin n → Fin m → Bool,
        Measurable fun xs : Fin n → Fin d → ℝ =>
          if E xs B then condShotPMF f hf_bd xs B else 0 := fun B => by
      refine Measurable.ite (hE_meas B) ?_ measurable_const
      have hprod : (fun xs : Fin n → Fin d → ℝ => condShotPMF f hf_bd xs B) =
          fun xs => ∏ i : Fin n, ∏ t : Fin m,
            if B i t then ENNReal.ofReal ((1 + f (xs i)) / 2)
            else ENNReal.ofReal (1 - (1 + f (xs i)) / 2) := by
        funext xs
        rw [condShotPMF, Cslib.Probability.PMF.piFin_apply]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Cslib.Probability.PMF.iid_apply]
        refine Finset.prod_congr rfl fun t _ => ?_
        rw [Cslib.Probability.PMF.coin_apply]
      rw [hprod]
      refine Finset.measurable_prod Finset.univ fun i _ =>
        Finset.measurable_prod Finset.univ fun t _ => ?_
      cases B i t
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ENNReal.measurable_ofReal.comp
          (measurable_const.sub
            ((measurable_const.add (hf_meas.comp (measurable_pi_apply i))).div_const 2))
      · simp only [↓reduceIte]
        exact ENNReal.measurable_ofReal.comp
          ((measurable_const.add (hf_meas.comp (measurable_pi_apply i))).div_const 2)
    rw [← MeasureTheory.lintegral_finsetSum Finset.univ (fun B _ => hmeas_fB B)]
    refine lintegral_congr fun xs => ?_
    have hpmf_ev : (condShotPMF f hf_bd xs).toOuterMeasure {B | E xs B} =
        ∑ B : Fin n → Fin m → Bool, if E xs B then condShotPMF f hf_bd xs B else 0 := by
      have h1 := Cslib.Probability.PMF.toOuterMeasure_apply_toReal
        (condShotPMF f hf_bd xs) {B | E xs B}
      have hne_lhs : (condShotPMF f hf_bd xs).toOuterMeasure {B | E xs B} ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)
      have hne_rhs :
          (∑ B : Fin n → Fin m → Bool, if E xs B then condShotPMF f hf_bd xs B else 0) ≠ ⊤ :=
        ne_of_lt (ENNReal.sum_lt_top.mpr fun B _ => by
          split_ifs
          · exact (condShotPMF f hf_bd xs).apply_lt_top B
          · exact ENNReal.zero_lt_top)
      rw [← ENNReal.toReal_eq_toReal_iff' hne_lhs hne_rhs, h1, ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun B _ => ?_
        split_ifs with h1' h2' h2'
        · rfl
        · exact absurd h1' h2'
        · exact absurd h2' h1'
        · simp
      · intro B _; split_ifs
        · exact (condShotPMF f hf_bd xs).apply_ne_top B
        · exact ENNReal.zero_ne_top
    exact hpmf_ev.symm
  rw [hmeas_S]
  let g : (Fin n → Fin d → ℝ) → ℝ := fun xs =>
    ((condShotPMF f hf_bd xs).toOuterMeasure {B | E xs B}).toReal
  have hg_nn : ∀ xs, 0 ≤ g xs := fun _ => ENNReal.toReal_nonneg
  have hg_le1 : ∀ xs, g xs ≤ 1 := fun xs =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one]; exact pmf_toOuterMeasure_le_one _ _)
  have hg_int : Integrable g μX :=
    Integrable.of_bound (measurable_condShotPMF_event hf_meas hf_bd E hE_meas).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun xs => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn xs)]; exact hg_le1 xs)
  have hofReal_g : ∀ xs, (condShotPMF f hf_bd xs).toOuterMeasure {B | E xs B} =
      ENNReal.ofReal (g xs) := fun xs =>
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
      (pmf_toOuterMeasure_le_one _ _))).symm
  have hlhs_int : (∫⁻ xs, (condShotPMF f hf_bd xs).toOuterMeasure {B | E xs B} ∂μX).toReal =
      ∫ xs, g xs ∂μX := by
    simp_rw [hofReal_g]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int
        (Filter.Eventually.of_forall hg_nn),
      ENNReal.toReal_ofReal (integral_nonneg hg_nn)]
  exact hlhs_int

/-! ### 2. Headline Lemma 1 Lower Bound (`mt:thm:general_ML_complexity`, Eq. (6)) -/

/-- **Lemma 1 (Lower Bound)** (`mt:thm:general_ML_complexity`, Eq. (6), `main.tex` L282–295):
For any $1 \le k \le d$, $2k \le N$, $\mathcal{M}_\lambda \ge k$, $\beta \in (0, 2^{-k}]$
(with $\nu_f = \beta^2$), $\epsilon < \nu_f / 4$, and confidence parameter $\delta$, every
measurable $L^2$-integrable classical learner receiving $n$ i.i.d. $m$-shot training samples that
achieves $\Pr[\mathsf{R}(\hat{h}) \le \epsilon] \ge 1 - \delta$ uniformly over all
$U \in \mathcal{U}_\lambda$ (with observable $O_k = X^{\otimes k} \otimes I^{\otimes (N-k)}$ and
initial state $\rho_0 = |0^N\rangle\langle 0^N|$) must satisfy
$$n \ge \frac{(1 - \delta) 2^k / 8 - \ln 2}{m \nu_f}.$$ -/
theorem lemma_sample_complexity_lower_bound {N d k m n : ℕ} (hk : 0 < k) (hkd : k ≤ d)
    (hkN : 2 * k ≤ N) (hm : 0 < m)
    {M_lam β ε δ : ℝ} (hkM : (k : ℝ) ≤ M_lam) (hβ_pos : 0 < β) (hβ_le : β ≤ (2 : ℝ)⁻¹ ^ k)
    (hε_lt : ε < β ^ 2 / 4)
    (learner : (Fin n → (Fin d → ℝ)) → (Fin n → ℝ) → ((Fin d → ℝ) → ℝ))
    (hL_int : ∀ xs ys, Measurable (learner xs ys) ∧
      Integrable (fun x => (learner xs ys x) ^ 2) (unifBoxMeasure d))
    (hL_meas : ∀ U ∈ boundedDSEClass (unifBoxMeasure d) (zeroStateDensity N)
        (prefixXObs N k) M_lam,
      Measurable fun p : (Fin n → Fin d → ℝ) × (Fin n → ℝ) =>
        expectedRisk (unifBoxMeasure d) (targetFn U (zeroStateDensity N) (prefixXObs N k))
          (learner p.1 p.2))
    (hL_acc : ∀ U ∈ boundedDSEClass (unifBoxMeasure d) (zeroStateDensity N)
        (prefixXObs N k) M_lam,
      secondMoment (targetFn U (zeroStateDensity N) (prefixXObs N k)) = β ^ 2 →
      1 - δ ≤
        (trainingMeasure d m n {T |
          expectedRisk (unifBoxMeasure d) (targetFn U (zeroStateDensity N) (prefixXObs N k))
            (learner (fun i => (T i).1)
              (fun i => mShotLabel (targetFn U (zeroStateDensity N) (prefixXObs N k)) (T i))) ≤
            ε}).toReal) :
    ((1 - δ) * ((2 : ℝ) ^ k / 8) - Real.log 2) / ((m : ℝ) * β ^ 2) ≤ (n : ℝ) := by
  classical
  -- Step 1: Build GV codebook on `Fin k → Bool` via equivalence with `Fin (2 ^ k)`
  let eqvK : Fin (2 ^ k) ≃ (Fin k → Bool) :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin k → Bool) = 2 ^ k)).symm
  have hMpos : 0 < 2 ^ k := by positivity
  obtain ⟨code0, hcode0_ne, hcode0_card, hcode0_dist⟩ := exists_gv_packing (2 ^ k) hMpos
  let toSig : (Fin (2 ^ k) → Bool) ≃ ((Fin k → Bool) → Bool) :=
    Equiv.arrowCongr eqvK (Equiv.refl Bool)
  let code : Finset ((Fin k → Bool) → Bool) := code0.map toSig.toEmbedding
  have hcode_ne : code.Nonempty := hcode0_ne.map
  have hcode_card_eq : code.card = code0.card := Finset.card_map _
  have hcode_card_ge : Real.exp ((2 : ℝ) ^ k / 8) ≤ (code.card : ℝ) := by
    rw [hcode_card_eq]; simpa [Nat.cast_pow, Nat.cast_ofNat] using hcode0_card
  have hcode_card_pos : (0 : ℝ) < (code.card : ℝ) := Nat.cast_pos.mpr hcode_ne.card_pos
  have hcode_dist : ∀ u ∈ code, ∀ v ∈ code, u ≠ v →
      (2 : ℝ) ^ k / 4 < ((Finset.univ.filter fun b : Fin k → Bool => u b ≠ v b).card : ℝ) := by
    intro u hu v hv hne
    rcases Finset.mem_map.mp hu with ⟨u0, hu0, rfl⟩
    rcases Finset.mem_map.mp hv with ⟨v0, hv0, rfl⟩
    simp only [Equiv.coe_toEmbedding] at hne ⊢
    have hne0 : u0 ≠ v0 := fun h => hne (congrArg toSig h)
    have hdist0 := hcode0_dist u0 hu0 v0 hv0 hne0
    have hcard_eq :
        (Finset.univ.filter fun b : Fin k → Bool => toSig u0 b ≠ toSig v0 b).card =
        (Finset.univ.filter fun i : Fin (2 ^ k) => u0 i ≠ v0 i).card := by
      refine Finset.card_bij (fun b _ => eqvK.symm b) ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, toSig,
          Equiv.arrowCongr_apply] at hb ⊢
        exact hb
      · intro b₁ _ b₂ _ h; exact eqvK.symm.injective h
      · intro i hi
        refine ⟨eqvK i, ?_, eqvK.symm_apply_apply i⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, toSig,
          Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
          eqvK.symm_apply_apply] at hi ⊢
        exact hi
    rw [hcard_eq]
    simpa [Nat.cast_pow, Nat.cast_ofNat] using hdist0
  -- Step 2: Instantiate hard circuits `U_u` for each codeword `u ∈ code`
  have hfam := exists_hard_circuit_family hk hkd hkN hβ_pos hβ_le
  let Uof (u : (Fin k → Bool) → Bool) : ParamCircuit N d := (hfam u).choose
  let fof (u : (Fin k → Bool) → Bool) : (Fin d → ℝ) → ℝ :=
    targetFn (Uof u) (zeroStateDensity N) (prefixXObs N k)
  have hU_dse : ∀ u, dse 1 (unifBoxMeasure d) (Uof u) (zeroStateDensity N) (prefixXObs N k) = k :=
    fun u => (hfam u).choose_spec.1
  have hU_mem : ∀ u,
      Uof u ∈ boundedDSEClass (unifBoxMeasure d) (zeroStateDensity N) (prefixXObs N k) M_lam :=
    fun u => by rw [mem_boundedDSEClass, hU_dse u]; exact hkM
  have hf_eq : ∀ u x, fof u x =
      ∑ b : Fin k → Bool,
        (β * (if u b then (1 : ℝ) else -1)) * trigBasis (modeOfBits (d := d) b) x :=
    fun u => (hfam u).choose_spec.2.1
  have hf_bd : ∀ u x, |fof u x| ≤ 1 := fun u => (hfam u).choose_spec.2.2.1
  have hf_sm : ∀ u, secondMoment (fof u) = β ^ 2 := fun u => (hfam u).choose_spec.2.2.2
  -- Step 3: Pairwise L² separation > β² between distinct codewords
  have hsep_L2 : ∀ u ∈ code, ∀ v ∈ code, u ≠ v →
      β ^ 2 < expectedRisk (unifBoxMeasure d) (fof u) (fof v) := by
    intro u hu v hv hne
    have hdiff : ∀ x, fof v x - fof u x =
        ∑ ω : FreqVec d,
          (if h : ∃ b : Fin k → Bool, ω = modeOfBits (d := d) b then
            β * ((if v h.choose then (1 : ℝ) else -1) - (if u h.choose then (1 : ℝ) else -1))
          else 0) * trigBasis ω x := fun x => by
      rw [hf_eq v x, hf_eq u x, ← Finset.sum_sub_distrib]
      let emb : (Fin k → Bool) ↪ FreqVec d := ⟨modeOfBits (d := d), modeOfBits_injective hkd⟩
      have hsub :
          (∑ ω : FreqVec d,
            (if h : ∃ b : Fin k → Bool, ω = modeOfBits (d := d) b then
              β * ((if v h.choose then (1 : ℝ) else -1) - (if u h.choose then (1 : ℝ) else -1))
            else 0) * trigBasis ω x) =
          ∑ ω ∈ Finset.univ.map emb,
            (if h : ∃ b : Fin k → Bool, ω = modeOfBits (d := d) b then
              β * ((if v h.choose then (1 : ℝ) else -1) - (if u h.choose then (1 : ℝ) else -1))
            else 0) * trigBasis ω x := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun ω _ hω => ?_
        have hnot : ¬∃ b : Fin k → Bool, ω = modeOfBits (d := d) b := by
          rintro ⟨b, rfl⟩; exact hω (Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩)
        simp [hnot]
      rw [hsub, Finset.sum_map]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hex : ∃ b' : Fin k → Bool, emb b = modeOfBits (d := d) b' := ⟨b, rfl⟩
      simp only [hex, ↓reduceDIte]
      have hch : hex.choose = b := modeOfBits_injective hkd hex.choose_spec.symm
      rw [hch]; dsimp only [emb, Function.Embedding.coeFn_mk]; ring
    rw [expectedRisk_eq]
    simp_rw [hdiff]
    rw [parseval_trigPoly]
    let emb : (Fin k → Bool) ↪ FreqVec d := ⟨modeOfBits (d := d), modeOfBits_injective hkd⟩
    have hsub :
        (∑ ω : FreqVec d, (2 : ℝ)⁻¹ ^ hammingWeight ω *
          (if h : ∃ b : Fin k → Bool, ω = modeOfBits (d := d) b then
            β * ((if v h.choose then (1 : ℝ) else -1) - (if u h.choose then (1 : ℝ) else -1))
          else 0) ^ 2) =
        ∑ b : Fin k → Bool, (2 : ℝ)⁻¹ ^ k * (β ^ 2 * if u b ≠ v b then 4 else 0) := by
      have h1 :
          (∑ ω : FreqVec d, (2 : ℝ)⁻¹ ^ hammingWeight ω *
            (if h : ∃ b : Fin k → Bool, ω = modeOfBits (d := d) b then
              β * ((if v h.choose then (1 : ℝ) else -1) - (if u h.choose then (1 : ℝ) else -1))
            else 0) ^ 2) =
          ∑ ω ∈ Finset.univ.map emb, (2 : ℝ)⁻¹ ^ hammingWeight ω *
            (if h : ∃ b : Fin k → Bool, ω = modeOfBits (d := d) b then
              β * ((if v h.choose then (1 : ℝ) else -1) - (if u h.choose then (1 : ℝ) else -1))
            else 0) ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun ω _ hω => ?_
        have hnot : ¬∃ b : Fin k → Bool, ω = modeOfBits (d := d) b := by
          rintro ⟨b, rfl⟩; exact hω (Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩)
        simp [hnot]
      rw [h1, Finset.sum_map]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hex : ∃ b' : Fin k → Bool, emb b = modeOfBits (d := d) b' := ⟨b, rfl⟩
      simp only [hex, ↓reduceDIte]
      have hch : hex.choose = b := modeOfBits_injective hkd hex.choose_spec.symm
      dsimp only [emb, Function.Embedding.coeFn_mk]
      rw [hch, hammingWeight_modeOfBits hkd b, mul_pow]
      congr 2
      cases hu' : u b <;> cases hv' : v b <;> simp <;> norm_num
    rw [hsub]
    have hsum_val :
        ∑ b : Fin k → Bool, (2 : ℝ)⁻¹ ^ k * (β ^ 2 * if u b ≠ v b then 4 else 0) =
        ((2 : ℝ)⁻¹ ^ k * β ^ 2 * 4) *
          ((Finset.univ.filter fun b : Fin k → Bool => u b ≠ v b).card : ℝ) := by
      have hrew : ∀ b : Fin k → Bool,
          (2 : ℝ)⁻¹ ^ k * (β ^ 2 * if u b ≠ v b then 4 else 0) =
          if u b ≠ v b then (2 : ℝ)⁻¹ ^ k * β ^ 2 * 4 else 0 := fun b => by
        split_ifs <;> ring
      simp_rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum_val]
    have hdist := hcode_dist u hu v hv hne
    have hcoef_pos : 0 < (2 : ℝ)⁻¹ ^ k * β ^ 2 * 4 := by positivity
    have hlt := mul_lt_mul_of_pos_left hdist hcoef_pos
    have hlhs : ((2 : ℝ)⁻¹ ^ k * β ^ 2 * 4) * ((2 : ℝ) ^ k / 4) = β ^ 2 := by
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      rw [inv_pow]
      field_simp [h2k]
    linarith
  -- Step 4: Deterministic nearest-codeword decoder on `CodeIdx := Fin code.card`
  let eqvC : Fin code.card ≃ {u // u ∈ code} := (Finset.equivFin code).symm
  have : Nonempty (Fin code.card) := ⟨⟨0, hcode_ne.card_pos⟩⟩
  let ysOfBits (B : Fin n → Fin m → Bool) : Fin n → ℝ :=
    fun i => (m : ℝ)⁻¹ * ∑ t : Fin m, if B i t then (1 : ℝ) else -1
  let riskOf (idx : Fin code.card) (xs : Fin n → Fin d → ℝ) (B : Fin n → Fin m → Bool) : ℝ :=
    expectedRisk (unifBoxMeasure d) (fof (eqvC idx).1) (learner xs (ysOfBits B))
  let decode (xs : Fin n → Fin d → ℝ) (B : Fin n → Fin m → Bool) : Fin code.card :=
    if h : ∃ idx : Fin code.card, riskOf idx xs B ≤ ε then h.choose else ⟨0, hcode_ne.card_pos⟩
  have hdecode_exact : ∀ (xs : Fin n → Fin d → ℝ) (B : Fin n → Fin m → Bool) (idx : Fin code.card),
      riskOf idx xs B ≤ ε → decode xs B = idx := by
    intro xs B idx hle
    have huniq : ∀ j : Fin code.card, riskOf j xs B ≤ ε → j = idx := by
      intro j hj
      by_contra hne
      have hne_u : (eqvC j).1 ≠ (eqvC idx).1 := fun h => hne (eqvC.injective (Subtype.ext h))
      have hsep := hsep_L2 (eqvC j).1 (eqvC j).2 (eqvC idx).1 (eqvC idx).2 hne_u
      let h := learner xs (ysOfBits B)
      obtain ⟨hh_meas, hh_sq_int⟩ := hL_int xs (ysOfBits B)
      have hint_diff : ∀ u, Integrable (fun x => (h x - fof u x) ^ 2) (unifBoxMeasure d) :=
        fun u => by
        refine Integrable.mono' ((hh_sq_int.const_mul 2).add (integrable_const 2))
          ((hh_meas.sub (continuous_targetFn _ _ _).measurable).pow_const 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => ?_)
        simp only [Pi.add_apply, Real.norm_eq_abs, h]
        rw [abs_of_nonneg (sq_nonneg _)]
        have hfu : fof u x ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith [hf_bd u x, abs_nonneg (fof u x)]
        nlinarith [sq_nonneg (learner xs (ysOfBits B) x + fof u x)]
      have hff_int : Integrable (fun x => (fof (eqvC idx).1 x - fof (eqvC j).1 x) ^ 2)
          (unifBoxMeasure d) := by
        refine Integrable.of_bound
          ((((continuous_targetFn _ _ _).sub
            (continuous_targetFn _ _ _)).pow 2).measurable.aestronglyMeasurable)
          4 (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have hs : |fof (eqvC idx).1 x - fof (eqvC j).1 x| ≤ 2 :=
          (abs_sub _ _).trans (by linarith [hf_bd (eqvC idx).1 x, hf_bd (eqvC j).1 x])
        nlinarith [abs_nonneg (fof (eqvC idx).1 x - fof (eqvC j).1 x)]
      have htri : expectedRisk (unifBoxMeasure d) (fof (eqvC j).1) (fof (eqvC idx).1) ≤
          2 * riskOf j xs B + 2 * riskOf idx xs B := by
        dsimp only [riskOf]
        rw [expectedRisk_eq, expectedRisk_eq, expectedRisk_eq,
          ← integral_const_mul, ← integral_const_mul,
          ← integral_add ((hint_diff (eqvC j).1).const_mul 2)
            ((hint_diff (eqvC idx).1).const_mul 2)]
        refine integral_mono hff_int
          (((hint_diff (eqvC j).1).const_mul 2).add ((hint_diff (eqvC idx).1).const_mul 2))
          fun x => ?_
        nlinarith [sq_nonneg ((h x - fof (eqvC j).1 x) + (h x - fof (eqvC idx).1 x))]
      linarith
    have hfind : ∃ j : Fin code.card, riskOf j xs B ≤ ε := ⟨idx, hle⟩
    simp only [decode, hfind, ↓reduceDIte]
    exact huniq _ hfind.choose_spec
  -- Step 5: Pointwise conditional Fano + KL upper bound for each realized input tuple `xs`
  let pAcc (xs : Fin n → Fin d → ℝ) : ℝ :=
    (code.card : ℝ)⁻¹ * ∑ idx : Fin code.card,
      ((condShotPMF (m := m) (fof (eqvC idx).1) (hf_bd _) xs).toOuterMeasure
        {B | riskOf idx xs B ≤ ε}).toReal
  have hpointwise : ∀ xs : Fin n → Fin d → ℝ,
      pAcc xs * ((2 : ℝ) ^ k / 8) - Real.log 2 ≤
        (code.card : ℝ)⁻¹ * ∑ idx : Fin code.card,
          (m : ℝ) * ∑ i : Fin n, fof (eqvC idx).1 (xs i) ^ 2 := by
    intro xs
    let μ : PMF (Fin code.card) := Cslib.Probability.PMF.uniformOfFintype (Fin code.card)
    let P (idx : Fin code.card) : PMF (Fin n → Fin m → Bool) :=
      condShotPMF (m := m) (fof (eqvC idx).1) (hf_bd _) xs
    let joint : PMF ((Fin n → Fin m → Bool) × Fin code.card) :=
      μ.bind fun idx => (P idx).map (·, idx)
    have hjoint_apply : ∀ (B : Fin n → Fin m → Bool) (idx : Fin code.card),
        joint (B, idx) = μ idx * P idx B := fun B idx => by
      simp only [joint, PMF.bind_apply, tsum_fintype, PMF.map_apply]
      rw [Finset.sum_eq_single idx]
      · rw [Finset.sum_eq_single B]
        · simp
        · intro B' _ hB'; simp [hB'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro idx' _ hidx'
        rw [Finset.sum_eq_zero fun B' _ => by simp [hidx'.symm], mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hjoint_snd : joint.map Prod.snd = μ := by
      ext idx
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_eq_single idx]
      · simp only [↓reduceIte, hjoint_apply, ← Finset.mul_sum]
        have hP1 : ∑ B : Fin n → Fin m → Bool, P idx B = 1 := by
          simpa [tsum_fintype] using (P idx).tsum_coe
        rw [hP1, mul_one]
      · intro idx' _ hidx'
        exact Finset.sum_eq_zero fun B _ => by simp [hidx'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hμ_toReal : ∀ idx : Fin code.card, (μ idx).toReal = (code.card : ℝ)⁻¹ := fun idx => by
      simp [μ, Cslib.Probability.PMF.uniformOfFintype_apply]
    have hjoint_succ : (joint.toOuterMeasure {z | decode xs z.1 = z.2}).toReal =
        (code.card : ℝ)⁻¹ * ∑ idx : Fin code.card,
          ((P idx).toOuterMeasure {B | decode xs B = idx}).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type, Finset.sum_comm,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      by_cases hd : decode xs B = idx
      · simp only [Set.mem_ofPred_eq, hd, ↓reduceIte, hjoint_apply, ENNReal.toReal_mul, hμ_toReal]
      · simp [hd]
    have hpAcc_le_succ : pAcc xs ≤ (joint.toOuterMeasure {z | decode xs z.1 = z.2}).toReal := by
      rw [hjoint_succ]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun idx _ => ?_) (by positivity)
      have hsub : {B : Fin n → Fin m → Bool | riskOf idx xs B ≤ ε} ⊆
          {B : Fin n → Fin m → Bool | decode xs B = idx} :=
        fun B hB => hdecode_exact xs B idx hB
      have hfin : (P idx).toOuterMeasure {B | decode xs B = idx} ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)
      exact ENNReal.toReal_mono hfin (OuterMeasure.mono _ hsub)
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl joint
      {z : (Fin n → Fin m → Bool) × Fin code.card | decode xs z.1 = z.2}
    have hcompl_eq :
        ({z : (Fin n → Fin m → Bool) × Fin code.card | decode xs z.1 = z.2})ᶜ =
          {z | decode xs z.1 ≠ z.2} := by ext z; simp
    rw [hcompl_eq] at hcompl
    have hfano := Cslib.Probability.PMF.conditionalEntropy_le_one_add_mul_logb joint (decode xs)
    have hmi := Cslib.Probability.PMF.mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy joint
    rw [hjoint_snd, Cslib.Probability.PMF.entropy_uniform, Fintype.card_fin] at hmi
    rw [Fintype.card_fin] at hfano
    have hkl := Cslib.Probability.PMF.mutualInfo_bind_mul_log_two_le_sum_klDiv μ P
      (Q := fairShotPMF m n) (fun idx _ => condShotPMF_support_subset _ _ xs)
    have hkl_rhs :
        ∑ idx : Fin code.card, (μ idx).toReal *
          (InformationTheory.klDiv (P idx).toMeasure (fairShotPMF m n).toMeasure).toReal ≤
        (code.card : ℝ)⁻¹ * ∑ idx : Fin code.card,
          (m : ℝ) * ∑ i : Fin n, fof (eqvC idx).1 (xs i) ^ 2 := by
      simp_rw [hμ_toReal]
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun idx _ => klDiv_condShotPMF_le _ _ xs) (by positivity)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogb_mul : Real.logb 2 (code.card : ℝ) * Real.log 2 = Real.log (code.card : ℝ) := by
      rw [Real.logb, div_mul_cancel₀ _ hlog2_pos.ne']
    have hlog_ge : (2 : ℝ) ^ k / 8 ≤ Real.log (code.card : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos _) hcode_card_ge
      rwa [Real.log_exp] at h
    have hpAcc_nn : 0 ≤ pAcc xs :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
    have hmi_ge : (joint.toOuterMeasure {z | decode xs z.1 = z.2}).toReal *
        Real.logb 2 (code.card : ℝ) - 1 ≤ Cslib.Probability.PMF.mutualInfo joint := by
      have h1 : (joint.toOuterMeasure {z | decode xs z.1 = z.2}).toReal =
          1 - (joint.toOuterMeasure {z | decode xs z.1 ≠ z.2}).toReal := by linarith
      rw [h1, sub_mul, one_mul]
      linarith
    have hmi_log2 : (joint.toOuterMeasure {z | decode xs z.1 = z.2}).toReal *
        Real.log (code.card : ℝ) - Real.log 2 ≤
        Cslib.Probability.PMF.mutualInfo joint * Real.log 2 := by
      have hmul := mul_le_mul_of_nonneg_right hmi_ge hlog2_pos.le
      calc
        (joint.toOuterMeasure {z | decode xs z.1 = z.2}).toReal *
            Real.log (code.card : ℝ) - Real.log 2
          = ((joint.toOuterMeasure {z | decode xs z.1 = z.2}).toReal *
              Real.logb 2 (code.card : ℝ) - 1) * Real.log 2 := by
              rw [sub_mul, one_mul, mul_assoc, hlogb_mul]
        _ ≤ Cslib.Probability.PMF.mutualInfo joint * Real.log 2 := hmul
    have hpAcc_mul : pAcc xs * ((2 : ℝ) ^ k / 8) ≤
        (joint.toOuterMeasure {z | decode xs z.1 = z.2}).toReal * Real.log (code.card : ℝ) :=
      mul_le_mul hpAcc_le_succ hlog_ge (by positivity) ENNReal.toReal_nonneg
    linarith [hkl.trans hkl_rhs]
  -- Step 6: Integrate the pointwise inequality over `xs ~ (unifBoxMeasure d)^n`
  let μX : Measure (Fin n → Fin d → ℝ) := Measure.pi fun _ : Fin n => unifBoxMeasure d
  have hpAcc_int : Integrable pAcc μX := by
    have hterm_int : ∀ idx : Fin code.card,
        Integrable (fun xs : Fin n → Fin d → ℝ =>
          ((condShotPMF (m := m) (fof (eqvC idx).1) (hf_bd _) xs).toOuterMeasure
            {B | riskOf idx xs B ≤ ε}).toReal) μX := fun idx => by
      have hE_meas : ∀ B : Fin n → Fin m → Bool,
          MeasurableSet {xs : Fin n → Fin d → ℝ | riskOf idx xs B ≤ ε} := fun B =>
        measurableSet_le
          ((hL_meas (Uof (eqvC idx).1) (hU_mem _)).comp (measurable_id.prodMk measurable_const))
          measurable_const
      refine Integrable.of_bound
        (measurable_condShotPMF_event (continuous_targetFn _ _ _).measurable (hf_bd _) _
          hE_meas).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun xs => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      have hle1 : (condShotPMF (m := m) (fof (eqvC idx).1) (hf_bd _) xs).toOuterMeasure
          {B | riskOf idx xs B ≤ ε} ≤ 1 :=
        pmf_toOuterMeasure_le_one _ _
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact hle1)
    exact (MeasureTheory.integrable_finsetSum Finset.univ fun idx _ => hterm_int idx).const_mul _
  have hrhs_term_int : ∀ (idx : Fin code.card) (i : Fin n),
      Integrable (fun xs : Fin n → Fin d → ℝ => fof (eqvC idx).1 (xs i) ^ 2) μX := fun idx i => by
    refine Integrable.of_bound
      ((((continuous_targetFn _ _ _).measurable.comp
        (measurable_pi_apply i)).pow_const 2).aestronglyMeasurable)
      1 (Filter.Eventually.of_forall fun xs => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    nlinarith [hf_bd (eqvC idx).1 (xs i), abs_nonneg (fof (eqvC idx).1 (xs i))]
  have hrhs_int : Integrable (fun xs : Fin n → Fin d → ℝ =>
      (code.card : ℝ)⁻¹ * ∑ idx : Fin code.card,
        (m : ℝ) * ∑ i : Fin n, fof (eqvC idx).1 (xs i) ^ 2) μX :=
    (MeasureTheory.integrable_finsetSum Finset.univ fun idx _ =>
      (MeasureTheory.integrable_finsetSum Finset.univ fun i _ =>
        hrhs_term_int idx i).const_mul _).const_mul _
  have hint_mono :=
    integral_mono ((hpAcc_int.mul_const _).sub (integrable_const _)) hrhs_int hpointwise
  -- Evaluate LHS integral ≥ (1 - δ) * (2^k / 8) - log 2
  have hlhs_ge : (1 - δ) * ((2 : ℝ) ^ k / 8) - Real.log 2 ≤
      ∫ xs, (pAcc xs * ((2 : ℝ) ^ k / 8) - Real.log 2) ∂μX := by
    rw [integral_sub (hpAcc_int.mul_const _) (integrable_const _), integral_mul_const,
      integral_const, probReal_univ, one_smul]
    have hpAcc_mean_ge : 1 - δ ≤ ∫ xs, pAcc xs ∂μX := by
      dsimp only [pAcc]
      rw [integral_const_mul, MeasureTheory.integral_finsetSum]
      · have heach_ge : ∀ idx : Fin code.card,
            1 - δ ≤ ∫ xs, ((condShotPMF (m := m) (fof (eqvC idx).1) (hf_bd _) xs).toOuterMeasure
              {B | riskOf idx xs B ≤ ε}).toReal ∂μX := fun idx => by
          have hE_meas : ∀ B : Fin n → Fin m → Bool,
              MeasurableSet {xs : Fin n → Fin d → ℝ | riskOf idx xs B ≤ ε} := fun B =>
            measurableSet_le
              ((hL_meas (Uof (eqvC idx).1) (hU_mem _)).comp (measurable_id.prodMk measurable_const))
              measurable_const
          rw [← trainingMeasure_eq_integral_condShotPMF (continuous_targetFn _ _ _).measurable
            (hf_bd _) (fun xs B => riskOf idx xs B ≤ ε) hE_meas]
          have hset_eq :
              {T : Fin n → SamplePoint d m |
                riskOf idx (fun i => (T i).1)
                  (fun i t => shotBit (fof (eqvC idx).1) (T i).1 ((T i).2 t)) ≤ ε} =
              {T : Fin n → SamplePoint d m |
                expectedRisk (unifBoxMeasure d) (fof (eqvC idx).1)
                  (learner (fun i => (T i).1)
                    (fun i => mShotLabel (fof (eqvC idx).1) (T i))) ≤ ε} := by
            ext T
            have hys : ysOfBits (fun i t => shotBit (fof (eqvC idx).1) (T i).1 ((T i).2 t)) =
                fun i => mShotLabel (fof (eqvC idx).1) (T i) := by
              funext i
              exact (mShotLabel_eq_bits (fof (eqvC idx).1) (T i)).symm
            simp only [Set.mem_ofPred_eq, riskOf, hys]
          rw [hset_eq]
          exact hL_acc (Uof (eqvC idx).1) (hU_mem _) (hf_sm _)
        calc
          1 - δ = (code.card : ℝ)⁻¹ * ∑ _idx : Fin code.card, (1 - δ) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ hcode_card_pos.ne', one_mul]
          _ ≤ (code.card : ℝ)⁻¹ * ∑ idx : Fin code.card,
                ∫ xs, ((condShotPMF (m := m) (fof (eqvC idx).1) (hf_bd _) xs).toOuterMeasure
                  {B | riskOf idx xs B ≤ ε}).toReal ∂μX :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun idx _ => heach_ge idx)
                (by positivity)
      · intro idx _
        have hE_meas : ∀ B : Fin n → Fin m → Bool,
            MeasurableSet {xs : Fin n → Fin d → ℝ | riskOf idx xs B ≤ ε} := fun B =>
          measurableSet_le
            ((hL_meas (Uof (eqvC idx).1) (hU_mem _)).comp (measurable_id.prodMk measurable_const))
            measurable_const
        refine Integrable.of_bound
          (measurable_condShotPMF_event (continuous_targetFn _ _ _).measurable (hf_bd _) _
            hE_meas).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun xs => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        have hle1 : (condShotPMF (m := m) (fof (eqvC idx).1) (hf_bd _) xs).toOuterMeasure
            {B | riskOf idx xs B ≤ ε} ≤ 1 :=
          pmf_toOuterMeasure_le_one _ _
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact hle1)
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k / 8 by positivity]
  -- Evaluate RHS integral = m * n * β²
  have hrhs_eq :
      ∫ xs, ((code.card : ℝ)⁻¹ * ∑ idx : Fin code.card,
        (m : ℝ) * ∑ i : Fin n, fof (eqvC idx).1 (xs i) ^ 2) ∂μX =
      (m : ℝ) * (n : ℝ) * β ^ 2 := by
    rw [integral_const_mul, MeasureTheory.integral_finsetSum]
    · have hinner_idx : ∀ idx : Fin code.card,
          ∫ xs, ((m : ℝ) * ∑ i : Fin n, fof (eqvC idx).1 (xs i) ^ 2) ∂μX =
            (m : ℝ) * (n : ℝ) * β ^ 2 := fun idx => by
        rw [integral_const_mul, MeasureTheory.integral_finsetSum _ (fun i _ => hrhs_term_int idx i)]
        have hcoord : ∀ i : Fin n,
            ∫ xs, fof (eqvC idx).1 (xs i) ^ 2 ∂μX = β ^ 2 := fun i => by
          have hmp : MeasurePreserving (fun xs : Fin n → Fin d → ℝ => xs i) μX (unifBoxMeasure d) :=
            measurePreserving_eval (fun _ : Fin n => unifBoxMeasure d) i
          have hcomp : ∫ xs, fof (eqvC idx).1 (xs i) ^ 2 ∂μX =
              ∫ x, fof (eqvC idx).1 x ^ 2 ∂(unifBoxMeasure d) := by
            rw [← hmp.map_eq]
            exact (integral_map hmp.measurable.aemeasurable
              (((continuous_targetFn _ _ _).pow 2).measurable.aestronglyMeasurable)).symm
          rw [hcomp, ← secondMoment_eq, hf_sm]
        simp_rw [hcoord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring
      simp_rw [hinner_idx, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hcode_card_pos.ne', one_mul]
    · intro idx _
      exact (MeasureTheory.integrable_finsetSum Finset.univ fun i _ =>
        hrhs_term_int idx i).const_mul _
  have hmβ_pos : 0 < (m : ℝ) * β ^ 2 := mul_pos (Nat.cast_pos.mpr hm) (sq_pos_of_pos hβ_pos)
  rw [div_le_iff₀ hmβ_pos]
  linarith [hlhs_ge.trans (hint_mono.trans hrhs_eq.le)]

/-! ### 3. Combined Lemma 1 (`mt:thm:general_ML_complexity`) and Non-Degenerate Witness -/

/-- **Lemma 1** (`mt:thm:general_ML_complexity`, Eq. (6), `main.tex` L282–295):
Two-sided sample complexity characterization for learning bounded-DSE quantum circuit ensembles
$\mathcal{U}_\lambda$ ($\mathcal{M}^{(1)} \le \mathcal{M}_\lambda$) from $m$-shot incoherent
measurements:
1. **Upper bound**: For any $\nu_{\max}, \epsilon, \delta > 0$, model dimension
   $s = \lfloor 2^{12 \nu_{\max} \mathcal{M}_\lambda / \epsilon} \rfloor$ and
   $n \ge \frac{1536}{\epsilon}(s(d\ln 3 + 1 + \ln(1 + 2\sqrt{12/\epsilon})) + \ln(2/\delta))$
   suffice for a classical ERM learner over clipped $s$-sparse trigonometric hypotheses (all
   continuous and square-integrable) to achieve $\mathsf{R}(\hat{h}) \le \epsilon$ with probability
   at least $1 - \delta$ for every $U \in \mathcal{U}_\lambda$ with $|f| \le 1$ and
   $\nu_f \le \nu_{\max}$.
2. **Lower bound**: Conversely, whenever $1 \le k \le d$, $2k \le N$, $k \le \mathcal{M}_\lambda$,
   $\beta \in (0, 2^{-k}]$ ($\nu_f = \beta^2$), and $\epsilon < \beta^2 / 4$, every measurable
   $L^2$-integrable learner achieving $\mathsf{R}(\hat{h}) \le \epsilon$ with probability at least
   $1 - \delta$ over $\mathcal{U}_\lambda$ requires
   $n \ge ((1 - \delta) 2^k / 8 - \ln 2) / (m \beta^2)$. -/
theorem lemma_general_ML_complexity {N d k m n_up n_lo : ℕ}
    (hk : 0 < k) (hkd : k ≤ d) (hkN : 2 * k ≤ N) (hm : 0 < m) (hn_up : 0 < n_up)
    {M_lam β ε δ : ℝ} (hkM : (k : ℝ) ≤ M_lam) (hβ_pos : 0 < β) (hβ_le : β ≤ (2 : ℝ)⁻¹ ^ k)
    (hε_pos : 0 < ε) (hε_lt : ε < β ^ 2 / 4) (hδ_pos : 0 < δ)
    (hn_up_ge :
      let s : ℕ := Nat.floor ((2 : ℝ) ^ (12 * β ^ 2 * M_lam / ε))
      (1536 / ε) * ((s : ℝ) * ((d : ℝ) * Real.log 3 + 1 + Real.log (1 + 2 * Real.sqrt (12 / ε))) +
        Real.log (2 / δ)) ≤ (n_up : ℝ)) :
    let s : ℕ := Nat.floor ((2 : ℝ) ^ (12 * β ^ 2 * M_lam / ε))
    -- (1) Upper bound: ERM learner with model dimension `s ≤ 2^(12 ν_f M_lam / ε)`
    ((s : ℝ) ≤ (2 : ℝ) ^ (12 * β ^ 2 * M_lam / ε) ∧
      ∃ learner : (Fin n_up → (Fin d → ℝ)) → (Fin n_up → ℝ) → ((Fin d → ℝ) → ℝ),
        (∀ xs ys, Measurable (learner xs ys) ∧
          Integrable (fun x => (learner xs ys x) ^ 2) (unifBoxMeasure d)) ∧
        ∀ U ∈ boundedDSEClass (unifBoxMeasure d) (zeroStateDensity N) (prefixXObs N k) M_lam,
          (∀ x : Fin d → ℝ, |targetFn U (zeroStateDensity N) (prefixXObs N k) x| ≤ 1) →
          secondMoment (targetFn U (zeroStateDensity N) (prefixXObs N k)) ≤ β ^ 2 →
          1 - δ ≤
            (trainingMeasure d m n_up {T |
              expectedRisk (unifBoxMeasure d)
                (targetFn U (zeroStateDensity N) (prefixXObs N k))
                (learner (fun i => (T i).1)
                  (fun i => mShotLabel (targetFn U (zeroStateDensity N) (prefixXObs N k)) (T i))) ≤
                ε}).toReal) ∧
    -- (2) Lower bound: every measurable L²-integrable learner requires `Ω(2^k / (m β²))` samples
    (∀ learner : (Fin n_lo → (Fin d → ℝ)) → (Fin n_lo → ℝ) → ((Fin d → ℝ) → ℝ),
      (∀ xs ys, Measurable (learner xs ys) ∧
        Integrable (fun x => (learner xs ys x) ^ 2) (unifBoxMeasure d)) →
      (∀ U ∈ boundedDSEClass (unifBoxMeasure d) (zeroStateDensity N) (prefixXObs N k) M_lam,
        Measurable fun p : (Fin n_lo → Fin d → ℝ) × (Fin n_lo → ℝ) =>
          expectedRisk (unifBoxMeasure d) (targetFn U (zeroStateDensity N) (prefixXObs N k))
            (learner p.1 p.2)) →
      (∀ U ∈ boundedDSEClass (unifBoxMeasure d) (zeroStateDensity N) (prefixXObs N k) M_lam,
        secondMoment (targetFn U (zeroStateDensity N) (prefixXObs N k)) = β ^ 2 →
        1 - δ ≤
          (trainingMeasure d m n_lo {T |
            expectedRisk (unifBoxMeasure d)
              (targetFn U (zeroStateDensity N) (prefixXObs N k))
              (learner (fun i => (T i).1)
                (fun i => mShotLabel (targetFn U (zeroStateDensity N) (prefixXObs N k)) (T i))) ≤
              ε}).toReal) →
      ((1 - δ) * ((2 : ℝ) ^ k / 8) - Real.log 2) / ((m : ℝ) * β ^ 2) ≤ (n_lo : ℝ)) := by
  have hM_nn : 0 ≤ M_lam := le_trans (Nat.cast_nonneg k) hkM
  obtain ⟨hs_le, H, _, hH_spec, learner, hL_mem, hL_up⟩ :=
    lemma_sample_complexity_upper_bound hm hn_up (zeroStateDensity N) (prefixXObs N k)
      hM_nn hε_pos hδ_pos hn_up_ge
  refine ⟨⟨hs_le, learner, fun xs ys => ?_, hL_up⟩,
    fun learner' hL_int hL_meas hL_acc =>
      lemma_sample_complexity_lower_bound hk hkd hkN hm hkM hβ_pos hβ_le hε_lt
        learner' hL_int hL_meas hL_acc⟩
  obtain ⟨t, w, hEq⟩ := hH_spec _ (hL_mem xs ys)
  rw [hEq]
  refine ⟨(continuous_sparseTrigPredictor t w).measurable,
    Integrable.of_bound
      ((continuous_sparseTrigPredictor t w).pow 2).measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => ?_)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  nlinarith [abs_sparseTrigPredictor_le_one t w x, abs_nonneg (sparseTrigPredictor t w x)]

/-- Unconditional non-degenerate joint-hypothesis witness for `lemma_general_ML_complexity`
(Lemma 1): $N = 2, d = 1, k = 1, m = 1, \mathcal{M}_\lambda = 1, \beta = 1/2, \nu_f = 1/4,
\epsilon = 1/32 < \nu_f / 4, \delta = 1/4$, with a concrete circuit $U \in \mathcal{U}_\lambda$
achieving $\mathcal{M}^{(1)} = 1$, $\nu_f = 1/4$, and $|f| \le 1$. -/
theorem witness_lemma_general_ML_complexity :
    ∃ (U : ParamCircuit 2 1) (n_up : ℕ),
      0 < n_up ∧
      U ∈ boundedDSEClass (unifBoxMeasure 1) (zeroStateDensity 2) (prefixXObs 2 1) (1 : ℝ) ∧
      (∀ x : Fin 1 → ℝ, |targetFn U (zeroStateDensity 2) (prefixXObs 2 1) x| ≤ 1) ∧
      secondMoment (targetFn U (zeroStateDensity 2) (prefixXObs 2 1)) = (1 / 2 : ℝ) ^ 2 ∧
      (1 / 32 : ℝ) < (1 / 2 : ℝ) ^ 2 / 4 ∧
      let s : ℕ := Nat.floor ((2 : ℝ) ^ (12 * (1 / 2 : ℝ) ^ 2 * (1 : ℝ) / (1 / 32 : ℝ)))
      (1536 / (1 / 32 : ℝ)) *
        ((s : ℝ) * ((1 : ℝ) * Real.log 3 + 1 + Real.log (1 + 2 * Real.sqrt (12 / (1 / 32 : ℝ)))) +
          Real.log (2 / (1 / 4 : ℝ))) ≤ (n_up : ℝ) := by
  obtain ⟨U, hdse, _, hbd, hsm⟩ :=
    exists_hard_circuit_family (N := 2) (d := 1) (k := 1) (β := 1 / 2)
      zero_lt_one le_rfl (by norm_num) (by norm_num) (by norm_num) (fun _ => true)
  let s : ℕ := Nat.floor ((2 : ℝ) ^ (12 * (1 / 2 : ℝ) ^ 2 * (1 : ℝ) / (1 / 32 : ℝ)))
  let B : ℝ := (1536 / (1 / 32 : ℝ)) *
    ((s : ℝ) * ((1 : ℝ) * Real.log 3 + 1 + Real.log (1 + 2 * Real.sqrt (12 / (1 / 32 : ℝ)))) +
      Real.log (2 / (1 / 4 : ℝ)))
  refine ⟨U, Nat.ceil (max 1 B), ?_, ?_, hbd, hsm, by norm_num, ?_⟩
  · have h1 : (1 : ℝ) ≤ max (1 : ℝ) B := le_max_left 1 B
    have h2 : (1 : ℝ) ≤ (Nat.ceil (max (1 : ℝ) B) : ℝ) := h1.trans (Nat.le_ceil (max (1 : ℝ) B))
    exact Nat.lt_of_lt_of_le zero_lt_one (by exact_mod_cast h2)
  · rw [mem_boundedDSEClass, hdse]; norm_num
  · exact (le_max_right (1 : ℝ) B).trans (Nat.le_ceil (max (1 : ℝ) B))

end Papers.arxiv_2608_02325
