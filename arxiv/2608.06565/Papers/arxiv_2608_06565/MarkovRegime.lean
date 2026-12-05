module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Platon Promyslov, "Smoothness of the
   survival probability in models with a random environment: the annuity and mixed cases",
   arXiv:2608.06565, https://arxiv.org/abs/2608.06565. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2608_06565.Renewal
public import PaperLib.Probability.MarkovProcess.MatrixUniformization

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration

/-!
# Section 2 Continuous-Time Markov Chain Transition Law

This module proves Borel measurability of the regime process `RandomEnvModel.theta`
(`measurable_theta`), the continuous-time Markov transition law
`P(θ_t = j | θ_0 = i) = exp(t Λ)_{ij}` (`probReal_theta_eq_exp`), and the infinitesimal
generator derivative `(P(θ_t = j | θ_0 = i) - δ_{ij}) / t → Λ_{ij}` as `t → 0⁺`
(`tendsto_probReal_theta_sub_div`) under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_06565

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

section SequenceRegime

private def zeroPath : C(ℝ≥0, ℝ) := ⟨fun _ ↦ 0, continuous_const⟩

private def thetaSeq {E : Type*} [Fintype E] [DecidableEq E] (env : RegimeEnv E) (i : E)
    (t : ℝ≥0) (s : SeqSpace E) : E :=
  thetaPath env i zeroPath (waitsOf s) (marksOf s) t

private def seqEquiv' (E : Type*) [MeasurableSpace E] :
    ((E → ℝ) × (E → Sum E ℝ)) × SeqSpace E ≃ᵐ SeqSpace E where
  toFun p n := match n with | 0 => p.1 | k + 1 => p.2 k
  invFun s := (s 0, fun k ↦ s (k + 1))
  left_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)
  right_inv _ := funext fun n ↦ match n with | 0 => rfl | _ + 1 => rfl
  measurable_toFun := measurable_pi_iff.mpr fun n ↦ match n with
    | 0 => measurable_fst | k + 1 => (measurable_pi_apply k).comp measurable_snd
  measurable_invFun :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))

private def constSeq' {E : Type*} [MeasurableSpace E] (t₀ : ℝ) (m₀ : Sum E ℝ)
    (sTail : SeqSpace E) : SeqSpace E :=
  seqEquiv' E ((fun _ ↦ t₀, fun _ ↦ m₀), sTail)

variable {E : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E]

omit [MeasurableSpace E] in
private lemma thetaPath_congr_w (env : RegimeEnv E) (i : E) (w₁ w₂ : ℝ≥0 → ℝ)
    (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ) (t : ℝ≥0) :
    thetaPath env i w₁ waits marks t = thetaPath env i w₂ waits marks t := by
  have h12 : ∀ n, (stepRec env i 0 w₁ waits marks n).1 = (stepRec env i 0 w₂ waits marks n).1 ∧
      (stepRec env i 0 w₁ waits marks n).2.1 = (stepRec env i 0 w₂ waits marks n).2.1 := fun n ↦ by
    have ha := stepRec_fst_snd_eq_clockRec env i 0 w₁ waits marks n
    have hb := stepRec_fst_snd_eq_clockRec env i 0 w₂ waits marks n
    rw [← hb] at ha
    exact Prod.ext_iff.mp ha
  have hidx : stepIdx env i w₁ waits marks t = stepIdx env i w₂ waits marks t := by
    cases h : stepIdx env i w₂ waits marks t with
    | some k =>
      obtain ⟨hle, hlt⟩ := (stepIdx_eq_some_iff env i 0 w₂ waits marks t k).mp h
      exact (stepIdx_eq_some_iff env i 0 w₁ waits marks t k).mpr
        ⟨(h12 k).2 ▸ hle, (h12 (k + 1)).2 ▸ hlt⟩
    | none =>
      by_contra hne
      cases h' : stepIdx env i w₁ waits marks t with
      | none => exact hne h'
      | some k =>
        obtain ⟨hle, hlt⟩ := (stepIdx_eq_some_iff env i 0 w₁ waits marks t k).mp h'
        have h2 := (stepIdx_eq_some_iff env i 0 w₂ waits marks t k).mpr
          ⟨(h12 k).2.symm ▸ hle, (h12 (k + 1)).2.symm ▸ hlt⟩
        rw [h] at h2; cases h2
  rw [thetaPath_def, thetaPath_def, hidx]
  cases stepIdx env i w₂ waits marks t with
  | none => rfl
  | some k => exact (h12 k).1

private lemma measurable_thetaSeq_uncurry [MeasurableSingletonClass E] (env : RegimeEnv E)
    (i : E) : Measurable (fun p : ℝ × SeqSpace E ↦ thetaSeq env i p.1.toNNReal p.2) := by
  have : Countable E := Finite.to_countable
  have hdisc : DiscreteMeasurableSpace E := MeasurableSingletonClass.toDiscreteMeasurableSpace
  intro S _
  have hpre : (fun p : ℝ × SeqSpace E ↦ thetaSeq env i p.1.toNNReal p.2) ⁻¹' S =
      ⋃ j ∈ S, {p : ℝ × SeqSpace E | thetaSeq env i p.1.toNNReal p.2 = j} := by ext p; simp
  rw [hpre]
  refine MeasurableSet.biUnion (to_countable S) fun j _ ↦ ?_
  let st : ℕ → SeqSpace E → E × ℝ≥0 × ℝ × ℝ := fun k s ↦
    stepRec env i 0 zeroPath (waitsOf s) (marksOf s) k
  have hst_m : ∀ k, Measurable (st k) := fun k ↦
    (measurable_stepRec env i 0 k).comp (measurable_const.prodMk measurable_id)
  have ht : Measurable (fun p : ℝ × SeqSpace E ↦ p.1.toNNReal) :=
    continuous_real_toNNReal.measurable.comp measurable_fst
  have heq : {p : ℝ × SeqSpace E | thetaSeq env i p.1.toNNReal p.2 = j} =
      (⋃ k : ℕ, {p : ℝ × SeqSpace E | (st k p.2).2.1 ≤ p.1.toNNReal} ∩
        {p : ℝ × SeqSpace E | p.1.toNNReal < (st (k + 1) p.2).2.1} ∩
        {p : ℝ × SeqSpace E | (st k p.2).1 = j}) ∪
      (if i = j then ⋂ n : ℕ, {p : ℝ × SeqSpace E | (st (n + 1) p.2).2.1 ≤ p.1.toNNReal}
        else ∅) := by
    ext ⟨r, s⟩; simp only [mem_ofPred_eq, mem_union, mem_iUnion, mem_inter_iff]
    rw [thetaSeq, thetaPath_def]
    cases hidx : stepIdx env i zeroPath (waitsOf s) (marksOf s) r.toNNReal with
    | some k =>
      obtain ⟨hle, hlt⟩ :=
        (stepIdx_eq_some_iff env i 0 zeroPath (waitsOf s) (marksOf s) r.toNNReal k).mp hidx
      constructor
      · intro hst_eq; exact Or.inl ⟨k, ⟨hle, hlt⟩, hst_eq⟩
      · rintro (⟨k', ⟨hle', hlt'⟩, hst'⟩ | hnone)
        · have hk_eq := (stepIdx_eq_some_iff env i 0 zeroPath (waitsOf s) (marksOf s)
            r.toNNReal k').mpr ⟨hle', hlt'⟩
          rw [hidx] at hk_eq; exact (Option.some.inj hk_eq) ▸ hst'
        · split_ifs at hnone with hij
          · exact absurd (mem_iInter.mp hnone k) (not_le_of_gt hlt)
          · exact False.elim hnone
    | none =>
      have hall : ∀ n : ℕ, (st (n + 1) s).2.1 ≤ r.toNNReal := by
        intro n; by_contra hlt; push Not at hlt
        have hex : ∃ m, r.toNNReal < (st (m + 1) s).2.1 := ⟨n, hlt⟩
        classical
        have h1 := (stepIdx_eq_some_iff env i 0 zeroPath (waitsOf s) (marksOf s) r.toNNReal
          (Nat.find hex)).mpr
          ⟨by cases h0 : Nat.find hex with
              | zero => simp [stepRec_zero]
              | succ m => exact not_lt.mp (Nat.find_min hex (m := m) (by omega)),
            Nat.find_spec hex⟩
        rw [hidx] at h1; cases h1
      constructor
      · intro hij
        refine Or.inr ?_
        rw [ite_eq_left hij]
        exact mem_iInter.mpr hall
      · rintro (⟨k, ⟨_, hlt⟩, _⟩ | hnone)
        · exact absurd (hall k) (not_le_of_gt hlt)
        · split_ifs at hnone with hij
          · exact hij
          · exact False.elim hnone
  rw [heq]
  refine (MeasurableSet.iUnion fun k ↦
    ((measurableSet_le ((measurable_fst.comp (measurable_snd.comp (hst_m k))).comp measurable_snd)
      ht).inter (measurableSet_lt ht
        ((measurable_fst.comp (measurable_snd.comp (hst_m (k + 1)))).comp measurable_snd))).inter
    (((measurable_fst.comp (hst_m k)).comp measurable_snd) (measurableSet_singleton j))).union ?_
  split_ifs
  · exact MeasurableSet.iInter fun n ↦
      measurableSet_le ((measurable_fst.comp (measurable_snd.comp (hst_m (n + 1)))).comp
        measurable_snd) ht
  · exact MeasurableSet.empty

private lemma measurePreserving_seqEquiv' (env : RegimeEnv E) :
    MeasurePreserving (seqEquiv' E) ((stepLaw env).prod (stepSeqMeasure env))
      (stepSeqMeasure env) := by
  have : IsProbabilityMeasure (stepLaw env) := isProbabilityMeasure_stepLaw env
  have : IsProbabilityMeasure (stepSeqMeasure env) := isProbabilityMeasure_stepSeqMeasure env
  refine ⟨(seqEquiv' E).measurable, ?_⟩
  rw [stepSeqMeasure_def]
  refine Measure.eq_infinitePi (fun _ ↦ stepLaw env) fun S T hT ↦ ?_
  rw [Measure.map_apply (seqEquiv' E).measurable
    (MeasurableSet.pi S.countable_toSet fun n _ ↦ hT n)]
  let S' : Finset ℕ := S.preimage Nat.succ (fun _ _ _ _ h ↦ Nat.succ.inj h)
  have hmem_S' : ∀ k, k ∈ S' ↔ k + 1 ∈ S := fun _ ↦ Finset.mem_preimage
  have hpre : seqEquiv' E ⁻¹' Set.pi S T =
      (if (0 : ℕ) ∈ S then T 0 else univ) ×ˢ Set.pi S' (fun k ↦ T (k + 1)) := by
    ext ⟨s₀, sTail⟩; simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, hmem_S']
    refine ⟨fun h ↦ ⟨?_, fun k hk ↦ h (k + 1) hk⟩, fun ⟨h0, htail⟩ n hn ↦ ?_⟩
    · by_cases h0 : (0 : ℕ) ∈ S
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn)]; exact h 0 h0
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h0)]; trivial
    · cases n with
      | zero => rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hn hc)] at h0; exact h0
      | succ k => exact htail k hn
  rw [hpre, Measure.prod_prod, ← stepSeqMeasure_def, stepSeqMeasure_def,
    Measure.infinitePi_pi (fun _ ↦ stepLaw env) (fun k _ ↦ hT (k + 1))]
  have himg : S'.image Nat.succ = S.erase 0 := by
    ext n; simp only [Finset.mem_image, Finset.mem_erase, hmem_S']
    exact ⟨fun ⟨k, hk, heq⟩ ↦ heq ▸ ⟨Nat.succ_ne_zero k, hk⟩, fun ⟨hn0, hn⟩ ↦ by
      cases n with | zero => exact absurd rfl hn0 | succ k => exact ⟨k, hn, rfl⟩⟩
  have hprod_eq : ∏ k ∈ S', stepLaw env (T (k + 1)) = ∏ n ∈ S.erase 0, stepLaw env (T n) := by
    rw [← himg, Finset.prod_image (f := fun n ↦ stepLaw env (T n))
      (fun _ _ _ _ h ↦ Nat.succ.inj h)]
  by_cases h0 : (0 : ℕ) ∈ S
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn), hprod_eq,
      Finset.mul_prod_erase S (fun n ↦ stepLaw env (T n)) h0]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h0), measure_univ, one_mul, hprod_eq,
      Finset.erase_eq_of_notMem h0]

private lemma measurePreserving_stepLaw_eval' (env : RegimeEnv E) (i : E) :
    MeasurePreserving (fun s₀ : (E → ℝ) × (E → Sum E ℝ) ↦ (s₀.1 i, s₀.2 i)) (stepLaw env)
      ((ProbabilityTheory.expMeasure (totalEventRate env i)).prod (markMeasure env i)) := by
  have : ∀ j, IsProbabilityMeasure (ProbabilityTheory.expMeasure (totalEventRate env j)) :=
    fun j ↦ isProbabilityMeasure_expMeasure (totalEventRate_pos env j)
  have : ∀ j, IsProbabilityMeasure (markMeasure env j) :=
    fun j ↦ isProbabilityMeasure_markMeasure env j
  rw [stepLaw_def]
  exact (measurePreserving_eval _ i).prod (measurePreserving_eval _ i)

omit [Fintype E] [DecidableEq E] [MeasurableSpace E] in
private lemma finset_inf'_measurable {α : Type*} [MeasurableSpace α] (s : Finset E)
    (hs : s.Nonempty) (f : E → α → ℝ≥0) (hf : ∀ j, Measurable (f j)) :
    Measurable (fun a ↦ s.inf' hs (fun j ↦ f j a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert k s hk ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using hf k
    · have heq : (fun a ↦ (insert k s).inf' hs (fun j ↦ f j a)) =
          fun a ↦ min (f k a) (s.inf' hne fun j ↦ f j a) := by
        funext a
        refine le_antisymm ?_ ?_
        · refine le_min (Finset.inf'_le _ (Finset.mem_insert_self k s)) ?_
          exact Finset.le_inf' hne _ fun j hj ↦ Finset.inf'_le _ (Finset.mem_insert_of_mem hj)
        · refine Finset.le_inf' hs _ fun j hj ↦ ?_
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (Finset.inf'_le _ hj')
      rw [heq]; exact (hf k).min (ih hne)

private lemma ae_nonExp_stepSeqMeasure (env : RegimeEnv E) (i : E) :
    ∀ᵐ s ∂(stepSeqMeasure env),
      Tendsto (fun n ↦ (stepRec env i 0 zeroPath (waitsOf s) (marksOf s) n).2.1) atTop atTop := by
  have : IsProbabilityMeasure (stepSeqMeasure env) := isProbabilityMeasure_stepSeqMeasure env
  let minW : ℕ → SeqSpace E → ℝ≥0 := fun k s ↦
    Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ fun j ↦ (waitsOf s k j).toNNReal
  have hmin_meas : ∀ k, Measurable (minW k) := fun k ↦
    finset_inf'_measurable Finset.univ ⟨i, Finset.mem_univ i⟩ _ fun j ↦ by
      simp_rw [waitsOf_apply]
      exact continuous_real_toNNReal.measurable.comp
        ((measurable_pi_apply j).comp (measurable_fst.comp (measurable_pi_apply k)))
  have harr_ge : ∀ n s, ∑ k ∈ Finset.range n, minW k s ≤
      (stepRec env i 0 zeroPath (waitsOf s) (marksOf s) n).2.1 := fun n s ↦ by
    induction n with
    | zero => simp [stepRec_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, stepRec_succ, stepNext_def]
      exact add_le_add ih (Finset.inf'_le _ (Finset.mem_univ _))
  let φ : (E → ℝ) × (E → Sum E ℝ) → ℝ := fun p ↦
    Real.exp (-((Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ fun j ↦ (p.1 j).toNNReal : ℝ≥0) : ℝ))
  have hφ_meas : Measurable φ :=
    Real.continuous_exp.measurable.comp (NNReal.continuous_coe.measurable.comp
      (finset_inf'_measurable Finset.univ ⟨i, Finset.mem_univ i⟩ _ fun j ↦
        continuous_real_toNNReal.measurable.comp ((measurable_pi_apply j).comp measurable_fst))).neg
  let X : ℕ → SeqSpace E → ℝ := fun k s ↦ Real.exp (-((minW k s : ℝ≥0) : ℝ))
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦
    Real.continuous_exp.measurable.comp (NNReal.continuous_coe.measurable.comp (hmin_meas k)).neg
  have hX_le1 : ∀ k s, X k s ≤ 1 := fun k s ↦ Real.exp_le_one_iff.mpr (by simp)
  have hX_nn : ∀ k s, 0 ≤ X k s := fun k s ↦ (Real.exp_pos _).le
  have hX_eq : X = fun k s ↦ φ (s k) := by ext k s; simp only [X, φ, minW, waitsOf_apply]
  have hX_indep : iIndepFun X (stepSeqMeasure env) := by
    rw [hX_eq, stepSeqMeasure_def]
    exact @ProbabilityTheory.iIndepFun_infinitePi ℕ (fun _ ↦ ℝ) _
      (fun _ ↦ (E → ℝ) × (E → Sum E ℝ)) _ (fun _ ↦ stepLaw env)
      (fun _ ↦ isProbabilityMeasure_stepLaw env) (fun _ ↦ φ) (fun _ ↦ hφ_meas)
  have hlaw_coord : ∀ k, HasLaw (fun s : SeqSpace E ↦ s k) (stepLaw env) (stepSeqMeasure env) :=
    fun k ↦ by
      rw [stepSeqMeasure_def]
      exact (@measurePreserving_eval_infinitePi ℕ (fun _ ↦ (E → ℝ) × (E → Sum E ℝ)) _
        (fun _ ↦ stepLaw env) (fun _ ↦ isProbabilityMeasure_stepLaw env) k).hasLaw
  have hlaw_X : ∀ k, HasLaw (X k) ((stepLaw env).map φ) (stepSeqMeasure env) := fun k ↦ by
    rw [hX_eq]
    exact (⟨hφ_meas.aemeasurable, rfl⟩ : HasLaw φ ((stepLaw env).map φ) (stepLaw env)).comp
      (hlaw_coord k)
  let ρ : ℝ := ∫ s, X 0 s ∂(stepSeqMeasure env)
  have hρ_nn : 0 ≤ ρ := integral_nonneg (hX_nn 0)
  have hX0_lt1 : ∀ᵐ s ∂(stepSeqMeasure env), X 0 s < 1 := by
    have hae : ∀ᵐ s ∂(stepSeqMeasure env), ∀ j : E, 0 < waitsOf s 0 j := by
      refine ae_all_iff.mpr fun j ↦ ?_
      have hlaw_j : HasLaw (fun s : SeqSpace E ↦ waitsOf s 0 j)
          (ProbabilityTheory.expMeasure (totalEventRate env j)) (stepSeqMeasure env) := by
        have : ∀ r, IsProbabilityMeasure (ProbabilityTheory.expMeasure (totalEventRate env r)) :=
          fun r ↦ isProbabilityMeasure_expMeasure (totalEventRate_pos env r)
        have : ∀ r, IsProbabilityMeasure (markMeasure env r) :=
          fun r ↦ isProbabilityMeasure_markMeasure env r
        have h0 := hlaw_coord 0
        rw [stepLaw_def] at h0
        have h1 := (measurePreserving_eval _ j).hasLaw.comp (measurePreserving_fst.hasLaw.comp h0)
        simpa only [Function.comp_def, waitsOf_apply] using h1
      exact TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hlaw_j
    refine hae.mono fun s hs ↦ Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (NNReal.coe_pos.mpr ?_))
    exact (Finset.lt_inf'_iff (H := ⟨i, Finset.mem_univ i⟩)).mpr fun j _ ↦
      Real.lt_toNNReal_iff_coe_lt.mpr (by simpa using hs j)
  have hρ_lt1 : ρ < 1 := by
    have hint : Integrable (fun s ↦ 1 - X 0 s) (stepSeqMeasure env) :=
      Integrable.of_bound (measurable_const.sub (hX_meas 0)).aestronglyMeasurable 1
        (Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hX_le1 0 s))]; linarith [hX_nn 0 s])
    have hpos_int : 0 < ∫ s, 1 - X 0 s ∂(stepSeqMeasure env) := by
      rw [integral_pos_iff_support_of_nonneg (fun s ↦ sub_nonneg.mpr (hX_le1 0 s)) hint]
      have hsupp : {s | X 0 s < 1} ⊆ Function.support fun s ↦ 1 - X 0 s := fun s hs ↦ by
        change X 0 s < 1 at hs; simp only [Function.mem_support, ne_eq, sub_eq_zero]; linarith
      have hcompl : (stepSeqMeasure env) {s | X 0 s < 1}ᶜ = 0 := ae_iff.mp hX0_lt1
      have hprob1 : (stepSeqMeasure env) {s | X 0 s < 1} = 1 := by
        rw [← compl_compl {s | X 0 s < 1}, measure_compl (measurableSet_lt (hX_meas 0)
          measurable_const).compl (measure_ne_top _ _), hcompl, tsub_zero, measure_univ]
      exact lt_of_lt_of_le zero_lt_one (hprob1 ▸ measure_mono hsupp)
    have hX0_int : Integrable (X 0) (stepSeqMeasure env) := Integrable.of_bound
      (hX_meas 0).aestronglyMeasurable 1 (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hX_le1 0 s)
    have hsub_int : ∫ s, 1 - X 0 s ∂(stepSeqMeasure env) = 1 - ρ := by
      rw [integral_sub (integrable_const 1) hX0_int, integral_const, smul_eq_mul,
        measureReal_def, measure_univ, ENNReal.toReal_one, mul_one]
    linarith
  have hint_prod : ∀ n, ∫ s, ∏ k ∈ Finset.range n, X k s ∂(stepSeqMeasure env) = ρ ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      simp_rw [Finset.prod_range_succ]
      have hρ_eq : ρ = ∫ x, x ∂((stepLaw env).map φ) := (hlaw_X 0).integral_eq
      rw [pow_succ, ← ih, hρ_eq, ← (hlaw_X n).integral_eq]
      have hind := hX_indep.indepFun_prod_range_succ hX_meas n
      have hpeq : (∏ k ∈ Finset.range n, X k) = fun s ↦ ∏ k ∈ Finset.range n, X k s := by
        ext s; simp
      have hprod_meas : Measurable (∏ k ∈ Finset.range n, X k) := by
        rw [hpeq]; exact Finset.measurable_prod _ fun k _ ↦ hX_meas k
      simpa using hind.integral_mul_eq_mul_integral hprod_meas.aestronglyMeasurable
        (hX_meas n).aestronglyMeasurable
  have hnull_M : ∀ M : ℕ, (stepSeqMeasure env)
      {s | ∀ n, ∑ k ∈ Finset.range n, minW k s ≤ (M : ℝ≥0)} = 0 := by
    intro M; let A : Set (SeqSpace E) := {s | ∀ n, ∑ k ∈ Finset.range n, minW k s ≤ (M : ℝ≥0)}
    have hA_meas : MeasurableSet A := by
      change MeasurableSet {s | ∀ n, ∑ k ∈ Finset.range n, minW k s ≤ (M : ℝ≥0)}
      simp_rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun n ↦
        measurableSet_le (Finset.measurable_sum (Finset.range n) fun k _ ↦ hmin_meas k)
          measurable_const
    have hpow : ∀ n, Real.exp (-(M : ℝ)) * (stepSeqMeasure env).real A ≤ ρ ^ n := fun n ↦ by
      have hprod_int : Integrable (fun s ↦ ∏ k ∈ Finset.range n, X k s) (stepSeqMeasure env) :=
        Integrable.of_bound (Finset.measurable_prod _ fun k _ ↦ hX_meas k).aestronglyMeasurable 1
          (Eventually.of_forall fun s ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun k _ ↦ hX_nn k s)]
            exact Finset.prod_le_one₀ (fun k _ ↦ hX_nn k s) fun k _ ↦ hX_le1 k s)
      calc Real.exp (-(M : ℝ)) * (stepSeqMeasure env).real A
          = ∫ _ in A, Real.exp (-(M : ℝ)) ∂(stepSeqMeasure env) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ s in A, ∏ k ∈ Finset.range n, X k s ∂(stepSeqMeasure env) := by
              refine setIntegral_mono_on (integrable_const _) hprod_int.integrableOn hA_meas
                fun s hs ↦ ?_
              have hle := Real.exp_le_exp.mpr (neg_le_neg (NNReal.coe_le_coe.mpr (hs n)))
              simpa [X, NNReal.coe_sum, ← Finset.sum_neg_distrib, Real.exp_sum] using hle
        _ ≤ ∫ s, ∏ k ∈ Finset.range n, X k s ∂(stepSeqMeasure env) :=
              setIntegral_le_integral hprod_int
                (Eventually.of_forall fun s ↦ Finset.prod_nonneg fun k _ ↦ hX_nn k s)
        _ = ρ ^ n := hint_prod n
    have hz : Real.exp (-(M : ℝ)) * (stepSeqMeasure env).real A = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt1) (Eventually.of_forall hpow))
        (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
    rcases mul_eq_zero.mp hz with hexp | hP
    · exact absurd hexp (Real.exp_pos _).ne'
    · exact (measureReal_eq_zero_iff (measure_ne_top _ A)).mp hP
  rw [ae_iff]; refine measure_mono_null (fun s hs ↦ ?_) (measure_iUnion_null hnull_M)
  simp only [mem_ofPred_eq, tendsto_atTop_atTop, not_forall, not_exists, not_le] at hs
  rcases hs with ⟨B, hB⟩; refine mem_iUnion.mpr ⟨⌈(B : ℝ)⌉₊ + 1, fun n ↦ ?_⟩
  rcases hB n with ⟨k, hk, hk_lt⟩
  have hsum_le := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
    fun _ _ _ ↦ bot_le).trans (harr_ge k s)
  exact NNReal.coe_le_coe.mp (((NNReal.coe_le_coe.mpr hsum_le).trans_lt
    (NNReal.coe_lt_coe.mpr hk_lt)).le.trans (Nat.le_ceil (B : ℝ) |>.trans (by norm_cast; omega)))

private lemma thetaSeq_constSeq_eq_of_lt (env : RegimeEnv E) (i : E)
    {t : ℝ≥0} {t₀ : ℝ} (ht : t < t₀.toNNReal) (m₀ : Sum E ℝ) (sTail : SeqSpace E) :
    thetaSeq env i t (constSeq' t₀ m₀ sTail) = i := by
  have hk0 : stepIdx env i zeroPath (waitsOf (constSeq' t₀ m₀ sTail))
      (marksOf (constSeq' t₀ m₀ sTail)) t = some 0 :=
    (stepIdx_eq_some_iff env i 0 zeroPath _ _ t 0).mpr
      ⟨by simp [stepRec_zero], by
        rw [stepRec_succ, stepRec_zero, stepNext_def]
        simpa [constSeq', seqEquiv'] using ht⟩
  simp [thetaSeq, thetaPath_def, hk0, stepRec_zero]

private lemma thetaSeq_constSeq_eq_of_ge (env : RegimeEnv E) (i : E)
    {t : ℝ≥0} {t₀ : ℝ} (ht : t₀.toNNReal ≤ t) (m₀ : Sum E ℝ) (sTail : SeqSpace E)
    (hnonexp : ∃ n : ℕ, t - t₀.toNNReal <
      (stepRec env (Sum.elim id (fun _ ↦ i) m₀) 0 zeroPath
        (waitsOf sTail) (marksOf sTail) (n + 1)).2.1) :
    thetaSeq env i t (constSeq' t₀ m₀ sTail) =
      thetaSeq env (Sum.elim id (fun _ ↦ i) m₀) (t - t₀.toNNReal) sTail := by
  classical
  let s := constSeq' t₀ m₀ sTail
  let i₁ := Sum.elim id (fun _ ↦ i) m₀
  have hst1 : (stepRec env i 0 zeroPath (waitsOf s) (marksOf s) 1).1 = i₁ ∧
      (stepRec env i 0 zeroPath (waitsOf s) (marksOf s) 1).2.1 = t₀.toNNReal := by
    rw [stepRec_succ, stepRec_zero, stepNext_def]; dsimp only
    have hw0 : waitsOf s 0 i = t₀ := by simp [s, constSeq', seqEquiv']
    have hm0 : marksOf s 0 i = m₀ := by simp [s, constSeq', seqEquiv']
    rw [hw0, hm0, zero_add]; exact ⟨by cases m₀ <;> rfl, rfl⟩
  have hwaits_succ : (fun k ↦ waitsOf s (k + 1)) = waitsOf sTail :=
    funext fun k ↦ funext fun j ↦ by simp [s, constSeq', seqEquiv']
  have hmarks_succ : (fun k ↦ marksOf s (k + 1)) = marksOf sTail :=
    funext fun k ↦ funext fun j ↦ by simp [s, constSeq', seqEquiv']
  let k := Nat.find hnonexp
  have hk_tail : stepIdx env i₁ zeroPath (waitsOf sTail) (marksOf sTail) (t - t₀.toNNReal) =
      some k :=
    (stepIdx_eq_some_iff env i₁ 0 zeroPath
      (waitsOf sTail) (marksOf sTail) (t - t₀.toNNReal) k).mpr
      ⟨by
        cases h0 : k with
        | zero => simp [stepRec_zero]
        | succ m => exact not_lt.mp (Nat.find_min hnonexp (m := m) (by omega)),
       Nat.find_spec hnonexp⟩
  obtain ⟨hle_tail, hlt_tail⟩ := (stepIdx_eq_some_iff env i₁ 0 zeroPath
    (waitsOf sTail) (marksOf sTail) (t - t₀.toNNReal) k).mp hk_tail
  have hshift0 : shiftW (stepRec env i 0 zeroPath (waitsOf s) (marksOf s) 1).2.1 zeroPath =
      zeroPath := by ext r; simp [zeroPath, shiftW_apply]
  have hk_full : stepIdx env i zeroPath (waitsOf s) (marksOf s) t = some (k + 1) := by
    refine (stepIdx_eq_some_iff env i 0 zeroPath (waitsOf s) (marksOf s) t (k + 1)).mpr ⟨?_, ?_⟩
    · have hrec := stepRec_succ_shift env i 0 zeroPath (waitsOf s) (marksOf s) k
      dsimp only at hrec; rw [hshift0, hst1.1, hst1.2, hwaits_succ, hmarks_succ] at hrec
      rw [hrec.2.1, (stepRec_sub env i₁ _ 0 zeroPath (waitsOf sTail) (marksOf sTail) k).2.1]
      exact (add_le_add_right hle_tail t₀.toNNReal).trans_eq (add_tsub_cancel_of_le ht)
    · have hrec := stepRec_succ_shift env i 0 zeroPath (waitsOf s) (marksOf s) (k + 1)
      dsimp only at hrec; rw [hshift0, hst1.1, hst1.2, hwaits_succ, hmarks_succ] at hrec
      rw [hrec.2.1, (stepRec_sub env i₁ _ 0 zeroPath (waitsOf sTail) (marksOf sTail) (k + 1)).2.1]
      exact (add_lt_add_right hlt_tail t₀.toNNReal).trans_eq' (add_tsub_cancel_of_le ht)
  have hrec := stepRec_succ_shift env i 0 zeroPath (waitsOf s) (marksOf s) k
  dsimp only at hrec; rw [hshift0, hst1.1, hst1.2, hwaits_succ, hmarks_succ] at hrec
  rw [thetaSeq, thetaSeq, thetaPath_def, thetaPath_def, hk_full, hk_tail]; dsimp only
  rw [hrec.1, (stepRec_sub env i₁ _ 0 zeroPath (waitsOf sTail) (marksOf sTail) k).1]

private def transProbSeq (env : RegimeEnv E) (i j : E) (t : ℝ) : ℝ :=
  (stepSeqMeasure env).real {s : SeqSpace E | thetaSeq env i t.toNNReal s = j}

private lemma measurable_transProbSeq [MeasurableSingletonClass E] (env : RegimeEnv E) (i j : E) :
    Measurable (transProbSeq env i j) := by
  have : IsProbabilityMeasure (stepSeqMeasure env) := isProbabilityMeasure_stepSeqMeasure env
  have hm : Measurable (fun p : ℝ × SeqSpace E ↦
      ({q : ℝ × SeqSpace E | thetaSeq env i q.1.toNNReal q.2 = j}).indicator
        (fun _ ↦ (1 : ℝ)) p) :=
    measurable_const.indicator ((measurable_thetaSeq_uncurry env i) (measurableSet_singleton j))
  have heq : transProbSeq env i j = fun r : ℝ ↦ ∫ s,
      ({q : ℝ × SeqSpace E | thetaSeq env i q.1.toNNReal q.2 =
        j}).indicator (fun _ ↦ (1 : ℝ)) (r, s)
      ∂(stepSeqMeasure env) := by
    ext r
    have hset : {s : SeqSpace E | thetaSeq env i r.toNNReal s = j} =
        (fun s : SeqSpace E ↦ (r, s)) ⁻¹'
          {q : ℝ × SeqSpace E | thetaSeq env i q.1.toNNReal q.2 = j} := rfl
    have hint := integral_indicator_const (1 : ℝ) (μ := stepSeqMeasure env)
      (hset ▸ ((measurable_thetaSeq_uncurry env i) (measurableSet_singleton j)).preimage
        (measurable_const.prodMk measurable_id))
    simp only [smul_eq_mul, mul_one] at hint
    rw [transProbSeq, ← hint]; rfl
  rw [heq]; exact hm.stronglyMeasurable.integral_prod_right'.measurable

private lemma transProbSeq_bounds (env : RegimeEnv E) (i j : E)
    (t : ℝ) : 0 ≤ transProbSeq env i j t ∧ transProbSeq env i j t ≤ 1 := by
  have : IsProbabilityMeasure (stepSeqMeasure env) := isProbabilityMeasure_stepSeqMeasure env
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

private lemma transProbSeq_zero (env : RegimeEnv E) (i j : E) :
    transProbSeq env i j 0 = if i = j then 1 else 0 := by
  have : IsProbabilityMeasure (stepSeqMeasure env) := isProbabilityMeasure_stepSeqMeasure env
  have hae : ∀ᵐ s ∂(stepSeqMeasure env), 0 < waitsOf s 0 i := by
    have : ∀ r, IsProbabilityMeasure (ProbabilityTheory.expMeasure (totalEventRate env r)) :=
      fun r ↦ isProbabilityMeasure_expMeasure (totalEventRate_pos env r)
    have : ∀ r, IsProbabilityMeasure (markMeasure env r) :=
      fun r ↦ isProbabilityMeasure_markMeasure env r
    have h0 : HasLaw (fun s : SeqSpace E ↦ s 0) (stepLaw env) (stepSeqMeasure env) := by
      rw [stepSeqMeasure_def]
      exact (@measurePreserving_eval_infinitePi ℕ (fun _ ↦ (E → ℝ) × (E → Sum E ℝ)) _
        (fun _ ↦ stepLaw env) (fun _ ↦ isProbabilityMeasure_stepLaw env) 0).hasLaw
    rw [stepLaw_def] at h0
    have hwaits0 : ∀ s : SeqSpace E,
        waitsOf s 0 i = (Function.eval i ∘ Prod.fst ∘ fun s' : SeqSpace E ↦ s' 0) s :=
      fun s ↦ waitsOf_apply s 0 i
    simp_rw [hwaits0]
    exact TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
      ((measurePreserving_eval _ i).hasLaw.comp (measurePreserving_fst.hasLaw.comp h0))
  have hcongr : ({s : SeqSpace E | thetaSeq env i (0 : ℝ).toNNReal s = j} : Set (SeqSpace E))
      =ᵐ[stepSeqMeasure env] if i = j then univ else ∅ := by
    filter_upwards [hae] with s hs
    have hk0 : stepIdx env i zeroPath (waitsOf s) (marksOf s) 0 = some 0 :=
      (stepIdx_eq_some_iff env i 0 zeroPath (waitsOf s) (marksOf s) 0 0).mpr
        ⟨by simp [stepRec_zero], by
          rw [stepRec_succ, stepRec_zero, stepNext_def]
          dsimp only
          rw [zero_add]
          exact Real.lt_toNNReal_iff_coe_lt.mpr (NNReal.coe_zero ▸ hs)⟩
    simp only [Real.toNNReal_zero, thetaSeq, thetaPath_def, hk0, stepRec_zero]
    split_ifs with hij <;> simp [hij]
  rw [transProbSeq, measureReal_def, measure_congr hcongr, ← measureReal_def]
  split_ifs <;> simp

private lemma transProbSeq_renewal_eq [MeasurableSingletonClass E] (env : RegimeEnv E) (i j : E)
    {t : ℝ} (ht : 0 ≤ t) :
    transProbSeq env i j t =
      (if i = j then 1 else 0) * Real.exp (-totalEventRate env i * t) +
      ∫ u in (0 : ℝ)..t, Real.exp (-totalEventRate env i * u) *
        ((∑ k ∈ Finset.univ.erase i, env.qMatrix i k * transProbSeq env k j (t - u)) +
          env.alpha i * transProbSeq env i j (t - u)) := by
  let S := stepSeqMeasure env
  let E_meas := ProbabilityTheory.expMeasure (totalEventRate env i)
  let M_meas := markMeasure env i
  have hrate := totalEventRate_pos env i
  have : IsProbabilityMeasure S := isProbabilityMeasure_stepSeqMeasure env
  have : IsProbabilityMeasure E_meas := isProbabilityMeasure_expMeasure hrate
  have : IsProbabilityMeasure M_meas := isProbabilityMeasure_markMeasure env i
  have : IsProbabilityMeasure (stepLaw env) := isProbabilityMeasure_stepLaw env
  have : IsProbabilityMeasure (env.jumpDist i) := env.isProb_jumpDist i
  let ind : SeqSpace E → ℝ := fun s ↦
    ({s' : SeqSpace E | thetaSeq env i t.toNNReal s' = j}).indicator (fun _ ↦ (1 : ℝ)) s
  have hind_meas : Measurable ind := measurable_const.indicator
    (((measurable_thetaSeq_uncurry env i).comp (measurable_const.prodMk measurable_id))
      (measurableSet_singleton j))
  have hind_int : Integrable ind S := Integrable.of_bound hind_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun s ↦ by
      dsimp only [ind]; by_cases hs : s ∈ {s' | thetaSeq env i t.toNNReal s' = j}
      · rw [Set.indicator_of_mem hs, norm_one]
      · rw [Set.indicator_of_notMem hs, norm_zero]; exact zero_le_one)
  have hcongr0 : ∀ (s₀ : (E → ℝ) × (E → Sum E ℝ)) (sTail : SeqSpace E),
      ind (seqEquiv' E (s₀, sTail)) = ind (constSeq' (s₀.1 i) (s₀.2 i) sTail) := by
    intro s₀ sTail
    let s₁ := seqEquiv' E (s₀, sTail); let s₂ := constSeq' (s₀.1 i) (s₀.2 i) sTail
    have hrec : ∀ n, stepRec env i 0 zeroPath (waitsOf s₁) (marksOf s₁) n =
        stepRec env i 0 zeroPath (waitsOf s₂) (marksOf s₂) n := fun n ↦
      stepRec_congr_zero_coord env i 0 zeroPath (by simp [s₁, s₂, constSeq', seqEquiv'])
        (by simp [s₁, s₂, constSeq', seqEquiv'])
        (fun k ↦ by ext r; simp [s₁, s₂, constSeq', seqEquiv'])
        (fun k ↦ by ext r; simp [s₁, s₂, constSeq', seqEquiv']) n
    have hidx : stepIdx env i zeroPath (waitsOf s₁) (marksOf s₁) t.toNNReal =
        stepIdx env i zeroPath (waitsOf s₂) (marksOf s₂) t.toNNReal := by
      cases h : stepIdx env i zeroPath (waitsOf s₂) (marksOf s₂) t.toNNReal with
      | some k =>
        have hk := (stepIdx_eq_some_iff env i 0 zeroPath (waitsOf s₂) (marksOf s₂)
          t.toNNReal k).mp h
        rw [← hrec k, ← hrec (k + 1)] at hk
        exact (stepIdx_eq_some_iff env i 0 zeroPath (waitsOf s₁) (marksOf s₁) t.toNNReal k).mpr hk
      | none =>
        by_contra hne
        cases h' : stepIdx env i zeroPath (waitsOf s₁) (marksOf s₁) t.toNNReal with
        | none => exact hne h'
        | some k =>
          have hk := (stepIdx_eq_some_iff env i 0 zeroPath (waitsOf s₁) (marksOf s₁)
            t.toNNReal k).mp h'
          rw [hrec k, hrec (k + 1)] at hk
          have h2 := (stepIdx_eq_some_iff env i 0 zeroPath (waitsOf s₂) (marksOf s₂)
            t.toNNReal k).mpr hk
          rw [h] at h2; cases h2
    have hth : thetaSeq env i t.toNNReal s₁ = thetaSeq env i t.toNNReal s₂ := by
      rw [thetaSeq, thetaSeq, thetaPath_def, thetaPath_def, hidx]
      cases stepIdx env i zeroPath (waitsOf s₂) (marksOf s₂) t.toNNReal with
      | none => rfl
      | some k => exact congrArg Prod.fst (hrec k)
    change ind s₁ = ind s₂
    simp only [ind, Set.indicator_apply, mem_ofPred_eq, hth]
  have hm_const : Measurable (fun p : (ℝ × Sum E ℝ) × SeqSpace E ↦
      constSeq' p.1.1 p.1.2 p.2) :=
    (seqEquiv' E).measurable.comp
      ((((measurable_pi_iff.mpr fun _ ↦ measurable_fst).comp measurable_fst).prodMk
        ((measurable_pi_iff.mpr fun _ ↦ measurable_snd).comp measurable_fst)).prodMk measurable_snd)
  have hint_prod : Integrable (fun p : (ℝ × Sum E ℝ) × SeqSpace E ↦
      ind (constSeq' p.1.1 p.1.2 p.2)) ((E_meas.prod M_meas).prod S) :=
    Integrable.of_bound (hind_meas.comp hm_const).aestronglyMeasurable 1
      (Eventually.of_forall fun p ↦ by
        dsimp only [ind]; by_cases hs : constSeq' p.1.1 p.1.2 p.2 ∈
            {s' | thetaSeq env i t.toNNReal s' = j}
        · rw [Set.indicator_of_mem hs, norm_one]
        · rw [Set.indicator_of_notMem hs, norm_zero]; exact zero_le_one)
  have hp_eq1 : transProbSeq env i j t =
      ∫ t₀ : ℝ, ∫ m₀ : Sum E ℝ, ∫ sTail : SeqSpace E, ind (constSeq' t₀ m₀ sTail)
        ∂S ∂M_meas ∂E_meas := by
    have hset1 : {s' : SeqSpace E | thetaSeq env i t.toNNReal s' = j} =
        (fun s : SeqSpace E ↦ (t, s)) ⁻¹'
          {q : ℝ × SeqSpace E | thetaSeq env i q.1.toNNReal q.2 = j} := rfl
    have hint1 := integral_indicator_const (1 : ℝ) (μ := S)
      (hset1 ▸ ((measurable_thetaSeq_uncurry env i) (measurableSet_singleton j)).preimage
        (measurable_const.prodMk measurable_id))
    simp only [smul_eq_mul, mul_one] at hint1
    rw [transProbSeq, ← hint1]
    change ∫ s, ind s ∂S = _
    rw [← (measurePreserving_seqEquiv' env).integral_comp',
      integral_prod (fun z ↦ ind (seqEquiv' E z))
        (((measurePreserving_seqEquiv' env).integrable_comp_emb
          (seqEquiv' E).measurableEmbedding).mpr hind_int)]
    have hcongr_s₀ : (fun s₀ : (E → ℝ) × (E → Sum E ℝ) ↦
        ∫ sTail, ind (seqEquiv' E (s₀, sTail)) ∂S) =
        fun s₀ ↦ ∫ sTail, ind (constSeq' (s₀.1 i) (s₀.2 i) sTail) ∂S := by
      ext s₀; exact integral_congr_ae (Eventually.of_forall fun sTail ↦ hcongr0 s₀ sTail)
    rw [hcongr_s₀]
    have hmp := measurePreserving_stepLaw_eval' env i
    have hint_left : Integrable (fun p : ℝ × Sum E ℝ ↦
        ∫ sTail : SeqSpace E, ind (constSeq' p.1 p.2 sTail) ∂S) (E_meas.prod M_meas) :=
      Integrable.integral_prod_left hint_prod
    have hmap_int := (integral_map hmp.measurable.aemeasurable
      (f := fun p : ℝ × Sum E ℝ ↦
        ∫ sTail : SeqSpace E, ind (constSeq' p.1 p.2 sTail) ∂S)
      (hmp.map_eq.symm ▸ hint_left.aestronglyMeasurable)).symm
    rw [hmp.map_eq] at hmap_int
    rw [hmap_int, integral_prod (fun p : ℝ × Sum E ℝ ↦
        ∫ sTail : SeqSpace E, ind (constSeq' p.1 p.2 sTail) ∂S) hint_left]
  have hae_t₀ : ∀ᵐ t₀ ∂E_meas, 0 < t₀ ∧ t₀ ≠ t :=
    (TauCeti.Probability.ae_pos_expMeasure (totalEventRate env i)).and
      (ae_iff.mpr (by rw [show {t₀ : ℝ | ¬ t₀ ≠ t} =
        {t} from by ext; simp]; exact measure_singleton t))
  have hinner_t₀ : ∀ t₀ : ℝ, 0 < t₀ → t₀ ≠ t →
      (∫ m₀ : Sum E ℝ, ∫ sTail : SeqSpace E, ind (constSeq' t₀ m₀ sTail) ∂S ∂M_meas) =
      if t < t₀ then (if i = j then 1 else 0) else
        (totalEventRate env i)⁻¹ *
          ((∑ k ∈ Finset.univ.erase i, env.qMatrix i k * transProbSeq env k j (t - t₀)) +
            env.alpha i * transProbSeq env i j (t - t₀)) := by
    intro t₀ ht₀ hne
    by_cases hlt : t < t₀
    · rw [ite_eq_left hlt]
      have hlt_nn : t.toNNReal < t₀.toNNReal :=
        Real.lt_toNNReal_iff_coe_lt.mpr (by rwa [Real.coe_toNNReal t ht])
      have hcongr_m : ∀ (m₀ : Sum E ℝ) (sTail : SeqSpace E),
          ind (constSeq' t₀ m₀ sTail) = if i = j then 1 else 0 := by
        intro m₀ sTail; dsimp only [ind]
        simp only [Set.indicator_apply, mem_ofPred_eq, thetaSeq_constSeq_eq_of_lt env i hlt_nn]
      simp_rw [hcongr_m]; simp
    · rw [ite_eq_right hlt]
      have hle_real : t₀ ≤ t := le_of_not_gt hlt
      have hle_nn : t₀.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hle_real
      have hsub_nn : t.toNNReal - t₀.toNNReal = (t - t₀).toNNReal := by
        ext; rw [NNReal.coe_sub hle_nn, Real.coe_toNNReal t ht, Real.coe_toNNReal t₀ ht₀.le,
          Real.coe_toNNReal (t - t₀) (sub_nonneg.mpr hle_real)]
      have hae_nonexp : ∀ᵐ sTail ∂S, ∀ r : E,
          Tendsto (fun n ↦ (stepRec env r 0 zeroPath (waitsOf sTail) (marksOf sTail) n).2.1)
            atTop atTop := ae_all_iff.mpr fun r ↦ ae_nonExp_stepSeqMeasure env r
      have hinner_m : ∀ m₀ : Sum E ℝ,
          (∫ sTail : SeqSpace E, ind (constSeq' t₀ m₀ sTail) ∂S) =
            transProbSeq env (Sum.elim id (fun _ ↦ i) m₀) j (t - t₀) := by
        intro m₀; let i₁ := Sum.elim id (fun _ ↦ i) m₀
        have hcongr_s : (fun sTail : SeqSpace E ↦ ind (constSeq' t₀ m₀ sTail)) =ᵐ[S]
            fun sTail ↦ ({s' : SeqSpace E | thetaSeq env i₁ (t - t₀).toNNReal s' = j}).indicator
              (fun _ ↦ (1 : ℝ)) sTail := by
          filter_upwards [hae_nonexp] with sTail hnonexp_all
          obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (hnonexp_all i₁) ((t - t₀).toNNReal + 1)
          have hex : ∃ n : ℕ, t.toNNReal - t₀.toNNReal <
              (stepRec env i₁ 0 zeroPath (waitsOf sTail) (marksOf sTail) (n + 1)).2.1 := by
            refine ⟨N, ?_⟩; rw [hsub_nn]
            exact (lt_add_one _).trans_le ((hN N le_rfl).trans
              (stepRec_mono_time env i₁ 0 zeroPath _ _ (Nat.le_succ N)))
          dsimp only [ind, i₁]
          simp only [Set.indicator_apply, mem_ofPred_eq,
            thetaSeq_constSeq_eq_of_ge env i hle_nn m₀ sTail hex, hsub_nn]
        have hset2 : {s' : SeqSpace E | thetaSeq env i₁ (t - t₀).toNNReal s' = j} =
            (fun s : SeqSpace E ↦ (t - t₀, s)) ⁻¹'
              {q : ℝ × SeqSpace E | thetaSeq env i₁ q.1.toNNReal q.2 = j} := rfl
        have hint2 := integral_indicator_const (1 : ℝ) (μ := S)
          (hset2 ▸ ((measurable_thetaSeq_uncurry env i₁) (measurableSet_singleton j)).preimage
            (measurable_const.prodMk measurable_id))
        simp only [smul_eq_mul, mul_one] at hint2
        rw [integral_congr_ae hcongr_s]
        exact hint2
      simp_rw [hinner_m]
      have : Countable E := Finite.to_countable
      have hg_meas : Measurable
          (fun m₀ : Sum E ℝ ↦ transProbSeq env (Sum.elim id (fun _ ↦ i) m₀) j (t - t₀)) := by
        have h_inl : Measurable (fun k : E ↦ transProbSeq env k j (t - t₀)) :=
          Measurable.of_discrete
        have heq_sum : (fun m₀ : Sum E ℝ ↦ transProbSeq env (Sum.elim id (fun _ ↦ i) m₀) j (t -
          t₀)) =
            Sum.elim (fun k ↦ transProbSeq env k j (t - t₀))
              (fun _ ↦ transProbSeq env i j (t - t₀)) := by ext m₀; cases m₀ <;> rfl
        rw [heq_sum]; exact h_inl.sumElim measurable_const
      rw [integral_markMeasure env i hg_meas (fun m₀ ↦ by
        rw [abs_of_nonneg (transProbSeq_bounds env _ j _).1]
        exact (transProbSeq_bounds env _ j _).2)]
      simp only [Sum.elim_inl, Sum.elim_inr, integral_const, measureReal_def, measure_univ,
        ENNReal.toReal_one, smul_eq_mul, one_mul, id_eq]
      have hsum : (∑ k ∈ Finset.univ.erase i,
          (env.qMatrix i k / totalEventRate env i) * transProbSeq env k j (t - t₀)) =
          (totalEventRate env i)⁻¹ *
            ∑ k ∈ Finset.univ.erase i, env.qMatrix i k * transProbSeq env k j (t - t₀) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum]; ring
  rw [hp_eq1, integral_congr_ae (hae_t₀.mono fun t₀ ⟨ht₀, hne⟩ ↦ hinner_t₀ t₀ ht₀ hne),
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hrate]
  let g : ℝ → ℝ := fun r ↦
    (∑ k ∈ Finset.univ.erase i, env.qMatrix i k * transProbSeq env k j r) +
      env.alpha i * transProbSeq env i j r
  have hg_meas : Measurable g :=
    (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_transProbSeq env k j)).add
      (measurable_const.mul (measurable_transProbSeq env i j))
  have hg_bdd : ∀ r, |g r| ≤ totalEventRate env i := fun r ↦ by
    dsimp only [g]
    have hnn : 0 ≤ (∑ k ∈ Finset.univ.erase i, env.qMatrix i k * transProbSeq env k j r) +
        env.alpha i * transProbSeq env i j r :=
      add_nonneg (Finset.sum_nonneg fun k hk ↦ mul_nonneg
        (env.isMarkovGenerator.offDiag (Finset.ne_of_mem_erase hk).symm)
        (transProbSeq_bounds env k j r).1)
        (mul_nonneg (env.alpha_pos i).le (transProbSeq_bounds env i j r).1)
    rw [abs_of_nonneg hnn, totalEventRate_eq_sum]
    refine add_le_add (Finset.sum_le_sum fun k hk ↦ ?_) ?_
    · have hq := env.isMarkovGenerator.offDiag (Finset.ne_of_mem_erase hk).symm
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (transProbSeq_bounds env k j r).2 hq
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (transProbSeq_bounds env i j r).2 (env.alpha_pos i).le
  have hint_full : IntegrableOn (fun t₀ : ℝ ↦
      (totalEventRate env i * Real.exp (-(totalEventRate env i * t₀))) *
        if t < t₀ then (if i = j then 1 else 0) else (totalEventRate env i)⁻¹ * g (t - t₀))
      (Ioi 0) volume := by
    have hint_exp : IntegrableOn (fun t₀ : ℝ ↦
        totalEventRate env i * Real.exp (-(totalEventRate env i * t₀))) (Ioi 0) volume := by
      simpa using (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hrate
        (fun _ : ℝ ↦ (1 : ℝ))).mp (integrable_const 1)
    have hmeas_fn : Measurable (fun t₀ : ℝ ↦
        (totalEventRate env i * Real.exp (-(totalEventRate env i * t₀))) *
          if t < t₀ then (if i = j then 1 else 0) else (totalEventRate env i)⁻¹ * g (t - t₀)) := by
      refine (measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id).neg)).mul ?_
      exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const (measurable_const.mul (hg_meas.comp (measurable_const.sub measurable_id)))
    refine hint_exp.mono' hmeas_fn.aestronglyMeasurable (Eventually.of_forall fun t₀ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hrate (Real.exp_pos _))]
    have hbound : |if t < t₀ then (if i = j then 1 else 0) else
        (totalEventRate env i)⁻¹ * g (t - t₀)| ≤ 1 := by
      split_ifs
      · norm_num
      · norm_num
      · rw [abs_mul, abs_of_pos (inv_pos.mpr hrate)]
        exact (mul_le_mul_of_nonneg_left (hg_bdd _) (inv_nonneg.mpr hrate.le)).trans
          (inv_mul_cancel₀ hrate.ne').le
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hbound (mul_pos hrate (Real.exp_pos _)).le
  simp_rw [smul_eq_mul]
  rw [(Ioc_union_Ioi_eq_Ioi ht).symm, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint_full.mono_set Ioc_subset_Ioi_self) (hint_full.mono_set (Ioi_subset_Ioi ht))]
  have hpart1 : (∫ t₀ in Ioc 0 t,
      (totalEventRate env i * Real.exp (-(totalEventRate env i * t₀))) *
        if t < t₀ then (if i = j then 1 else 0) else (totalEventRate env i)⁻¹ * g (t - t₀)) =
      ∫ u in (0 : ℝ)..t, Real.exp (-totalEventRate env i * u) * g (t - u) := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [ite_eq_right (not_lt.mpr hu.2)]
    have hcancel : totalEventRate env i * (totalEventRate env i)⁻¹ = 1 := mul_inv_cancel₀ hrate.ne'
    calc totalEventRate env i * Real.exp (-(totalEventRate env i * u)) *
          ((totalEventRate env i)⁻¹ * g (t - u))
        = (totalEventRate env i * (totalEventRate env i)⁻¹) *
            (Real.exp (-totalEventRate env i * u) * g (t - u)) := by ring_nf
      _ = Real.exp (-totalEventRate env i * u) * g (t - u) := by rw [hcancel, one_mul]
  have hpart2 : (∫ t₀ in Ioi t,
      (totalEventRate env i * Real.exp (-(totalEventRate env i * t₀))) *
        if t < t₀ then (if i = j then 1 else 0) else (totalEventRate env i)⁻¹ * g (t - t₀)) =
      (if i = j then 1 else 0) * Real.exp (-totalEventRate env i * t) := by
    have hcongr2 : EqOn (fun t₀ : ℝ ↦
        (totalEventRate env i * Real.exp (-(totalEventRate env i * t₀))) *
          if t < t₀ then (if i = j then 1 else 0) else (totalEventRate env i)⁻¹ * g (t - t₀))
        (fun t₀ : ℝ ↦ (if i = j then 1 else 0) *
          (totalEventRate env i * Real.exp (-(totalEventRate env i * t₀)))) (Ioi t) := by
      intro t₀ (ht₀ : t < t₀); dsimp only; rw [ite_eq_left ht₀]; ring
    have hexp_tail : (∫ a : ℝ in Ioi t,
        totalEventRate env i * Real.exp (-(totalEventRate env i * a))) =
        Real.exp (-totalEventRate env i * t) := by
      have h1 := (TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hrate
        (g := (Ioi t).indicator (fun _ ↦ (1 : ℝ)))).symm
      have h_ind : (fun x : ℝ ↦
          (totalEventRate env i * Real.exp (-(totalEventRate env i * x))) *
            (Ioi t).indicator (fun _ ↦ (1 : ℝ)) x) =
          (Ioi t).indicator (fun x ↦
            totalEventRate env i * Real.exp (-(totalEventRate env i * x))) := by
        ext x; by_cases hx : x ∈ Ioi t <;> simp [hx]
      simp only [smul_eq_mul] at h1
      rw [h_ind, setIntegral_indicator measurableSet_Ioi,
        inter_eq_self_of_subset_right (Ioi_subset_Ioi ht)] at h1
      rw [h1, integral_indicator_const (1 : ℝ) measurableSet_Ioi, smul_eq_mul, mul_one,
        TauCeti.Probability.measureReal_Ioi_expMeasure hrate t, ite_eq_left ht, neg_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr2, integral_const_mul, hexp_tail]
  rw [hpart1, hpart2, add_comm]

omit [MeasurableSpace E] in
private lemma hasDerivAt_exp_smul_apply (Q : Matrix E E ℝ) (a c : E) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Q) a c)
      ((NormedSpace.exp (t • Q) * Q) a c) t :=
  hasDerivAtFilter_iff_hasFDerivAtFilter.mp
    (hasFDerivAtFilter_pi'.mp (hasFDerivAtFilter_pi'.mp (Matrix.hasDerivAt_exp_smul Q t) a) c)

private lemma transProbSeq_eq_exp_smul [MeasurableSingletonClass E] (env : RegimeEnv E) (i j : E)
    {t : ℝ} (ht : 0 ≤ t) :
    transProbSeq env i j t = NormedSpace.exp (t • env.qMatrix) i j := by
  let g : E → E → ℝ → ℝ := fun a b r ↦
    (∑ k ∈ Finset.univ.erase a, env.qMatrix a k * transProbSeq env k b r) +
      env.alpha a * transProbSeq env a b r
  have hg_meas : ∀ a b, Measurable (g a b) := fun a b ↦
    (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_transProbSeq env k b)).add
      (measurable_const.mul (measurable_transProbSeq env a b))
  have hg_bdd : ∀ a b r, |g a b r| ≤ totalEventRate env a := fun a b r ↦ by
    dsimp only [g]
    have hnn : 0 ≤ (∑ k ∈ Finset.univ.erase a, env.qMatrix a k * transProbSeq env k b r) +
        env.alpha a * transProbSeq env a b r :=
      add_nonneg (Finset.sum_nonneg fun k hk ↦ mul_nonneg
        (env.isMarkovGenerator.offDiag (Finset.ne_of_mem_erase hk).symm)
        (transProbSeq_bounds env k b r).1)
        (mul_nonneg (env.alpha_pos a).le (transProbSeq_bounds env a b r).1)
    rw [abs_of_nonneg hnn, totalEventRate_eq_sum]
    refine add_le_add (Finset.sum_le_sum fun k hk ↦ ?_) ?_
    · have hq := env.isMarkovGenerator.offDiag (Finset.ne_of_mem_erase hk).symm
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (transProbSeq_bounds env k b r).2 hq
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (transProbSeq_bounds env a b r).2 (env.alpha_pos a).le
  let H : E → E → ℝ → ℝ := fun a b r ↦ Real.exp (totalEventRate env a * r) * g a b r
  have hH_int : ∀ a b x, IntervalIntegrable (H a b) volume 0 x := fun a b x ↦ by
    have hmeas : Measurable (H a b) :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul (hg_meas a b)
    refine IntervalIntegrable.mono_fun'
      (g := fun _ ↦ Real.exp (totalEventRate env a * max 0 x) * totalEventRate env a)
      intervalIntegrable_const hmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_uIoc fun r hr ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hle_max : r ≤ max 0 x := by
      rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hr) with h1 | h2
      · exact h1.2.trans (le_max_right 0 x)
      · exact h2.2.trans (le_max_left 0 x)
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle_max
      (totalEventRate_pos env a).le)) (hg_bdd a b r) (abs_nonneg _) (Real.exp_pos _).le
  have hp_repr : ∀ a b x, 0 ≤ x → transProbSeq env a b x =
      Real.exp (-totalEventRate env a * x) *
        ((if a = b then 1 else 0) + ∫ r in (0 : ℝ)..x, H a b r) := by
    intro a b x hx
    rw [transProbSeq_renewal_eq env a b hx]
    have hsub : (∫ u in (0 : ℝ)..x, Real.exp (-totalEventRate env a * u) * g a b (x - u)) =
        ∫ r in (0 : ℝ)..x, Real.exp (-totalEventRate env a * (x - r)) * g a b r := by
      simpa only [sub_zero, sub_self, sub_sub_cancel] using intervalIntegral.integral_comp_sub_left
        (fun r ↦ Real.exp (-totalEventRate env a * (x - r)) * g a b r) x (a := 0) (b := x)
    rw [hsub]
    have hfactor : (∫ r in (0 : ℝ)..x, Real.exp (-totalEventRate env a * (x - r)) * g a b r) =
        Real.exp (-totalEventRate env a * x) * ∫ r in (0 : ℝ)..x, H a b r := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      dsimp only [H]
      have hexp : Real.exp (-totalEventRate env a * (x - r)) =
          Real.exp (-totalEventRate env a * x) * Real.exp (totalEventRate env a * r) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [hfactor]; ring
  have hp_cont : ∀ a b, ContinuousOn (transProbSeq env a b) (Ici 0) := by
    intro a b
    have hprim : Continuous (fun x : ℝ ↦
        Real.exp (-totalEventRate env a * x) *
          ((if a = b then 1 else 0) + ∫ r in (0 : ℝ)..x, H a b r)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.add (intervalIntegral.continuous_primitive
          (fun u v ↦ (hH_int a b u).symm.trans (hH_int a b v)) 0))
    exact hprim.continuousOn.congr fun x hx ↦ hp_repr a b x hx
  have hH_cont : ∀ a b, ContinuousOn (H a b) (Ici 0) := fun a b ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((continuousOn_finsetSum _ fun k _ ↦ continuousOn_const.mul (hp_cont k b)).add
        (continuousOn_const.mul (hp_cont a b)))
  have hp_deriv : ∀ a b x, 0 < x → HasDerivAt (transProbSeq env a b)
      (∑ k : E, env.qMatrix a k * transProbSeq env k b x) x := by
    intro a b x hx
    have hH_at : ContinuousAt (H a b) x :=
      ((hH_cont a b).mono Ioi_subset_Ici_self).continuousAt (Ioi_mem_nhds hx)
    have hH_sm : StronglyMeasurableAtFilter (H a b) (𝓝 x) volume :=
      ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
        (fun y hy ↦ ((hH_cont a b).mono Ioi_subset_Ici_self).continuousAt (Ioi_mem_nhds hy)) x hx
    have hint_deriv : HasDerivAt (fun u : ℝ ↦ ∫ r in (0 : ℝ)..u, H a b r) (H a b x) x :=
      intervalIntegral.integral_hasDerivAt_right (hH_int a b x) hH_sm hH_at
    have hexp_deriv : HasDerivAt (fun u : ℝ ↦ Real.exp (-totalEventRate env a * u))
        (Real.exp (-totalEventRate env a * x) * (-totalEventRate env a)) x := by
      simpa using ((hasDerivAt_id x).const_mul (-totalEventRate env a)).exp
    have hprod := hexp_deriv.mul (hint_deriv.const_add (if a = b then (1 : ℝ) else 0))
    have hev : ((fun u : ℝ ↦ Real.exp (-totalEventRate env a * u)) *
        fun u : ℝ ↦ (if a = b then 1 else 0) + ∫ r in (0 : ℝ)..u, H a b r) =ᶠ[𝓝 x]
        transProbSeq env a b :=
      Filter.mem_of_superset (Ioi_mem_nhds hx) fun u hu ↦ (hp_repr a b u (le_of_lt hu)).symm
    have hderiv' := hprod.congr_of_eventuallyEq hev.symm
    have hval_eq : Real.exp (-totalEventRate env a * x) * (-totalEventRate env a) *
        ((if a = b then 1 else 0) + ∫ r in (0 : ℝ)..x, H a b r) +
        Real.exp (-totalEventRate env a * x) * H a b x =
        ∑ k : E, env.qMatrix a k * transProbSeq env k b x := by
      have hp_x := hp_repr a b x hx.le
      have hexp_cancel : Real.exp (-totalEventRate env a * x) *
          Real.exp (totalEventRate env a * x) = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      have hdiag : -totalEventRate env a + env.alpha a = env.qMatrix a a := by
        rw [totalEventRate_apply, env.isMarkovGenerator.departureRate_eq_neg_diag a]; ring
      have hsplit_sum : (∑ k : E, env.qMatrix a k * transProbSeq env k b x) =
          env.qMatrix a a * transProbSeq env a b x +
            ∑ k ∈ Finset.univ.erase a, env.qMatrix a k * transProbSeq env k b x := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      calc Real.exp (-totalEventRate env a * x) * (-totalEventRate env a) *
              ((if a = b then 1 else 0) + ∫ r in (0 : ℝ)..x, H a b r) +
              Real.exp (-totalEventRate env a * x) * H a b x
          = (-totalEventRate env a) * transProbSeq env a b x +
              (Real.exp (-totalEventRate env a * x) *
                Real.exp (totalEventRate env a * x)) * g a b x := by
              dsimp only [H]; rw [hp_x]; ring
        _ = (-totalEventRate env a + env.alpha a) * transProbSeq env a b x +
              ∑ k ∈ Finset.univ.erase a, env.qMatrix a k * transProbSeq env k b x := by
              rw [hexp_cancel, one_mul]; dsimp only [g]; ring
        _ = ∑ k : E, env.qMatrix a k * transProbSeq env k b x := by rw [hdiag, hsplit_sum]
    rwa [hval_eq] at hderiv'
  let Pmat : ℝ → Matrix E E ℝ := fun x ↦ Matrix.of fun a b ↦ transProbSeq env a b x
  let M : ℝ → Matrix E E ℝ := fun x ↦ NormedSpace.exp ((-x) • env.qMatrix) * Pmat x
  have hM_entry_cont : ∀ a b, ContinuousOn (fun x ↦ M x a b) (Ici 0) := by
    intro a b
    simp only [M, Matrix.mul_apply, Pmat, Matrix.of_apply]
    refine continuousOn_finsetSum _ fun c _ ↦ ?_
    exact ((continuous_apply_apply a c).comp
      ((Matrix.continuous_exp_smul env.qMatrix).comp continuous_neg)).continuousOn.mul
      (hp_cont c b)
  have hM_entry_deriv : ∀ a b, ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun u ↦ M u a b) 0 x := by
    intro a b x hx
    have hE_entry : ∀ c : E, HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • env.qMatrix) a c)
        ((NormedSpace.exp ((-x) • env.qMatrix) * (-env.qMatrix)) a c) x := by
      intro c
      have hc := (hasDerivAt_exp_smul_apply env.qMatrix a c (-x)).comp x (hasDerivAt_neg x)
      rw [Matrix.mul_neg, Matrix.neg_apply, ← mul_neg_one]
      exact hc
    have hsum_d := HasDerivAt.sum fun c (_ : c ∈ Finset.univ) ↦
      (hE_entry c).mul (hp_deriv c b x hx)
    have hzero : (∑ c : E,
        ((NormedSpace.exp ((-x) • env.qMatrix) * (-env.qMatrix)) a c * transProbSeq env c b x +
          NormedSpace.exp ((-x) • env.qMatrix) a c *
            ∑ k : E, env.qMatrix c k * transProbSeq env k b x)) = 0 := by
      simp only [Matrix.mul_apply, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_mul,
        Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
      have hswap : (∑ c : E, ∑ k : E,
          NormedSpace.exp ((-x) • env.qMatrix) a c * (env.qMatrix c k * transProbSeq env k b x)) =
          ∑ k : E, ∑ c : E,
            (NormedSpace.exp ((-x) • env.qMatrix) a c * env.qMatrix c k) *
              transProbSeq env k b x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        ring
      rw [hswap, neg_add_cancel]
    convert hsum_d using 1
    · ext u; simp only [M, Pmat, Matrix.mul_apply, Matrix.of_apply, Finset.sum_apply, Pi.mul_apply]
    · exact hzero.symm
  have hM_const : ∀ a b, ∀ x ∈ Ioi (0 : ℝ), M x a b = M 0 a b := by
    intro a b x hx
    have hdiff : DifferentiableOn ℝ (fun u ↦ M u a b) (Ioi 0) :=
      fun y hy ↦ (hM_entry_deriv a b y hy).differentiableAt.differentiableWithinAt
    have heq_on : (Ioi (0 : ℝ)).EqOn (deriv (fun u ↦ M u a b)) 0 :=
      fun y hy ↦ (hM_entry_deriv a b y hy).deriv
    have hlim_rhs : Tendsto (fun _ : ℝ ↦ M x a b) (𝓝[>] 0) (𝓝 (M x a b)) := tendsto_const_nhds
    have hlim_lhs : Tendsto (fun u ↦ M u a b) (𝓝[>] 0) (𝓝 (M 0 a b)) :=
      (hM_entry_cont a b 0 Set.self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hev : (fun _ : ℝ ↦ M x a b) =ᶠ[𝓝[>] 0] fun u ↦ M u a b :=
      Filter.mem_of_superset self_mem_nhdsWithin fun y hy ↦
        isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hdiff heq_on hx hy
    exact tendsto_nhds_unique hlim_rhs (hlim_lhs.congr' hev.symm)
  have hM0 : M 0 = 1 := by
    have hP0 : Pmat 0 = 1 := by
      ext a b; simp only [Pmat, Matrix.of_apply, transProbSeq_zero, Matrix.one_apply]
    simp [M, hP0]
  have hMt : M t = 1 := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact hM0
    · ext a b; rw [hM_const a b t ht_pos, hM0]
  have hPt : Pmat t = NormedSpace.exp (t • env.qMatrix) := by
    calc Pmat t = 1 * Pmat t := (Matrix.one_mul _).symm
      _ = (NormedSpace.exp (t • env.qMatrix) * NormedSpace.exp ((-t) • env.qMatrix)) * Pmat t := by
          rw [← Matrix.exp_add_smul env.qMatrix t (-t), add_neg_cancel, zero_smul,
            NormedSpace.exp_zero]
      _ = NormedSpace.exp (t • env.qMatrix) * M t := by dsimp [M]; rw [Matrix.mul_assoc]
      _ = NormedSpace.exp (t • env.qMatrix) := by rw [hMt, Matrix.mul_one]
  exact congrFun (congrFun hPt i) j

end SequenceRegime

/-! ### 2. CTMC Law for `theta`, Jump Point Measure Compensator, and Inter-Event SDE -/

namespace RandomEnvModel

variable {E Ω : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [MeasurableSpace Ω]

private lemma map_stepSeq_eq (m : RandomEnvModel E Ω) :
    m.P.map (stepSeq m) = stepSeqMeasure m.env := by
  have : IsProbabilityMeasure m.P := m.isProb
  have hm_raw : Measurable (fun ω k ↦ (fun j ↦ m.stepWait k j ω, fun j ↦ m.stepMark k j ω)) :=
    measurable_pi_iff.mpr fun k ↦ (measurable_pi_iff.mpr fun j ↦ m.measurable_stepWait k j).prodMk
      (measurable_pi_iff.mpr fun j ↦ m.measurable_stepMark k j)
  have heq : stepSeq m = fun ω k ↦ (fun j ↦ m.stepWait k j ω, fun j ↦ m.stepMark k j ω) :=
    funext (stepSeq_def m)
  rw [heq, stepSeqMeasure_def]
  exact (m.iIndepFun_step.hasLaw_infinitePi m.hasLaw_step hm_raw.aemeasurable).map_eq

/-- Borel measurability of the regime process `m.theta i t` at any time `t : ℝ≥0`. -/
theorem measurable_theta (m : RandomEnvModel E Ω) (i : E) (t : ℝ≥0) :
    Measurable (m.theta i t) := by
  have heq : m.theta i t = fun ω ↦ thetaSeq m.env i (t : ℝ).toNNReal (stepSeq m ω) := by
    ext ω
    rw [Real.toNNReal_coe, thetaSeq, thetaPath_congr_w m.env i zeroPath (m.W · ω),
      theta_def, stepSeq_def, waitsOf_def, marksOf_def]
  rw [heq]
  exact ((measurable_thetaSeq_uncurry m.env i).comp (measurable_const.prodMk measurable_id)).comp
    (measurable_stepSeq m)

/-- Continuous-time Markov transition law `P(θ_t = j | θ_0 = i) = exp(t Λ)_{ij}`. -/
theorem probReal_theta_eq_exp (m : RandomEnvModel E Ω) (i j : E) (t : ℝ≥0) :
    m.P.real {ω | m.theta i t ω = j} =
      NormedSpace.exp ((t : ℝ) • m.env.qMatrix) i j := by
  have : IsProbabilityMeasure m.P := m.isProb
  have : IsProbabilityMeasure (stepSeqMeasure m.env) := isProbabilityMeasure_stepSeqMeasure m.env
  have hpre : {ω | m.theta i t ω = j} =
      (stepSeq m) ⁻¹' {s : SeqSpace E | thetaSeq m.env i (t : ℝ).toNNReal s = j} := by
    ext ω; simp only [mem_ofPred_eq, mem_preimage, Real.toNNReal_coe]
    rw [thetaSeq, thetaPath_congr_w m.env i zeroPath (m.W · ω),
      theta_def, stepSeq_def, waitsOf_def, marksOf_def]
  have hmeas_set : MeasurableSet {s : SeqSpace E | thetaSeq m.env i (t : ℝ).toNNReal s = j} :=
    ((measurable_thetaSeq_uncurry m.env i).comp (measurable_const.prodMk measurable_id))
      (measurableSet_singleton j)
  rw [hpre, measureReal_def, ← Measure.map_apply (measurable_stepSeq m) hmeas_set,
    map_stepSeq_eq m, ← measureReal_def]
  exact transProbSeq_eq_exp_smul m.env i j t.coe_nonneg

/-- Generator derivative `(P(θ_t = j | θ_0 = i) - δ_{ij}) / t → Λ_{ij}` as `t → 0⁺`. -/
theorem tendsto_probReal_theta_sub_div (m : RandomEnvModel E Ω) (i j : E) :
    Tendsto (fun t : ℝ ↦
      (m.P.real {ω | m.theta i t.toNNReal ω = j} - if i = j then 1 else 0) / t)
      (𝓝[>] 0) (𝓝 (m.env.qMatrix i j)) := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • m.env.qMatrix) i j)
      (m.env.qMatrix i j) 0 := by
    simpa using hasDerivAt_exp_smul_apply m.env.qMatrix i j 0
  have hslope : Tendsto (fun t : ℝ ↦
      (NormedSpace.exp (t • m.env.qMatrix) i j - if i = j then 1 else 0) / t)
      (𝓝[>] 0) (𝓝 (m.env.qMatrix i j)) := by
    have h0 := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ hx.ne')
    refine h0.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun t _ ↦ ?_)
    simp [slope_def_field, Matrix.one_apply]
  refine hslope.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
  dsimp only [Set.mem_ofPred_eq]
  rw [m.probReal_theta_eq_exp i j t.toNNReal, Real.coe_toNNReal t ht.le]


end RandomEnvModel

end Papers.arxiv_2608_06565
