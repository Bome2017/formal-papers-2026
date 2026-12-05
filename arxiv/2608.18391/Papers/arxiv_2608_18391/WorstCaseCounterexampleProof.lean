module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Xie, Martina Cardone, "Quickest
   Change Detection in Parametric Models With 1-Bit Measurements", arXiv:2608.18391 (v1),
   https://arxiv.org/abs/2608.18391. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18391.WorstCasePrefixBound

import Papers.arxiv_2608_18391.AQuTeBounds
import all Papers.arxiv_2608_18391.WorstCaseMarkov
import all Papers.arxiv_2608_18391.WorstCaseBridge
import all Papers.arxiv_2608_18391.WorstCaseCounterexample
import all Papers.arxiv_2608_18391.Method
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Process.Stopping
import TauCeti.Probability.Independence.InfinitePi

/-!
# Literal Counterexample to Lemma `lem:worst-case` (`ITW_Final_Final.tex:514-522`)

This module completes the literal counterexample to Lemma `lem:worst-case`
(`ITW_Final_Final.tex:514-522`) from Liyan Xie and Martina Cardone,
*Quickest Change Detection in Parametric Models With 1-Bit Measurements* (`arXiv:2608.18391v1`).

## Main declarations

- `Papers.arxiv_2608_18391.cex_condDelay_one_gt`: conditional delay lower bound `> 191/20` at
  change-point `κ = 1` under `init1`.
- `Papers.arxiv_2608_18391.worst_case_literal_counterexample`: strict violation of the literal
  deterministic-prefix upper bound (`≤ 19/2 < 191/20 < condDelay ... 1`) together with explicit
  verification of all standing setup hypotheses.

## Source correspondence

From `ITW_Final_Final.tex` (`arXiv:2608.18391v1`):

- Section `sec:MainResult`, Lemma `lem:worst-case` (`ITW_Final_Final.tex:514-522`): disproved
  literally by `worst_case_literal_counterexample`; see `Papers/arxiv_2608_18391/README.md`
  (`## Formalization Notes`) and `Papers/arxiv_2608_18391/AQuTeBounds.lean`
  (`aqute_condDelay_le_sup_init`, `aqute_wadd_le_sup_init`) for the sharp repaired bound over
  general causal policies.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_18391

private lemma init1ValLB_bounds :
    0 < init1ValLB.2 ∧ (191 / 20 : ℝ) < qReal init1ValLB := by
  have hrem_pos : ∀ b₁ : Bool, 0 < (init1Rem2LB b₁).2 := fun b₁ ↦ by
    have hbr : ∀ b₂ : Bool, 0 < (if qLt (lrN (mleTable 1 true 1 b₁) b₂) (5, 2) then
        qMul (pbN b₂ 3 (bitQN (tauStarQ (mleTable 1 true 1 b₁))))
          (match findState? (tauStarQ (mleTable 1 true 1 b₁)) b₂
              (mleTable 1 b₁ (tauStarQ (mleTable 1 true 1 b₁)) b₂)
              (qMax (lrN (mleTable 1 true 1 b₁) b₂) (1, 1)) with
            | some s₃ => rLb s₃ | none => (0, 1))
        else (0, 1)).2 := fun b₂ ↦ by
      split_ifs
      · have hvt := bitQN_valid (tauStarQ (mleTable 1 true 1 b₁))
        refine Nat.mul_pos (pbN_valid b₂ hvt.1 hvt.2).2.2 ?_
        cases findState? (tauStarQ (mleTable 1 true 1 b₁)) b₂
            (mleTable 1 b₁ (tauStarQ (mleTable 1 true 1 b₁)) b₂)
            (qMax (lrN (mleTable 1 true 1 b₁) b₂) (1, 1)) with
        | none => decide
        | some s₃ => exact rLb_den_pos s₃
      · decide
    rw [init1Rem2LB_def]
    exact Nat.mul_pos (by decide) (Nat.mul_pos (hbr true) (hbr false))
  have hv1 := bitQN_valid 1
  have hpT := pbN_valid true (k := 3) hv1.1 hv1.2
  have hpF := pbN_valid false (k := 3) hv1.1 hv1.2
  have hd : 0 < init1ValLB.2 := by
    rw [init1ValLB_def]
    exact Nat.mul_pos (by decide)
      (Nat.mul_pos (Nat.mul_pos hpT.2.2 (hrem_pos true)) (Nat.mul_pos hpF.2.2 (hrem_pos false)))
  have hge := (qLe_iff (by decide) hd).mp init1ValLB_ge
  have hlt : (191 / 20 : ℝ) < qReal (1912, 200) := by norm_num [qReal_def]
  exact ⟨hd, hlt.trans_le hge⟩

private lemma withTop_cases {x : WithTop ℕ} :
    x = ⊤ ∨ ∃ t : ℕ, x = ((t : ℕ) : WithTop ℕ) := by
  cases x with
  | top => exact Or.inl rfl
  | coe t => exact Or.inr ⟨t, rfl⟩

private lemma cex_sub_one_eq (T : (ℕ → ℝ) → WithTop ℕ)
    (hgt2 : ∀ ω, ((2 : ℕ) : WithTop ℕ) < T ω) (ω : ℕ → ℝ) :
    ENat.toENNReal (let t : ℕ∞ := T ω; t - (1 : ℕ∞)) =
      1 + ∑' n : ℕ, {ω' | ((2 + n : ℕ) : WithTop ℕ) < T ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
  rcases withTop_cases (x := T ω) with hTw | ⟨t, hTw⟩
  · have hsub : (let s : ℕ∞ := T ω; s - (1 : ℕ∞)) = ⊤ := by
      dsimp only; rw [hTw]; rfl
    rw [hsub, ENat.toENNReal_top]
    have hmem : ∀ n : ℕ, ω ∈ {ω' | ((2 + n : ℕ) : WithTop ℕ) < T ω'} := fun n ↦ by
      change ((2 + n : ℕ) : WithTop ℕ) < T ω; rw [hTw]; exact WithTop.coe_lt_top _
    rw [tsum_congr fun n ↦ Set.indicator_of_mem (hmem n) _,
      ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero, add_top]
  · have ht_gt2 : 2 < t := Nat.cast_lt.mp (hTw ▸ hgt2 ω)
    have hlhs : ENat.toENNReal (let s : ℕ∞ := T ω; s - (1 : ℕ∞)) = ((t - 1 : ℕ) : ℝ≥0∞) := by
      dsimp only; rw [hTw]; norm_cast
    rw [hlhs, tsum_eq_sum (s := Finset.range (t - 2)) fun n hn ↦ by
      simp only [Set.indicator_apply_eq_zero, Set.mem_ofPred_eq, hTw]
      intro hlt; exact absurd (Nat.cast_lt.mp hlt) (by rw [Finset.mem_range] at hn; omega)]
    have hsum1 : ∑ n ∈ Finset.range (t - 2),
        {ω' | ((2 + n : ℕ) : WithTop ℕ) < T ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω =
        ((t - 2 : ℕ) : ℝ≥0∞) := by
      calc ∑ n ∈ Finset.range (t - 2),
            {ω' | ((2 + n : ℕ) : WithTop ℕ) < T ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
          = ∑ _ ∈ Finset.range (t - 2), (1 : ℝ≥0∞) := Finset.sum_congr rfl fun n hn ↦ by
              rw [Set.indicator_of_mem]; change ((2 + n : ℕ) : WithTop ℕ) < T ω
              rw [hTw]; exact Nat.cast_lt.mpr (by rw [Finset.mem_range] at hn; omega)
        _ = ((t - 2 : ℕ) : ℝ≥0∞) := by simp
    rw [hsum1]
    norm_cast
    omega

private lemma cex_rem_formula (T : (ℕ → ℝ) → WithTop ℕ) (ω : ℕ → ℝ) :
    ∑' n : ℕ, {ω' | ((2 + n : ℕ) : WithTop ℕ) < T ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω =
      {ω' | ((2 : ℕ) : WithTop ℕ) < T ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω +
        ∑' n : ℕ, {ω' | ((3 + n : ℕ) : WithTop ℕ) < T ω'}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) ω := by
  let f : ℕ → ℝ≥0∞ := fun n ↦
    {ω' | ((2 + n : ℕ) : WithTop ℕ) < T ω'}.indicator (fun _ ↦ 1) ω
  have h0 : {ω' | ((2 : ℕ) : WithTop ℕ) < T ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = f 0 := rfl
  have hsucc : (fun n : ℕ ↦
      {ω' | ((3 + n : ℕ) : WithTop ℕ) < T ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) =
      fun n ↦ f (n + 1) := by
    ext n; dsimp only [f]
    rw [show 2 + (n + 1) = 3 + n by omega]
  rw [h0, hsucc]
  change ∑' n, f n = f 0 + ∑' n, f (n + 1)
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  refine le_antisymm (iSup_le fun N ↦ ?_) (iSup_le fun N ↦ ?_)
  · cases N with
    | zero => simp
    | succ N =>
      rw [Finset.sum_range_succ']
      exact (add_comm _ _).le.trans (le_iSup (fun M ↦ f 0 + ∑ i ∈ Finset.range M, f (i + 1)) N)
  · rw [add_comm, ← Finset.sum_range_succ']
    exact le_iSup (fun M ↦ ∑ i ∈ Finset.range M, f i) (N + 1)

private noncomputable def cexPi : QuantizationPolicy 0 1 :=
  aqutePolicy cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init1

private noncomputable def cexT : (ℕ → ℝ) → WithTop ℕ :=
  aquteStop cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init1 (Real.log (5 / 2))

private noncomputable def cexP1 : Measure (ℕ → ℝ) :=
  changeMeasure cexFamily 0 3 1

private instance : IsProbabilityMeasure cexP1 :=
  isProbabilityMeasure_changeMeasure cexFamily 0 3 1

private noncomputable def cexA : Set (ℕ → ℝ) :=
  {ω | bitSeq cexPi 0 ω = 1}

private noncomputable def cexA1 (b₁ : Bool) : Set (ℕ → ℝ) :=
  cexA ∩ {ω | bitSeq cexPi 1 ω = boolToBit b₁}

private noncomputable def cexA2 (b₁ b₂ : Bool) : Set (ℕ → ℝ) :=
  cexA1 b₁ ∩ {ω | bitSeq cexPi 2 ω = boolToBit b₂}

private def cexBr (b₁ b₂ : Bool) : QN :=
  let k₂ := mleTable 1 true 1 b₁
  let t₂ := tauStarQ k₂
  if qLt (lrN k₂ b₂) (5, 2) then
    qMul (pbN b₂ 3 (bitQN t₂))
      (match findState? t₂ b₂ (mleTable 1 b₁ t₂ b₂) (qMax (lrN k₂ b₂) (1, 1)) with
        | some s₃ => rLb s₃ | none => (0, 1))
  else (0, 1)

private lemma cexBr_den_pos (b₁ b₂ : Bool) : 0 < (cexBr b₁ b₂).2 := by
  dsimp only [cexBr]
  split_ifs
  · have hvt := bitQN_valid (tauStarQ (mleTable 1 true 1 b₁))
    refine Nat.mul_pos (pbN_valid b₂ hvt.1 hvt.2).2.2 ?_
    cases findState? (tauStarQ (mleTable 1 true 1 b₁)) b₂
        (mleTable 1 b₁ (tauStarQ (mleTable 1 true 1 b₁)) b₂)
        (qMax (lrN (mleTable 1 true 1 b₁) b₂) (1, 1)) with
    | none => decide
    | some s₃ => exact rLb_den_pos s₃
  · decide

private lemma qReal_init1Rem2LB (b₁ : Bool) :
    qReal (init1Rem2LB b₁) = 1 + qReal (cexBr b₁ true) + qReal (cexBr b₁ false) := by
  have him : init1Rem2LB b₁ = qAdd (1, 1) (qAdd (cexBr b₁ true) (cexBr b₁ false)) := by
    rw [init1Rem2LB_def]; rfl
  have hden : (qAdd (cexBr b₁ true) (cexBr b₁ false)).2 ≠ 0 :=
    (Nat.mul_pos (cexBr_den_pos b₁ true) (cexBr_den_pos b₁ false)).ne'
  rw [him, @qReal_add (1, 1) (qAdd (cexBr b₁ true) (cexBr b₁ false)) (by decide) hden,
    @qReal_add (cexBr b₁ true) (cexBr b₁ false)
      (cexBr_den_pos b₁ true).ne' (cexBr_den_pos b₁ false).ne']
  simp [qReal_def]; ring

private lemma cexA_meas : MeasurableSet[bitFiltration cexPi 1] cexA := by
  let _ : MeasurableSpace (ℕ → ℝ) := bitFiltration cexPi 1
  exact (measurable_bitSeq_succ cexPi 0) (measurableSet_singleton _)

private lemma cexA_amb : MeasurableSet cexA :=
  (bitFiltration cexPi).le 1 cexA cexA_meas

private lemma cexA1_meas (b₁ : Bool) : MeasurableSet[bitFiltration cexPi 2] (cexA1 b₁) := by
  let _ : MeasurableSpace (ℕ → ℝ) := bitFiltration cexPi 2
  exact (((bitFiltration cexPi).mono (by norm_num : 1 ≤ 2)) cexA cexA_meas).inter
    ((measurable_bitSeq_succ cexPi 1) (measurableSet_singleton _))

private lemma cexA1_amb (b₁ : Bool) : MeasurableSet (cexA1 b₁) :=
  (bitFiltration cexPi).le 2 _ (cexA1_meas b₁)

private lemma cexA2_meas (b₁ b₂ : Bool) : MeasurableSet[bitFiltration cexPi 3] (cexA2 b₁ b₂) := by
  let _ : MeasurableSpace (ℕ → ℝ) := bitFiltration cexPi 3
  exact (((bitFiltration cexPi).mono (by norm_num : 2 ≤ 3)) (cexA1 b₁) (cexA1_meas b₁)).inter
    ((measurable_bitSeq_succ cexPi 2) (measurableSet_singleton _))

private lemma cexA2_amb (b₁ b₂ : Bool) : MeasurableSet (cexA2 b₁ b₂) :=
  (bitFiltration cexPi).le 3 _ (cexA2_meas b₁ b₂)

private lemma cex_step0 (ω : ℕ → ℝ) : threshSeq cexPi 0 ω = 1 := by
  rw [cexPi, aqutePolicy_threshSeq_of_lt cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init1
    (by norm_num : 0 < 2) ω]
  erw [init1_def, constPrefixPolicy_step]; simp

private lemma cex_step1 (ω : ℕ → ℝ) : threshSeq cexPi 1 ω = 1 := by
  rw [cexPi, aqutePolicy_threshSeq_of_lt cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init1
    (by norm_num : 1 < 2) ω]
  erw [init1_def, constPrefixPolicy_step]; simp

private lemma cexT_meas (t : ℕ) : MeasurableSet {ω | (t : WithTop ℕ) < cexT ω} := by
  rw [show {ω | (t : WithTop ℕ) < cexT ω} = {ω | cexT ω ≤ (t : WithTop ℕ)}ᶜ by ext ω; simp]
  exact ((bitFiltration cexPi).le t _
    (isStoppingTime_aquteStop cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init1
      (Real.log (5 / 2)) t)).compl

private lemma cexA_prob : cexP1.real cexA = 18 / 25 := by
  let φ : ℝ → ℤ → ℝ := fun _ z ↦ if z = 1 then 1 else 0
  have hint_φ : Integrable (fun ω ↦ φ (threshSeq cexPi 0 ω) (bitSeq cexPi 0 ω)) cexP1 :=
    Integrable.of_bound (Measurable.ite ((measurable_bitSeq cexPi 0) (measurableSet_singleton 1))
      measurable_const measurable_const).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by dsimp [φ]; split_ifs <;> norm_num)
  have hce := condExp_bitSeq_fn_infinitePi
    (fun n : ℕ ↦ if n < 1 then cexFamily 0 else cexFamily 3) cexPi 0 φ
    measurable_const measurable_const (by simpa [cexP1, changeMeasure_def] using hint_φ)
    (Integrable.of_bound (((monotone_cdf (cexFamily 0)).measurable.comp
        (measurable_threshSeq cexPi 0)).mul measurable_const |>.add
      ((measurable_const.sub ((monotone_cdf (cexFamily 0)).measurable.comp
        (measurable_threshSeq cexPi 0))).mul measurable_const)).aestronglyMeasurable 2
      (Eventually.of_forall fun ω ↦ by
        have h0 := cdf_nonneg (cexFamily 0) (threshSeq cexPi 0 ω)
        have h1 := cdf_le_one (cexFamily 0) (threshSeq cexPi 0 ω)
        rw [Real.norm_eq_abs, abs_le]; simp [φ]; constructor <;> linarith))
  have hL : ∫ ω, φ (threshSeq cexPi 0 ω) (bitSeq cexPi 0 ω) ∂cexP1 = cexP1.real cexA := by
    have hind : (fun ω ↦ φ (threshSeq cexPi 0 ω) (bitSeq cexPi 0 ω)) =
        cexA.indicator (fun _ ↦ 1) := by
      ext ω; simp [φ, cexA, Set.indicator_apply]
    rw [hind, integral_indicator cexA_amb, setIntegral_const, smul_eq_mul, mul_one]
  have hR : ∫ ω, φ (threshSeq cexPi 0 ω) (bitSeq cexPi 0 ω) ∂cexP1 = 18 / 25 := by
    have heq_pi : cexP1 =
        Measure.infinitePi (fun n : ℕ ↦ if n < 1 then cexFamily 0 else cexFamily 3) :=
      changeMeasure_def cexFamily 0 3 1
    rw [heq_pi, ← integral_condExp ((bitFiltration cexPi).le 0), integral_congr_ae hce]
    have hconst : (fun ω ↦ cdf (if (0 : ℕ) < 1 then cexFamily 0 else cexFamily 3)
          (threshSeq cexPi 0 ω) * φ (threshSeq cexPi 0 ω) 1 +
        (1 - cdf (if (0 : ℕ) < 1 then cexFamily 0 else cexFamily 3)
          (threshSeq cexPi 0 ω)) * φ (threshSeq cexPi 0 ω) (-1)) = fun _ ↦ 18 / 25 := by
      ext ω
      simp [φ, cex_step0 ω, cdf_cexFamily_of_mem (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1),
        cexB0_def]
    rw [hconst, ← heq_pi, integral_const, probReal_univ, one_smul]
  exact hL.symm.trans hR

private lemma cexA1_prob (b₁ : Bool) :
    cexP1.real (cexA1 b₁) = cexP1.real cexA * qReal (pbN b₁ 3 (1, 1)) := by
  have h1 := measureReal_inter_bitSeq_eq cexFamily cexPi (θ₀ := 0) (θ₁ := 3) (κ := 1) (m := 1)
    le_rfl cexA_meas (fun ω _ ↦ cex_step1 ω) b₁
  have hvt : ((1, 1) : QN).1 ≤ ((1, 1) : QN).2 ∧ (0 : ℕ) < ((1, 1) : QN).2 := by decide
  have h2 := qReal_pbN b₁ (k := 3) hvt.1 hvt.2
  rw [show qReal (1, 1) = 1 by norm_num [qReal_def], show ((3 : Fin 4).1 : ℝ) = 3 by norm_num] at h2
  simpa [cexA1, cexP1, h2, mul_comm] using h1

private lemma cexA1_hest2 (b₁ : Bool) {ω : ℕ → ℝ} (hω : ω ∈ cexA1 b₁) :
    aquteEst cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init1 2 ω =
      fin3Theta (mleTable 1 true 1 b₁) := by
  rcases hω with ⟨hωA, hω₁⟩
  rw [aquteEst_eq]
  have hτw : (fun i : Fin 2 ↦ threshSeq cexPi (2 - 2 + i.1) ω) =
      fun i : Fin 2 ↦ if i = 0 then ((1 : Fin 2).1 : ℝ) else ((1 : Fin 2).1 : ℝ) := by
    ext i; fin_cases i <;> [simpa using cex_step0 ω; simpa using cex_step1 ω]
  have hbw : (fun i : Fin 2 ↦ bitSeq cexPi (2 - 2 + i.1) ω) =
      fun i : Fin 2 ↦ if i = 0 then boolToBit true else boolToBit b₁ := by
    ext i; fin_cases i
    · change bitSeq cexPi 0 ω = 1 at hωA
      simp [boolToBit_def, hωA]
    · exact hω₁
  change aquteMLE cexFamily {1, 2, 3} 2
      (fun i : Fin 2 ↦ threshSeq cexPi (2 - 2 + i.1) ω)
      (fun i : Fin 2 ↦ bitSeq cexPi (2 - 2 + i.1) ω) = _
  rw [hτw, hbw]
  exact cex_mle_bit_table 1 true 1 b₁

private lemma cexA1_hthresh2 (b₁ : Bool) {ω : ℕ → ℝ} (hω : ω ∈ cexA1 b₁) :
    threshSeq cexPi 2 ω = ((tauStarQ (mleTable 1 true 1 b₁)).1 : ℝ) := by
  rw [cexPi, aqutePolicy_threshSeq_of_ge cexFamily ({1, 2, 3} : Set ℝ) 0 (by norm_num) (by norm_num)
    init1 le_rfl ω, cexA1_hest2 b₁ hω, aquteOptThresh_cexFamily_fin3]

private lemma cexA2_prob (b₁ b₂ : Bool) :
    cexP1.real (cexA2 b₁ b₂) =
      cexP1.real (cexA1 b₁) * qReal (pbN b₂ 3 (bitQN (tauStarQ (mleTable 1 true 1 b₁)))) := by
  have h1 := measureReal_inter_bitSeq_eq cexFamily cexPi (θ₀ := 0) (θ₁ := 3) (κ := 1) (m := 2)
    (by norm_num) (cexA1_meas b₁) (fun ω hω ↦ cexA1_hthresh2 b₁ hω) b₂
  have hvt := bitQN_valid (tauStarQ (mleTable 1 true 1 b₁))
  have h2 := qReal_pbN b₂ (k := 3) hvt.1 hvt.2
  rw [qReal_bitQN] at h2
  norm_num at h2
  simpa [cexA2, cexP1, h2, mul_comm] using h1

private lemma cexA2_bound (b₁ b₂ : Bool) :
    ENNReal.ofReal (cexP1.real (cexA1 b₁) * qReal (cexBr b₁ b₂)) ≤
      ∫⁻ ω in cexA2 b₁ b₂,
        ∑' n : ℕ, {ω' | ((3 + n : ℕ) : WithTop ℕ) < cexT ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
          ∂cexP1 := by
  let k₂ := mleTable 1 true 1 b₁
  let t₂ := tauStarQ k₂
  have hbr_rw : cexBr b₁ b₂ =
      if qLt (lrN k₂ b₂) (5, 2) then
        qMul (pbN b₂ 3 (bitQN t₂))
          (match findState? t₂ b₂ (mleTable 1 b₁ t₂ b₂) (qMax (lrN k₂ b₂) (1, 1)) with
            | some s₃ => rLb s₃ | none => (0, 1))
      else (0, 1) := rfl
  rw [hbr_rw]
  by_cases hlt : qLt (lrN k₂ b₂) (5, 2) = true
  · simp only [hlt, ↓reduceIte]
    have hsound := (List.all_eq_true.mp ((List.all_eq_true.mp init1_states_exist) b₁
      (by cases b₁ <;> simp))) b₂ (by cases b₂ <;> simp)
    dsimp only at hsound
    change (if qLt (lrN k₂ b₂) (5, 2) then _ else true) = true at hsound
    simp only [hlt, ↓reduceIte] at hsound
    cases hfnd : findState? t₂ b₂ (mleTable 1 b₁ t₂ b₂) (qMax (lrN k₂ b₂) (1, 1)) with
    | none => rw [hfnd] at hsound; simp at hsound
    | some s₃ =>
      rw [hfnd] at hsound
      simp only [Bool.and_eq_true, beq_iff_eq] at hsound
      rcases hsound with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have hlr_den : 0 < (lrN k₂ b₂).2 := (lrN_valid k₂ b₂).2
      have hlr_pos : 0 < qReal (lrN k₂ b₂) :=
        div_pos (Nat.cast_pos.mpr (lrN_valid k₂ b₂).1) (Nat.cast_pos.mpr hlr_den)
      have hltR : qReal (lrN k₂ b₂) < 5 / 2 := by
        simpa [qReal_def] using (qLt_iff hlr_den (by norm_num)).mp hlt
      have hA₂_in : ∀ ω ∈ cexA2 b₁ b₂, inState init1 3 s₃ ω := fun ω ⟨hω₁, hωb₂⟩ ↦ by
        have hlr3 : aquteLLR cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init1 2 ω =
            Real.log (qReal (lrN k₂ b₂)) := by
          rw [aquteLLR_eq]; exact by
            have he2 := cexA1_hest2 b₁ hω₁; have ht2 := cexA1_hthresh2 b₁ hω₁
            change bitSeq cexPi 2 ω = boolToBit b₂ at hωb₂
            rw [show aqutePolicy cexFamily {1, 2, 3} 0 2 _ init1 = cexPi from rfl] at *
            rw [hωb₂, he2, ht2, qReal_lrN]
        have hstat3 : aquteStat cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init1 3 ω =
            Real.log (qReal (lrN k₂ b₂)) := by
          rw [aquteStat_succ_of_ge cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init1
            le_rfl ω, aquteStat_of_le cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init1
            le_rfl ω, max_self, zero_add, hlr3]
        have hT3 := aquteStop_step_lt init1 (Real.log (5 / 2)) le_rfl
          (aquteStop_gt_two init1 _ ω)
          (by rw [hstat3]; exact (Real.log_lt_log_iff hlr_pos (by norm_num)).mpr hltR)
        rw [inState_def]
        refine ⟨le_rfl, hT3, ?_, ?_, ?_, ?_⟩
        · change threshSeq cexPi 2 ω = _; rw [cexA1_hthresh2 b₁ hω₁, h1]
        · change bitSeq cexPi 2 ω = _; rw [hωb₂, h2]
        · rw [aquteEst_eq]
          have hτw : (fun i : Fin 2 ↦ threshSeq cexPi (3 - 2 + i.1) ω) =
              fun i : Fin 2 ↦ if i = 0 then ((1 : Fin 2).1 : ℝ) else (t₂.1 : ℝ) := by
            ext i; fin_cases i
            · simpa using cex_step1 ω
            · exact cexA1_hthresh2 b₁ hω₁
          have hbw : (fun i : Fin 2 ↦ bitSeq cexPi (3 - 2 + i.1) ω) =
              fun i : Fin 2 ↦ if i = 0 then boolToBit b₁ else boolToBit b₂ := by
            ext i; fin_cases i <;> [exact hω₁.2; exact hωb₂]
          change aquteMLE cexFamily {1, 2, 3} 2
              (fun i : Fin 2 ↦ threshSeq cexPi (3 - 2 + i.1) ω)
              (fun i : Fin 2 ↦ bitSeq cexPi (3 - 2 + i.1) ω) = fin3Theta (stateSpec s₃).2.2.1
          rw [hτw, hbw, cex_mle_bit_table 1 b₁ t₂ b₂, h3]
        · have hs₃_pos := stateSpec_es_pos s₃
          have heq_R := (qEq_iff hs₃_pos.1
            (by rw [qMax_def]; split_ifs <;> [decide; exact hlr_den])).mp h4
          rw [qReal_max hlr_den (by decide)] at heq_R
          rw [Real.exp_monotone.map_max, hstat3, Real.exp_log hlr_pos, Real.exp_zero]
          simpa [qReal_def] using heq_R.symm
      have hlint_eq : ∫⁻ ω in cexA2 b₁ b₂,
          ∑' n : ℕ, {ω' | ((3 + n : ℕ) : WithTop ℕ) < cexT ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
            ∂cexP1 =
          ⨆ N : ℕ, ENNReal.ofReal (∫ ω in cexA2 b₁ b₂, remTail init1 3 N ω ∂cexP1) := by
        rw [lintegral_tsum fun n ↦
          ((measurable_const.indicator (cexT_meas (3 + n))).aemeasurable).restrict]
        simp_rw [lintegral_indicator (cexT_meas _), setLIntegral_const, one_mul,
          Measure.restrict_apply (cexT_meas _), Set.inter_comm _ (cexA2 b₁ b₂)]
        rw [ENNReal.tsum_eq_iSup_nat]
        refine iSup_congr fun N ↦ ?_
        have hrem_eq : ∀ ω, remTail init1 3 N ω =
            ∑ n ∈ Finset.range N,
              if ((3 + n : ℕ) : WithTop ℕ) < cexT ω then (1 : ℝ) else 0 :=
          fun ω ↦ remTail_def init1 3 N ω
        simp_rw [hrem_eq]
        rw [integral_finsetSum _ fun n _ ↦
          (Integrable.of_bound (Measurable.ite (cexT_meas (3 + n)) measurable_const
            measurable_const).aestronglyMeasurable 1
            (Eventually.of_forall fun _ ↦ by split_ifs <;> norm_num)).integrableOn,
          ENNReal.ofReal_sum_of_nonneg fun n _ ↦ ?_]
        · refine Finset.sum_congr rfl fun n _ ↦ ?_
          have hind : (fun ω ↦ if ((3 + n : ℕ) : WithTop ℕ) < cexT ω then (1 : ℝ) else 0) =
              {ω | ((3 + n : ℕ) : WithTop ℕ) < cexT ω}.indicator (fun _ ↦ 1) := by
            ext ω; simp [Set.indicator_apply]
          rw [hind, integral_indicator (cexT_meas (3 + n)), setIntegral_const, smul_eq_mul,
            mul_one, measureReal_def, Measure.restrict_apply (cexT_meas (3 + n)), Set.inter_comm,
            ENNReal.ofReal_toReal (measure_ne_top cexP1 _)]
        · exact setIntegral_nonneg (cexA2_amb b₁ b₂) fun _ _ ↦ by split_ifs <;> norm_num
      rw [hlint_eq]
      have heq_mul : cexP1.real (cexA1 b₁) * qReal (qMul (pbN b₂ 3 (bitQN t₂)) (rLb s₃)) =
          cexP1.real (cexA2 b₁ b₂) * qReal (rLb s₃) := by
        rw [qReal_mul, cexA2_prob b₁ b₂]; ring
      rw [heq_mul]
      have hv_eq : ∀ N : ℕ, ∫ ω in cexA2 b₁ b₂, remTail init1 3 N ω ∂cexP1 =
          cexP1.real (cexA2 b₁ b₂) * valN N s₃ := fun N ↦
        integral_remTail_eq_valN init1 N 3 (by norm_num) s₃ (cexA2 b₁ b₂) (cexA2_meas b₁ b₂) hA₂_in
      simp_rw [hv_eq]
      have hle_v : cexP1.real (cexA2 b₁ b₂) * qReal (rLb s₃) ≤ cexP1.real (cexA2 b₁ b₂) * vInf s₃ :=
        mul_le_mul_of_nonneg_left (qReal_rLb_le_vInf s₃) measureReal_nonneg
      refine (ENNReal.ofReal_le_ofReal hle_v).trans ?_
      rcases eq_or_lt_of_le (measureReal_nonneg (μ := cexP1) (s := cexA2 b₁ b₂)) with h0 | hpos
      · rw [← h0, zero_mul, ENNReal.ofReal_zero]; exact bot_le
      · by_contra hnot
        have hsup_lt : ⨆ N : ℕ, ENNReal.ofReal (cexP1.real (cexA2 b₁ b₂) * valN N s₃) <
            ENNReal.ofReal (cexP1.real (cexA2 b₁ b₂) * vInf s₃) := lt_of_not_ge hnot
        have hne_top : ⨆ N : ℕ, ENNReal.ofReal (cexP1.real (cexA2 b₁ b₂) * valN N s₃) ≠ ⊤ :=
          ne_top_of_lt (hsup_lt.trans_le le_top)
        have hle_c : ∀ N, cexP1.real (cexA2 b₁ b₂) * valN N s₃ ≤
            (⨆ N : ℕ, ENNReal.ofReal (cexP1.real (cexA2 b₁ b₂) * valN N s₃)).toReal := fun N ↦ by
          have hle1 : ENNReal.ofReal (cexP1.real (cexA2 b₁ b₂) * valN N s₃) ≤
              ⨆ N : ℕ, ENNReal.ofReal (cexP1.real (cexA2 b₁ b₂) * valN N s₃) :=
            le_iSup (fun N ↦ ENNReal.ofReal (cexP1.real (cexA2 b₁ b₂) * valN N s₃)) N
          have h2 := ENNReal.toReal_mono hne_top hle1
          rwa [ENNReal.toReal_ofReal (mul_nonneg hpos.le (valN_nonneg N s₃))] at h2
        have hv_le : vInf s₃ ≤
            (⨆ N : ℕ, ENNReal.ofReal (cexP1.real (cexA2 b₁ b₂) * valN N s₃)).toReal /
              cexP1.real (cexA2 b₁ b₂) :=
          ciSup_le fun N ↦ (le_div_iff₀ hpos).mpr (by linarith [hle_c N])
        have hmul_le : cexP1.real (cexA2 b₁ b₂) * vInf s₃ ≤
            (⨆ N : ℕ, ENNReal.ofReal (cexP1.real (cexA2 b₁ b₂) * valN N s₃)).toReal := by
          simpa [mul_comm] using (le_div_iff₀ hpos).mp hv_le
        have henn : ENNReal.ofReal (cexP1.real (cexA2 b₁ b₂) * vInf s₃) ≤
            ⨆ N : ℕ, ENNReal.ofReal (cexP1.real (cexA2 b₁ b₂) * valN N s₃) :=
          (ENNReal.ofReal_le_ofReal hmul_le).trans_eq (ENNReal.ofReal_toReal hne_top)
        exact (henn.trans_lt hsup_lt).false
  · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
    norm_num [qReal_def]

private lemma cexA1_bound (b₁ : Bool) :
    ENNReal.ofReal (cexP1.real (cexA1 b₁) * qReal (init1Rem2LB b₁)) ≤
      cexP1 (cexA1 b₁) + ∫⁻ ω in cexA1 b₁,
        ∑' n : ℕ, {ω' | ((3 + n : ℕ) : WithTop ℕ) < cexT ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
          ∂cexP1 := by
  have hA₂_disj : Disjoint (cexA2 b₁ true) (cexA2 b₁ false) :=
    Set.disjoint_left.mpr fun ω ⟨_, h1⟩ ⟨_, h2⟩ ↦ by
      have : (1 : ℤ) = -1 := by simpa [boolToBit_def] using h1.symm.trans h2
      norm_num at this
  have hA₂_union : cexA1 b₁ = cexA2 b₁ true ∪ cexA2 b₁ false := by
    ext ω; constructor
    · intro hω
      rcases bitSeq_eq_one_or_neg_one cexPi 2 ω with h1 | h2
      · exact Or.inl ⟨hω, by simpa [boolToBit_def] using h1⟩
      · exact Or.inr ⟨hω, by simpa [boolToBit_def] using h2⟩
    · rintro (⟨hω, _⟩ | ⟨hω, _⟩) <;> exact hω
  rw [hA₂_union, lintegral_union (cexA2_amb b₁ false) hA₂_disj, ← hA₂_union]
  have hP₁_eq : ENNReal.ofReal (cexP1.real (cexA1 b₁)) = cexP1 (cexA1 b₁) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top cexP1 _)]
  have hbr_nn : ∀ b₂, 0 ≤ qReal (cexBr b₁ b₂) := fun b₂ ↦
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc ENNReal.ofReal (cexP1.real (cexA1 b₁) * qReal (init1Rem2LB b₁))
      = cexP1 (cexA1 b₁) + ENNReal.ofReal (cexP1.real (cexA1 b₁) * qReal (cexBr b₁ true)) +
          ENNReal.ofReal (cexP1.real (cexA1 b₁) * qReal (cexBr b₁ false)) := by
          rw [qReal_init1Rem2LB b₁, mul_add, mul_add, mul_one,
            ENNReal.ofReal_add (add_nonneg measureReal_nonneg
              (mul_nonneg measureReal_nonneg (hbr_nn true)))
              (mul_nonneg measureReal_nonneg (hbr_nn false)),
            ENNReal.ofReal_add measureReal_nonneg (mul_nonneg measureReal_nonneg (hbr_nn true)),
            hP₁_eq]
    _ ≤ cexP1 (cexA1 b₁) +
          (∫⁻ ω in cexA2 b₁ true,
            ∑' n : ℕ, {ω' | ((3 + n : ℕ) : WithTop ℕ) < cexT ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
              ∂cexP1 +
           ∫⁻ ω in cexA2 b₁ false,
            ∑' n : ℕ, {ω' | ((3 + n : ℕ) : WithTop ℕ) < cexT ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
              ∂cexP1) := by
        rw [add_assoc]
        exact add_le_add le_rfl (add_le_add (cexA2_bound b₁ true) (cexA2_bound b₁ false))

/-- Conditional delay lower bound at change-point `κ = 1` under `init1`: conditioning on the
`ℱ_1`-event `{B₀ = 1}` yields conditional delay strictly above `191 / 20`. -/
theorem cex_condDelay_one_gt :
    ENNReal.ofReal (191 / 20) <
      condDelay cexFamily 0 3
        (aqutePolicy cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init1)
        (aquteStop cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init1 (Real.log (5 / 2))) 1 := by
  have hAne : cexP1 cexA ≠ 0 := by
    intro h0
    have h0' : cexP1.real cexA = 0 := by rw [measureReal_def, h0]; simp
    linarith [cexA_prob]
  have hsub_pt : ∀ ω, ENat.toENNReal (let t : ℕ∞ := cexT ω; t - (1 : ℕ∞)) =
      1 + ∑' n : ℕ, {ω' | ((2 + n : ℕ) : WithTop ℕ) < cexT ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω :=
    cex_sub_one_eq cexT (aquteStop_gt_two init1 (Real.log (5 / 2)))
  have hrem_formula : ∀ ω,
      ∑' n : ℕ, {ω' | ((2 + n : ℕ) : WithTop ℕ) < cexT ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω =
        {ω' | ((2 : ℕ) : WithTop ℕ) < cexT ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω +
          ∑' n : ℕ, {ω' | ((3 + n : ℕ) : WithTop ℕ) < cexT ω'}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) ω :=
    cex_rem_formula cexT
  have hA₁_disj : Disjoint (cexA1 true) (cexA1 false) :=
    Set.disjoint_left.mpr fun ω ⟨_, h1⟩ ⟨_, h2⟩ ↦ by
      have : (1 : ℤ) = -1 := by simpa [boolToBit_def] using h1.symm.trans h2
      norm_num at this
  have hA₁_union : cexA = cexA1 true ∪ cexA1 false := by
    ext ω; constructor
    · intro hω
      rcases bitSeq_eq_one_or_neg_one cexPi 1 ω with h1 | h2
      · exact Or.inl ⟨hω, by simpa [boolToBit_def] using h1⟩
      · exact Or.inr ⟨hω, by simpa [boolToBit_def] using h2⟩
    · rintro (⟨hω, _⟩ | ⟨hω, _⟩) <;> exact hω
  have hrem_pos : ∀ b₁ : Bool, 0 < (init1Rem2LB b₁).2 := fun b₁ ↦ by
    rw [init1Rem2LB_def]
    exact Nat.mul_pos (by decide) (Nat.mul_pos (cexBr_den_pos b₁ true) (cexBr_den_pos b₁ false))
  have hv1 := bitQN_valid 1
  have hpT := pbN_valid true (k := 3) hv1.1 hv1.2
  have hpF := pbN_valid false (k := 3) hv1.1 hv1.2
  have hval_eq : qReal init1ValLB =
      1 + qReal (pbN true 3 (1, 1)) * qReal (init1Rem2LB true) +
        qReal (pbN false 3 (1, 1)) * qReal (init1Rem2LB false) := by
    rw [init1ValLB_def,
      qReal_add (a := (1, 1)) (by decide) (Nat.mul_pos (Nat.mul_pos hpT.2.2 (hrem_pos true))
        (Nat.mul_pos hpF.2.2 (hrem_pos false))).ne',
      qReal_add (Nat.mul_pos hpT.2.2 (hrem_pos true)).ne'
        (Nat.mul_pos hpF.2.2 (hrem_pos false)).ne',
      qReal_mul, qReal_mul]
    simp [qReal_def]; ring
  have hPA_eq : ENNReal.ofReal (cexP1.real cexA) = cexP1 cexA := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top cexP1 _)]
  have hq_nonneg : ∀ b₁, 0 ≤ qReal (init1Rem2LB b₁) := fun b₁ ↦
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hA_sub_split :
      ∫⁻ ω in cexA, ENat.toENNReal (let t : ℕ∞ := cexT ω; t - (1 : ℕ∞)) ∂cexP1 =
        cexP1 cexA + (cexP1 (cexA1 true) + ∫⁻ ω in cexA1 true,
          ∑' n : ℕ, {ω' | ((3 + n : ℕ) : WithTop ℕ) < cexT ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
            ∂cexP1) +
        (cexP1 (cexA1 false) + ∫⁻ ω in cexA1 false,
          ∑' n : ℕ, {ω' | ((3 + n : ℕ) : WithTop ℕ) < cexT ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
            ∂cexP1) := by
    rw [setLIntegral_congr_fun cexA_amb (fun ω _ ↦ (hsub_pt ω).trans (by rw [hrem_formula ω])),
      lintegral_add_left measurable_const, setLIntegral_const, one_mul,
      lintegral_add_left (measurable_const.indicator (cexT_meas 2)),
      lintegral_indicator (cexT_meas 2), setLIntegral_const, one_mul,
      Measure.restrict_apply (cexT_meas 2), Set.inter_comm]
    have huniv2 : {ω | ((2 : ℕ) : WithTop ℕ) < cexT ω} = Set.univ := by
      ext ω; exact iff_of_true (aquteStop_gt_two init1 _ ω) trivial
    rw [huniv2, Set.inter_univ, hA₁_union, measure_union hA₁_disj (cexA1_amb false),
      lintegral_union (cexA1_amb false) hA₁_disj]
    abel
  have h1_split : cexP1 cexA * ENNReal.ofReal (qReal init1ValLB) ≤
      ∫⁻ ω in cexA, ENat.toENNReal (let t : ℕ∞ := cexT ω; t - (1 : ℕ∞)) ∂cexP1 := by
    calc cexP1 cexA * ENNReal.ofReal (qReal init1ValLB)
        = ENNReal.ofReal (cexP1.real cexA * qReal init1ValLB) := by
            rw [ENNReal.ofReal_mul measureReal_nonneg, hPA_eq]
      _ = cexP1 cexA + ENNReal.ofReal (cexP1.real (cexA1 true) * qReal (init1Rem2LB true)) +
            ENNReal.ofReal (cexP1.real (cexA1 false) * qReal (init1Rem2LB false)) := by
            rw [hval_eq, mul_add, mul_add, mul_one, ← mul_assoc, ← cexA1_prob true,
              ← mul_assoc, ← cexA1_prob false,
              ENNReal.ofReal_add (add_nonneg measureReal_nonneg
                (mul_nonneg measureReal_nonneg (hq_nonneg true)))
                (mul_nonneg measureReal_nonneg (hq_nonneg false)),
              ENNReal.ofReal_add measureReal_nonneg
                (mul_nonneg measureReal_nonneg (hq_nonneg true)),
              hPA_eq]
      _ ≤ ∫⁻ ω in cexA, ENat.toENNReal (let t : ℕ∞ := cexT ω; t - (1 : ℕ∞)) ∂cexP1 := by
            rw [hA_sub_split]
            exact add_le_add (add_le_add le_rfl (cexA1_bound true)) (cexA1_bound false)
  have hlt1 : ENNReal.ofReal (191 / 20) < ENNReal.ofReal (qReal init1ValLB) :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr init1ValLB_bounds.2
  have hle2 : ENNReal.ofReal (qReal init1ValLB) ≤
      (∫⁻ ω in cexA, ENat.toENNReal (let t : ℕ∞ := cexT ω; t - (1 : ℕ∞)) ∂cexP1) / cexP1 cexA :=
    (ENNReal.le_div_iff_mul_le (Or.inl hAne) (Or.inl (measure_ne_top cexP1 cexA))).mpr
      (by simpa [mul_comm] using h1_split)
  have hle3 :
      (∫⁻ ω in cexA, ENat.toENNReal (let t : ℕ∞ := cexT ω; t - (1 : ℕ∞)) ∂cexP1) / cexP1 cexA ≤
        condDelay cexFamily 0 3 cexPi cexT 1 := by
    rw [condDelay_def]
    exact le_iSup₂ (f := fun A' (_ : MeasurableSet[bitFiltration cexPi 1] A') ↦
      ⨆ (_ : cexP1 A' ≠ 0),
        (∫⁻ ω in A', ENat.toENNReal (let t : ℕ∞ := cexT ω; t - (1 : ℕ∞)) ∂cexP1) / cexP1 A')
      cexA cexA_meas |>.trans' (le_iSup (fun _ : cexP1 cexA ≠ 0 ↦
        (∫⁻ ω in cexA, ENat.toENNReal (let t : ℕ∞ := cexT ω; t - (1 : ℕ∞)) ∂cexP1) /
          cexP1 cexA) hAne)
  exact hlt1.trans_le (hle2.trans hle3)

/-- Literal refutation of Lemma `lem:worst-case` (`ITW_Final_Final.tex:514-522`) under all
standing model hypotheses: on the continuous-density family `cexFamily` with `θ₀ = 0`,
compact `Θ₁ = {1, 2, 3}`, `θ₁ = 3 ∈ Θ₁`, threshold interval `[0, 1]`, window size `w = 2`,
detection threshold `ν = log(5/2) > 0`, and causal policy `init1`, the supremum over all
deterministic initial threshold prefixes `c ∈ [0, 1]²` at `κ = 0` (`≤ 19/2`) is strictly smaller
than the `κ = 1` worst-case conditional delay (`> 191/20`). -/
theorem worst_case_literal_counterexample :
    IsCompact ({1, 2, 3} : Set ℝ) ∧
      (0 : ℝ) ∉ ({1, 2, 3} : Set ℝ) ∧
      (3 : ℝ) ∈ ({1, 2, 3} : Set ℝ) ∧
      (0 : ℝ) < 1 ∧
      (0 : ℝ) < Real.log (5 / 2) ∧
      (∀ θ : ℝ, IsProbabilityMeasure (cexFamily θ)) ∧
      (⨆ (c : Fin 2 → ℝ) (hc : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1),
        ∫⁻ ω, ENat.toENNReal
            (aquteStop cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num)
              (constPrefixPolicy 2 c hc (by norm_num)) (Real.log (5 / 2)) ω)
          ∂(changeMeasure cexFamily 0 3 0)) <
        condDelay cexFamily 0 3
          (aqutePolicy cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init1)
          (aquteStop cexFamily ({1, 2, 3} : Set ℝ) 0 2 (by norm_num) init1 (Real.log (5 / 2)))
          1 := by
  refine ⟨?_, ?_, ?_, by norm_num, Real.log_pos (by norm_num),
    instIsProbabilityMeasureCexFamily, ?_⟩
  · exact (isCompact_singleton.insert 2).insert 1
  · simp
  · simp
  · exact cex_sup_constPrefix_le.trans_lt
      (((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr (by norm_num)).trans
        cex_condDelay_one_gt)

end Papers.arxiv_2608_18391
