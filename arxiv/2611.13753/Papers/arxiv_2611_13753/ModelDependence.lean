module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aimin Guo, "Gaussian limits for non-cyclic
   and elementary abelian Sylow subgroups of the multiplicative group", arXiv:2611.13753 (v1),
   https://arxiv.org/abs/2611.13753v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_13753.Defs
public import Papers.arxiv_2611_13753.PrimeSums
public import Papers.arxiv_2611_13753.BernoulliAssociation

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation

/-!
# Pivotal and Off-Diagonal Covariance Bounds in the Bernoulli Model

Formalizes the pivotal bound (`eq:pivotal`) and off-diagonal covariance estimate
(`eq:mixedcov`) from `arXiv:2611.13753v1` under standard Lean axioms.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology ArithmeticFunction unitInterval

namespace ProbabilityTheory

open ArithmeticFunction

section Helpers

private lemma iterLog_succ_le {k : ℕ} {x : ℝ} (hpos : 0 < Real.iterLog k x) :
    Real.iterLog (k + 1) x ≤ Real.iterLog k x := by
  rw [Real.iterLog_succ]
  exact (Real.log_le_sub_one_of_pos hpos).trans (by linarith)

private lemma log_two_mul_div_le_one {q : ℕ} (hq : 1 ≤ q) :
    Real.log (2 * (q : ℝ)) / (q : ℝ) ≤ 1 := by
  have hqp : (0 : ℝ) < q := by positivity
  rw [div_le_one hqp, Real.log_mul two_ne_zero hqp.ne']
  linarith [Real.log_two_le_one, Real.log_le_sub_one_of_pos hqp]

private lemma mem_primesMod_one_iff {q p : ℕ} :
    p ≡ 1 [MOD q] ↔ (p : ℤ) ≡ 1 [ZMOD (q : ℤ)] :=
  Int.natCast_modEq_iff.symm

private lemma mem_primesMod_neg_one_iff {q p : ℕ} (_hq : 1 ≤ q) :
    (p : ℤ) ≡ -1 [ZMOD (q : ℤ)] ↔ q ∣ p + 1 := by
  constructor
  · intro h
    have hdvd : (q : ℤ) ∣ (-1 : ℤ) - (p : ℤ) := Int.ModEq.dvd h
    have hdvd' : (q : ℤ) ∣ ((p + 1 : ℕ) : ℤ) := by
      simpa [show ((p + 1 : ℕ) : ℤ) = -((-1 : ℤ) - (p : ℤ)) by push_cast; ring]
        using hdvd.neg_right
    exact Int.natCast_dvd_natCast.mp hdvd'
  · intro h
    have hz : (q : ℤ) ∣ ((p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h
    have hdvd : (q : ℤ) ∣ (-1 : ℤ) - (p : ℤ) := by
      simpa [show (-1 : ℤ) - (p : ℤ) = -((p + 1 : ℕ) : ℤ) by push_cast; ring]
        using hz.neg_right
    exact Int.modEq_iff_dvd.mpr hdvd

private lemma not_mod_one_and_neg_one {q p : ℕ} (hq : 5 ≤ q) :
    ¬ (p ≡ 1 [MOD q] ∧ (p : ℤ) ≡ -1 [ZMOD (q : ℤ)]) := by
  rintro ⟨h1, h2⟩
  have h1z : (p : ℤ) ≡ 1 [ZMOD (q : ℤ)] := Int.natCast_modEq_iff.mpr h1
  have h12 : (1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] := h1z.symm.trans h2
  have hdvd : (q : ℤ) ∣ 2 := by
    simpa [show (1 : ℤ) - (-1) = 2 by norm_num] using Int.ModEq.dvd h12.symm
  have hqle : (q : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) hdvd
  omega

private lemma eval_bernoulliPrimeMeasure_true (y : ℝ) (p : ↥(Nat.primesLE ⌊y⌋₊)) :
    (bernoulliPrimeMeasure y).real {ω | ω p = true} = 1 / (p.1 : ℝ) := by
  have hev : {ω : ↥(Nat.primesLE ⌊y⌋₊) → Bool | ω p = true} =
      (fun ω ↦ ω p) ⁻¹' ({true} : Set Bool) := by ext ω; simp
  have hmp : MeasurePreserving (fun ω : ↥(Nat.primesLE ⌊y⌋₊) → Bool ↦ ω p)
      (bernoulliPrimeMeasure y) (bernoulliMeasure true false (primeInvUnitInterval p.1)) :=
    measurePreserving_eval _ p
  rw [hev, measureReal_def, ← Measure.map_apply (measurable_pi_apply p)
      (measurableSet_singleton true), hmp.map_eq, ← measureReal_def,
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by decide),
    primeInvUnitInterval_def]

end Helpers


section PivotalAndOffDiagCov

private lemma monotone_modelClassCountPlus (y : ℝ) (q : ℕ) :
    Monotone (modelClassCountPlus y q) := by
  intro ω₁ ω₂ hle
  rw [modelClassCountPlus_def, modelClassCountPlus_def]
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  refine ⟨hp.1, ?_⟩
  have h1 : true ≤ ω₂ p := hp.2 ▸ hle p
  by_cases h2 : ω₂ p = true
  · exact h2
  · have h2f : ω₂ p = false := Bool.eq_false_iff.mpr h2
    rw [h2f] at h1
    exact absurd h1 (by decide)

private lemma monotone_modelClassCountMinus (y : ℝ) (q : ℕ) :
    Monotone (modelClassCountMinus y q) := by
  intro ω₁ ω₂ hle
  rw [modelClassCountMinus_def, modelClassCountMinus_def]
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  refine ⟨hp.1, ?_⟩
  have h1 : true ≤ ω₂ p := hp.2 ▸ hle p
  by_cases h2 : ω₂ p = true
  · exact h2
  · have h2f : ω₂ p = false := Bool.eq_false_iff.mpr h2
    rw [h2f] at h1
    exact absurd h1 (by decide)

private lemma monotone_modelThresholdInd {K : ℕ} (y : ℝ) (h : Fin K ⊕ Unit) (q : ℕ) :
    Monotone (modelThresholdInd y h q) := by
  intro ω₁ ω₂ hle
  cases h with
  | inl i =>
      simp only [modelThresholdInd_def]
      have hm := monotone_modelClassCountPlus y q hle
      split_ifs <;> first | exact le_rfl | omega | norm_num
  | inr u =>
      simp only [modelThresholdInd_def]
      have hmp := monotone_modelClassCountPlus y q hle
      have hmm := monotone_modelClassCountMinus y q hle
      split_ifs <;> first | exact le_rfl | omega | norm_num

private lemma modelClassCountPlus_update_eq_of_not_mod {y : ℝ} {q : ℕ}
    {p : ↥(Nat.primesLE ⌊y⌋₊)} (hp : ¬ p.1 ≡ 1 [MOD q])
    (ω : ↥(Nat.primesLE ⌊y⌋₊) → Bool) (b : Bool) :
    modelClassCountPlus y q (Function.update ω p b) = modelClassCountPlus y q ω := by
  rw [modelClassCountPlus_def, modelClassCountPlus_def]
  congr 1; ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hrp : r = p
  · subst hrp; simp [hp]
  · simp [Function.update_of_ne hrp]

private lemma modelClassCountMinus_update_eq_of_not_mod {y : ℝ} {q : ℕ}
    {p : ↥(Nat.primesLE ⌊y⌋₊)} (hp : ¬ (p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)])
    (ω : ↥(Nat.primesLE ⌊y⌋₊) → Bool) (b : Bool) :
    modelClassCountMinus y q (Function.update ω p b) = modelClassCountMinus y q ω := by
  rw [modelClassCountMinus_def, modelClassCountMinus_def]
  congr 1; ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hrp : r = p
  · subst hrp; simp [hp]
  · simp [Function.update_of_ne hrp]

private lemma boolDiff_modelThresholdInd_eq_zero_of_not_dvd {K : ℕ} (y : ℝ) (h : Fin K ⊕ Unit)
    (q : ℕ) (hq : 5 ≤ q) (p : ↥(Nat.primesLE ⌊y⌋₊)) (ω : ↥(Nat.primesLE ⌊y⌋₊) → Bool)
    (hdvd : ¬ q ∣ (p.1 - 1) * (p.1 + 1)) (_hq_pr : q.Prime) :
    boolDiff (modelThresholdInd y h q) p ω = 0 := by
  have hp1 : ¬ p.1 ≡ 1 [MOD q] := by
    intro h1
    apply hdvd
    have hd : q ∣ p.1 - 1 := (Nat.modEq_iff_dvd' (Nat.one_lt_of_mem_primesLE p.2).le).mp h1.symm
    exact dvd_mul_of_dvd_left hd (p.1 + 1)
  have hp2 : ¬ (p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] := by
    intro h2
    apply hdvd
    exact dvd_mul_of_dvd_right ((mem_primesMod_neg_one_iff (by omega)).mp h2) (p.1 - 1)
  rw [boolDiff_def]
  cases h with
  | inl i =>
      simp [modelThresholdInd_def, modelClassCountPlus_update_eq_of_not_mod hp1]
  | inr u =>
      simp [modelThresholdInd_def, modelClassCountPlus_update_eq_of_not_mod hp1,
        modelClassCountMinus_update_eq_of_not_mod hp2]

private lemma integral_modelClassCount_le (y : ℝ) (q : ℕ) (a : ℤ) :
    ∫ ω, ((Finset.univ.filter (fun p : ↥(Nat.primesLE ⌊y⌋₊) ↦
        (p.1 : ℤ) ≡ a [ZMOD (q : ℤ)] ∧ ω p = true)).card : ℝ)
      ∂bernoulliPrimeMeasure y = reciprocalPrimeClassSum q a y := by
  let P := bernoulliPrimeMeasure y
  have hcast : ∀ ω : ↥(Nat.primesLE ⌊y⌋₊) → Bool,
      ((Finset.univ.filter (fun p : ↥(Nat.primesLE ⌊y⌋₊) ↦
        (p.1 : ℤ) ≡ a [ZMOD (q : ℤ)] ∧ ω p = true)).card : ℝ) =
      ∑ p : ↥(Nat.primesLE ⌊y⌋₊),
        if (p.1 : ℤ) ≡ a [ZMOD (q : ℤ)] then (if ω p = true then (1 : ℝ) else 0) else 0 := by
    intro ω
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp_all
  simp_rw [hcast]
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  have hterm : ∀ p : ↥(Nat.primesLE ⌊y⌋₊),
      ∫ ω, (if (p.1 : ℤ) ≡ a [ZMOD (q : ℤ)] then
          (if ω p = true then (1 : ℝ) else 0) else 0) ∂P =
        if (p.1 : ℤ) ≡ a [ZMOD (q : ℤ)] then 1 / (p.1 : ℝ) else 0 := fun p ↦ by
    by_cases hmod : (p.1 : ℤ) ≡ a [ZMOD (q : ℤ)]
    · simp only [hmod, ↓reduceIte]
      have hind : (fun ω : ↥(Nat.primesLE ⌊y⌋₊) → Bool ↦
            if ω p = true then (1 : ℝ) else 0) =
          Set.indicator {ω | ω p = true} (fun _ ↦ 1) := by
        ext ω; rw [Set.indicator_apply]; simp
      rw [hind, integral_indicator (MeasurableSet.of_discrete), integral_const, smul_eq_mul,
        mul_one, measureReal_def, Measure.restrict_apply_univ, ← measureReal_def]
      exact eval_bernoulliPrimeMeasure_true y p
    · simp [hmod]
  change (∑ p : ↥(Nat.primesLE ⌊y⌋₊), ∫ ω, (if (p.1 : ℤ) ≡ a [ZMOD (q : ℤ)] then
      (if ω p = true then (1 : ℝ) else 0) else 0) ∂P) = reciprocalPrimeClassSum q a y
  simp_rw [hterm, reciprocalPrimeClassSum_def, Nat.primesMod_def]
  rw [Finset.sum_filter, ← Finset.sum_coe_sort (Nat.primesLE ⌊y⌋₊)]

/-- **Pivotal bound (`eq:pivotal`)**: for `K ≥ 1` and `5 ≤ q ≤ Q(x)`, the expected squared
discrete derivative `E_B[(D_p X_{h,q})^2]` is at most `min 1 (C_K * log_2 x / q)`. -/
theorem integral_sq_boolDiff_modelThresholdInd_le (K : ℕ) (_hK : 1 ≤ K) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ (p : ↥(Nat.primesLE ⌊cutoffY x⌋₊))
        (h : Fin K ⊕ Unit) (q : ℕ), q.Prime → 5 ≤ q → (q : ℝ) ≤ cutoffQ x →
      ∫ ω, (boolDiff (modelThresholdInd (cutoffY x) h q) p ω) ^ 2
          ∂bernoulliPrimeMeasure (cutoffY x) ≤
        min 1 (C * Real.iterLog 2 x / (q : ℝ)) := by
  obtain ⟨C₁, hC₁, hAll⟩ := reciprocalPrimeClassSum_le_all
  refine ⟨8 * C₁, by positivity, ?_⟩
  filter_upwards [eventually_cutoff_ranges,
    eventually_ge_atTop (4 : ℝ),
    (Real.tendsto_iterLog_atTop 1).eventually_gt_atTop 1,
    (Real.tendsto_iterLog_atTop 2).eventually_ge_atTop (Real.exp 1),
    (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 1]
    with x hxCut hx4 hl1_gt hl2_ge hl3_ge p h q hq hq5 hqQ
  let P := bernoulliPrimeMeasure (cutoffY x)
  have h01 : ∀ ω, 0 ≤ boolDiff (modelThresholdInd (cutoffY x) h q) p ω ∧
      boolDiff (modelThresholdInd (cutoffY x) h q) p ω ≤ 1 := fun ω ↦ by
    rw [boolDiff_def]
    have hle_upd : Function.update ω p false ≤ Function.update ω p true := fun r ↦ by
      by_cases hr : r = p
      · subst hr; simp
      · simp [hr]
    have hmp := monotone_modelClassCountPlus (cutoffY x) q hle_upd
    have hmm := monotone_modelClassCountMinus (cutoffY x) q hle_upd
    cases h with
    | inl i =>
        simp only [modelThresholdInd_def]
        by_cases hc₁ : i.1 + 2 ≤ modelClassCountPlus (cutoffY x) q (Function.update ω p true) <;>
          by_cases hc₂ : i.1 + 2 ≤ modelClassCountPlus (cutoffY x) q (Function.update ω p false) <;>
          simp only [hc₁, hc₂, ↓reduceIte]
        · norm_num
        · norm_num
        · exact absurd (Nat.le_trans hc₂ hmp) hc₁
        · norm_num
    | inr u =>
        simp only [modelThresholdInd_def]
        by_cases hc₁ : 1 ≤ modelClassCountPlus (cutoffY x) q (Function.update ω p true) ∧
            1 ≤ modelClassCountMinus (cutoffY x) q (Function.update ω p true) <;>
          by_cases hc₂ : 1 ≤ modelClassCountPlus (cutoffY x) q (Function.update ω p false) ∧
            1 ≤ modelClassCountMinus (cutoffY x) q (Function.update ω p false) <;>
          simp only [hc₁, hc₂, ↓reduceIte]
        · norm_num
        · norm_num
        · exact absurd ⟨Nat.le_trans hc₂.1 hmp, Nat.le_trans hc₂.2 hmm⟩ hc₁
        · norm_num
  have hle1 : ∫ ω, (boolDiff (modelThresholdInd (cutoffY x) h q) p ω) ^ 2 ∂P ≤ 1 := by
    have hpt : ∀ ω, (boolDiff (modelThresholdInd (cutoffY x) h q) p ω) ^ 2 ≤ 1 := fun ω ↦ by
      have := h01 ω; nlinarith
    calc ∫ ω, (boolDiff (modelThresholdInd (cutoffY x) h q) p ω) ^ 2 ∂P
        ≤ ∫ _ω, (1 : ℝ) ∂P := integral_mono Integrable.of_finite (integrable_const 1) hpt
      _ = 1 := by simp
  have hpt_count : ∀ ω, (boolDiff (modelThresholdInd (cutoffY x) h q) p ω) ^ 2 ≤
      (modelClassCountPlus (cutoffY x) q ω : ℝ) +
        (modelClassCountMinus (cutoffY x) q ω : ℝ) := fun ω ↦ by
    have hnn : 0 ≤ (modelClassCountPlus (cutoffY x) q ω : ℝ) +
        (modelClassCountMinus (cutoffY x) q ω : ℝ) := by positivity
    by_cases hz : boolDiff (modelThresholdInd (cutoffY x) h q) p ω = 0
    · rw [hz]; simp [hnn]
    · have hsq1 : (boolDiff (modelThresholdInd (cutoffY x) h q) p ω) ^ 2 ≤ 1 := by
        have := h01 ω; nlinarith
      cases h with
      | inl i =>
          have hpos : 1 ≤ modelClassCountPlus (cutoffY x) q ω := by
            by_contra h0
            have hcp0 : modelClassCountPlus (cutoffY x) q ω = 0 := by omega
            have hupd_le : modelClassCountPlus (cutoffY x) q (Function.update ω p true) ≤ 1 := by
              rw [modelClassCountPlus_def] at hcp0 ⊢
              have hsub : (Finset.univ.filter fun r : ↥(Nat.primesLE ⌊cutoffY x⌋₊) ↦
                  r.1 ≡ 1 [MOD q] ∧ Function.update ω p true r = true) ⊆
                  insert p (Finset.univ.filter fun r : ↥(Nat.primesLE ⌊cutoffY x⌋₊) ↦
                  r.1 ≡ 1 [MOD q] ∧ ω r = true) := by
                intro r hr
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hr ⊢
                by_cases hrp : r = p
                · left; exact hrp
                · right; exact ⟨hr.1, by simpa [Function.update_of_ne hrp] using hr.2⟩
              have hcard := Finset.card_le_card hsub
              have hle1' : (insert p (Finset.univ.filter fun r ↦
                  r.1 ≡ 1 [MOD q] ∧ ω r = true)).card ≤
                  (Finset.univ.filter fun r ↦ r.1 ≡ 1 [MOD q] ∧ ω r = true).card + 1 :=
                Finset.card_insert_le _ _
              omega
            have hupd0 : modelClassCountPlus (cutoffY x) q (Function.update ω p false) = 0 := by
              have hle := monotone_modelClassCountPlus (cutoffY x) q
                (show Function.update ω p false ≤ ω from fun r ↦ by
                  by_cases hrp : r = p
                  · subst hrp; simp
                  · simp [Function.update_of_ne hrp])
              omega
            apply hz
            rw [boolDiff_def]
            simp only [modelThresholdInd_def]
            have h1 : ¬ (i.1 + 2 ≤
                modelClassCountPlus (cutoffY x) q (Function.update ω p true)) := by
              omega
            have h2 : ¬ (i.1 + 2 ≤
                modelClassCountPlus (cutoffY x) q (Function.update ω p false)) := by
              omega
            simp [h1, h2]
          have : (1 : ℝ) ≤ modelClassCountPlus (cutoffY x) q ω := by exact_mod_cast hpos
          linarith [show (0 : ℝ) ≤ modelClassCountMinus (cutoffY x) q ω by positivity]
      | inr u =>
          have hpos : 1 ≤ modelClassCountPlus (cutoffY x) q ω ∨
              1 ≤ modelClassCountMinus (cutoffY x) q ω := by
            by_contra h0
            push Not at h0
            have hcp0 : modelClassCountPlus (cutoffY x) q ω = 0 := by omega
            have hcm0 : modelClassCountMinus (cutoffY x) q ω = 0 := by omega
            by_cases hp1 : p.1 ≡ 1 [MOD q]
            · have hp2 : ¬ (p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] :=
                fun h2 ↦ not_mod_one_and_neg_one hq5 ⟨hp1, h2⟩
              apply hz
              rw [boolDiff_def]
              simp [modelThresholdInd_def, modelClassCountMinus_update_eq_of_not_mod hp2, hcm0]
            · apply hz
              rw [boolDiff_def]
              simp [modelThresholdInd_def, modelClassCountPlus_update_eq_of_not_mod hp1, hcp0]
          rcases hpos with hp | hm
          · have : (1 : ℝ) ≤ modelClassCountPlus (cutoffY x) q ω := by exact_mod_cast hp
            linarith [show (0 : ℝ) ≤ modelClassCountMinus (cutoffY x) q ω by positivity]
          · have : (1 : ℝ) ≤ modelClassCountMinus (cutoffY x) q ω := by exact_mod_cast hm
            linarith [show (0 : ℝ) ≤ modelClassCountPlus (cutoffY x) q ω by positivity]
  have hint_sum_le : ∫ ω, (boolDiff (modelThresholdInd (cutoffY x) h q) p ω) ^ 2 ∂P ≤
      reciprocalPrimeClassSum q 1 (cutoffY x) + reciprocalPrimeClassSum q (-1) (cutoffY x) := by
    have h1 : ∫ ω, (boolDiff (modelThresholdInd (cutoffY x) h q) p ω) ^ 2 ∂P ≤
        ∫ ω, ((modelClassCountPlus (cutoffY x) q ω : ℝ) +
          (modelClassCountMinus (cutoffY x) q ω : ℝ)) ∂P :=
      integral_mono Integrable.of_finite Integrable.of_finite hpt_count
    have h2 : ∫ ω, ((modelClassCountPlus (cutoffY x) q ω : ℝ) +
          (modelClassCountMinus (cutoffY x) q ω : ℝ)) ∂P =
        reciprocalPrimeClassSum q 1 (cutoffY x) + reciprocalPrimeClassSum q (-1) (cutoffY x) := by
      rw [integral_add Integrable.of_finite Integrable.of_finite]
      congr 1
      · have heq : (fun ω ↦ (modelClassCountPlus (cutoffY x) q ω : ℝ)) =
            fun ω ↦ ((Finset.univ.filter (fun r : ↥(Nat.primesLE ⌊cutoffY x⌋₊) ↦
              (r.1 : ℤ) ≡ 1 [ZMOD (q : ℤ)] ∧ ω r = true)).card : ℝ) := by
          ext ω; rw [modelClassCountPlus_def]; congr 2; ext r; simp [mem_primesMod_one_iff]
        rw [heq]; exact integral_modelClassCount_le (cutoffY x) q 1
      · exact integral_modelClassCount_le (cutoffY x) q (-1)
    exact h1.trans_eq h2
  have hlogx_gt1 : 1 < Real.log x := hl1_gt
  have hx_pos : 0 < x := by linarith
  have h3x : 3 ≤ x := by linarith
  have hlog_le : 1 + Real.log (Real.log (3 * cutoffY x)) ≤ 2 * Real.iterLog 2 x := by
    have hY_gt : 2 < cutoffY x := hxCut.1
    have hY_lt : cutoffY x < x := hxCut.2.1
    have h3Y_le : 3 * cutoffY x ≤ x ^ 2 := by nlinarith
    have hlog_3Y : Real.log (Real.log (3 * cutoffY x)) ≤
        Real.log (2 * Real.log x) := by
      refine Real.log_le_log (Real.log_pos (by linarith)) ?_
      calc Real.log (3 * cutoffY x) ≤ Real.log (x ^ 2) :=
            Real.log_le_log (by linarith) h3Y_le
        _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
    have h1log2 : 1 + Real.log 2 ≤ Real.iterLog 2 x := by
      have : Real.log 2 ≤ 1 := Real.log_two_le_one
      have : (2 : ℝ) ≤ Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      linarith
    calc 1 + Real.log (Real.log (3 * cutoffY x))
        ≤ 1 + Real.log (2 * Real.log x) := by linarith
      _ = (1 + Real.log 2) + Real.iterLog 2 x := by
          rw [Real.log_mul (two_ne_zero : (2 : ℝ) ≠ 0) (by linarith), Real.iterLog_two]
          ring
      _ ≤ Real.iterLog 2 x + Real.iterLog 2 x := by linarith
      _ = 2 * Real.iterLog 2 x := by ring
  have hY_ge3 : 3 ≤ cutoffY x := by
    have hQ2 : 2 ≤ cutoffQ x := by
      rw [cutoffQ_def]
      have hl2_2 : 2 ≤ Real.iterLog 2 x := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      exact hl2_2.trans (le_self_pow₀ (by linarith) (by omega))
    have hQ4 : (16 : ℝ) ≤ (cutoffQ x) ^ 4 :=
      (by norm_num : (16 : ℝ) = 2 ^ 4) ▸ pow_le_pow_left₀ (by norm_num) hQ2 4
    linarith [hxCut.2.2]
  have hbound1 := hAll q (by omega) 1 (Or.inl rfl) (cutoffY x) hY_ge3
  have hbound2 := hAll q (by omega) (-1) (Or.inr rfl) (cutoffY x) hY_ge3
  have htot_eq : (q.totient : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.totient_prime hq, Nat.cast_sub (by omega), Nat.cast_one]
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have hq5r : (5 : ℝ) ≤ q := by exact_mod_cast hq5
    linarith
  have hdiv_tot : 1 / ((q : ℝ) - 1) ≤ 2 / (q : ℝ) := by
    have hq5r : (5 : ℝ) ≤ q := by exact_mod_cast hq5
    rw [div_le_div_iff₀ hq1_pos (by positivity)]; nlinarith
  have hAP_le :
      reciprocalPrimeClassSum q 1 (cutoffY x) + reciprocalPrimeClassSum q (-1) (cutoffY x) ≤
      8 * C₁ * Real.iterLog 2 x / (q : ℝ) := by
    rw [htot_eq] at hbound1 hbound2
    have h1 : C₁ * (1 + Real.log (Real.log (3 * cutoffY x))) / ((q : ℝ) - 1) ≤
        4 * C₁ * Real.iterLog 2 x / (q : ℝ) := by
      have hnum : C₁ * (1 + Real.log (Real.log (3 * cutoffY x))) ≤ C₁ * (2 * Real.iterLog 2 x) :=
        mul_le_mul_of_nonneg_left hlog_le hC₁.le
      calc C₁ * (1 + Real.log (Real.log (3 * cutoffY x))) / ((q : ℝ) - 1)
          ≤ C₁ * (2 * Real.iterLog 2 x) / ((q : ℝ) - 1) :=
            div_le_div_of_nonneg_right hnum hq1_pos.le
        _ = (C₁ * (2 * Real.iterLog 2 x)) * (1 / ((q : ℝ) - 1)) := by ring
        _ ≤ (C₁ * (2 * Real.iterLog 2 x)) * (2 / (q : ℝ)) := by
            refine mul_le_mul_of_nonneg_left hdiv_tot ?_
            have : 0 ≤ Real.iterLog 2 x := by linarith [Real.exp_pos 1]
            positivity
        _ = 4 * C₁ * Real.iterLog 2 x / (q : ℝ) := by ring
    have h8 : 4 * C₁ * Real.iterLog 2 x / (q : ℝ) + 4 * C₁ * Real.iterLog 2 x / (q : ℝ) =
        8 * C₁ * Real.iterLog 2 x / (q : ℝ) := by ring
    linarith
  exact le_min hle1 (hint_sum_le.trans hAP_le)

private lemma sum_prime_rpow_neg_three_halves_le {M Q : ℝ} (hM : Real.exp 1 ≤ M) (hMQ : M ≤ Q) :
    ∑ q ∈ (Nat.primesLE ⌊Q⌋₊).filter (fun q : ℕ ↦ M < (q : ℝ)), (q : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      60 / (Real.sqrt M * Real.log M) := by
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.exp_pos 1) hM
  have hlM_pos : 0 < Real.log M := Real.log_pos (by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hM2 : 2 ≤ M := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
  let N : ℕ := Nat.clog 2 (Nat.ceil (Q / M)) + 1
  let block : ℕ → Finset ℕ := fun k ↦
    (Nat.primesLE ⌊Q⌋₊).filter
      (fun q : ℕ ↦ (2 : ℝ) ^ k * M < (q : ℝ) ∧ (q : ℝ) ≤ (2 : ℝ) ^ (k + 1) * M)
  have hcover : (Nat.primesLE ⌊Q⌋₊).filter (fun q : ℕ ↦ M < (q : ℝ)) ⊆
      (Finset.range N).biUnion block := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqLE, hqM⟩
    have hqQ : (q : ℝ) ≤ Q :=
      (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hqLE)).trans (Nat.floor_le (by linarith))
    have hq_div : (q : ℝ) / M < (2 : ℝ) ^ N := by
      have h1 : (q : ℝ) / M ≤ Q / M := div_le_div_of_nonneg_right hqQ hM_pos.le
      have h2 : Q / M ≤ (Nat.ceil (Q / M) : ℝ) := Nat.le_ceil _
      have h3r : (Nat.ceil (Q / M) : ℝ) ≤ (2 ^ Nat.clog 2 (Nat.ceil (Q / M)) : ℝ) := by
        exact_mod_cast Nat.le_pow_clog (by omega) _
      have h4 : (2 ^ Nat.clog 2 (Nat.ceil (Q / M)) : ℝ) < (2 : ℝ) ^ N := by
        exact_mod_cast Nat.pow_lt_pow_right (by omega : 1 < 2) (by dsimp [N]; omega)
      linarith
    have hq_lt : (q : ℝ) < (2 : ℝ) ^ N * M := (div_lt_iff₀ hM_pos).mp hq_div
    have hex : ∃ k ∈ Finset.range N, (2 : ℝ) ^ k * M < (q : ℝ) :=
      ⟨0, Finset.mem_range.mpr (by omega), by simpa using hqM⟩
    let S := (Finset.range N).filter (fun k ↦ (2 : ℝ) ^ k * M < (q : ℝ))
    have hSne : S.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using hqM⟩⟩
    let k := S.max' hSne
    have hkS : k ∈ S := Finset.max'_mem S hSne
    have hk_lt : k < N := Finset.mem_range.mp (Finset.mem_filter.mp hkS).1
    have hk_gt : (2 : ℝ) ^ k * M < (q : ℝ) := (Finset.mem_filter.mp hkS).2
    have hk_le : (q : ℝ) ≤ (2 : ℝ) ^ (k + 1) * M := by
      by_contra hgt
      have hgt' : (2 : ℝ) ^ (k + 1) * M < (q : ℝ) := not_le.mp hgt
      by_cases hk1 : k + 1 < N
      · have hk1S : k + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, hgt'⟩
        have := Finset.le_max' S (k + 1) hk1S
        omega
      · have hkeq : k + 1 = N := by omega
        rw [hkeq] at hgt'
        linarith
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt,
      Finset.mem_filter.mpr ⟨hqLE, hk_gt, hk_le⟩⟩
  have hblock_le : ∀ k : ℕ,
      ∑ q ∈ block k, (q : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        (15 / (Real.sqrt M * Real.log M)) * ((1 / Real.sqrt 2) ^ k) := by
    intro k
    let a : ℝ := (2 : ℝ) ^ k * M
    have ha2 : 2 ≤ a := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      dsimp [a]; nlinarith
    have ha_pos : 0 < a := by positivity
    have hpt : ∀ q ∈ block k, (q : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        (1 / (Real.sqrt a * Real.log M)) * (Real.log (q : ℝ) / (q : ℝ)) := by
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hqa : a < (q : ℝ) := hq'.2.1
      have hq_pos : 0 < (q : ℝ) := lt_trans ha_pos hqa
      have hlogq : Real.log M ≤ Real.log (q : ℝ) :=
        Real.log_le_log hM_pos (by
          have : M ≤ a := by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
            dsimp [a]; nlinarith
          linarith)
      have hsqrt : Real.sqrt a ≤ Real.sqrt (q : ℝ) := Real.sqrt_le_sqrt hqa.le
      have hrpow : (q : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / ((q : ℝ) * Real.sqrt (q : ℝ)) := by
        rw [Real.sqrt_eq_rpow, show -(3 / 2 : ℝ) = -(1 + 1 / 2) by norm_num,
          Real.rpow_neg hq_pos.le, Real.rpow_add hq_pos, Real.rpow_one, ← one_div]
      rw [hrpow]
      have hdenom : 0 < (q : ℝ) * Real.sqrt a * Real.log M := by positivity
      calc 1 / ((q : ℝ) * Real.sqrt (q : ℝ))
          ≤ 1 / ((q : ℝ) * Real.sqrt a) :=
            one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsqrt hq_pos.le)
        _ = Real.log M / ((q : ℝ) * Real.sqrt a * Real.log M) := by field_simp
        _ ≤ Real.log (q : ℝ) / ((q : ℝ) * Real.sqrt a * Real.log M) :=
            div_le_div_of_nonneg_right hlogq hdenom.le
        _ = (1 / (Real.sqrt a * Real.log M)) * (Real.log (q : ℝ) / (q : ℝ)) := by ring
    have hsum_log : ∑ q ∈ block k, (Real.log (q : ℝ) / (q : ℝ)) ≤ 15 := by
      have hsub2a : block k ⊆ Nat.primesLE ⌊2 * a⌋₊ \ Nat.primesLE ⌊a⌋₊ := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqLE, hgt, hle⟩
        have hq_pr := Nat.prime_of_mem_primesLE hqLE
        refine Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_, hq_pr⟩, ?_⟩
        · simpa [a, pow_succ', mul_assoc] using hle
        · intro hmem
          have := Nat.cast_le (α := ℝ).mpr (Nat.le_of_mem_primesLE hmem)
          linarith [Nat.floor_le ha_pos.le]
      have hsplit_sum :
          (∑ q ∈ Nat.primesLE ⌊2 * a⌋₊ \ Nat.primesLE ⌊a⌋₊, Real.log (q : ℝ) / (q : ℝ)) =
          (∑ q ∈ Nat.primesLE ⌊2 * a⌋₊, Real.log (q : ℝ) / (q : ℝ)) -
            (∑ q ∈ Nat.primesLE ⌊a⌋₊, Real.log (q : ℝ) / (q : ℝ)) := by
        have hsub : Nat.primesLE ⌊a⌋₊ ⊆ Nat.primesLE ⌊2 * a⌋₊ := fun q hq ↦
          Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hq).trans (Nat.floor_mono (by linarith)),
            Nat.prime_of_mem_primesLE hq⟩
        rw [← Finset.sum_sdiff hsub]; ring
      have h1 := EulerProduct.abs_sum_primesLE_log_div_sub_log_le (by linarith : 2 ≤ 2 * a)
      have h2 := EulerProduct.abs_sum_primesLE_log_div_sub_log_le ha2
      have hle_diff : (∑ q ∈ block k, Real.log (q : ℝ) / (q : ℝ)) ≤
          ∑ q ∈ Nat.primesLE ⌊2 * a⌋₊ \ Nat.primesLE ⌊a⌋₊, Real.log (q : ℝ) / (q : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub2a fun q hq _ ↦
          div_nonneg (Real.log_nonneg (by
            exact_mod_cast (Nat.two_le_of_mem_primesLE (Finset.mem_sdiff.mp hq).1).trans'
              (by norm_num))) (Nat.cast_nonneg q)
      have hlog2a : Real.log (2 * a) - Real.log a = Real.log 2 := by
        rw [Real.log_mul (two_ne_zero : (2 : ℝ) ≠ 0) ha_pos.ne']; ring
      linarith [(abs_le.mp h1).2, (abs_le.mp h2).1, Real.log_two_le_one]
    have hsqrt_2k : ∀ m : ℕ, Real.sqrt ((2 : ℝ) ^ m) = (Real.sqrt 2) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
    have hsqrt_a : Real.sqrt a = (Real.sqrt 2) ^ k * Real.sqrt M := by
      dsimp [a]
      rw [Real.sqrt_mul (by positivity), hsqrt_2k k]
    calc ∑ q ∈ block k, (q : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ ∑ q ∈ block k, (1 / (Real.sqrt a * Real.log M)) * (Real.log (q : ℝ) / (q : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = (1 / (Real.sqrt a * Real.log M)) * ∑ q ∈ block k, (Real.log (q : ℝ) / (q : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / (Real.sqrt a * Real.log M)) * 15 :=
          mul_le_mul_of_nonneg_left hsum_log (by positivity)
      _ = (15 / (Real.sqrt M * Real.log M)) * ((1 / Real.sqrt 2) ^ k) := by
          rw [hsqrt_a, div_pow, one_pow]; field_simp
  have hgeom : ∑ k ∈ Finset.range N, (1 / Real.sqrt 2) ^ k ≤ 4 := by
    have hr_nn : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity
    have hr_lt : (1 / Real.sqrt 2 : ℝ) < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr zero_lt_two)]
      exact Real.lt_sqrt_of_sq_lt (by norm_num)
    have hle : ∑ k ∈ Finset.range N, (1 / Real.sqrt 2) ^ k ≤ 1 / (1 - 1 / Real.sqrt 2) := by
      rw [geom_sum_eq hr_lt.ne]
      calc ((1 / Real.sqrt 2 : ℝ) ^ N - 1) / (1 / Real.sqrt 2 - 1)
          = (1 - (1 / Real.sqrt 2) ^ N) / (1 - 1 / Real.sqrt 2) := by
              rw [← neg_div_neg_eq, neg_sub, neg_sub]
        _ ≤ 1 / (1 - 1 / Real.sqrt 2) :=
              div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn N]) (by linarith)
    have hden : (1 : ℝ) / 4 ≤ 1 - 1 / Real.sqrt 2 := by
      have hsqrt2 : (1.4 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hinv : 1 / Real.sqrt 2 ≤ 1 / (1.4 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) hsqrt2
      linarith
    exact hle.trans ((one_div_le_one_div_of_le (by norm_num) hden).trans (by norm_num))
  have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint block := by
    intro k₁ _ k₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro q h1 h2
    rcases Finset.mem_filter.mp h1 with ⟨_, hgt1, hle1⟩
    rcases Finset.mem_filter.mp h2 with ⟨_, hgt2, hle2⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (2 : ℝ) ^ (k₁ + 1) * M ≤ (2 : ℝ) ^ k₂ * M :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hlt) hM_pos.le
      linarith
    · have : (2 : ℝ) ^ (k₂ + 1) * M ≤ (2 : ℝ) ^ k₁ * M :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hlt) hM_pos.le
      linarith
  calc ∑ q ∈ (Nat.primesLE ⌊Q⌋₊).filter (fun q : ℕ ↦ M < (q : ℝ)), (q : ℝ) ^ (-(3 / 2 : ℝ))
      ≤ ∑ q ∈ (Finset.range N).biUnion block, (q : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ ↦ by positivity)
    _ = ∑ k ∈ Finset.range N, ∑ q ∈ block k, (q : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Finset.sum_biUnion hdisj
    _ ≤ ∑ k ∈ Finset.range N, (15 / (Real.sqrt M * Real.log M)) * ((1 / Real.sqrt 2) ^ k) :=
        Finset.sum_le_sum fun k _ ↦ hblock_le k
    _ = (15 / (Real.sqrt M * Real.log M)) * ∑ k ∈ Finset.range N, (1 / Real.sqrt 2) ^ k := by
        rw [← Finset.mul_sum]
    _ ≤ (15 / (Real.sqrt M * Real.log M)) * 4 :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 60 / (Real.sqrt M * Real.log M) := by ring

/-- Every pair of threshold indicators is nonnegatively correlated under the Bernoulli model. -/
theorem cov_modelThresholdInd_nonneg {K : ℕ} (y : ℝ) (h j : Fin K ⊕ Unit) (q ℓ : ℕ) :
    0 ≤ cov[modelThresholdInd y h q, modelThresholdInd y j ℓ; bernoulliPrimeMeasure y] := by
  have hcov := cov_ge_zero_and_le_sum_boolDiff
    (fun p : ↥(Nat.primesLE ⌊y⌋₊) ↦ primeInvUnitInterval p.1)
    (monotone_modelThresholdInd y h q) (monotone_modelThresholdInd y j ℓ)
  simpa only [bernoulliPrimeMeasure_def] using hcov.1

private lemma sum_small_primes_offdiag_cov_le {x : ℝ}
    (hl3_ge4 : 4 ≤ Real.iterLog 3 x) (hlogz_gt : 1 / 2 < Real.log (cutoffZ x) / Real.iterLog 3 x)
    (hz_gt4 : 4 < cutoffZ x) (hZ_le_Q : cutoffZ x ≤ cutoffQ x)
    (w : ℕ → ℝ) (hw_nn : ∀ q, 0 ≤ w q) (hw_le1 : ∀ q, w q ≤ 1) :
    (∑ q ∈ (Nat.primesLE ⌊cutoffQ x⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ)),
      ∑ ℓ ∈ (Nat.primesLE ⌊cutoffQ x⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ)),
        if q ≠ ℓ then
          ∑ p ∈ Finset.univ.filter (fun p : ↥(Nat.primesLE ⌊cutoffY x⌋₊) ↦
              (p.1 : ℝ) ≤ (cutoffQ x) ^ 4),
            (if q ∣ (p.1 - 1) * (p.1 + 1) ∧ ℓ ∣ (p.1 - 1) * (p.1 + 1) then
              (1 / (p.1 : ℝ)) * Real.sqrt (w q * w ℓ) else 0)
        else 0) ≤ 800000 := by
  let Q_z := (Nat.primesLE ⌊cutoffQ x⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ))
  let J := ↥(Nat.primesLE ⌊cutoffY x⌋₊)
  let J_small := Finset.univ.filter (fun p : J ↦ (p.1 : ℝ) ≤ (cutoffQ x) ^ 4)
  have hl3_pos : 0 < Real.iterLog 3 x := by linarith
  have hz_pos : 0 < cutoffZ x := by linarith
  have hle_sum : (∑ q ∈ Q_z, ∑ ℓ ∈ Q_z, if q ≠ ℓ then
      ∑ p ∈ J_small, (if q ∣ (p.1 - 1) * (p.1 + 1) ∧ ℓ ∣ (p.1 - 1) * (p.1 + 1) then
        (1 / (p.1 : ℝ)) * Real.sqrt (w q * w ℓ) else 0) else 0) ≤
      ∑ p ∈ J_small, (1 / (p.1 : ℝ)) *
        ((Q_z.filter (fun q ↦ q ∣ (p.1 - 1) * (p.1 + 1))).card : ℝ) ^ 2 := by
    have hinner : ∀ q ∈ Q_z, ∀ ℓ ∈ Q_z,
        (if q ≠ ℓ then ∑ p ∈ J_small,
          (if q ∣ (p.1 - 1) * (p.1 + 1) ∧ ℓ ∣ (p.1 - 1) * (p.1 + 1) then
            (1 / (p.1 : ℝ)) * Real.sqrt (w q * w ℓ) else 0) else 0) ≤
        ∑ p ∈ J_small,
          (if q ∣ (p.1 - 1) * (p.1 + 1) ∧ ℓ ∣ (p.1 - 1) * (p.1 + 1) then
            (1 / (p.1 : ℝ)) else 0) := by
      intro q _ ℓ _
      split_ifs
      · refine Finset.sum_le_sum fun p _ ↦ ?_
        split_ifs
        · exact mul_le_of_le_one_right (by positivity)
            (Real.sqrt_le_one.mpr ((mul_le_mul (hw_le1 q) (hw_le1 ℓ) (hw_nn ℓ) zero_le_one).trans_eq
              (one_mul 1)))
        · exact le_rfl
      · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    calc ∑ q ∈ Q_z, ∑ ℓ ∈ Q_z, _
        ≤ ∑ q ∈ Q_z, ∑ ℓ ∈ Q_z, ∑ p ∈ J_small,
            (if q ∣ (p.1 - 1) * (p.1 + 1) ∧ ℓ ∣ (p.1 - 1) * (p.1 + 1) then
              (1 / (p.1 : ℝ)) else 0) :=
          Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun ℓ hℓ ↦ hinner q hq ℓ hℓ
      _ = ∑ p ∈ J_small, ∑ q ∈ Q_z, ∑ ℓ ∈ Q_z,
            (if q ∣ (p.1 - 1) * (p.1 + 1) ∧ ℓ ∣ (p.1 - 1) * (p.1 + 1) then
              (1 / (p.1 : ℝ)) else 0) := by
          simp_rw [Finset.sum_comm (s := Q_z) (t := J_small)]
      _ = ∑ p ∈ J_small, (1 / (p.1 : ℝ)) *
            ((Q_z.filter (fun q ↦ q ∣ (p.1 - 1) * (p.1 + 1))).card : ℝ) ^ 2 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          have hcard : ∀ (P : ℕ → Prop) [DecidablePred P],
              (∑ q ∈ Q_z, ∑ ℓ ∈ Q_z, (if P q ∧ P ℓ then (1 / (p.1 : ℝ)) else 0)) =
              (1 / (p.1 : ℝ)) * ((Q_z.filter P).card : ℝ) ^ 2 := by
            intro P _
            have h1 : ∀ q ∈ Q_z, (∑ ℓ ∈ Q_z, if P q ∧ P ℓ then (1 / (p.1 : ℝ)) else 0) =
                if P q then ((Q_z.filter P).card : ℝ) * (1 / (p.1 : ℝ)) else 0 := by
              intro q _
              by_cases hqP : P q
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd hqP h]
                calc ∑ ℓ ∈ Q_z, (if P q ∧ P ℓ then (1 / (p.1 : ℝ)) else 0)
                    = ∑ ℓ ∈ Q_z, (if P ℓ then (1 / (p.1 : ℝ)) else 0) :=
                      Finset.sum_congr rfl fun ℓ _ ↦ by simp [hqP]
                  _ = ∑ _ℓ ∈ Q_z.filter P, (1 / (p.1 : ℝ)) := (Finset.sum_filter _ _).symm
                  _ = ((Q_z.filter P).card : ℝ) * (1 / (p.1 : ℝ)) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqP]
                exact Finset.sum_eq_zero fun ℓ _ ↦
                  ite_eq_right_iff.mpr fun h ↦ absurd h.1 hqP
            rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            ring
          exact hcard (fun q ↦ q ∣ (p.1 - 1) * (p.1 + 1))
  have hκ_bound : ∀ p ∈ J_small,
      (Q_z.filter (fun q ↦ q ∣ (p.1 - 1) * (p.1 + 1))).card ≤ 80 := by
    intro p hp
    let S_p := Q_z.filter (fun q ↦ q ∣ (p.1 - 1) * (p.1 + 1))
    by_cases hS : S_p.card = 0
    · change S_p.card ≤ 80; omega
    · have hp2 : 2 ≤ p.1 := Nat.two_le_of_mem_primesLE p.2
      have hpos : 0 < (p.1 - 1) * (p.1 + 1) := by
        have hp1 : 0 < p.1 - 1 := by omega
        positivity
      have hprod_dvd : (∏ q ∈ S_p, q) ∣ (p.1 - 1) * (p.1 + 1) := by
        refine Finset.prod_primes_dvd ((p.1 - 1) * (p.1 + 1)) ?_ ?_
        · intro q hq
          exact (Nat.prime_of_mem_primesLE
            (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).prime
        · intro q hq; exact (Finset.mem_filter.mp hq).2
      have hprod_le : (∏ q ∈ S_p, (q : ℝ)) ≤ (cutoffQ x) ^ 8 := by
        have h1 : ∏ q ∈ S_p, q ≤ (p.1 - 1) * (p.1 + 1) := Nat.le_of_dvd hpos hprod_dvd
        have h2 : (∏ q ∈ S_p, (q : ℝ)) ≤ ((p.1 - 1 : ℕ) * (p.1 + 1 : ℕ) : ℝ) := by
          simpa using (Nat.cast_le (α := ℝ).mpr h1)
        have hpQ4 : (p.1 : ℝ) ≤ (cutoffQ x) ^ 4 := (Finset.mem_filter.mp hp).2
        have h3 : ((p.1 - 1 : ℕ) * (p.1 + 1 : ℕ) : ℝ) ≤ (p.1 : ℝ) ^ 2 := by
          have hlt : (p.1 - 1) * (p.1 + 1) ≤ p.1 ^ 2 := by
            zify [show 1 ≤ p.1 by omega]; nlinarith
          exact_mod_cast hlt
        have h4 : (p.1 : ℝ) ^ 2 ≤ ((cutoffQ x) ^ 4) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hpQ4 2
        linarith [show ((cutoffQ x) ^ 4) ^ 2 = (cutoffQ x) ^ 8 by ring]
      have hz_pow_le : (cutoffZ x) ^ S_p.card ≤ ∏ q ∈ S_p, (q : ℝ) := by
        calc (cutoffZ x) ^ S_p.card = ∏ _q ∈ S_p, cutoffZ x := by rw [Finset.prod_const]
          _ ≤ ∏ q ∈ S_p, (q : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by linarith)
              (fun q hq ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.2)
      have hpow_le : (cutoffZ x) ^ S_p.card ≤ (cutoffQ x) ^ 8 := hz_pow_le.trans hprod_le
      have hlog_le : (S_p.card : ℝ) * Real.log (cutoffZ x) ≤ 8 * Real.log (cutoffQ x) := by
        have h1 := Real.log_le_log (pow_pos (by linarith) _) hpow_le
        rwa [Real.log_pow, Real.log_pow] at h1
      have hlogQ_eq : Real.log (cutoffQ x) = 5 * Real.iterLog 3 x := by
        rw [cutoffQ_def, Real.log_pow, Real.iterLog_succ 2 x]; norm_num
      have hlogZ_gt : (1 / 2 : ℝ) * Real.iterLog 3 x < Real.log (cutoffZ x) :=
        (lt_div_iff₀ hl3_pos).mp hlogz_gt
      have hcard_r : (S_p.card : ℝ) * ((1 / 2 : ℝ) * Real.iterLog 3 x) ≤
          40 * Real.iterLog 3 x := by
        nlinarith [show (0 : ℝ) ≤ S_p.card by positivity]
      have hle80 : (S_p.card : ℝ) ≤ 80 := by nlinarith
      change S_p.card ≤ 80
      exact_mod_cast hle80
  let J_pos := J_small.filter (fun p ↦ 0 < (Q_z.filter (fun q ↦ q ∣ (p.1 - 1) * (p.1 + 1))).card)
  have hmert_diff : ∑ p ∈ J_pos, (1 / (p.1 : ℝ)) ≤ 110 := by
    have hsub : J_pos.image Subtype.val ⊆
        Nat.primesLE ⌊(cutoffQ x) ^ 4⌋₊ \ Nat.primesLE ⌊cutoffZ x / 2⌋₊ := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨⟨p', hp'LE⟩, hp'flt, rfl⟩
      rcases Finset.mem_filter.mp hp'flt with ⟨hp'sm, hκpos⟩
      rcases Finset.card_pos.mp hκpos with ⟨q, hqSp⟩
      have hqQz := (Finset.mem_filter.mp hqSp).1
      have hqdvd := (Finset.mem_filter.mp hqSp).2
      have hq_pr := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hqQz).1
      have hqz_le := (Finset.mem_filter.mp hqQz).2.2
      have hp2 : 2 ≤ p' := Nat.two_le_of_mem_primesLE hp'LE
      have hqp : q ≤ p' + 1 := by
        rcases hq_pr.dvd_mul.mp hqdvd with h1 | h2
        · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hp2) h1).trans (by omega)
        · exact Nat.le_of_dvd (Nat.succ_pos _) h2
      have hz_le_p : cutoffZ x - 1 ≤ (p' : ℝ) := by
        have : (q : ℝ) ≤ (p' : ℝ) + 1 := by exact_mod_cast hqp
        linarith
      have hpQ4 : (p' : ℝ) ≤ (cutoffQ x) ^ 4 := (Finset.mem_filter.mp hp'sm).2
      refine Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hpQ4,
        Nat.prime_of_mem_primesLE hp'LE⟩, fun hmem ↦ ?_⟩
      have hle := (Nat.cast_le (α := ℝ).mpr (Nat.le_of_mem_primesLE hmem)).trans
        (Nat.floor_le (by positivity))
      linarith
    have hz2_le_Q4 : cutoffZ x / 2 ≤ (cutoffQ x) ^ 4 := by
      have hQ1 : 1 ≤ cutoffQ x := by
        have : 1 ≤ cutoffZ x := by linarith
        linarith
      exact (by linarith : cutoffZ x / 2 ≤ cutoffZ x).trans
        (hZ_le_Q.trans (le_self_pow₀ hQ1 (by omega)))
    have hsub_pr : Nat.primesLE ⌊cutoffZ x / 2⌋₊ ⊆ Nat.primesLE ⌊(cutoffQ x) ^ 4⌋₊ := by
      intro p hp
      have h1 := Nat.mem_primesLE.mp hp
      refine Nat.mem_primesLE.mpr ⟨h1.1.trans (Nat.floor_mono hz2_le_Q4), h1.2⟩
    have hsum_eq : ∑ p ∈ J_pos, (1 / (p.1 : ℝ)) =
        ∑ p ∈ J_pos.image Subtype.val, (1 / (p : ℝ)) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    have hm_diff : ∑ p ∈ Nat.primesLE ⌊(cutoffQ x) ^ 4⌋₊ \ Nat.primesLE ⌊cutoffZ x / 2⌋₊,
        (1 / (p : ℝ)) =
        EulerProduct.mertensSecondSum ((cutoffQ x) ^ 4) -
          EulerProduct.mertensSecondSum (cutoffZ x / 2) := by
      rw [EulerProduct.mertensSecondSum_eq, EulerProduct.mertensSecondSum_eq,
        Finset.sum_sdiff_eq_sub hsub_pr]
    have hQ4_ge2 : 2 ≤ (cutoffQ x) ^ 4 := by
      have : 2 ≤ cutoffQ x := by linarith
      exact this.trans (le_self_pow₀ (by linarith) (by omega))
    have hz2_ge2 : 2 ≤ cutoffZ x / 2 := by linarith
    have hmm1 := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hQ4_ge2
    have hmm2 := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hz2_ge2
    have hlogQ_eq : Real.log (cutoffQ x) = 5 * Real.iterLog 3 x := by
      rw [cutoffQ_def, Real.log_pow, Real.iterLog_succ 2 x]; norm_num
    have hlogQ4_eq : Real.log ((cutoffQ x) ^ 4) = 20 * Real.iterLog 3 x := by
      rw [Real.log_pow, hlogQ_eq]; push_cast; ring
    have hlogz2_gt : (1 / 4 : ℝ) * Real.iterLog 3 x ≤ Real.log (cutoffZ x / 2) := by
      rw [Real.log_div hz_pos.ne' (by norm_num)]
      have hlogz_gt' : (1 / 2 : ℝ) * Real.iterLog 3 x < Real.log (cutoffZ x) :=
        (lt_div_iff₀ hl3_pos).mp hlogz_gt
      linarith [Real.log_two_le_one]
    have hll_diff : Real.log (Real.log ((cutoffQ x) ^ 4)) -
        Real.log (Real.log (cutoffZ x / 2)) ≤ 80 := by
      rw [hlogQ4_eq]
      have h1 : Real.log ((1 / 4 : ℝ) * Real.iterLog 3 x) ≤
          Real.log (Real.log (cutoffZ x / 2)) :=
        Real.log_le_log (by positivity) hlogz2_gt
      have h2 : Real.log (20 * Real.iterLog 3 x) - Real.log ((1 / 4 : ℝ) * Real.iterLog 3 x) =
          Real.log 80 := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1; field_simp; norm_num
      have h3 : Real.log 80 ≤ 80 :=
        (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      linarith
    have hinv1 : 15 / Real.log ((cutoffQ x) ^ 4) ≤ 15 := by
      rw [hlogQ4_eq]
      exact div_le_self (by norm_num) (by linarith)
    have hinv2 : 15 / Real.log (cutoffZ x / 2) ≤ 15 :=
      div_le_self (by norm_num) (by linarith)
    calc ∑ p ∈ J_pos, (1 / (p.1 : ℝ))
        = ∑ p ∈ J_pos.image Subtype.val, (1 / (p : ℝ)) := hsum_eq
      _ ≤ ∑ p ∈ Nat.primesLE ⌊(cutoffQ x) ^ 4⌋₊ \ Nat.primesLE ⌊cutoffZ x / 2⌋₊,
            (1 / (p : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
      _ = EulerProduct.mertensSecondSum ((cutoffQ x) ^ 4) -
            EulerProduct.mertensSecondSum (cutoffZ x / 2) := hm_diff
      _ ≤ 110 := by linarith [(abs_le.mp hmm1).2, (abs_le.mp hmm2).1]
  calc (∑ q ∈ Q_z, ∑ ℓ ∈ Q_z, if q ≠ ℓ then
        ∑ p ∈ J_small, (if q ∣ (p.1 - 1) * (p.1 + 1) ∧ ℓ ∣ (p.1 - 1) * (p.1 + 1) then
          (1 / (p.1 : ℝ)) * Real.sqrt (w q * w ℓ) else 0) else 0)
      ≤ ∑ p ∈ J_small, (1 / (p.1 : ℝ)) *
          ((Q_z.filter (fun q ↦ q ∣ (p.1 - 1) * (p.1 + 1))).card : ℝ) ^ 2 := hle_sum
    _ = ∑ p ∈ J_pos, (1 / (p.1 : ℝ)) *
          ((Q_z.filter (fun q ↦ q ∣ (p.1 - 1) * (p.1 + 1))).card : ℝ) ^ 2 := by
        refine (Finset.sum_filter_of_ne (s := J_small)
          (p := fun p ↦ 0 < (Q_z.filter (fun q ↦ q ∣ (p.1 - 1) * (p.1 + 1))).card)
          fun p _ h0 ↦ Nat.pos_of_ne_zero fun hc ↦ h0 (by simp [hc])).symm
    _ ≤ ∑ p ∈ J_pos, (1 / (p.1 : ℝ)) * 6400 := by
        refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hκ : ((Q_z.filter (fun q ↦ q ∣ (p.1 - 1) * (p.1 + 1))).card : ℝ) ≤ 80 := by
          exact_mod_cast hκ_bound p (Finset.mem_filter.mp hp).1
        nlinarith
    _ = (∑ p ∈ J_pos, (1 / (p.1 : ℝ))) * 6400 := by rw [← Finset.sum_mul]
    _ ≤ 110 * 6400 := mul_le_mul_of_nonneg_right hmert_diff (by norm_num)
    _ ≤ 800000 := by norm_num

private lemma sum_large_primes_crt_pair_le {x C_crt : ℝ} (hY_gt : 2 < cutoffY x)
    (hxCRT : ∀ (q ℓ : ℕ), q.Prime → ℓ.Prime → q ≠ ℓ →
      (q : ℝ) ≤ cutoffQ x → (ℓ : ℝ) ≤ cutoffQ x → ∀ (b : ℤ),
        ∑ p ∈ (Nat.primesMod (q * ℓ) b (cutoffY x)).filter
          (fun p : ℕ ↦ (cutoffQ x) ^ 4 < (p : ℝ)), (1 / (p : ℝ)) ≤
          C_crt * Real.iterLog 2 x / ((q : ℝ) * (ℓ : ℝ)))
    {q ℓ : ℕ} (hq_pr : q.Prime) (hℓ_pr : ℓ.Prime) (hne : q ≠ ℓ)
    (hqQ : (q : ℝ) ≤ cutoffQ x) (hℓQ : (ℓ : ℝ) ≤ cutoffQ x) :
    (∑ p ∈ Finset.univ.filter (fun p : ↥(Nat.primesLE ⌊cutoffY x⌋₊) ↦
        (cutoffQ x) ^ 4 < (p.1 : ℝ)),
      (if q ∣ (p.1 - 1) * (p.1 + 1) ∧ ℓ ∣ (p.1 - 1) * (p.1 + 1) then
        (1 / (p.1 : ℝ)) else 0)) ≤
      4 * C_crt * Real.iterLog 2 x / ((q : ℝ) * (ℓ : ℝ)) := by
  let J_large := Finset.univ.filter (fun p : ↥(Nat.primesLE ⌊cutoffY x⌋₊) ↦
    (cutoffQ x) ^ 4 < (p.1 : ℝ))
  have hcop : Nat.Coprime q ℓ := (Nat.coprime_primes hq_pr hℓ_pr).mpr hne
  have hcrt_cls : ∀ ε₁ ε₂ : ℤ, ∃ b : ℤ,
      (b ≡ ε₁ [ZMOD (q : ℤ)]) ∧ (b ≡ ε₂ [ZMOD (ℓ : ℤ)]) := fun ε₁ ε₂ ↦ by
    refine ⟨ε₁ + (ε₂ - ε₁) * Int.gcdA q ℓ * q, ?_, ?_⟩
    · refine Int.ModEq.symm (Int.modEq_iff_dvd.mpr ?_)
      refine ⟨(ε₂ - ε₁) * Int.gcdA q ℓ, by ring⟩
    · refine Int.ModEq.symm (Int.modEq_iff_dvd.mpr ?_)
      have hbez := Int.gcd_eq_gcd_ab (q : ℤ) (ℓ : ℤ)
      have hgcd1 : Int.gcd (q : ℤ) (ℓ : ℤ) = 1 := by simpa using hcop
      rw [hgcd1, Nat.cast_one] at hbez
      refine ⟨(ε₁ - ε₂) * Int.gcdB q ℓ, ?_⟩
      linear_combination (ε₁ - ε₂) * hbez
  obtain ⟨b₁₁, hb₁₁_q, hb₁₁_ℓ⟩ := hcrt_cls 1 1
  obtain ⟨b₁₂, hb₁₂_q, hb₁₂_ℓ⟩ := hcrt_cls 1 (-1)
  obtain ⟨b₂₁, hb₂₁_q, hb₂₁_ℓ⟩ := hcrt_cls (-1) 1
  obtain ⟨b₂₂, hb₂₂_q, hb₂₂_ℓ⟩ := hcrt_cls (-1) (-1)
  let F := fun b : ℤ ↦
    (Nat.primesMod (q * ℓ) b (cutoffY x)).filter (fun p : ℕ ↦ (cutoffQ x) ^ 4 < (p : ℝ))
  have hmod_class : ∀ p ∈ J_large,
      q ∣ (p.1 - 1) * (p.1 + 1) ∧ ℓ ∣ (p.1 - 1) * (p.1 + 1) →
      p.1 ∈ F b₁₁ ∨ p.1 ∈ F b₁₂ ∨ p.1 ∈ F b₂₁ ∨ p.1 ∈ F b₂₂ := by
    intro p hp ⟨hdq, hdℓ⟩
    have hp_mem : p.1 ∈ Nat.primesLE ⌊cutoffY x⌋₊ := p.2
    have hp_pr : p.1.Prime := Nat.prime_of_mem_primesLE hp_mem
    have hp_le : (p.1 : ℝ) ≤ cutoffY x :=
      (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp_mem)).trans
        (Nat.floor_le (by linarith))
    have hp_gt : (cutoffQ x) ^ 4 < (p.1 : ℝ) := (Finset.mem_filter.mp hp).2
    have hp2 : 2 ≤ p.1 := hp_pr.two_le
    have hsign : ∀ r : ℕ, r.Prime → r ∣ (p.1 - 1) * (p.1 + 1) →
        ((p.1 : ℤ) ≡ 1 [ZMOD (r : ℤ)]) ∨ ((p.1 : ℤ) ≡ -1 [ZMOD (r : ℤ)]) := by
      intro r hr hdr
      rcases hr.dvd_mul.mp hdr with h1 | h2
      · left
        have hd : (r : ℤ) ∣ (p.1 : ℤ) - 1 := by
          have hz := Int.natCast_dvd_natCast.mpr h1
          rwa [Nat.cast_sub (by omega), Nat.cast_one] at hz
        exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr hd)
      · right
        have hd : (r : ℤ) ∣ (-1 : ℤ) - (p.1 : ℤ) := by
          have hz := Int.natCast_dvd_natCast.mpr h2
          simpa [show (-1 : ℤ) - (p.1 : ℤ) = -((p.1 + 1 : ℕ) : ℤ) by push_cast; ring]
            using hz.neg_right
        exact Int.modEq_iff_dvd.mpr hd
    have hmemF : ∀ b : ℤ, ((p.1 : ℤ) ≡ b [ZMOD (q : ℤ)]) →
        ((p.1 : ℤ) ≡ b [ZMOD (ℓ : ℤ)]) → p.1 ∈ F b := fun b hbq hbℓ ↦ by
      refine Finset.mem_filter.mpr ⟨Nat.mem_primesMod_iff.mpr ⟨hp_pr, hp_le, ?_⟩, hp_gt⟩
      have hmul : ((p.1 : ℤ) ≡ b [ZMOD ((q * ℓ : ℕ) : ℤ)]) := by
        push_cast
        exact (Int.modEq_iff_dvd.mpr
          ((Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd
            (Int.modEq_iff_dvd.mp hbq.symm) (Int.modEq_iff_dvd.mp hbℓ.symm))).symm
      exact hmul
    rcases hsign q hq_pr hdq with hq1 | hq2 <;> rcases hsign ℓ hℓ_pr hdℓ with hℓ1 | hℓ2
    · left; exact hmemF b₁₁ (hq1.trans hb₁₁_q.symm) (hℓ1.trans hb₁₁_ℓ.symm)
    · right; left; exact hmemF b₁₂ (hq1.trans hb₁₂_q.symm) (hℓ2.trans hb₁₂_ℓ.symm)
    · right; right; left; exact hmemF b₂₁ (hq2.trans hb₂₁_q.symm) (hℓ1.trans hb₂₁_ℓ.symm)
    · right; right; right; exact hmemF b₂₂ (hq2.trans hb₂₂_q.symm) (hℓ2.trans hb₂₂_ℓ.symm)
  have hsum_le_F : (∑ p ∈ J_large,
      (if q ∣ (p.1 - 1) * (p.1 + 1) ∧ ℓ ∣ (p.1 - 1) * (p.1 + 1) then
        (1 / (p.1 : ℝ)) else 0)) ≤
      (∑ p ∈ F b₁₁, (1 / (p : ℝ))) + (∑ p ∈ F b₁₂, (1 / (p : ℝ))) +
        (∑ p ∈ F b₂₁, (1 / (p : ℝ))) + (∑ p ∈ F b₂₂, (1 / (p : ℝ))) := by
    have hsub1 : (J_large.filter (fun p ↦ q ∣ (p.1 - 1) * (p.1 + 1) ∧
        ℓ ∣ (p.1 - 1) * (p.1 + 1))).image Subtype.val ⊆
        F b₁₁ ∪ F b₁₂ ∪ F b₂₁ ∪ F b₂₂ := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
      rcases Finset.mem_filter.mp hp' with ⟨hpL, hd⟩
      rcases hmod_class p' hpL hd with h | h | h | h <;> simp [h]
    have hunion_le : ∀ s₁ s₂ : Finset ℕ,
        ∑ p ∈ s₁ ∪ s₂, (1 / (p : ℝ)) ≤
          (∑ p ∈ s₁, (1 / (p : ℝ))) + (∑ p ∈ s₂, (1 / (p : ℝ))) := fun s₁ s₂ ↦ by
      have hnn : 0 ≤ ∑ p ∈ s₁ ∩ s₂, (1 / (p : ℝ)) := Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith [Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := fun p : ℕ ↦ (1 / (p : ℝ)))]
    calc ∑ p ∈ J_large,
          (if q ∣ (p.1 - 1) * (p.1 + 1) ∧ ℓ ∣ (p.1 - 1) * (p.1 + 1) then
            (1 / (p.1 : ℝ)) else 0)
        = ∑ p ∈ J_large.filter (fun p ↦ q ∣ (p.1 - 1) * (p.1 + 1) ∧
            ℓ ∣ (p.1 - 1) * (p.1 + 1)), (1 / (p.1 : ℝ)) :=
          (Finset.sum_filter _ _).symm
      _ = ∑ p ∈ (J_large.filter (fun p ↦ q ∣ (p.1 - 1) * (p.1 + 1) ∧
            ℓ ∣ (p.1 - 1) * (p.1 + 1))).image Subtype.val, (1 / (p : ℝ)) := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
      _ ≤ ∑ p ∈ F b₁₁ ∪ F b₁₂ ∪ F b₂₁ ∪ F b₂₂, (1 / (p : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ ↦ by positivity)
      _ ≤ (∑ p ∈ F b₁₁, (1 / (p : ℝ))) + (∑ p ∈ F b₁₂, (1 / (p : ℝ))) +
            (∑ p ∈ F b₂₁, (1 / (p : ℝ))) + (∑ p ∈ F b₂₂, (1 / (p : ℝ))) := by
          have h1 := hunion_le (F b₁₁ ∪ F b₁₂ ∪ F b₂₁) (F b₂₂)
          have h2 := hunion_le (F b₁₁ ∪ F b₁₂) (F b₂₁)
          have h3 := hunion_le (F b₁₁) (F b₁₂)
          linarith
  have hb1 := hxCRT q ℓ hq_pr hℓ_pr hne hqQ hℓQ b₁₁
  have hb2 := hxCRT q ℓ hq_pr hℓ_pr hne hqQ hℓQ b₁₂
  have hb3 := hxCRT q ℓ hq_pr hℓ_pr hne hqQ hℓQ b₂₁
  have hb4 := hxCRT q ℓ hq_pr hℓ_pr hne hqQ hℓQ b₂₂
  have h4sum : C_crt * Real.iterLog 2 x / ((q : ℝ) * (ℓ : ℝ)) +
      C_crt * Real.iterLog 2 x / ((q : ℝ) * (ℓ : ℝ)) +
      C_crt * Real.iterLog 2 x / ((q : ℝ) * (ℓ : ℝ)) +
      C_crt * Real.iterLog 2 x / ((q : ℝ) * (ℓ : ℝ)) =
      4 * C_crt * Real.iterLog 2 x / ((q : ℝ) * (ℓ : ℝ)) := by ring
  linarith

private lemma sum_sqrt_weight_div_le {x C_p : ℝ} (hC_p : 0 < C_p)
    (hlogz_gt : 1 / 2 < Real.log (cutoffZ x) / Real.iterLog 3 x)
    (hl2_m0 : max (Real.exp 1 / C_p) (4 / C_p) ≤ Real.iterLog 2 x)
    (hl2_big : max 4 (C_p ^ (1 / 4 : ℝ) + 2) < Real.iterLog 2 x)
    (hl3_ge4 : 2 * |Real.log C_p| + 4 ≤ Real.iterLog 3 x)
    (hl3_big : 1 / Real.sqrt C_p + 2 < Real.iterLog 3 x)
    (hl4_ge : |Real.log C_p| + 1 ≤ Real.iterLog 4 x)
    (hz_gt4 : 4 < cutoffZ x) :
    ∑ q ∈ (Nat.primesLE ⌊cutoffQ x⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ)),
      Real.sqrt (min 1 (C_p * Real.iterLog 2 x / (q : ℝ))) / (q : ℝ) ≤
      256 * (Real.iterLog 4 x / Real.iterLog 3 x) := by
  let Q_z := (Nat.primesLE ⌊cutoffQ x⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ))
  let w : ℕ → ℝ := fun q ↦ min 1 (C_p * Real.iterLog 2 x / (q : ℝ))
  have hl3_ge_four : 4 ≤ Real.iterLog 3 x := by
    have : 0 ≤ |Real.log C_p| := abs_nonneg _
    linarith
  have hl3_pos : 0 < Real.iterLog 3 x := by linarith
  have hl4_ge1 : 1 ≤ Real.iterLog 4 x := by
    have : 0 ≤ |Real.log C_p| := abs_nonneg _
    linarith
  have hl2_pos : 0 < Real.iterLog 2 x := by
    have : 4 < Real.iterLog 2 x := lt_of_le_of_lt (le_max_left _ _) hl2_big
    linarith
  have hz_pos : 0 < cutoffZ x := by linarith
  let M₀ : ℝ := C_p * Real.iterLog 2 x
  have hM₀_ge_exp : Real.exp 1 ≤ M₀ := by
    have h1 : Real.exp 1 / C_p ≤ Real.iterLog 2 x := le_trans (le_max_left _ _) hl2_m0
    exact (div_le_iff₀' hC_p).mp h1
  have hM₀_ge4 : 4 ≤ M₀ := by
    have h1 : 4 / C_p ≤ Real.iterLog 2 x := le_trans (le_max_right _ _) hl2_m0
    exact (div_le_iff₀' hC_p).mp h1
  have hM₀_pos : 0 < M₀ := by linarith
  have hZ_le_M₀ : cutoffZ x ≤ M₀ := by
    rw [cutoffZ_def, div_le_iff₀ (pow_pos hl3_pos 2)]
    have h1 : 1 / Real.sqrt C_p < Real.iterLog 3 x :=
      lt_of_le_of_lt (by linarith) hl3_big
    have h2 : (1 / Real.sqrt C_p) ^ 2 ≤ (Real.iterLog 3 x) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1.le 2
    have h3 : (1 / Real.sqrt C_p) ^ 2 = 1 / C_p := by
      rw [div_pow, one_pow, Real.sq_sqrt hC_p.le]
    rw [h3, one_div_le hC_p (pow_pos hl3_pos 2)] at h2
    have h4 : 1 ≤ C_p * (Real.iterLog 3 x) ^ 2 := (div_le_iff₀ (pow_pos hl3_pos 2)).mp h2
    nlinarith
  have hM₀_le_Q : M₀ ≤ cutoffQ x := by
    rw [cutoffQ_def]
    have h1 : C_p ^ (1 / 4 : ℝ) ≤ Real.iterLog 2 x :=
      le_of_lt (lt_of_le_of_lt (le_trans (by linarith) (le_max_right _ _)) hl2_big)
    have h2 : (C_p ^ (1 / 4 : ℝ)) ^ 4 ≤ (Real.iterLog 2 x) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h1 4
    have h3 : (C_p ^ (1 / 4 : ℝ)) ^ 4 = C_p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hC_p.le]; norm_num
    rw [h3] at h2
    have heq : (Real.iterLog 2 x) ^ 5 = (Real.iterLog 2 x) ^ 4 * Real.iterLog 2 x := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right h2 hl2_pos.le
  let Q_lo := Q_z.filter (fun q : ℕ ↦ (q : ℝ) ≤ M₀)
  let Q_hi := Q_z.filter (fun q : ℕ ↦ M₀ < (q : ℝ))
  have hsum_Q : ∑ q ∈ Q_z, Real.sqrt (w q) / (q : ℝ) =
      (∑ q ∈ Q_lo, Real.sqrt (w q) / (q : ℝ)) +
        (∑ q ∈ Q_hi, Real.sqrt (w q) / (q : ℝ)) := by
    have hdisj : Disjoint Q_lo Q_hi := Finset.disjoint_filter.mpr fun q _ h1 h2 ↦ by linarith
    have hunion : Q_lo ∪ Q_hi = Q_z := by
      ext q; simp only [Finset.mem_union, Finset.mem_filter, Q_lo, Q_hi]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hq
        rcases le_or_gt (q : ℝ) M₀ with hle | hgt
        · exact Or.inl ⟨hq, hle⟩
        · exact Or.inr ⟨hq, hgt⟩
    rw [← hunion, Finset.sum_union hdisj]
  have hlogM₀_eq : Real.log M₀ = Real.log C_p + Real.iterLog 3 x := by
    rw [show M₀ = C_p * Real.iterLog 2 x by rfl, Real.log_mul hC_p.ne' hl2_pos.ne',
      ← Real.iterLog_succ 2 x]
  have hlogM₀_ge : (1 / 2 : ℝ) * Real.iterLog 3 x ≤ Real.log M₀ := by
    have h1 := neg_le_abs (Real.log C_p)
    linarith
  have hlogz2_ge : (1 / 4 : ℝ) * Real.iterLog 3 x ≤ Real.log (cutoffZ x / 2) := by
    rw [Real.log_div hz_pos.ne' (by norm_num)]
    have hlogz_gt' : (1 / 2 : ℝ) * Real.iterLog 3 x < Real.log (cutoffZ x) :=
      (lt_div_iff₀ hl3_pos).mp hlogz_gt
    linarith [Real.log_two_le_one]
  have hQ_lo_le : ∑ q ∈ Q_lo, Real.sqrt (w q) / (q : ℝ) ≤
      136 * (Real.iterLog 4 x / Real.iterLog 3 x) := by
    have hsub_lo : Q_lo ⊆ Nat.primesLE ⌊M₀⌋₊ \ Nat.primesLE ⌊cutoffZ x / 2⌋₊ := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqz, hqM⟩
      have hqz' := Finset.mem_filter.mp hqz
      have hq_pr := Nat.prime_of_mem_primesLE hqz'.1
      refine Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hqM, hq_pr⟩, fun hmem ↦ ?_⟩
      have hle := (Nat.cast_le (α := ℝ).mpr (Nat.le_of_mem_primesLE hmem)).trans
        (Nat.floor_le (by positivity))
      linarith [hqz'.2.2]
    have hz2_le_M₀ : cutoffZ x / 2 ≤ M₀ := by linarith
    have hsub_pr : Nat.primesLE ⌊cutoffZ x / 2⌋₊ ⊆ Nat.primesLE ⌊M₀⌋₊ := fun q hq ↦ by
      have h1 := Nat.mem_primesLE.mp hq
      exact Nat.mem_primesLE.mpr ⟨h1.1.trans (Nat.floor_mono hz2_le_M₀), h1.2⟩
    have hle_inv : ∑ q ∈ Q_lo, Real.sqrt (w q) / (q : ℝ) ≤
        ∑ q ∈ Q_lo, (1 / (q : ℝ)) := by
      refine Finset.sum_le_sum fun q _ ↦ ?_
      exact div_le_div_of_nonneg_right
        (Real.sqrt_le_one.mpr (min_le_left _ _)) (Nat.cast_nonneg q)
    have hm_diff : ∑ q ∈ Nat.primesLE ⌊M₀⌋₊ \ Nat.primesLE ⌊cutoffZ x / 2⌋₊,
        (1 / (q : ℝ)) =
        EulerProduct.mertensSecondSum M₀ -
          EulerProduct.mertensSecondSum (cutoffZ x / 2) := by
      rw [EulerProduct.mertensSecondSum_eq, EulerProduct.mertensSecondSum_eq,
        Finset.sum_sdiff_eq_sub hsub_pr]
    have hz2_ge2 : 2 ≤ cutoffZ x / 2 := by linarith
    have hM₀_ge2 : 2 ≤ M₀ := by linarith
    have hmm1 := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hM₀_ge2
    have hmm2 := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hz2_ge2
    have hlog_z2_pos : 0 < Real.log (cutoffZ x / 2) := by linarith
    have hlogM₀_pos : 0 < Real.log M₀ := by linarith
    have hll_diff : Real.log (Real.log M₀) - Real.log (Real.log (cutoffZ x / 2)) ≤
        16 * (Real.iterLog 4 x / Real.iterLog 3 x) := by
      have h1 : Real.log (Real.log M₀) - Real.log (Real.log (cutoffZ x / 2)) ≤
          (Real.log M₀ - Real.log (cutoffZ x / 2)) / Real.log (cutoffZ x / 2) := by
        rw [← Real.log_div hlogM₀_pos.ne' hlog_z2_pos.ne']
        have h2 := Real.log_le_sub_one_of_pos (div_pos hlogM₀_pos hlog_z2_pos)
        refine h2.trans_eq ?_
        field_simp
      have hnum : Real.log M₀ - Real.log (cutoffZ x / 2) ≤ 4 * Real.iterLog 4 x := by
        rw [hlogM₀_eq, Real.log_div hz_pos.ne' (by norm_num), cutoffZ_def,
          Real.log_div hl2_pos.ne' (pow_ne_zero 2 hl3_pos.ne'), Real.log_pow,
          ← Real.iterLog_succ 2 x, ← Real.iterLog_succ 3 x]
        have hlog2 : Real.log 2 ≤ 1 := Real.log_two_le_one
        have hlogC : Real.log C_p ≤ |Real.log C_p| := le_abs_self _
        push_cast
        linarith
      calc Real.log (Real.log M₀) - Real.log (Real.log (cutoffZ x / 2))
          ≤ (Real.log M₀ - Real.log (cutoffZ x / 2)) / Real.log (cutoffZ x / 2) := h1
        _ ≤ (4 * Real.iterLog 4 x) / ((1 / 4 : ℝ) * Real.iterLog 3 x) :=
            div_le_div₀ (by positivity) hnum (by positivity) hlogz2_ge
        _ = 16 * (Real.iterLog 4 x / Real.iterLog 3 x) := by ring
    have hinv1 : 15 / Real.log M₀ ≤ 30 / Real.iterLog 3 x := by
      calc 15 / Real.log M₀ ≤ 15 / ((1 / 2 : ℝ) * Real.iterLog 3 x) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogM₀_ge
        _ = 30 / Real.iterLog 3 x := by ring
    have hinv2 : 15 / Real.log (cutoffZ x / 2) ≤ 60 / Real.iterLog 3 x := by
      calc 15 / Real.log (cutoffZ x / 2) ≤ 15 / ((1 / 4 : ℝ) * Real.iterLog 3 x) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogz2_ge
        _ = 60 / Real.iterLog 3 x := by ring
    have h90 : 90 / Real.iterLog 3 x ≤ 90 * (Real.iterLog 4 x / Real.iterLog 3 x) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hl3_pos.le
    have hinv_sum : 30 / Real.iterLog 3 x + 60 / Real.iterLog 3 x = 90 / Real.iterLog 3 x := by
      ring
    calc ∑ q ∈ Q_lo, Real.sqrt (w q) / (q : ℝ)
        ≤ ∑ q ∈ Q_lo, (1 / (q : ℝ)) := hle_inv
      _ ≤ ∑ q ∈ Nat.primesLE ⌊M₀⌋₊ \ Nat.primesLE ⌊cutoffZ x / 2⌋₊, (1 / (q : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_lo (fun _ _ _ ↦ by positivity)
      _ = EulerProduct.mertensSecondSum M₀ -
            EulerProduct.mertensSecondSum (cutoffZ x / 2) := hm_diff
      _ ≤ (Real.log (Real.log M₀) - Real.log (Real.log (cutoffZ x / 2))) +
            (15 / Real.log M₀ + 15 / Real.log (cutoffZ x / 2)) := by
          linarith [(abs_le.mp hmm1).2, (abs_le.mp hmm2).1]
      _ ≤ 16 * (Real.iterLog 4 x / Real.iterLog 3 x) +
            90 * (Real.iterLog 4 x / Real.iterLog 3 x) := by linarith
      _ ≤ 136 * (Real.iterLog 4 x / Real.iterLog 3 x) := by
          have : 0 ≤ Real.iterLog 4 x / Real.iterLog 3 x := by positivity
          linarith
  have hQ_hi_le : ∑ q ∈ Q_hi, Real.sqrt (w q) / (q : ℝ) ≤
      120 * (Real.iterLog 4 x / Real.iterLog 3 x) := by
    have hle_pt : ∀ q ∈ Q_hi, Real.sqrt (w q) / (q : ℝ) ≤
        Real.sqrt M₀ * (q : ℝ) ^ (-(3 / 2 : ℝ)) := by
      intro q hq
      have hq5 : (5 : ℝ) ≤ q := by
        exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1
      have hqpos : (0 : ℝ) < q := by positivity
      have hwq : w q ≤ M₀ / (q : ℝ) := min_le_right _ _
      have hsq : Real.sqrt (w q) ≤ Real.sqrt M₀ / Real.sqrt (q : ℝ) := by
        rw [← Real.sqrt_div hM₀_pos.le]
        exact Real.sqrt_le_sqrt hwq
      have hrpow : (q : ℝ) ^ (-(3 / 2 : ℝ)) = ((q : ℝ) * Real.sqrt (q : ℝ))⁻¹ := by
        rw [show -(3 / 2 : ℝ) = -(1 + 1 / 2 : ℝ) by norm_num, Real.rpow_neg hqpos.le,
          Real.rpow_add hqpos, Real.rpow_one, Real.sqrt_eq_rpow]
      calc Real.sqrt (w q) / (q : ℝ)
          ≤ (Real.sqrt M₀ / Real.sqrt (q : ℝ)) / (q : ℝ) :=
            div_le_div_of_nonneg_right hsq hqpos.le
        _ = Real.sqrt M₀ * ((q : ℝ) * Real.sqrt (q : ℝ))⁻¹ := by
            rw [div_div, mul_comm (Real.sqrt (q : ℝ)) (q : ℝ), div_eq_mul_inv]
        _ = Real.sqrt M₀ * (q : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [hrpow]
    have hsub_hi : Q_hi ⊆ (Nat.primesLE ⌊cutoffQ x⌋₊).filter (fun q : ℕ ↦ M₀ < (q : ℝ)) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqz, hqM⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqz).1, hqM⟩
    have hrpow_sum := sum_prime_rpow_neg_three_halves_le hM₀_ge_exp hM₀_le_Q
    have hmul_le : Real.sqrt M₀ * (60 / (Real.sqrt M₀ * Real.log M₀)) ≤
        120 * (Real.iterLog 4 x / Real.iterLog 3 x) := by
      have hsqM₀_ne : Real.sqrt M₀ ≠ 0 := (Real.sqrt_pos.mpr hM₀_pos).ne'
      have hcancel : Real.sqrt M₀ * (60 / (Real.sqrt M₀ * Real.log M₀)) = 60 / Real.log M₀ := by
        field_simp
      rw [hcancel]
      calc 60 / Real.log M₀ ≤ 60 / ((1 / 2 : ℝ) * Real.iterLog 3 x) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogM₀_ge
        _ = 120 / Real.iterLog 3 x := by ring
        _ ≤ 120 * (Real.iterLog 4 x / Real.iterLog 3 x) := by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right (by linarith) hl3_pos.le
    calc ∑ q ∈ Q_hi, Real.sqrt (w q) / (q : ℝ)
        ≤ ∑ q ∈ Q_hi, Real.sqrt M₀ * (q : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Finset.sum_le_sum hle_pt
      _ = Real.sqrt M₀ * ∑ q ∈ Q_hi, (q : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ Real.sqrt M₀ * ∑ q ∈ (Nat.primesLE ⌊cutoffQ x⌋₊).filter (fun q : ℕ ↦ M₀ < (q : ℝ)),
            (q : ℝ) ^ (-(3 / 2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_hi
            (fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ Real.sqrt M₀ * (60 / (Real.sqrt M₀ * Real.log M₀)) :=
          mul_le_mul_of_nonneg_left hrpow_sum (Real.sqrt_nonneg _)
      _ ≤ 120 * (Real.iterLog 4 x / Real.iterLog 3 x) := hmul_le
  rw [hsum_Q]; linarith

/-- **Off-diagonal covariance bound (`eq:mixedcov`)**: for `K ≥ 1` and `h, j : Fin K ⊕ Unit`,
summing `cov[X_{h,q}, X_{j,ℓ}]` over distinct `q ≠ ℓ` in `[z(x), Q(x)]` is bounded by
`C_K * (1 + (log_2 x) * (log_4 x)^2 / (log_3 x)^2)`. -/
theorem sum_offdiag_cov_modelThresholdInd_le (K : ℕ) (hK : 1 ≤ K) (h j : Fin K ⊕ Unit) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∑ q ∈ (Nat.primesLE ⌊cutoffQ x⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ)),
        ∑ ℓ ∈ (Nat.primesLE ⌊cutoffQ x⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ)),
          (if q ≠ ℓ then
            cov[modelThresholdInd (cutoffY x) h q, modelThresholdInd (cutoffY x) j ℓ;
              bernoulliPrimeMeasure (cutoffY x)]
          else 0) ≤
        C * (1 + Real.iterLog 2 x * (Real.iterLog 4 x) ^ 2 / (Real.iterLog 3 x) ^ 2) := by
  obtain ⟨C_p, hC_p, hPiv⟩ := integral_sq_boolDiff_modelThresholdInd_le K hK
  obtain ⟨C_crt, hC_crt, hCRT⟩ := sum_inv_primesMod_crt_le
  refine ⟨10 ^ 6 * (C_p + 1) * (C_crt + 1), by positivity, ?_⟩
  have hlogz : Tendsto (fun x : ℝ ↦ Real.log (cutoffZ x) / Real.iterLog 3 x) atTop (𝓝 1) := by
    have hsub : ∀ᶠ x : ℝ in atTop, Real.log (cutoffZ x) / Real.iterLog 3 x =
        1 - 2 * (Real.iterLog 4 x / Real.iterLog 3 x) := by
      filter_upwards [(Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0,
        (Real.tendsto_iterLog_atTop 3).eventually_gt_atTop 0] with x hl2 hl3
      rw [cutoffZ_def, Real.log_div hl2.ne' (pow_ne_zero 2 hl3.ne'), Real.log_pow,
        ← Real.iterLog_succ 2 x, ← Real.iterLog_succ 3 x]
      push_cast; field_simp
    have hdiv : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h43 : Tendsto (fun x : ℝ ↦ Real.iterLog 4 x / Real.iterLog 3 x) atTop (𝓝 0) :=
      (hdiv.comp (Real.tendsto_iterLog_atTop 3)).congr' (Eventually.of_forall fun x ↦ by
        rw [Function.comp_apply, ← Real.iterLog_succ 3 x])
    have hlim : Tendsto (fun x : ℝ ↦ 1 - 2 * (Real.iterLog 4 x / Real.iterLog 3 x))
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (h43.const_mul 2)
    exact hlim.congr' (hsub.mono fun _ hx ↦ hx.symm)
  filter_upwards [hPiv, hCRT, eventually_cutoff_ranges,
    hlogz.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    (Real.tendsto_iterLog_atTop 2).eventually_ge_atTop (Real.exp 1),
    (Real.tendsto_iterLog_atTop 2).eventually_ge_atTop (max (Real.exp 1 / C_p) (4 / C_p)),
    (Real.tendsto_iterLog_atTop 2).eventually_gt_atTop (max 4 (C_p ^ (1 / 4 : ℝ) + 2)),
    (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop (2 * |Real.log C_p| + 4),
    (Real.tendsto_iterLog_atTop 3).eventually_gt_atTop (1 / Real.sqrt C_p + 2),
    (Real.tendsto_iterLog_atTop 4).eventually_ge_atTop (|Real.log C_p| + 1)]
    with x hxPiv hxCRT hxCut hlogz_gt hl2_ge hl2_m0 hl2_big hl3_ge4 hl3_big hl4_ge
  let P := bernoulliPrimeMeasure (cutoffY x)
  let Q_z := (Nat.primesLE ⌊cutoffQ x⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ))
  have hl2_pos : 0 < Real.iterLog 2 x := lt_of_lt_of_le (Real.exp_pos 1) hl2_ge
  have hl3_ge_four : 4 ≤ Real.iterLog 3 x := by
    have : 0 ≤ |Real.log C_p| := abs_nonneg _
    linarith
  have hl3_pos : 0 < Real.iterLog 3 x := by linarith
  have hz_gt4 : 4 < cutoffZ x := by
    have : Real.log 4 < Real.log (cutoffZ x) := by
      have hlog4 : Real.log 4 ≤ 2 := by
        calc Real.log 4 = Real.log (2 ^ 2) := by norm_num
          _ = 2 * Real.log 2 := Real.log_pow 2 2
          _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left Real.log_two_le_one zero_le_two
          _ = 2 := by ring
      have : (1 / 2 : ℝ) * Real.iterLog 3 x < Real.log (cutoffZ x) :=
        (lt_div_iff₀ hl3_pos).mp hlogz_gt
      linarith
    have hz_pos : 0 < cutoffZ x := by rw [cutoffZ_def]; positivity
    exact (Real.log_lt_log_iff (by norm_num) hz_pos).mp this
  have hZ_le_Q : cutoffZ x ≤ cutoffQ x := by
    rw [cutoffZ_def, cutoffQ_def]
    have h1 : Real.iterLog 2 x / (Real.iterLog 3 x) ^ 2 ≤ Real.iterLog 2 x :=
      div_le_self hl2_pos.le (by nlinarith)
    have h2 : 1 ≤ Real.iterLog 2 x := by
      have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
    exact h1.trans (le_self_pow₀ h2 (by omega))
  let w : ℕ → ℝ := fun q ↦ min 1 (C_p * Real.iterLog 2 x / (q : ℝ))
  have hw_nn : ∀ q, 0 ≤ w q := fun q ↦ le_min zero_le_one (by positivity)
  have hw_le1 : ∀ q, w q ≤ 1 := fun q ↦ min_le_left _ _
  have hcov_le : ∀ q ∈ Q_z, ∀ ℓ ∈ Q_z, q ≠ ℓ →
      cov[modelThresholdInd (cutoffY x) h q, modelThresholdInd (cutoffY x) j ℓ; P] ≤
        ∑ p ∈ (Finset.univ : Finset ↥(Nat.primesLE ⌊cutoffY x⌋₊)),
          (if q ∣ (p.1 - 1) * (p.1 + 1) ∧ ℓ ∣ (p.1 - 1) * (p.1 + 1) then
            (1 / (p.1 : ℝ)) * Real.sqrt (w q * w ℓ) else 0) := by
    intro q hq ℓ hℓ _
    have hq' := Finset.mem_filter.mp hq
    have hℓ' := Finset.mem_filter.mp hℓ
    have hq_pr := Nat.prime_of_mem_primesLE hq'.1
    have hℓ_pr := Nat.prime_of_mem_primesLE hℓ'.1
    have hqQ : (q : ℝ) ≤ cutoffQ x :=
      (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hq'.1)).trans (Nat.floor_le (by
        rw [cutoffQ_def]; positivity))
    have hℓQ : (ℓ : ℝ) ≤ cutoffQ x :=
      (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hℓ'.1)).trans (Nat.floor_le (by
        rw [cutoffQ_def]; positivity))
    have hP_eq : P = Measure.pi fun p : ↥(Nat.primesLE ⌊cutoffY x⌋₊) ↦
        bernoulliMeasure true false (primeInvUnitInterval p.1) := rfl
    have hcb := (cov_ge_zero_and_le_sum_boolDiff (fun p ↦ primeInvUnitInterval p.1)
      (monotone_modelThresholdInd (cutoffY x) h q)
      (monotone_modelThresholdInd (cutoffY x) j ℓ)).2
    rw [← hP_eq] at hcb
    refine hcb.trans (Finset.sum_le_sum fun p _ ↦ ?_)
    by_cases hdvd : q ∣ (p.1 - 1) * (p.1 + 1) ∧ ℓ ∣ (p.1 - 1) * (p.1 + 1)
    · simp only [hdvd, primeInvUnitInterval_def]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul ?_ ?_
        (integral_nonneg fun _ ↦ sq_nonneg _) (hw_nn q))) (by positivity)
      · exact hxPiv p h q hq_pr hq'.2.1 hqQ
      · exact hxPiv p j ℓ hℓ_pr hℓ'.2.1 hℓQ
    · simp only [hdvd, ↓reduceIte]
      have hzero : (∫ ω, (boolDiff (modelThresholdInd (cutoffY x) h q) p ω) ^ 2 ∂P) *
          (∫ ω, (boolDiff (modelThresholdInd (cutoffY x) j ℓ) p ω) ^ 2 ∂P) = 0 := by
        rcases not_and_or.mp hdvd with hnq | hnℓ
        · have hpt : ∀ ω, (boolDiff (modelThresholdInd (cutoffY x) h q) p ω) ^ 2 = 0 := fun ω ↦ by
            rw [boolDiff_modelThresholdInd_eq_zero_of_not_dvd (cutoffY x) h q hq'.2.1 p ω hnq hq_pr,
              sq, mul_zero]
          rw [integral_congr_ae (ae_of_all P hpt)]; simp
        · have hpt : ∀ ω, (boolDiff (modelThresholdInd (cutoffY x) j ℓ) p ω) ^ 2 = 0 := fun ω ↦ by
            rw [boolDiff_modelThresholdInd_eq_zero_of_not_dvd (cutoffY x) j ℓ hℓ'.2.1 p ω hnℓ hℓ_pr,
              sq, mul_zero]
          rw [integral_congr_ae (ae_of_all P hpt)]; simp
      rw [hzero, Real.sqrt_zero, mul_zero]
  let J := ↥(Nat.primesLE ⌊cutoffY x⌋₊)
  let J_small := Finset.univ.filter (fun p : J ↦ (p.1 : ℝ) ≤ (cutoffQ x) ^ 4)
  let J_large := Finset.univ.filter (fun p : J ↦ (cutoffQ x) ^ 4 < (p.1 : ℝ))
  have hpart1 : (∑ q ∈ Q_z, ∑ ℓ ∈ Q_z, if q ≠ ℓ then
      ∑ p ∈ J_small, (if q ∣ (p.1 - 1) * (p.1 + 1) ∧ ℓ ∣ (p.1 - 1) * (p.1 + 1) then
        (1 / (p.1 : ℝ)) * Real.sqrt (w q * w ℓ) else 0) else 0) ≤ 800000 :=
    sum_small_primes_offdiag_cov_le hl3_ge_four hlogz_gt hz_gt4 hZ_le_Q w hw_nn hw_le1
  have hpart2 : (∑ q ∈ Q_z, ∑ ℓ ∈ Q_z, if q ≠ ℓ then
      ∑ p ∈ J_large, (if q ∣ (p.1 - 1) * (p.1 + 1) ∧ ℓ ∣ (p.1 - 1) * (p.1 + 1) then
        (1 / (p.1 : ℝ)) * Real.sqrt (w q * w ℓ) else 0) else 0) ≤
      10 ^ 6 * (C_p + 1) * (C_crt + 1) *
        (Real.iterLog 2 x * (Real.iterLog 4 x) ^ 2 / (Real.iterLog 3 x) ^ 2) := by
    have hfactor : (∑ q ∈ Q_z, ∑ ℓ ∈ Q_z, if q ≠ ℓ then
        ∑ p ∈ J_large, (if q ∣ (p.1 - 1) * (p.1 + 1) ∧ ℓ ∣ (p.1 - 1) * (p.1 + 1) then
          (1 / (p.1 : ℝ)) * Real.sqrt (w q * w ℓ) else 0) else 0) ≤
        4 * C_crt * Real.iterLog 2 x * (∑ q ∈ Q_z, Real.sqrt (w q) / (q : ℝ)) ^ 2 := by
      have hterm : ∀ q ∈ Q_z, ∀ ℓ ∈ Q_z,
          (if q ≠ ℓ then
            ∑ p ∈ J_large, (if q ∣ (p.1 - 1) * (p.1 + 1) ∧ ℓ ∣ (p.1 - 1) * (p.1 + 1) then
              (1 / (p.1 : ℝ)) * Real.sqrt (w q * w ℓ) else 0) else 0) ≤
          4 * C_crt * Real.iterLog 2 x * ((Real.sqrt (w q) / (q : ℝ)) *
            (Real.sqrt (w ℓ) / (ℓ : ℝ))) := by
        intro q hq ℓ hℓ
        by_cases hne : q ≠ ℓ
        · have hq' := Finset.mem_filter.mp hq
          have hℓ' := Finset.mem_filter.mp hℓ
          have hqQ : (q : ℝ) ≤ cutoffQ x :=
            (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hq'.1)).trans
              (Nat.floor_le (by rw [cutoffQ_def]; positivity))
          have hℓQ : (ℓ : ℝ) ≤ cutoffQ x :=
            (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hℓ'.1)).trans
              (Nat.floor_le (by rw [cutoffQ_def]; positivity))
          have hcrt_pair := sum_large_primes_crt_pair_le hxCut.1 hxCRT
            (Nat.prime_of_mem_primesLE hq'.1) (Nat.prime_of_mem_primesLE hℓ'.1) hne hqQ hℓQ
          have hpull : ∑ p ∈ J_large,
              (if q ∣ (p.1 - 1) * (p.1 + 1) ∧ ℓ ∣ (p.1 - 1) * (p.1 + 1) then
                (1 / (p.1 : ℝ)) * Real.sqrt (w q * w ℓ) else 0) =
              (∑ p ∈ J_large,
                (if q ∣ (p.1 - 1) * (p.1 + 1) ∧ ℓ ∣ (p.1 - 1) * (p.1 + 1) then
                  (1 / (p.1 : ℝ)) else 0)) * Real.sqrt (w q * w ℓ) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hne h), hpull]
          have h1 := mul_le_mul_of_nonneg_right hcrt_pair (Real.sqrt_nonneg (w q * w ℓ))
          refine h1.trans_eq ?_
          rw [Real.sqrt_mul (hw_nn q)]
          ring
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
          positivity
      calc ∑ q ∈ Q_z, ∑ ℓ ∈ Q_z, _
          ≤ ∑ q ∈ Q_z, ∑ ℓ ∈ Q_z, 4 * C_crt * Real.iterLog 2 x *
              ((Real.sqrt (w q) / (q : ℝ)) * (Real.sqrt (w ℓ) / (ℓ : ℝ))) :=
            Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun ℓ hℓ ↦ hterm q hq ℓ hℓ
        _ = 4 * C_crt * Real.iterLog 2 x * (∑ q ∈ Q_z, Real.sqrt (w q) / (q : ℝ)) ^ 2 := by
            rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Finset.mul_sum]
    have hsum_Q_le : ∑ q ∈ Q_z, Real.sqrt (w q) / (q : ℝ) ≤
        256 * (Real.iterLog 4 x / Real.iterLog 3 x) :=
      sum_sqrt_weight_div_le hC_p hlogz_gt hl2_m0 hl2_big hl3_ge4 hl3_big hl4_ge hz_gt4
    have hsum_Q_nn : 0 ≤ ∑ q ∈ Q_z, Real.sqrt (w q) / (q : ℝ) :=
      Finset.sum_nonneg fun q _ ↦ div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    have hsq_le : (∑ q ∈ Q_z, Real.sqrt (w q) / (q : ℝ)) ^ 2 ≤
        65536 * ((Real.iterLog 4 x) ^ 2 / (Real.iterLog 3 x) ^ 2) := by
      have h1 := pow_le_pow_left₀ hsum_Q_nn hsum_Q_le 2
      refine h1.trans_eq ?_; ring
    calc (∑ q ∈ Q_z, ∑ ℓ ∈ Q_z, if q ≠ ℓ then
          ∑ p ∈ J_large, (if q ∣ (p.1 - 1) * (p.1 + 1) ∧ ℓ ∣ (p.1 - 1) * (p.1 + 1) then
            (1 / (p.1 : ℝ)) * Real.sqrt (w q * w ℓ) else 0) else 0)
        ≤ 4 * C_crt * Real.iterLog 2 x * (∑ q ∈ Q_z, Real.sqrt (w q) / (q : ℝ)) ^ 2 := hfactor
      _ ≤ 4 * C_crt * Real.iterLog 2 x *
            (65536 * ((Real.iterLog 4 x) ^ 2 / (Real.iterLog 3 x) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = (262144 * C_crt) *
            (Real.iterLog 2 x * (Real.iterLog 4 x) ^ 2 / (Real.iterLog 3 x) ^ 2) := by ring
      _ ≤ 10 ^ 6 * (C_p + 1) * (C_crt + 1) *
            (Real.iterLog 2 x * (Real.iterLog 4 x) ^ 2 / (Real.iterLog 3 x) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith [show (0 : ℝ) ≤ C_p by positivity, show (0 : ℝ) ≤ C_crt by positivity]
  have hsum_split : (∑ q ∈ Q_z, ∑ ℓ ∈ Q_z, if q ≠ ℓ then
      cov[modelThresholdInd (cutoffY x) h q, modelThresholdInd (cutoffY x) j ℓ; P] else 0) ≤
      (∑ q ∈ Q_z, ∑ ℓ ∈ Q_z, if q ≠ ℓ then
        ∑ p ∈ J_small, (if q ∣ (p.1 - 1) * (p.1 + 1) ∧ ℓ ∣ (p.1 - 1) * (p.1 + 1) then
          (1 / (p.1 : ℝ)) * Real.sqrt (w q * w ℓ) else 0) else 0) +
      (∑ q ∈ Q_z, ∑ ℓ ∈ Q_z, if q ≠ ℓ then
        ∑ p ∈ J_large, (if q ∣ (p.1 - 1) * (p.1 + 1) ∧ ℓ ∣ (p.1 - 1) * (p.1 + 1) then
          (1 / (p.1 : ℝ)) * Real.sqrt (w q * w ℓ) else 0) else 0) := by
    have hpt : ∀ q ∈ Q_z, ∀ ℓ ∈ Q_z,
        (if q ≠ ℓ then
          cov[modelThresholdInd (cutoffY x) h q, modelThresholdInd (cutoffY x) j ℓ; P] else 0) ≤
        (if q ≠ ℓ then
          ∑ p ∈ J_small, (if q ∣ (p.1 - 1) * (p.1 + 1) ∧ ℓ ∣ (p.1 - 1) * (p.1 + 1) then
            (1 / (p.1 : ℝ)) * Real.sqrt (w q * w ℓ) else 0) else 0) +
        (if q ≠ ℓ then
          ∑ p ∈ J_large, (if q ∣ (p.1 - 1) * (p.1 + 1) ∧ ℓ ∣ (p.1 - 1) * (p.1 + 1) then
            (1 / (p.1 : ℝ)) * Real.sqrt (w q * w ℓ) else 0) else 0) := by
      intro q hq ℓ hℓ
      by_cases hne : q ≠ ℓ
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hne h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hne h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hne h)]
        refine (hcov_le q hq ℓ hℓ hne).trans_eq ?_
        have hdisj : Disjoint J_small J_large :=
          Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ by linarith
        have hunion : J_small ∪ J_large = Finset.univ := by
          ext p
          simp only [Finset.mem_union, Finset.mem_univ, iff_true]
          simp only [J_small, J_large, Finset.mem_filter, Finset.mem_univ, true_and]
          exact le_or_gt (p.1 : ℝ) ((cutoffQ x) ^ 4)
        rw [← hunion, Finset.sum_union hdisj]
      · simp [hne]
    calc ∑ q ∈ Q_z, ∑ ℓ ∈ Q_z, _
        ≤ ∑ q ∈ Q_z, ∑ ℓ ∈ Q_z, (_ + _) :=
          Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun ℓ hℓ ↦ hpt q hq ℓ hℓ
      _ = _ := by
          simp_rw [Finset.sum_add_distrib]
  refine (hsum_split.trans (add_le_add hpart1 hpart2)).trans ?_
  calc (800000 : ℝ) + 10 ^ 6 * (C_p + 1) * (C_crt + 1) *
        (Real.iterLog 2 x * (Real.iterLog 4 x) ^ 2 / (Real.iterLog 3 x) ^ 2)
      ≤ 10 ^ 6 * (C_p + 1) * (C_crt + 1) *
          (1 + Real.iterLog 2 x * (Real.iterLog 4 x) ^ 2 / (Real.iterLog 3 x) ^ 2) := by
        nlinarith [show (0 : ℝ) ≤ (Real.iterLog 2 x * (Real.iterLog 4 x) ^ 2 /
          (Real.iterLog 3 x) ^ 2) by positivity]

/-- Normalized off-diagonal covariance tends to `0` (`(log_3 x / log_2 x) * ∑_{q ≠ ℓ} Cov → 0`). -/
theorem tendsto_sum_offdiag_cov_modelThresholdInd (K : ℕ) (hK : 1 ≤ K) (h j : Fin K ⊕ Unit) :
    Tendsto (fun x : ℝ ↦ (Real.iterLog 3 x / Real.iterLog 2 x) *
      ∑ q ∈ (Nat.primesLE ⌊cutoffQ x⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ)),
        ∑ ℓ ∈ (Nat.primesLE ⌊cutoffQ x⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ)),
          (if q ≠ ℓ then
            cov[modelThresholdInd (cutoffY x) h q, modelThresholdInd (cutoffY x) j ℓ;
              bernoulliPrimeMeasure (cutoffY x)]
          else 0)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hBound⟩ := sum_offdiag_cov_modelThresholdInd_le K hK h j
  have h1 : Tendsto (fun x : ℝ ↦ Real.iterLog 3 x / Real.iterLog 2 x) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact (hdiv.comp (Real.tendsto_iterLog_atTop 2)).congr' (Eventually.of_forall fun x ↦ by
      rw [Function.comp_apply, ← Real.iterLog_succ 2 x])
  have h2 : Tendsto (fun x : ℝ ↦ (Real.iterLog 4 x) ^ 2 / Real.iterLog 3 x) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℝ ↦ (Real.log t) ^ 2 / t) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    exact (hdiv.comp (Real.tendsto_iterLog_atTop 3)).congr' (Eventually.of_forall fun x ↦ by
      rw [Function.comp_apply, ← Real.iterLog_succ 3 x])
  have htop : Tendsto (fun x : ℝ ↦
      C * (Real.iterLog 3 x / Real.iterLog 2 x + (Real.iterLog 4 x) ^ 2 / Real.iterLog 3 x))
      atTop (𝓝 0) := by
    simpa using ((h1.add h2).const_mul C)
  have hdom : ∀ᶠ x : ℝ in atTop,
      0 ≤ (Real.iterLog 3 x / Real.iterLog 2 x) *
        ∑ q ∈ (Nat.primesLE ⌊cutoffQ x⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ)),
          ∑ ℓ ∈ (Nat.primesLE ⌊cutoffQ x⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ)),
            (if q ≠ ℓ then
              cov[modelThresholdInd (cutoffY x) h q, modelThresholdInd (cutoffY x) j ℓ;
                bernoulliPrimeMeasure (cutoffY x)]
            else 0) ∧
      (Real.iterLog 3 x / Real.iterLog 2 x) *
        ∑ q ∈ (Nat.primesLE ⌊cutoffQ x⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ)),
          ∑ ℓ ∈ (Nat.primesLE ⌊cutoffQ x⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ)),
            (if q ≠ ℓ then
              cov[modelThresholdInd (cutoffY x) h q, modelThresholdInd (cutoffY x) j ℓ;
                bernoulliPrimeMeasure (cutoffY x)]
            else 0) ≤
        C * (Real.iterLog 3 x / Real.iterLog 2 x + (Real.iterLog 4 x) ^ 2 / Real.iterLog 3 x) := by
    filter_upwards [hBound, (Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0,
      (Real.tendsto_iterLog_atTop 3).eventually_gt_atTop 0] with x hx hl2 hl3
    have hnn : 0 ≤ ∑ q ∈ (Nat.primesLE ⌊cutoffQ x⌋₊).filter
        (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ)),
        ∑ ℓ ∈ (Nat.primesLE ⌊cutoffQ x⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ)),
          (if q ≠ ℓ then
            cov[modelThresholdInd (cutoffY x) h q, modelThresholdInd (cutoffY x) j ℓ;
              bernoulliPrimeMeasure (cutoffY x)]
          else 0) :=
      Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun ℓ _ ↦ by
        split_ifs
        · exact cov_modelThresholdInd_nonneg _ _ _ _ _
        · exact le_rfl
    refine ⟨mul_nonneg (div_nonneg hl3.le hl2.le) hnn, ?_⟩
    calc (Real.iterLog 3 x / Real.iterLog 2 x) * _
        ≤ (Real.iterLog 3 x / Real.iterLog 2 x) *
            (C * (1 + Real.iterLog 2 x * (Real.iterLog 4 x) ^ 2 / (Real.iterLog 3 x) ^ 2)) :=
          mul_le_mul_of_nonneg_left hx (div_nonneg hl3.le hl2.le)
      _ = C * (Real.iterLog 3 x / Real.iterLog 2 x +
            (Real.iterLog 4 x) ^ 2 / Real.iterLog 3 x) := by
          field_simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (hdom.mono fun _ h ↦ h.1) (hdom.mono fun _ h ↦ h.2)

end PivotalAndOffDiagCov

end ProbabilityTheory

