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

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Notation

/-!
# Small-Output Concentration in the Bernoulli Model

Formalizes small-output concentration (`eq:smalloutputs`) for threshold indicators
`modelThresholdInd` and centered model coordinates `modelCoordSum` from `arXiv:2611.13753v1`
under standard Lean axioms.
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

section SmallOutputs

private lemma eventually_small_output_prob_le (K : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ (q : ℕ), q.Prime → 5 ≤ q → (q : ℝ) < cutoffZ x →
      ∀ h : Fin K ⊕ Unit,
        (bernoulliPrimeMeasure (cutoffY x)).real
            {ω | modelThresholdInd (cutoffY x) h q ω = 0} ≤
          (2 * ((K + 2 : ℝ) * (4 : ℝ) ^ (K + 1) * ((K + 1).factorial : ℝ))) *
            Real.exp (-(Real.iterLog 3 x) ^ 2 / 4) := by
  obtain ⟨C₁, hC₁, hAP⟩ := abs_reciprocalPrimeClassSum_sub_le_main
  have hratio : Tendsto (fun x : ℝ ↦ Real.iterLog 4 x / Real.iterLog 2 x) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hdom : ∀ᶠ x : ℝ in atTop,
        0 ≤ Real.iterLog 4 x / Real.iterLog 2 x ∧
          Real.iterLog 4 x / Real.iterLog 2 x ≤ Real.iterLog 3 x / Real.iterLog 2 x := by
      filter_upwards [(Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0,
        (Real.tendsto_iterLog_atTop 3).eventually_gt_atTop 0,
        (Real.tendsto_iterLog_atTop 4).eventually_gt_atTop 0] with x hl2 hl3 hl4
      exact ⟨div_nonneg hl4.le hl2.le,
        div_le_div_of_nonneg_right (iterLog_succ_le hl3) hl2.le⟩
    have htop : Tendsto (fun x : ℝ ↦ Real.iterLog 3 x / Real.iterLog 2 x) atTop (𝓝 0) :=
      (hdiv.comp (Real.tendsto_iterLog_atTop 2)).congr' (Eventually.of_forall fun x ↦ by
        rw [Function.comp_apply, ← Real.iterLog_succ 2 x])
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
      (hdom.mono fun _ h ↦ h.1) (hdom.mono fun _ h ↦ h.2)
  filter_upwards [hAP, eventually_cutoff_ranges,
    hratio.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4),
    (Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 1,
    (Real.tendsto_iterLog_atTop 3).eventually_gt_atTop (2 * Real.sqrt (C₁ + 2))]
    with x hxAP hxCut hrat hl2_gt hl3_gt q hq hq5 hqz h
  have hQ_ge_Z : cutoffZ x ≤ cutoffQ x := by
    rw [cutoffZ_def, cutoffQ_def]
    have h2 : 1 ≤ Real.iterLog 2 x := hl2_gt.le
    have h3 : 1 ≤ Real.iterLog 3 x := by
      have : 0 ≤ Real.sqrt (C₁ + 2) := Real.sqrt_nonneg _
      have : 2 ≤ Real.iterLog 3 x := by
        have hsq : (1 : ℝ) ≤ Real.sqrt (C₁ + 2) := Real.one_le_sqrt.mpr (by linarith)
        linarith
      linarith
    calc Real.iterLog 2 x / (Real.iterLog 3 x) ^ 2
        ≤ Real.iterLog 2 x / 1 :=
          div_le_div_of_nonneg_left (by linarith) zero_lt_one (one_le_pow₀ h3)
      _ = Real.iterLog 2 x := div_one _
      _ ≤ (Real.iterLog 2 x) ^ 5 := le_self_pow₀ h2 (by omega)
  have hqQ : (q : ℝ) ≤ cutoffQ x := hqz.le.trans hQ_ge_Z
  have hq5r : (5 : ℝ) ≤ q := by exact_mod_cast hq5
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hl3_sq : 4 * (C₁ + 2) ≤ (Real.iterLog 3 x) ^ 2 := by
    have h0 : 0 ≤ 2 * Real.sqrt (C₁ + 2) := by positivity
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ C₁ + 2)]
  have hlower_lam : ∀ (a : ℤ), a = 1 ∨ a = -1 →
      (Real.iterLog 3 x) ^ 2 / 2 ≤ reciprocalPrimeClassSum q a (cutoffY x) := by
    intro a ha
    have hap := hxAP q hq hq5 hqQ a ha
    have hlow := (abs_le.mp hap).1
    have hlog_le1 : C₁ * Real.log (2 * (q : ℝ)) / (q : ℝ) ≤ C₁ := by
      rw [mul_div_assoc]
      exact mul_le_of_le_one_right hC₁.le (log_two_mul_div_le_one (by omega))
    have hz_pos : 0 < cutoffZ x := by
      rw [cutoffZ_def]
      have : 0 < Real.iterLog 3 x := by
        have : 0 ≤ Real.sqrt (C₁ + 2) := Real.sqrt_nonneg _; linarith
      positivity
    have hq_div : (Real.iterLog 3 x) ^ 2 ≤ Real.iterLog 2 x / ((q : ℝ) - 1) := by
      have h1 : (q : ℝ) - 1 < cutoffZ x := by linarith
      have h2 : Real.iterLog 2 x / cutoffZ x < Real.iterLog 2 x / ((q : ℝ) - 1) :=
        div_lt_div_of_pos_left (by linarith) hq1_pos h1
      have h3 : Real.iterLog 2 x / cutoffZ x = (Real.iterLog 3 x) ^ 2 := by
        rw [cutoffZ_def]
        have : Real.iterLog 3 x ≠ 0 := by
          have : 0 ≤ Real.sqrt (C₁ + 2) := Real.sqrt_nonneg _
          have : 1 ≤ Real.sqrt (C₁ + 2) := Real.one_le_sqrt.mpr (by linarith)
          linarith
        field_simp
      linarith
    have h4div : Real.iterLog 4 x / ((q : ℝ) - 1) ≤
        (1 / 4) * (Real.iterLog 2 x / ((q : ℝ) - 1)) := by
      have h4le : Real.iterLog 4 x ≤ (1 / 4) * Real.iterLog 2 x :=
        ((div_lt_iff₀ (by linarith : 0 < Real.iterLog 2 x)).mp hrat).le
      calc Real.iterLog 4 x / ((q : ℝ) - 1)
          ≤ ((1 / 4) * Real.iterLog 2 x) / ((q : ℝ) - 1) :=
            div_le_div_of_nonneg_right h4le hq1_pos.le
        _ = (1 / 4) * (Real.iterLog 2 x / ((q : ℝ) - 1)) := by ring
    have hmain : (3 / 4) * (Real.iterLog 3 x) ^ 2 - C₁ ≤
        reciprocalPrimeClassSum q a (cutoffY x) := by
      have h5 : (Real.iterLog 2 x - Real.iterLog 4 x) / ((q : ℝ) - 1) =
          Real.iterLog 2 x / ((q : ℝ) - 1) - Real.iterLog 4 x / ((q : ℝ) - 1) := sub_div _ _ _
      linarith
    linarith
  let P := bernoulliPrimeMeasure (cutoffY x)
  let θ : ↥(Nat.primesLE ⌊cutoffY x⌋₊) → I := fun p ↦ primeInvUnitInterval p.1
  have hθ_half : ∀ p : ↥(Nat.primesLE ⌊cutoffY x⌋₊), (θ p : ℝ) ≤ 1 / 2 := fun p ↦ by
    dsimp [θ]; rw [primeInvUnitInterval_def]
    have hp2 : (2 : ℝ) ≤ p.1 := by exact_mod_cast Nat.two_le_of_mem_primesLE p.2
    exact one_div_le_one_div_of_le (by norm_num) hp2
  let S_plus : Finset ↥(Nat.primesLE ⌊cutoffY x⌋₊) :=
    Finset.univ.filter (fun p ↦ p.1 ≡ 1 [MOD q])
  let S_minus : Finset ↥(Nat.primesLE ⌊cutoffY x⌋₊) :=
    Finset.univ.filter (fun p ↦ (p.1 : ℤ) ≡ -1 [ZMOD (q : ℤ)])
  have hsum_plus : ∑ p ∈ S_plus, (θ p : ℝ) = reciprocalPrimeClassSum q 1 (cutoffY x) := by
    simp only [θ, primeInvUnitInterval_def, S_plus, Finset.sum_filter,
      reciprocalPrimeClassSum_def, Nat.primesMod_def]
    rw [← Finset.sum_coe_sort (Nat.primesLE ⌊cutoffY x⌋₊)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp1 : p.1 ≡ 1 [MOD q]
    · simp [hp1, mem_primesMod_one_iff.mp hp1]
    · simp [hp1, mt mem_primesMod_one_iff.mpr hp1]
  have hsum_minus : ∑ p ∈ S_minus, (θ p : ℝ) = reciprocalPrimeClassSum q (-1) (cutoffY x) := by
    simp only [θ, primeInvUnitInterval_def, S_minus, Finset.sum_filter,
      reciprocalPrimeClassSum_def, Nat.primesMod_def]
    rw [← Finset.sum_coe_sort (Nat.primesLE ⌊cutoffY x⌋₊)]
  have hΛ_plus : 1 ≤ ∑ p ∈ S_plus, (θ p : ℝ) := by
    rw [hsum_plus]; have := hlower_lam 1 (Or.inl rfl); linarith
  have hΛ_minus : 1 ≤ ∑ p ∈ S_minus, (θ p : ℝ) := by
    rw [hsum_minus]; have := hlower_lam (-1) (Or.inr rfl); linarith
  have htail_plus := bernoulliFinsetSum_le_tail θ S_plus (fun p _ ↦ hθ_half p) (K + 1) hΛ_plus
  have htail_plus0 := bernoulliFinsetSum_le_tail θ S_plus (fun p _ ↦ hθ_half p) 0 hΛ_plus
  have htail_minus0 := bernoulliFinsetSum_le_tail θ S_minus (fun p _ ↦ hθ_half p) 0 hΛ_minus
  have hexp_plus : Real.exp (-(∑ p ∈ S_plus, (θ p : ℝ)) / 2) ≤
      Real.exp (-(Real.iterLog 3 x) ^ 2 / 4) := by
    rw [hsum_plus]
    exact Real.exp_le_exp.mpr (by linarith [hlower_lam 1 (Or.inl rfl)])
  have hexp_minus : Real.exp (-(∑ p ∈ S_minus, (θ p : ℝ)) / 2) ≤
      Real.exp (-(Real.iterLog 3 x) ^ 2 / 4) := by
    rw [hsum_minus]
    exact Real.exp_le_exp.mpr (by linarith [hlower_lam (-1) (Or.inr rfl)])
  have hP_eq : P = Measure.pi fun p ↦ bernoulliMeasure true false (θ p) := rfl
  cases h with
  | inl i =>
      have hsub : {ω | modelThresholdInd (cutoffY x) (Sum.inl i) q ω = 0} ⊆
          {ω | (S_plus.filter fun p ↦ ω p = true).card ≤ K + 1} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, modelThresholdInd_def] at hω ⊢
        have hlt : ¬ (i.1 + 2 ≤ modelClassCountPlus (cutoffY x) q ω) := by
          intro hle; simp [hle] at hω
        have hcard : (S_plus.filter fun p ↦ ω p = true).card =
            modelClassCountPlus (cutoffY x) q ω := by
          rw [modelClassCountPlus_def]; congr 1; ext p; simp [S_plus, and_comm]
        omega
      have hmono : P.real {ω | modelThresholdInd (cutoffY x) (Sum.inl i) q ω = 0} ≤
          P.real {ω | (S_plus.filter fun p ↦ ω p = true).card ≤ K + 1} :=
        measureReal_mono hsub
      have hbound : P.real {ω | (S_plus.filter fun p ↦ ω p = true).card ≤ K + 1} ≤
          (((K + 1 : ℕ) + 1 : ℝ) * (4 : ℝ) ^ (K + 1) * ((K + 1).factorial : ℝ)) *
            Real.exp (-(Real.iterLog 3 x) ^ 2 / 4) := by
        refine htail_plus.trans (mul_le_mul_of_nonneg_left hexp_plus (by positivity))
      have hC_le : (((K + 1 : ℕ) + 1 : ℝ) * (4 : ℝ) ^ (K + 1) * ((K + 1).factorial : ℝ)) ≤
          2 * ((K + 2 : ℝ) * (4 : ℝ) ^ (K + 1) * ((K + 1).factorial : ℝ)) := by
        push_cast
        nlinarith [show (0 : ℝ) ≤ (4 : ℝ) ^ (K + 1) * ((K + 1).factorial : ℝ) by positivity]
      exact hmono.trans (hbound.trans (mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le))
  | inr u =>
      have hsub : {ω | modelThresholdInd (cutoffY x) (Sum.inr u : Fin K ⊕ Unit) q ω = 0} ⊆
          {ω | (S_plus.filter fun p ↦ ω p = true).card ≤ 0} ∪
          {ω | (S_minus.filter fun p ↦ ω p = true).card ≤ 0} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, modelThresholdInd_def] at hω
        have hnot : ¬ (1 ≤ modelClassCountPlus (cutoffY x) q ω ∧
            1 ≤ modelClassCountMinus (cutoffY x) q ω) := by
          intro hle; simp [hle] at hω
        have hcp : (S_plus.filter fun p ↦ ω p = true).card =
            modelClassCountPlus (cutoffY x) q ω := by
          rw [modelClassCountPlus_def]; congr 1; ext p; simp [S_plus, and_comm]
        have hcm : (S_minus.filter fun p ↦ ω p = true).card =
            modelClassCountMinus (cutoffY x) q ω := by
          rw [modelClassCountMinus_def]; congr 1; ext p; simp [S_minus, and_comm]
        simp only [Set.mem_union, Set.mem_ofPred_eq]
        omega
      have hmono : P.real {ω | modelThresholdInd (cutoffY x) (Sum.inr u) q ω = 0} ≤
          P.real {ω | (S_plus.filter fun p ↦ ω p = true).card ≤ 0} +
            P.real {ω | (S_minus.filter fun p ↦ ω p = true).card ≤ 0} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
      have h1 : P.real {ω | (S_plus.filter fun p ↦ ω p = true).card ≤ 0} ≤
          Real.exp (-(Real.iterLog 3 x) ^ 2 / 4) := by
        refine htail_plus0.trans ?_
        simpa using hexp_plus
      have h2 : P.real {ω | (S_minus.filter fun p ↦ ω p = true).card ≤ 0} ≤
          Real.exp (-(Real.iterLog 3 x) ^ 2 / 4) := by
        refine htail_minus0.trans ?_
        simpa using hexp_minus
      have hC_ge : (2 : ℝ) ≤ 2 * ((K + 2 : ℝ) * (4 : ℝ) ^ (K + 1) * ((K + 1).factorial : ℝ)) := by
        have h1 : (1 : ℝ) ≤ (K + 2 : ℝ) := by linarith [show (0 : ℝ) ≤ K by positivity]
        have h2 : (1 : ℝ) ≤ (4 : ℝ) ^ (K + 1) := one_le_pow₀ (by norm_num)
        have h3 : (1 : ℝ) ≤ ((K + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos (K + 1)
        have h12 : (1 : ℝ) ≤ (K + 2 : ℝ) * (4 : ℝ) ^ (K + 1) :=
          one_le_mul_of_one_le_of_one_le h1 h2
        nlinarith
      calc P.real {ω | modelThresholdInd (cutoffY x) (Sum.inr u) q ω = 0}
          ≤ 2 * Real.exp (-(Real.iterLog 3 x) ^ 2 / 4) := by linarith
        _ ≤ (2 * ((K + 2 : ℝ) * (4 : ℝ) ^ (K + 1) * ((K + 1).factorial : ℝ))) *
              Real.exp (-(Real.iterLog 3 x) ^ 2 / 4) :=
            mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le

/-- **Small-output concentration (`eq:smalloutputs`)**: for `K ≥ 1` and `h : Fin K ⊕ Unit`, the
random-model sum over small output primes `5 ≤ q < z(x)` concentrates in `L²` on the number of
such primes. -/
theorem tendsto_integral_sq_small_output_sub_zero (K : ℕ) (_hK : 1 ≤ K) (h : Fin K ⊕ Unit) :
    Tendsto (fun x : ℝ ↦ ∫ ω,
        ((∑ q ∈ (Nat.primesLE ⌊cutoffQ x⌋₊).filter
            (fun q : ℕ ↦ 5 ≤ q ∧ (q : ℝ) < cutoffZ x),
          modelThresholdInd (cutoffY x) h q ω) -
          (((Nat.primesLE ⌊cutoffQ x⌋₊).filter
            (fun q : ℕ ↦ 5 ≤ q ∧ (q : ℝ) < cutoffZ x)).card : ℝ)) ^ 2
        ∂bernoulliPrimeMeasure (cutoffY x))
      atTop (𝓝 0) := by
  let C_K : ℝ := 2 * ((K + 2 : ℝ) * (4 : ℝ) ^ (K + 1) * ((K + 1).factorial : ℝ))
  have hC_K : 0 ≤ C_K := by positivity
  have hlim_exp : Tendsto (fun t : ℝ ↦ C_K * Real.exp (10 * t - t ^ 2 / 4)) atTop (𝓝 0) := by
    have hpoly : Tendsto (fun t : ℝ ↦ 10 * t - t ^ 2 / 4) atTop atBot := by
      have hfactor : ∀ t : ℝ, 10 * t - t ^ 2 / 4 = -(t * (t / 4 - 10)) := fun t ↦ by ring
      simp_rw [hfactor]
      exact tendsto_neg_atTop_atBot.comp <|
        tendsto_id.atTop_mul_atTop₀ <|
          (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4)).atTop_add tendsto_const_nhds
    simpa [mul_zero] using
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hpoly)
  have hlim_x : Tendsto (fun x : ℝ ↦ C_K * Real.exp (10 * Real.iterLog 3 x -
      (Real.iterLog 3 x) ^ 2 / 4)) atTop (𝓝 0) :=
    hlim_exp.comp (Real.tendsto_iterLog_atTop 3)
  have hbound : ∀ᶠ x : ℝ in atTop,
      0 ≤ (∫ ω, ((∑ q ∈ (Nat.primesLE ⌊cutoffQ x⌋₊).filter
          (fun q : ℕ ↦ 5 ≤ q ∧ (q : ℝ) < cutoffZ x),
        modelThresholdInd (cutoffY x) h q ω) -
        (((Nat.primesLE ⌊cutoffQ x⌋₊).filter
          (fun q : ℕ ↦ 5 ≤ q ∧ (q : ℝ) < cutoffZ x)).card : ℝ)) ^ 2
        ∂bernoulliPrimeMeasure (cutoffY x)) ∧
      (∫ ω, ((∑ q ∈ (Nat.primesLE ⌊cutoffQ x⌋₊).filter
          (fun q : ℕ ↦ 5 ≤ q ∧ (q : ℝ) < cutoffZ x),
        modelThresholdInd (cutoffY x) h q ω) -
        (((Nat.primesLE ⌊cutoffQ x⌋₊).filter
          (fun q : ℕ ↦ 5 ≤ q ∧ (q : ℝ) < cutoffZ x)).card : ℝ)) ^ 2
        ∂bernoulliPrimeMeasure (cutoffY x)) ≤
      C_K * Real.exp (10 * Real.iterLog 3 x - (Real.iterLog 3 x) ^ 2 / 4) := by
    filter_upwards [eventually_small_output_prob_le K,
      (Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0] with x hx hl2_pos
    let Q_small := (Nat.primesLE ⌊cutoffQ x⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ (q : ℝ) < cutoffZ x)
    let P := bernoulliPrimeMeasure (cutoffY x)
    refine ⟨integral_nonneg (fun _ ↦ sq_nonneg _), ?_⟩
    have hpt : ∀ ω, ((∑ q ∈ Q_small, modelThresholdInd (cutoffY x) h q ω) -
          (Q_small.card : ℝ)) ^ 2 ≤
        (Q_small.card : ℝ) * ∑ q ∈ Q_small, (1 - modelThresholdInd (cutoffY x) h q ω) := by
      intro ω
      have hsub : (∑ q ∈ Q_small, modelThresholdInd (cutoffY x) h q ω) - (Q_small.card : ℝ) =
          -(∑ q ∈ Q_small, (1 - modelThresholdInd (cutoffY x) h q ω)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]; ring
      rw [hsub, neg_sq]
      have hcs := sq_sum_le_card_mul_sum_sq (s := Q_small)
        (f := fun q ↦ 1 - modelThresholdInd (cutoffY x) h q ω)
      have hsq_id : ∑ q ∈ Q_small, (1 - modelThresholdInd (cutoffY x) h q ω) ^ 2 =
          ∑ q ∈ Q_small, (1 - modelThresholdInd (cutoffY x) h q ω) := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        cases h with
        | inl i => simp only [modelThresholdInd_def]; split_ifs <;> norm_num
        | inr u => simp only [modelThresholdInd_def]; split_ifs <;> norm_num
      rw [hsq_id] at hcs
      simpa using hcs
    have hint_le : ∫ ω, ((∑ q ∈ Q_small, modelThresholdInd (cutoffY x) h q ω) -
          (Q_small.card : ℝ)) ^ 2 ∂P ≤
        (Q_small.card : ℝ) * ∑ q ∈ Q_small,
          ∫ ω, (1 - modelThresholdInd (cutoffY x) h q ω) ∂P := by
      calc ∫ ω, ((∑ q ∈ Q_small, modelThresholdInd (cutoffY x) h q ω) -
            (Q_small.card : ℝ)) ^ 2 ∂P
          ≤ ∫ ω, (Q_small.card : ℝ) *
              ∑ q ∈ Q_small, (1 - modelThresholdInd (cutoffY x) h q ω) ∂P :=
            integral_mono Integrable.of_finite Integrable.of_finite hpt
        _ = (Q_small.card : ℝ) *
              ∫ ω, (∑ q ∈ Q_small, (1 - modelThresholdInd (cutoffY x) h q ω)) ∂P :=
            integral_const_mul _ _
        _ = (Q_small.card : ℝ) * ∑ q ∈ Q_small,
              ∫ ω, (1 - modelThresholdInd (cutoffY x) h q ω) ∂P := by
            rw [integral_finsetSum Q_small fun _ _ ↦ Integrable.of_finite]
    have hterm_eq : ∀ q ∈ Q_small, ∫ ω, (1 - modelThresholdInd (cutoffY x) h q ω) ∂P =
        P.real {ω | modelThresholdInd (cutoffY x) h q ω = 0} := fun q _ ↦ by
      have hind : (fun ω ↦ 1 - modelThresholdInd (cutoffY x) h q ω) =
          Set.indicator {ω | modelThresholdInd (cutoffY x) h q ω = 0} (fun _ ↦ (1 : ℝ)) := by
        ext ω
        rw [Set.indicator_apply]
        change 1 - modelThresholdInd (cutoffY x) h q ω =
          if modelThresholdInd (cutoffY x) h q ω = 0 then (1 : ℝ) else 0
        cases h with
        | inl i =>
            simp only [modelThresholdInd_def]
            by_cases hc : i.1 + 2 ≤ modelClassCountPlus (cutoffY x) q ω <;> simp [hc]
        | inr u =>
            simp only [modelThresholdInd_def]
            by_cases hc : 1 ≤ modelClassCountPlus (cutoffY x) q ω ∧
              1 ≤ modelClassCountMinus (cutoffY x) q ω <;> simp [hc]
      rw [hind, integral_indicator (MeasurableSet.of_discrete), integral_const, smul_eq_mul,
        mul_one, measureReal_restrict_apply (MeasurableSet.of_discrete), Set.univ_inter]
    have hcard_le : (Q_small.card : ℝ) ≤ Real.exp (5 * Real.iterLog 3 x) := by
      have hsub : Q_small ⊆ Finset.Icc 1 ⌊cutoffQ x⌋₊ := fun q hq ↦ by
        have h1 := (Finset.mem_filter.mp hq).1
        exact Finset.mem_Icc.mpr ⟨(Nat.one_lt_of_mem_primesLE h1).le, Nat.le_of_mem_primesLE h1⟩
      have h1 : (Q_small.card : ℝ) ≤ (Finset.Icc 1 ⌊cutoffQ x⌋₊).card := by
        exact_mod_cast Finset.card_le_card hsub
      have h2 : ((Finset.Icc 1 ⌊cutoffQ x⌋₊).card : ℝ) = (⌊cutoffQ x⌋₊ : ℝ) := by
        simp [Nat.card_Icc]
      have h3 : (⌊cutoffQ x⌋₊ : ℝ) ≤ cutoffQ x :=
        Nat.floor_le (by rw [cutoffQ_def]; positivity)
      have h4 : cutoffQ x = Real.exp (5 * Real.iterLog 3 x) := by
        rw [cutoffQ_def, Real.iterLog_succ 2 x, ← Real.rpow_natCast,
          Real.rpow_def_of_pos hl2_pos]
        congr 1; push_cast; ring
      linarith
    have hsum_le : ∑ q ∈ Q_small, ∫ ω, (1 - modelThresholdInd (cutoffY x) h q ω) ∂P ≤
        (Q_small.card : ℝ) * (C_K * Real.exp (-(Real.iterLog 3 x) ^ 2 / 4)) := by
      rw [Finset.sum_congr rfl hterm_eq]
      calc ∑ q ∈ Q_small, P.real {ω | modelThresholdInd (cutoffY x) h q ω = 0}
          ≤ ∑ _q ∈ Q_small, (C_K * Real.exp (-(Real.iterLog 3 x) ^ 2 / 4)) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hq' := Finset.mem_filter.mp hq
            exact hx q (Nat.prime_of_mem_primesLE hq'.1) hq'.2.1 hq'.2.2 h
        _ = (Q_small.card : ℝ) * (C_K * Real.exp (-(Real.iterLog 3 x) ^ 2 / 4)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    calc ∫ ω, ((∑ q ∈ Q_small, modelThresholdInd (cutoffY x) h q ω) -
            (Q_small.card : ℝ)) ^ 2 ∂P
        ≤ (Q_small.card : ℝ) * ((Q_small.card : ℝ) *
            (C_K * Real.exp (-(Real.iterLog 3 x) ^ 2 / 4))) := by
          refine hint_le.trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))
      _ ≤ Real.exp (5 * Real.iterLog 3 x) * (Real.exp (5 * Real.iterLog 3 x) *
            (C_K * Real.exp (-(Real.iterLog 3 x) ^ 2 / 4))) := by
          gcongr
      _ = C_K * Real.exp (10 * Real.iterLog 3 x - (Real.iterLog 3 x) ^ 2 / 4) := by
          rw [← mul_assoc, mul_left_comm _ C_K, ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_x
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- Small-output `L²` concentration for the model coordinates `Z_{i,q}` (`5 ≤ q < z(x)`):
for `i = 0, 1` the sum concentrates on `#{5 ≤ q < z(x)}`, and for `2 ≤ i ≤ K` it concentrates
on `0`. -/
theorem tendsto_integral_sq_small_output_modelCoordSum_sub_zero (K : ℕ) (hK : 2 ≤ K)
    (i : Fin (K + 1)) :
    Tendsto (fun x : ℝ ↦ ∫ ω,
        ((∑ q ∈ (Nat.primesLE ⌊cutoffQ x⌋₊).filter
            (fun q : ℕ ↦ 5 ≤ q ∧ (q : ℝ) < cutoffZ x),
          modelCoordInd K (cutoffY x) i q ω) -
          (if i.1 ≤ 1 then
            (((Nat.primesLE ⌊cutoffQ x⌋₊).filter
              (fun q : ℕ ↦ 5 ≤ q ∧ (q : ℝ) < cutoffZ x)).card : ℝ)
          else 0)) ^ 2
        ∂bernoulliPrimeMeasure (cutoffY x))
      atTop (𝓝 0) := by
  by_cases hi0 : i.1 = 0
  · have hi1 : i.1 ≤ 1 := by omega
    simp only [hi1, ↓reduceIte]
    have h0 : Tendsto (fun x : ℝ ↦ ∫ ω,
        ((∑ q ∈ (Nat.primesLE ⌊cutoffQ x⌋₊).filter
            (fun q : ℕ ↦ 5 ≤ q ∧ (q : ℝ) < cutoffZ x),
          modelThresholdInd (K := K + 1) (cutoffY x) (Sum.inl ⟨0, by omega⟩) q ω) -
          (((Nat.primesLE ⌊cutoffQ x⌋₊).filter
            (fun q : ℕ ↦ 5 ≤ q ∧ (q : ℝ) < cutoffZ x)).card : ℝ)) ^ 2
        ∂bernoulliPrimeMeasure (cutoffY x)) atTop (𝓝 0) :=
      tendsto_integral_sq_small_output_sub_zero (K + 1) (by omega) (Sum.inl ⟨0, by omega⟩)
    refine h0.congr (fun x ↦ integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
    congr 2; refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp [modelCoordInd_def, hi0, modelThresholdInd_def]
  · by_cases hi1 : i.1 = 1
    · have hle1 : i.1 ≤ 1 := by omega
      simp only [hle1, ↓reduceIte]
      have h1 : Tendsto (fun x : ℝ ↦ ∫ ω,
          ((∑ q ∈ (Nat.primesLE ⌊cutoffQ x⌋₊).filter
              (fun q : ℕ ↦ 5 ≤ q ∧ (q : ℝ) < cutoffZ x),
            modelThresholdInd (K := K + 1) (cutoffY x) (Sum.inr ()) q ω) -
            (((Nat.primesLE ⌊cutoffQ x⌋₊).filter
              (fun q : ℕ ↦ 5 ≤ q ∧ (q : ℝ) < cutoffZ x)).card : ℝ)) ^ 2
          ∂bernoulliPrimeMeasure (cutoffY x)) atTop (𝓝 0) :=
        tendsto_integral_sq_small_output_sub_zero (K + 1) (by omega) (Sum.inr ())
      refine h1.congr (fun x ↦ integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
      congr 2; refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [modelCoordInd_def, hi1, modelThresholdInd_def]
    · have hi_nle : ¬ i.1 ≤ 1 := by omega
      simp only [hi_nle, ↓reduceIte, sub_zero]
      have hik : i.1 ≤ K := Nat.lt_succ_iff.mp i.2
      let ha : Fin (K + 1) ⊕ Unit := Sum.inl ⟨i.1 - 2, by omega⟩
      let hb : Fin (K + 1) ⊕ Unit := Sum.inl ⟨i.1 - 1, by omega⟩
      have hta := tendsto_integral_sq_small_output_sub_zero (K + 1) (by omega) ha
      have htb := tendsto_integral_sq_small_output_sub_zero (K + 1) (by omega) hb
      have hlim := (hta.const_mul 2).add (htb.const_mul 2)
      simp only [mul_zero, add_zero] at hlim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun x ↦ ?_)
      let Q_small := (Nat.primesLE ⌊cutoffQ x⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ (q : ℝ) < cutoffZ x)
      let P := bernoulliPrimeMeasure (cutoffY x)
      have hpt : ∀ ω, (∑ q ∈ Q_small, modelCoordInd K (cutoffY x) i q ω) ^ 2 ≤
          2 * ((∑ q ∈ Q_small, modelThresholdInd (cutoffY x) ha q ω) -
              (Q_small.card : ℝ)) ^ 2 +
            2 * ((∑ q ∈ Q_small, modelThresholdInd (cutoffY x) hb q ω) -
              (Q_small.card : ℝ)) ^ 2 := fun ω ↦ by
        have hdiff : ∑ q ∈ Q_small, modelCoordInd K (cutoffY x) i q ω =
            (∑ q ∈ Q_small, modelThresholdInd (cutoffY x) ha q ω - (Q_small.card : ℝ)) -
              (∑ q ∈ Q_small, modelThresholdInd (cutoffY x) hb q ω - (Q_small.card : ℝ)) := by
          have hs : ∀ q ∈ Q_small, modelCoordInd K (cutoffY x) i q ω =
              modelThresholdInd (cutoffY x) ha q ω - modelThresholdInd (cutoffY x) hb q ω := by
            intro q _
            simp only [modelCoordInd_def, hi0, hi1, ↓reduceIte, modelThresholdInd_def, ha, hb]
            rw [show i.1 - 2 + 2 = i.1 by omega, show i.1 - 1 + 2 = i.1 + 1 by omega]
            by_cases hle1 : i.1 ≤ modelClassCountPlus (cutoffY x) q ω <;>
              by_cases hle2 : i.1 + 1 ≤ modelClassCountPlus (cutoffY x) q ω
            · have hne : modelClassCountPlus (cutoffY x) q ω ≠ i.1 := by omega
              simp [hle1, hle2, hne]
            · have heq : modelClassCountPlus (cutoffY x) q ω = i.1 := by omega
              simp [heq]
            · omega
            · have hne : modelClassCountPlus (cutoffY x) q ω ≠ i.1 := by omega
              simp [hle1, hle2, hne]
          rw [Finset.sum_congr rfl hs, Finset.sum_sub_distrib]; ring
        rw [hdiff]
        nlinarith [sq_nonneg ((∑ q ∈ Q_small, modelThresholdInd (cutoffY x) ha q ω -
            (Q_small.card : ℝ)) +
          (∑ q ∈ Q_small, modelThresholdInd (cutoffY x) hb q ω - (Q_small.card : ℝ)))]
      calc ∫ ω, (∑ q ∈ Q_small, modelCoordInd K (cutoffY x) i q ω) ^ 2 ∂P
          ≤ ∫ ω, 2 * ((∑ q ∈ Q_small, modelThresholdInd (cutoffY x) ha q ω) -
                (Q_small.card : ℝ)) ^ 2 +
              2 * ((∑ q ∈ Q_small, modelThresholdInd (cutoffY x) hb q ω) -
                (Q_small.card : ℝ)) ^ 2 ∂P :=
            integral_mono Integrable.of_finite Integrable.of_finite hpt
        _ = 2 * ∫ ω, ((∑ q ∈ Q_small, modelThresholdInd (cutoffY x) ha q ω) -
                (Q_small.card : ℝ)) ^ 2 ∂P +
              2 * ∫ ω, ((∑ q ∈ Q_small, modelThresholdInd (cutoffY x) hb q ω) -
                (Q_small.card : ℝ)) ^ 2 ∂P := by
            rw [integral_add Integrable.of_finite Integrable.of_finite,
              integral_const_mul, integral_const_mul]

end SmallOutputs

end ProbabilityTheory

end
