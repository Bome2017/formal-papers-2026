module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umesh Vangapally, Wenhan Wu, Chen Chen,
   Zhishuai Guo, "Communication-Efficient Federated AUC Maximization with Cyclic Client
   Participation", arXiv:2601.01649, https://arxiv.org/abs/2601.01649. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01649.MinimaxTheorem
public import Papers.arxiv_2601_01649.PairwiseTheorem

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples Documenting Formalization Notes for `arXiv:2601.01649`

This module provides compiling counterexamples under standard Lean axioms documenting the exact
conditions under which literal source claims require refinement (matching `README.md`
`## Formalization Notes`):
* `counterexample_osfm_partial_group`: refutes the literal `M < G₀` statement of
  `lem:one_stage_codaplus` at `σ = 0` when the finite-population client-sampling variance term is
  omitted.
* `counterexample_osfm_double_average_jensen`: refutes the Jensen step (`gap_relax`) for the
  literal Algorithm 1 line 818 double average `(E K)⁻¹ ∑_{e, k} (v^{e, k}, α^{e, k})` (under both
  0-indexed and 1-indexed conventions), confirming that epoch-boundary averaging `osfmAvgOutput`
  is required.
* `counterexample_osfp_partial_group`: refutes the literal `M < G₀` statement of `thm:fed_pairwise`
  at `σ = 0` when the finite-population client-sampling variance term is omitted.
-/

public section

namespace Papers.arxiv_2601_01649

open scoped BigOperators RealInnerProductSpace
open Cslib.Probability.PMF


section PrivateHelpers

/-- Vector expectation in `ℝ` agrees with scalar `pmfExp`. -/
private theorem pmfExpVec_real_eq {Ω : Type*} [Fintype Ω] (p : PMF Ω) (f : Ω → ℝ) :
    pmfExpVec p f = pmfExp p f := by
  rw [pmfExpVec_eq_sum, pmfExp_eq_sum]
  simp only [smul_eq_mul]

/-- Point-mass product distribution equals `PMF.pure`. -/
private theorem pmf_pi_pure {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Finite (α i)] (a : ∀ i, α i) :
    Cslib.Probability.PMF.pi (fun i => PMF.pure (a i)) = PMF.pure a := by
  classical
  ext x
  rw [Cslib.Probability.PMF.pi_apply, PMF.pure_apply]
  by_cases hx : x = a
  · subst hx; simp only [PMF.pure_apply_self, Finset.prod_const_one, ↓reduceIte]
  · have hex : ∃ i, x i ≠ a i := by
      by_contra h; push Not at h; exact hx (funext h)
    obtain ⟨i, hi⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [PMF.pure_apply, hi, ↓reduceIte])]
    simp only [hx, ↓reduceIte]

/-- Point-mass product expectation: `pmfExp (PMF.pi (fun i => PMF.pure (a i))) f = f a`. -/
private theorem pmfExp_pi_pure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (a : ∀ i, α i) (f : (∀ i, α i) → ℝ) :
    pmfExp (Cslib.Probability.PMF.pi fun i => PMF.pure (a i)) f = f a := by
  rw [pmf_pi_pure, pmfExp_pure]

/-- Base step of `osfmLocalIter` (primal component) derived from `osfmLocalIter_fst_sub`. -/
theorem osfmLocalIter_zero_fst {V Z : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [Fintype Z]
    (P : FederatedMinimaxObj V Z) (center : V) (γ η : ℝ) {I : ℕ}
    (k : Fin P.K) (m : Fin P.G₀) (z : Fin I → Z) (v₀ : V) (α₀ : ℝ) :
    (P.osfmLocalIter center γ η k m z v₀ α₀ 0).1 = v₀ := by
  have h := P.osfmLocalIter_fst_sub center γ η k m z v₀ α₀ 0 (Nat.zero_le I)
  simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, smul_zero, neg_zero] at h
  exact sub_eq_zero.mp h

/-- Base step of `osfmLocalIter` (dual component) derived from `osfmLocalIter_snd_sub`. -/
theorem osfmLocalIter_zero_snd {V Z : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [Fintype Z]
    (P : FederatedMinimaxObj V Z) (center : V) (γ η : ℝ) {I : ℕ}
    (k : Fin P.K) (m : Fin P.G₀) (z : Fin I → Z) (v₀ : V) (α₀ : ℝ) :
    (P.osfmLocalIter center γ η k m z v₀ α₀ 0).2 = α₀ := by
  have h := P.osfmLocalIter_snd_sub center γ η k m z v₀ α₀ 0 (Nat.zero_le I)
  simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, mul_zero] at h
  exact sub_eq_zero.mp h

/-- One-step recurrence of `osfmLocalIter` (primal) for `t < I`. -/
theorem osfmLocalIter_succ_fst {V Z : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [Fintype Z]
    (P : FederatedMinimaxObj V Z) (center : V) (γ η : ℝ) {I : ℕ}
    (k : Fin P.K) (m : Fin P.G₀) (z : Fin I → Z) (v₀ : V) (α₀ : ℝ)
    {t : ℕ} (ht : t < I) :
    (P.osfmLocalIter center γ η k m z v₀ α₀ (t + 1)).1 =
      (P.osfmLocalIter center γ η k m z v₀ α₀ t).1 -
        η • P.stageSampleGradV center γ k m
          (P.osfmLocalIter center γ η k m z v₀ α₀ t).1
          (P.osfmLocalIter center γ η k m z v₀ α₀ t).2 (z ⟨t, ht⟩) := by
  have h1 := P.osfmLocalIter_fst_sub center γ η k m z v₀ α₀ (t + 1) ht
  have h0 := P.osfmLocalIter_fst_sub center γ η k m z v₀ α₀ t ht.le
  have hdiff : (∑ j : Fin I, if j.1 < t + 1 then
        let st := P.osfmLocalIter center γ η k m z v₀ α₀ j.1
        P.stageSampleGradV center γ k m st.1 st.2 (z j) else 0) -
      (∑ j : Fin I, if j.1 < t then
        let st := P.osfmLocalIter center γ η k m z v₀ α₀ j.1
        P.stageSampleGradV center γ k m st.1 st.2 (z j) else 0) =
      P.stageSampleGradV center γ k m
        (P.osfmLocalIter center γ η k m z v₀ α₀ t).1
        (P.osfmLocalIter center γ η k m z v₀ α₀ t).2 (z ⟨t, ht⟩) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨t, ht⟩]
    · simp only [Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte, sub_zero]
    · intro j _ hj
      have hjv : j.1 ≠ t := fun h => hj (Fin.ext h)
      by_cases hlt : j.1 < t
      · have hlt1 : j.1 < t + 1 := Nat.lt_succ_of_lt hlt
        simp only [hlt, hlt1, ↓reduceIte, sub_self]
      · have hlt1 : ¬ j.1 < t + 1 := by omega
        simp only [hlt, hlt1, ↓reduceIte, sub_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsub : (P.osfmLocalIter center γ η k m z v₀ α₀ (t + 1)).1 -
      (P.osfmLocalIter center γ η k m z v₀ α₀ t).1 =
      -(η • P.stageSampleGradV center γ k m
        (P.osfmLocalIter center γ η k m z v₀ α₀ t).1
        (P.osfmLocalIter center γ η k m z v₀ α₀ t).2 (z ⟨t, ht⟩)) := by
    calc (P.osfmLocalIter center γ η k m z v₀ α₀ (t + 1)).1 -
            (P.osfmLocalIter center γ η k m z v₀ α₀ t).1
        = ((P.osfmLocalIter center γ η k m z v₀ α₀ (t + 1)).1 - v₀) -
            ((P.osfmLocalIter center γ η k m z v₀ α₀ t).1 - v₀) := by abel
      _ = -(η • ((∑ j : Fin I, if j.1 < t + 1 then
            let st := P.osfmLocalIter center γ η k m z v₀ α₀ j.1
            P.stageSampleGradV center γ k m st.1 st.2 (z j) else 0) -
          (∑ j : Fin I, if j.1 < t then
            let st := P.osfmLocalIter center γ η k m z v₀ α₀ j.1
            P.stageSampleGradV center γ k m st.1 st.2 (z j) else 0))) := by
          rw [h1, h0, smul_sub]; abel
      _ = _ := by rw [hdiff]
  calc (P.osfmLocalIter center γ η k m z v₀ α₀ (t + 1)).1
      = (P.osfmLocalIter center γ η k m z v₀ α₀ t).1 +
          ((P.osfmLocalIter center γ η k m z v₀ α₀ (t + 1)).1 -
            (P.osfmLocalIter center γ η k m z v₀ α₀ t).1) := by abel
    _ = _ := by rw [hsub, sub_eq_add_neg]

/-- One-step recurrence of `osfmLocalIter` (dual) for `t < I`. -/
theorem osfmLocalIter_succ_snd {V Z : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [Fintype Z]
    (P : FederatedMinimaxObj V Z) (center : V) (γ η : ℝ) {I : ℕ}
    (k : Fin P.K) (m : Fin P.G₀) (z : Fin I → Z) (v₀ : V) (α₀ : ℝ)
    {t : ℕ} (ht : t < I) :
    (P.osfmLocalIter center γ η k m z v₀ α₀ (t + 1)).2 =
      (P.osfmLocalIter center γ η k m z v₀ α₀ t).2 +
        η * P.stageSampleGradAlpha center γ k m
          (P.osfmLocalIter center γ η k m z v₀ α₀ t).1
          (P.osfmLocalIter center γ η k m z v₀ α₀ t).2 (z ⟨t, ht⟩) := by
  have h1 := P.osfmLocalIter_snd_sub center γ η k m z v₀ α₀ (t + 1) ht
  have h0 := P.osfmLocalIter_snd_sub center γ η k m z v₀ α₀ t ht.le
  have hdiff : (∑ j : Fin I, if j.1 < t + 1 then
        let st := P.osfmLocalIter center γ η k m z v₀ α₀ j.1
        P.stageSampleGradAlpha center γ k m st.1 st.2 (z j) else 0) -
      (∑ j : Fin I, if j.1 < t then
        let st := P.osfmLocalIter center γ η k m z v₀ α₀ j.1
        P.stageSampleGradAlpha center γ k m st.1 st.2 (z j) else 0) =
      P.stageSampleGradAlpha center γ k m
        (P.osfmLocalIter center γ η k m z v₀ α₀ t).1
        (P.osfmLocalIter center γ η k m z v₀ α₀ t).2 (z ⟨t, ht⟩) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨t, ht⟩]
    · simp only [Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte, sub_zero]
    · intro j _ hj
      have hjv : j.1 ≠ t := fun h => hj (Fin.ext h)
      by_cases hlt : j.1 < t
      · have hlt1 : j.1 < t + 1 := Nat.lt_succ_of_lt hlt
        simp only [hlt, hlt1, ↓reduceIte, sub_self]
      · have hlt1 : ¬ j.1 < t + 1 := by omega
        simp only [hlt, hlt1, ↓reduceIte, sub_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsub : (P.osfmLocalIter center γ η k m z v₀ α₀ (t + 1)).2 -
      (P.osfmLocalIter center γ η k m z v₀ α₀ t).2 =
      η * P.stageSampleGradAlpha center γ k m
        (P.osfmLocalIter center γ η k m z v₀ α₀ t).1
        (P.osfmLocalIter center γ η k m z v₀ α₀ t).2 (z ⟨t, ht⟩) := by
    calc (P.osfmLocalIter center γ η k m z v₀ α₀ (t + 1)).2 -
            (P.osfmLocalIter center γ η k m z v₀ α₀ t).2
        = ((P.osfmLocalIter center γ η k m z v₀ α₀ (t + 1)).2 - α₀) -
            ((P.osfmLocalIter center γ η k m z v₀ α₀ t).2 - α₀) := by ring
      _ = η * ((∑ j : Fin I, if j.1 < t + 1 then
            let st := P.osfmLocalIter center γ η k m z v₀ α₀ j.1
            P.stageSampleGradAlpha center γ k m st.1 st.2 (z j) else 0) -
          (∑ j : Fin I, if j.1 < t then
            let st := P.osfmLocalIter center γ η k m z v₀ α₀ j.1
            P.stageSampleGradAlpha center γ k m st.1 st.2 (z j) else 0)) := by
          rw [h1, h0, mul_sub]
      _ = _ := by rw [hdiff]
  linarith

/-- Base step of `osfpLocalIter` derived from `osfpLocalIter_sub`. -/
theorem osfpLocalIter_zero {W Z : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [Fintype Z]
    (P : FederatedPairwiseObj W Z) (η : ℝ) {I : ℕ} (k : Fin P.K) (j : Fin P.M) (m : Fin P.G₀)
    (z₁ z₂ : Fin I → Z) (buf₁ buf₂ : OsfpSlot P.K P.M I → ℝ)
    (π₁ π₂ : Equiv.Perm (OsfpSlot P.K P.M I)) (w₀ : W) :
    P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ 0 = w₀ := by
  have h := P.osfpLocalIter_sub η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ 0 (Nat.zero_le I)
  simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, smul_zero, neg_zero] at h
  exact sub_eq_zero.mp h

/-- One-step recurrence of `osfpLocalIter` for `t < I`. -/
theorem osfpLocalIter_succ {W Z : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [Fintype Z]
    (P : FederatedPairwiseObj W Z) (η : ℝ) {I : ℕ} (k : Fin P.K) (j : Fin P.M) (m : Fin P.G₀)
    (z₁ z₂ : Fin I → Z) (buf₁ buf₂ : OsfpSlot P.K P.M I → ℝ)
    (π₁ π₂ : Equiv.Perm (OsfpSlot P.K P.M I)) (w₀ : W) {t : ℕ} (ht : t < I) :
    P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ (t + 1) =
      let wt := P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ t
      wt - η • (P.G1Score wt (z₁ ⟨t, ht⟩) (buf₂ (π₁ (k, j, ⟨t, ht⟩))) +
        P.G2Score (buf₁ (π₂ (k, j, ⟨t, ht⟩))) wt (z₂ ⟨t, ht⟩)) := by
  have h1 := P.osfpLocalIter_sub η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ (t + 1) ht
  have h0 := P.osfpLocalIter_sub η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ t ht.le
  have hdiff : (∑ s : Fin I, if s.1 < t + 1 then
        let ws := P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ s.1
        P.G1Score ws (z₁ s) (buf₂ (π₁ (k, j, s))) +
        P.G2Score (buf₁ (π₂ (k, j, s))) ws (z₂ s) else 0) -
      (∑ s : Fin I, if s.1 < t then
        let ws := P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ s.1
        P.G1Score ws (z₁ s) (buf₂ (π₁ (k, j, s))) +
        P.G2Score (buf₁ (π₂ (k, j, s))) ws (z₂ s) else 0) =
      let wt := P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ t
      P.G1Score wt (z₁ ⟨t, ht⟩) (buf₂ (π₁ (k, j, ⟨t, ht⟩))) +
        P.G2Score (buf₁ (π₂ (k, j, ⟨t, ht⟩))) wt (z₂ ⟨t, ht⟩) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨t, ht⟩]
    · simp only [Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte, sub_zero]
    · intro s _ hs
      have hsv : s.1 ≠ t := fun h => hs (Fin.ext h)
      by_cases hlt : s.1 < t
      · have hlt1 : s.1 < t + 1 := Nat.lt_succ_of_lt hlt
        simp only [hlt, hlt1, ↓reduceIte, sub_self]
      · have hlt1 : ¬ s.1 < t + 1 := by omega
        simp only [hlt, hlt1, ↓reduceIte, sub_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsub : P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ (t + 1) -
      P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ t =
      -(η • (let wt := P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ t
        P.G1Score wt (z₁ ⟨t, ht⟩) (buf₂ (π₁ (k, j, ⟨t, ht⟩))) +
        P.G2Score (buf₁ (π₂ (k, j, ⟨t, ht⟩))) wt (z₂ ⟨t, ht⟩))) := by
    calc P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ (t + 1) -
            P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ t
        = (P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ (t + 1) - w₀) -
            (P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ t - w₀) := by abel
      _ = -(η • ((∑ s : Fin I, if s.1 < t + 1 then
            let ws := P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ s.1
            P.G1Score ws (z₁ s) (buf₂ (π₁ (k, j, s))) +
            P.G2Score (buf₁ (π₂ (k, j, s))) ws (z₂ s) else 0) -
          (∑ s : Fin I, if s.1 < t then
            let ws := P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ s.1
            P.G1Score ws (z₁ s) (buf₂ (π₁ (k, j, s))) +
            P.G2Score (buf₁ (π₂ (k, j, s))) ws (z₂ s) else 0))) := by
          rw [h1, h0, smul_sub]; abel
      _ = _ := by rw [hdiff]
  calc P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ (t + 1)
      = P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ t +
          (P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ (t + 1) -
            P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ t) := by abel
    _ = _ := by rw [hsub, sub_eq_add_neg]

/-- Base step of `osfpGroupPrefix` derived from `osfpGroupPrefix_sub`. -/
theorem osfpGroupPrefix_zero {W Z : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [Fintype Z]
    (P : FederatedPairwiseObj W Z) (η : ℝ) {I : ℕ} (hM1 : 1 ≤ P.M)
    (ω : OsfpEpochSample P.K P.G₀ P.M I Z)
    (buf₁ buf₂ : OsfpSlot P.K P.M I → ℝ) (w₀ : W) :
    P.osfpGroupPrefix η ω buf₁ buf₂ w₀ 0 = w₀ := by
  have h := P.osfpGroupPrefix_sub η hM1 ω buf₁ buf₂ w₀ 0 (Nat.zero_le P.K)
  simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, smul_zero] at h
  exact sub_eq_zero.mp h

/-- One-step group average recurrence of `osfpGroupPrefix` for `q < K`. -/
theorem osfpGroupPrefix_succ {W Z : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [Fintype Z]
    (P : FederatedPairwiseObj W Z) (η : ℝ) {I : ℕ} (hM1 : 1 ≤ P.M)
    (ω : OsfpEpochSample P.K P.G₀ P.M I Z)
    (buf₁ buf₂ : OsfpSlot P.K P.M I → ℝ) (w₀ : W) {q : ℕ} (hq : q < P.K) :
    P.osfpGroupPrefix η ω buf₁ buf₂ w₀ (q + 1) =
      let wq := P.osfpGroupPrefix η ω buf₁ buf₂ w₀ q
      ((P.M : ℝ)⁻¹) • ∑ j : Fin P.M,
        let m := subsetEnum (ω.S ⟨q, hq⟩) j
        P.osfpLocalIter η ⟨q, hq⟩ j m (ω.z₁ ⟨q, hq⟩ m) (ω.z₂ ⟨q, hq⟩ m)
          buf₁ buf₂ ω.π₁ ω.π₂ wq I := by
  have hMpos : (0 : ℝ) < P.M := Nat.cast_pos.mpr hM1
  have h1 := P.osfpGroupPrefix_sub η hM1 ω buf₁ buf₂ w₀ (q + 1) hq
  have h0 := P.osfpGroupPrefix_sub η hM1 ω buf₁ buf₂ w₀ q hq.le
  let wq := P.osfpGroupPrefix η ω buf₁ buf₂ w₀ q
  have hdiff : (∑ k : Fin P.K, if k.1 < q + 1 then
        ∑ j : Fin P.M, ∑ t : Fin I,
          let m := subsetEnum (ω.S k) j
          let wk := P.osfpGroupPrefix η ω buf₁ buf₂ w₀ k.1
          let wt := P.osfpLocalIter η k j m (ω.z₁ k m) (ω.z₂ k m) buf₁ buf₂ ω.π₁ ω.π₂ wk t.1
          P.G1Score wt (ω.z₁ k m t) (buf₂ (ω.π₁ (k, j, t))) +
          P.G2Score (buf₁ (ω.π₂ (k, j, t))) wt (ω.z₂ k m t) else 0) -
      (∑ k : Fin P.K, if k.1 < q then
        ∑ j : Fin P.M, ∑ t : Fin I,
          let m := subsetEnum (ω.S k) j
          let wk := P.osfpGroupPrefix η ω buf₁ buf₂ w₀ k.1
          let wt := P.osfpLocalIter η k j m (ω.z₁ k m) (ω.z₂ k m) buf₁ buf₂ ω.π₁ ω.π₂ wk t.1
          P.G1Score wt (ω.z₁ k m t) (buf₂ (ω.π₁ (k, j, t))) +
          P.G2Score (buf₁ (ω.π₂ (k, j, t))) wt (ω.z₂ k m t) else 0) =
      ∑ j : Fin P.M, ∑ t : Fin I,
        let m := subsetEnum (ω.S ⟨q, hq⟩) j
        let wt := P.osfpLocalIter η ⟨q, hq⟩ j m (ω.z₁ ⟨q, hq⟩ m) (ω.z₂ ⟨q, hq⟩ m)
          buf₁ buf₂ ω.π₁ ω.π₂ wq t.1
        P.G1Score wt (ω.z₁ ⟨q, hq⟩ m t) (buf₂ (ω.π₁ (⟨q, hq⟩, j, t))) +
        P.G2Score (buf₁ (ω.π₂ (⟨q, hq⟩, j, t))) wt (ω.z₂ ⟨q, hq⟩ m t) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨q, hq⟩]
    · simp only [Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte, sub_zero, wq]
    · intro k _ hk
      have hkv : k.1 ≠ q := fun h => hk (Fin.ext h)
      by_cases hlt : k.1 < q
      · have hlt1 : k.1 < q + 1 := Nat.lt_succ_of_lt hlt
        simp only [hlt, hlt1, ↓reduceIte, sub_self]
      · have hlt1 : ¬ k.1 < q + 1 := by omega
        simp only [hlt, hlt1, ↓reduceIte, sub_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hstep : P.osfpGroupPrefix η ω buf₁ buf₂ w₀ (q + 1) - wq =
      ((P.M : ℝ)⁻¹) • ∑ j : Fin P.M,
        (let m := subsetEnum (ω.S ⟨q, hq⟩) j
         P.osfpLocalIter η ⟨q, hq⟩ j m (ω.z₁ ⟨q, hq⟩ m) (ω.z₂ ⟨q, hq⟩ m)
          buf₁ buf₂ ω.π₁ ω.π₂ wq I - wq) := by
    have hloc : ∀ j : Fin P.M,
        (let m := subsetEnum (ω.S ⟨q, hq⟩) j
         P.osfpLocalIter η ⟨q, hq⟩ j m (ω.z₁ ⟨q, hq⟩ m) (ω.z₂ ⟨q, hq⟩ m)
          buf₁ buf₂ ω.π₁ ω.π₂ wq I - wq) =
        -(η • ∑ t : Fin I,
          let m := subsetEnum (ω.S ⟨q, hq⟩) j
          let wt := P.osfpLocalIter η ⟨q, hq⟩ j m (ω.z₁ ⟨q, hq⟩ m) (ω.z₂ ⟨q, hq⟩ m)
            buf₁ buf₂ ω.π₁ ω.π₂ wq t.1
          P.G1Score wt (ω.z₁ ⟨q, hq⟩ m t) (buf₂ (ω.π₁ (⟨q, hq⟩, j, t))) +
          P.G2Score (buf₁ (ω.π₂ (⟨q, hq⟩, j, t))) wt (ω.z₂ ⟨q, hq⟩ m t)) := fun j => by
      simpa only [Fin.is_lt, ↓reduceIte] using
        P.osfpLocalIter_sub η ⟨q, hq⟩ j (subsetEnum (ω.S ⟨q, hq⟩) j)
          (ω.z₁ ⟨q, hq⟩ (subsetEnum (ω.S ⟨q, hq⟩) j))
          (ω.z₂ ⟨q, hq⟩ (subsetEnum (ω.S ⟨q, hq⟩) j)) buf₁ buf₂ ω.π₁ ω.π₂ wq I le_rfl
    calc P.osfpGroupPrefix η ω buf₁ buf₂ w₀ (q + 1) - wq
        = (P.osfpGroupPrefix η ω buf₁ buf₂ w₀ (q + 1) - w₀) -
            (P.osfpGroupPrefix η ω buf₁ buf₂ w₀ q - w₀) := by abel
      _ = -(η * (P.M : ℝ)⁻¹) • ((∑ k : Fin P.K, if k.1 < q + 1 then
            ∑ j : Fin P.M, ∑ t : Fin I,
              let m := subsetEnum (ω.S k) j
              let wk := P.osfpGroupPrefix η ω buf₁ buf₂ w₀ k.1
              let wt := P.osfpLocalIter η k j m (ω.z₁ k m) (ω.z₂ k m) buf₁ buf₂ ω.π₁ ω.π₂ wk t.1
              P.G1Score wt (ω.z₁ k m t) (buf₂ (ω.π₁ (k, j, t))) +
              P.G2Score (buf₁ (ω.π₂ (k, j, t))) wt (ω.z₂ k m t) else 0) -
          (∑ k : Fin P.K, if k.1 < q then
            ∑ j : Fin P.M, ∑ t : Fin I,
              let m := subsetEnum (ω.S k) j
              let wk := P.osfpGroupPrefix η ω buf₁ buf₂ w₀ k.1
              let wt := P.osfpLocalIter η k j m (ω.z₁ k m) (ω.z₂ k m) buf₁ buf₂ ω.π₁ ω.π₂ wk t.1
              P.G1Score wt (ω.z₁ k m t) (buf₂ (ω.π₁ (k, j, t))) +
              P.G2Score (buf₁ (ω.π₂ (k, j, t))) wt (ω.z₂ k m t) else 0)) := by
          rw [h1, h0, smul_sub]
      _ = ((P.M : ℝ)⁻¹) • ∑ j : Fin P.M, -(η • ∑ t : Fin I,
            let m := subsetEnum (ω.S ⟨q, hq⟩) j
            let wt := P.osfpLocalIter η ⟨q, hq⟩ j m (ω.z₁ ⟨q, hq⟩ m) (ω.z₂ ⟨q, hq⟩ m)
              buf₁ buf₂ ω.π₁ ω.π₂ wq t.1
            P.G1Score wt (ω.z₁ ⟨q, hq⟩ m t) (buf₂ (ω.π₁ (⟨q, hq⟩, j, t))) +
            P.G2Score (buf₁ (ω.π₂ (⟨q, hq⟩, j, t))) wt (ω.z₂ ⟨q, hq⟩ m t)) := by
          rw [hdiff, Finset.sum_neg_distrib, ← Finset.smul_sum, smul_neg, smul_smul, neg_smul,
            mul_comm]
      _ = _ := by congr 1; exact Finset.sum_congr rfl fun j _ => (hloc j).symm
  have havg : ((P.M : ℝ)⁻¹) • ∑ j : Fin P.M,
        (let m := subsetEnum (ω.S ⟨q, hq⟩) j
         P.osfpLocalIter η ⟨q, hq⟩ j m (ω.z₁ ⟨q, hq⟩ m) (ω.z₂ ⟨q, hq⟩ m)
          buf₁ buf₂ ω.π₁ ω.π₂ wq I - wq) =
      (((P.M : ℝ)⁻¹) • ∑ j : Fin P.M,
        let m := subsetEnum (ω.S ⟨q, hq⟩) j
        P.osfpLocalIter η ⟨q, hq⟩ j m (ω.z₁ ⟨q, hq⟩ m) (ω.z₂ ⟨q, hq⟩ m)
          buf₁ buf₂ ω.π₁ ω.π₂ wq I) - wq := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hMpos.ne', one_smul]
  rw [havg] at hstep
  exact sub_left_inj.mp hstep

/-- Gradient of `w ↦ √(1 + ‖w‖²)` in any real Hilbert space. -/
theorem hasGradientAt_sqrt_one_add_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (w : E) :
    HasGradientAt (fun u : E => Real.sqrt (1 + ‖u‖ ^ 2))
      ((Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ • w) w := by
  have hpos : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
  have hq : HasGradientAt (fun u : E => 1 + ‖u‖ ^ 2) ((2 : ℝ) • w) w := by
    have h1 : HasGradientAt (fun _ : E => (1 : ℝ)) 0 w := by
      rw [hasGradientAt_iff_hasFDerivAt, map_zero]; exact hasFDerivAt_const _ _
    have h2 : HasGradientAt (fun u : E => ((2 : ℝ) / 2) * ‖u - (0 : E)‖ ^ 2)
        ((2 : ℝ) • (w - 0)) w := hasGradientAt_half_mul_norm_sub_sq 2 0 w
    have h2' : HasGradientAt (fun u : E => ‖u‖ ^ 2) ((2 : ℝ) • w) w := by
      convert h2 using 1
      · ext u; simp only [sub_zero]; ring
      · simp only [sub_zero]
    simpa only [zero_add] using hasGradientAt_add h1 h2'
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (1 + ‖w‖ ^ 2))) (1 + ‖w‖ ^ 2) :=
    Real.hasDerivAt_sqrt hpos.ne'
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp := hsqrt.comp_hasFDerivAt w hq.hasFDerivAt
  have hdual : (InnerProductSpace.toDual ℝ E) ((Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ • w) =
      (1 / (2 * Real.sqrt (1 + ‖w‖ ^ 2))) • (InnerProductSpace.toDual ℝ E) ((2 : ℝ) • w) := by
    rw [← map_smul, smul_smul]
    congr 2
    have hr : Real.sqrt (1 + ‖w‖ ^ 2) ≠ 0 := by positivity
    field_simp [hr]
  exact hdual ▸ hcomp

/-- Global `2`-Lipschitzness of `w ↦ (√(1 + ‖w‖²))⁻¹ • w` in any real Hilbert space. -/
theorem norm_inv_sqrt_smul_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w₁ w₂ : E) :
    ‖(Real.sqrt (1 + ‖w₁‖ ^ 2))⁻¹ • w₁ - (Real.sqrt (1 + ‖w₂‖ ^ 2))⁻¹ • w₂‖ ≤
      2 * ‖w₁ - w₂‖ := by
  set r₁ : ℝ := Real.sqrt (1 + ‖w₁‖ ^ 2)
  set r₂ : ℝ := Real.sqrt (1 + ‖w₂‖ ^ 2)
  have hr₁_ge : 1 ≤ r₁ := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖w₁‖])
  have hr₂_ge : 1 ≤ r₂ := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖w₂‖])
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₂_pos : 0 < r₂ := by linarith
  have hw₁_le : ‖w₁‖ ≤ r₁ := by
    rw [← Real.sqrt_sq (norm_nonneg w₁)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hw₂_le : ‖w₂‖ ≤ r₂ := by
    rw [← Real.sqrt_sq (norm_nonneg w₂)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsplit : r₁⁻¹ • w₁ - r₂⁻¹ • w₂ = r₁⁻¹ • (w₁ - w₂) + (r₁⁻¹ - r₂⁻¹) • w₂ := by
    rw [smul_sub, sub_smul]; abel
  rw [hsplit]
  have h1 : ‖r₁⁻¹ • (w₁ - w₂)‖ ≤ ‖w₁ - w₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₁_pos.le)]
    have hinv : r₁⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr₁_ge
    nlinarith [norm_nonneg (w₁ - w₂)]
  have h2 : ‖(r₁⁻¹ - r₂⁻¹) • w₂‖ ≤ ‖w₁ - w₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hdiff_id : r₁⁻¹ - r₂⁻¹ = (r₂ - r₁) / (r₁ * r₂) := by
      field_simp [hr₁_pos.ne', hr₂_pos.ne']
    have hsq_diff : r₂ ^ 2 - r₁ ^ 2 = (‖w₂‖ - ‖w₁‖) * (‖w₂‖ + ‖w₁‖) := by
      rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + ‖w₂‖ ^ 2),
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + ‖w₁‖ ^ 2)]
      ring
    have hlin : (r₂ - r₁) * (r₂ + r₁) = (‖w₂‖ - ‖w₁‖) * (‖w₂‖ + ‖w₁‖) := by
      linarith [hsq_diff]
    have hsum_pos : 0 < r₂ + r₁ := by linarith
    have habs_r : |r₂ - r₁| * (r₂ + r₁) ≤ ‖w₁ - w₂‖ * (r₂ + r₁) := by
      have heq : |r₂ - r₁| * (r₂ + r₁) = |‖w₂‖ - ‖w₁‖| * (‖w₂‖ + ‖w₁‖) := by
        rw [← abs_of_pos hsum_pos, ← abs_mul, hlin, abs_mul,
          abs_of_nonneg (add_nonneg (norm_nonneg w₂) (norm_nonneg w₁))]
      rw [heq]
      have htri : |‖w₂‖ - ‖w₁‖| ≤ ‖w₁ - w₂‖ := by
        rw [abs_sub_comm]; exact abs_norm_sub_norm_le w₁ w₂
      exact mul_le_mul htri (by linarith) (add_nonneg (norm_nonneg w₂) (norm_nonneg w₁))
        (norm_nonneg _)
    have hr_le : |r₂ - r₁| ≤ ‖w₁ - w₂‖ := le_of_mul_le_mul_right habs_r hsum_pos
    rw [hdiff_id, abs_div, abs_of_pos (mul_pos hr₁_pos hr₂_pos)]
    have hrat : |r₂ - r₁| / (r₁ * r₂) * ‖w₂‖ ≤ ‖w₁ - w₂‖ / r₂ * r₂ := by
      have hdiv : |r₂ - r₁| / (r₁ * r₂) ≤ ‖w₁ - w₂‖ / r₂ := by
        rw [div_le_div_iff₀ (mul_pos hr₁_pos hr₂_pos) hr₂_pos]
        have h1' : |r₂ - r₁| * r₂ ≤ ‖w₁ - w₂‖ * r₂ :=
          mul_le_mul_of_nonneg_right hr_le hr₂_pos.le
        have h2' : ‖w₁ - w₂‖ * r₂ ≤ ‖w₁ - w₂‖ * (r₁ * r₂) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg _)
        linarith
      exact mul_le_mul hdiv hw₂_le (norm_nonneg w₂) (by positivity)
    rw [div_mul_cancel₀ _ hr₂_pos.ne'] at hrat
    exact hrat
  linarith [norm_add_le (r₁⁻¹ • (w₁ - w₂)) ((r₁⁻¹ - r₂⁻¹) • w₂)]

end PrivateHelpers

section Counterexamples

/-- **Counterexample 1 (`README.md` `## Formalization Notes`, `lem:one_stage_codaplus` under
`M < G₀`)**:
Under `MinimaxAssumptions` with `K = 1, G₀ = 2, M = 1, σ = 0`, `OsfmStageGradBound` with `G = 2`,
and the exact step-size condition of `lem:one_stage_codaplus`, omitting the finite-population
client-sampling variance term fails for EVERY constant `C : ℝ`: the expected stage duality gap at
`(0, 0)` strictly exceeds `C η² I² K² G²`. -/
theorem counterexample_osfm_partial_group :
    ∃ (P : FederatedMinimaxObj ℝ (Fin 1)) (hA : MinimaxAssumptions P 1 1 1 (1 / 2) 0),
      P.K = 1 ∧ P.G₀ = 2 ∧ P.M = 1 ∧
      ∀ C : ℝ, ∃ (E : ℕ) (η : ℝ),
        1 ≤ E ∧ 0 < η ∧
        η * (P.K : ℝ) * (1 : ℕ) *
          (9 * ((1 : NNReal) : ℝ) + 9 * ((1 : NNReal) : ℝ) ^ 2 / 1) ≤ 1 ∧
        OsfmStageGradBound P 0 (2 * ((1 : NNReal) : ℝ)) η E 1 2 0 0 ∧
        (1 / (η * (E : ℝ) * (P.K : ℝ) * (1 : ℕ))) *
            (‖(0 : ℝ) - 0‖ ^ 2 + ((0 : ℝ) - 0) ^ 2) +
          C * η ^ 2 * ((1 : ℕ) : ℝ) ^ 2 * (P.K : ℝ) ^ 2 * (2 : ℝ) ^ 2 +
          3 * η * (0 : ℝ) ^ 2 / (P.M : ℝ) <
        pmfExpInf (P.osfmOutputPMF 0 (2 * ((1 : NNReal) : ℝ)) η E 1 hA.hMG 0 0)
          (fun out => P.stageGlobalObj 0 (2 * ((1 : NNReal) : ℝ)) out.1 0 -
            P.stageGlobalObj 0 (2 * ((1 : NNReal) : ℝ)) 0 out.2) := by
  let P : FederatedMinimaxObj ℝ (Fin 1) :=
    { K := 1, G₀ := 2, M := 1
      localDist := fun _ _ => PMF.pure 0
      sampleObj := fun _ m v α _ => (if m.1 = 0 then (1 : ℝ) else (-1 : ℝ)) * v - (1 / 2) * α ^ 2 }
  have hsgV : ∀ k m v α z, P.sampleGradV k m v α z = if m.1 = 0 then (1 : ℝ) else (-1 : ℝ) := by
    intro k m v α z
    have hd : HasDerivAt (fun u : ℝ => (if m.1 = 0 then (1 : ℝ) else (-1 : ℝ)) * u -
        (1 / 2) * α ^ 2) (if m.1 = 0 then (1 : ℝ) else (-1 : ℝ)) v := by
      simpa only [mul_one] using ((hasDerivAt_id' v).const_mul _).sub_const _
    rw [P.sampleGradV_eq, gradient_eq_deriv]
    exact hd.deriv
  have hsgA : ∀ k m v α z, P.sampleGradAlpha k m v α z = -α := by
    intro k m v α z
    have hsq : HasDerivAt (fun a : ℝ => (1 / 2 : ℝ) * a ^ 2) α α := by
      convert (hasDerivAt_pow 2 α).const_mul (1 / 2 : ℝ) using 1; ring
    have hd : HasDerivAt (fun a : ℝ => (if m.1 = 0 then (1 : ℝ) else (-1 : ℝ)) * v -
        (1 / 2) * a ^ 2) (-α) α := by
      have hsub := (hasDerivAt_const α ((if m.1 = 0 then (1 : ℝ) else (-1 : ℝ)) * v)).sub hsq
      convert hsub using 1; ring
    rw [P.sampleGradAlpha_eq, gradient_eq_deriv]
    exact hd.deriv
  have hclient : ∀ k m v α, P.clientObj k m v α =
      (if m.1 = 0 then (1 : ℝ) else (-1 : ℝ)) * v - (1 / 2) * α ^ 2 := fun k m v α => by
    rw [P.clientObj_eq]; exact pmfExp_pure 0 _
  have hglob : ∀ v α, P.globalObj v α = -(1 / 2) * α ^ 2 := fun v α => by
    rw [P.globalObj_eq, Fin.sum_univ_one, P.groupObj_eq, Fin.sum_univ_two, hclient, hclient]
    simp only [P, Nat.cast_one, Nat.cast_ofNat, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    ring
  have hphi : ∀ v, P.phi v = 0 := fun v => by
    rw [P.phi_eq]
    have hle0 : ∀ a : ℝ, P.globalObj v a ≤ 0 := fun a => by rw [hglob]; nlinarith [sq_nonneg a]
    refine le_antisymm (ciSup_le hle0) ?_
    have hbdd : BddAbove (Set.range (P.globalObj v)) := ⟨0, fun _ ⟨a, ha⟩ => ha ▸ hle0 a⟩
    have h0 := le_ciSup hbdd (0 : ℝ)
    rw [hglob] at h0; linarith
  have hA : MinimaxAssumptions P 1 1 1 (1 / 2) 0 := by
    refine
      { hK := le_rfl, hM1 := le_rfl, hMG := by decide
        hℓ_pos := by norm_num, hL_pos := by norm_num, hμ2_pos := by norm_num
        hμ2_le := by norm_num, hμ_pos := by norm_num, hσ_nonneg := le_rfl
        sample_diff_v := fun k m α z v =>
          ((hasDerivAt_id' v).const_mul _ |>.sub_const _).differentiableAt
        sample_diff_alpha := fun k m v z α =>
          ((hasDerivAt_const α _).sub ((hasDerivAt_pow 2 α).const_mul (1 / 2 : ℝ))).differentiableAt
        sample_gradV_lip := fun k m z v₁ v₂ α₁ α₂ => by
          rw [hsgV, hsgV, sub_self, norm_zero, zero_pow two_ne_zero]; positivity
        sample_gradAlpha_lip := fun k m z v₁ v₂ α₁ α₂ => by
          rw [hsgA, hsgA]; simp only [NNReal.coe_one, one_pow, one_mul]
          nlinarith [sq_nonneg ‖v₁ - v₂‖]
        strongConcave_alpha := fun v => by
          rw [strongConvexOn_iff_convex]
          have hfun : (fun α : ℝ => -P.globalObj v α - 1 / 2 * ‖α‖ ^ 2) = fun _ => 0 := by
            ext α; rw [hglob, Real.norm_eq_abs, sq_abs]; ring
          rw [hfun]; exact convexOn_const 0 convex_univ
        phi_smooth := by
          have hfun : P.phi = fun _ => (0 : ℝ) := funext hphi
          rw [hfun]
          refine isSmooth_mk (differentiable_const 0) ?_
          have hg : gradient (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
            ext x; rw [gradient_eq_deriv]; exact deriv_const x 0
          rw [hg]; exact (LipschitzWith.const 0).weaken (by norm_num)
        phi_min_exists := ⟨0, fun v _ => by change P.phi 0 ≤ P.phi v; rw [hphi, hphi]⟩
        phi_pl := fun vStar _ => satisfiesPL_iff.mpr fun v => by
          rw [hphi, hphi, sub_self, mul_zero]; positivity
        best_alpha_exists := fun v => ⟨0, fun a _ => by
          change P.globalObj v a ≤ P.globalObj v 0
          rw [hglob, hglob]; nlinarith [sq_nonneg a]⟩
        best_v_stage_exists := fun center α => ⟨center, fun v _ => by
          change P.stageGlobalObj center _ center α ≤ P.stageGlobalObj center _ v α
          rw [P.stageGlobalObj_eq, P.stageGlobalObj_eq, hglob, hglob, sub_self, norm_zero]
          simp only [NNReal.coe_one]; nlinarith [sq_nonneg ‖v - center‖]⟩
        stage_saddle_exists := fun center => ⟨center, 0,
          fun α => by
            rw [P.stageGlobalObj_eq, P.stageGlobalObj_eq, hglob, hglob]; nlinarith [sq_nonneg α],
          fun v => by
            rw [P.stageGlobalObj_eq, P.stageGlobalObj_eq, hglob, hglob, sub_self, norm_zero]
            simp only [NNReal.coe_one]; nlinarith [sq_nonneg ‖v - center‖]⟩
        var_v := fun k m v α => by
          rw [P.clientGradV_eq_pmfExpVec k m v α
            (fun z u => ((hasDerivAt_id' u).const_mul _ |>.sub_const _).differentiableAt)]
          change pmfExp (PMF.pure (0 : Fin 1)) _ ≤ 0 ^ 2
          rw [pmfExp_pure, pmfExpVec_pure, sub_self, norm_zero]
        var_alpha := fun k m v α => by
          rw [P.clientGradAlpha_eq_pmfExp k m v α
            (fun z a => ((hasDerivAt_const a _).sub
              ((hasDerivAt_pow 2 a).const_mul (1 / 2 : ℝ))).differentiableAt)]
          change pmfExp (PMF.pure (0 : Fin 1)) _ ≤ 0 ^ 2
          rw [pmfExp_pure, pmfExp_pure, sub_self] }
  refine ⟨P, hA, rfl, rfl, rfl, fun C => ?_⟩
  let m : ℕ := max 3 (Nat.ceil (64 * max C 0) + 1)
  let E : ℕ := 2 * m
  let η : ℝ := 1 / (4 * (E : ℝ))
  have hm3 : 3 ≤ m := le_max_left _ _
  have hmC : 64 * max C 0 < (m : ℝ) := by
    have h1 : Nat.ceil (64 * max C 0) + 1 ≤ m := le_max_right _ _
    have h2 : 64 * max C 0 ≤ (Nat.ceil (64 * max C 0) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (64 * max C 0) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
    linarith
  have hE1 : 1 ≤ E := by omega
  have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr hE1
  have hηpos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 24 := by
    have hE6 : (6 : ℝ) ≤ (E : ℝ) := by
      have : 6 ≤ E := by omega
      exact_mod_cast this
    dsimp only [η]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hstep : η * (P.K : ℝ) * (1 : ℕ) *
      (9 * ((1 : NNReal) : ℝ) + 9 * ((1 : NNReal) : ℝ) ^ 2 / 1) ≤ 1 := by
    simp only [P, Nat.cast_one, NNReal.coe_one]; linarith
  -- Characterize one epoch step starting from `(v, 0)` under `P`:
  let ξ : SubsetCard 2 1 → ℝ := fun S => ∑ i ∈ S.1, if i.1 = 0 then (-1 : ℝ) else 1
  have hξ_sq : ∀ S : SubsetCard 2 1, (ξ S) ^ 2 = 1 := fun S => by
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp S.2
    simp only [ξ, hi, Finset.sum_singleton]
    split_ifs <;> norm_num
  have hξ_abs : ∀ S : SubsetCard 2 1, |ξ S| = 1 := fun S => by
    have h := hξ_sq S
    have hnn := abs_nonneg (ξ S)
    nlinarith [sq_abs (ξ S)]
  have hstV : ∀ k m' v α z, P.stageSampleGradV 0 (2 * ((1 : NNReal) : ℝ)) k m' v α z =
      (if m'.1 = 0 then (1 : ℝ) else (-1 : ℝ)) + 2 * v := fun k m' v α z => by
    rw [P.stageSampleGradV_eq 0 _ k m' v α z (hA.sample_diff_v k m' α z), hsgV]
    simp only [NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  have hstA : ∀ k m' v α z, P.stageSampleGradAlpha 0 (2 * ((1 : NNReal) : ℝ)) k m' v α z = -α :=
    fun k m' v α z => by
      rw [P.stageSampleGradAlpha_eq 0 _ k m' v α z (hA.sample_diff_alpha k m' v z), hsgA]
  have hepoch_step : ∀ (ωe : OsfmEpochSample P.K P.G₀ P.M 1 (Fin 1)) (v : ℝ),
      P.osfmEpochStep 0 (2 * ((1 : NNReal) : ℝ)) η ωe v 0 =
        ((1 - 2 * η) * v + η * ξ (ωe.1 0), 0) := fun ωe v => by
    have hf := P.osfmEpochStep_fst_sub 0 (2 * ((1 : NNReal) : ℝ)) η hA.hK hA.hM1 le_rfl ωe v 0
    have hs := P.osfmEpochStep_snd_sub 0 (2 * ((1 : NNReal) : ℝ)) η hA.hK hA.hM1 le_rfl ωe v 0
    rw [P.osfmEpochAvgGradV_eq, Fin.sum_univ_one] at hf
    rw [P.osfmEpochAvgGradAlpha_eq, Fin.sum_univ_one] at hs
    simp only [Fin.sum_univ_one, Fin.val_zero, P.osfmGroupPrefix_zero, osfmLocalIter_zero_fst,
      osfmLocalIter_zero_snd, hstV, hstA, neg_zero, Finset.sum_const_zero, mul_zero,
      sub_zero] at hf hs
    ext
    · have hsumV : ∑ i ∈ (ωe.1 0).1, ((if i.1 = 0 then (1 : ℝ) else -1) + 2 * v) =
          -ξ (ωe.1 0) + 2 * v := by
        rw [Finset.sum_add_distrib, Finset.sum_const, (ωe.1 0).2, one_nsmul]
        dsimp only [ξ]
        rw [← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      rw [hsumV] at hf
      simp only [P, Nat.cast_one, mul_one, inv_one, smul_eq_mul] at hf
      linarith
    · exact hs
  -- Exact closed form and norm bound for every epoch iterate:
  have hiter_snd : ∀ (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M 1 (Fin 1)) (e : ℕ), e ≤ E →
      (P.osfmEpochIter 0 (2 * ((1 : NNReal) : ℝ)) η ω 0 0 e).2 = 0 := by
    intro ω e
    induction e with
    | zero => intro _; rw [P.osfmEpochIter_zero]
    | succ r ih =>
      intro hr
      have hrE : r < E := Nat.lt_of_succ_le hr
      rw [P.osfmEpochIter_succ_of_lt 0 _ η ω 0 0 hrE]
      dsimp only
      rw [ih hrE.le, hepoch_step]
  have hiter_fst : ∀ (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M 1 (Fin 1)) (e : ℕ), e ≤ E →
      (P.osfmEpochIter 0 (2 * ((1 : NNReal) : ℝ)) η ω 0 0 e).1 =
        ∑ j : Fin E, if j.1 < e then (1 - 2 * η) ^ (e - 1 - j.1) * (η * ξ ((ω j).1 0)) else 0 := by
    intro ω e
    induction e with
    | zero =>
      intro _
      rw [P.osfmEpochIter_zero]
      simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]
    | succ r ih =>
      intro hr
      have hrE : r < E := Nat.lt_of_succ_le hr
      rw [P.osfmEpochIter_succ_of_lt 0 _ η ω 0 0 hrE]
      dsimp only
      rw [hiter_snd ω r hrE.le, hepoch_step, ih hrE.le, Finset.mul_sum]
      have hterm : ∀ j : Fin E,
          (if j.1 < r + 1 then (1 - 2 * η) ^ (r + 1 - 1 - j.1) * (η * ξ ((ω j).1 0)) else 0) =
          (1 - 2 * η) *
            (if j.1 < r then (1 - 2 * η) ^ (r - 1 - j.1) * (η * ξ ((ω j).1 0)) else 0) +
          (if j = ⟨r, hrE⟩ then η * ξ ((ω ⟨r, hrE⟩).1 0) else 0) := fun j => by
        by_cases hj : j.1 < r
        · have hj1 : j.1 < r + 1 := Nat.lt_succ_of_lt hj
          have hjne : j ≠ ⟨r, hrE⟩ := fun h => by subst h; exact Nat.lt_irrefl r hj
          have hexp : r + 1 - 1 - j.1 = (r - 1 - j.1) + 1 := by omega
          simp only [hj, hj1, hjne, ↓reduceIte, add_zero, hexp, pow_succ']
          ring
        · by_cases hjeq : j = ⟨r, hrE⟩
          · subst hjeq
            simp only [Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte, mul_zero, zero_add,
              Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
          · have hjv : j.1 ≠ r := fun h => hjeq (Fin.ext h)
            have hj1 : ¬ j.1 < r + 1 := by omega
            simp only [hj, hj1, hjeq, ↓reduceIte, mul_zero, add_zero]
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hiter_abs : ∀ (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M 1 (Fin 1)) (e : ℕ), e ≤ E →
      |(P.osfmEpochIter 0 (2 * ((1 : NNReal) : ℝ)) η ω 0 0 e).1| ≤ (e : ℝ) * η := by
    intro ω e
    induction e with
    | zero => intro _; rw [P.osfmEpochIter_zero]; simp only [Nat.cast_zero, zero_mul, abs_zero,
        le_rfl]
    | succ r ih =>
      intro hr
      have hrE : r < E := Nat.lt_of_succ_le hr
      rw [P.osfmEpochIter_succ_of_lt 0 _ η ω 0 0 hrE]
      dsimp only
      rw [hiter_snd ω r hrE.le, hepoch_step]
      have h12 : 0 ≤ 1 - 2 * η := by linarith
      calc |(1 - 2 * η) * (P.osfmEpochIter 0 (2 * ((1 : NNReal) : ℝ)) η ω 0 0 r).1 +
              η * ξ ((ω ⟨r, hrE⟩).1 0)|
          ≤ |(1 - 2 * η) * (P.osfmEpochIter 0 (2 * ((1 : NNReal) : ℝ)) η ω 0 0 r).1| +
              |η * ξ ((ω ⟨r, hrE⟩).1 0)| := abs_add_le _ _
        _ = (1 - 2 * η) * |(P.osfmEpochIter 0 (2 * ((1 : NNReal) : ℝ)) η ω 0 0 r).1| + η := by
            rw [abs_mul, abs_of_nonneg h12, abs_mul, abs_of_pos hηpos, hξ_abs, mul_one]
        _ ≤ 1 * ((r : ℝ) * η) + η := by
            have hih := ih hrE.le
            have hnn := abs_nonneg (P.osfmEpochIter 0 (2 * ((1 : NNReal) : ℝ)) η ω 0 0 r).1
            nlinarith
        _ = ((r + 1 : ℕ) : ℝ) * η := by push_cast; ring
  have hG : OsfmStageGradBound P 0 (2 * ((1 : NNReal) : ℝ)) η E 1 2 0 0 := by
    refine ⟨by norm_num, fun ω e k m' _ t => ?_, fun ω e k m' _ t => ?_⟩
    · have hk0 : k = 0 := Subsingleton.elim k 0
      have ht0 : t = 0 := Subsingleton.elim t 0
      subst hk0; subst ht0
      dsimp only
      rw [P.osfmClientIterate_eq]
      dsimp only
      simp only [Fin.val_zero, P.osfmGroupPrefix_zero, osfmLocalIter_zero_fst,
        osfmLocalIter_zero_snd, hstV]
      have habs : |(P.osfmEpochIter 0 (2 * ((1 : NNReal) : ℝ)) η ω 0 0 e.1).1| ≤ 1 / 4 := by
        have h1 := hiter_abs ω e.1 e.2.le
        have heE : (e.1 : ℝ) ≤ (E : ℝ) := Nat.cast_le.mpr e.2.le
        have hEη : (E : ℝ) * η = 1 / 4 := by dsimp only [η]; field_simp [hEpos.ne']
        nlinarith
      rw [Real.norm_eq_abs, sq_abs]
      split_ifs <;> nlinarith [abs_le.mp habs]
    · have hk0 : k = 0 := Subsingleton.elim k 0
      have ht0 : t = 0 := Subsingleton.elim t 0
      subst hk0; subst ht0
      dsimp only
      rw [P.osfmClientIterate_eq]
      dsimp only
      simp only [Fin.val_zero, P.osfmGroupPrefix_zero, osfmLocalIter_zero_fst,
        osfmLocalIter_zero_snd, hstA, hiter_snd ω e.1 e.2.le]
      norm_num
  refine ⟨E, η, hE1, hηpos, hstep, hG, ?_⟩
  -- Express `osfmAvgOutput` as a weighted sum of independent zero-mean Rademacher variables `ξ_j`:
  let coeff : Fin E → ℝ := fun j =>
    (E : ℝ)⁻¹ * ∑ e : Fin E, if j.1 ≤ e.1 then (1 - 2 * η) ^ (e.1 - j.1) else 0
  have havg_eq : ∀ ω : Fin E → OsfmEpochSample P.K P.G₀ P.M 1 (Fin 1),
      (P.osfmAvgOutput 0 (2 * ((1 : NNReal) : ℝ)) η ω 0 0).1 =
        ∑ j : Fin E, (coeff j * η) * ξ ((ω j).1 0) ∧
      (P.osfmAvgOutput 0 (2 * ((1 : NNReal) : ℝ)) η ω 0 0).2 = 0 := fun ω => by
    constructor
    · rw [P.osfmAvgOutput_fst, smul_eq_mul]
      have hsum : ∑ e : Fin E, (P.osfmEpochIter 0 (2 * ((1 : NNReal) : ℝ)) η ω 0 0 (e.1 + 1)).1 =
          ∑ e : Fin E, ∑ j : Fin E,
            if j.1 ≤ e.1 then (1 - 2 * η) ^ (e.1 - j.1) * (η * ξ ((ω j).1 0)) else 0 := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hiter_fst ω (e.1 + 1) e.2]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hiff : j.1 < e.1 + 1 ↔ j.1 ≤ e.1 := Nat.lt_succ_iff
        simp only [hiff, Nat.add_sub_cancel]
      rw [hsum, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [coeff]
      have hfac : ∑ e : Fin E,
            (if j.1 ≤ e.1 then (1 - 2 * η) ^ (e.1 - j.1) * (η * ξ ((ω j).1 0)) else 0) =
          (∑ e : Fin E, if j.1 ≤ e.1 then (1 - 2 * η) ^ (e.1 - j.1) else 0) *
            (η * ξ ((ω j).1 0)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      rw [hfac]; ring
    · rw [P.osfmAvgOutput_snd]
      have h0 : ∑ e : Fin E, (P.osfmEpochIter 0 (2 * ((1 : NNReal) : ℝ)) η ω 0 0 (e.1 + 1)).2 =
          0 := Finset.sum_eq_zero fun e _ => hiter_snd ω (e.1 + 1) e.2
      rw [h0, mul_zero]
  -- Evaluate the LHS expectation using independence (`pmfExp_pi_norm_sum_sq`):
  have hLHS_eq : pmfExpInf (P.osfmOutputPMF 0 (2 * ((1 : NNReal) : ℝ)) η E 1 hA.hMG 0 0)
        (fun out => P.stageGlobalObj 0 (2 * ((1 : NNReal) : ℝ)) out.1 0 -
          P.stageGlobalObj 0 (2 * ((1 : NNReal) : ℝ)) 0 out.2) =
      ∑ j : Fin E, (coeff j * η) ^ 2 := by
    rw [P.pmfExpInf_osfmOutputPMF, P.osfmStageNoisePMF_eq]
    have hfun : (fun ω : Fin E → OsfmEpochSample P.K P.G₀ P.M 1 (Fin 1) =>
          P.stageGlobalObj 0 (2 * ((1 : NNReal) : ℝ))
            (P.osfmAvgOutput 0 (2 * ((1 : NNReal) : ℝ)) η ω 0 0).1 0 -
          P.stageGlobalObj 0 (2 * ((1 : NNReal) : ℝ)) 0
            (P.osfmAvgOutput 0 (2 * ((1 : NNReal) : ℝ)) η ω 0 0).2) =
        fun ω => ‖∑ j : Fin E, (coeff j * η) * ξ ((ω j).1 0)‖ ^ 2 := by
      ext ω
      rw [P.stageGlobalObj_eq, P.stageGlobalObj_eq, hglob, hglob, (havg_eq ω).1, (havg_eq ω).2]
      simp only [NNReal.coe_one, sub_zero, norm_zero, Real.norm_eq_abs, sq_abs]
      ring
    rw [hfun]
    have hzero : ∀ j : Fin E,
        pmfExpVec (P.osfmEpochDist 1 hA.hMG)
          (fun (ωj : OsfmEpochSample P.K P.G₀ P.M 1 (Fin 1)) =>
            (coeff j * η) * ξ (ωj.1 0)) = 0 := by
      intro j
      rw [pmfExpVec_real_eq, P.pmfExp_osfmEpochDist]
      simp_rw [pmfExp_const]
      rw [pmfExp_const_mul,
        pmfExp_pi_eval (α := fun _ : Fin P.K => SubsetCard P.G₀ P.M)
          (fun _ => uniformSubsetPMF P.G₀ P.M hA.hMG) (0 : Fin P.K) ξ]
      have havg := pmfExpVec_uniformSubset_avg (G₀ := 2) (M := 1) le_rfl (by decide)
        (fun i : Fin 2 => if i.1 = 0 then (-1 : ℝ) else 1)
      rw [pmfExpVec_real_eq] at havg
      simp only [Nat.cast_one, inv_one, one_smul, Fin.sum_univ_two] at havg
      have hzero_xi : pmfExp (uniformSubsetPMF 2 1 (by decide)) ξ = 0 := by
        convert havg using 1; norm_num
      rw [hzero_xi, mul_zero]
    rw [pmfExp_pi_norm_sum_sq (fun _ : Fin E => P.osfmEpochDist 1 hA.hMG)
      (fun j (ωj : OsfmEpochSample P.K P.G₀ P.M 1 (Fin 1)) => (coeff j * η) * ξ (ωj.1 0)) hzero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsq : ∀ ωj : OsfmEpochSample P.K P.G₀ P.M 1 (Fin 1),
        ‖(coeff j * η) * ξ (ωj.1 0)‖ ^ 2 = (coeff j * η) ^ 2 := fun ωj => by
      rw [Real.norm_eq_abs, sq_abs, mul_pow, hξ_sq, mul_one]
    simp_rw [hsq, pmfExp_const]
  -- Lower-bound `coeff j ≥ 1 / 4` for the first `m` epochs `j.1 < m`:
  have hcoeff_ge : ∀ j : Fin E, j.1 < m → (1 / 4 : ℝ) ≤ coeff j := fun j hj => by
    dsimp only [coeff]
    have hlow : ∀ e : Fin E,
        (if j.1 ≤ e.1 then (1 / 2 : ℝ) else 0) ≤
          (if j.1 ≤ e.1 then (1 - 2 * η) ^ (e.1 - j.1) else 0) := fun e => by
      split_ifs with hje
      · have hbern := one_add_mul_le_pow (a := -(2 * η))
          (by linarith : (-2 : ℝ) ≤ -(2 * η)) (e.1 - j.1)
        have hsub : ((e.1 - j.1 : ℕ) : ℝ) ≤ (E : ℝ) := by
          exact_mod_cast (le_trans (Nat.sub_le e.1 j.1) e.2.le)
        have hEη : (E : ℝ) * η = 1 / 4 := by dsimp only [η]; field_simp [hEpos.ne']
        have h1 : (1 : ℝ) - ((e.1 - j.1 : ℕ) : ℝ) * (2 * η) ≥ 1 / 2 := by nlinarith
        have hpow_eq : (1 - 2 * η) ^ (e.1 - j.1) = (1 + -(2 * η)) ^ (e.1 - j.1) := by ring
        rw [hpow_eq]; linarith
      · exact le_rfl
    have hsum : (m : ℝ) * (1 / 2 : ℝ) ≤
        ∑ e : Fin E, if j.1 ≤ e.1 then (1 - 2 * η) ^ (e.1 - j.1) else 0 := by
      have h1 := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hlow e
      have hcard : m ≤ (Finset.univ.filter fun e : Fin E => j.1 ≤ e.1).card := by
        have hsub : (Finset.univ.filter fun e : Fin E => m ≤ e.1) ⊆
            (Finset.univ.filter fun e : Fin E => j.1 ≤ e.1) := fun e he => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; omega
        have hcard_m : (Finset.univ.filter fun e : Fin E => m ≤ e.1).card = m := by
          have hbij : (Finset.univ.filter fun e : Fin E => m ≤ e.1).card =
              (Finset.univ : Finset (Fin m)).card :=
            Finset.card_bij (fun (e : Fin E) _ => (⟨e.1 - m, by omega⟩ : Fin m))
              (fun _ _ => Finset.mem_univ _)
              (fun e₁ he₁ e₂ he₂ heq => by
                have h1m : m ≤ e₁.1 := (Finset.mem_filter.mp he₁).2
                have h2m : m ≤ e₂.1 := (Finset.mem_filter.mp he₂).2
                have hval : e₁.1 - m = e₂.1 - m := congrArg Fin.val heq
                exact Fin.ext (by omega))
              (fun r _ => ⟨⟨m + r.1, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
                Fin.ext (by dsimp only; omega)⟩)
          simpa only [Finset.card_univ, Fintype.card_fin] using hbij
        exact hcard_m ▸ Finset.card_le_card hsub
      have h2 : ∑ e : Fin E, (if j.1 ≤ e.1 then (1 / 2 : ℝ) else 0) =
          ((Finset.univ.filter fun e : Fin E => j.1 ≤ e.1).card : ℝ) * (1 / 2 : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcardR : (m : ℝ) ≤ ((Finset.univ.filter fun e : Fin E => j.1 ≤ e.1).card : ℝ) := by
        exact_mod_cast hcard
      linarith
    have hE2m : (E : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (rfl : E = 2 * m)
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hEpos.le)
    have hval : (E : ℝ)⁻¹ * ((m : ℝ) * (1 / 2 : ℝ)) = 1 / 4 := by
      rw [hE2m]; field_simp [(by positivity : (0 : ℝ) < m).ne']; ring
    linarith
  have hLHS_ge : η / 128 ≤ ∑ j : Fin E, (coeff j * η) ^ 2 := by
    let S_low : Finset (Fin E) := Finset.univ.filter fun j : Fin E => j.1 < m
    have hcard_low : S_low.card = m := by
      refine Finset.card_bij (fun (j : Fin E) hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin m))
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ _ j₂ _ h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
        (fun r _ => ⟨⟨r.1, by omega⟩,
          by exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩,
          Fin.ext rfl⟩)
      |>.trans (by simp only [Finset.card_univ, Fintype.card_fin])
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun j : Fin E => j.1 < m) Finset.univ)
      (fun j _ _ => sq_nonneg (coeff j * η))
    have hterm : ∑ _j ∈ S_low, ((1 / 4 : ℝ) * η) ^ 2 ≤ ∑ j ∈ S_low, (coeff j * η) ^ 2 := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hc := hcoeff_ge j (Finset.mem_filter.mp hj).2
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hc hηpos.le) 2
    simp only [Finset.sum_const, hcard_low, nsmul_eq_mul] at hterm
    have hmη : (m : ℝ) * ((1 / 4 : ℝ) * η) ^ 2 = η / 128 := by
      have hE2m : (E : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (rfl : E = 2 * m)
      have hmpos : (0 : ℝ) < m := by positivity
      dsimp only [η]; rw [hE2m]; field_simp [hmpos.ne']; ring
    linarith
  -- Compare `RHS = 4 C η²` with `η / 128 ≤ LHS`:
  rw [hLHS_eq]
  have hRHS_eq : (1 / (η * (E : ℝ) * (P.K : ℝ) * (1 : ℕ))) *
        (‖(0 : ℝ) - 0‖ ^ 2 + ((0 : ℝ) - 0) ^ 2) +
      C * η ^ 2 * ((1 : ℕ) : ℝ) ^ 2 * (P.K : ℝ) ^ 2 * (2 : ℝ) ^ 2 +
      3 * η * (0 : ℝ) ^ 2 / (P.M : ℝ) = 4 * C * η ^ 2 := by
    simp only [P, Nat.cast_one, sub_self, norm_zero, zero_pow two_ne_zero, add_zero, mul_zero,
      zero_div]
    ring
  rw [hRHS_eq]
  have h4C : 4 * C * η < 1 / 128 := by
    have hE2m : (E : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (rfl : E = 2 * m)
    have hC_le : C ≤ max C 0 := le_max_left C 0
    have hη_eq : η = 1 / (8 * (m : ℝ)) := by dsimp only [η]; rw [hE2m]; ring
    rw [hη_eq]
    have hmpos : (0 : ℝ) < m := by positivity
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  nlinarith

/-- **Counterexample 2 (`README.md` `## Formalization Notes`, Alg. 1 line 818 double average vs.
Lemma 1 `gap_relax`)**:
For `K = 2, G₀ = 1, M = 1, I = 1, E = 1, ℓ = 1, L = 1, μ₂ = 1, μ = 1/2, σ = 0, η = 1/40`,
both the 1-indexed double average `((v^{0,1} + v^{0,2}) / 2)` and the 0-indexed double average
`((v^{0,0} + v^{0,1}) / 2)` yield a strictly larger stage objective value than the epoch-boundary
output `osfmAvgOutput` (`v^{1,0} = v^{0,2}`), refuting the Jensen step `gap_relax` for literal
Algorithm 1 line 818. -/
theorem counterexample_osfm_double_average_jensen :
    ∃ (P : FederatedMinimaxObj ℝ (Fin 1)),
      P.K = 2 ∧ P.G₀ = 1 ∧ P.M = 1 ∧
      MinimaxAssumptions P 1 1 1 (1 / 2) 0 ∧
      let η : ℝ := 1 / 40
      η * (P.K : ℝ) * (1 : ℕ) *
        (9 * ((1 : NNReal) : ℝ) + 9 * ((1 : NNReal) : ℝ) ^ 2 / 1) ≤ 1 ∧
      ∀ (ω : Fin 1 → OsfmEpochSample P.K P.G₀ P.M 1 (Fin 1)),
        let v01 := (P.osfmGroupPrefix 0 (2 * ((1 : NNReal) : ℝ)) η (ω 0) 0 0 1).1
        let v02 := (P.osfmGroupPrefix 0 (2 * ((1 : NNReal) : ℝ)) η (ω 0) 0 0 2).1
        let vAvg1 := (v01 + v02) / 2
        let vAvg0 := ((0 : ℝ) + v01) / 2
        let out := P.osfmAvgOutput 0 (2 * ((1 : NNReal) : ℝ)) η ω 0 0
        P.stageGlobalObj 0 (2 * ((1 : NNReal) : ℝ)) out.1 0 <
          P.stageGlobalObj 0 (2 * ((1 : NNReal) : ℝ)) vAvg1 0 ∧
        P.stageGlobalObj 0 (2 * ((1 : NNReal) : ℝ)) out.1 0 <
          P.stageGlobalObj 0 (2 * ((1 : NNReal) : ℝ)) vAvg0 0 := by
  let P : FederatedMinimaxObj ℝ (Fin 1) :=
    { K := 2, G₀ := 1, M := 1
      localDist := fun _ _ => PMF.pure 0
      sampleObj := fun k _ v α _ => (if k.1 = 0 then (1 : ℝ) else (-1 : ℝ)) * v - (1 / 2) * α ^ 2 }
  have hsgV : ∀ k m v α z, P.sampleGradV k m v α z = if k.1 = 0 then (1 : ℝ) else (-1 : ℝ) := by
    intro k m v α z
    have hd : HasDerivAt (fun u : ℝ => (if k.1 = 0 then (1 : ℝ) else (-1 : ℝ)) * u -
        (1 / 2) * α ^ 2) (if k.1 = 0 then (1 : ℝ) else (-1 : ℝ)) v := by
      simpa only [mul_one] using ((hasDerivAt_id' v).const_mul _).sub_const _
    rw [P.sampleGradV_eq, gradient_eq_deriv]; exact hd.deriv
  have hsgA : ∀ k m v α z, P.sampleGradAlpha k m v α z = -α := by
    intro k m v α z
    have hsq : HasDerivAt (fun a : ℝ => (1 / 2 : ℝ) * a ^ 2) α α := by
      convert (hasDerivAt_pow 2 α).const_mul (1 / 2 : ℝ) using 1; ring
    have hd : HasDerivAt (fun a : ℝ => (if k.1 = 0 then (1 : ℝ) else (-1 : ℝ)) * v -
        (1 / 2) * a ^ 2) (-α) α := by
      have hsub := (hasDerivAt_const α ((if k.1 = 0 then (1 : ℝ) else (-1 : ℝ)) * v)).sub hsq
      convert hsub using 1; ring
    rw [P.sampleGradAlpha_eq, gradient_eq_deriv]; exact hd.deriv
  have hclient : ∀ k m v α, P.clientObj k m v α =
      (if k.1 = 0 then (1 : ℝ) else (-1 : ℝ)) * v - (1 / 2) * α ^ 2 := fun k m v α => by
    rw [P.clientObj_eq]; exact pmfExp_pure 0 _
  have hglob : ∀ v α, P.globalObj v α = -(1 / 2) * α ^ 2 := fun v α => by
    rw [P.globalObj_eq, Fin.sum_univ_two, P.groupObj_eq, P.groupObj_eq, Fin.sum_univ_one,
      Fin.sum_univ_one, hclient, hclient]
    simp only [P, Nat.cast_one, Nat.cast_ofNat, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    ring
  have hphi : ∀ v, P.phi v = 0 := fun v => by
    rw [P.phi_eq]
    have hle0 : ∀ a : ℝ, P.globalObj v a ≤ 0 := fun a => by rw [hglob]; nlinarith [sq_nonneg a]
    refine le_antisymm (ciSup_le hle0) ?_
    have hbdd : BddAbove (Set.range (P.globalObj v)) := ⟨0, fun _ ⟨a, ha⟩ => ha ▸ hle0 a⟩
    have h0 := le_ciSup hbdd (0 : ℝ)
    rw [hglob] at h0; linarith
  have hA : MinimaxAssumptions P 1 1 1 (1 / 2) 0 := by
    refine
      { hK := by decide, hM1 := le_rfl, hMG := le_rfl
        hℓ_pos := by norm_num, hL_pos := by norm_num, hμ2_pos := by norm_num
        hμ2_le := by norm_num, hμ_pos := by norm_num, hσ_nonneg := le_rfl
        sample_diff_v := fun k m α z v =>
          ((hasDerivAt_id' v).const_mul _ |>.sub_const _).differentiableAt
        sample_diff_alpha := fun k m v z α =>
          ((hasDerivAt_const α _).sub ((hasDerivAt_pow 2 α).const_mul (1 / 2 : ℝ))).differentiableAt
        sample_gradV_lip := fun k m z v₁ v₂ α₁ α₂ => by
          rw [hsgV, hsgV, sub_self, norm_zero, zero_pow two_ne_zero]; positivity
        sample_gradAlpha_lip := fun k m z v₁ v₂ α₁ α₂ => by
          rw [hsgA, hsgA]; simp only [NNReal.coe_one, one_pow, one_mul]
          nlinarith [sq_nonneg ‖v₁ - v₂‖]
        strongConcave_alpha := fun v => by
          rw [strongConvexOn_iff_convex]
          have hfun : (fun α : ℝ => -P.globalObj v α - 1 / 2 * ‖α‖ ^ 2) = fun _ => 0 := by
            ext α; rw [hglob, Real.norm_eq_abs, sq_abs]; ring
          rw [hfun]; exact convexOn_const 0 convex_univ
        phi_smooth := by
          have hfun : P.phi = fun _ => (0 : ℝ) := funext hphi
          rw [hfun]
          refine isSmooth_mk (differentiable_const 0) ?_
          have hg : gradient (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
            ext x; rw [gradient_eq_deriv]; exact deriv_const x 0
          rw [hg]; exact (LipschitzWith.const 0).weaken (by norm_num)
        phi_min_exists := ⟨0, fun v _ => by change P.phi 0 ≤ P.phi v; rw [hphi, hphi]⟩
        phi_pl := fun vStar _ => satisfiesPL_iff.mpr fun v => by
          rw [hphi, hphi, sub_self, mul_zero]; positivity
        best_alpha_exists := fun v => ⟨0, fun a _ => by
          change P.globalObj v a ≤ P.globalObj v 0; rw [hglob, hglob]; nlinarith [sq_nonneg a]⟩
        best_v_stage_exists := fun center α => ⟨center, fun v _ => by
          change P.stageGlobalObj center _ center α ≤ P.stageGlobalObj center _ v α
          rw [P.stageGlobalObj_eq, P.stageGlobalObj_eq, hglob, hglob, sub_self, norm_zero]
          simp only [NNReal.coe_one]; nlinarith [sq_nonneg ‖v - center‖]⟩
        stage_saddle_exists := fun center => ⟨center, 0,
          fun α => by
            rw [P.stageGlobalObj_eq, P.stageGlobalObj_eq, hglob, hglob]; nlinarith [sq_nonneg α],
          fun v => by
            rw [P.stageGlobalObj_eq, P.stageGlobalObj_eq, hglob, hglob, sub_self, norm_zero]
            simp only [NNReal.coe_one]; nlinarith [sq_nonneg ‖v - center‖]⟩
        var_v := fun k m v α => by
          rw [P.clientGradV_eq_pmfExpVec k m v α
            (fun z u => ((hasDerivAt_id' u).const_mul _ |>.sub_const _).differentiableAt)]
          change pmfExp (PMF.pure (0 : Fin 1)) _ ≤ 0 ^ 2
          rw [pmfExp_pure, pmfExpVec_pure, sub_self, norm_zero]
        var_alpha := fun k m v α => by
          rw [P.clientGradAlpha_eq_pmfExp k m v α
            (fun z a => ((hasDerivAt_const a _).sub
              ((hasDerivAt_pow 2 a).const_mul (1 / 2 : ℝ))).differentiableAt)]
          change pmfExp (PMF.pure (0 : Fin 1)) _ ≤ 0 ^ 2
          rw [pmfExp_pure, pmfExp_pure, sub_self] }
  refine ⟨P, rfl, rfl, rfl, hA,
    (by simp only [P, Nat.cast_one, Nat.cast_ofNat, NNReal.coe_one]; norm_num), fun ω => ?_⟩
  let η : ℝ := 1 / 40
  have hS0 : ∀ k : Fin P.K, ((ω 0).1 k).1 = {0} := fun k => by
    obtain ⟨m, hm⟩ := Finset.card_eq_one.mp ((ω 0).1 k).2
    have hm0 : m = 0 := Subsingleton.elim m 0
    rw [hm, hm0]
  have hstV : ∀ k m v α z, P.stageSampleGradV 0 (2 * ((1 : NNReal) : ℝ)) k m v α z =
      (if k.1 = 0 then (1 : ℝ) else (-1 : ℝ)) + 2 * v := fun k m v α z => by
    rw [P.stageSampleGradV_eq 0 _ k m v α z (hA.sample_diff_v k m α z), hsgV]
    simp only [NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  have hstA : ∀ k m v α z, P.stageSampleGradAlpha 0 (2 * ((1 : NNReal) : ℝ)) k m v α z = -α :=
    fun k m v α z => by
      rw [P.stageSampleGradAlpha_eq 0 _ k m v α z (hA.sample_diff_alpha k m v z), hsgA]
  have hp1 : P.osfmGroupPrefix 0 (2 * ((1 : NNReal) : ℝ)) η (ω 0) 0 0 1 = (-1 / 40, 0) := by
    rw [P.osfmGroupPrefix_succ_of_lt 0 _ η (ω 0) 0 0 (by decide : 0 < P.K),
      P.osfmGroupPrefix_zero, hS0 ⟨0, by decide⟩]
    simp only [Finset.sum_singleton, P, Nat.cast_one, inv_one, one_smul, one_mul]
    ext
    · rw [osfmLocalIter_succ_fst P 0 _ η ⟨0, by decide⟩ 0 _ 0 0 (by decide : 0 < 1),
        osfmLocalIter_zero_fst, osfmLocalIter_zero_snd, hstV]
      simp only [↓reduceIte, smul_eq_mul, η]; norm_num
    · rw [osfmLocalIter_succ_snd P 0 _ η ⟨0, by decide⟩ 0 _ 0 0 (by decide : 0 < 1),
        osfmLocalIter_zero_fst, osfmLocalIter_zero_snd, hstA]
      norm_num
  have hp2 : P.osfmGroupPrefix 0 (2 * ((1 : NNReal) : ℝ)) η (ω 0) 0 0 2 = (1 / 800, 0) := by
    rw [P.osfmGroupPrefix_succ_of_lt 0 _ η (ω 0) 0 0 (by decide : 1 < P.K),
      hp1, hS0 ⟨1, by decide⟩]
    simp only [Finset.sum_singleton, P, Nat.cast_one, inv_one, one_smul, one_mul]
    ext
    · rw [osfmLocalIter_succ_fst P 0 _ η ⟨1, by decide⟩ 0 _ (-1 / 40) 0 (by decide : 0 < 1),
        osfmLocalIter_zero_fst, osfmLocalIter_zero_snd, hstV]
      simp only [one_ne_zero, ↓reduceIte, smul_eq_mul, η]; norm_num
    · rw [osfmLocalIter_succ_snd P 0 _ η ⟨1, by decide⟩ 0 _ (-1 / 40) 0 (by decide : 0 < 1),
        osfmLocalIter_zero_fst, osfmLocalIter_zero_snd, hstA]
      norm_num
  have hout : (P.osfmAvgOutput 0 (2 * ((1 : NNReal) : ℝ)) η ω 0 0).1 = 1 / 800 := by
    rw [P.osfmAvgOutput_fst, Fin.sum_univ_one]
    simp only [Fin.val_zero, Nat.cast_one, inv_one, one_smul]
    rw [P.osfmEpochIter_succ_of_lt 0 _ η ω 0 0 (by decide : 0 < 1), P.osfmEpochIter_zero]
    have hst := P.osfmEpochStep_fst_sub 0 (2 * ((1 : NNReal) : ℝ)) η (by decide) (by decide)
      (by decide) (ω 0) 0 0
    rw [P.osfmEpochAvgGradV_eq, Fin.sum_univ_two, hS0 0, hS0 1] at hst
    simp only [Finset.sum_singleton, Fin.sum_univ_one, Fin.val_zero, Fin.val_one,
      P.osfmGroupPrefix_zero, hp1, osfmLocalIter_zero_fst, hstV,
      ↓reduceIte, one_ne_zero, smul_eq_mul, sub_zero] at hst
    have hK2 : (P.K : ℝ) = 2 := by simp only [P, Nat.cast_ofNat]
    have hM1 : (P.M : ℝ) = 1 := by simp only [P, Nat.cast_one]
    rw [hK2, hM1] at hst
    dsimp only [η] at hst ⊢
    change (P.osfmEpochStep 0 (2 * ((1 : NNReal) : ℝ)) (1 / 40) (ω 0) 0 0).1 = 1 / 800
    linarith [hst]
  dsimp only
  rw [hout, hp1, hp2, P.stageGlobalObj_eq, P.stageGlobalObj_eq, P.stageGlobalObj_eq, hglob, hglob,
    hglob]
  simp only [NNReal.coe_one, mul_one, sub_zero, Real.norm_eq_abs, sq_abs]
  constructor <;> norm_num

/-- **Counterexample 3 (`README.md` `## Formalization Notes`, `thm:fed_pairwise` under `M < G₀`)**:
Under `PairwiseAssumptions` with `K = 1, G₀ = 2, M = 1, L_ψ = 0, L_h = 1, C_ψ = 1, C_h = 1, σ = 0,
D = 1` and `F(w₀) - fInf = 0`, omitting the finite-population client-sampling variance term fails
for EVERY constant `C : ℝ`: the average expected squared gradient norm of Algorithm 3 (OSFP)
strictly exceeds `C L_F² η² I² K² (D² + 4 σ²)`. -/
theorem counterexample_osfp_partial_group :
    ∃ (P : FederatedPairwiseObj ℝ (Fin 2)) (hA : PairwiseAssumptions P 0 1 1 1 0 1),
      P.K = 1 ∧ P.G₀ = 2 ∧ P.M = 1 ∧
      (∀ w : ℝ, (1 : ℝ) ≤ P.globalObj w) ∧ P.globalObj 0 = 1 ∧
      ∀ C : ℝ, ∃ (E : ℕ) (η : ℝ),
        1 ≤ E ∧ 0 < η ∧
        pairwiseSmoothConst 0 1 1 1 * (η * (P.K : ℝ) * (1 : ℕ)) ≤ 1 / 100 ∧
        8 * (P.globalObj 0 - 1) / (η * (1 : ℕ) * (P.K : ℝ) * (E : ℝ)) +
          C * (pairwiseSmoothConst 0 1 1 1) ^ 2 * η ^ 2 * ((1 : ℕ) : ℝ) ^ 2 *
            (P.K : ℝ) ^ 2 * ((1 : ℝ) ^ 2 + 4 * (0 : ℝ) ^ 2) +
          1024 * pairwiseSmoothConst 0 1 1 1 * η * (0 : ℝ) ^ 2 / (P.M : ℝ) <
        ((E : ℝ)⁻¹) * ∑ e : Fin E,
          pmfExp (P.osfpStageNoisePMF E 1 hA.hMG) (fun ω =>
            ‖gradient P.globalObj (P.osfpEpochIter η ω 0 e.1)‖ ^ 2) := by
  let P : FederatedPairwiseObj ℝ (Fin 2) :=
    { K := 1, G₀ := 2, M := 1
      posDist := fun _ m => PMF.pure m
      negDist := fun _ m => PMF.pure m
      ψ := fun a b => a + b
      h := fun w z => (Real.sqrt (1 + w ^ 2) + (if z.1 = 0 then w else -w)) / 2 }
  have hψ1 : ∀ a b, P.ψGrad1 a b = 1 := fun a b => by
    rw [P.ψGrad1_eq]; exact ((hasDerivAt_id' a).add_const b).deriv
  have hψ2 : ∀ a b, P.ψGrad2 a b = 1 := fun a b => by
    rw [P.ψGrad2_eq]; exact ((hasDerivAt_id' b).const_add a).deriv
  have hgrad_sqrt : ∀ w : ℝ, HasGradientAt (fun u : ℝ => Real.sqrt (1 + u ^ 2))
      (w / Real.sqrt (1 + w ^ 2)) w := fun w => by
    have h := hasGradientAt_sqrt_one_add_norm_sq w
    simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul, inv_mul_eq_div] at h
    exact h
  have hh_grad : ∀ z w, HasGradientAt (fun u : ℝ => P.h u z)
      ((w / Real.sqrt (1 + w ^ 2) + if z.1 = 0 then (1 : ℝ) else (-1 : ℝ)) / 2) w := fun z w => by
    have hlin : HasGradientAt (fun u : ℝ => if z.1 = 0 then u else -u)
        (if z.1 = 0 then (1 : ℝ) else (-1 : ℝ)) w := by
      split_ifs
      · exact (hasDerivAt_id' w).hasGradientAt
      · exact (hasDerivAt_id' w).neg.hasGradientAt
    have hsum := hasGradientAt_add (hgrad_sqrt w) hlin
    have hdiv := hasGradientAt_const_mul (1 / 2 : ℝ) hsum
    convert hdiv using 1
    · ext u; change (Real.sqrt (1 + u ^ 2) + if z.1 = 0 then u else -u) / 2 = _; ring
    · simp only [smul_eq_mul]; ring
  have hhGrad : ∀ w z, P.hGrad w z =
      (w / Real.sqrt (1 + w ^ 2) + if z.1 = 0 then (1 : ℝ) else (-1 : ℝ)) / 2 := fun w z => by
    rw [P.hGrad_eq]; exact (hh_grad z w).gradient
  have hG1_eq : ∀ w₁ z₁ w₂ z₂, P.G1 w₁ z₁ w₂ z₂ = P.hGrad w₁ z₁ := fun w₁ z₁ w₂ z₂ => by
    rw [P.G1_eq, P.G1Score_eq, hψ1, one_smul]
  have hG2_eq : ∀ w₁ z₁ w₂ z₂, P.G2 w₁ z₁ w₂ z₂ = P.hGrad w₂ z₂ := fun w₁ z₁ w₂ z₂ => by
    rw [P.G2_eq, P.G2Score_eq, hψ2, one_smul]
  have hG1S_eq : ∀ w z₁ s₂, P.G1Score w z₁ s₂ = P.hGrad w z₁ := fun w z₁ s₂ => by
    rw [P.G1Score_eq, hψ1, one_smul]
  have hG2S_eq : ∀ s₁ w z₂, P.G2Score s₁ w z₂ = P.hGrad w z₂ := fun s₁ w z₂ => by
    rw [P.G2Score_eq, hψ2, one_smul]
  have hglob : ∀ w, P.globalObj w = Real.sqrt (1 + w ^ 2) := fun w => by
    rw [P.globalObj_eq]
    simp only [P, Fin.sum_univ_one, Fin.sum_univ_two, pmfExp_pure, Nat.cast_one, Nat.cast_ofNat,
      Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    ring
  have hglob_grad : ∀ w, gradient P.globalObj w = w / Real.sqrt (1 + w ^ 2) := fun w => by
    have hfun : P.globalObj = fun u => Real.sqrt (1 + u ^ 2) := funext hglob
    rw [hfun]; exact (hgrad_sqrt w).gradient
  have hd1 : ∀ k m w, P.delta1 k m w = P.hGrad w m := fun k m w => by
    rw [P.delta1_eq]
    simp_rw [hG1_eq, pmfExpVec_const]
    simp only [P, Fin.sum_univ_one, Fin.sum_univ_two, pmfExpVec_pure, Nat.cast_one, Nat.cast_ofNat,
      smul_eq_mul]
    ring
  have hd2 : ∀ k m w, P.delta2 k m w = P.hGrad w m := fun k m w => by
    rw [P.delta2_eq]
    simp_rw [hG2_eq, pmfExpVec_const]
    simp only [P, Fin.sum_univ_one, Fin.sum_univ_two, pmfExpVec_pure, Nat.cast_one, Nat.cast_ofNat,
      smul_eq_mul]
    ring
  have hA : PairwiseAssumptions P 0 1 1 1 0 1 := by
    refine
      { hK := le_rfl, hM1 := le_rfl, hMG := by decide
        hCψ_nonneg := by norm_num, hCh_nonneg := by norm_num
        hσ_nonneg := le_rfl, hD_nonneg := by norm_num
        ψ_diff := differentiable_fst.add differentiable_snd
        ψGrad1_lip := fun _ _ _ _ => by rw [hψ1, hψ1, sub_self, abs_zero]; simp
        ψGrad2_lip := fun _ _ _ _ => by rw [hψ2, hψ2, sub_self, abs_zero]; simp
        ψGrad1_bdd := fun _ _ => by rw [hψ1]; norm_num
        ψGrad2_bdd := fun _ _ => by rw [hψ2]; norm_num
        h_diff := fun z w => (hh_grad z w).differentiableAt
        hGrad_lip := fun z w₁ w₂ => by
          rw [hhGrad, hhGrad]
          have hsub : (w₁ / Real.sqrt (1 + w₁ ^ 2) + if z.1 = 0 then (1 : ℝ) else -1) / 2 -
              (w₂ / Real.sqrt (1 + w₂ ^ 2) + if z.1 = 0 then (1 : ℝ) else -1) / 2 =
              (1 / 2 : ℝ) * ((Real.sqrt (1 + ‖w₁‖ ^ 2))⁻¹ • w₁ -
                (Real.sqrt (1 + ‖w₂‖ ^ 2))⁻¹ • w₂) := by
            simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul, inv_mul_eq_div]; ring
          rw [hsub, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          have h2 := norm_inv_sqrt_smul_sub_le w₁ w₂
          simp only [NNReal.coe_one, one_mul]
          linarith
        hGrad_bdd := fun z w => by
          rw [hhGrad, Real.norm_eq_abs]
          have hw : |w / Real.sqrt (1 + w ^ 2)| ≤ 1 := by
            rw [abs_div, abs_of_pos (by positivity : 0 < Real.sqrt (1 + w ^ 2)),
              div_le_one (by positivity), ← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by linarith)
          have hsign : |if z.1 = 0 then (1 : ℝ) else (-1 : ℝ)| = 1 := by split_ifs <;> norm_num
          have htri := abs_add_le (w / Real.sqrt (1 + w ^ 2)) (if z.1 = 0 then (1 : ℝ) else -1)
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        var_G1 := fun k m w => by
          simp_rw [hG1_eq, hd1]
          change pmfExp (PMF.pure m) _ ≤ 0 ^ 2
          rw [pmfExp_pure]
          simp only [sub_self, norm_zero, zero_pow two_ne_zero, pmfExp_const,
            Finset.sum_const_zero, mul_zero, le_rfl]
        var_G2 := fun k m w => by
          simp_rw [hG2_eq, hd2]
          change pmfExp (PMF.pure m) _ ≤ 0 ^ 2
          rw [pmfExp_pure]
          simp only [sub_self, norm_zero, zero_pow two_ne_zero, pmfExp_const,
            Finset.sum_const_zero, mul_zero, le_rfl]
        hetero := fun k m w => by
          rw [P.clientGrad_eq, hd1, hd2, hglob_grad, hhGrad]
          have hsub : (w / Real.sqrt (1 + w ^ 2) + if m.1 = 0 then (1 : ℝ) else -1) / 2 +
              (w / Real.sqrt (1 + w ^ 2) + if m.1 = 0 then (1 : ℝ) else -1) / 2 -
              w / Real.sqrt (1 + w ^ 2) = if m.1 = 0 then (1 : ℝ) else -1 := by ring
          rw [hsub, Real.norm_eq_abs, sq_abs]
          split_ifs <;> norm_num }
  have hmin : ∀ w : ℝ, (1 : ℝ) ≤ P.globalObj w := fun w => by
    rw [hglob]; exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg w])
  have hg0 : P.globalObj 0 = 1 := by rw [hglob]; norm_num
  refine ⟨P, hA, rfl, rfl, rfl, hmin, hg0, fun C => ?_⟩
  let E : ℕ := max 200 (Nat.ceil (256 * max C 0) + 1)
  let η : ℝ := 1 / (4 * (E : ℝ))
  have hE200 : 200 ≤ E := le_max_left _ _
  have hE1 : 1 ≤ E := by omega
  have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr hE1
  have hηpos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 800 := by
    have hE200R : (200 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE200
    dsimp only [η]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hstep : pairwiseSmoothConst 0 1 1 1 * (η * (P.K : ℝ) * (1 : ℕ)) ≤ 1 / 100 := by
    rw [pairwiseSmoothConst_eq]
    simp only [P, Nat.cast_one, NNReal.coe_zero, NNReal.coe_one]
    linarith
  -- Step formula for `osfpEpochIter` on any `ω` (independent of buffers since `ψ = +`):
  let F' : ℝ → ℝ := fun w => w / Real.sqrt (1 + w ^ 2)
  let sgn : Fin 2 → ℝ := fun z => if z.1 = 0 then (1 / 2 : ℝ) else (-1 / 2 : ℝ)
  have hstep_eq : ∀ (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M 1 (Fin 2)) (e : ℕ)
      (he : e < E),
      let ωe := ω ⟨e + 1, Nat.succ_lt_succ he⟩
      let m := subsetEnum (ωe.S 0) 0
      let we := P.osfpEpochIter η ω 0 e
      P.osfpEpochIter η ω 0 (e + 1) =
        (we - η * F' we) - η * (sgn (ωe.z₁ 0 m 0) + sgn (ωe.z₂ 0 m 0)) := fun ω e he => by
    dsimp only
    rw [P.osfpEpochIter_eq, P.osfpEpochState_succ_of_lt η ω 0 he]
    dsimp only
    rw [osfpGroupPrefix_succ P η le_rfl _ _ _ _ (by decide : 0 < P.K),
      osfpGroupPrefix_zero P η le_rfl]
    simp_rw [osfpLocalIter_succ P η _ _ _ _ _ _ _ _ _ _ (by decide : 0 < 1),
      osfpLocalIter_zero, hG1S_eq, hG2S_eq, hhGrad, smul_eq_mul]
    rw [Fin.sum_univ_one]
    have hM1 : (P.M : ℝ) = 1 := by simp only [P, Nat.cast_one]
    have hzeroK : ∀ h : 0 < P.K, (⟨0, h⟩ : Fin P.K) = 0 := fun _ => Fin.ext rfl
    rw [hM1, inv_one, one_mul]
    simp only [F', sgn, P.osfpEpochIter_eq, hzeroK]
    split_ifs <;> ring
  -- Universal bound `|w_e| ≤ e * η` for ALL `ω`:
  have habs_le : ∀ (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M 1 (Fin 2)) (e : ℕ),
      e ≤ E → |P.osfpEpochIter η ω 0 e| ≤ (e : ℝ) * η := fun ω e => by
    induction e with
    | zero =>
      intro _
      rw [P.osfpEpochIter_eq, P.osfpEpochState_zero]
      simp only [Nat.cast_zero, zero_mul, abs_zero, le_rfl]
    | succ r ih =>
      intro hr
      have hrE : r < E := Nat.lt_of_succ_le hr
      rw [hstep_eq ω r hrE]
      set wr := P.osfpEpochIter η ω 0 r
      have hsr : 1 ≤ Real.sqrt (1 + wr ^ 2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg wr])
      have hfac : 0 ≤ 1 - η / Real.sqrt (1 + wr ^ 2) := by
        have h1 : η / Real.sqrt (1 + wr ^ 2) ≤ η := div_le_self hηpos.le hsr
        linarith
      have hshrink : |wr - η * F' wr| ≤ |wr| := by
        have hid : wr - η * F' wr = (1 - η / Real.sqrt (1 + wr ^ 2)) * wr := by
          dsimp only [F']; ring
        rw [hid, abs_mul, abs_of_nonneg hfac]
        have hle1 : 1 - η / Real.sqrt (1 + wr ^ 2) ≤ 1 := by
          have : 0 ≤ η / Real.sqrt (1 + wr ^ 2) := by positivity
          linarith
        nlinarith [abs_nonneg wr]
      have hsgn_le : ∀ z : Fin 2, |sgn z| = 1 / 2 := fun z => by
        dsimp only [sgn]; split_ifs <;> norm_num
      let z₁ := (ω ⟨r + 1, Nat.succ_lt_succ hrE⟩).z₁ 0
        (subsetEnum ((ω ⟨r + 1, Nat.succ_lt_succ hrE⟩).S 0) 0) 0
      let z₂ := (ω ⟨r + 1, Nat.succ_lt_succ hrE⟩).z₂ 0
        (subsetEnum ((ω ⟨r + 1, Nat.succ_lt_succ hrE⟩).S 0) 0) 0
      have hnoise : |η * (sgn z₁ + sgn z₂)| ≤ η := by
        rw [abs_mul, abs_of_pos hηpos]
        have htri := abs_add_le (sgn z₁) (sgn z₂)
        rw [hsgn_le, hsgn_le] at htri
        nlinarith
      calc |(wr - η * F' wr) - η * (sgn z₁ + sgn z₂)|
          ≤ |wr - η * F' wr| + |η * (sgn z₁ + sgn z₂)| := abs_sub _ _
        _ ≤ (r : ℝ) * η + η := add_le_add (le_trans hshrink (ih hrE.le)) hnoise
        _ = ((r + 1 : ℕ) : ℝ) * η := by push_cast; ring
  -- Independence of `w_e` from future sample `ω ⟨e + 1, _⟩`:
  have hindep : ∀ (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M 1 (Fin 2)) (e : ℕ)
      (he : e < E) (x : OsfpEpochSample P.K P.G₀ P.M 1 (Fin 2)),
      P.osfpEpochIter η (Function.update ω ⟨e + 1, Nat.succ_lt_succ he⟩ x) 0 e =
        P.osfpEpochIter η ω 0 e := by
    intro ω e he x
    suffices hgen : ∀ k ≤ e,
        P.osfpEpochIter η (Function.update ω ⟨e + 1, Nat.succ_lt_succ he⟩ x) 0 k =
          P.osfpEpochIter η ω 0 k from hgen e le_rfl
    intro k
    induction k with
    | zero =>
      intro _; simp only [P.osfpEpochIter_eq, P.osfpEpochState_zero]
    | succ r ih =>
      intro hr
      have hrE : r < E := lt_of_lt_of_le (Nat.lt_of_succ_le hr) he.le
      rw [hstep_eq _ r hrE, hstep_eq _ r hrE, ih (Nat.le_of_succ_le hr)]
      have hne : (⟨r + 1, Nat.succ_lt_succ hrE⟩ : Fin (E + 1)) ≠
          ⟨e + 1, Nat.succ_lt_succ he⟩ := fun h => by
        have hv : r + 1 = e + 1 := congrArg Fin.val h; omega
      simp only [Function.update_of_ne hne]
  -- Expected second moment recursion `𝔼[w_e²] ≥ (1 / 2) * e * η²`:
  let p := P.osfpStageNoisePMF E 1 hA.hMG
  have hsq_lb : ∀ e ≤ E, (1 / 2 : ℝ) * (e : ℝ) * η ^ 2 ≤
      pmfExp p (fun ω => (P.osfpEpochIter η ω 0 e) ^ 2) := by
    intro e
    induction e with
    | zero =>
      intro _
      simp only [Nat.cast_zero, mul_zero, zero_mul]
      exact le_trans (by rw [pmfExp_zero]) (pmfExp_mono p fun _ => sq_nonneg _)
    | succ r ih =>
      intro hr
      have hrE : r < E := Nat.lt_of_succ_le hr
      have hcond : pmfExp p (fun ω => (P.osfpEpochIter η ω 0 (r + 1)) ^ 2) =
          pmfExp p (fun ω => (P.osfpEpochIter η ω 0 r - η * F' (P.osfpEpochIter η ω 0 r)) ^ 2 +
            η ^ 2) := by
        dsimp only [p]
        rw [P.osfpStageNoisePMF_eq, pmfExp_pi_cond_update _ ⟨r + 1, Nat.succ_lt_succ hrE⟩]
        refine congrArg (pmfExp _) (funext fun ω => ?_)
        let wr := P.osfpEpochIter η ω 0 r
        have hrew : ∀ x : OsfpEpochSample P.K P.G₀ P.M 1 (Fin 2),
            (P.osfpEpochIter η (Function.update ω ⟨r + 1, Nat.succ_lt_succ hrE⟩ x) 0 (r + 1)) ^ 2 =
            (wr - η * F' wr) ^ 2 -
              2 * (wr - η * F' wr) * η *
                (sgn (x.z₁ 0 (subsetEnum (x.S 0) 0) 0) + sgn (x.z₂ 0 (subsetEnum (x.S 0) 0) 0)) +
              η ^ 2 * (sgn (x.z₁ 0 (subsetEnum (x.S 0) 0) 0) +
                sgn (x.z₂ 0 (subsetEnum (x.S 0) 0) 0)) ^ 2 := fun x => by
          rw [hstep_eq _ r hrE, hindep ω r hrE x]
          simp only [Function.update_self, wr]; ring
        simp_rw [hrew]
        rw [P.pmfExp_osfpEpochDist]
        simp_rw [pmfExp_const]
        -- Integrate out the point-mass `z₁` and `z₂` distributions:
        have hz_eval : ∀ S : Fin P.K → SubsetCard P.G₀ P.M,
            pmfExp (Cslib.Probability.PMF.pi fun k => Cslib.Probability.PMF.pi fun m =>
              Cslib.Probability.PMF.pi fun _ : Fin 1 => P.posDist k m) (fun z₁ =>
              pmfExp (Cslib.Probability.PMF.pi fun k => Cslib.Probability.PMF.pi fun m =>
                Cslib.Probability.PMF.pi fun _ : Fin 1 => P.negDist k m) (fun z₂ =>
                  (wr - η * F' wr) ^ 2 -
                    2 * (wr - η * F' wr) * η *
                      (sgn (z₁ 0 (subsetEnum (S 0) 0) 0) + sgn (z₂ 0 (subsetEnum (S 0) 0) 0)) +
                    η ^ 2 * (sgn (z₁ 0 (subsetEnum (S 0) 0) 0) +
                      sgn (z₂ 0 (subsetEnum (S 0) 0) 0)) ^ 2)) =
            (wr - η * F' wr) ^ 2 -
              2 * (wr - η * F' wr) * η * (if (subsetEnum (S 0) 0).1 = 0 then (1 : ℝ) else -1) +
              η ^ 2 := fun S => by
          have hpi_pure : ∀ (g : (Fin P.K → Fin P.G₀ → Fin 1 → Fin 2) → ℝ),
              pmfExp (Cslib.Probability.PMF.pi fun _ : Fin P.K =>
                Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
                  Cslib.Probability.PMF.pi fun _ : Fin 1 => PMF.pure m) g =
              g (fun _ m _ => m) := fun g => by
            simp_rw [pmf_pi_pure, pmfExp_pure]
          change pmfExp (Cslib.Probability.PMF.pi fun _ : Fin P.K =>
            Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
              Cslib.Probability.PMF.pi fun _ : Fin 1 => PMF.pure m) (fun z₁ =>
            pmfExp (Cslib.Probability.PMF.pi fun _ : Fin P.K =>
              Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
                Cslib.Probability.PMF.pi fun _ : Fin 1 => PMF.pure m) _) = _
          simp_rw [hpi_pure]
          dsimp only [sgn]
          split_ifs <;> ring
        simp_rw [hz_eval]
        rw [pmfExp_add, pmfExp_sub, pmfExp_const, pmfExp_const, pmfExp_const_mul]
        rw [pmfExp_pi_eval (α := fun _ : Fin P.K => SubsetCard P.G₀ P.M)
          (fun _ => uniformSubsetPMF P.G₀ P.M hA.hMG) (0 : Fin P.K)
          (fun S : SubsetCard P.G₀ P.M => if (subsetEnum S 0).1 = 0 then (1 : ℝ) else -1)]
        have havg := pmfExpVec_uniformSubset_avg (G₀ := 2) (M := 1) le_rfl (by decide)
          (fun i : Fin 2 => if i.1 = 0 then (1 : ℝ) else -1)
        rw [pmfExpVec_real_eq] at havg
        simp only [Nat.cast_one] at havg
        have hsum_eq : (fun S : SubsetCard P.G₀ P.M =>
              if (subsetEnum S 0).1 = 0 then (1 : ℝ) else -1) =
            fun S => ((1 : ℝ)⁻¹) • ∑ i ∈ S.1, (if i.1 = 0 then (1 : ℝ) else -1) := by
          ext S
          rw [← sum_subsetEnum_eq S, Fin.sum_univ_one]
          simp only [inv_one, one_smul]
        rw [hsum_eq]
        change (wr - η * F' wr) ^ 2 - 2 * (wr - η * F' wr) * η *
            pmfExp (uniformSubsetPMF 2 1 (by decide))
              (fun S => ((1 : ℝ)⁻¹) • ∑ i ∈ S.1, (if i.1 = 0 then (1 : ℝ) else -1)) + η ^ 2 = _
        rw [havg, Fin.sum_univ_two]
        dsimp only [wr]
        norm_num
      rw [hcond, pmfExp_add, pmfExp_const]
      have hstep_lb : ∀ ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M 1 (Fin 2),
          (1 - 2 * η) * (P.osfpEpochIter η ω 0 r) ^ 2 ≤
          (P.osfpEpochIter η ω 0 r - η * F' (P.osfpEpochIter η ω 0 r)) ^ 2 := fun ω => by
        set wr := P.osfpEpochIter η ω 0 r
        have h1 : 1 ≤ Real.sqrt (1 + wr ^ 2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg wr])
        have hwf : wr * F' wr ≤ wr ^ 2 := by
          have : wr * F' wr = wr ^ 2 / Real.sqrt (1 + wr ^ 2) := by dsimp only [F']; ring
          rw [this]; exact div_le_self (sq_nonneg wr) h1
        have hsq_nn : 0 ≤ (η * F' wr) ^ 2 := sq_nonneg _
        nlinarith
      have hmono := pmfExp_mono p hstep_lb
      rw [pmfExp_const_mul] at hmono
      have hih := ih hrE.le
      have h12 : 0 ≤ 1 - 2 * η := by linarith
      have hrη : (r : ℝ) * η ≤ 1 / 4 := by
        have hrE' : (r : ℝ) ≤ (E : ℝ) := Nat.cast_le.mpr hrE.le
        have hEη : (E : ℝ) * η = 1 / 4 := by dsimp only [η]; field_simp [hEpos.ne']
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hih h12
      push_cast
      nlinarith
  refine ⟨E, η, hE1, hηpos, hstep, ?_⟩
  -- Lower bound average expected squared gradient norm by `η / 64`:
  have hgrad_lb : ∀ e : Fin E,
      (1 / 4 : ℝ) * (e.1 : ℝ) * η ^ 2 ≤
        pmfExp p (fun ω => ‖gradient P.globalObj (P.osfpEpochIter η ω 0 e.1)‖ ^ 2) := fun e => by
    have hpt : ∀ ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M 1 (Fin 2),
        (1 / 2 : ℝ) * (P.osfpEpochIter η ω 0 e.1) ^ 2 ≤
        ‖gradient P.globalObj (P.osfpEpochIter η ω 0 e.1)‖ ^ 2 := fun ω => by
      rw [hglob_grad, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt (by positivity : 0 ≤ 1 + (P.osfpEpochIter η ω 0 e.1) ^ 2)]
      have habs := habs_le ω e.1 e.2.le
      have heE : (e.1 : ℝ) ≤ (E : ℝ) := Nat.cast_le.mpr e.2.le
      have hEη : (E : ℝ) * η = 1 / 4 := by dsimp only [η]; field_simp [hEpos.ne']
      have hw1 : (P.osfpEpochIter η ω 0 e.1) ^ 2 ≤ 1 := by
        have hle : |P.osfpEpochIter η ω 0 e.1| ≤ 1 := by nlinarith
        nlinarith [sq_abs (P.osfpEpochIter η ω 0 e.1), abs_nonneg (P.osfpEpochIter η ω 0 e.1)]
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (P.osfpEpochIter η ω 0 e.1)]
    have hm := pmfExp_mono p hpt
    rw [pmfExp_const_mul] at hm
    linarith [hsq_lb e.1 e.2.le]
  have hsum_lb : η / 64 ≤ ((E : ℝ)⁻¹) * ∑ e : Fin E,
      pmfExp p (fun ω => ‖gradient P.globalObj (P.osfpEpochIter η ω 0 e.1)‖ ^ 2) := by
    have h1 := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hgrad_lb e
    have hsum_nat : ∑ e : Fin E, (e.1 : ℝ) = (E : ℝ) * ((E : ℝ) - 1) / 2 := by
      have hnat : 2 * ∑ i ∈ Finset.range E, i = E * (E - 1) := by
        simpa only [mul_comm] using Finset.sum_range_id_mul_two E
      have hR : (2 : ℝ) * ∑ i ∈ Finset.range E, (i : ℝ) = (E : ℝ) * ((E : ℝ) - 1) := by
        have hE1' : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE1
        have := congrArg (Nat.cast (R := ℝ)) hnat
        push_cast [Nat.cast_sub hE1] at this
        exact this
      rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) E]
      linarith
    have hlin : ∑ e : Fin E, (1 / 4 : ℝ) * (e.1 : ℝ) * η ^ 2 =
        (E : ℝ) * ((E : ℝ) - 1) * η ^ 2 / 8 := by
      have hfac : ∑ e : Fin E, (1 / 4 : ℝ) * (e.1 : ℝ) * η ^ 2 =
          ((1 / 4 : ℝ) * η ^ 2) * ∑ e : Fin E, (e.1 : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
      rw [hfac, hsum_nat]; ring
    rw [hlin] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hEpos.le)
    have hsimp : (E : ℝ)⁻¹ * ((E : ℝ) * ((E : ℝ) - 1) * η ^ 2 / 8) = ((E : ℝ) - 1) * η ^ 2 / 8 := by
      field_simp [hEpos.ne']
    rw [hsimp] at h2
    have hE2 : (E : ℝ) / 2 ≤ (E : ℝ) - 1 := by
      have hE200R : (200 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE200
      linarith
    have hEη : (E : ℝ) * η = 1 / 4 := by dsimp only [η]; field_simp [hEpos.ne']
    have h3 : η / 64 ≤ ((E : ℝ) - 1) * η ^ 2 / 8 := by nlinarith
    exact le_trans h3 h2
  have hRHS_eq : 8 * (P.globalObj 0 - 1) / (η * (1 : ℕ) * (P.K : ℝ) * (E : ℝ)) +
      C * (pairwiseSmoothConst 0 1 1 1) ^ 2 * η ^ 2 * ((1 : ℕ) : ℝ) ^ 2 *
        (P.K : ℝ) ^ 2 * ((1 : ℝ) ^ 2 + 4 * (0 : ℝ) ^ 2) +
      1024 * pairwiseSmoothConst 0 1 1 1 * η * (0 : ℝ) ^ 2 / (P.M : ℝ) = 4 * C * η ^ 2 := by
    rw [hg0, pairwiseSmoothConst_eq]
    simp only [P, Nat.cast_one, NNReal.coe_zero, NNReal.coe_one]
    ring
  rw [hRHS_eq]
  have h4C : 4 * C * η < 1 / 64 := by
    have hEC : 256 * max C 0 < (E : ℝ) := by
      have h1 : Nat.ceil (256 * max C 0) + 1 ≤ E := le_max_right _ _
      have h2 : 256 * max C 0 ≤ (Nat.ceil (256 * max C 0) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (256 * max C 0) : ℝ) + 1 ≤ (E : ℝ) := by exact_mod_cast h1
      linarith
    have hC_le : C ≤ max C 0 := le_max_left C 0
    dsimp only [η]
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hlt : 4 * C * η ^ 2 < η / 64 := by nlinarith only [h4C, hηpos]
  exact lt_of_lt_of_le hlt hsum_lb

end Counterexamples

end Papers.arxiv_2601_01649
