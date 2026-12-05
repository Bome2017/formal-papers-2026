/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milind Nakul, Vidya Muthukumar, Ashwin
   Pananjady, "Next-token functional estimation", arXiv:2609.19529 (v1),
   https://arxiv.org/abs/2609.19529v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19529.SurpriseCorollary

/-!
# Classification Test Error Corollary (Section 4.4, Appendix A.5)

This module formalizes Corollary 4 (`corollary:test_error`, `corollary_test_error`), establishing
the mean-squared error upper bound for the leave-a-window-out test error estimator
`testErrorEstimator` under uniform stability (`IsUniformlyStableAlg`) and bounded loss `ℓ ∈ [0, 1]`
for all `1 ≤ τ` and `2 * τ ≤ n` (including the `n = 2, τ = 1` boundary case).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

noncomputable section

namespace Papers.arxiv_2609_19529

section TestErrorCorollary

private lemma uniformStable_erase_one {X : Type*} [MeasurableSpace X]
    {ℓ : (X → ℝ) → X × BinaryLabel → ℝ}
    {alg : FiniteMeasure (X × BinaryLabel) → X → ℝ}
    {C : ℝ} (hstab : IsUniformlyStableAlg ℓ alg C)
    {n : ℕ} (z : Fin n → X × BinaryLabel) (w : X × BinaryLabel)
    {T : Finset (Fin n)} (hT2 : 2 ≤ T.card) {a : Fin n} (ha : a ∈ T) :
    |ℓ (alg (empiricalCountingMeasure (fun k : T ↦ z k.1))) w -
        ℓ (alg (empiricalCountingMeasure (fun k : (T.erase a) ↦ z k.1))) w| ≤
      C / (T.card : ℝ) := by
  let eT : Fin T.card ≃ T := (Finset.equivFin T).symm
  let i₀ : Fin T.card := (Finset.equivFin T) ⟨a, ha⟩
  let eT' : {j : Fin T.card // j ≠ i₀} ≃ (T.erase a) :=
    { toFun := fun j ↦
        ⟨(eT j.1).1, Finset.mem_erase.mpr
          ⟨fun heq ↦ j.2 (eT.eq_symm_apply.mpr (Subtype.ext heq)), (eT j.1).2⟩⟩
      invFun := fun k ↦
        ⟨(Finset.equivFin T) ⟨k.1, Finset.mem_of_mem_erase k.2⟩,
          fun heq ↦ Finset.ne_of_mem_erase k.2 (by
            have := congrArg (fun u ↦ (eT u).1) heq
            simpa [i₀, eT, Equiv.symm_apply_apply] using this)⟩
      left_inv := fun j ↦ by ext; simp [eT]
      right_inv := fun k ↦ by ext; simp [eT] }
  have hL : empiricalCountingMeasure (fun k : T ↦ z k.1) =
      empiricalCountingMeasure (fun k : Fin T.card ↦ z (eT k).1) :=
    (empiricalCountingMeasure_comp_equiv eT (fun k : T ↦ z k.1)).symm
  have hR : empiricalCountingMeasure (fun k : (T.erase a) ↦ z k.1) =
      empiricalCountingMeasure (fun j : {j : Fin T.card // j ≠ i₀} ↦ z (eT j.1).1) :=
    (empiricalCountingMeasure_comp_equiv eT' (fun k : (T.erase a) ↦ z k.1)).symm
  rw [hL, hR]
  exact (isUniformlyStableAlg_iff.mp hstab).2 T.card hT2 (fun k ↦ z (eT k).1) w i₀

private lemma uniformStable_finset_sdiff_le {X : Type*} [MeasurableSpace X]
    {ℓ : (X → ℝ) → X × BinaryLabel → ℝ}
    {alg : FiniteMeasure (X × BinaryLabel) → X → ℝ}
    {C : ℝ} (hstab : IsUniformlyStableAlg ℓ alg C)
    {n : ℕ} (z : Fin n → X × BinaryLabel) (w : X × BinaryLabel)
    {S : Finset (Fin n)} (hS1 : 1 ≤ S.card) :
    ∀ (d : ℕ) (T : Finset (Fin n)), S ⊆ T → (T \ S).card = d →
      |ℓ (alg (empiricalCountingMeasure (fun k : T ↦ z k.1))) w -
          ℓ (alg (empiricalCountingMeasure (fun k : S ↦ z k.1))) w| ≤
        (d : ℝ) * (C / (S.card + 1 : ℝ)) := by
  intro d
  induction d with
  | zero =>
    intro T hST hd
    have hTS : T = S :=
      le_antisymm (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd)) hST
    subst hTS
    simp
  | succ d ih =>
    intro T hST hd
    have hne : (T \ S).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hne
    have haT : a ∈ T := (Finset.mem_sdiff.mp ha).1
    have haS : a ∉ S := (Finset.mem_sdiff.mp ha).2
    let T' := T.erase a
    have hST' : S ⊆ T' := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun hxa ↦ haS (hxa ▸ hx), hST hx⟩
    have hdiff_eq : T' \ S = (T \ S).erase a := by
      ext x
      simp only [T', Finset.mem_sdiff, Finset.mem_erase]
      tauto
    have hd' : (T' \ S).card = d := by
      rw [hdiff_eq, Finset.card_erase_of_mem ha, hd]
      simp
    have hT'_card : S.card ≤ T'.card := Finset.card_le_card hST'
    have hT_card : T'.card + 1 = T.card := Finset.card_erase_add_one haT
    have hT2 : 2 ≤ T.card := by omega
    have hS1_le_T : S.card + 1 ≤ T.card := by omega
    have hstep : |ℓ (alg (empiricalCountingMeasure (fun k : T ↦ z k.1))) w -
        ℓ (alg (empiricalCountingMeasure (fun k : T' ↦ z k.1))) w| ≤
        C / (S.card + 1 : ℝ) := by
      refine (uniformStable_erase_one hstab z w hT2 haT).trans ?_
      exact div_le_div_of_nonneg_left hstab.nonneg (by positivity) (by exact_mod_cast hS1_le_T)
    have hrec := ih T' hST' hd'
    calc |ℓ (alg (empiricalCountingMeasure (fun k : T ↦ z k.1))) w -
            ℓ (alg (empiricalCountingMeasure (fun k : S ↦ z k.1))) w|
        ≤ |ℓ (alg (empiricalCountingMeasure (fun k : T ↦ z k.1))) w -
              ℓ (alg (empiricalCountingMeasure (fun k : T' ↦ z k.1))) w| +
            |ℓ (alg (empiricalCountingMeasure (fun k : T' ↦ z k.1))) w -
              ℓ (alg (empiricalCountingMeasure (fun k : S ↦ z k.1))) w| := abs_sub_le _ _ _
      _ ≤ C / (S.card + 1 : ℝ) + (d : ℝ) * (C / (S.card + 1 : ℝ)) := add_le_add hstep hrec
      _ = ((d + 1 : ℕ) : ℝ) * (C / (S.card + 1 : ℝ)) := by push_cast; ring

private lemma hasDeletionStabilityAt_testError
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → X × BinaryLabel} {n τ : ℕ} (hZ : ∀ k ≤ n, Measurable (Z k))
    (hτ1 : 1 ≤ τ) (h2τ : 2 * τ ≤ n)
    {ℓ : (X → ℝ) → X × BinaryLabel → ℝ}
    {alg : FiniteMeasure (X × BinaryLabel) → X → ℝ}
    (hf_meas : ∀ m : ℕ, Measurable (fun p : (X × BinaryLabel) × (Fin m → X × BinaryLabel) ↦
      ℓ (alg (empiricalCountingMeasure p.2)) p.1))
    (hℓ01 : ∀ g w, 0 ≤ ℓ g w ∧ ℓ g w ≤ 1)
    {C : ℝ} (hstab : IsUniformlyStableAlg ℓ alg C) :
    HasDeletionStabilityAt μ Z (testErrorFunctional ℓ alg) n τ
      (C * (τ : ℝ) / ((n - τ + 1 : ℕ) : ℝ)) := by
  have hn0 : 0 < n := by omega
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  rw [hasDeletionStabilityAt_iff]
  refine ⟨div_nonneg (mul_nonneg hstab.nonneg (Nat.cast_nonneg τ)) (Nat.cast_nonneg _), ?_⟩
  have hterm : ∀ i : Fin n,
      |∫ ω, testErrorFunctional ℓ alg (Z n ω) (empiricalCountingMeasure (trajPrefix Z n ω)) ∂μ -
          ∫ ω, testErrorFunctional ℓ alg (Z n ω)
            (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ Z k.1 ω)) ∂μ| ≤
        C * (τ : ℝ) / ((n - τ + 1 : ℕ) : ℝ) := by
    intro i
    let eU : Fin n ≃ (Finset.univ : Finset (Fin n)) :=
      { toFun := fun j ↦ ⟨j, Finset.mem_univ j⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eR : Fin (retainedSet n τ i).card ≃ retainedSet n τ i := (Finset.equivFin _).symm
    have hL_meas : Measurable (fun ω ↦
        testErrorFunctional ℓ alg (Z n ω) (empiricalCountingMeasure (trajPrefix Z n ω))) := by
      have hfn : (fun ω ↦
          testErrorFunctional ℓ alg (Z n ω) (empiricalCountingMeasure (trajPrefix Z n ω))) =
          (fun p : (X × BinaryLabel) × (Fin n → X × BinaryLabel) ↦
            ℓ (alg (empiricalCountingMeasure p.2)) p.1) ∘ (fun ω ↦ (Z n ω, trajPrefix Z n ω)) :=
        funext fun ω ↦ testErrorFunctional_def ℓ alg _ _
      rw [hfn]
      exact (hf_meas n).comp ((hZ n le_rfl).prodMk (measurable_trajPrefix hZ))
    have hR_meas : Measurable (fun ω ↦
        testErrorFunctional ℓ alg (Z n ω)
          (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ Z k.1 ω))) := by
      let φ : Ω → (X × BinaryLabel) × (Fin (retainedSet n τ i).card → X × BinaryLabel) :=
        fun ω ↦ (Z n ω, fun r ↦ Z (eR r).1.1 ω)
      have hfn : (fun ω ↦
          testErrorFunctional ℓ alg (Z n ω)
            (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ Z k.1 ω))) =
          (fun p : (X × BinaryLabel) × (Fin (retainedSet n τ i).card → X × BinaryLabel) ↦
            ℓ (alg (empiricalCountingMeasure p.2)) p.1) ∘ φ := by
        ext ω
        rw [Function.comp_apply, testErrorFunctional_def]
        dsimp only [φ]
        rw [show (fun r ↦ Z (eR r).1.1 ω) = (fun k : retainedSet n τ i ↦ Z k.1 ω) ∘ eR from rfl,
          empiricalCountingMeasure_comp_equiv]
      rw [hfn]
      exact (hf_meas _).comp ((hZ n le_rfl).prodMk
        (measurable_pi_iff.mpr fun r ↦ hZ (eR r).1.1 (eR r).1.isLt.le))
    have hL_int : Integrable (fun ω ↦
        testErrorFunctional ℓ alg (Z n ω) (empiricalCountingMeasure (trajPrefix Z n ω))) μ :=
      (integrable_const (1 : ℝ)).mono' hL_meas.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          have h01 := hℓ01 (alg (empiricalCountingMeasure (trajPrefix Z n ω))) (Z n ω)
          rw [testErrorFunctional_def, Real.norm_eq_abs, abs_le]; exact ⟨by linarith, h01.2⟩)
    have hR_int : Integrable (fun ω ↦
        testErrorFunctional ℓ alg (Z n ω)
          (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ Z k.1 ω))) μ :=
      (integrable_const (1 : ℝ)).mono' hR_meas.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          have h01 := hℓ01
            (alg (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ Z k.1 ω))) (Z n ω)
          rw [testErrorFunctional_def, Real.norm_eq_abs, abs_le]; exact ⟨by linarith, h01.2⟩)
    have hS1 : 1 ≤ (retainedSet n τ i).card := by
      have := card_retainedSet_ge (n := n) (τ := τ) i
      omega
    have hpt : ∀ ω,
        |testErrorFunctional ℓ alg (Z n ω) (empiricalCountingMeasure (trajPrefix Z n ω)) -
            testErrorFunctional ℓ alg (Z n ω)
              (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ Z k.1 ω))| ≤
          C * (τ : ℝ) / ((n - τ + 1 : ℕ) : ℝ) := fun ω ↦ by
      have heqU : empiricalCountingMeasure (trajPrefix Z n ω) =
          empiricalCountingMeasure (fun k : (Finset.univ : Finset (Fin n)) ↦ Z k.1.1 ω) := by
        have hpref : trajPrefix Z n ω =
            (fun k : (Finset.univ : Finset (Fin n)) ↦ Z k.1.1 ω) ∘ eU :=
          funext fun k ↦ by rw [trajPrefix_apply]; rfl
        rw [hpref]
        exact empiricalCountingMeasure_comp_equiv eU _
      have hdiff_eq : (Finset.univ \ retainedSet n τ i).card = (deletedWindow n τ i).card := by
        congr 1
        ext k
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_retainedSet, mem_deletedWindow]
        omega
      have hbound := uniformStable_finset_sdiff_le hstab (fun j : Fin n ↦ Z j.1 ω) (Z n ω) hS1
        ((Finset.univ \ retainedSet n τ i).card) Finset.univ (Finset.subset_univ _) rfl
      rw [testErrorFunctional_def, testErrorFunctional_def, heqU]
      refine hbound.trans ?_
      have hd_le : (Finset.univ \ retainedSet n τ i).card ≤ τ := by
        rw [hdiff_eq]; exact card_deletedWindow_le n τ i
      have hcard_ge : n - τ + 1 ≤ (retainedSet n τ i).card + 1 := by
        have := card_retainedSet_ge (n := n) (τ := τ) i
        omega
      calc ((Finset.univ \ retainedSet n τ i).card : ℝ) * (C / ((retainedSet n τ i).card + 1 : ℝ))
          ≤ (τ : ℝ) * (C / ((retainedSet n τ i).card + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hd_le)
              (div_nonneg hstab.nonneg (by positivity))
        _ ≤ (τ : ℝ) * (C / ((n - τ + 1 : ℕ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact div_le_div_of_nonneg_left hstab.nonneg
              (by positivity) (by exact_mod_cast hcard_ge)
        _ = C * (τ : ℝ) / ((n - τ + 1 : ℕ) : ℝ) := by ring
    calc |∫ ω, testErrorFunctional ℓ alg (Z n ω)
            (empiricalCountingMeasure (trajPrefix Z n ω)) ∂μ -
          ∫ ω, testErrorFunctional ℓ alg (Z n ω)
            (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ Z k.1 ω)) ∂μ|
        = |∫ ω, (testErrorFunctional ℓ alg (Z n ω)
            (empiricalCountingMeasure (trajPrefix Z n ω)) -
            testErrorFunctional ℓ alg (Z n ω)
              (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ Z k.1 ω))) ∂μ| := by
          rw [← integral_sub hL_int hR_int]
      _ = ‖∫ ω, (testErrorFunctional ℓ alg (Z n ω)
            (empiricalCountingMeasure (trajPrefix Z n ω)) -
            testErrorFunctional ℓ alg (Z n ω)
              (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ Z k.1 ω))) ∂μ‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ ω, ‖testErrorFunctional ℓ alg (Z n ω)
            (empiricalCountingMeasure (trajPrefix Z n ω)) -
            testErrorFunctional ℓ alg (Z n ω)
              (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ Z k.1 ω))‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Ω, (C * (τ : ℝ) / ((n - τ + 1 : ℕ) : ℝ)) ∂μ := by
          refine integral_mono ((hL_int.sub hR_int).norm) (integrable_const _) fun ω ↦ ?_
          rw [Real.norm_eq_abs]; exact hpt ω
      _ = C * (τ : ℝ) / ((n - τ + 1 : ℕ) : ℝ) := by simp
  calc (n : ℝ)⁻¹ * ∑ i : Fin n,
        |∫ ω, testErrorFunctional ℓ alg (Z n ω) (empiricalCountingMeasure (trajPrefix Z n ω)) ∂μ -
          ∫ ω, testErrorFunctional ℓ alg (Z n ω)
            (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ Z k.1 ω)) ∂μ|
      ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (C * (τ : ℝ) / ((n - τ + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
    _ = C * (τ : ℝ) / ((n - τ + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hnpos.ne', one_mul]

private lemma hasBoundedDiff_testError {X : Type*} [MeasurableSpace X]
    {ℓ : (X → ℝ) → X × BinaryLabel → ℝ}
    {alg : FiniteMeasure (X × BinaryLabel) → X → ℝ}
    (hℓ01 : ∀ g w, 0 ≤ ℓ g w ∧ ℓ g w ≤ 1)
    {C : ℝ} (hstab : IsUniformlyStableAlg ℓ alg C)
    {n τ : ℕ} (hn3 : 3 ≤ n) (h2τ : 2 * τ ≤ n) :
    HasBoundedDifferences (lwoEstimator n τ (testErrorFunctional ℓ alg))
      (fun _ ↦ (4 * C + 1) / n) := by
  classical
  have hnpos : (0 : ℝ) < n := by positivity
  have h2_le_nt : 2 ≤ n - τ := by omega
  rw [hasBoundedDifferences_iff]
  intro k z z' hzz'
  have hz' : z' = Function.update z k (z' k) := funext fun j ↦ by
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj, hzz' j hj]
  rw [hz', abs_sub_comm]
  let a := z' k
  let za := Function.update z k a
  rw [lwoEstimator_def, lwoEstimator_def, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hnpos.le)]
  have hdiff_j : ∀ j ∈ Finset.univ.erase k,
      |lwoLocalEstimator n τ (testErrorFunctional ℓ alg) j za -
          lwoLocalEstimator n τ (testErrorFunctional ℓ alg) j z| ≤
        2 * C / ((n - τ : ℕ) : ℝ) := by
    intro j hj
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    have hj_val : za j = z j := Function.update_of_ne hjk a z
    by_cases hkr : k ∈ retainedSet n τ j
    · let S := retainedSet n τ j
      have hS2 : 2 ≤ S.card := by
        have := card_retainedSet_ge (n := n) (τ := τ) j
        dsimp only [S]
        omega
      have hmid : (fun m : (S.erase k) ↦ za m.1) = (fun m : (S.erase k) ↦ z m.1) :=
        funext fun m ↦ Function.update_of_ne (Finset.ne_of_mem_erase m.2) a z
      have h1 : |ℓ (alg (empiricalCountingMeasure (fun m : S ↦ za m.1))) (za j) -
          ℓ (alg (empiricalCountingMeasure (fun m : (S.erase k) ↦ za m.1))) (za j)| ≤
          C / (S.card : ℝ) := uniformStable_erase_one hstab za (za j) hS2 hkr
      have h2 : |ℓ (alg (empiricalCountingMeasure (fun m : S ↦ z m.1))) (z j) -
          ℓ (alg (empiricalCountingMeasure (fun m : (S.erase k) ↦ z m.1))) (z j)| ≤
          C / (S.card : ℝ) := uniformStable_erase_one hstab z (z j) hS2 hkr
      have htri : |lwoLocalEstimator n τ (testErrorFunctional ℓ alg) j za -
          lwoLocalEstimator n τ (testErrorFunctional ℓ alg) j z| ≤
          2 * C / (S.card : ℝ) := by
        rw [lwoLocalEstimator_def, lwoLocalEstimator_def, testErrorFunctional_def,
          testErrorFunctional_def]
        calc |ℓ (alg (empiricalCountingMeasure (fun m : S ↦ za m.1))) (za j) -
              ℓ (alg (empiricalCountingMeasure (fun m : S ↦ z m.1))) (z j)|
            ≤ |ℓ (alg (empiricalCountingMeasure (fun m : S ↦ za m.1))) (za j) -
                ℓ (alg (empiricalCountingMeasure (fun m : (S.erase k) ↦ za m.1))) (za j)| +
              |ℓ (alg (empiricalCountingMeasure (fun m : (S.erase k) ↦ za m.1))) (za j) -
                ℓ (alg (empiricalCountingMeasure (fun m : S ↦ z m.1))) (z j)| :=
              abs_sub_le _ _ _
          _ = |ℓ (alg (empiricalCountingMeasure (fun m : S ↦ za m.1))) (za j) -
                ℓ (alg (empiricalCountingMeasure (fun m : (S.erase k) ↦ za m.1))) (za j)| +
              |ℓ (alg (empiricalCountingMeasure (fun m : S ↦ z m.1))) (z j) -
                ℓ (alg (empiricalCountingMeasure (fun m : (S.erase k) ↦ z m.1))) (z j)| := by
              congr 1
              rw [hj_val, hmid, abs_sub_comm]
          _ ≤ C / (S.card : ℝ) + C / (S.card : ℝ) := add_le_add h1 h2
          _ = 2 * C / (S.card : ℝ) := by ring
      refine htri.trans ?_
      exact div_le_div_of_nonneg_left (mul_nonneg zero_le_two hstab.nonneg)
        (by positivity) (by exact_mod_cast (card_retainedSet_ge (n := n) (τ := τ) j))
    · have hret_eq : (fun m : retainedSet n τ j ↦ za m.1) =
          (fun m : retainedSet n τ j ↦ z m.1) := funext fun m ↦ by
        have hne : m.1 ≠ k := fun hmk ↦ hkr (hmk ▸ m.2)
        exact Function.update_of_ne hne a z
      have heq : lwoLocalEstimator n τ (testErrorFunctional ℓ alg) j za =
          lwoLocalEstimator n τ (testErrorFunctional ℓ alg) j z := by
        rw [lwoLocalEstimator_def, lwoLocalEstimator_def, testErrorFunctional_def,
          testErrorFunctional_def, hj_val, hret_eq]
      rw [heq, sub_self, abs_zero]
      exact div_nonneg (mul_nonneg zero_le_two hstab.nonneg) (Nat.cast_nonneg _)
  have hdiff_k : |lwoLocalEstimator n τ (testErrorFunctional ℓ alg) k za -
      lwoLocalEstimator n τ (testErrorFunctional ℓ alg) k z| ≤ 1 := by
    rw [lwoLocalEstimator_def, lwoLocalEstimator_def, testErrorFunctional_def,
      testErrorFunctional_def]
    have ha := hℓ01 (alg (empiricalCountingMeasure (fun m : retainedSet n τ k ↦ za m.1))) (za k)
    have hb := hℓ01 (alg (empiricalCountingMeasure (fun m : retainedSet n τ k ↦ z m.1))) (z k)
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hsum_le : |∑ j : Fin n, (lwoLocalEstimator n τ (testErrorFunctional ℓ alg) j za -
      lwoLocalEstimator n τ (testErrorFunctional ℓ alg) j z)| ≤ 4 * C + 1 := by
    calc |∑ j : Fin n, (lwoLocalEstimator n τ (testErrorFunctional ℓ alg) j za -
            lwoLocalEstimator n τ (testErrorFunctional ℓ alg) j z)|
        ≤ ∑ j : Fin n, |lwoLocalEstimator n τ (testErrorFunctional ℓ alg) j za -
            lwoLocalEstimator n τ (testErrorFunctional ℓ alg) j z| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = |lwoLocalEstimator n τ (testErrorFunctional ℓ alg) k za -
            lwoLocalEstimator n τ (testErrorFunctional ℓ alg) k z| +
            ∑ j ∈ Finset.univ.erase k,
              |lwoLocalEstimator n τ (testErrorFunctional ℓ alg) j za -
                lwoLocalEstimator n τ (testErrorFunctional ℓ alg) j z| := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      _ ≤ 1 + ∑ _j ∈ Finset.univ.erase k, (2 * C / ((n - τ : ℕ) : ℝ)) :=
          add_le_add hdiff_k (Finset.sum_le_sum hdiff_j)
      _ = 1 + ((n - 1 : ℕ) : ℝ) * (2 * C / ((n - τ : ℕ) : ℝ)) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 1 + (2 * ((n - τ : ℕ) : ℝ)) * (2 * C / ((n - τ : ℕ) : ℝ)) := by
          have hnt_le : n - 1 ≤ 2 * (n - τ) := by omega
          have hfrac_nn : 0 ≤ 2 * C / ((n - τ : ℕ) : ℝ) :=
            div_nonneg (mul_nonneg zero_le_two hstab.nonneg) (Nat.cast_nonneg (n - τ))
          exact add_le_add (le_refl 1) (mul_le_mul_of_nonneg_right (by exact_mod_cast hnt_le)
            hfrac_nn)
      _ = 4 * C + 1 := by
          have hnt_pos : ((n - τ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - τ ≠ 0)
          field_simp [hnt_pos]; ring
  calc (n : ℝ)⁻¹ * |∑ j : Fin n, (lwoLocalEstimator n τ (testErrorFunctional ℓ alg) j za -
        lwoLocalEstimator n τ (testErrorFunctional ℓ alg) j z)|
      ≤ (n : ℝ)⁻¹ * (4 * C + 1) := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hnpos.le)
    _ = (4 * C + 1) / n := by ring

/-- Corollary 4 (`corollary:test_error`): MSE upper bound for the leave-a-window-out
classification test error estimator `testErrorEstimator` for every `1 ≤ τ` with `2 * τ ≤ n`. -/
theorem corollary_test_error
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → X × BinaryLabel} (hstat : IsStationaryProcess Z μ)
    {n τ : ℕ} (hZ : ∀ k ≤ n, Measurable (Z k))
    (hτ1 : 1 ≤ τ) (h2τ : 2 * τ ≤ n)
    {γ : ℝ} {s : ℕ} (hmart : IsMartonizableProcess μ Z n γ s)
    {ℓ : (X → ℝ) → X × BinaryLabel → ℝ}
    {alg : FiniteMeasure (X × BinaryLabel) → X → ℝ}
    (hf_meas : ∀ m : ℕ, Measurable (fun p : (X × BinaryLabel) × (Fin m → X × BinaryLabel) ↦
      ℓ (alg (empiricalCountingMeasure p.2)) p.1))
    (hℓ01 : ∀ g w, 0 ≤ ℓ g w ∧ ℓ g w ≤ 1)
    {C : ℝ} (hstab : IsUniformlyStableAlg ℓ alg C) :
    estimatorMSE μ (fun ω ↦ testErrorEstimator n τ ℓ alg (trajPrefix Z n ω))
        (testErrorProb μ Z n ℓ alg) ≤
      64 * (betaMixingCoeff μ Z n τ + (τ : ℝ) / n) ^ 2 +
        4 * (C * (τ : ℝ) / ((n - τ + 1 : ℕ) : ℝ)) ^ 2 +
        2 * (4 * C + 1) ^ 2 * γ ^ 2 * (s : ℝ) / n := by
  have hn2 : 2 ≤ n := by omega
  have hf_meas' : ∀ m : ℕ, Measurable (fun p : (X × BinaryLabel) × (Fin m → X × BinaryLabel) ↦
      testErrorFunctional ℓ alg p.1 (empiricalCountingMeasure p.2)) := fun m ↦ by
    have heq : (fun p : (X × BinaryLabel) × (Fin m → X × BinaryLabel) ↦
        testErrorFunctional ℓ alg p.1 (empiricalCountingMeasure p.2)) =
        fun p : (X × BinaryLabel) × (Fin m → X × BinaryLabel) ↦
          ℓ (alg (empiricalCountingMeasure p.2)) p.1 :=
      funext fun p ↦ testErrorFunctional_def ℓ alg _ _
    rw [heq]; exact hf_meas m
  rcases eq_or_lt_of_le hn2 with rfl | hn_gt2
  · have hτeq : τ = 1 := by omega
    subst hτeq
    have hlwo_meas : Measurable (lwoEstimator 2 1 (testErrorFunctional ℓ alg)) :=
      measurable_lwoEstimator hf_meas' 2 1
    have hEst_meas : Measurable (fun ω ↦
        testErrorEstimator 2 1 ℓ alg (trajPrefix Z 2 ω)) := by
      simp_rw [testErrorEstimator_def]
      exact hlwo_meas.comp (measurable_trajPrefix hZ)
    have hEst_bd : ∀ ω, 0 ≤ testErrorEstimator 2 1 ℓ alg (trajPrefix Z 2 ω) ∧
        testErrorEstimator 2 1 ℓ alg (trajPrefix Z 2 ω) ≤ 1 := fun ω ↦ by
      rw [testErrorEstimator_def, lwoEstimator_def]
      constructor
      · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
        rw [lwoLocalEstimator_def, testErrorFunctional_def]; exact (hℓ01 _ _).1
      · calc ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2,
              lwoLocalEstimator 2 1 (testErrorFunctional ℓ alg) i (trajPrefix Z 2 ω)
            ≤ ((2 : ℕ) : ℝ)⁻¹ * ∑ _i : Fin 2, (1 : ℝ) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
              rw [lwoLocalEstimator_def, testErrorFunctional_def]; exact (hℓ01 _ _).2
          _ = 1 := by norm_num
    have hθ_bd : 0 ≤ testErrorProb μ Z 2 ℓ alg ∧ testErrorProb μ Z 2 ℓ alg ≤ 1 := by
      rw [testErrorProb_def, nextTokenEstimand_def]
      have hm : Measurable (fun ω ↦ testErrorFunctional ℓ alg (Z 2 ω)
          (empiricalCountingMeasure (trajPrefix Z 2 ω))) :=
        (hf_meas' 2).comp ((hZ 2 le_rfl).prodMk (measurable_trajPrefix hZ))
      have hint : Integrable (fun ω ↦ testErrorFunctional ℓ alg (Z 2 ω)
          (empiricalCountingMeasure (trajPrefix Z 2 ω))) μ :=
        (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            have h := hℓ01 (alg (empiricalCountingMeasure (trajPrefix Z 2 ω))) (Z 2 ω)
            rw [testErrorFunctional_def, Real.norm_eq_abs, abs_le]; exact ⟨by linarith, h.2⟩)
      exact ⟨integral_nonneg fun ω ↦ by rw [testErrorFunctional_def]; exact (hℓ01 _ _).1,
        (integral_mono hint (integrable_const 1) fun ω ↦ by
          rw [testErrorFunctional_def]; exact (hℓ01 _ _).2).trans_eq (by simp)⟩
    have hmse_le_one : estimatorMSE μ
        (fun ω ↦ testErrorEstimator 2 1 ℓ alg (trajPrefix Z 2 ω))
        (testErrorProb μ Z 2 ℓ alg) ≤ 1 := by
      rw [estimatorMSE_def]
      have hint : Integrable (fun ω ↦
          (testErrorEstimator 2 1 ℓ alg (trajPrefix Z 2 ω) -
            testErrorProb μ Z 2 ℓ alg) ^ 2) μ := by
        have hm := (hEst_meas.sub_const (testErrorProb μ Z 2 ℓ alg)).pow_const 2
        exact (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            have ha := hEst_bd ω
            rw [Real.norm_eq_abs, abs_sq]
            nlinarith [ha.1, ha.2, hθ_bd.1, hθ_bd.2])
      calc ∫ ω, (testErrorEstimator 2 1 ℓ alg (trajPrefix Z 2 ω) -
              testErrorProb μ Z 2 ℓ alg) ^ 2 ∂μ
          ≤ ∫ _ : Ω, (1 : ℝ) ∂μ := by
            refine integral_mono hint (integrable_const 1) fun ω ↦ ?_
            have ha := hEst_bd ω
            nlinarith [ha.1, ha.2, hθ_bd.1, hθ_bd.2]
        _ = 1 := by simp
    have hbeta : 0 ≤ betaMixingCoeff μ Z 2 1 := betaMixingCoeff_nonneg μ Z 2 1
    have h16 : (16 : ℝ) ≤ 64 * (betaMixingCoeff μ Z 2 1 + ((1 : ℕ) : ℝ) / (2 : ℕ)) ^ 2 := by
      nlinarith [sq_nonneg (betaMixingCoeff μ Z 2 1)]
    have hnonneg2 : 0 ≤ 4 * (C * ((1 : ℕ) : ℝ) / ((2 - 1 + 1 : ℕ) : ℝ)) ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    have hnonneg3 : 0 ≤ 2 * (4 * C + 1) ^ 2 * γ ^ 2 * (s : ℝ) / (2 : ℕ) := by positivity
    linarith
  · have hn3 : 3 ≤ n := hn_gt2
    have hτn : τ ≤ n - 1 := by omega
    have hfM : ∀ w ν, |testErrorFunctional ℓ alg w ν| ≤ 1 := fun w ν ↦ by
      rw [testErrorFunctional_def, abs_le]
      have h := hℓ01 (alg ν) w
      exact ⟨by linarith, h.2⟩
    have hmain := theorem_mse_bound_of_bound_at hstat hZ hτ1 hτn hf_meas' zero_le_one hfM
      hmart (hasDeletionStabilityAt_testError hZ hτ1 h2τ hf_meas hℓ01 hstab)
      (hasBoundedDiff_testError hℓ01 hstab hn3 h2τ)
    rw [← testErrorProb_def] at hmain
    have hest : (fun ω ↦ lwoEstimator n τ (testErrorFunctional ℓ alg) (trajPrefix Z n ω)) =
        fun ω ↦ testErrorEstimator n τ ℓ alg (trajPrefix Z n ω) := by
      ext ω; exact (testErrorEstimator_def n τ ℓ alg (trajPrefix Z n ω)).symm
    rw [hest] at hmain
    have hsplit :
        2 * (4 * (betaMixingCoeff μ Z n τ + (τ : ℝ) / n) +
              C * (τ : ℝ) / ((n - τ + 1 : ℕ) : ℝ)) ^ 2 ≤
          64 * (betaMixingCoeff μ Z n τ + (τ : ℝ) / n) ^ 2 +
            4 * (C * (τ : ℝ) / ((n - τ + 1 : ℕ) : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg
        (4 * (betaMixingCoeff μ Z n τ + (τ : ℝ) / n) - C * (τ : ℝ) / ((n - τ + 1 : ℕ) : ℝ))]
    have hrhs : 2 * (4 * 1 * (betaMixingCoeff μ Z n τ + (τ : ℝ) / n) +
          C * (τ : ℝ) / ((n - τ + 1 : ℕ) : ℝ)) ^ 2 +
        2 * γ ^ 2 * (4 * C + 1) ^ 2 * (s : ℝ) / n ≤
        64 * (betaMixingCoeff μ Z n τ + (τ : ℝ) / n) ^ 2 +
          4 * (C * (τ : ℝ) / ((n - τ + 1 : ℕ) : ℝ)) ^ 2 +
          2 * (4 * C + 1) ^ 2 * γ ^ 2 * (s : ℝ) / n := by
      have h1 : 2 * (4 * 1 * (betaMixingCoeff μ Z n τ + (τ : ℝ) / n) +
            C * (τ : ℝ) / ((n - τ + 1 : ℕ) : ℝ)) ^ 2 =
          2 * (4 * (betaMixingCoeff μ Z n τ + (τ : ℝ) / n) +
            C * (τ : ℝ) / ((n - τ + 1 : ℕ) : ℝ)) ^ 2 := by ring
      have h2 : 2 * γ ^ 2 * (4 * C + 1) ^ 2 * (s : ℝ) / n =
          2 * (4 * C + 1) ^ 2 * γ ^ 2 * (s : ℝ) / n := by ring
      linarith
    exact hmain.trans hrhs

end TestErrorCorollary

end Papers.arxiv_2609_19529
