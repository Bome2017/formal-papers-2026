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

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Product
public import Papers.arxiv_2601_01649.MinimaxDefs
public import Papers.arxiv_2601_01649.MinimaxSplit
public import Papers.arxiv_2601_01649.ProbabilityTools
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# OSFM Anchor-Gradient Unbiasedness and Exact Variance Decomposition

This module proves exact unbiasedness and the finite-population plus stochastic mini-batch variance
decomposition for the primal and dual anchor gradients `Ḡ₀` and `Ḡ_{0,α}` over one OSFM
cycle-epoch distribution `osfmEpochDist`:

* `osfm_anchorGradV_unbiased` and `osfm_anchorGradAlpha_unbiased` (for all `1 ≤ M ≤ G₀`).
* `osfm_anchorGradV_var_le_general` and `osfm_anchorGradAlpha_var_le_general` (`1 ≤ M ≤ G₀` with
  within-group heterogeneity `D_in`, yielding `σ² / (K M I) + finPopFactor G₀ M * D_in² / K`).
* `osfm_anchorGradV_var_le_fullGroup` and `osfm_anchorGradAlpha_var_le_fullGroup` (`M = G₀`,
  yielding `σ² / (K M I)` with zero heterogeneity assumption).
-/

public section

namespace Papers.arxiv_2601_01649

open scoped BigOperators RealInnerProductSpace
open Cslib.Probability.PMF

section GenericAnchorStats

variable {V Z E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [Fintype Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] in
/-- Generic Hilbert-space unbiasedness for an epoch-averaged anchor estimator over
`osfmEpochDist`. -/
private theorem osfm_anchor_unbiased_gen {P : FederatedMinimaxObj V Z}
    (hK : 1 ≤ P.K) (hM1 : 1 ≤ P.M) (hMG : P.M ≤ P.G₀) {I : ℕ} (hI : 1 ≤ I)
    (gSample : Fin P.K → Fin P.G₀ → Z → E)
    (gClient : Fin P.K → Fin P.G₀ → E)
    (gGroup : Fin P.K → E) (gGlobal : E)
    (hcl : ∀ k m, gClient k m = pmfExpVec (P.localDist k m) (gSample k m))
    (hgrp : ∀ k, gGroup k = ((P.G₀ : ℝ)⁻¹) • ∑ m : Fin P.G₀, gClient k m)
    (hglob : gGlobal = ((P.K : ℝ)⁻¹) • ∑ k : Fin P.K, gGroup k) :
    pmfExpVec (P.osfmEpochDist I hMG) (fun ω =>
      (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
        ∑ k : Fin P.K, ∑ m ∈ (ω.1 k).1, ∑ t : Fin I, gSample k m (ω.2 k m t)) = gGlobal := by
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hK
  have hMpos : (0 : ℝ) < P.M := Nat.cast_pos.mpr hM1
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  let pS := Cslib.Probability.PMF.pi fun _ : Fin P.K => uniformSubsetPMF P.G₀ P.M hMG
  let pZ := Cslib.Probability.PMF.pi fun k : Fin P.K =>
    Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
      Cslib.Probability.PMF.pi fun _ : Fin I => P.localDist k m
  have hbind : pmfExpVec (P.osfmEpochDist I hMG) (fun ω =>
        (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
          ∑ k : Fin P.K, ∑ m ∈ (ω.1 k).1, ∑ t : Fin I, gSample k m (ω.2 k m t)) =
      pmfExpVec pS (fun S => pmfExpVec pZ (fun z =>
        (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
          ∑ k : Fin P.K, ∑ m ∈ (S k).1, ∑ t : Fin I, gSample k m (z k m t))) := by
    apply ext_inner_right ℝ
    intro w
    rw [inner_pmfExpVec_left, inner_pmfExpVec_left]
    simp_rw [inner_pmfExpVec_left]
    exact P.pmfExp_osfmEpochDist hMG _
  rw [hbind]
  have hinner : ∀ S : Fin P.K → SubsetCard P.G₀ P.M,
      pmfExpVec pZ (fun z => (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
        ∑ k : Fin P.K, ∑ m ∈ (S k).1, ∑ t : Fin I, gSample k m (z k m t)) =
      ((P.K : ℝ)⁻¹) • ∑ k : Fin P.K, ((P.M : ℝ)⁻¹) • ∑ m ∈ (S k).1, gClient k m := fun S => by
    simp only [pmfExpVec_smul, pmfExpVec_sum]
    have hterm : ∀ (k : Fin P.K) (m : Fin P.G₀) (t : Fin I),
        pmfExpVec pZ (fun z => gSample k m (z k m t)) = gClient k m := fun k m t => by
      have h1 := pmfExpVec_pi_eval (fun k : Fin P.K =>
        Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
          Cslib.Probability.PMF.pi fun _ : Fin I => P.localDist k m) k
        (fun zk => gSample k m (zk m t))
      have h2 := pmfExpVec_pi_eval (fun m : Fin P.G₀ =>
        Cslib.Probability.PMF.pi fun _ : Fin I => P.localDist k m) m
        (fun zkm => gSample k m (zkm t))
      have h3 := pmfExpVec_pi_eval (fun _ : Fin I => P.localDist k m) t (gSample k m)
      rw [h1, h2, h3, ← hcl k m]
    have hsum : ∑ k : Fin P.K, ∑ m ∈ (S k).1, ∑ t : Fin I,
          pmfExpVec pZ (fun z => gSample k m (z k m t)) =
        (I : ℝ) • ∑ k : Fin P.K, ∑ m ∈ (S k).1, gClient k m := by
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum]
    rw [hsum, smul_smul]
    simp_rw [← Finset.smul_sum, smul_smul]
    congr 1
    field_simp [hKpos.ne', hMpos.ne', hIpos.ne']
  simp_rw [hinner, pmfExpVec_smul, pmfExpVec_sum]
  have hS : ∀ k : Fin P.K,
      pmfExpVec pS (fun S => ((P.M : ℝ)⁻¹) • ∑ m ∈ (S k).1, gClient k m) = gGroup k := fun k => by
    have h1 := pmfExpVec_pi_eval (fun _ : Fin P.K => uniformSubsetPMF P.G₀ P.M hMG) k
      (fun Sk => ((P.M : ℝ)⁻¹) • ∑ m ∈ Sk.1, gClient k m)
    rw [h1, pmfExpVec_uniformSubset_avg hM1 hMG, ← hgrp k]
  simp_rw [hS, ← hglob]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] in
/-- Generic Hilbert-space variance decomposition for an epoch-averaged anchor estimator over
`osfmEpochDist` into stochastic mini-batch variance `≤ σ² / (K M I)` plus client-sampling variance
across groups. -/
private theorem osfm_anchor_var_decomp_gen {P : FederatedMinimaxObj V Z}
    (hK : 1 ≤ P.K) (hM1 : 1 ≤ P.M) (hMG : P.M ≤ P.G₀) {I : ℕ} (hI : 1 ≤ I) {σ : ℝ}
    (gSample : Fin P.K → Fin P.G₀ → Z → E)
    (gClient : Fin P.K → Fin P.G₀ → E)
    (gGroup : Fin P.K → E) (gGlobal : E)
    (hcl : ∀ k m, gClient k m = pmfExpVec (P.localDist k m) (gSample k m))
    (hgrp : ∀ k, gGroup k = ((P.G₀ : ℝ)⁻¹) • ∑ m : Fin P.G₀, gClient k m)
    (hglob : gGlobal = ((P.K : ℝ)⁻¹) • ∑ k : Fin P.K, gGroup k)
    (hvar : ∀ k m, pmfExp (P.localDist k m) (fun z => ‖gSample k m z - gClient k m‖ ^ 2) ≤ σ ^ 2) :
    pmfExp (P.osfmEpochDist I hMG) (fun ω =>
      ‖(((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
        (∑ k : Fin P.K, ∑ m ∈ (ω.1 k).1, ∑ t : Fin I, gSample k m (ω.2 k m t)) - gGlobal‖ ^ 2) ≤
      σ ^ 2 / ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ)) +
      ((P.K : ℝ)⁻¹) ^ 2 * ∑ k : Fin P.K,
        pmfExp (uniformSubsetPMF P.G₀ P.M hMG) (fun Sk =>
          ‖((P.M : ℝ)⁻¹) • ∑ m ∈ Sk.1, gClient k m - gGroup k‖ ^ 2) := by
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hK
  have hMpos : (0 : ℝ) < P.M := Nat.cast_pos.mpr hM1
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  let pS := Cslib.Probability.PMF.pi fun _ : Fin P.K => uniformSubsetPMF P.G₀ P.M hMG
  let pZ := Cslib.Probability.PMF.pi fun k : Fin P.K =>
    Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
      Cslib.Probability.PMF.pi fun _ : Fin I => P.localDist k m
  rw [P.pmfExp_osfmEpochDist hMG]
  let W : (Fin P.K → SubsetCard P.G₀ P.M) → E := fun S =>
    ((P.K : ℝ)⁻¹) • ∑ k : Fin P.K, (((P.M : ℝ)⁻¹) • ∑ m ∈ (S k).1, gClient k m - gGroup k)
  let U : (Fin P.K → SubsetCard P.G₀ P.M) → (Fin P.K → Fin P.G₀ → Fin I → Z) → E := fun S z =>
    ((P.K : ℝ)⁻¹) • ∑ k : Fin P.K, ((P.M : ℝ)⁻¹) • ∑ m ∈ (S k).1,
      ((I : ℝ)⁻¹) • ∑ t : Fin I, (gSample k m (z k m t) - gClient k m)
  have hsplit : ∀ S z,
      (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
        (∑ k : Fin P.K, ∑ m ∈ (S k).1, ∑ t : Fin I, gSample k m (z k m t)) - gGlobal =
      U S z + W S := fun S z => by
    rw [hglob]
    have hU : U S z = (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
          (∑ k : Fin P.K, ∑ m ∈ (S k).1, ∑ t : Fin I, gSample k m (z k m t)) -
        ((P.K : ℝ)⁻¹) • ∑ k : Fin P.K, ((P.M : ℝ)⁻¹) • ∑ m ∈ (S k).1, gClient k m := by
      simp only [U, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hIpos.ne', one_smul]
      simp_rw [← Finset.smul_sum, smul_smul]
      have hcoef : (P.K : ℝ)⁻¹ * ((P.M : ℝ)⁻¹ * (I : ℝ)⁻¹) =
          ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹ := by field_simp [hKpos.ne', hMpos.ne', hIpos.ne']
      rw [hcoef]
    have hW : W S = ((P.K : ℝ)⁻¹) • ∑ k : Fin P.K, ((P.M : ℝ)⁻¹) • ∑ m ∈ (S k).1, gClient k m -
        ((P.K : ℝ)⁻¹) • ∑ k : Fin P.K, gGroup k := by
      simp only [W, Finset.sum_sub_distrib, smul_sub]
    rw [hU, hW]
    abel
  have hU_mean : ∀ S, pmfExpVec pZ (U S) = 0 := fun S => by
    simp only [U, pmfExpVec_smul, pmfExpVec_sum]
    have h0 : ∀ (k : Fin P.K) (m : Fin P.G₀) (t : Fin I),
        pmfExpVec pZ (fun z => gSample k m (z k m t) - gClient k m) = 0 := fun k m t => by
      have h1 := pmfExpVec_pi_eval (fun k : Fin P.K =>
        Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
          Cslib.Probability.PMF.pi fun _ : Fin I => P.localDist k m) k
        (fun zk => gSample k m (zk m t) - gClient k m)
      have h2 := pmfExpVec_pi_eval (fun m : Fin P.G₀ =>
        Cslib.Probability.PMF.pi fun _ : Fin I => P.localDist k m) m
        (fun zkm => gSample k m (zkm t) - gClient k m)
      have h3 := pmfExpVec_pi_eval (fun _ : Fin I => P.localDist k m) t
        (fun z0 => gSample k m z0 - gClient k m)
      rw [h1, h2, h3, pmfExpVec_sub, pmfExpVec_const, ← hcl k m, sub_self]
    simp only [h0, Finset.sum_const_zero, smul_zero]
  have hU_var : ∀ S, pmfExp pZ (fun z => ‖U S z‖ ^ 2) ≤
      σ ^ 2 / ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ)) := fun S => by
    let Uk : ∀ k : Fin P.K, (Fin P.G₀ → Fin I → Z) → E := fun k zk =>
      ((P.M : ℝ)⁻¹) • ∑ m : Fin P.G₀, if m ∈ (S k).1 then
        ((I : ℝ)⁻¹) • ∑ t : Fin I, (gSample k m (zk m t) - gClient k m) else 0
    have hUeq : ∀ z, ‖U S z‖ ^ 2 = ((P.K : ℝ)⁻¹) ^ 2 * ‖∑ k : Fin P.K, Uk k (z k)‖ ^ 2 :=
      fun z => by
      have hUk : ∀ k : Fin P.K,
          ((P.M : ℝ)⁻¹) • ∑ m ∈ (S k).1, ((I : ℝ)⁻¹) • ∑ t : Fin I,
            (gSample k m (z k m t) - gClient k m) = Uk k (z k) := fun k => by
        simp only [Uk, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp only [U, hUk, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hKpos.le), mul_pow]
    simp_rw [hUeq]
    rw [pmfExp_const_mul]
    have hUk0 : ∀ k : Fin P.K,
        pmfExpVec (Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
          Cslib.Probability.PMF.pi fun _ : Fin I => P.localDist k m) (Uk k) = 0 := fun k => by
      simp only [Uk, pmfExpVec_smul, pmfExpVec_sum]
      have hterm : ∀ m : Fin P.G₀,
          pmfExpVec (Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
            Cslib.Probability.PMF.pi fun _ : Fin I => P.localDist k m)
            (fun zk => if m ∈ (S k).1 then
              ((I : ℝ)⁻¹) • ∑ t : Fin I, (gSample k m (zk m t) - gClient k m) else 0) = 0 :=
        fun m => by
          by_cases hm : m ∈ (S k).1
          · simp only [hm, ↓reduceIte, pmfExpVec_smul, pmfExpVec_sum]
            have ht : ∀ t : Fin I,
                pmfExpVec (Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
                  Cslib.Probability.PMF.pi fun _ : Fin I => P.localDist k m)
                  (fun zk => gSample k m (zk m t) - gClient k m) = 0 := fun t => by
              rw [pmfExpVec_pi_eval (fun m : Fin P.G₀ =>
                    Cslib.Probability.PMF.pi fun _ : Fin I => P.localDist k m) m
                  (fun zkm => gSample k m (zkm t) - gClient k m),
                pmfExpVec_pi_eval (fun _ : Fin I => P.localDist k m) t
                  (fun z0 => gSample k m z0 - gClient k m),
                pmfExpVec_sub, pmfExpVec_const, ← hcl k m, sub_self]
            simp_rw [ht, Finset.sum_const_zero, smul_zero]
          · simp only [hm, ↓reduceIte, pmfExpVec_const]
      simp_rw [hterm, Finset.sum_const_zero, smul_zero]
    rw [pmfExp_pi_norm_sum_sq _ Uk hUk0]
    have hUk_var : ∀ k : Fin P.K,
        pmfExp (Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
          Cslib.Probability.PMF.pi fun _ : Fin I => P.localDist k m)
          (fun zk => ‖Uk k zk‖ ^ 2) ≤ σ ^ 2 / ((P.M : ℝ) * (I : ℝ)) := fun k => by
      let Ukm : ∀ m : Fin P.G₀, (Fin I → Z) → E := fun m zkm =>
        if m ∈ (S k).1 then ((I : ℝ)⁻¹) • ∑ t : Fin I, (gSample k m (zkm t) - gClient k m) else 0
      have hUkeq : ∀ zk, ‖Uk k zk‖ ^ 2 = ((P.M : ℝ)⁻¹) ^ 2 * ‖∑ m : Fin P.G₀, Ukm m (zk m)‖ ^ 2 :=
        fun zk => by
          simp only [Uk, Ukm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hMpos.le), mul_pow]
      simp_rw [hUkeq]
      rw [pmfExp_const_mul]
      have hUkm0 : ∀ m : Fin P.G₀,
          pmfExpVec (Cslib.Probability.PMF.pi fun _ : Fin I => P.localDist k m) (Ukm m) = 0 :=
        fun m => by
          by_cases hm : m ∈ (S k).1
          · simp only [Ukm, hm, ↓reduceIte, pmfExpVec_smul, pmfExpVec_sum]
            have ht : ∀ t : Fin I,
                pmfExpVec (Cslib.Probability.PMF.pi fun _ : Fin I => P.localDist k m)
                  (fun zkm => gSample k m (zkm t) - gClient k m) = 0 := fun t => by
              rw [pmfExpVec_pi_eval (fun _ : Fin I => P.localDist k m) t
                  (fun z0 => gSample k m z0 - gClient k m),
                pmfExpVec_sub, pmfExpVec_const, ← hcl k m, sub_self]
            simp_rw [ht, Finset.sum_const_zero, smul_zero]
          · simp only [Ukm, hm, ↓reduceIte, pmfExpVec_const]
      rw [pmfExp_pi_norm_sum_sq _ Ukm hUkm0]
      have hUkm_var : ∀ m : Fin P.G₀,
          pmfExp (Cslib.Probability.PMF.pi fun _ : Fin I => P.localDist k m)
            (fun zkm => ‖Ukm m zkm‖ ^ 2) ≤ if m ∈ (S k).1 then σ ^ 2 / (I : ℝ) else 0 := fun m => by
        by_cases hm : m ∈ (S k).1
        · simp only [Ukm, hm, ↓reduceIte]
          have hzero : ∀ _t : Fin I, pmfExpVec (P.localDist k m)
              (fun z0 => gSample k m z0 - gClient k m) = 0 := fun _ => by
            rw [pmfExpVec_sub, pmfExpVec_const, ← hcl k m, sub_self]
          simpa only [Fintype.card_fin] using
            pmfExp_pi_norm_avg_sq_le (fun _ : Fin I => P.localDist k m)
              (fun _ z0 => gSample k m z0 - gClient k m) hzero (fun _ => hvar k m)
        · simp only [Ukm, hm, ↓reduceIte, norm_zero, zero_pow two_ne_zero, pmfExp_zero, le_refl]
      calc ((P.M : ℝ)⁻¹) ^ 2 * ∑ m : Fin P.G₀,
              pmfExp (Cslib.Probability.PMF.pi fun _ : Fin I => P.localDist k m)
                (fun zkm => ‖Ukm m zkm‖ ^ 2)
          ≤ ((P.M : ℝ)⁻¹) ^ 2 * ∑ m : Fin P.G₀, (if m ∈ (S k).1 then σ ^ 2 / (I : ℝ) else 0) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hUkm_var m) (sq_nonneg _)
        _ = ((P.M : ℝ)⁻¹) ^ 2 * ((P.M : ℝ) * (σ ^ 2 / (I : ℝ))) := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, (S k).2, nsmul_eq_mul]
        _ = σ ^ 2 / ((P.M : ℝ) * (I : ℝ)) := by field_simp [hMpos.ne', hIpos.ne']
    calc ((P.K : ℝ)⁻¹) ^ 2 * ∑ k : Fin P.K,
            pmfExp (Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
              Cslib.Probability.PMF.pi fun _ : Fin I => P.localDist k m)
              (fun zk => ‖Uk k zk‖ ^ 2)
        ≤ ((P.K : ℝ)⁻¹) ^ 2 * ∑ _k : Fin P.K, (σ ^ 2 / ((P.M : ℝ) * (I : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hUk_var k) (sq_nonneg _)
      _ = σ ^ 2 / ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hKpos.ne', hMpos.ne', hIpos.ne']
  have horth : ∀ S, pmfExp pZ (fun z => ‖U S z + W S‖ ^ 2) =
      pmfExp pZ (fun z => ‖U S z‖ ^ 2) + ‖W S‖ ^ 2 := fun S => by
    have hexp : ∀ z, ‖U S z + W S‖ ^ 2 = ‖U S z‖ ^ 2 + 2 * ⟪U S z, W S⟫ + ‖W S‖ ^ 2 :=
      fun z => norm_add_sq_real (U S z) (W S)
    simp_rw [hexp, pmfExp_add, pmfExp_const_mul, pmfExp_const, ← inner_pmfExpVec_left, hU_mean S,
      inner_zero_left, mul_zero, add_zero]
  change pmfExp pS (fun S => pmfExp pZ (fun z =>
    ‖(((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
      (∑ k : Fin P.K, ∑ m ∈ (S k).1, ∑ t : Fin I, gSample k m (z k m t)) - gGlobal‖ ^ 2)) ≤ _
  simp_rw [hsplit, horth]
  rw [pmfExp_add]
  have hW_var : pmfExp pS (fun S => ‖W S‖ ^ 2) =
      ((P.K : ℝ)⁻¹) ^ 2 * ∑ k : Fin P.K,
        pmfExp (uniformSubsetPMF P.G₀ P.M hMG) (fun Sk =>
          ‖((P.M : ℝ)⁻¹) • ∑ m ∈ Sk.1, gClient k m - gGroup k‖ ^ 2) := by
    let Wk : ∀ k : Fin P.K, SubsetCard P.G₀ P.M → E := fun k Sk =>
      ((P.M : ℝ)⁻¹) • ∑ m ∈ Sk.1, gClient k m - gGroup k
    have hWeq : ∀ S, ‖W S‖ ^ 2 = ((P.K : ℝ)⁻¹) ^ 2 * ‖∑ k : Fin P.K, Wk k (S k)‖ ^ 2 := fun S => by
      simp only [W, Wk, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hKpos.le), mul_pow]
    simp_rw [hWeq]
    rw [pmfExp_const_mul]
    have hWk0 : ∀ k : Fin P.K, pmfExpVec (uniformSubsetPMF P.G₀ P.M hMG) (Wk k) = 0 := fun k => by
      simp only [Wk, pmfExpVec_sub, pmfExpVec_const, pmfExpVec_uniformSubset_avg hM1 hMG, ← hgrp k,
        sub_self]
    rw [pmfExp_pi_norm_sum_sq _ Wk hWk0]
  rw [hW_var]
  have h1 : pmfExp pS (fun S => pmfExp pZ (fun z => ‖U S z‖ ^ 2)) ≤
      σ ^ 2 / ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ)) := by
    calc pmfExp pS (fun S => pmfExp pZ (fun z => ‖U S z‖ ^ 2))
        ≤ pmfExp pS (fun _ => σ ^ 2 / ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))) :=
          pmfExp_mono pS fun S => hU_var S
      _ = σ ^ 2 / ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ)) := pmfExp_const _ _
  linarith

end GenericAnchorStats

section AnchorUnbiasednessAndVariance

variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [Fintype Z]

/-- Exact unbiasedness of the primal anchor gradient `Ḡ₀` over one OSFM epoch distribution
`osfmEpochDist` (holds for every `1 ≤ M ≤ G₀`). -/
theorem osfm_anchorGradV_unbiased {P : FederatedMinimaxObj V Z} {ℓ L : NNReal} {μ₂ μ σ : ℝ}
    (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (center : V) (γ : ℝ) {I : ℕ} (hI : 1 ≤ I)
    (v₀ : V) (α₀ : ℝ) :
    pmfExpVec (P.osfmEpochDist I hA.hMG)
      (fun ω => P.osfmEpochAnchorGradV center γ ω v₀ α₀) =
      P.stageGlobalGradV center γ v₀ α₀ := by
  have h := osfm_anchor_unbiased_gen hA.hK hA.hM1 hA.hMG hI
    (fun k m z => P.stageSampleGradV center γ k m v₀ α₀ z)
    (fun k m => P.stageClientGradV center γ k m v₀ α₀)
    (fun k => P.stageGroupGradV center γ k v₀ α₀)
    (P.stageGlobalGradV center γ v₀ α₀)
    (fun k m => P.stageClientGradV_eq_pmfExpVec center γ k m v₀ α₀
      (fun z => hA.sample_diff_v k m α₀ z))
    (fun k => P.stageGroupGradV_eq_avg center γ hA.hG0 k v₀ α₀
      (fun m z => hA.sample_diff_v k m α₀ z))
    (P.stageGlobalGradV_eq_avg center γ hA.hK hA.hG0 v₀ α₀
      (fun k m z => hA.sample_diff_v k m α₀ z))
  convert h using 1
  congr 1
  ext ω
  exact P.osfmEpochAnchorGradV_eq center γ ω v₀ α₀

/-- Real-valued vector expectation agrees with scalar expectation. -/
private theorem pmfExpVec_real_eq {Ω : Type*} [Fintype Ω] (p : PMF Ω) (f : Ω → ℝ) :
    pmfExpVec p f = pmfExp p f := by
  rw [pmfExpVec_eq_sum, pmfExp_eq_sum]
  simp only [smul_eq_mul]

/-- Exact unbiasedness of the dual anchor gradient `Ḡ_{0,α}` over one OSFM epoch distribution
`osfmEpochDist` (holds for every `1 ≤ M ≤ G₀`). -/
theorem osfm_anchorGradAlpha_unbiased {P : FederatedMinimaxObj V Z} {ℓ L : NNReal} {μ₂ μ σ : ℝ}
    (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (center : V) (γ : ℝ) {I : ℕ} (hI : 1 ≤ I)
    (v₀ : V) (α₀ : ℝ) :
    pmfExp (P.osfmEpochDist I hA.hMG)
      (fun ω => P.osfmEpochAnchorGradAlpha center γ ω v₀ α₀) =
      P.stageGlobalGradAlpha center γ v₀ α₀ := by
  have h := osfm_anchor_unbiased_gen hA.hK hA.hM1 hA.hMG hI
    (fun k m z => P.stageSampleGradAlpha center γ k m v₀ α₀ z)
    (fun k m => P.stageClientGradAlpha center γ k m v₀ α₀)
    (fun k => P.stageGroupGradAlpha center γ k v₀ α₀)
    (P.stageGlobalGradAlpha center γ v₀ α₀)
    (fun k m => by
      rw [pmfExpVec_real_eq]
      exact P.stageClientGradAlpha_eq_pmfExp center γ k m v₀ α₀
        (fun z => hA.sample_diff_alpha k m v₀ z))
    (fun k => by
      rw [smul_eq_mul]
      exact P.stageGroupGradAlpha_eq_avg center γ k v₀ α₀
        (fun m z => hA.sample_diff_alpha k m v₀ z))
    (by
      rw [smul_eq_mul]
      exact P.stageGlobalGradAlpha_eq_avg center γ v₀ α₀
        (fun k m z => hA.sample_diff_alpha k m v₀ z))
  rw [← pmfExpVec_real_eq]
  convert h using 1
  congr 1
  ext ω
  rw [P.osfmEpochAnchorGradAlpha_eq, smul_eq_mul]

/-- Shared variance decomposition for `osfmEpochAnchorGradV` under `MinimaxAssumptions`. -/
private theorem osfm_anchorGradV_var_decomp {P : FederatedMinimaxObj V Z} {ℓ L : NNReal}
    {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (center : V) (γ : ℝ) {I : ℕ} (hI : 1 ≤ I)
    (v₀ : V) (α₀ : ℝ) :
    pmfExp (P.osfmEpochDist I hA.hMG)
      (fun ω => ‖(((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
        ∑ k : Fin P.K, ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
          P.stageSampleGradV center γ k m v₀ α₀ (ω.2 k m t) -
        P.stageGlobalGradV center γ v₀ α₀‖ ^ 2) ≤
      σ ^ 2 / ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ)) +
      ((P.K : ℝ)⁻¹) ^ 2 * ∑ k : Fin P.K,
        pmfExp (uniformSubsetPMF P.G₀ P.M hA.hMG) (fun Sk =>
          ‖((P.M : ℝ)⁻¹) • ∑ m ∈ Sk.1, P.stageClientGradV center γ k m v₀ α₀ -
            P.stageGroupGradV center γ k v₀ α₀‖ ^ 2) :=
  osfm_anchor_var_decomp_gen hA.hK hA.hM1 hA.hMG hI
    (fun k m z => P.stageSampleGradV center γ k m v₀ α₀ z)
    (fun k m => P.stageClientGradV center γ k m v₀ α₀)
    (fun k => P.stageGroupGradV center γ k v₀ α₀)
    (P.stageGlobalGradV center γ v₀ α₀)
    (fun k m => P.stageClientGradV_eq_pmfExpVec center γ k m v₀ α₀
      (fun z => hA.sample_diff_v k m α₀ z))
    (fun k => P.stageGroupGradV_eq_avg center γ hA.hG0 k v₀ α₀
      (fun m z => hA.sample_diff_v k m α₀ z))
    (P.stageGlobalGradV_eq_avg center γ hA.hK hA.hG0 v₀ α₀
      (fun k m z => hA.sample_diff_v k m α₀ z))
    (fun k m => by
      have heq : ∀ z, P.stageSampleGradV center γ k m v₀ α₀ z -
          P.stageClientGradV center γ k m v₀ α₀ =
          P.sampleGradV k m v₀ α₀ z - P.clientGradV k m v₀ α₀ := fun z => by
        rw [P.stageSampleGradV_eq center γ k m v₀ α₀ z (hA.sample_diff_v k m α₀ z),
          P.stageClientGradV_eq_add_prox center γ k m v₀ α₀ (fun z' => hA.sample_diff_v k m α₀ z'),
          add_sub_add_right_eq_sub]
      simp_rw [heq]
      exact hA.var_v k m v₀ α₀)

/-- General primal anchor-gradient variance bound for all `1 ≤ M ≤ G₀` with within-group
heterogeneity `D_in`: `𝔼‖Ḡ₀ - g̃₀‖² ≤ σ² / (K M I) + finPopFactor G₀ M * D_in² / K`. -/
theorem osfm_anchorGradV_var_le_general {P : FederatedMinimaxObj V Z} {ℓ L : NNReal}
    {μ₂ μ σ D_in : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ)
    (hD : IntraGroupHeterogeneity P D_in) (center : V) (γ : ℝ) {I : ℕ} (hI : 1 ≤ I)
    (v₀ : V) (α₀ : ℝ) :
    pmfExp (P.osfmEpochDist I hA.hMG)
      (fun ω => ‖P.osfmEpochAnchorGradV center γ ω v₀ α₀ - P.stageGlobalGradV center γ v₀ α₀‖ ^ 2) ≤
      σ ^ 2 / ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ)) + finPopFactor P.G₀ P.M * D_in ^ 2 / (P.K : ℝ) := by
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hA.hK
  have hGpos : (0 : ℝ) < P.G₀ := Nat.cast_pos.mpr hA.hG0
  have hdecomp := osfm_anchorGradV_var_decomp hA center γ hI v₀ α₀
  have hgrp : ∀ k : Fin P.K,
      pmfExp (uniformSubsetPMF P.G₀ P.M hA.hMG) (fun Sk =>
        ‖((P.M : ℝ)⁻¹) • ∑ m ∈ Sk.1, P.stageClientGradV center γ k m v₀ α₀ -
          P.stageGroupGradV center γ k v₀ α₀‖ ^ 2) ≤ finPopFactor P.G₀ P.M * D_in ^ 2 := fun k => by
    rw [P.stageGroupGradV_eq_avg center γ hA.hG0 k v₀ α₀ (fun m z => hA.sample_diff_v k m α₀ z)]
    refine pmfExp_uniformSubset_var_le hA.hM1 hA.hMG
      (fun m => P.stageClientGradV center γ k m v₀ α₀) fun m => ?_
    have hcl : ∀ m' : Fin P.G₀, P.stageClientGradV center γ k m' v₀ α₀ =
        P.clientGradV k m' v₀ α₀ + γ • (v₀ - center) := fun m' =>
      P.stageClientGradV_eq_add_prox center γ k m' v₀ α₀ (fun z => hA.sample_diff_v k m' α₀ z)
    have heq : P.stageClientGradV center γ k m v₀ α₀ -
          ((P.G₀ : ℝ)⁻¹) • ∑ m' : Fin P.G₀, P.stageClientGradV center γ k m' v₀ α₀ =
        P.clientGradV k m v₀ α₀ - ((P.G₀ : ℝ)⁻¹) • ∑ m' : Fin P.G₀, P.clientGradV k m' v₀ α₀ := by
      simp_rw [hcl]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, inv_mul_cancel₀ hGpos.ne', one_smul,
        add_sub_add_right_eq_sub]
    rw [heq]
    exact hD.hetero_v k m v₀ α₀
  have hsum : ((P.K : ℝ)⁻¹) ^ 2 * ∑ k : Fin P.K,
      pmfExp (uniformSubsetPMF P.G₀ P.M hA.hMG) (fun Sk =>
        ‖((P.M : ℝ)⁻¹) • ∑ m ∈ Sk.1, P.stageClientGradV center γ k m v₀ α₀ -
          P.stageGroupGradV center γ k v₀ α₀‖ ^ 2) ≤
      finPopFactor P.G₀ P.M * D_in ^ 2 / (P.K : ℝ) := by
    calc ((P.K : ℝ)⁻¹) ^ 2 * ∑ k : Fin P.K, _
        ≤ ((P.K : ℝ)⁻¹) ^ 2 * ∑ _k : Fin P.K, (finPopFactor P.G₀ P.M * D_in ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hgrp k) (sq_nonneg _)
      _ = finPopFactor P.G₀ P.M * D_in ^ 2 / (P.K : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hKpos.ne']
  have hrew : (fun ω => ‖P.osfmEpochAnchorGradV center γ ω v₀ α₀ -
        P.stageGlobalGradV center γ v₀ α₀‖ ^ 2) =
      (fun ω => ‖(((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
        (∑ k : Fin P.K, ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
          P.stageSampleGradV center γ k m v₀ α₀ (ω.2 k m t)) -
        P.stageGlobalGradV center γ v₀ α₀‖ ^ 2) := by
    ext ω; rw [P.osfmEpochAnchorGradV_eq]
  rw [hrew]
  linarith

/-- Shared variance decomposition for `osfmEpochAnchorGradAlpha` under `MinimaxAssumptions`. -/
private theorem osfm_anchorGradAlpha_var_decomp {P : FederatedMinimaxObj V Z} {ℓ L : NNReal}
    {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (center : V) (γ : ℝ) {I : ℕ} (hI : 1 ≤ I)
    (v₀ : V) (α₀ : ℝ) :
    pmfExp (P.osfmEpochDist I hA.hMG)
      (fun ω => ‖(((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
        ∑ k : Fin P.K, ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
          P.stageSampleGradAlpha center γ k m v₀ α₀ (ω.2 k m t) -
        P.stageGlobalGradAlpha center γ v₀ α₀‖ ^ 2) ≤
      σ ^ 2 / ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ)) +
      ((P.K : ℝ)⁻¹) ^ 2 * ∑ k : Fin P.K,
        pmfExp (uniformSubsetPMF P.G₀ P.M hA.hMG) (fun Sk =>
          ‖((P.M : ℝ)⁻¹) • ∑ m ∈ Sk.1, P.stageClientGradAlpha center γ k m v₀ α₀ -
            P.stageGroupGradAlpha center γ k v₀ α₀‖ ^ 2) :=
  osfm_anchor_var_decomp_gen hA.hK hA.hM1 hA.hMG hI
    (fun k m z => P.stageSampleGradAlpha center γ k m v₀ α₀ z)
    (fun k m => P.stageClientGradAlpha center γ k m v₀ α₀)
    (fun k => P.stageGroupGradAlpha center γ k v₀ α₀)
    (P.stageGlobalGradAlpha center γ v₀ α₀)
    (fun k m => by
      rw [pmfExpVec_real_eq]
      exact P.stageClientGradAlpha_eq_pmfExp center γ k m v₀ α₀
        (fun z => hA.sample_diff_alpha k m v₀ z))
    (fun k => by
      rw [smul_eq_mul]
      exact P.stageGroupGradAlpha_eq_avg center γ k v₀ α₀
        (fun m z => hA.sample_diff_alpha k m v₀ z))
    (by
      rw [smul_eq_mul]
      exact P.stageGlobalGradAlpha_eq_avg center γ v₀ α₀
        (fun k m z => hA.sample_diff_alpha k m v₀ z))
    (fun k m => by
      have heq : ∀ z, ‖P.stageSampleGradAlpha center γ k m v₀ α₀ z -
          P.stageClientGradAlpha center γ k m v₀ α₀‖ ^ 2 =
          (P.sampleGradAlpha k m v₀ α₀ z - P.clientGradAlpha k m v₀ α₀) ^ 2 := fun z => by
        rw [Real.norm_eq_abs, sq_abs,
          P.stageSampleGradAlpha_eq center γ k m v₀ α₀ z (hA.sample_diff_alpha k m v₀ z),
          P.stageClientGradAlpha_eq_client center γ k m v₀ α₀
            (fun z' => hA.sample_diff_alpha k m v₀ z')]
      simp_rw [heq]
      exact hA.var_alpha k m v₀ α₀)

/-- General dual anchor-gradient variance bound for all `1 ≤ M ≤ G₀` with within-group
heterogeneity `D_in`: `𝔼(Ḡ_{0,α} - g̃_{0,α})² ≤ σ² / (K M I) + finPopFactor G₀ M * D_in² / K`. -/
theorem osfm_anchorGradAlpha_var_le_general {P : FederatedMinimaxObj V Z} {ℓ L : NNReal}
    {μ₂ μ σ D_in : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ)
    (hD : IntraGroupHeterogeneity P D_in) (center : V) (γ : ℝ) {I : ℕ} (hI : 1 ≤ I)
    (v₀ : V) (α₀ : ℝ) :
    pmfExp (P.osfmEpochDist I hA.hMG)
      (fun ω => (P.osfmEpochAnchorGradAlpha center γ ω v₀ α₀ -
        P.stageGlobalGradAlpha center γ v₀ α₀) ^ 2) ≤
      σ ^ 2 / ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ)) + finPopFactor P.G₀ P.M * D_in ^ 2 / (P.K : ℝ) := by
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hA.hK
  have hdecomp := osfm_anchorGradAlpha_var_decomp hA center γ hI v₀ α₀
  have hgrp : ∀ k : Fin P.K,
      pmfExp (uniformSubsetPMF P.G₀ P.M hA.hMG) (fun Sk =>
        ‖((P.M : ℝ)⁻¹) • ∑ m ∈ Sk.1, P.stageClientGradAlpha center γ k m v₀ α₀ -
          P.stageGroupGradAlpha center γ k v₀ α₀‖ ^ 2) ≤
        finPopFactor P.G₀ P.M * D_in ^ 2 := fun k => by
    rw [P.stageGroupGradAlpha_eq_avg center γ k v₀ α₀ (fun m z => hA.sample_diff_alpha k m v₀ z),
      ← smul_eq_mul]
    refine pmfExp_uniformSubset_var_le hA.hM1 hA.hMG
      (fun m => P.stageClientGradAlpha center γ k m v₀ α₀) fun m => ?_
    have hcl : ∀ m' : Fin P.G₀, P.stageClientGradAlpha center γ k m' v₀ α₀ =
        P.clientGradAlpha k m' v₀ α₀ := fun m' =>
      P.stageClientGradAlpha_eq_client center γ k m' v₀ α₀
        (fun z => hA.sample_diff_alpha k m' v₀ z)
    simp_rw [hcl]
    simpa only [Real.norm_eq_abs, sq_abs, smul_eq_mul] using hD.hetero_alpha k m v₀ α₀
  have hsum : ((P.K : ℝ)⁻¹) ^ 2 * ∑ k : Fin P.K,
      pmfExp (uniformSubsetPMF P.G₀ P.M hA.hMG) (fun Sk =>
        ‖((P.M : ℝ)⁻¹) • ∑ m ∈ Sk.1, P.stageClientGradAlpha center γ k m v₀ α₀ -
          P.stageGroupGradAlpha center γ k v₀ α₀‖ ^ 2) ≤
      finPopFactor P.G₀ P.M * D_in ^ 2 / (P.K : ℝ) := by
    calc ((P.K : ℝ)⁻¹) ^ 2 * ∑ k : Fin P.K, _
        ≤ ((P.K : ℝ)⁻¹) ^ 2 * ∑ _k : Fin P.K, (finPopFactor P.G₀ P.M * D_in ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hgrp k) (sq_nonneg _)
      _ = finPopFactor P.G₀ P.M * D_in ^ 2 / (P.K : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hKpos.ne']
  have hrew : (fun ω => (P.osfmEpochAnchorGradAlpha center γ ω v₀ α₀ -
        P.stageGlobalGradAlpha center γ v₀ α₀) ^ 2) =
      (fun ω => ‖(((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
        (∑ k : Fin P.K, ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
          P.stageSampleGradAlpha center γ k m v₀ α₀ (ω.2 k m t)) -
        P.stageGlobalGradAlpha center γ v₀ α₀‖ ^ 2) := by
    ext ω; rw [P.osfmEpochAnchorGradAlpha_eq, Real.norm_eq_abs, sq_abs, smul_eq_mul]
  rw [hrew]
  linarith

/-- Full-group (`M = G₀`) primal anchor-gradient variance bound without any intra-group
heterogeneity assumption: `𝔼‖Ḡ₀ - g̃₀‖² ≤ σ² / (K M I)`. -/
theorem osfm_anchorGradV_var_le_fullGroup {P : FederatedMinimaxObj V Z} {ℓ L : NNReal}
    {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (hfull : P.M = P.G₀)
    (center : V) (γ : ℝ) {I : ℕ} (hI : 1 ≤ I) (v₀ : V) (α₀ : ℝ) :
    pmfExp (P.osfmEpochDist I hA.hMG)
      (fun ω => ‖P.osfmEpochAnchorGradV center γ ω v₀ α₀ - P.stageGlobalGradV center γ v₀ α₀‖ ^ 2) ≤
      σ ^ 2 / ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ)) := by
  have hdecomp := osfm_anchorGradV_var_decomp hA center γ hI v₀ α₀
  have h0 : ∀ k : Fin P.K,
      pmfExp (uniformSubsetPMF P.G₀ P.M hA.hMG) (fun Sk =>
        ‖((P.M : ℝ)⁻¹) • ∑ m ∈ Sk.1, P.stageClientGradV center γ k m v₀ α₀ -
          P.stageGroupGradV center γ k v₀ α₀‖ ^ 2) = 0 := fun k => by
    rw [P.stageGroupGradV_eq_avg center γ hA.hG0 k v₀ α₀ (fun m z => hA.sample_diff_v k m α₀ z)]
    have heq : ∀ Sk : SubsetCard P.G₀ P.M,
        ‖((P.M : ℝ)⁻¹) • ∑ m ∈ Sk.1, P.stageClientGradV center γ k m v₀ α₀ -
          ((P.G₀ : ℝ)⁻¹) • ∑ m : Fin P.G₀, P.stageClientGradV center γ k m v₀ α₀‖ ^ 2 = 0 :=
      fun Sk => by
        have huniv : Sk.1 = Finset.univ := Finset.eq_univ_of_card Sk.1 (by
          rw [Sk.2, Fintype.card_fin, hfull])
        rw [huniv, hfull, sub_self, norm_zero, zero_pow two_ne_zero]
    simp_rw [heq, pmfExp_zero]
  simp_rw [h0, Finset.sum_const_zero, mul_zero, add_zero] at hdecomp
  have hrew : (fun ω => ‖P.osfmEpochAnchorGradV center γ ω v₀ α₀ -
        P.stageGlobalGradV center γ v₀ α₀‖ ^ 2) =
      (fun ω => ‖(((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
        (∑ k : Fin P.K, ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
          P.stageSampleGradV center γ k m v₀ α₀ (ω.2 k m t)) -
        P.stageGlobalGradV center γ v₀ α₀‖ ^ 2) := by
    ext ω; rw [P.osfmEpochAnchorGradV_eq]
  rw [hrew]
  exact hdecomp

/-- Full-group (`M = G₀`) dual anchor-gradient variance bound without any intra-group
heterogeneity assumption: `𝔼(Ḡ_{0,α} - g̃_{0,α})² ≤ σ² / (K M I)`. -/
theorem osfm_anchorGradAlpha_var_le_fullGroup {P : FederatedMinimaxObj V Z} {ℓ L : NNReal}
    {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (hfull : P.M = P.G₀)
    (center : V) (γ : ℝ) {I : ℕ} (hI : 1 ≤ I) (v₀ : V) (α₀ : ℝ) :
    pmfExp (P.osfmEpochDist I hA.hMG)
      (fun ω => (P.osfmEpochAnchorGradAlpha center γ ω v₀ α₀ -
        P.stageGlobalGradAlpha center γ v₀ α₀) ^ 2) ≤
      σ ^ 2 / ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ)) := by
  have hdecomp := osfm_anchorGradAlpha_var_decomp hA center γ hI v₀ α₀
  have h0 : ∀ k : Fin P.K,
      pmfExp (uniformSubsetPMF P.G₀ P.M hA.hMG) (fun Sk =>
        ‖((P.M : ℝ)⁻¹) • ∑ m ∈ Sk.1, P.stageClientGradAlpha center γ k m v₀ α₀ -
          P.stageGroupGradAlpha center γ k v₀ α₀‖ ^ 2) = 0 := fun k => by
    rw [P.stageGroupGradAlpha_eq_avg center γ k v₀ α₀ (fun m z => hA.sample_diff_alpha k m v₀ z)]
    have heq : ∀ Sk : SubsetCard P.G₀ P.M,
        ‖((P.M : ℝ)⁻¹) • ∑ m ∈ Sk.1, P.stageClientGradAlpha center γ k m v₀ α₀ -
          ((P.G₀ : ℝ)⁻¹) * ∑ m : Fin P.G₀, P.stageClientGradAlpha center γ k m v₀ α₀‖ ^ 2 = 0 :=
      fun Sk => by
        have huniv : Sk.1 = Finset.univ := Finset.eq_univ_of_card Sk.1 (by
          rw [Sk.2, Fintype.card_fin, hfull])
        rw [huniv, hfull, smul_eq_mul, sub_self, norm_zero, zero_pow two_ne_zero]
    simp_rw [heq, pmfExp_zero]
  simp_rw [h0, Finset.sum_const_zero, mul_zero, add_zero] at hdecomp
  have hrew : (fun ω => (P.osfmEpochAnchorGradAlpha center γ ω v₀ α₀ -
        P.stageGlobalGradAlpha center γ v₀ α₀) ^ 2) =
      (fun ω => ‖(((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
        (∑ k : Fin P.K, ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
          P.stageSampleGradAlpha center γ k m v₀ α₀ (ω.2 k m t)) -
        P.stageGlobalGradAlpha center γ v₀ α₀‖ ^ 2) := by
    ext ω; rw [P.osfmEpochAnchorGradAlpha_eq, Real.norm_eq_abs, sq_abs, smul_eq_mul]
  rw [hrew]
  exact hdecomp

end AnchorUnbiasednessAndVariance

end Papers.arxiv_2601_01649
