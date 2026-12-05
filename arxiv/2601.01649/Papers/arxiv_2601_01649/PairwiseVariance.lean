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

public import Papers.arxiv_2601_01649.PairwiseAnchor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Delayed Active-Passive Variance Bounds for OSFP

This module establishes the random-permutation Hoeffding variance and four-way orthogonal
U-statistic + without-replacement client-sampling variance decomposition for Algorithm 3 (OSFP,
`main.tex:1950-1985`).

## Main results

* `Papers.arxiv_2601_01649.osfp_anchorGrad_var_le_general`: general variance bound for all
  `1 ≤ M ≤ G₀`, decomposing the variance into stochastic/permutation noise `16 σ² / (K M I)` plus
  without-replacement client-sampling variance `32 finPopFactor G₀ M (C_ψ C_h)² / K`.
* `Papers.arxiv_2601_01649.osfp_anchorGrad_var_le_fullGroup`: sharp full-group participation
  (`M = G₀`) variance bound `𝔼‖G₀(w) - ∇ F(w)‖² ≤ 16 σ² / (K M I)`.
-/

public section

namespace Papers.arxiv_2601_01649

open scoped BigOperators RealInnerProductSpace
open Cslib.Probability.PMF

/-- Fubini swap for nested finite expectations `pmfExp`. -/
private theorem pmfExp_comm {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (q : PMF β) (f : α → β → ℝ) :
    pmfExp p (fun x => pmfExp q (fun y => f x y)) =
      pmfExp q (fun y => pmfExp p (fun x => f x y)) := by
  simp only [pmfExp_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

section GenericDelayedVariance

variable {W Z : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Fintype Z]

/-- Generic Hilbert-space Hoeffding permutation + U-statistic + without-replacement sampling
variance bound for a delayed active-passive estimator over two independent OSFP epoch draws
`(ωPrev, ωCurr)`, valid for all `1 ≤ M ≤ G₀` and reducing cleanly to `4 σ² / (K M I)` when
`M = G₀`. -/
private theorem osfp_pair_var_le_gen {P : FederatedPairwiseObj W Z}
    (hK : 1 ≤ P.K) (hM1 : 1 ≤ P.M) (hMG : P.M ≤ P.G₀) {I : ℕ} (hI : 1 ≤ I) {σ B : ℝ}
    (A : Z → Z → W)
    (pAct pPas : Fin P.K → Fin P.G₀ → PMF Z)
    (selAct selPas : OsfpEpochSample P.K P.G₀ P.M I Z → Fin P.K → Fin P.G₀ → Fin I → Z)
    (selPerm : OsfpEpochSample P.K P.G₀ P.M I Z → Equiv.Perm (OsfpSlot P.K P.M I))
    (hdist : ∀ (g : (Fin P.K → SubsetCard P.G₀ P.M) → (Fin P.K → Fin P.G₀ → Fin I → Z) →
        Equiv.Perm (OsfpSlot P.K P.M I) → ℝ),
      pmfExp (P.osfpEpochDist I hMG) (fun ω => g ω.S (selAct ω) (selPerm ω)) =
        pmfExp (Cslib.Probability.PMF.pi fun _ : Fin P.K => uniformSubsetPMF P.G₀ P.M hMG) fun S =>
        pmfExp (Cslib.Probability.PMF.pi fun k : Fin P.K =>
          Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
            Cslib.Probability.PMF.pi fun _ : Fin I => pAct k m) fun z =>
        pmfExp (uniformOfFintype (Equiv.Perm (OsfpSlot P.K P.M I))) fun π => g S z π)
    (hdistPas : ∀ (g : (Fin P.K → SubsetCard P.G₀ P.M) → (Fin P.K → Fin P.G₀ → Fin I → Z) → ℝ),
      pmfExp (P.osfpEpochDist I hMG) (fun ω => g ω.S (selPas ω)) =
        pmfExp (Cslib.Probability.PMF.pi fun _ : Fin P.K => uniformSubsetPMF P.G₀ P.M hMG) fun S =>
        pmfExp (Cslib.Probability.PMF.pi fun k : Fin P.K =>
          Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
            Cslib.Probability.PMF.pi fun _ : Fin I => pPas k m) fun z => g S z)
    (hbdd : ∀ z₁ z₂, ‖A z₁ z₂‖ ≤ B)
    (hvar : ∀ k₁ m₁,
      let aAct := pmfExpVec (pAct k₁ m₁) (fun z₁ =>
        (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) •
          ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀, pmfExpVec (pPas k₂ m₂) (A z₁))
      pmfExp (pAct k₁ m₁) (fun z₁ =>
        (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) * ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀,
          pmfExp (pPas k₂ m₂) (fun z₂ => ‖A z₁ z₂ - aAct‖ ^ 2)) ≤ σ ^ 2) :
    let aGlob : W := (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) • ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀,
      pmfExpVec (pAct k₁ m₁) (fun z₁ =>
        (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) • ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀,
          pmfExpVec (pPas k₂ m₂) (A z₁))
    pmfExp (P.osfpEpochDist I hMG) (fun ωPrev =>
      pmfExp (P.osfpEpochDist I hMG) (fun ωCurr =>
        ‖(((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
          (∑ slot : OsfpSlot P.K P.M I,
            let zAct := selAct ωCurr slot.1 (subsetEnum (ωCurr.S slot.1) slot.2.1) slot.2.2
            let pslot := selPerm ωCurr slot
            let zPas := selPas ωPrev pslot.1 (subsetEnum (ωPrev.S pslot.1) pslot.2.1) pslot.2.2
            A zAct zPas) - aGlob‖ ^ 2)) ≤
      4 * σ ^ 2 / ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ)) +
      8 * finPopFactor P.G₀ P.M * B ^ 2 / (P.K : ℝ) := by
  intro aGlob
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hK
  have hMpos : (0 : ℝ) < P.M := Nat.cast_pos.mpr hM1
  have hGpos : (0 : ℝ) < P.G₀ := Nat.cast_pos.mpr (le_trans hM1 hMG)
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  set n : ℝ := (P.K : ℝ) * (P.M : ℝ) * (I : ℝ)
  have hnpos : 0 < n := by positivity
  have : Nonempty (OsfpSlot P.K P.M I) := ⟨(⟨0, hK⟩, ⟨0, hM1⟩, ⟨0, hI⟩)⟩
  let pS := Cslib.Probability.PMF.pi fun _ : Fin P.K => uniformSubsetPMF P.G₀ P.M hMG
  let pZAct := Cslib.Probability.PMF.pi fun k : Fin P.K =>
    Cslib.Probability.PMF.pi fun m : Fin P.G₀ => Cslib.Probability.PMF.pi fun _ : Fin I => pAct k m
  let pZPas := Cslib.Probability.PMF.pi fun k : Fin P.K =>
    Cslib.Probability.PMF.pi fun m : Fin P.G₀ => Cslib.Probability.PMF.pi fun _ : Fin I => pPas k m
  let pPerm := uniformOfFintype (Equiv.Perm (OsfpSlot P.K P.M I))
  let aPas : Fin P.K → Fin P.G₀ → Z → W := fun k₂ m₂ z₁ => pmfExpVec (pPas k₂ m₂) (A z₁)
  let aPasAvg : Z → W := fun z₁ =>
    (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) • ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀, aPas k₂ m₂ z₁
  let aAct : Fin P.K → Fin P.G₀ → W := fun k₁ m₁ => pmfExpVec (pAct k₁ m₁) aPasAvg
  let aGrp : Fin P.K → W := fun k₁ => ((P.G₀ : ℝ)⁻¹) • ∑ m₁ : Fin P.G₀, aAct k₁ m₁
  have hfactor : pmfExp (P.osfpEpochDist I hMG) (fun ωPrev =>
        pmfExp (P.osfpEpochDist I hMG) (fun ωCurr =>
          ‖n⁻¹ • (∑ slot : OsfpSlot P.K P.M I,
              A (selAct ωCurr slot.1 (subsetEnum (ωCurr.S slot.1) slot.2.1) slot.2.2)
                (selPas ωPrev (selPerm ωCurr slot).1
                  (subsetEnum (ωPrev.S (selPerm ωCurr slot).1) (selPerm ωCurr slot).2.1)
                  (selPerm ωCurr slot).2.2)) - aGlob‖ ^ 2)) =
      pmfExp pS (fun SPrev => pmfExp pZPas (fun zPas =>
        pmfExp pS (fun SCurr => pmfExp pZAct (fun zAct => pmfExp pPerm (fun π =>
          ‖n⁻¹ • (∑ slot : OsfpSlot P.K P.M I,
              A (zAct slot.1 (subsetEnum (SCurr slot.1) slot.2.1) slot.2.2)
                (zPas (π slot).1 (subsetEnum (SPrev (π slot).1) (π slot).2.1) (π slot).2.2)) -
            aGlob‖ ^ 2))))) := by
    have hinner : ∀ ωPrev : OsfpEpochSample P.K P.G₀ P.M I Z,
        pmfExp (P.osfpEpochDist I hMG) (fun ωCurr =>
          ‖n⁻¹ • (∑ slot : OsfpSlot P.K P.M I,
              A (selAct ωCurr slot.1 (subsetEnum (ωCurr.S slot.1) slot.2.1) slot.2.2)
                (selPas ωPrev (selPerm ωCurr slot).1
                  (subsetEnum (ωPrev.S (selPerm ωCurr slot).1) (selPerm ωCurr slot).2.1)
                  (selPerm ωCurr slot).2.2)) - aGlob‖ ^ 2) =
        pmfExp pS (fun SCurr => pmfExp pZAct (fun zAct => pmfExp pPerm (fun π =>
          ‖n⁻¹ • (∑ slot : OsfpSlot P.K P.M I,
              A (zAct slot.1 (subsetEnum (SCurr slot.1) slot.2.1) slot.2.2)
                (selPas ωPrev (π slot).1
                  (subsetEnum (ωPrev.S (π slot).1) (π slot).2.1) (π slot).2.2)) -
            aGlob‖ ^ 2))) := fun ωPrev =>
      hdist (fun SCurr zAct π =>
        ‖n⁻¹ • (∑ slot : OsfpSlot P.K P.M I,
            A (zAct slot.1 (subsetEnum (SCurr slot.1) slot.2.1) slot.2.2)
              (selPas ωPrev (π slot).1
                (subsetEnum (ωPrev.S (π slot).1) (π slot).2.1) (π slot).2.2)) - aGlob‖ ^ 2)
    simp_rw [hinner]
    exact hdistPas (fun SPrev zPas =>
      pmfExp pS (fun SCurr => pmfExp pZAct (fun zAct => pmfExp pPerm (fun π =>
        ‖n⁻¹ • (∑ slot : OsfpSlot P.K P.M I,
            A (zAct slot.1 (subsetEnum (SCurr slot.1) slot.2.1) slot.2.2)
              (zPas (π slot).1 (subsetEnum (SPrev (π slot).1) (π slot).2.1) (π slot).2.2)) -
          aGlob‖ ^ 2))))
  rw [hfactor]
  let Xbar : (Fin P.K → SubsetCard P.G₀ P.M) → (Fin P.K → Fin P.G₀ → Fin I → Z) →
      (Fin P.K → SubsetCard P.G₀ P.M) → (Fin P.K → Fin P.G₀ → Fin I → Z) → W :=
    fun SPrev zPas SCurr zAct =>
      (n ^ 2)⁻¹ • ∑ r : OsfpSlot P.K P.M I, ∑ s : OsfpSlot P.K P.M I,
        A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2)
          (zPas s.1 (subsetEnum (SPrev s.1) s.2.1) s.2.2)
  -- Step 1: Orthogonality over `π` and Hoeffding permutation variance bound.
  have hperm_split : ∀ (SPrev : Fin P.K → SubsetCard P.G₀ P.M)
      (zPas : Fin P.K → Fin P.G₀ → Fin I → Z) (SCurr : Fin P.K → SubsetCard P.G₀ P.M)
      (zAct : Fin P.K → Fin P.G₀ → Fin I → Z),
      pmfExp pPerm (fun π =>
        ‖n⁻¹ • (∑ slot : OsfpSlot P.K P.M I,
            A (zAct slot.1 (subsetEnum (SCurr slot.1) slot.2.1) slot.2.2)
              (zPas (π slot).1 (subsetEnum (SPrev (π slot).1) (π slot).2.1) (π slot).2.2)) -
          aGlob‖ ^ 2) ≤
      (2 * n⁻¹) * ((n ^ 2)⁻¹ * ∑ r : OsfpSlot P.K P.M I, ∑ s : OsfpSlot P.K P.M I,
        ‖A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2)
            (zPas s.1 (subsetEnum (SPrev s.1) s.2.1) s.2.2) -
          aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2) +
      ‖Xbar SPrev zPas SCurr zAct - aGlob‖ ^ 2 := by
    intro SPrev zPas SCurr zAct
    let a : OsfpSlot P.K P.M I → OsfpSlot P.K P.M I → W := fun r s =>
      A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2)
        (zPas s.1 (subsetEnum (SPrev s.1) s.2.1) s.2.2)
    have hmean : pmfExpVec pPerm (fun π => n⁻¹ • ∑ r : OsfpSlot P.K P.M I, a r (π r)) =
        Xbar SPrev zPas SCurr zAct := by
      simpa only [card_osfpSlot_real, n, Xbar] using pmfExpVec_uniformPerm_avg a
    have horth : pmfExp pPerm (fun π =>
          ‖n⁻¹ • (∑ r : OsfpSlot P.K P.M I, a r (π r)) - aGlob‖ ^ 2) =
        pmfExp pPerm (fun π =>
          ‖n⁻¹ • (∑ r : OsfpSlot P.K P.M I, a r (π r)) - Xbar SPrev zPas SCurr zAct‖ ^ 2) +
        ‖Xbar SPrev zPas SCurr zAct - aGlob‖ ^ 2 := by
      have hexp : ∀ π : Equiv.Perm (OsfpSlot P.K P.M I),
          ‖n⁻¹ • (∑ r : OsfpSlot P.K P.M I, a r (π r)) - aGlob‖ ^ 2 =
          ‖n⁻¹ • (∑ r : OsfpSlot P.K P.M I, a r (π r)) - Xbar SPrev zPas SCurr zAct‖ ^ 2 +
          2 * ⟪n⁻¹ • (∑ r : OsfpSlot P.K P.M I, a r (π r)) - Xbar SPrev zPas SCurr zAct,
            Xbar SPrev zPas SCurr zAct - aGlob⟫ +
          ‖Xbar SPrev zPas SCurr zAct - aGlob‖ ^ 2 := fun π => by
        have hsp : n⁻¹ • (∑ r : OsfpSlot P.K P.M I, a r (π r)) - aGlob =
            (n⁻¹ • (∑ r : OsfpSlot P.K P.M I, a r (π r)) - Xbar SPrev zPas SCurr zAct) +
            (Xbar SPrev zPas SCurr zAct - aGlob) := by abel
        rw [hsp, norm_add_sq_real]
      simp_rw [hexp, pmfExp_add, pmfExp_const_mul, pmfExp_const]
      have hcr : pmfExp pPerm (fun π =>
            ⟪n⁻¹ • (∑ r : OsfpSlot P.K P.M I, a r (π r)) - Xbar SPrev zPas SCurr zAct,
              Xbar SPrev zPas SCurr zAct - aGlob⟫) = 0 := by
        rw [← inner_pmfExpVec_left, pmfExpVec_sub, pmfExpVec_const, hmean, sub_self,
          inner_zero_left]
      rw [hcr, mul_zero, add_zero]
    rw [horth]
    have hhoeff := pmfExp_uniformPerm_var_le a
    have hgrand : ((Fintype.card (OsfpSlot P.K P.M I) : ℝ)⁻¹) •
          ∑ r : OsfpSlot P.K P.M I, ((Fintype.card (OsfpSlot P.K P.M I) : ℝ)⁻¹) •
            ∑ s : OsfpSlot P.K P.M I, a r s =
        Xbar SPrev zPas SCurr zAct := by
      simp only [card_osfpSlot_real, n, Xbar, a, ← Finset.smul_sum, smul_smul, ← sq, inv_pow]
    dsimp only at hhoeff
    rw [hgrand] at hhoeff
    have hhoeff' : pmfExp pPerm (fun π =>
          ‖n⁻¹ • (∑ r : OsfpSlot P.K P.M I, a r (π r)) - Xbar SPrev zPas SCurr zAct‖ ^ 2) ≤
        if Fintype.card (OsfpSlot P.K P.M I) ≤ 1 then 0
        else (n - 1)⁻¹ * (n ^ 2)⁻¹ * ∑ r : OsfpSlot P.K P.M I, ∑ s : OsfpSlot P.K P.M I,
          ‖a r s - n⁻¹ • ∑ s' : OsfpSlot P.K P.M I, a r s'‖ ^ 2 := by
      simpa only [card_osfpSlot_real, n] using hhoeff
    have hvar_p : pmfExp pPerm (fun π =>
          ‖n⁻¹ • (∑ r : OsfpSlot P.K P.M I, a r (π r)) - Xbar SPrev zPas SCurr zAct‖ ^ 2) ≤
        (2 * n⁻¹) * ((n ^ 2)⁻¹ * ∑ r : OsfpSlot P.K P.M I, ∑ s : OsfpSlot P.K P.M I,
          ‖a r s - aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2) := by
      refine le_trans hhoeff' ?_
      split_ifs with hn1
      · positivity
      · have hn2 : 2 ≤ Fintype.card (OsfpSlot P.K P.M I) := by omega
        have hn2R : (2 : ℝ) ≤ n := by
          have hcast : (2 : ℝ) ≤ (Fintype.card (OsfpSlot P.K P.M I) : ℝ) := Nat.cast_le.mpr hn2
          rwa [card_osfpSlot_real] at hcast
        have hnm1 : (n - 1)⁻¹ ≤ 2 * n⁻¹ := by
          have hpos1 : 0 < n - 1 := by linarith
          rw [inv_le_iff_one_le_mul₀' hpos1]
          have heq : (n - 1) * (2 * n⁻¹) = 2 - 2 * n⁻¹ := by field_simp [hnpos.ne']
          have hle1 : 2 * n⁻¹ ≤ 1 := by
            rw [mul_comm, ← div_eq_inv_mul, div_le_one hnpos]; linarith
          linarith
        have hrow : ∑ r : OsfpSlot P.K P.M I, ∑ s : OsfpSlot P.K P.M I,
              ‖a r s - n⁻¹ • ∑ s' : OsfpSlot P.K P.M I, a r s'‖ ^ 2 ≤
            ∑ r : OsfpSlot P.K P.M I, ∑ s : OsfpSlot P.K P.M I,
              ‖a r s - aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2 := by
          refine Finset.sum_le_sum fun r _ => ?_
          simpa only [card_osfpSlot_real, n] using
            sum_norm_sub_avg_sq_le (a r) (aAct r.1 (subsetEnum (SCurr r.1) r.2.1))
        calc (n - 1)⁻¹ * (n ^ 2)⁻¹ * ∑ r : OsfpSlot P.K P.M I, ∑ s : OsfpSlot P.K P.M I,
                ‖a r s - n⁻¹ • ∑ s' : OsfpSlot P.K P.M I, a r s'‖ ^ 2
            ≤ (2 * n⁻¹) * (n ^ 2)⁻¹ * ∑ r : OsfpSlot P.K P.M I, ∑ s : OsfpSlot P.K P.M I,
                ‖a r s - n⁻¹ • ∑ s' : OsfpSlot P.K P.M I, a r s'‖ ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hnm1 (by positivity))
                (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ ≤ (2 * n⁻¹) * ((n ^ 2)⁻¹ * ∑ r : OsfpSlot P.K P.M I, ∑ s : OsfpSlot P.K P.M I,
                ‖a r s - aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hrow (by positivity)) (by positivity)
    exact add_le_add hvar_p le_rfl
  have hstep1 : pmfExp pS (fun SPrev => pmfExp pZPas (fun zPas =>
        pmfExp pS (fun SCurr => pmfExp pZAct (fun zAct => pmfExp pPerm (fun π =>
          ‖n⁻¹ • (∑ slot : OsfpSlot P.K P.M I,
              A (zAct slot.1 (subsetEnum (SCurr slot.1) slot.2.1) slot.2.2)
                (zPas (π slot).1 (subsetEnum (SPrev (π slot).1) (π slot).2.1) (π slot).2.2)) -
            aGlob‖ ^ 2))))) ≤
      (2 * n⁻¹) * pmfExp pS (fun SPrev => pmfExp pZPas (fun zPas =>
        pmfExp pS (fun SCurr => pmfExp pZAct (fun zAct =>
          (n ^ 2)⁻¹ * ∑ r : OsfpSlot P.K P.M I, ∑ s : OsfpSlot P.K P.M I,
            ‖A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2)
                (zPas s.1 (subsetEnum (SPrev s.1) s.2.1) s.2.2) -
              aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2)))) +
      pmfExp pS (fun SPrev => pmfExp pZPas (fun zPas =>
        pmfExp pS (fun SCurr => pmfExp pZAct (fun zAct =>
          ‖Xbar SPrev zPas SCurr zAct - aGlob‖ ^ 2)))) := by
    have hm := pmfExp_mono pS fun SPrev => pmfExp_mono pZPas fun zPas =>
      pmfExp_mono pS fun SCurr => pmfExp_mono pZAct fun zAct =>
        hperm_split SPrev zPas SCurr zAct
    simpa only [pmfExp_add, pmfExp_const_mul] using hm
  have hpair_avg := pmfExp_pair_avg_var_le (I := I) hK hM1 hMG hI A pAct pPas aAct hvar
  have hperm_exp : (2 * n⁻¹) * pmfExp pS (fun SPrev => pmfExp pZPas (fun zPas =>
        pmfExp pS (fun SCurr => pmfExp pZAct (fun zAct =>
          (n ^ 2)⁻¹ * ∑ r : OsfpSlot P.K P.M I, ∑ s : OsfpSlot P.K P.M I,
            ‖A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2)
                (zPas s.1 (subsetEnum (SPrev s.1) s.2.1) s.2.2) -
              aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2)))) ≤ 2 * σ ^ 2 / n := by
    have hmul := mul_le_mul_of_nonneg_left hpair_avg (by positivity : (0 : ℝ) ≤ 2 * n⁻¹)
    have heq : 2 * n⁻¹ * σ ^ 2 = 2 * σ ^ 2 / n := by ring
    linarith
  -- Step 2: 4-way exact orthogonal Hoeffding decomposition of `Xbar - aGlob`.
  have hswap_outer : pmfExp pS (fun SPrev => pmfExp pZPas (fun zPas =>
        pmfExp pS (fun SCurr => pmfExp pZAct (fun zAct =>
          ‖Xbar SPrev zPas SCurr zAct - aGlob‖ ^ 2)))) =
      pmfExp pS (fun SCurr => pmfExp pZAct (fun zAct =>
        pmfExp pS (fun SPrev => pmfExp pZPas (fun zPas =>
          ‖Xbar SPrev zPas SCurr zAct - aGlob‖ ^ 2)))) := by
    simp only [pmfExp_eq_sum, Finset.mul_sum]
    have h1 : ∀ SPrev,
        ∑ zPas, ∑ SCurr, ∑ zAct,
          (pS SPrev).toReal * ((pZPas zPas).toReal *
            ((pS SCurr).toReal * ((pZAct zAct).toReal *
              ‖Xbar SPrev zPas SCurr zAct - aGlob‖ ^ 2))) =
        ∑ SCurr, ∑ zAct, ∑ zPas,
          (pS SPrev).toReal * ((pZPas zPas).toReal *
            ((pS SCurr).toReal * ((pZAct zAct).toReal *
              ‖Xbar SPrev zPas SCurr zAct - aGlob‖ ^ 2))) :=
      fun SPrev => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  let Yfun : (Fin P.K → SubsetCard P.G₀ P.M) → (Fin P.K → Fin P.G₀ → Fin I → Z) → Z → W :=
    fun SCurr zAct z₂ =>
      n⁻¹ • ∑ r : OsfpSlot P.K P.M I, A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2) z₂
  let μfun : (Fin P.K → SubsetCard P.G₀ P.M) → (Fin P.K → Fin P.G₀ → Fin I → Z) →
      Fin P.K → Fin P.G₀ → W :=
    fun SCurr zAct k₂ m₂ =>
      n⁻¹ • ∑ r : OsfpSlot P.K P.M I, aPas k₂ m₂ (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2)
  let μGrp : (Fin P.K → SubsetCard P.G₀ P.M) → (Fin P.K → Fin P.G₀ → Fin I → Z) → Fin P.K → W :=
    fun SCurr zAct k₂ => ((P.G₀ : ℝ)⁻¹) • ∑ m₂ : Fin P.G₀, μfun SCurr zAct k₂ m₂
  let T1 : (Fin P.K → SubsetCard P.G₀ P.M) → (Fin P.K → Fin P.G₀ → Fin I → Z) → W :=
    fun SCurr zAct =>
      n⁻¹ • ∑ r : OsfpSlot P.K P.M I,
        (aPasAvg (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2) -
          aAct r.1 (subsetEnum (SCurr r.1) r.2.1))
  let T2 : (Fin P.K → SubsetCard P.G₀ P.M) → W := fun SCurr =>
    ((P.K : ℝ)⁻¹) • ∑ k₁ : Fin P.K,
      (((P.M : ℝ)⁻¹) • ∑ m₁ ∈ (SCurr k₁).1, aAct k₁ m₁ - aGrp k₁)
  let T3 : (Fin P.K → SubsetCard P.G₀ P.M) → (Fin P.K → Fin P.G₀ → Fin I → Z) →
      (Fin P.K → SubsetCard P.G₀ P.M) → (Fin P.K → Fin P.G₀ → Fin I → Z) → W :=
    fun SCurr zAct SPrev zPas =>
      n⁻¹ • ∑ s : OsfpSlot P.K P.M I,
        (Yfun SCurr zAct (zPas s.1 (subsetEnum (SPrev s.1) s.2.1) s.2.2) -
          μfun SCurr zAct s.1 (subsetEnum (SPrev s.1) s.2.1))
  let T4 : (Fin P.K → SubsetCard P.G₀ P.M) → (Fin P.K → Fin P.G₀ → Fin I → Z) →
      (Fin P.K → SubsetCard P.G₀ P.M) → W :=
    fun SCurr zAct SPrev =>
      ((P.K : ℝ)⁻¹) • ∑ k₂ : Fin P.K,
        (((P.M : ℝ)⁻¹) • ∑ m₂ ∈ (SPrev k₂).1, μfun SCurr zAct k₂ m₂ - μGrp SCurr zAct k₂)
  have hXbar_split : ∀ SPrev zPas SCurr zAct,
      Xbar SPrev zPas SCurr zAct - aGlob =
        (T1 SCurr zAct + T2 SCurr) + (T3 SCurr zAct SPrev zPas + T4 SCurr zAct SPrev) := by
    intro SPrev zPas SCurr zAct
    have hYsum : n⁻¹ • ∑ s : OsfpSlot P.K P.M I,
          Yfun SCurr zAct (zPas s.1 (subsetEnum (SPrev s.1) s.2.1) s.2.2) =
        Xbar SPrev zPas SCurr zAct := by
      simp only [Yfun, Xbar, ← Finset.smul_sum, smul_smul, sq, mul_inv]
      rw [Finset.sum_comm]
    have hμsum : n⁻¹ • ∑ s : OsfpSlot P.K P.M I,
          μfun SCurr zAct s.1 (subsetEnum (SPrev s.1) s.2.1) =
        ((P.K : ℝ)⁻¹) • ∑ k₂ : Fin P.K, ((P.M : ℝ)⁻¹) • ∑ m₂ ∈ (SPrev k₂).1,
          μfun SCurr zAct k₂ m₂ := by
      rw [sum_osfpSlot_eq]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum, sum_subsetEnum_eq, smul_smul]
      congr 1; simp only [n]; field_simp [hKpos.ne', hMpos.ne', hIpos.ne']
    have hμgrp_sum : ((P.K : ℝ)⁻¹) • ∑ k₂ : Fin P.K, μGrp SCurr zAct k₂ =
        n⁻¹ • ∑ r : OsfpSlot P.K P.M I,
          aPasAvg (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2) := by
      simp only [μGrp, μfun, aPasAvg, ← Finset.smul_sum, smul_smul]
      have hsw : ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀, ∑ r : OsfpSlot P.K P.M I,
            aPas k₂ m₂ (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2) =
          ∑ r : OsfpSlot P.K P.M I, ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀,
            aPas k₂ m₂ (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2) := by
        calc ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀, ∑ r : OsfpSlot P.K P.M I, _
            = ∑ k₂ : Fin P.K, ∑ r : OsfpSlot P.K P.M I, ∑ m₂ : Fin P.G₀, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ r : OsfpSlot P.K P.M I, ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀, _ := Finset.sum_comm
      rw [hsw]
      congr 1; field_simp [hKpos.ne', hGpos.ne', hnpos.ne']
    have haAct_sum : n⁻¹ • ∑ r : OsfpSlot P.K P.M I,
          aAct r.1 (subsetEnum (SCurr r.1) r.2.1) =
        ((P.K : ℝ)⁻¹) • ∑ k₁ : Fin P.K, ((P.M : ℝ)⁻¹) • ∑ m₁ ∈ (SCurr k₁).1, aAct k₁ m₁ := by
      rw [sum_osfpSlot_eq]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum, sum_subsetEnum_eq, smul_smul]
      congr 1; simp only [n]; field_simp [hKpos.ne', hMpos.ne', hIpos.ne']
    have haGrp_sum : ((P.K : ℝ)⁻¹) • ∑ k₁ : Fin P.K, aGrp k₁ = aGlob := by
      simp only [aGrp, aGlob, aAct, aPasAvg, aPas, ← Finset.smul_sum, smul_smul, mul_inv]
    have hT34 : T3 SCurr zAct SPrev zPas + T4 SCurr zAct SPrev =
        Xbar SPrev zPas SCurr zAct -
          n⁻¹ • ∑ r : OsfpSlot P.K P.M I,
            aPasAvg (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2) := by
      simp only [T3, T4, Finset.sum_sub_distrib, smul_sub]
      rw [hYsum, hμsum, hμgrp_sum]; abel
    have hT12 : T1 SCurr zAct + T2 SCurr =
        n⁻¹ • ∑ r : OsfpSlot P.K P.M I,
            aPasAvg (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2) - aGlob := by
      simp only [T1, T2, Finset.sum_sub_distrib, smul_sub]
      rw [haAct_sum, haGrp_sum]; abel
    rw [hT12, hT34]; abel
  have hT3_mean : ∀ SCurr zAct SPrev, pmfExpVec pZPas (T3 SCurr zAct SPrev) = 0 := by
    intro SCurr zAct SPrev
    simp only [T3, pmfExpVec_smul, pmfExpVec_sum, pmfExpVec_sub, pmfExpVec_const]
    have h0 : ∀ s : OsfpSlot P.K P.M I,
        pmfExpVec pZPas (fun zPas =>
          Yfun SCurr zAct (zPas s.1 (subsetEnum (SPrev s.1) s.2.1) s.2.2)) =
        μfun SCurr zAct s.1 (subsetEnum (SPrev s.1) s.2.1) := fun s => by
      rw [pmfExpVec_triple_pi_eval pPas s.1 (subsetEnum (SPrev s.1) s.2.1) s.2.2 (Yfun SCurr zAct)]
      simp only [Yfun, μfun, aPas, pmfExpVec_smul, pmfExpVec_sum]
    simp only [h0, sub_self, Finset.sum_const_zero, smul_zero]
  have hT4_mean : ∀ SCurr zAct, pmfExpVec pS (T4 SCurr zAct) = 0 := by
    intro SCurr zAct
    change pmfExpVec pS (fun SPrev => ((P.K : ℝ)⁻¹) • ∑ k₂ : Fin P.K,
      (((P.M : ℝ)⁻¹) • ∑ m₂ ∈ (SPrev k₂).1, μfun SCurr zAct k₂ m₂ - μGrp SCurr zAct k₂)) = 0
    rw [pmfExpVec_smul, pmfExpVec_sum]
    have h0 : ∀ k₂ : Fin P.K,
        pmfExpVec pS (fun SPrev =>
          ((P.M : ℝ)⁻¹) • ∑ m₂ ∈ (SPrev k₂).1, μfun SCurr zAct k₂ m₂ - μGrp SCurr zAct k₂) = 0 :=
      fun k₂ => by
        rw [pmfExpVec_sub, pmfExpVec_const,
          pmfExpVec_pi_eval (fun _ : Fin P.K => uniformSubsetPMF P.G₀ P.M hMG) k₂
            (fun Sk => ((P.M : ℝ)⁻¹) • ∑ m₂ ∈ Sk.1, μfun SCurr zAct k₂ m₂),
          pmfExpVec_uniformSubset_avg hM1 hMG, sub_self]
    simp only [h0, Finset.sum_const_zero, smul_zero]
  have hT1_mean : ∀ SCurr, pmfExpVec pZAct (T1 SCurr) = 0 := by
    intro SCurr
    simp only [T1, pmfExpVec_smul, pmfExpVec_sum, pmfExpVec_sub, pmfExpVec_const]
    have h0 : ∀ r : OsfpSlot P.K P.M I,
        pmfExpVec pZAct (fun zAct =>
          aPasAvg (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2)) =
        aAct r.1 (subsetEnum (SCurr r.1) r.2.1) := fun r =>
      pmfExpVec_triple_pi_eval pAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2 aPasAvg
    simp only [h0, sub_self, Finset.sum_const_zero, smul_zero]
  have hpyth : pmfExp pS (fun SCurr => pmfExp pZAct (fun zAct =>
        pmfExp pS (fun SPrev => pmfExp pZPas (fun zPas =>
          ‖Xbar SPrev zPas SCurr zAct - aGlob‖ ^ 2)))) =
      pmfExp pS (fun SCurr => pmfExp pZAct (fun zAct => ‖T1 SCurr zAct‖ ^ 2)) +
      pmfExp pS (fun SCurr => ‖T2 SCurr‖ ^ 2) +
      pmfExp pS (fun SCurr => pmfExp pZAct (fun zAct =>
        pmfExp pS (fun SPrev => pmfExp pZPas (fun zPas => ‖T3 SCurr zAct SPrev zPas‖ ^ 2)))) +
      pmfExp pS (fun SCurr => pmfExp pZAct (fun zAct =>
        pmfExp pS (fun SPrev => ‖T4 SCurr zAct SPrev‖ ^ 2))) := by
    have hA : ∀ SCurr zAct SPrev,
        pmfExp pZPas (fun zPas => ‖Xbar SPrev zPas SCurr zAct - aGlob‖ ^ 2) =
          ‖(T1 SCurr zAct + T2 SCurr) + T4 SCurr zAct SPrev‖ ^ 2 +
          pmfExp pZPas (fun zPas => ‖T3 SCurr zAct SPrev zPas‖ ^ 2) := fun SCurr zAct SPrev => by
      have hexp : ∀ zPas, ‖Xbar SPrev zPas SCurr zAct - aGlob‖ ^ 2 =
          ‖(T1 SCurr zAct + T2 SCurr) + T4 SCurr zAct SPrev‖ ^ 2 +
          2 * ⟪T3 SCurr zAct SPrev zPas, (T1 SCurr zAct + T2 SCurr) + T4 SCurr zAct SPrev⟫ +
          ‖T3 SCurr zAct SPrev zPas‖ ^ 2 := fun zPas => by
        rw [hXbar_split SPrev zPas SCurr zAct]
        have hre : (T1 SCurr zAct + T2 SCurr) + (T3 SCurr zAct SPrev zPas + T4 SCurr zAct SPrev) =
            ((T1 SCurr zAct + T2 SCurr) + T4 SCurr zAct SPrev) + T3 SCurr zAct SPrev zPas := by abel
        rw [hre, norm_add_sq_real, real_inner_comm]
      simp_rw [hexp, pmfExp_add, pmfExp_const_mul, pmfExp_const]
      rw [← inner_pmfExpVec_left, hT3_mean SCurr zAct SPrev, inner_zero_left, mul_zero, add_zero]
    have hB : ∀ SCurr zAct,
        pmfExp pS (fun SPrev => ‖(T1 SCurr zAct + T2 SCurr) + T4 SCurr zAct SPrev‖ ^ 2) =
          ‖T1 SCurr zAct + T2 SCurr‖ ^ 2 +
          pmfExp pS (fun SPrev => ‖T4 SCurr zAct SPrev‖ ^ 2) := fun SCurr zAct => by
      have hexp : ∀ SPrev, ‖(T1 SCurr zAct + T2 SCurr) + T4 SCurr zAct SPrev‖ ^ 2 =
          ‖T1 SCurr zAct + T2 SCurr‖ ^ 2 +
          2 * ⟪T4 SCurr zAct SPrev, T1 SCurr zAct + T2 SCurr⟫ +
          ‖T4 SCurr zAct SPrev‖ ^ 2 := fun SPrev => by rw [norm_add_sq_real, real_inner_comm]
      simp_rw [hexp, pmfExp_add, pmfExp_const_mul, pmfExp_const]
      rw [← inner_pmfExpVec_left, hT4_mean SCurr zAct, inner_zero_left, mul_zero, add_zero]
    have hC : ∀ SCurr,
        pmfExp pZAct (fun zAct => ‖T1 SCurr zAct + T2 SCurr‖ ^ 2) =
          pmfExp pZAct (fun zAct => ‖T1 SCurr zAct‖ ^ 2) + ‖T2 SCurr‖ ^ 2 := fun SCurr => by
      have hexp : ∀ zAct, ‖T1 SCurr zAct + T2 SCurr‖ ^ 2 =
          ‖T1 SCurr zAct‖ ^ 2 + 2 * ⟪T1 SCurr zAct, T2 SCurr⟫ + ‖T2 SCurr‖ ^ 2 := fun zAct =>
        norm_add_sq_real _ _
      simp_rw [hexp, pmfExp_add, pmfExp_const_mul, pmfExp_const]
      rw [← inner_pmfExpVec_left, hT1_mean SCurr, inner_zero_left, mul_zero, add_zero]
    simp_rw [hA, pmfExp_add, hB, pmfExp_add, hC, pmfExp_add]
    ring
  -- Bound 1: `𝔼 ‖T1‖² ≤ σ² / n`.
  have hT1_bound : pmfExp pS (fun SCurr => pmfExp pZAct (fun zAct => ‖T1 SCurr zAct‖ ^ 2)) ≤
      σ ^ 2 / n := by
    have hinner : ∀ SCurr : Fin P.K → SubsetCard P.G₀ P.M,
        pmfExp pZAct (fun zAct => ‖T1 SCurr zAct‖ ^ 2) ≤ σ ^ 2 / n := fun SCurr => by
      have hrew : ∀ zAct, ‖T1 SCurr zAct‖ ^ 2 =
          (n⁻¹) ^ 2 * ‖∑ k₁ : Fin P.K, ∑ m₁ ∈ (SCurr k₁).1, ∑ t₁ : Fin I,
            (aPasAvg (zAct k₁ m₁ t₁) - aAct k₁ m₁)‖ ^ 2 := fun zAct => by
        simp only [T1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le), mul_pow]
        refine congrArg (fun v => (n⁻¹) ^ 2 * ‖v‖ ^ 2) ?_
        rw [sum_osfpSlot_eq]
        refine Finset.sum_congr rfl fun k₁ _ =>
          sum_subsetEnum_eq (SCurr k₁) (fun m₁ => ∑ t₁ : Fin I,
            (aPasAvg (zAct k₁ m₁ t₁) - aAct k₁ m₁))
      simp_rw [hrew, pmfExp_const_mul]
      rw [pmfExp_triple_indep_sum_sq pAct SCurr (fun k₁ m₁ z₁ => aPasAvg z₁ - aAct k₁ m₁)
        (fun k₁ m₁ => by rw [pmfExpVec_sub, pmfExpVec_const, sub_self])]
      have hjen : ∀ k₁ m₁, pmfExp (pAct k₁ m₁) (fun z₁ => ‖aPasAvg z₁ - aAct k₁ m₁‖ ^ 2) ≤ σ ^ 2 :=
        fun k₁ m₁ => by
          have hpt : ∀ z₁, ‖aPasAvg z₁ - aAct k₁ m₁‖ ^ 2 ≤
              (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) * ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀,
                pmfExp (pPas k₂ m₂) (fun z₂ => ‖A z₁ z₂ - aAct k₁ m₁‖ ^ 2) := fun z₁ => by
            have hkg : (0 : ℝ) < (P.K : ℝ) * (P.G₀ : ℝ) := mul_pos hKpos hGpos
            have hdiff : aPasAvg z₁ - aAct k₁ m₁ =
                (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) • ∑ p : Fin P.K × Fin P.G₀,
                  pmfExpVec (pPas p.1 p.2) (fun z₂ => A z₁ z₂ - aAct k₁ m₁) := by
              simp only [aPasAvg, aPas, pmfExpVec_sub, pmfExpVec_const, Fintype.sum_prod_type,
                Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
                Fintype.card_fin, Nat.cast_mul, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul]
              congr 1
              have hc : ((P.K : ℝ) * (P.G₀ : ℝ))⁻¹ * ((P.K : ℝ) * (P.G₀ : ℝ)) = 1 :=
                inv_mul_cancel₀ hkg.ne'
              rw [hc, one_smul]
            rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hkg.le), mul_pow]
            have hcs := norm_sum_sq_le_card_mul_sum_norm_sq
              (Finset.univ : Finset (Fin P.K × Fin P.G₀))
              (fun p => pmfExpVec (pPas p.1 p.2) (fun z₂ => A z₁ z₂ - aAct k₁ m₁))
            have hcard : ((Finset.univ : Finset (Fin P.K × Fin P.G₀)).card : ℝ) =
                (P.K : ℝ) * (P.G₀ : ℝ) := by
              simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
            rw [hcard] at hcs
            calc (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) ^ 2 *
                  ‖∑ p : Fin P.K × Fin P.G₀,
                    pmfExpVec (pPas p.1 p.2) (fun z₂ => A z₁ z₂ - aAct k₁ m₁)‖ ^ 2
                ≤ (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) ^ 2 *
                  (((P.K : ℝ) * (P.G₀ : ℝ)) * ∑ p : Fin P.K × Fin P.G₀,
                    ‖pmfExpVec (pPas p.1 p.2) (fun z₂ => A z₁ z₂ - aAct k₁ m₁)‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
              _ = (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) * ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀,
                    ‖pmfExpVec (pPas k₂ m₂) (fun z₂ => A z₁ z₂ - aAct k₁ m₁)‖ ^ 2 := by
                  rw [Fintype.sum_prod_type]; field_simp [hkg.ne']
              _ ≤ (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) * ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀,
                    pmfExp (pPas k₂ m₂) (fun z₂ => ‖A z₁ z₂ - aAct k₁ m₁‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k₂ _ =>
                    Finset.sum_le_sum fun m₂ _ => norm_pmfExpVec_sq_le _ _)
                    (inv_nonneg.mpr hkg.le)
          exact le_trans (pmfExp_mono _ hpt) (hvar k₁ m₁)
      calc (n⁻¹) ^ 2 * ∑ k₁ : Fin P.K, ∑ m₁ ∈ (SCurr k₁).1, ∑ _t₁ : Fin I,
              pmfExp (pAct k₁ m₁) (fun z₁ => ‖aPasAvg z₁ - aAct k₁ m₁‖ ^ 2)
          ≤ (n⁻¹) ^ 2 * ∑ k₁ : Fin P.K, ∑ _m₁ ∈ (SCurr k₁).1, ∑ _t₁ : Fin I, σ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k₁ _ =>
              Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun _ _ => hjen k₁ m₁) (sq_nonneg _)
        _ = σ ^ 2 / n := by
            simp_rw [Finset.sum_const, (SCurr _).2]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, n]
            field_simp [hKpos.ne', hMpos.ne', hIpos.ne']
    calc pmfExp pS (fun SCurr => pmfExp pZAct (fun zAct => ‖T1 SCurr zAct‖ ^ 2))
        ≤ pmfExp pS (fun _ => σ ^ 2 / n) := pmfExp_mono pS hinner
      _ = σ ^ 2 / n := pmfExp_const pS _
  -- Bound 2: `𝔼 ‖T2‖² ≤ 4 finPopFactor G₀ M B² / K`.
  have hT2_bound : pmfExp pS (fun SCurr => ‖T2 SCurr‖ ^ 2) ≤
      4 * finPopFactor P.G₀ P.M * B ^ 2 / (P.K : ℝ) := by
    refine pmfExp_group_subset_var_le hK hM1 hMG aAct fun k₁ m₁ => ?_
    refine norm_pmfExpVec_le_of_bdd (pAct k₁ m₁) aPasAvg fun z₁ => ?_
    have hkg : (0 : ℝ) < (P.K : ℝ) * (P.G₀ : ℝ) := mul_pos hKpos hGpos
    simp only [aPasAvg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hkg.le)]
    calc (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) * ‖∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀, aPas k₂ m₂ z₁‖
        ≤ (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) * ∑ _k₂ : Fin P.K, ∑ _m₂ : Fin P.G₀, B :=
          mul_le_mul_of_nonneg_left (le_trans (norm_sum_le _ _)
            (Finset.sum_le_sum fun k₂ _ => le_trans (norm_sum_le _ _)
              (Finset.sum_le_sum fun m₂ _ =>
                norm_pmfExpVec_le_of_bdd (pPas k₂ m₂) (A z₁) fun z₂ => hbdd z₁ z₂)))
            (inv_nonneg.mpr hkg.le)
      _ = B := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hKpos.ne', hGpos.ne']
  -- Bound 3: `𝔼 ‖T3‖² ≤ σ² / n`.
  have hT3_bound : pmfExp pS (fun SCurr => pmfExp pZAct (fun zAct =>
        pmfExp pS (fun SPrev => pmfExp pZPas (fun zPas =>
          ‖T3 SCurr zAct SPrev zPas‖ ^ 2)))) ≤ σ ^ 2 / n := by
    have hinner : ∀ (SCurr : Fin P.K → SubsetCard P.G₀ P.M) (zAct : Fin P.K → Fin P.G₀ → Fin I → Z)
        (SPrev : Fin P.K → SubsetCard P.G₀ P.M),
        pmfExp pZPas (fun zPas => ‖T3 SCurr zAct SPrev zPas‖ ^ 2) ≤
        n⁻¹ * ((n ^ 2)⁻¹ * ∑ r : OsfpSlot P.K P.M I, ∑ s : OsfpSlot P.K P.M I,
          pmfExp (pPas s.1 (subsetEnum (SPrev s.1) s.2.1)) (fun z₂ =>
            ‖A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2) z₂ -
              aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2)) := fun SCurr zAct SPrev => by
      have hrew : ∀ zPas, ‖T3 SCurr zAct SPrev zPas‖ ^ 2 =
          (n⁻¹) ^ 2 * ‖∑ k₂ : Fin P.K, ∑ m₂ ∈ (SPrev k₂).1, ∑ t₂ : Fin I,
            (Yfun SCurr zAct (zPas k₂ m₂ t₂) - μfun SCurr zAct k₂ m₂)‖ ^ 2 := fun zPas => by
        simp only [T3, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le), mul_pow]
        refine congrArg (fun v => (n⁻¹) ^ 2 * ‖v‖ ^ 2) ?_
        rw [sum_osfpSlot_eq]
        refine Finset.sum_congr rfl fun k₂ _ =>
          sum_subsetEnum_eq (SPrev k₂) (fun m₂ => ∑ t₂ : Fin I,
            (Yfun SCurr zAct (zPas k₂ m₂ t₂) - μfun SCurr zAct k₂ m₂))
      simp_rw [hrew, pmfExp_const_mul]
      rw [pmfExp_triple_indep_sum_sq pPas SPrev
        (fun k₂ m₂ z₂ => Yfun SCurr zAct z₂ - μfun SCurr zAct k₂ m₂)
        (fun k₂ m₂ => by
          rw [pmfExpVec_sub, pmfExpVec_const]
          simp only [Yfun, μfun, aPas, pmfExpVec_smul, pmfExpVec_sum, sub_self])]
      have hterm_le : ∀ (k₂ : Fin P.K) (m₂ : Fin P.G₀),
          pmfExp (pPas k₂ m₂) (fun z₂ => ‖Yfun SCurr zAct z₂ - μfun SCurr zAct k₂ m₂‖ ^ 2) ≤
          n⁻¹ * ∑ r : OsfpSlot P.K P.M I,
            pmfExp (pPas k₂ m₂) (fun z₂ =>
              ‖A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2) z₂ -
                aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2) := fun k₂ m₂ => by
        have hcs_pt : ∀ z₂,
            ‖Yfun SCurr zAct z₂ - μfun SCurr zAct k₂ m₂‖ ^ 2 ≤
            n⁻¹ * ∑ r : OsfpSlot P.K P.M I,
              ‖A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2) z₂ -
                aPas k₂ m₂ (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2)‖ ^ 2 := fun z₂ => by
          have hsub : Yfun SCurr zAct z₂ - μfun SCurr zAct k₂ m₂ =
              n⁻¹ • ∑ r : OsfpSlot P.K P.M I,
                (A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2) z₂ -
                  aPas k₂ m₂ (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2)) := by
            simp only [Yfun, μfun, Finset.sum_sub_distrib, smul_sub]
          rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le), mul_pow]
          have hcs := norm_sum_sq_le_card_mul_sum_norm_sq
            (Finset.univ : Finset (OsfpSlot P.K P.M I))
            (fun r => A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2) z₂ -
              aPas k₂ m₂ (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2))
          rw [Finset.card_univ, card_osfpSlot_real] at hcs
          calc (n⁻¹) ^ 2 * ‖∑ r : OsfpSlot P.K P.M I, _‖ ^ 2
              ≤ (n⁻¹) ^ 2 * (n * ∑ r : OsfpSlot P.K P.M I, _) :=
                mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
            _ = n⁻¹ * ∑ r : OsfpSlot P.K P.M I, _ := by field_simp [hnpos.ne']
        refine le_trans (pmfExp_mono _ hcs_pt) ?_
        rw [pmfExp_const_mul, pmfExp_sum]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (inv_nonneg.mpr hnpos.le)
        exact pmfExp_norm_sub_mean_sq_le (pPas k₂ m₂)
          (A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2))
          (aAct r.1 (subsetEnum (SCurr r.1) r.2.1))
      calc (n⁻¹) ^ 2 * ∑ k₂ : Fin P.K, ∑ m₂ ∈ (SPrev k₂).1, ∑ _t₂ : Fin I,
              pmfExp (pPas k₂ m₂) (fun z₂ => ‖Yfun SCurr zAct z₂ - μfun SCurr zAct k₂ m₂‖ ^ 2)
          ≤ (n⁻¹) ^ 2 * ∑ k₂ : Fin P.K, ∑ m₂ ∈ (SPrev k₂).1, ∑ _t₂ : Fin I,
              (n⁻¹ * ∑ r : OsfpSlot P.K P.M I, pmfExp (pPas k₂ m₂) (fun z₂ =>
                ‖A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2) z₂ -
                  aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k₂ _ =>
              Finset.sum_le_sum fun m₂ _ => Finset.sum_le_sum fun _ _ => hterm_le k₂ m₂)
              (sq_nonneg _)
        _ = n⁻¹ * ((n ^ 2)⁻¹ * ∑ r : OsfpSlot P.K P.M I, ∑ s : OsfpSlot P.K P.M I,
              pmfExp (pPas s.1 (subsetEnum (SPrev s.1) s.2.1)) (fun z₂ =>
                ‖A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2) z₂ -
                  aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2)) := by
            have hslot : ∀ r : OsfpSlot P.K P.M I,
                ∑ s : OsfpSlot P.K P.M I,
                  pmfExp (pPas s.1 (subsetEnum (SPrev s.1) s.2.1)) (fun z₂ =>
                    ‖A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2) z₂ -
                      aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2) =
                ∑ k₂ : Fin P.K, ∑ m₂ ∈ (SPrev k₂).1, ∑ _t₂ : Fin I,
                  pmfExp (pPas k₂ m₂) (fun z₂ =>
                    ‖A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2) z₂ -
                      aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2) := fun r => by
              rw [sum_osfpSlot_eq]
              refine Finset.sum_congr rfl fun k₂ _ =>
                sum_subsetEnum_eq (SPrev k₂) (fun m₂ => ∑ _t₂ : Fin I,
                  pmfExp (pPas k₂ m₂) (fun z₂ =>
                    ‖A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2) z₂ -
                      aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2))
            have hreidx : ∑ k₂ : Fin P.K, ∑ m₂ ∈ (SPrev k₂).1, ∑ _t₂ : Fin I,
                  (n⁻¹ * ∑ r : OsfpSlot P.K P.M I, pmfExp (pPas k₂ m₂) (fun z₂ =>
                    ‖A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2) z₂ -
                      aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2)) =
                n⁻¹ * ∑ r : OsfpSlot P.K P.M I, ∑ s : OsfpSlot P.K P.M I,
                  pmfExp (pPas s.1 (subsetEnum (SPrev s.1) s.2.1)) (fun z₂ =>
                    ‖A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2) z₂ -
                      aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2) := by
              simp_rw [← Finset.mul_sum]
              congr 1
              simp_rw [hslot]
              calc ∑ k₂ : Fin P.K, ∑ m₂ ∈ (SPrev k₂).1, ∑ _t₂ : Fin I,
                      ∑ r : OsfpSlot P.K P.M I, _
                  = ∑ k₂ : Fin P.K, ∑ m₂ ∈ (SPrev k₂).1, ∑ r : OsfpSlot P.K P.M I,
                      ∑ _t₂ : Fin I, _ :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ k₂ : Fin P.K, ∑ r : OsfpSlot P.K P.M I, ∑ m₂ ∈ (SPrev k₂).1,
                      ∑ _t₂ : Fin I, _ :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ r : OsfpSlot P.K P.M I, ∑ k₂ : Fin P.K, ∑ m₂ ∈ (SPrev k₂).1,
                      ∑ _t₂ : Fin I, _ :=
                    Finset.sum_comm
            rw [hreidx, inv_pow]
            ring
    refine le_trans (pmfExp_mono pS fun SCurr => pmfExp_mono pZAct fun zAct =>
      pmfExp_mono pS fun SPrev => hinner SCurr zAct SPrev) ?_
    -- Identify the RHS with `n⁻¹ * hpair_avg`.
    have heq_avg : pmfExp pS (fun SCurr => pmfExp pZAct (fun zAct =>
          pmfExp pS (fun SPrev =>
            n⁻¹ * ((n ^ 2)⁻¹ * ∑ r : OsfpSlot P.K P.M I, ∑ s : OsfpSlot P.K P.M I,
              pmfExp (pPas s.1 (subsetEnum (SPrev s.1) s.2.1)) (fun z₂ =>
                ‖A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2) z₂ -
                  aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2))))) =
        n⁻¹ * pmfExp pS (fun SPrev => pmfExp pZPas (fun zPas =>
          pmfExp pS (fun SCurr => pmfExp pZAct (fun zAct =>
            (n ^ 2)⁻¹ * ∑ r : OsfpSlot P.K P.M I, ∑ s : OsfpSlot P.K P.M I,
              ‖A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2)
                  (zPas s.1 (subsetEnum (SPrev s.1) s.2.1) s.2.2) -
                aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2)))) := by
      simp only [pmfExp_const_mul]
      congr 2
      have hswap_z : ∀ SPrev : Fin P.K → SubsetCard P.G₀ P.M,
          pmfExp pZPas (fun zPas => pmfExp pS (fun SCurr => pmfExp pZAct (fun zAct =>
            ∑ r : OsfpSlot P.K P.M I, ∑ s : OsfpSlot P.K P.M I,
              ‖A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2)
                  (zPas s.1 (subsetEnum (SPrev s.1) s.2.1) s.2.2) -
                aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2))) =
          pmfExp pS (fun SCurr => pmfExp pZAct (fun zAct =>
            ∑ r : OsfpSlot P.K P.M I, ∑ s : OsfpSlot P.K P.M I,
              pmfExp (pPas s.1 (subsetEnum (SPrev s.1) s.2.1)) (fun z₂ =>
                ‖A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2) z₂ -
                  aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2))) := fun SPrev => by
        rw [pmfExp_comm pZPas pS]
        refine congrArg (pmfExp pS) (funext fun SCurr => ?_)
        rw [pmfExp_comm pZPas pZAct]
        refine congrArg (pmfExp pZAct) (funext fun zAct => ?_)
        simp only [pmfExp_sum]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
          pmfExp_triple_pi_eval pPas s.1 (subsetEnum (SPrev s.1) s.2.1) s.2.2
            (fun z₂ => ‖A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2) z₂ -
              aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2)
      simp_rw [hswap_z]
      have hsw1 : ∀ SCurr : Fin P.K → SubsetCard P.G₀ P.M,
          pmfExp pZAct (fun zAct => pmfExp pS (fun SPrev =>
            ∑ r : OsfpSlot P.K P.M I, ∑ s : OsfpSlot P.K P.M I,
              pmfExp (pPas s.1 (subsetEnum (SPrev s.1) s.2.1)) (fun z₂ =>
                ‖A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2) z₂ -
                  aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2))) =
          pmfExp pS (fun SPrev => pmfExp pZAct (fun zAct =>
            ∑ r : OsfpSlot P.K P.M I, ∑ s : OsfpSlot P.K P.M I,
              pmfExp (pPas s.1 (subsetEnum (SPrev s.1) s.2.1)) (fun z₂ =>
                ‖A (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2) z₂ -
                  aAct r.1 (subsetEnum (SCurr r.1) r.2.1)‖ ^ 2))) :=
        fun SCurr => pmfExp_comm pZAct pS _
      simp_rw [hsw1]
      exact pmfExp_comm pS pS _
    rw [heq_avg]
    have hmul := mul_le_mul_of_nonneg_left hpair_avg (inv_nonneg.mpr hnpos.le)
    have heq : n⁻¹ * σ ^ 2 = σ ^ 2 / n := by ring
    linarith
  -- Bound 4: `𝔼 ‖T4‖² ≤ 4 finPopFactor G₀ M B² / K`.
  have hT4_bound : pmfExp pS (fun SCurr => pmfExp pZAct (fun zAct =>
        pmfExp pS (fun SPrev => ‖T4 SCurr zAct SPrev‖ ^ 2))) ≤
      4 * finPopFactor P.G₀ P.M * B ^ 2 / (P.K : ℝ) := by
    have hinner : ∀ (SCurr : Fin P.K → SubsetCard P.G₀ P.M)
        (zAct : Fin P.K → Fin P.G₀ → Fin I → Z),
        pmfExp pS (fun SPrev => ‖T4 SCurr zAct SPrev‖ ^ 2) ≤
        4 * finPopFactor P.G₀ P.M * B ^ 2 / (P.K : ℝ) := fun SCurr zAct => by
      refine pmfExp_group_subset_var_le hK hM1 hMG (μfun SCurr zAct) fun k₂ m₂ => ?_
      simp only [μfun, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le)]
      calc n⁻¹ * ‖∑ r : OsfpSlot P.K P.M I,
              aPas k₂ m₂ (zAct r.1 (subsetEnum (SCurr r.1) r.2.1) r.2.2)‖
          ≤ n⁻¹ * ∑ _r : OsfpSlot P.K P.M I, B :=
            mul_le_mul_of_nonneg_left (le_trans (norm_sum_le _ _)
              (Finset.sum_le_sum fun r _ => norm_pmfExpVec_le_of_bdd (pPas k₂ m₂) _
                fun z₂ => hbdd _ z₂)) (inv_nonneg.mpr hnpos.le)
        _ = B := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_osfpSlot_real, n]
            field_simp [hnpos.ne']
    calc pmfExp pS (fun SCurr => pmfExp pZAct (fun zAct =>
            pmfExp pS (fun SPrev => ‖T4 SCurr zAct SPrev‖ ^ 2)))
        ≤ pmfExp pS (fun _ => pmfExp pZAct (fun _ =>
            4 * finPopFactor P.G₀ P.M * B ^ 2 / (P.K : ℝ))) :=
          pmfExp_mono pS fun SCurr => pmfExp_mono pZAct fun zAct => hinner SCurr zAct
      _ = 4 * finPopFactor P.G₀ P.M * B ^ 2 / (P.K : ℝ) := by simp only [pmfExp_const]
  rw [hswap_outer, hpyth] at hstep1
  have hsum4 : 2 * σ ^ 2 / n + σ ^ 2 / n + σ ^ 2 / n = 4 * σ ^ 2 / n := by ring
  have hsum8 : 4 * finPopFactor P.G₀ P.M * B ^ 2 / (P.K : ℝ) +
      4 * finPopFactor P.G₀ P.M * B ^ 2 / (P.K : ℝ) =
      8 * finPopFactor P.G₀ P.M * B ^ 2 / (P.K : ℝ) := by ring
  linarith


end GenericDelayedVariance

section PublicAnchorVariance

variable {W Z : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [Fintype Z]

/-- General variance bound for the delayed `G₁` anchor estimator for all `1 ≤ M ≤ G₀`. -/
theorem osfp_anchorG1_var_le_general {P : FederatedPairwiseObj W Z} {Lψ Lh : NNReal}
    {Cψ Ch σ D : ℝ} (hA : PairwiseAssumptions P Lψ Lh Cψ Ch σ D) {I : ℕ} (hI : 1 ≤ I) (w : W) :
    pmfExp (P.osfpEpochDist I hA.hMG) (fun ωPrev =>
      pmfExp (P.osfpEpochDist I hA.hMG) (fun ωCurr =>
        ‖P.osfpAnchorG1 ωPrev ωCurr w - P.globalDelta1 w‖ ^ 2)) ≤
      4 * σ ^ 2 / ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ)) +
      8 * finPopFactor P.G₀ P.M * (Cψ * Ch) ^ 2 / (P.K : ℝ) := by
  have hgen := osfp_pair_var_le_gen hA.hK hA.hM1 hA.hMG hI (fun z₁ z₂ => P.G1 w z₁ w z₂)
    P.posDist P.negDist OsfpEpochSample.z₁ OsfpEpochSample.z₂ OsfpEpochSample.π₁
    (pmfExp_osfpEpochDist_G1_act hA.hMG) (pmfExp_osfpEpochDist_G1_pas hA.hMG)
    (fun z₁ z₂ => norm_G1_le hA w w z₁ z₂) (fun k₁ m₁ => by
      have hv := hA.var_G1 k₁ m₁ w
      rwa [P.delta1_eq] at hv)
  have heq : (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) • ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀,
        pmfExpVec (P.posDist k₁ m₁) (fun z₁ =>
          (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) • ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀,
            pmfExpVec (P.negDist k₂ m₂) (fun z₂ => P.G1 w z₁ w z₂)) = P.globalDelta1 w := by
    rw [P.globalDelta1_eq]; simp_rw [P.delta1_eq]
  rw [heq] at hgen
  simpa only [P.osfpAnchorG1_eq] using hgen

/-- General variance bound for the delayed `G₂` anchor estimator for all `1 ≤ M ≤ G₀`. -/
theorem osfp_anchorG2_var_le_general {P : FederatedPairwiseObj W Z} {Lψ Lh : NNReal}
    {Cψ Ch σ D : ℝ} (hA : PairwiseAssumptions P Lψ Lh Cψ Ch σ D) {I : ℕ} (hI : 1 ≤ I) (w : W) :
    pmfExp (P.osfpEpochDist I hA.hMG) (fun ωPrev =>
      pmfExp (P.osfpEpochDist I hA.hMG) (fun ωCurr =>
        ‖P.osfpAnchorG2 ωPrev ωCurr w - P.globalDelta2 w‖ ^ 2)) ≤
      4 * σ ^ 2 / ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ)) +
      8 * finPopFactor P.G₀ P.M * (Cψ * Ch) ^ 2 / (P.K : ℝ) := by
  have hgen := osfp_pair_var_le_gen hA.hK hA.hM1 hA.hMG hI (fun z₂ z₁ => P.G2 w z₁ w z₂)
    P.negDist P.posDist OsfpEpochSample.z₂ OsfpEpochSample.z₁ OsfpEpochSample.π₂
    (pmfExp_osfpEpochDist_G2_act hA.hMG) (pmfExp_osfpEpochDist_G2_pas hA.hMG)
    (fun z₂ z₁ => norm_G2_le hA w w z₁ z₂) (fun k₂ m₂ => by
      have hv := hA.var_G2 k₂ m₂ w
      rwa [P.delta2_eq] at hv)
  have heq : (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) • ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀,
        pmfExpVec (P.negDist k₂ m₂) (fun z₂ =>
          (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) • ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀,
            pmfExpVec (P.posDist k₁ m₁) (fun z₁ => P.G2 w z₁ w z₂)) = P.globalDelta2 w := by
    rw [P.globalDelta2_eq]; simp_rw [P.delta2_eq]
  rw [heq] at hgen
  simpa only [P.osfpAnchorG2_eq] using hgen

/-- General variance bound for the combined delayed anchor gradient estimator `G₀(w)` for all
`1 ≤ M ≤ G₀`, making the finite-population client-sampling variance term explicit. -/
theorem osfp_anchorGrad_var_le_general {P : FederatedPairwiseObj W Z} {Lψ Lh : NNReal}
    {Cψ Ch σ D : ℝ} (hA : PairwiseAssumptions P Lψ Lh Cψ Ch σ D) {I : ℕ} (hI : 1 ≤ I) (w : W) :
    pmfExp (P.osfpEpochDist I hA.hMG) (fun ωPrev =>
      pmfExp (P.osfpEpochDist I hA.hMG) (fun ωCurr =>
        ‖P.osfpAnchorGrad ωPrev ωCurr w - gradient P.globalObj w‖ ^ 2)) ≤
      16 * σ ^ 2 / ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ)) +
      32 * finPopFactor P.G₀ P.M * (Cψ * Ch) ^ 2 / (P.K : ℝ) := by
  have hgrad := (P.hasGradientAt_globalObj hA.hK hA.hG0 hA.ψ_diff hA.h_diff w).gradient
  rw [hgrad]
  have hpt : ∀ (ωPrev ωCurr : OsfpEpochSample P.K P.G₀ P.M I Z),
      ‖P.osfpAnchorGrad ωPrev ωCurr w - (P.globalDelta1 w + P.globalDelta2 w)‖ ^ 2 ≤
        2 * ‖P.osfpAnchorG1 ωPrev ωCurr w - P.globalDelta1 w‖ ^ 2 +
        2 * ‖P.osfpAnchorG2 ωPrev ωCurr w - P.globalDelta2 w‖ ^ 2 := fun ωPrev ωCurr => by
    have hsp : P.osfpAnchorGrad ωPrev ωCurr w - (P.globalDelta1 w + P.globalDelta2 w) =
        (P.osfpAnchorG1 ωPrev ωCurr w - P.globalDelta1 w) +
        (P.osfpAnchorG2 ωPrev ωCurr w - P.globalDelta2 w) := by
      rw [P.osfpAnchorGrad_eq]; abel
    rw [hsp]
    exact norm_add_sq_le_two_mul _ _
  have hm := pmfExp_mono (P.osfpEpochDist I hA.hMG) fun ωPrev =>
    pmfExp_mono (P.osfpEpochDist I hA.hMG) fun ωCurr => hpt ωPrev ωCurr
  simp only [pmfExp_add, pmfExp_const_mul] at hm
  have h1 := osfp_anchorG1_var_le_general hA hI w
  have h2 := osfp_anchorG2_var_le_general hA hI w
  have halg1 : 2 * (4 * σ ^ 2 / ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ)) +
        8 * finPopFactor P.G₀ P.M * (Cψ * Ch) ^ 2 / (P.K : ℝ)) +
      2 * (4 * σ ^ 2 / ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ)) +
        8 * finPopFactor P.G₀ P.M * (Cψ * Ch) ^ 2 / (P.K : ℝ)) =
      16 * σ ^ 2 / ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ)) +
      32 * finPopFactor P.G₀ P.M * (Cψ * Ch) ^ 2 / (P.K : ℝ) := by ring
  linarith

/-- Sharp full-group participation (`M = G₀`) variance bound for the combined delayed anchor
gradient estimator `𝔼‖G₀(w) - ∇ F(w)‖² ≤ 16 σ² / (K M I)` (`main.tex:1952-1967`). -/
theorem osfp_anchorGrad_var_le_fullGroup {P : FederatedPairwiseObj W Z} {Lψ Lh : NNReal}
    {Cψ Ch σ D : ℝ} (hA : PairwiseAssumptions P Lψ Lh Cψ Ch σ D) (hfull : P.M = P.G₀)
    {I : ℕ} (hI : 1 ≤ I) (w : W) :
    pmfExp (P.osfpEpochDist I hA.hMG) (fun ωPrev =>
      pmfExp (P.osfpEpochDist I hA.hMG) (fun ωCurr =>
        ‖P.osfpAnchorGrad ωPrev ωCurr w - gradient P.globalObj w‖ ^ 2)) ≤
      16 * σ ^ 2 / ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ)) := by
  have h := osfp_anchorGrad_var_le_general hA hI w
  have hzero : finPopFactor P.G₀ P.M = 0 := by rw [hfull]; exact finPopFactor_self P.G₀
  rw [hzero] at h
  simpa only [mul_zero, zero_mul, zero_div, add_zero] using h


end PublicAnchorVariance

end Papers.arxiv_2601_01649
