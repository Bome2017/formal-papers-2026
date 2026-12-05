module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaikumar Radhakrishnan, Chaitanya Reddy, and
   Rakesh Venkat, "Optimal Two－Round Communication Lower Bound for Graph Connectivity via Pointer
   Chasing", lipics-itcs-2026-110, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.110. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.lipics_itcs_2026_110.PointerChasingStageOne
public import Papers.lipics_itcs_2026_110.Problems

import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Shearer
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_itcs_2026_110.InfoTheory
import Papers.lipics_itcs_2026_110.RoundReduction

/-!
# Three-Round Lower Bound for Full Pointer Chasing `PC(n, 5)` (Section 4 & Appendix D)

This module proves **Claim 12** and **Theorem 2 / Theorem 9**: for every constant `δ ∈ [0, 1 / 2)`,
`C_δ^{B, 3}(PC(n, 5)) = Ω(n log n)`.
-/

public section

namespace Papers.lipics_itcs_2026_110

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

section PC5LowerBound

/-- Simplifies `pcFun n 5 v₀ fA fB` to the explicit 5-step pointer composition. -/
lemma pcFun_five_eq {n : ℕ} (v₀ : Fin n)
    (fA : Fin 3 → Equiv.Perm (Fin n)) (fB : Fin 2 → Equiv.Perm (Fin n)) :
    pcFun n 5 v₀ fA fB = fA 2 (fB 1 (fA 1 (fB 0 (fA 0 v₀)))) := by
  simp [pcFun_eq_chaseStep, chaseStep_succ]

/-- **Claim 12** (`Error after Round 2` in `PC(n, 5)`): inside any subrectangle `(m₁, fA₀, σ)`
where `σ` achieves `≥ 1/(20n)` probability on a set `𝒜₄` of size `≥ n / 6`, Bob errors with
probability at least `1 / 400` after receiving Alice's message `m₂` of bitlength
`≤ (1/4096) n log₂ n`. -/
theorem claim12_round2_error {n M₂ : ℕ} (hn : 2 ≤ n) (hlog : 8192 ≤ Real.logb 2 n) (hM₂ : 0 < M₂)
    (P : PMF (Fin 2 → Equiv.Perm (Fin n))) (v₀ : Fin n)
    (fA₀ σ : Equiv.Perm (Fin n)) (𝒜₄ : Finset (Fin n)) (h𝒜₄ : (n : ℝ) / 6 ≤ (𝒜₄.card : ℝ))
    (hnext : ∀ b ∈ 𝒜₄, 1 / (20 * (n : ℝ)) ≤ nextTwoProb (by omega : 2 ≤ 2) P (fA₀ v₀) σ b)
    (m₂ : (Fin 3 → Equiv.Perm (Fin n)) → Fin M₂)
    (hbits : Real.logb 2 M₂ ≤ (1 / 4096 : ℝ) * (n : ℝ) * Real.logb 2 n)
    (out : (Fin 2 → Equiv.Perm (Fin n)) → Fin M₂ → Fin n) :
    let U₂ := PMF.uniformOfFintype (Equiv.Perm (Fin n))
    (1 / 400 : ℝ) ≤ ∑ fA₂ : Equiv.Perm (Fin n), (U₂ fA₂).toReal *
      ∑ fB : Fin 2 → Equiv.Perm (Fin n), (P fB).toReal *
        if out fB (m₂ (Fin.cons fA₀ (Fin.cons σ (fun _ => fA₂)))) ≠
            fA₂ (fB 1 (σ (fB 0 (fA₀ v₀)))) then (1 : ℝ) else 0 := by
  classical
  dsimp only
  have : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
  have : Nonempty (Fin n) := ⟨v₀⟩
  let εA : ℝ := 1 / 4096
  let U₂ := PMF.uniformOfFintype (Equiv.Perm (Fin n))
  let msg₂ : Equiv.Perm (Fin n) → Fin M₂ :=
    fun fA₂ => m₂ (Fin.cons fA₀ (Fin.cons σ (fun _ => fA₂)))
  let joint := U₂.map fun fA₂ => (msg₂ fA₂, fA₂)
  have hlog_pos : 0 < Real.logb 2 n := by linarith
  have hcond_ge : (1 - 2 * εA) * (n : ℝ) * Real.logb 2 n ≤ conditionalEntropy joint := by
    have hobs := conditionalEntropy_add_obs_ge U₂ (fun _ => ()) msg₂ id
    rw [conditionalEntropy_unit_obs, conditionalEntropy_unit_pair_obs] at hobs
    have hU_ent := entropy_uniform_perm_ge_sub n (by omega)
    rw [PMF.map_id] at hobs
    have h2n : 2 * (n : ℝ) ≤ εA * (n : ℝ) * Real.logb 2 n := by
      have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h2le : (2 : ℝ) ≤ εA * Real.logb 2 n := by dsimp only [εA]; linarith
      nlinarith
    have hlogM : Real.logb 2 (Fintype.card (Fin M₂)) ≤ εA * (n : ℝ) * Real.logb 2 n := by
      simpa [Fintype.card_fin, εA] using hbits
    have heq_joint : PMF.map (fun ω => (msg₂ ω, id ω)) U₂ = joint := rfl
    rw [heq_joint] at hobs
    have hU2_eq : U₂ = PMF.uniformOfFintype (Equiv.Perm (Fin n)) := rfl
    rw [hU2_eq] at hobs
    linarith
  have hmean : conditionalEntropy joint =
      ∑ val : Fin M₂, ((U₂.map msg₂) val).toReal * entropy (conditionalSnd joint val) := by
    rw [conditionalEntropy_eq_sum]
    have hfst : joint.map Prod.fst = U₂.map msg₂ := by simp [joint, PMF.map_comp, Function.comp_def]
    rw [hfst]
  let g₁ : Fin M₂ → ℝ := fun val => entropy (conditionalSnd joint val)
  have hM : ∀ val ∈ (U₂.map msg₂).support, g₁ val ≤ (n : ℝ) * Real.logb 2 n :=
    fun _ _ => entropy_perm_le (by omega) _
  have hc_pos : 0 < 8 * εA * (n : ℝ) * Real.logb 2 n := by dsimp only [εA]; positivity
  have hmarkov1 := pmf_markov_above_ge (U₂.map msg₂) g₁
    (M := (n : ℝ) * Real.logb 2 n) (δ := 2 * εA * (n : ℝ) * Real.logb 2 n)
    (c := 8 * εA * (n : ℝ) * Real.logb 2 n)
    hM hc_pos (by dsimp only [g₁]; rw [← hmean]; linarith)
  let goodM2 : Finset (Fin M₂) := Finset.univ.filter fun val =>
    val ∈ (U₂.map msg₂).support ∧
    (1 - 8 * εA) * (n : ℝ) * Real.logb 2 n ≤ entropy (conditionalSnd joint val)
  have hgoodM2_prob : (3 / 4 : ℝ) ≤ ∑ val ∈ goodM2, ((U₂.map msg₂) val).toReal := by
    have heq : {val : Fin M₂ | val ∈ (U₂.map msg₂).support ∧
          (1 - 8 * εA) * (n : ℝ) * Real.logb 2 n ≤ entropy (conditionalSnd joint val)} =
        {val : Fin M₂ | (n : ℝ) * Real.logb 2 n - 8 * εA * (n : ℝ) * Real.logb 2 n ≤
          g₁ val} ∩ (U₂.map msg₂).support := by
      ext val; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, g₁]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, by linarith⟩⟩
    have hprob : (3 / 4 : ℝ) ≤ ((U₂.map msg₂).toOuterMeasure
        ({val | (n : ℝ) * Real.logb 2 n - 8 * εA * (n : ℝ) * Real.logb 2 n ≤
          g₁ val} ∩ (U₂.map msg₂).support)).toReal := by
      rw [toOuterMeasure_inter_support]
      refine le_trans ?_ hmarkov1
      have hdiv : (2 * εA * (n : ℝ) * Real.logb 2 n) / (8 * εA * (n : ℝ) * Real.logb 2 n) =
          (1 / 4 : ℝ) := by
        have hne : εA * (n : ℝ) * Real.logb 2 n ≠ 0 := by dsimp only [εA]; positivity
        field_simp [hne]; norm_num
      linarith
    rw [← heq, toOuterMeasure_toReal_eq_sum_ite] at hprob
    refine hprob.trans_eq ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun val _ => ?_
    simp [mul_ite, mul_one, mul_zero]
  have hslice_err : ∀ val (hval_mem : val ∈ goodM2),
      (9 / 2000 : ℝ) ≤ ∑ fA₂ : Equiv.Perm (Fin n),
        ((U₂.filter {fA₂' | msg₂ fA₂' = val} (by
          have hmem := (Finset.mem_filter.mp hval_mem).2.1
          rw [PMF.mem_support_map_iff] at hmem
          rcases hmem with ⟨fA₂, hfA₂, rfl⟩
          exact ⟨fA₂, rfl, hfA₂⟩)) fA₂).toReal *
        ∑ fB : Fin 2 → Equiv.Perm (Fin n), (P fB).toReal *
          if out fB val ≠ fA₂ (fB 1 (σ (fB 0 (fA₀ v₀)))) then (1 : ℝ) else 0 := by
    intro val hval_mem
    have hval := (Finset.mem_filter.mp hval_mem).2.1
    have hHval := (Finset.mem_filter.mp hval_mem).2.2
    let P₂ := U₂.filter {fA₂' | msg₂ fA₂' = val} (by
      rw [PMF.mem_support_map_iff] at hval
      rcases hval with ⟨fA₂, hfA₂, rfl⟩
      exact ⟨fA₂, rfl, hfA₂⟩)
    have hP2_eq : P₂ = conditionalSnd joint val := by
      have h1 := map_filter_eq_conditionalSnd U₂ msg₂ id val (by
        rw [PMF.mem_support_map_iff] at hval
        rcases hval with ⟨fA₂, hfA₂, rfl⟩
        exact ⟨fA₂, rfl, hfA₂⟩)
      rwa [PMF.map_id] at h1
    have hH_P2 : (1 - 8 * εA) * (n : ℝ) * Real.logb 2 n ≤ entropy P₂ := by
      rwa [hP2_eq]
    have hsub := entropy_le_sum_entropy_map_eval (P := P₂.map (fun τ (b : Fin n) => τ b))
    have hinj_coe : Function.Injective (fun (τ : Equiv.Perm (Fin n)) (b : Fin n) => τ b) :=
      fun _ _ h => Equiv.ext (congrFun h)
    rw [entropy_map_of_injective _ hinj_coe] at hsub
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hev_sum : (1 - 8 * εA) * Real.logb 2 n ≤
        ∑ b : Fin n, ((PMF.uniformOfFintype (Fin n)) b).toReal *
          entropy (P₂.map fun fA₂ => fA₂ b) := by
      have hunif_val : ∀ b : Fin n, ((PMF.uniformOfFintype (Fin n)) b).toReal = (n : ℝ)⁻¹ := by
        intro b; simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, Fintype.card_fin]
      simp_rw [hunif_val, ← Finset.mul_sum]
      rw [← div_eq_inv_mul, le_div_iff₀ hn_pos]
      have hH_P2' : (1 - 8 * εA) * Real.logb 2 n * (n : ℝ) ≤ entropy P₂ := by linarith
      refine hH_P2'.trans (hsub.trans_eq ?_)
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [PMF.map_comp, Function.comp_def]
    let g₂ : Fin n → ℝ := fun b => entropy (P₂.map fun fA₂ => fA₂ b)
    have hM2 : ∀ b ∈ (PMF.uniformOfFintype (Fin n)).support, g₂ b ≤ Real.logb 2 n := by
      intro b _
      simpa [g₂, Fintype.card_fin] using entropy_le_log_card (P₂.map fun fA₂ => fA₂ b)
    have hc2_pos : 0 < (1 / 16 : ℝ) * Real.logb 2 n := by positivity
    have hmarkov2 := pmf_markov_above_ge (PMF.uniformOfFintype (Fin n)) g₂
      (M := Real.logb 2 n) (δ := 8 * εA * Real.logb 2 n) (c := (1 / 16 : ℝ) * Real.logb 2 n)
      hM2 hc2_pos (by dsimp only [g₂]; linarith)
    let S : Finset (Fin n) := Finset.univ.filter fun b =>
      (1 - 1 / 16 : ℝ) * Real.logb 2 n ≤ entropy (P₂.map fun fA₂ => fA₂ b)
    have hS_card : (31 / 32 : ℝ) * (n : ℝ) ≤ (S.card : ℝ) := by
      have hdiv2 : (8 * εA * Real.logb 2 n) / ((1 / 16 : ℝ) * Real.logb 2 n) = (1 / 32 : ℝ) := by
        have hne : Real.logb 2 n ≠ 0 := hlog_pos.ne'
        dsimp only [εA]
        field_simp [hne]
        norm_num
      have hm : (31 / 32 : ℝ) ≤ ((PMF.uniformOfFintype (Fin n)).toOuterMeasure
          {b : Fin n | (1 - 1 / 16 : ℝ) * Real.logb 2 n ≤
            entropy (P₂.map fun fA₂ => fA₂ b)}).toReal := by
        have heq_s : {b : Fin n | (1 - 1 / 16 : ℝ) * Real.logb 2 n ≤
              entropy (P₂.map fun fA₂ => fA₂ b)} =
            {b : Fin n | Real.logb 2 n - (1 / 16 : ℝ) * Real.logb 2 n ≤ g₂ b} := by
          ext b; simp only [Set.mem_ofPred_eq, g₂]; constructor <;> intro h <;> linarith
        rw [heq_s]
        linarith
      rw [toOuterMeasure_toReal_eq_sum_ite] at hm
      have hsum_s : (∑ b : Fin n, ((PMF.uniformOfFintype (Fin n)) b).toReal *
            if b ∈ {b | (1 - 1 / 16 : ℝ) * Real.logb 2 n ≤
              entropy (P₂.map fun fA₂ => fA₂ b)} then (1 : ℝ) else 0) =
          (S.card : ℝ) / (n : ℝ) := by
        simp_rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, Fintype.card_fin,
          ENNReal.toReal_natCast, mul_ite, mul_one, mul_zero, Set.mem_ofPred_eq]
        rw [← Finset.sum_filter]
        simp [S, div_eq_mul_inv]
      rw [hsum_s, le_div_iff₀ hn_pos] at hm
      exact hm
    let GoodB : Finset (Fin n) := 𝒜₄ ∩ S
    have hGoodB_card : (n : ℝ) / 10 ≤ (GoodB.card : ℝ) := by
      have hunion_le : ((𝒜₄ ∪ S).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_le_univ (𝒜₄ ∪ S)).trans_eq (Fintype.card_fin n)
      have hinc : (𝒜₄.card : ℝ) + (S.card : ℝ) = ((𝒜₄ ∪ S).card : ℝ) + (GoodB.card : ℝ) := by
        exact_mod_cast (Finset.card_union_add_card_inter 𝒜₄ S).symm
      linarith
    have hfano_each : ∀ b ∈ GoodB, ∀ fB : Fin 2 → Equiv.Perm (Fin n),
        (9 / 10 : ℝ) ≤ ∑ fA₂ : Equiv.Perm (Fin n), (P₂ fA₂).toReal *
          if out fB val ≠ fA₂ b then (1 : ℝ) else 0 := by
      intro b hb fB
      have hbS := (Finset.mem_inter.mp hb).2
      have hbH : (1 - 1 / 16 : ℝ) * Real.logb 2 n ≤ entropy (P₂.map fun fA₂ => fA₂ b) :=
        (Finset.mem_filter.mp hbS).2
      have hfano := fano_inequality_weak P₂ (fun fA₂ => fA₂ b) (fun _ => ()) (fun _ => out fB val)
      rw [conditionalEntropy_unit_obs] at hfano
      simp only [Fintype.card_fin] at hfano
      have herr_eq : (P₂.toOuterMeasure {fA₂ | out fB val ≠ fA₂ b}).toReal =
          ∑ fA₂ : Equiv.Perm (Fin n), (P₂ fA₂).toReal *
            if out fB val ≠ fA₂ b then (1 : ℝ) else 0 := by
        rw [toOuterMeasure_toReal_eq_sum_ite]
        refine Finset.sum_congr rfl fun fA₂ _ => by simp only [Set.mem_ofPred_eq]
      rw [← herr_eq]
      have h10 : 1 + (9 / 10 : ℝ) * Real.logb 2 n ≤ (1 - 1 / 16 : ℝ) * Real.logb 2 n := by
        linarith
      nlinarith
    let V4 : (Fin 2 → Equiv.Perm (Fin n)) → Fin n := fun fB => fB 1 (σ (fB 0 (fA₀ v₀)))
    have hV4_prob : (1 / 200 : ℝ) ≤ ∑ fB : Fin 2 → Equiv.Perm (Fin n),
        if V4 fB ∈ GoodB then (P fB).toReal else 0 := by
      have hsplit_sum : (∑ fB : Fin 2 → Equiv.Perm (Fin n),
            if V4 fB ∈ GoodB then (P fB).toReal else 0) =
          ∑ b ∈ GoodB, nextTwoProb (by omega : 2 ≤ 2) P (fA₀ v₀) σ b := by
        have hstep : ∀ fB : Fin 2 → Equiv.Perm (Fin n),
            (if V4 fB ∈ GoodB then (P fB).toReal else 0) =
              ∑ b ∈ GoodB, if V4 fB = b then (P fB).toReal else 0 := by
          intro fB
          by_cases hmem : V4 fB ∈ GoodB
          · rw [ite_eq_left hmem]
            exact (Finset.sum_eq_single (V4 fB) (fun b _ hb => ite_eq_right (Ne.symm hb))
              (fun h => absurd hmem h)).trans (ite_eq_left rfl) |>.symm
          · rw [ite_eq_right hmem]
            exact (Finset.sum_eq_zero fun b hb =>
              ite_eq_right (fun (heq : V4 fB = b) => hmem (heq ▸ hb))).symm
        calc (∑ fB, if V4 fB ∈ GoodB then (P fB).toReal else 0)
            = ∑ fB, ∑ b ∈ GoodB, if V4 fB = b then (P fB).toReal else 0 :=
              Finset.sum_congr rfl fun fB _ => hstep fB
          _ = ∑ b ∈ GoodB, ∑ fB, if V4 fB = b then (P fB).toReal else 0 := Finset.sum_comm
          _ = ∑ b ∈ GoodB, nextTwoProb (by omega : 2 ≤ 2) P (fA₀ v₀) σ b := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [nextTwoProb_eq, toOuterMeasure_toReal_eq_sum_ite]
              refine Finset.sum_congr rfl fun fB _ => ?_
              simp only [V4, Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero]
              rfl
      rw [hsplit_sum]
      calc (1 / 200 : ℝ) = ((n : ℝ) / 10) * (1 / (20 * (n : ℝ))) := by
            have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
            field_simp [hn_ne]; ring
        _ ≤ (GoodB.card : ℝ) * (1 / (20 * (n : ℝ))) := by gcongr
        _ = ∑ _b ∈ GoodB, (1 / (20 * (n : ℝ))) := by simp
        _ ≤ ∑ b ∈ GoodB, nextTwoProb (by omega : 2 ≤ 2) P (fA₀ v₀) σ b := by
            refine Finset.sum_le_sum fun b hb => hnext b (Finset.mem_inter.mp hb).1
    calc (9 / 2000 : ℝ)
        = (1 / 200 : ℝ) * (9 / 10 : ℝ) := by norm_num
      _ ≤ (∑ fB : Fin 2 → Equiv.Perm (Fin n), if V4 fB ∈ GoodB then (P fB).toReal else 0) *
            (9 / 10 : ℝ) := by gcongr
      _ = ∑ fB : Fin 2 → Equiv.Perm (Fin n),
            if V4 fB ∈ GoodB then (P fB).toReal * (9 / 10 : ℝ) else 0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun fB _ => by split_ifs <;> simp
      _ ≤ ∑ fB : Fin 2 → Equiv.Perm (Fin n), (P fB).toReal *
            ∑ fA₂ : Equiv.Perm (Fin n), (P₂ fA₂).toReal *
              if out fB val ≠ fA₂ (V4 fB) then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun fB _ => ?_
          split_ifs with hmem
          · exact mul_le_mul_of_nonneg_left (hfano_each (V4 fB) hmem fB) ENNReal.toReal_nonneg
          · exact mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ => by
              split_ifs <;> positivity)
      _ = ∑ fB : Fin 2 → Equiv.Perm (Fin n), ∑ fA₂ : Equiv.Perm (Fin n),
            (P₂ fA₂).toReal * ((P fB).toReal *
              if out fB val ≠ fA₂ (V4 fB) then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun fB _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun fA₂ _ => by ring
      _ = ∑ fA₂ : Equiv.Perm (Fin n), (P₂ fA₂).toReal *
            ∑ fB : Fin 2 → Equiv.Perm (Fin n), (P fB).toReal *
              if out fB val ≠ fA₂ (V4 fB) then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun fA₂ _ => ?_
          rw [Finset.mul_sum]
  have htotal := sum_eq_sum_filter U₂ msg₂ (fun fA₂ =>
    ∑ fB : Fin 2 → Equiv.Perm (Fin n), (P fB).toReal *
      if out fB (msg₂ fA₂) ≠ fA₂ (fB 1 (σ (fB 0 (fA₀ v₀)))) then (1 : ℝ) else 0)
  have hscore_eq : ∀ val ∈ (U₂.map msg₂).support,
      ∀ (hval : ∃ ω ∈ {ω' | msg₂ ω' = val}, ω ∈ U₂.support),
      ∑ fA₂ : Equiv.Perm (Fin n), ((U₂.filter {fA₂' | msg₂ fA₂' = val} hval) fA₂).toReal *
        (∑ fB : Fin 2 → Equiv.Perm (Fin n), (P fB).toReal *
          if out fB (msg₂ fA₂) ≠ fA₂ (fB 1 (σ (fB 0 (fA₀ v₀)))) then (1 : ℝ) else 0) =
      ∑ fA₂ : Equiv.Perm (Fin n), ((U₂.filter {fA₂' | msg₂ fA₂' = val} hval) fA₂).toReal *
        (∑ fB : Fin 2 → Equiv.Perm (Fin n), (P fB).toReal *
          if out fB val ≠ fA₂ (fB 1 (σ (fB 0 (fA₀ v₀)))) then (1 : ℝ) else 0) := by
    intro val _ hval
    refine Finset.sum_congr rfl fun fA₂ _ => ?_
    by_cases hf : msg₂ fA₂ = val
    · rw [hf]
    · have hz : ((U₂.filter {fA₂' | msg₂ fA₂' = val} hval) fA₂).toReal = 0 := by
        have hnot : fA₂ ∉ {fA₂' | msg₂ fA₂' = val} := hf
        rw [PMF.filter_apply, Set.indicator_of_notMem hnot, zero_mul, ENNReal.toReal_zero]
      rw [hz, zero_mul, zero_mul]
  calc (1 / 400 : ℝ) ≤ (3 / 4 : ℝ) * (9 / 2000 : ℝ) := by norm_num
    _ ≤ (∑ val ∈ goodM2, ((U₂.map msg₂) val).toReal) * (9 / 2000 : ℝ) := by gcongr
    _ = ∑ val ∈ goodM2, ((U₂.map msg₂) val).toReal * (9 / 2000 : ℝ) := Finset.sum_mul _ _ _
    _ ≤ ∑ val ∈ goodM2, ((U₂.map msg₂) val).toReal *
          (if hval : val ∈ (U₂.map msg₂).support then
            ∑ fA₂ : Equiv.Perm (Fin n), ((U₂.filter {fA₂' | msg₂ fA₂' = val} (by
              rw [PMF.mem_support_map_iff] at hval
              rcases hval with ⟨ω, hω, rfl⟩
              exact ⟨ω, rfl, hω⟩)) fA₂).toReal *
              ∑ fB : Fin 2 → Equiv.Perm (Fin n), (P fB).toReal *
                if out fB val ≠ fA₂ (fB 1 (σ (fB 0 (fA₀ v₀)))) then (1 : ℝ) else 0
          else 0) := by
        refine Finset.sum_le_sum fun val hval => ?_
        have hsup := (Finset.mem_filter.mp hval).2.1
        rw [dite_eq_left hsup]
        exact mul_le_mul_of_nonneg_left (hslice_err val hval) ENNReal.toReal_nonneg
    _ ≤ ∑ val : Fin M₂, ((U₂.map msg₂) val).toReal *
          (if hval : val ∈ (U₂.map msg₂).support then
            ∑ fA₂ : Equiv.Perm (Fin n), ((U₂.filter {fA₂' | msg₂ fA₂' = val} (by
              rw [PMF.mem_support_map_iff] at hval
              rcases hval with ⟨ω, hω, rfl⟩
              exact ⟨ω, rfl, hω⟩)) fA₂).toReal *
              ∑ fB : Fin 2 → Equiv.Perm (Fin n), (P fB).toReal *
                if out fB val ≠ fA₂ (fB 1 (σ (fB 0 (fA₀ v₀)))) then (1 : ℝ) else 0
          else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ goodM2) fun val _ _ => ?_
        split_ifs
        · exact mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
            mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
              mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> positivity)))
        · simp
    _ = ∑ val : Fin M₂, ((U₂.map msg₂) val).toReal *
          (if hval : val ∈ (U₂.map msg₂).support then
            ∑ ω : Equiv.Perm (Fin n), ((U₂.filter {ω' | msg₂ ω' = val} (by
              rw [PMF.mem_support_map_iff] at hval
              rcases hval with ⟨ω₀, hω₀, rfl⟩
              exact ⟨ω₀, rfl, hω₀⟩)) ω).toReal *
              ∑ fB : Fin 2 → Equiv.Perm (Fin n), (P fB).toReal *
                if out fB (msg₂ ω) ≠ ω (fB 1 (σ (fB 0 (fA₀ v₀)))) then (1 : ℝ) else 0
          else 0) := by
        refine Finset.sum_congr rfl fun val _ => ?_
        split_ifs with hval
        · exact congrArg _ (hscore_eq val hval _).symm
        · rfl
    _ = ∑ fA₂ : Equiv.Perm (Fin n), (U₂ fA₂).toReal *
          ∑ fB : Fin 2 → Equiv.Perm (Fin n), (P fB).toReal *
            if out fB (msg₂ fA₂) ≠ fA₂ (fB 1 (σ (fB 0 (fA₀ v₀)))) then (1 : ℝ) else 0 :=
        htotal.symm

/-- Deterministic distributional lower bound for `PC(n, 5)`: any 3-round Bob-first protocol
of depth `≤ (1 / 4096) * n * log₂ n` (for large `n`) has error at least `1 / 1600` under the
uniform input distribution. -/
theorem pc5_det_distributional_lower_bound :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (v₀ : Fin n)
      (p : Protocol (Fin 3 → Equiv.Perm (Fin n)) (Fin 2 → Equiv.Perm (Fin n)) (Fin n)),
      roundsStartingWith .bob p ≤ 3 →
      (p.depth : ℝ) ≤ (1 / 4096 : ℝ) * (n : ℝ) * Real.logb 2 n →
      let ν := PMF.uniformOfFintype ((Fin 3 → Equiv.Perm (Fin n)) × (Fin 2 → Equiv.Perm (Fin n)))
      (1 / 1600 : ℝ) ≤ p.distributionalError ν (fun fA fB z => pcFun n 5 v₀ fA fB = z) := by
  obtain ⟨Nexp, hNexp⟩ := exists_nat_mul_exp_neg_sqrt_le (C := 13421772800) (δ := 1 / 2)
    (by norm_num) (by norm_num)
  obtain ⟨Npow, hNpow⟩ := exists_nat_ge ((2 : ℝ) ^ (16384 : ℝ))
  let N₀ := max Nexp Npow
  refine ⟨N₀, fun n hn v₀ p hr hdepth => ?_⟩
  classical
  have : Nonempty (Fin n) := ⟨v₀⟩
  have hn_exp : Nexp ≤ n := le_trans (le_max_left _ _) hn
  have hn_pow_nat : Npow ≤ n := le_trans (le_max_right _ _) hn
  have hn_pow : (2 : ℝ) ^ (16384 : ℝ) ≤ (n : ℝ) :=
    hNpow.trans (by exact_mod_cast hn_pow_nat)
  have hn_4096 : (4096 : ℝ) ≤ (n : ℝ) := by
    calc (4096 : ℝ) = (2 : ℝ) ^ (12 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (16384 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ (n : ℝ) := hn_pow
  have hn2 : 2 ≤ n := by
    have h2r : (2 : ℝ) ≤ (n : ℝ) := le_trans (by norm_num) hn_4096
    exact_mod_cast h2r
  have hlog : 16384 ≤ Real.logb 2 n := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hn_pow
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at h
    exact h
  let d := p.depth
  let nf := threeRoundDecomp (d := d) (le_refl d) hr
  let εB : ℝ := 1 / 4096
  have hbits : Real.logb 2 ((2 ^ d : ℕ) : ℝ) ≤ εB * (n : ℝ) * Real.logb 2 n := by
    rw [show ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ d by push_cast; rfl, Real.logb_pow]
    simpa [εB] using hdepth
  let UB := PMF.uniformOfFintype (Fin 2 → Equiv.Perm (Fin n))
  let UA := PMF.uniformOfFintype (Fin 3 → Equiv.Perm (Fin n))
  let Uperm := PMF.uniformOfFintype (Equiv.Perm (Fin n))
  have h10 := claim10_round1 (by omega : 0 < n) (by omega : 2 ≤ 2) (Nat.two_pow_pos d)
    nf.m1 (εB := εB) (by norm_num [εB]) hbits (by dsimp only [εB]; linarith)
  let goodM1S : Finset (Fin (2 ^ d)) :=
    Finset.univ.filter fun val => isGoodM1 (by omega) (by omega) nf.m1 εB val
  have hgoodM1_prob : (3 / 4 : ℝ) ≤ ∑ val ∈ goodM1S, ((UB.map nf.m1) val).toReal := by
    refine h10.trans_eq ?_
    rw [toOuterMeasure_toReal_eq_sum_ite, Finset.sum_filter]
    refine Finset.sum_congr rfl fun val _ => ?_
    simp only [Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero]
    rfl
  let ν := PMF.uniformOfFintype ((Fin 3 → Equiv.Perm (Fin n)) × (Fin 2 → Equiv.Perm (Fin n)))
  have herr_eq : p.distributionalError ν (fun fA fB z => pcFun n 5 v₀ fA fB = z) =
      ∑ fB : Fin 2 → Equiv.Perm (Fin n), (UB fB).toReal *
        ∑ fA : Fin 3 → Equiv.Perm (Fin n), (UA fA).toReal *
          if nf.out fB (nf.m1 fB) (nf.m2 fA (nf.m1 fB)) ≠ pcFun n 5 v₀ fA fB then
            (1 : ℝ) else 0 := by
    rw [Protocol.distributionalError, errorProb, PMF.toOuterMeasure_toReal_eq_sum_ite,
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun fB _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun fA _ => ?_
    simp only [Set.mem_ofPred_eq]
    simp_rw [← threeRoundDecomp_run (le_refl d) hr fA fB]
    have hprob : (ν (fA, fB)).toReal = (UB fB).toReal * (UA fA).toReal := by
      simp only [ν, UB, UA, PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul,
        ENNReal.toReal_inv, ENNReal.toReal_mul, mul_inv]
      ring
    by_cases he : nf.out fB (nf.m1 fB) (nf.m2 fA (nf.m1 fB)) = pcFun n 5 v₀ fA fB
    · have h1 : pcFun n 5 v₀ fA fB = nf.out fB (nf.m1 fB) (nf.m2 fA (nf.m1 fB)) := he.symm
      rw [ite_eq_right (not_not.mpr h1), ite_eq_right (not_not.mpr he), mul_zero, mul_zero,
        mul_zero]
    · have h1 : pcFun n 5 v₀ fA fB ≠ nf.out fB (nf.m1 fB) (nf.m2 fA (nf.m1 fB)) :=
        fun h => he h.symm
      rw [ite_eq_left h1, ite_eq_left he, mul_one, mul_one, hprob]
  dsimp only
  rw [herr_eq]
  have houter := sum_eq_sum_filter UB nf.m1 (fun fB =>
    ∑ fA : Fin 3 → Equiv.Perm (Fin n), (UA fA).toReal *
      if nf.out fB (nf.m1 fB) (nf.m2 fA (nf.m1 fB)) ≠ pcFun n 5 v₀ fA fB then (1 : ℝ) else 0)
  rw [houter]
  have hval_bound : ∀ val ∈ goodM1S, (1 / 1200 : ℝ) ≤
      if hval : val ∈ (UB.map nf.m1).support then
        ∑ fB : Fin 2 → Equiv.Perm (Fin n),
          ((UB.filter {fB' | nf.m1 fB' = val} (by
            rw [PMF.mem_support_map_iff] at hval
            rcases hval with ⟨ω, hω, rfl⟩
            exact ⟨ω, rfl, hω⟩)) fB).toReal *
          ∑ fA : Fin 3 → Equiv.Perm (Fin n), (UA fA).toReal *
            if nf.out fB (nf.m1 fB) (nf.m2 fA (nf.m1 fB)) ≠ pcFun n 5 v₀ fA fB then
              (1 : ℝ) else 0
      else 0 := by
    intro val hval_mem
    have hgm := (Finset.mem_filter.mp hval_mem).2
    rw [isGoodM1_iff] at hgm
    rcases hgm with ⟨hval_sup, hFr, hV1_prob⟩
    rw [dite_eq_left hval_sup]
    let P := condBobAfterM1 (by omega : 0 < n) (by omega : 2 ≤ 2) nf.m1 val hval_sup
    have hP_rw : (UB.filter {fB' | nf.m1 fB' = val} (by
        rw [PMF.mem_support_map_iff] at hval_sup
        rcases hval_sup with ⟨ω, hω, rfl⟩
        exact ⟨ω, rfl, hω⟩)) = P :=
      (condBobAfterM1_eq (by omega : 0 < n) (by omega : 2 ≤ 2) nf.m1 val hval_sup).symm
    have hsplit_A : (∑ fB : Fin 2 → Equiv.Perm (Fin n), (P fB).toReal *
          ∑ fA : Fin 3 → Equiv.Perm (Fin n), (UA fA).toReal *
            if nf.out fB (nf.m1 fB) (nf.m2 fA (nf.m1 fB)) ≠ pcFun n 5 v₀ fA fB then
              (1 : ℝ) else 0) =
        ∑ fA₀ : Equiv.Perm (Fin n), (Uperm fA₀).toReal *
          ∑ σ : Equiv.Perm (Fin n), (Uperm σ).toReal *
            ∑ fA₂ : Equiv.Perm (Fin n), (Uperm fA₂).toReal *
              ∑ fB : Fin 2 → Equiv.Perm (Fin n), (P fB).toReal *
                if nf.out fB val (nf.m2 (Fin.cons fA₀ (Fin.cons σ (fun _ => fA₂))) val) ≠
                    fA₂ (fB 1 (σ (fB 0 (fA₀ v₀)))) then (1 : ℝ) else 0 := by
      have hm1_eq : ∀ fB ∈ P.support, nf.m1 fB = val := by
        intro fB hfB
        rw [PMF.mem_support_iff] at hfB
        by_contra hne
        have hp0 : P fB = 0 := by
          dsimp only [P]
          have hnot : fB ∉ {fB | nf.m1 fB = val} := hne
          rw [condBobAfterM1_eq, PMF.filter_apply, Set.indicator_of_notMem hnot, zero_mul]
        exact hfB hp0
      have hswap1 : (∑ fB, (P fB).toReal *
            ∑ fA, (UA fA).toReal *
              if nf.out fB (nf.m1 fB) (nf.m2 fA (nf.m1 fB)) ≠ pcFun n 5 v₀ fA fB then
                (1 : ℝ) else 0) =
          ∑ fA : Fin 3 → Equiv.Perm (Fin n), (UA fA).toReal *
            ∑ fB : Fin 2 → Equiv.Perm (Fin n), (P fB).toReal *
              if nf.out fB val (nf.m2 fA val) ≠ pcFun n 5 v₀ fA fB then (1 : ℝ) else 0 := by
        calc _ = ∑ fB, ∑ fA, (P fB).toReal * ((UA fA).toReal *
                  if nf.out fB (nf.m1 fB) (nf.m2 fA (nf.m1 fB)) ≠ pcFun n 5 v₀ fA fB then
                    (1 : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun fB _ => Finset.mul_sum _ _ _
          _ = ∑ fA, ∑ fB, (UA fA).toReal * ((P fB).toReal *
                  if nf.out fB val (nf.m2 fA val) ≠ pcFun n 5 v₀ fA fB then
                    (1 : ℝ) else 0) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun fA _ => Finset.sum_congr rfl fun fB _ => ?_
                by_cases hfB : fB ∈ P.support
                · rw [hm1_eq fB hfB]; ring
                · have hz : (P fB).toReal = 0 := by
                    rw [(P.apply_eq_zero_iff fB).mpr hfB, ENNReal.toReal_zero]
                  simp [hz]
          _ = _ := by refine Finset.sum_congr rfl fun fA _ => (Finset.mul_sum _ _ _).symm
      rw [hswap1, sum_uniform_finSucc_eq (k := 2)]
      refine Finset.sum_congr rfl fun fA₀ _ => ?_
      congr 1
      rw [sum_uniform_finSucc_eq (k := 1)]
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1
      rw [sum_uniform_finSucc_eq (k := 0)]
      refine Finset.sum_congr rfl fun fA₂ _ => ?_
      let hunique : Fin 0 → Equiv.Perm (Fin n) := Fin.elim0
      rw [Fintype.sum_eq_single hunique (fun tail ht => absurd (Subsingleton.elim tail hunique) ht)]
      have hprob0 : ((PMF.uniformOfFintype (Fin 0 → Equiv.Perm (Fin n))) hunique).toReal = 1 := by
        simp [PMF.uniformOfFintype_apply]
      have hfun_eq : Fin.cons fA₂ hunique = (fun _ : Fin 1 => fA₂) := by
        funext i; fin_cases i; rfl
      rw [hprob0, one_mul, hfun_eq]
      congr 1
    rw [hP_rw, hsplit_A]
    let goodV1 : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun fA₀ =>
      (1 - 24 * εB) * Real.logb 2 n ≤ entropy (P.map fun fB => fB ⟨0, by omega⟩ (fA₀ v₀))
    have hgoodV1_prob : (2 / 3 : ℝ) ≤ ∑ fA₀ ∈ goodV1, (Uperm fA₀).toReal := by
      have hmap_eval := uniform_perm_eval_eq_uniform (by omega : 0 < n) v₀
      have hprob_v1 : ((PMF.uniformOfFintype (Fin n)).toOuterMeasure {v₁ |
            (1 - 24 * εB) * Real.logb 2 n ≤
              entropy (P.map fun fB => fB ⟨0, by omega⟩ v₁)}).toReal =
          ∑ fA₀ ∈ goodV1, (Uperm fA₀).toReal := by
        rw [← hmap_eval, PMF.toOuterMeasure_map_apply, toOuterMeasure_toReal_eq_sum_ite,
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun fA₀ _ => ?_
        dsimp only [Uperm, goodV1]
        simp [mul_ite, mul_one, mul_zero]
      exact hV1_prob.trans_eq hprob_v1
    have hfA0_bound : ∀ fA₀ ∈ goodV1, (1 / 800 : ℝ) ≤
        ∑ σ : Equiv.Perm (Fin n), (Uperm σ).toReal *
          ∑ fA₂ : Equiv.Perm (Fin n), (Uperm fA₂).toReal *
            ∑ fB : Fin 2 → Equiv.Perm (Fin n), (P fB).toReal *
              if nf.out fB val (nf.m2 (Fin.cons fA₀ (Fin.cons σ (fun _ => fA₂))) val) ≠
                  fA₂ (fB 1 (σ (fB 0 (fA₀ v₀)))) then (1 : ℝ) else 0 := by
      intro fA₀ hfA₀
      have hfA0_ent := (Finset.mem_filter.mp hfA₀).2
      obtain ⟨𝒜₄, h𝒜₄_card, h𝒜₄_bad⟩ := claim11_main_claim hn2 (by omega : 2 ≤ 2) P (fA₀ v₀)
        (by norm_num [εB]) (by norm_num [εB])
        (by
          calc (1 : ℝ) = εB * (4096 : ℝ) := by norm_num [εB]
            _ ≤ εB * (n : ℝ) := mul_le_mul_of_nonneg_left hn_4096 (by norm_num [εB]))
        (hFr ⟨1, by omega⟩) hfA0_ent
      have hbad_half : (Uperm.toOuterMeasure
          {σ | ∃ b ∈ 𝒜₄, nextTwoProb (by omega : 2 ≤ 2) P (fA₀ v₀) σ b <
            1 / (20 * (n : ℝ))}).toReal ≤ 1 / 2 :=
        h𝒜₄_bad.trans (hNexp n hn_exp)
      let goodSig : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun σ =>
        ∀ b ∈ 𝒜₄, 1 / (20 * (n : ℝ)) ≤ nextTwoProb (by omega : 2 ≤ 2) P (fA₀ v₀) σ b
      have hgoodSig_prob : (1 / 2 : ℝ) ≤ ∑ σ ∈ goodSig, (Uperm σ).toReal := by
        have hcompl := toOuterMeasure_toReal_add_compl Uperm
          {σ | ∃ b ∈ 𝒜₄, nextTwoProb (by omega : 2 ≤ 2) P (fA₀ v₀) σ b < 1 / (20 * (n : ℝ))}
        have hsub_compl : {σ | ∃ b ∈ 𝒜₄,
              nextTwoProb (by omega : 2 ≤ 2) P (fA₀ v₀) σ b < 1 / (20 * (n : ℝ))}ᶜ ⊆
            (goodSig : Set (Equiv.Perm (Fin n))) := by
          intro σ hσ
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hσ
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩)
        have hm := toOuterMeasure_toReal_mono Uperm hsub_compl
        have hgs_eq : (Uperm.toOuterMeasure (goodSig : Set (Equiv.Perm (Fin n)))).toReal =
            ∑ σ ∈ goodSig, (Uperm σ).toReal := by
          rw [toOuterMeasure_toReal_eq_sum_ite, Finset.sum_filter]
          refine Finset.sum_congr rfl fun σ _ => ?_
          dsimp only [goodSig]
          simp [mul_ite, mul_one, mul_zero]
        linarith
      have hsig_each : ∀ σ ∈ goodSig, (1 / 400 : ℝ) ≤
          ∑ fA₂ : Equiv.Perm (Fin n), (Uperm fA₂).toReal *
            ∑ fB : Fin 2 → Equiv.Perm (Fin n), (P fB).toReal *
              if nf.out fB val (nf.m2 (Fin.cons fA₀ (Fin.cons σ (fun _ => fA₂))) val) ≠
                  fA₂ (fB 1 (σ (fB 0 (fA₀ v₀)))) then (1 : ℝ) else 0 := by
        intro σ hσ
        exact claim12_round2_error hn2 (by linarith) (Nat.two_pow_pos d) P v₀ fA₀ σ 𝒜₄ h𝒜₄_card
          (Finset.mem_filter.mp hσ).2 (fun fA => nf.m2 fA val) hbits
          (fun fB val₂ => nf.out fB val val₂)
      calc (1 / 800 : ℝ) = (1 / 2 : ℝ) * (1 / 400 : ℝ) := by norm_num
        _ ≤ (∑ σ ∈ goodSig, (Uperm σ).toReal) * (1 / 400 : ℝ) := by gcongr
        _ = ∑ σ ∈ goodSig, (Uperm σ).toReal * (1 / 400 : ℝ) := Finset.sum_mul _ _ _
        _ ≤ ∑ σ ∈ goodSig, (Uperm σ).toReal *
              ∑ fA₂ : Equiv.Perm (Fin n), (Uperm fA₂).toReal *
                ∑ fB : Fin 2 → Equiv.Perm (Fin n), (P fB).toReal *
                  if nf.out fB val (nf.m2 (Fin.cons fA₀ (Fin.cons σ (fun _ => fA₂))) val) ≠
                      fA₂ (fB 1 (σ (fB 0 (fA₀ v₀)))) then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left (hsig_each σ hσ)
              ENNReal.toReal_nonneg
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ goodSig) fun _ _ _ =>
            mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
              mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
                mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> positivity)))
    calc (1 / 1200 : ℝ) = (2 / 3 : ℝ) * (1 / 800 : ℝ) := by norm_num
      _ ≤ (∑ fA₀ ∈ goodV1, (Uperm fA₀).toReal) * (1 / 800 : ℝ) := by gcongr
      _ = ∑ fA₀ ∈ goodV1, (Uperm fA₀).toReal * (1 / 800 : ℝ) := Finset.sum_mul _ _ _
      _ ≤ ∑ fA₀ ∈ goodV1, (Uperm fA₀).toReal * _ :=
          Finset.sum_le_sum fun fA₀ hfA₀ => mul_le_mul_of_nonneg_left (hfA0_bound fA₀ hfA₀)
            ENNReal.toReal_nonneg
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ goodV1) fun _ _ _ =>
          mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
            mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
              mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
                mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> positivity))))
  calc (1 / 1600 : ℝ) = (3 / 4 : ℝ) * (1 / 1200 : ℝ) := by norm_num
    _ ≤ (∑ val ∈ goodM1S, ((UB.map nf.m1) val).toReal) * (1 / 1200 : ℝ) := by gcongr
    _ = ∑ val ∈ goodM1S, ((UB.map nf.m1) val).toReal * (1 / 1200 : ℝ) := Finset.sum_mul _ _ _
    _ ≤ ∑ val ∈ goodM1S, ((UB.map nf.m1) val).toReal * _ :=
        Finset.sum_le_sum fun val hval => mul_le_mul_of_nonneg_left (hval_bound val hval)
          ENNReal.toReal_nonneg
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ goodM1S) fun _ _ _ =>
        mul_nonneg ENNReal.toReal_nonneg (by
          split_ifs
          · exact Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
              (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
                (by split_ifs <;> positivity))
          · exact le_rfl)

/-- **Theorem 2 / Theorem 9**: For every constant error `δ ∈ [0, 1 / 2)`, the 3-round Bob-first
randomized communication complexity of `PC(n, 5)` satisfies `C_δ^{B, 3}(PC(n, 5)) = Ω(n log n)`. -/
theorem theorem2_pc5 {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ v₀ : Fin n,
      ((Nat.floor (c * (n : ℝ) * Real.logb 2 n) : ℕ) : ℕ∞) ≤
        pubEcomplexityRoundsFrom .bob 3 δ (pcFun n 5 v₀) := by
  classical
  let ε₀ : ℝ := 1 / 3200
  have hbase_nonneg : 0 ≤ 4 * δ * (1 - δ) := by nlinarith
  have hbase_lt : 4 * δ * (1 - δ) < 1 := by nlinarith
  obtain ⟨r0, hr0⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < ε₀) hbase_lt
  let r : ℕ := max r0 1
  have hr_pos : 0 < r := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hr_le : (4 * δ * (1 - δ)) ^ r ≤ ε₀ :=
    (pow_le_pow_of_le_one hbase_nonneg hbase_lt.le (le_max_left r0 1)).trans hr0.le
  let c : ℝ := 1 / (32768 * (r : ℝ))
  have hc_pos : 0 < c := by positivity
  obtain ⟨N₁, hN₁⟩ := pc5_det_distributional_lower_bound
  refine ⟨c, hc_pos, max N₁ (2 ^ 15), fun n hn v₀ => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn15 : 2 ^ 15 ≤ n := le_trans (le_max_right _ _) hn
  have hn16 : 16384 ≤ n := le_trans (by norm_num) hn15
  have hn2 : 2 ≤ n := le_trans (by norm_num) hn15
  have : Nonempty (Fin n) := ⟨v₀⟩
  refine le_pubEcomplexityRoundsFrom_iff.mpr fun μ hμ hrounds => ?_
  by_contra hlt
  push Not at hlt
  have hμ_ne_top : μ.depth ≠ ⊤ := ne_top_of_lt hlt
  let d : ℕ := μ.depth.toNat
  have hd_eq : (d : ℕ∞) = μ.depth := ENat.natCast_toNat hμ_ne_top
  have hd_lt : d < Nat.floor (c * (n : ℝ) * Real.logb 2 n) := by
    rw [← hd_eq] at hlt
    exact_mod_cast hlt
  have hd_real : (d : ℝ) ≤ c * (n : ℝ) * Real.logb 2 n := by
    have hlog_nonneg : 0 ≤ Real.logb 2 n :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
    have hfl : (d : ℝ) < Nat.floor (c * (n : ℝ) * Real.logb 2 n) := by exact_mod_cast hd_lt
    exact hfl.le.trans (Nat.floor_le (by positivity))
  obtain ⟨μ', hμ'_sol, hμ'_rounds, hμ'_depth⟩ :=
    pubEcomplexityRoundsFrom_three_amplification_of_le hδ1.le hr_le (pcFun n 5 v₀) μ hμ hrounds d
      (by rw [hd_eq])
  let ν := PMF.uniformOfFintype ((Fin 3 → Equiv.Perm (Fin n)) × (Fin 2 → Equiv.Perm (Fin n)))
  obtain ⟨p, hp_depth, hp_rounds, hp_err⟩ :=
    exists_det_threeRound_distributionalError_le hμ'_sol hμ'_rounds ν
  have hp_depth_nat : p.depth ≤ 4 * r * d + Nat.clog 2 (Fintype.card (Fin n)) := by
    exact_mod_cast hp_depth.trans hμ'_depth
  have hclog : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 n + 1 := by
    by_cases hpow : ∃ k, n = 2 ^ k
    · rcases hpow with ⟨k, rfl⟩
      rw [Nat.clog_pow _ _ (by norm_num : 1 < 2),
        show ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k by push_cast; rfl, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      linarith
    · have hclog_le : Nat.clog 2 n ≤ Nat.log 2 n + 1 := by
        refine Nat.clog_le_of_le_pow (le_of_lt ?_)
        exact Nat.lt_pow_succ_log_self (by norm_num) n
      have hlog_le : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
        have h1 : (2 : ℝ) ^ (Nat.log 2 n : ℕ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h2
      have hclog_real : (Nat.clog 2 n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hclog_le
      linarith
  have hlog_ge1 : 1 ≤ Real.logb 2 n := by
    have h1 : (2 : ℝ) ^ (1 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
    rwa [Real.logb_pow, Nat.cast_one, one_mul,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h2
  have hp_depth_real : (p.depth : ℝ) ≤ (1 / 4096 : ℝ) * (n : ℝ) * Real.logb 2 n := by
    rw [Fintype.card_fin] at hp_depth_nat
    have hpn : (p.depth : ℝ) ≤ 4 * (r : ℝ) * (d : ℝ) + (Nat.clog 2 n : ℝ) := by
      exact_mod_cast hp_depth_nat
    have hc_prod : 4 * (r : ℝ) * c = 1 / 8192 := by
      have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast hr_pos.ne'
      dsimp only [c]
      field_simp [hr_ne]
      norm_num
    have hn_ge : (16384 : ℝ) ≤ n := by exact_mod_cast hn16
    have hclog_bound : Real.logb 2 n + 1 ≤ (1 / 8192 : ℝ) * (n : ℝ) * Real.logb 2 n := by
      nlinarith
    have hrd_le : 4 * (r : ℝ) * (d : ℝ) ≤ 4 * (r : ℝ) * (c * (n : ℝ) * Real.logb 2 n) :=
      mul_le_mul_of_nonneg_left hd_real (by positivity)
    calc (p.depth : ℝ)
        ≤ 4 * (r : ℝ) * (c * (n : ℝ) * Real.logb 2 n) + (Real.logb 2 n + 1) := by linarith
      _ = (4 * (r : ℝ) * c) * (n : ℝ) * Real.logb 2 n + (Real.logb 2 n + 1) := by ring
      _ ≤ (1 / 8192 : ℝ) * (n : ℝ) * Real.logb 2 n +
            (1 / 8192 : ℝ) * (n : ℝ) * Real.logb 2 n := by rw [hc_prod]; linarith
      _ = (1 / 4096 : ℝ) * (n : ℝ) * Real.logb 2 n := by ring
  have hlb := hN₁ n hn1 v₀ p hp_rounds hp_depth_real
  dsimp only [ε₀] at hp_err
  linarith

/-- Alias matching Section 4 numbering (`Theorem 9`). -/
theorem theorem9_pc5 {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ v₀ : Fin n,
      ((Nat.floor (c * (n : ℝ) * Real.logb 2 n) : ℕ) : ℕ∞) ≤
        pubEcomplexityRoundsFrom .bob 3 δ (pcFun n 5 v₀) :=
  theorem2_pc5 hδ0 hδ1

end PC5LowerBound

end Papers.lipics_itcs_2026_110
