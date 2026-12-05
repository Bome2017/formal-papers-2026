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
public import Papers.lipics_itcs_2026_110.LowerBoundBPC7
public import Papers.lipics_itcs_2026_110.Problems

import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.MinEntropy
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_itcs_2026_110.CompositionLemma
import Papers.lipics_itcs_2026_110.InfoTheory
import Papers.lipics_itcs_2026_110.PointerChasingStageOne
import Papers.lipics_itcs_2026_110.ReductionBPC
import Papers.lipics_itcs_2026_110.ReductionGraph
import Papers.lipics_itcs_2026_110.RoundReduction

/-!
# Main Lower Bounds: `Theorem 13` (`bPC(n, 7)`) and `Theorem 1` (`HamCycle(N)`, `Conn_N`)

This module finishes the three-round Bob-first randomized communication lower bound for
`bPC(n, 7)` (`Theorem 13`) and deduces the optimal two-round `Ω(N log N)` lower bounds for
bipartite Hamiltonian cycle (`HamCycle(N)`) and two-party graph connectivity (`Conn_N`)
(`Theorem 1`).
-/

public section

namespace Papers.lipics_itcs_2026_110

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

section MainLowerBounds

/-- Deterministic distributional lower bound for `bPC(n, 7)`: any 3-round Bob-first protocol
of depth `≤ (1 / 2 ^ 130) * n * log₂ n` (for large even `n`) has error at least `1 / 8000000`
under the uniform input distribution. -/
theorem bpc7_det_distributional_lower_bound :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n → ∀ (v₀ : Fin n)
      (p : Protocol (Fin 4 → Equiv.Perm (Fin n)) (Fin 3 → Equiv.Perm (Fin n)) Bool),
      roundsStartingWith .bob p ≤ 3 →
      (p.depth : ℝ) ≤ (1 / (2 : ℝ) ^ 130) * (n : ℝ) * Real.logb 2 n →
      let ν := PMF.uniformOfFintype ((Fin 4 → Equiv.Perm (Fin n)) × (Fin 3 → Equiv.Perm (Fin n)))
      (1 / 8000000 : ℝ) ≤ p.distributionalError ν (fun fA fB z => bpcFun n 7 v₀ fA fB = z) := by
  obtain ⟨NL15, hNL15⟩ := lemma15_perm_simultaneous
  obtain ⟨Nexp1, hNexp1⟩ := exists_nat_mul_exp_neg_sqrt_le (C := 13421772800) (δ := 1 / 2)
    (by norm_num) (by norm_num)
  obtain ⟨Nexp2, hNexp2⟩ := exists_nat_mul_exp_neg_sqrt_le
    (C := 5760 * (2 : ℝ) ^ 117) (δ := 1 / (2 : ℝ) ^ 130) (by positivity) (by positivity)
  obtain ⟨Npow, hNpow⟩ := exists_nat_ge ((2 : ℝ) ^ ((2 : ℝ) ^ (133 : ℕ)))
  let N₀ := max NL15 (max Nexp1 (max Nexp2 Npow))
  refine ⟨N₀, fun n hn heven v₀ p hr hdepth => ?_⟩
  classical
  have : Nonempty (Fin n) := ⟨v₀⟩
  have hn_l15_n : NL15 ≤ n := le_trans (le_max_left _ _) hn
  have hn_exp1 : Nexp1 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_exp2 : Nexp2 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn_pow_nat : Npow ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn_pow : (2 : ℝ) ^ ((2 : ℝ) ^ (133 : ℕ)) ≤ (n : ℝ) :=
    hNpow.trans (by exact_mod_cast hn_pow_nat)
  have hlog : (2 : ℝ) ^ 133 ≤ Real.logb 2 n := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hn_pow
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
  have hlog132 : (2 : ℝ) ^ 132 ≤ Real.logb 2 n :=
    (by norm_num : (2 : ℝ) ^ 132 ≤ (2 : ℝ) ^ 133).trans hlog
  have hn130 : 2 ^ 130 ≤ n := by
    have hr1 : (2 : ℝ) ^ (130 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ (133 : ℕ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hr2 : ((2 ^ 130 : ℕ) : ℝ) ≤ (n : ℝ) := by
      have heq : ((2 ^ 130 : ℕ) : ℝ) = (2 : ℝ) ^ (130 : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]; norm_cast
      exact heq ▸ (hr1.trans hn_pow)
    exact_mod_cast hr2
  have hn2 : 2 ≤ n := le_trans (by norm_num) hn130
  have hn_l15 : ∀ r' ≤ n,
      ∀ F : Fin r' → PMF (Equiv.Perm (Fin n)),
      (∀ j : Fin r', (1 - 1 / (2 : ℝ) ^ 116) * (n : ℝ) * Real.logb 2 n ≤ entropy (F j)) →
      ∃ J : Fin r' → Finset (Fin n),
        (∀ j : Fin r', (1 - 1 / (2 : ℝ) ^ 58) * (n : ℝ) ≤ ((J j).card : ℝ)) ∧
        (1 - 1 / (n : ℝ) ≤
          ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).toOuterMeasure
            {π : Equiv.Perm (Fin n) |
              ∀ (j : Fin r') (D : PMF (Fin n)),
                D.support ⊆ (J j : Set (Fin n)) →
                (1 - 1 / (2 : ℝ) ^ 15) * Real.logb 2 n - (2 ^ 15 + 2 : ℝ) ≤ minEntropy D →
                ∑ τ : Equiv.Perm (Fin n), ((F j) τ).toReal *
                  |permColorDiscrepancy (fun y => vertexParity (π y)) D τ| ≤ 1 / 100}).toReal) := by
    intro r' hr' F hF
    obtain ⟨J, hJc, hJp⟩ := hNL15 n hn_l15_n heven r' hr' F hF
    refine ⟨J, hJc, ?_⟩
    have hmap := uniform_perm_map_vertexParity_eq heven
    rw [← hmap, PMF.toOuterMeasure_map_apply] at hJp
    exact hJp
  let d := p.depth
  let nf := threeRoundDecomp (d := d) (le_refl d) hr
  let εB : ℝ := 1 / (2 : ℝ) ^ 130
  have hbits : Real.logb 2 ((2 ^ d : ℕ) : ℝ) ≤ εB * (n : ℝ) * Real.logb 2 n := by
    rw [show ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ d by push_cast; rfl, Real.logb_pow]
    simpa [εB] using hdepth
  let UB := PMF.uniformOfFintype (Fin 3 → Equiv.Perm (Fin n))
  let UA := PMF.uniformOfFintype (Fin 4 → Equiv.Perm (Fin n))
  let Uperm := PMF.uniformOfFintype (Equiv.Perm (Fin n))
  have hn_log : 2 * (3 : ℝ) ≤ εB * Real.logb 2 n := by
    have h133 : (2 : ℝ) ^ 133 ≤ Real.logb 2 n := hlog
    have hmul : 2 * (3 : ℝ) ≤ εB * (2 : ℝ) ^ 133 := by norm_num [εB]
    exact hmul.trans (mul_le_mul_of_nonneg_left h133 (by positivity))
  have h10 := claim10_round1 (by omega : 0 < n) (by omega : 2 ≤ 3) (Nat.two_pow_pos d)
    nf.m1 (εB := εB) (by positivity) hbits hn_log
  let goodM1S : Finset (Fin (2 ^ d)) :=
    Finset.univ.filter fun val => isGoodM1 (by omega) (by omega) nf.m1 εB val
  have hgoodM1_prob : (3 / 4 : ℝ) ≤ ∑ val ∈ goodM1S, ((UB.map nf.m1) val).toReal := by
    refine h10.trans_eq ?_
    rw [toOuterMeasure_toReal_eq_sum_ite, Finset.sum_filter]
    refine Finset.sum_congr rfl fun val _ => ?_
    simp only [Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero]
    rfl
  let ν := PMF.uniformOfFintype ((Fin 4 → Equiv.Perm (Fin n)) × (Fin 3 → Equiv.Perm (Fin n)))
  have herr_eq : p.distributionalError ν (fun fA fB z => bpcFun n 7 v₀ fA fB = z) =
      ∑ fB : Fin 3 → Equiv.Perm (Fin n), (UB fB).toReal *
        ∑ fA : Fin 4 → Equiv.Perm (Fin n), (UA fA).toReal *
          if nf.out fB (nf.m1 fB) (nf.m2 fA (nf.m1 fB)) ≠ bpcFun n 7 v₀ fA fB then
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
    by_cases he : nf.out fB (nf.m1 fB) (nf.m2 fA (nf.m1 fB)) = bpcFun n 7 v₀ fA fB
    · have h1 : bpcFun n 7 v₀ fA fB = nf.out fB (nf.m1 fB) (nf.m2 fA (nf.m1 fB)) := he.symm
      rw [ite_eq_right (not_not.mpr h1), ite_eq_right (not_not.mpr he), mul_zero, mul_zero,
        mul_zero]
    · have h1 : bpcFun n 7 v₀ fA fB ≠ nf.out fB (nf.m1 fB) (nf.m2 fA (nf.m1 fB)) :=
        fun h => he h.symm
      rw [ite_eq_left h1, ite_eq_left he, mul_one, mul_one, hprob]
  dsimp only
  rw [herr_eq]
  have houter := sum_eq_sum_filter UB nf.m1 (fun fB =>
    ∑ fA : Fin 4 → Equiv.Perm (Fin n), (UA fA).toReal *
      if nf.out fB (nf.m1 fB) (nf.m2 fA (nf.m1 fB)) ≠ bpcFun n 7 v₀ fA fB then (1 : ℝ) else 0)
  rw [houter]
  have hval_bound : ∀ val ∈ goodM1S, (1 / 6000000 : ℝ) ≤
      if hval : val ∈ (UB.map nf.m1).support then
        ∑ fB : Fin 3 → Equiv.Perm (Fin n),
          ((UB.filter {fB' | nf.m1 fB' = val} (by
            rw [PMF.mem_support_map_iff] at hval
            rcases hval with ⟨ω, hω, rfl⟩
            exact ⟨ω, rfl, hω⟩)) fB).toReal *
          ∑ fA : Fin 4 → Equiv.Perm (Fin n), (UA fA).toReal *
            if nf.out fB (nf.m1 fB) (nf.m2 fA (nf.m1 fB)) ≠ bpcFun n 7 v₀ fA fB then
              (1 : ℝ) else 0
      else 0 := by
    intro val hval_mem
    have hgm := (Finset.mem_filter.mp hval_mem).2
    rw [isGoodM1_iff] at hgm
    rcases hgm with ⟨hval_sup, hFr, hV1_prob⟩
    rw [dite_eq_left hval_sup]
    let P := condBobAfterM1 (by omega : 0 < n) (by omega : 2 ≤ 3) nf.m1 val hval_sup
    have hP_rw : (UB.filter {fB' | nf.m1 fB' = val} (by
        rw [PMF.mem_support_map_iff] at hval_sup
        rcases hval_sup with ⟨ω, hω, rfl⟩
        exact ⟨ω, rfl, hω⟩)) = P :=
      (condBobAfterM1_eq (by omega : 0 < n) (by omega : 2 ≤ 3) nf.m1 val hval_sup).symm
    have hsplit_A : (∑ fB : Fin 3 → Equiv.Perm (Fin n), (P fB).toReal *
          ∑ fA : Fin 4 → Equiv.Perm (Fin n), (UA fA).toReal *
            if nf.out fB (nf.m1 fB) (nf.m2 fA (nf.m1 fB)) ≠ bpcFun n 7 v₀ fA fB then
              (1 : ℝ) else 0) =
        ∑ fA₀ : Equiv.Perm (Fin n), (Uperm fA₀).toReal *
          ∑ σ : Equiv.Perm (Fin n), (Uperm σ).toReal *
            ∑ fA₃ : Equiv.Perm (Fin n), (Uperm fA₃).toReal *
              ∑ fA₂ : Equiv.Perm (Fin n), (Uperm fA₂).toReal *
                ∑ fB : Fin 3 → Equiv.Perm (Fin n), (P fB).toReal *
                  if nf.out fB val (nf.m2 (Fin.cons fA₀ (Fin.cons σ
                      (Fin.cons fA₂ (fun _ => fA₃)))) val) ≠
                      vertexParity (fA₃ (fB 2 (fA₂ (fB 1 (σ (fB 0 (fA₀ v₀))))))) then
                    (1 : ℝ) else 0 := by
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
              if nf.out fB (nf.m1 fB) (nf.m2 fA (nf.m1 fB)) ≠ bpcFun n 7 v₀ fA fB then
                (1 : ℝ) else 0) =
          ∑ fA : Fin 4 → Equiv.Perm (Fin n), (UA fA).toReal *
            ∑ fB : Fin 3 → Equiv.Perm (Fin n), (P fB).toReal *
              if nf.out fB val (nf.m2 fA val) ≠ bpcFun n 7 v₀ fA fB then (1 : ℝ) else 0 := by
        calc _ = ∑ fB, ∑ fA, (P fB).toReal * ((UA fA).toReal *
                  if nf.out fB (nf.m1 fB) (nf.m2 fA (nf.m1 fB)) ≠ bpcFun n 7 v₀ fA fB then
                    (1 : ℝ) else 0) :=
                Finset.sum_congr rfl fun fB _ => Finset.mul_sum _ _ _
          _ = ∑ fA, ∑ fB, (UA fA).toReal * ((P fB).toReal *
                  if nf.out fB val (nf.m2 fA val) ≠ bpcFun n 7 v₀ fA fB then
                    (1 : ℝ) else 0) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun fA _ => Finset.sum_congr rfl fun fB _ => ?_
                by_cases hfB : fB ∈ P.support
                · rw [hm1_eq fB hfB]; ring
                · have hz : (P fB).toReal = 0 := by
                    rw [(P.apply_eq_zero_iff fB).mpr hfB, ENNReal.toReal_zero]
                  simp [hz]
          _ = _ := Finset.sum_congr rfl fun fA _ => (Finset.mul_sum _ _ _).symm
      rw [hswap1, sum_uniform_finSucc_eq (k := 3)]
      refine Finset.sum_congr rfl fun fA₀ _ => ?_
      congr 1
      rw [sum_uniform_finSucc_eq (k := 2)]
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1
      rw [sum_uniform_finSucc_eq (k := 1)]
      have hcomm : (∑ fA₂ : Equiv.Perm (Fin n), (Uperm fA₂).toReal *
            ∑ fA₃ : Equiv.Perm (Fin n), (Uperm fA₃).toReal *
              ∑ fB : Fin 3 → Equiv.Perm (Fin n), (P fB).toReal *
                if nf.out fB val (nf.m2 (Fin.cons fA₀ (Fin.cons σ
                    (Fin.cons fA₂ (fun _ => fA₃)))) val) ≠
                    vertexParity (fA₃ (fB 2 (fA₂ (fB 1 (σ (fB 0 (fA₀ v₀))))))) then
                  (1 : ℝ) else 0) =
          ∑ fA₃ : Equiv.Perm (Fin n), (Uperm fA₃).toReal *
            ∑ fA₂ : Equiv.Perm (Fin n), (Uperm fA₂).toReal *
              ∑ fB : Fin 3 → Equiv.Perm (Fin n), (P fB).toReal *
                if nf.out fB val (nf.m2 (Fin.cons fA₀ (Fin.cons σ
                    (Fin.cons fA₂ (fun _ => fA₃)))) val) ≠
                    vertexParity (fA₃ (fB 2 (fA₂ (fB 1 (σ (fB 0 (fA₀ v₀))))))) then
                  (1 : ℝ) else 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun fA₃ _ => Finset.sum_congr rfl fun fA₂ _ =>
          Finset.sum_congr rfl fun fB _ => by ring
      rw [← hcomm]
      refine Finset.sum_congr rfl fun fA₂ _ => ?_
      congr 1
      rw [sum_uniform_finSucc_eq (k := 0)]
      refine Finset.sum_congr rfl fun fA₃ _ => ?_
      let hunique : Fin 0 → Equiv.Perm (Fin n) := Fin.elim0
      rw [Fintype.sum_eq_single hunique (fun tail ht => absurd (Subsingleton.elim tail hunique) ht)]
      have hprob0 : ((PMF.uniformOfFintype (Fin 0 → Equiv.Perm (Fin n))) hunique).toReal = 1 := by
        simp [PMF.uniformOfFintype_apply]
      have hfun_eq : Fin.cons fA₃ hunique = (fun _ : Fin 1 => fA₃) := by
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
    have hfA0_bound : ∀ fA₀ ∈ goodV1, (1 / 4000000 : ℝ) ≤
        ∑ σ : Equiv.Perm (Fin n), (Uperm σ).toReal *
          ∑ fA₃ : Equiv.Perm (Fin n), (Uperm fA₃).toReal *
            ∑ fA₂ : Equiv.Perm (Fin n), (Uperm fA₂).toReal *
              ∑ fB : Fin 3 → Equiv.Perm (Fin n), (P fB).toReal *
                if nf.out fB val (nf.m2 (Fin.cons fA₀ (Fin.cons σ
                    (Fin.cons fA₂ (fun _ => fA₃)))) val) ≠
                    vertexParity (fA₃ (fB 2 (fA₂ (fB 1 (σ (fB 0 (fA₀ v₀))))))) then
                  (1 : ℝ) else 0 := by
      intro fA₀ hfA₀
      have hfA0_ent := (Finset.mem_filter.mp hfA₀).2
      have h672 : 672 * εB ≤ 1 / 2 := by norm_num [εB]
      have hn_eps : 1 ≤ εB * (n : ℝ) := by
        have hcast : (2 : ℝ) ^ 130 ≤ (n : ℝ) := by exact_mod_cast hn130
        have h1 : (2 : ℝ) ^ 130 * εB = 1 := by norm_num [εB]
        nlinarith only [hcast, h1]
      obtain ⟨𝒜₄, h𝒜₄_card, h𝒜₄_bad⟩ := claim11_main_claim hn2 (by omega : 2 ≤ 3) P (fA₀ v₀)
        (by positivity) h672 hn_eps (hFr ⟨1, by omega⟩) hfA0_ent
      have hbad_half : (Uperm.toOuterMeasure
          {σ | ∃ b ∈ 𝒜₄, nextTwoProb (by omega : 2 ≤ 3) P (fA₀ v₀) σ b <
            1 / (20 * (n : ℝ))}).toReal ≤ 1 / 2 :=
        h𝒜₄_bad.trans (hNexp1 n hn_exp1)
      let goodSig : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun σ =>
        ∀ b ∈ 𝒜₄, 1 / (20 * (n : ℝ)) ≤ nextTwoProb (by omega : 2 ≤ 3) P (fA₀ v₀) σ b
      have hgoodSig_prob : (1 / 2 : ℝ) ≤ ∑ σ ∈ goodSig, (Uperm σ).toReal := by
        have hcompl := toOuterMeasure_toReal_add_compl Uperm
          {σ | ∃ b ∈ 𝒜₄, nextTwoProb (by omega : 2 ≤ 3) P (fA₀ v₀) σ b < 1 / (20 * (n : ℝ))}
        have hsub_compl : {σ | ∃ b ∈ 𝒜₄,
              nextTwoProb (by omega : 2 ≤ 3) P (fA₀ v₀) σ b < 1 / (20 * (n : ℝ))}ᶜ ⊆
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
        linarith only [hcompl, hbad_half, hm, hgs_eq]
      have hsig_each : ∀ σ ∈ goodSig, (1 / 2000000 : ℝ) ≤
          ∑ fA₃ : Equiv.Perm (Fin n), (Uperm fA₃).toReal *
            ∑ fA₂ : Equiv.Perm (Fin n), (Uperm fA₂).toReal *
              ∑ fB : Fin 3 → Equiv.Perm (Fin n), (P fB).toReal *
                if nf.out fB val (nf.m2 (Fin.cons fA₀ (Fin.cons σ
                    (Fin.cons fA₂ (fun _ => fA₃)))) val) ≠
                    vertexParity (fA₃ (fB 2 (fA₂ (fB 1 (σ (fB 0 (fA₀ v₀))))))) then
                  (1 : ℝ) else 0 := by
        intro σ hσ
        exact claim16_round2_error hn_l15 hlog132 (hNexp2 n hn_exp2) (Nat.two_pow_pos d)
          P v₀ fA₀ σ 𝒜₄ h𝒜₄_card (Finset.mem_filter.mp hσ).2 (hFr ⟨2, by omega⟩)
          (fun fA => nf.m2 fA val) hbits (fun fB val₂ => nf.out fB val val₂)
      calc (1 / 4000000 : ℝ) = (1 / 2 : ℝ) * (1 / 2000000 : ℝ) := by norm_num
        _ ≤ (∑ σ ∈ goodSig, (Uperm σ).toReal) * (1 / 2000000 : ℝ) := by gcongr
        _ = ∑ σ ∈ goodSig, (Uperm σ).toReal * (1 / 2000000 : ℝ) := Finset.sum_mul _ _ _
        _ ≤ ∑ σ ∈ goodSig, (Uperm σ).toReal * _ :=
            Finset.sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left (hsig_each σ hσ)
              ENNReal.toReal_nonneg
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ goodSig) fun _ _ _ =>
            mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
              mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
                mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
                  mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> positivity))))
    calc (1 / 6000000 : ℝ) = (2 / 3 : ℝ) * (1 / 4000000 : ℝ) := by norm_num
      _ ≤ (∑ fA₀ ∈ goodV1, (Uperm fA₀).toReal) * (1 / 4000000 : ℝ) := by gcongr
      _ = ∑ fA₀ ∈ goodV1, (Uperm fA₀).toReal * (1 / 4000000 : ℝ) := Finset.sum_mul _ _ _
      _ ≤ ∑ fA₀ ∈ goodV1, (Uperm fA₀).toReal * _ :=
          Finset.sum_le_sum fun fA₀ hfA₀ => mul_le_mul_of_nonneg_left (hfA0_bound fA₀ hfA₀)
            ENNReal.toReal_nonneg
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ goodV1) fun _ _ _ =>
          mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
            mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
              mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
                mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
                  mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> positivity)))))
  calc (1 / 8000000 : ℝ) = (3 / 4 : ℝ) * (1 / 6000000 : ℝ) := by norm_num
    _ ≤ (∑ val ∈ goodM1S, ((UB.map nf.m1) val).toReal) * (1 / 6000000 : ℝ) := by gcongr
    _ = ∑ val ∈ goodM1S, ((UB.map nf.m1) val).toReal * (1 / 6000000 : ℝ) := Finset.sum_mul _ _ _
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

/-- **Theorem 13** (Main Pointer-Chasing Lower Bound): for every constant error `δ ∈ [0, 1 / 2)`,
the 3-round Bob-first randomized communication complexity of `bPC(n, 7)` satisfies
`C_δ^{B, 3}(bPC(n, 7)) = Ω(n log n)` for all sufficiently large even `n`. -/
theorem theorem13_bpc7 {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n → ∀ v₀ : Fin n,
      ((Nat.floor (c * (n : ℝ) * Real.logb 2 n) : ℕ) : ℕ∞) ≤
        pubEcomplexityRoundsFrom .bob 3 δ (bpcFun n 7 v₀) := by
  classical
  let ε₀ : ℝ := 1 / 16000000
  have hbase_nonneg : 0 ≤ 4 * δ * (1 - δ) := by nlinarith
  have hbase_lt : 4 * δ * (1 - δ) < 1 := by nlinarith
  obtain ⟨r0, hr0⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < ε₀) hbase_lt
  let r : ℕ := max r0 1
  have hr_pos : 0 < r := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hr_le : (4 * δ * (1 - δ)) ^ r ≤ ε₀ :=
    (pow_le_pow_of_le_one hbase_nonneg hbase_lt.le (le_max_left r0 1)).trans hr0.le
  let c : ℝ := 1 / ((2 : ℝ) ^ 133 * (r : ℝ))
  have hc_pos : 0 < c := by positivity
  obtain ⟨N₁, hN₁⟩ := bpc7_det_distributional_lower_bound
  refine ⟨c, hc_pos, max N₁ (2 ^ 132), fun n hn heven v₀ => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn132 : 2 ^ 132 ≤ n := le_trans (le_max_right _ _) hn
  have hn2 : 2 ≤ n := le_trans (by norm_num) hn132
  have : Nonempty (Fin n) := ⟨v₀⟩
  refine le_pubEcomplexityRoundsFrom_iff.mpr fun μ hμ hrounds => ?_
  by_contra hlt
  push Not at hlt
  have hμ_ne_top : μ.depth ≠ ⊤ := ne_top_of_lt hlt
  let d : ℕ := μ.depth.toNat
  have hd_eq : (d : ℕ∞) = μ.depth := ENat.natCast_toNat hμ_ne_top
  have hd_lt : d < Nat.floor (c * (n : ℝ) * Real.logb 2 n) := by
    rw [← hd_eq] at hlt; exact_mod_cast hlt
  have hd_real : (d : ℝ) ≤ c * (n : ℝ) * Real.logb 2 n := by
    have hlog_nonneg : 0 ≤ Real.logb 2 n :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
    have hfl : (d : ℝ) < Nat.floor (c * (n : ℝ) * Real.logb 2 n) := by exact_mod_cast hd_lt
    exact hfl.le.trans (Nat.floor_le (by positivity))
  obtain ⟨μ', hμ'_sol, hμ'_rounds, hμ'_depth⟩ :=
    pubEcomplexityRoundsFrom_three_amplification_of_le hδ1.le hr_le (bpcFun n 7 v₀) μ hμ hrounds d
      (by rw [hd_eq])
  let ν := PMF.uniformOfFintype ((Fin 4 → Equiv.Perm (Fin n)) × (Fin 3 → Equiv.Perm (Fin n)))
  obtain ⟨p, hp_depth, hp_rounds, hp_err⟩ :=
    exists_det_threeRound_distributionalError_le hμ'_sol hμ'_rounds ν
  have hp_depth_nat : p.depth ≤ 4 * r * d + 1 := by
    have h := hp_depth.trans hμ'_depth
    simp only [Fintype.card_bool] at h
    norm_num at h
    exact_mod_cast h
  have hlog_ge1 : 1 ≤ Real.logb 2 n := by
    have h1 : (2 : ℝ) ^ (1 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
    rwa [Real.logb_pow, Nat.cast_one, one_mul,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h2
  have hp_depth_real : (p.depth : ℝ) ≤ (1 / (2 : ℝ) ^ 130) * (n : ℝ) * Real.logb 2 n := by
    have hpn : (p.depth : ℝ) ≤ 4 * (r : ℝ) * (d : ℝ) + 1 := by
      exact_mod_cast hp_depth_nat
    have hc_prod : 4 * (r : ℝ) * c = 1 / (2 : ℝ) ^ 131 := by
      have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast hr_pos.ne'
      dsimp only [c]
      field_simp [hr_ne]
      norm_num
    have hn_ge : (2 : ℝ) ^ 132 ≤ (n : ℝ) := by exact_mod_cast hn132
    have hclog_bound : Real.logb 2 n + 1 ≤ (1 / (2 : ℝ) ^ 131) * (n : ℝ) * Real.logb 2 n := by
      have hn_prod : (2 : ℝ) * (2 : ℝ) ^ 131 * Real.logb 2 n ≤ (n : ℝ) * Real.logb 2 n := by
        have : (2 : ℝ) * (2 : ℝ) ^ 131 ≤ (n : ℝ) := by linarith only [hn_ge]
        exact mul_le_mul_of_nonneg_right this (by positivity)
      linarith only [hlog_ge1, hn_prod]
    have hrd_le : 4 * (r : ℝ) * (d : ℝ) ≤ 4 * (r : ℝ) * (c * (n : ℝ) * Real.logb 2 n) :=
      mul_le_mul_of_nonneg_left hd_real (by positivity)
    calc (p.depth : ℝ)
        ≤ 4 * (r : ℝ) * (c * (n : ℝ) * Real.logb 2 n) + (Real.logb 2 n + 1) := by
          linarith only [hpn, hlog_ge1, hrd_le]
      _ = (4 * (r : ℝ) * c) * (n : ℝ) * Real.logb 2 n + (Real.logb 2 n + 1) := by ring
      _ ≤ (1 / (2 : ℝ) ^ 131) * (n : ℝ) * Real.logb 2 n +
            (1 / (2 : ℝ) ^ 131) * (n : ℝ) * Real.logb 2 n := by
          rw [hc_prod]; linarith only [hclog_bound]
      _ = (1 / (2 : ℝ) ^ 130) * (n : ℝ) * Real.logb 2 n := by ring
  have hlb := hN₁ n hn1 heven v₀ p hp_rounds hp_depth_real
  dsimp only [ε₀] at hp_err
  linarith only [hlb, hp_err]

/-- **Theorem 1 (Hamiltonian Cycle)**: For every constant error `δ ∈ [0, 1 / 2)`, the 2-round
public-coin communication complexity of `HamCycle(N)` is `Ω(N log N)`. -/
theorem theorem1_hamCycle {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((Nat.floor (c * (N : ℝ) * Real.logb 2 N) : ℕ) : ℕ∞) ≤
        OneSidedPublicCoin.ecomplexityRounds 2 δ (hamCycleFun N) := by
  obtain ⟨c₁, hc₁, N₁, hN₁⟩ := theorem13_bpc7 hδ0 hδ1
  let c := c₁ / 128
  have hc : 0 < c := by positivity
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / c₁)
  let N₀ := max (64 * max N₁ 4 + 2) (max (64 * N₂ + 2) 1024)
  refine ⟨c, hc, N₀, fun N hN => ?_⟩
  let n := 4 * ((N - 2) / 64)
  have hN_ge1 : 64 * max N₁ 4 + 2 ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge2 : 64 * N₂ + 2 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN_ge1024 : 1024 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hn_ge_N1 : N₁ ≤ n := by omega
  have hn_ge_N2 : N₂ ≤ n := by omega
  have hn_ge4 : 4 ≤ n := by omega
  have h4_n : 4 ∣ n := ⟨(N - 2) / 64, rfl⟩
  have heven_n : Even n := ⟨2 * ((N - 2) / 64), by omega⟩
  have hM_le : 16 * n + 2 ≤ N := by omega
  have hN_le_32n : (N : ℝ) ≤ 32 * (n : ℝ) := by exact_mod_cast (by omega : N ≤ 32 * n)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_cmp : Real.logb 2 N ≤ 2 * Real.logb 2 n := by
    have hpow : (N : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
      have : N ≤ n * n := by nlinarith only [show N ≤ 32 * n by omega, show 32 ≤ n by omega]
      exact_mod_cast this.trans_eq (by ring)
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hN_pos hpow
    rwa [Real.logb_pow, Nat.cast_two] at hl
  have hlogN_ge : 10 ≤ Real.logb 2 N := by
    have h1 : (2 : ℝ) ^ (10 : ℕ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1024
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hl
  have hlogn_ge : 5 ≤ Real.logb 2 n := by linarith only [hlogN_ge, hlog_cmp]
  have hfloor_cast : Nat.floor (c * (N : ℝ) * Real.logb 2 N) + 1 ≤
      Nat.floor (c₁ * (n : ℝ) * Real.logb 2 n) := by
    have hhalf : c * (N : ℝ) * Real.logb 2 N ≤ (1 / 2 : ℝ) * (c₁ * (n : ℝ) * Real.logb 2 n) := by
      have hl1 : 0 ≤ Real.logb 2 N := by linarith only [hlogN_ge]
      calc c * (N : ℝ) * Real.logb 2 N
          ≤ c * (32 * (n : ℝ)) * Real.logb 2 N := by gcongr
        _ ≤ c * (32 * (n : ℝ)) * (2 * Real.logb 2 n) := by gcongr
        _ = (1 / 2 : ℝ) * (c₁ * (n : ℝ) * Real.logb 2 n) := by dsimp only [c]; ring
    have h2_le : 2 ≤ c₁ * (n : ℝ) * Real.logb 2 n := by
      have hgt : 2 / c₁ < (n : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast hn_ge_N2)
      have h2cn : 2 ≤ c₁ * (n : ℝ) := by
        have := (div_lt_iff₀ hc₁).mp hgt
        linarith only [this]
      nlinarith only [h2cn, hlogn_ge]
    have hle_sum : ((Nat.floor (c * (N : ℝ) * Real.logb 2 N) + 1 : ℕ) : ℝ) ≤
        c₁ * (n : ℝ) * Real.logb 2 n := by
      have hfl : (Nat.floor (c * (N : ℝ) * Real.logb 2 N) : ℝ) ≤ c * (N : ℝ) * Real.logb 2 N :=
        Nat.floor_le (by positivity)
      push_cast
      linarith only [hfl, hhalf, h2_le]
    exact Nat.le_floor hle_sum
  have hbpc := hN₁ n hn_ge_N1 heven_n ⟨1, by omega⟩
  have hred := bpc7_three_round_le_hamCycle_two_round n hn_ge4 h4_n δ
  have hpad := hamCycle_pad_le (16 * n + 2) N (by omega) hM_le 2 δ
  have hchain : ((Nat.floor (c * (N : ℝ) * Real.logb 2 N) : ℕ) : ℕ∞) + 1 ≤
      OneSidedPublicCoin.ecomplexityRounds 2 δ (hamCycleFun N) + 1 := by
    calc ((Nat.floor (c * (N : ℝ) * Real.logb 2 N) : ℕ) : ℕ∞) + 1
        = ((Nat.floor (c * (N : ℝ) * Real.logb 2 N) + 1 : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ ((Nat.floor (c₁ * (n : ℝ) * Real.logb 2 n) : ℕ) : ℕ∞) := by exact_mod_cast hfloor_cast
      _ ≤ pubEcomplexityRoundsFrom .bob 3 δ (bpcFun n 7 ⟨1, by omega⟩) := hbpc
      _ ≤ OneSidedPublicCoin.ecomplexityRounds 2 δ (hamCycleFun (16 * n + 2)) + 1 := hred
      _ ≤ OneSidedPublicCoin.ecomplexityRounds 2 δ (hamCycleFun N) + 1 := by gcongr
  exact (WithTop.add_le_add_iff_right (show (1 : ℕ∞) ≠ ⊤ by exact ENat.natCast_ne_top 1)).mp hchain

/-- **Theorem 1 (Graph Connectivity)**: For every constant error `δ ∈ [0, 1 / 2)`, the 2-round
public-coin communication complexity of `Conn_N` is `Ω(N log N)`. -/
theorem theorem1_graphConn {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((Nat.floor (c * (N : ℝ) * Real.logb 2 N) : ℕ) : ℕ∞) ≤
        OneSidedPublicCoin.ecomplexityRounds 2 δ (graphConnFun N) := by
  obtain ⟨c₁, hc₁, N₁, hN₁⟩ := theorem1_hamCycle hδ0 hδ1
  let c := c₁ / 8
  have hc : 0 < c := by positivity
  refine ⟨c, hc, max (2 * N₁) 16, fun N hN => ?_⟩
  let M := N / 2
  have hM_N1 : N₁ ≤ M := by omega
  have hM_pos : 0 < M := by omega
  have h2M_le : 2 * M ≤ N := by omega
  have hN_2M : N ≤ 2 * M + 1 := by omega
  have hhc := hN₁ M hM_N1
  have hred := hamCycle_le_graphConn M hM_pos 2 δ
  have hpad := graphConn_pad_le (2 * M) N (by omega) h2M_le 2 δ
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog_cmp : Real.logb 2 N ≤ 2 * Real.logb 2 M := by
    have hpow : (N : ℝ) ≤ (M : ℝ) ^ (2 : ℕ) := by
      have hM8 : 8 ≤ M := by omega
      have h2m : 2 * M + 1 ≤ M * M := by nlinarith
      exact_mod_cast (hN_2M.trans h2m).trans_eq (by ring)
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hN_pos hpow
    rwa [Real.logb_pow, Nat.cast_two] at hl
  have hN_le_4M : (N : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast (show N ≤ 4 * M by omega)
  have hfl : Nat.floor (c * (N : ℝ) * Real.logb 2 N) ≤
      Nat.floor (c₁ * (M : ℝ) * Real.logb 2 M) := by
    refine Nat.floor_mono ?_
    have hlogN_nn : 0 ≤ Real.logb 2 N :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ N))
    calc c * (N : ℝ) * Real.logb 2 N
        ≤ c * (4 * (M : ℝ)) * Real.logb 2 N := by gcongr
      _ ≤ c * (4 * (M : ℝ)) * (2 * Real.logb 2 M) := by gcongr
      _ = c₁ * (M : ℝ) * Real.logb 2 M := by dsimp only [c]; ring
  exact ((Nat.cast_le.mpr hfl).trans hhc).trans (hred.trans hpad)

end MainLowerBounds

end Papers.lipics_itcs_2026_110
