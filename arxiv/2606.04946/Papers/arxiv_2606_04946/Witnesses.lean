module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Dütting, Federico Fusco, Silvio
   Lattanzi, Ashkan Norouzi-Fard, Ola Svensson, Morteza Zadimoghaddam, "A General Framework for
   Dynamic Consistent Submodular Maximization", arXiv:2606.04946,
   https://arxiv.org/abs/2606.04946. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04946.MatroidConsistency
public import Papers.arxiv_2606_04946.Cardinality
public import Papers.arxiv_2606_04946.CardinalityCounterexample
import PaperLib.Combinatorics.Matroid.BasisExchange
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

Concrete intended-domain witnesses verifying that the main theorems of Sections 4 and 5
(`consistentMatroid_approx_and_consistent`, `consistentMatroid_approx_seven_eps`,
`consistentCardinality_approx_and_consistent`, `cardinality_inv_sq_consistency_counterexample`,
and the large-`k` scheduling regimes `matroidScheduleParams` / `cardScheduleParams`) are
jointly inhabited on genuine non-degenerate objects: a non-uniform rank-4 partition matroid
(`Matroid.partitionMatroid`), a strictly non-modular `weightedCoverage` objective,
and a fully-dynamic stream containing both insertions and deletions.
-/

namespace Papers.arxiv_2606_04946

open Cslib.Algorithms.Lean.Submodular
open scoped symmDiff

public section

section NontrivialWitnesses

/-- Two-block partition of `Fin 6` into `{0, 1, 2}` and `{3, 4, 5}`. -/
private def witnessBlocks : Bool → Set (Fin 6)
  | false => {x : Fin 6 | x.1 < 3}
  | true => {x : Fin 6 | 3 ≤ x.1}

private theorem witnessBlocks_pairwise : Pairwise (Function.onFun Disjoint witnessBlocks) := by
  intro b₁ b₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  cases b₁ <;> cases b₂
  · exact hne rfl
  · simp only [witnessBlocks, Set.mem_ofPred_eq] at hx₁ hx₂; omega
  · simp only [witnessBlocks, Set.mem_ofPred_eq] at hx₁ hx₂; omega
  · exact hne rfl

/-- Non-uniform rank-4 partition matroid on `Fin 6` with two blocks of size 3 and capacity 2. -/
private def witnessMatroid : Matroid (Fin 6) :=
  Matroid.partitionMatroid Set.univ witnessBlocks (fun _ => 2) witnessBlocks_pairwise

private theorem witnessMatroid_eRank_le : witnessMatroid.eRank ≤ (4 : ℕ∞) := by
  have h := Matroid.partitionMatroid_eRank_le Set.univ witnessBlocks (fun _ => 2)
    witnessBlocks_pairwise
  exact h.trans (by decide)

private theorem witnessMatroid_indep_four :
    witnessMatroid.Indep (({0, 1, 3, 4} : Finset (Fin 6)) : Set (Fin 6)) := by
  rw [witnessMatroid, Matroid.partitionMatroid_indep_iff]
  refine ⟨Set.subset_univ _, ?_, ?_⟩
  · intro x _
    by_cases hx : x.1 < 3
    · exact Set.mem_iUnion.mpr ⟨false, hx⟩
    · exact Set.mem_iUnion.mpr ⟨true, show 3 ≤ x.1 by omega⟩
  · intro b
    cases b
    · have heq : (({0, 1, 3, 4} : Finset (Fin 6)) : Set (Fin 6)) ∩ witnessBlocks false =
          (({0, 1} : Finset (Fin 6)) : Set (Fin 6)) := by
        ext x
        simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
          witnessBlocks, Set.mem_ofPred_eq]
        fin_cases x <;> decide
      rw [heq, Set.encard_coe_eq_coe_finsetCard]
      decide
    · have heq : (({0, 1, 3, 4} : Finset (Fin 6)) : Set (Fin 6)) ∩ witnessBlocks true =
          (({3, 4} : Finset (Fin 6)) : Set (Fin 6)) := by
        ext x
        simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
          witnessBlocks, Set.mem_ofPred_eq]
        fin_cases x <;> decide
      rw [heq, Set.encard_coe_eq_coe_finsetCard]
      decide

private theorem witnessMatroid_not_indep_three :
    ¬ witnessMatroid.Indep (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6)) := by
  rw [witnessMatroid, Matroid.partitionMatroid_indep_iff]
  intro h
  have h0 := h.2.2 false
  have heq : (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6)) ∩ witnessBlocks false =
      (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6)) := by
    ext x
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
      witnessBlocks, Set.mem_ofPred_eq]
    fin_cases x <;> decide
  rw [heq, Set.encard_coe_eq_coe_finsetCard] at h0
  have hcard : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
  rw [hcard] at h0
  exact absurd h0 (by decide)

private theorem witnessMatroid_indep_zero :
    witnessMatroid.Indep (({0} : Finset (Fin 6)) : Set (Fin 6)) :=
  witnessMatroid_indep_four.subset (by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    exact Or.inl hx)

/-- Overlapping coverage family on `Fin 5` making `witnessObj` strictly non-modular. -/
private def witnessCover : Fin 6 → Finset (Fin 5)
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {2, 3}
  | 3 => {3, 4}
  | 4 => {0, 4}
  | 5 => {0, 2}

/-- Strictly non-modular normalized monotone submodular coverage function on `Fin 6`. -/
private def witnessObj (S : Finset (Fin 6)) : ℝ :=
  weightedCoverage witnessCover (fun _ => (1 : ℝ)) S

private theorem witnessObj_isNormMonoSubmod : IsNormMonoSubmod witnessObj where
  map_empty := weightedCoverage_empty _ _
  monotone := monotone_weightedCoverage _ (fun _ => by norm_num)
  submodular := isSubmodular_weightedCoverage _ (fun _ => by norm_num)

private theorem witnessObj_singleton_zero : witnessObj {0} = 2 := by
  unfold witnessObj weightedCoverage witnessCover
  simp only [Finset.singleton_biUnion, Finset.sum_const, nsmul_eq_mul, mul_one]
  norm_cast

private theorem witnessObj_singleton_one : witnessObj {1} = 2 := by
  unfold witnessObj weightedCoverage witnessCover
  simp only [Finset.singleton_biUnion, Finset.sum_const, nsmul_eq_mul, mul_one]
  norm_cast

private theorem witnessObj_pair_zero_one : witnessObj {0, 1} = 3 := by
  unfold witnessObj weightedCoverage
  have hu : ({0, 1} : Finset (Fin 6)).biUnion witnessCover = ({0, 1, 2} : Finset (Fin 5)) := by
    decide
  rw [hu]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by decide
  rw [hc]
  norm_cast

/-- Fully-dynamic stream of length 6 with five distinct insertions and one active deletion. -/
private def witnessOps : Fin 6 → DynamicOp (Fin 6)
  | 0 => .insert 0
  | 1 => .insert 1
  | 2 => .insert 3
  | 3 => .delete 1
  | 4 => .insert 4
  | 5 => .insert 2

private theorem activeSetBeforeAux_witnessOps_3 :
    activeSetBeforeAux witnessOps 3 = {0, 1, 3} := by
  decide

private def witnessStream : DynamicStream (Fin 6) 6 where
  ops := witnessOps
  insert_fresh := by
    intro t x ht s hst hsx
    fin_cases t <;> fin_cases s <;>
      simp only [witnessOps, reduceCtorEq, DynamicOp.insert.injEq] at ht hsx
    all_goals first | (subst ht; exact absurd hsx (by decide)) | exact absurd hst (by decide)
  delete_active := by
    intro t x ht
    fin_cases t <;> simp only [witnessOps, reduceCtorEq, DynamicOp.delete.injEq] at ht
    subst ht
    change (1 : Fin 6) ∈ activeSetBeforeAux witnessOps 3
    rw [activeSetBeforeAux_witnessOps_3]
    decide

private theorem zero_mem_witnessStream_activeSet_five :
    (0 : Fin 6) ∈ witnessStream.activeSet 5 := by
  decide

/-- Non-degenerate joint-hypothesis witness for **Theorem 4.8**
(`consistentMatroid_approx_and_consistent` and `consistentMatroid_approx_seven_eps`) on a
non-uniform rank-4 partition matroid, a strictly non-modular coverage objective, and a dynamic
stream containing both insertions and a deletion. -/
theorem consistentMatroid_nontrivial_witness :
    ∃ (M : Matroid (Fin 6)) (f : Finset (Fin 6) → ℝ)
      (S : DynamicStream (Fin 6) 6) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1),
      IsNormMonoSubmod f ∧
      M.eRank ≤ (4 : ℕ∞) ∧
      M.Indep (({0, 1, 3, 4} : Finset (Fin 6)) : Set (Fin 6)) ∧
      ¬ M.Indep (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6)) ∧
      f {0, 1} < f {0} + f {1} ∧
      (∃ t₁ : Fin 6, ∃ x : Fin 6, S.ops t₁ = .insert x) ∧
      (∃ t₂ : Fin 6, ∃ x : Fin 6, S.ops t₂ = .delete x) ∧
      0 < matroidOpt M f (S.activeSet 5) ∧
      ((∀ alg ∈ (consistentMatroidPMF M f 4 ε hε0 hε1 S).support,
          (∀ t < 6, M.Indep (alg t : Set (Fin 6)) ∧ alg t ⊆ S.activeSet t) ∧
          IsConsistent alg 6 (144 * ((Nat.log 2 4 + 1 : ℕ) : ℝ) / ε ^ 2 + 5)) ∧
        (∀ t < 6,
          (1 / 4 - 3 * ε) * matroidOpt M f (S.activeSet t) ≤
            expectedVal (consistentMatroidPMF M f 4 ε hε0 hε1 S) (fun alg => f (alg t))) ∧
        (∀ t < 6,
          (1 / 4 - 7 * ε) * matroidOpt M f (S.activeSet t) ≤
            expectedVal (consistentMatroidPMF M f 4 ε hε0 hε1 S) (fun alg => f (alg t)))) := by
  have hε0 : (0 : ℝ) < 1 / 16 := by norm_num
  have hε1 : (1 / 16 : ℝ) < 1 := by norm_num
  have hmain := consistentMatroid_approx_and_consistent witnessMatroid witnessObj
    witnessObj_isNormMonoSubmod hε0 hε1 witnessMatroid_eRank_le witnessStream
  have hseven := consistentMatroid_approx_seven_eps witnessMatroid witnessObj
    witnessObj_isNormMonoSubmod hε0 hε1 witnessMatroid_eRank_le witnessStream
  have hopt_pos : 0 < matroidOpt witnessMatroid witnessObj (witnessStream.activeSet 5) := by
    have hle : witnessObj {0} ≤
        matroidOpt witnessMatroid witnessObj (witnessStream.activeSet 5) :=
      le_matroidOpt (Finset.singleton_subset_iff.mpr zero_mem_witnessStream_activeSet_five)
        witnessMatroid_indep_zero
    rw [witnessObj_singleton_zero] at hle
    linarith
  refine ⟨witnessMatroid, witnessObj, witnessStream, 1 / 16, hε0, hε1,
    witnessObj_isNormMonoSubmod, witnessMatroid_eRank_le, witnessMatroid_indep_four,
    witnessMatroid_not_indep_three, ?_, ⟨0, 0, rfl⟩, ⟨3, 1, rfl⟩, hopt_pos, hmain.1, hmain.2,
    hseven.2⟩
  rw [witnessObj_pair_zero_one, witnessObj_singleton_zero, witnessObj_singleton_one]
  norm_num

/-- Non-degenerate joint-hypothesis witness for **Repaired Theorem 5.1**
(`consistentCardinality_approx_and_consistent`) with `k = 3`, strictly non-modular coverage
objective, insertions and deletions, and strictly positive optimum. -/
theorem consistentCardinality_nontrivial_witness :
    ∃ (f : Finset (Fin 6) → ℝ)
      (S : DynamicStream (Fin 6) 6) (ε : ℝ) (hε0 : 0 < ε) (hε2 : ε < 1 / 2),
      IsNormMonoSubmod f ∧
      f {0, 1} < f {0} + f {1} ∧
      (∃ t₁ : Fin 6, ∃ x : Fin 6, S.ops t₁ = .insert x) ∧
      (∃ t₂ : Fin 6, ∃ x : Fin 6, S.ops t₂ = .delete x) ∧
      0 < cardOpt 3 f (S.activeSet 5) ∧
      ((∀ alg ∈ (consistentCardinalityPMF f 3 ε hε0 hε2 S).support,
          (∀ t < 6, (alg t).card ≤ 3 ∧ alg t ⊆ S.activeSet t) ∧
          IsConsistent alg 6 (8 / ε ^ 3 + 3)) ∧
        (∀ t < 6,
          (1 / 2 - 3 * ε) * cardOpt 3 f (S.activeSet t) ≤
            expectedVal (consistentCardinalityPMF f 3 ε hε0 hε2 S) (fun alg => f (alg t)))) := by
  have hε0 : (0 : ℝ) < 1 / 10 := by norm_num
  have hε2 : (1 / 10 : ℝ) < 1 / 2 := by norm_num
  have hmain := consistentCardinality_approx_and_consistent witnessObj witnessObj_isNormMonoSubmod
    3 hε0 hε2 witnessStream
  have hopt_pos : 0 < cardOpt 3 witnessObj (witnessStream.activeSet 5) := by
    have hle : witnessObj {0} ≤ cardOpt 3 witnessObj (witnessStream.activeSet 5) :=
      le_cardOpt (Finset.singleton_subset_iff.mpr zero_mem_witnessStream_activeSet_five) (by decide)
    rw [witnessObj_singleton_zero] at hle
    linarith
  refine ⟨witnessObj, witnessStream, 1 / 10, hε0, hε2, witnessObj_isNormMonoSubmod, ?_,
    ⟨0, 0, rfl⟩, ⟨3, 1, rfl⟩, hopt_pos, hmain.1, hmain.2⟩
  rw [witnessObj_pair_zero_one, witnessObj_singleton_zero, witnessObj_singleton_one]
  norm_num

/-- Non-vacuity witness showing that the randomized multi-level matroid scheduling branch
(`matroidScheduleParams`) and the randomized single-level cardinality scheduling branch
(`cardScheduleParams`) are both concretely inhabited with nontrivial levels and window lengths. -/
theorem scheduleParams_large_regime_witness :
    (∃ (P : ScheduleParams), 2 ≤ P.maxLevel ∧ P.period ≤ 512 ∧ P.effEps ≤ 1 / 4) ∧
    (∃ (P : ScheduleParams), P.maxLevel = 0 ∧ 8 ≤ P.baseRobust ∧ 3 ≤ P.baseWindow ∧
      P.effEps ≤ 1 / 10) := by
  constructor
  · have hε0 : (0 : ℝ) < 1 / 4 := by norm_num
    have hε1 : (1 / 4 : ℝ) < 1 := by norm_num
    have hlog : Nat.log 2 512 = 9 := by decide
    have hbr_le : matroidBaseRobust 512 (1 / 4) ≤ 120 := by
      have h1 := matroidBaseRobust_le 512 hε0 hε1
      rw [hlog] at h1
      norm_num at h1
      exact h1
    have hle : matroidBaseRobust 512 (1 / 4) ≤ 512 := by omega
    let P := matroidScheduleParams 512 (1 / 4) hε0 hε1 hle
    refine ⟨P, ?_, (matroidScheduleParams_period_bounds 512 hε0 hε1 hle).1,
      matroidScheduleParams_effEps_le 512 hε0 hε1 hle⟩
    have hbr_pos : 0 < matroidBaseRobust 512 (1 / 4) := by
      have := matroidBaseRobust_ge_two 512 hε0 hε1; omega
    have h4_le : 4 ≤ 512 / matroidBaseRobust 512 (1 / 4) := by
      have hdm := Nat.div_add_mod 512 (matroidBaseRobust 512 (1 / 4))
      have hmod := Nat.mod_lt 512 hbr_pos
      by_contra hlt
      have hle3 : 512 / matroidBaseRobust 512 (1 / 4) ≤ 3 := by omega
      have hmul : matroidBaseRobust 512 (1 / 4) * (512 / matroidBaseRobust 512 (1 / 4)) ≤ 360 :=
        le_trans (Nat.mul_le_mul_left _ hle3) (by omega)
      omega
    exact Nat.le_log_of_pow_le (by decide : 1 < 2) (by exact h4_le)
  · have hε0 : (0 : ℝ) < 1 / 10 := by norm_num
    have hε2 : (1 / 10 : ℝ) < 1 / 2 := by norm_num
    have hk : (4 : ℝ) ≤ (1 / 10 : ℝ) ^ 3 * (4000 : ℕ) := by norm_num
    have hb := cardParams_bounds hε0 hε2 hk
    exact ⟨cardScheduleParams 4000 (1 / 10) hε0 hε2 hk, rfl, hb.1, hb.2.1,
      cardScheduleParams_effEps_le 4000 hε0 hε2 hk⟩

/-- Concrete instantiation of the Section 5 counterexample
`cardinality_inv_sq_consistency_counterexample` at `C = 10`, `M = 2`. -/
theorem cardinality_counterexample_witness :
    ∃ (ε : ℝ) (k d w s r n : ℕ) (P : ScheduleParams) (τ : Fin P.period)
      (S : DynamicStream (Option (Fin (2 * k + 2))) n) (t₁ t₂ : ℕ),
      0 < ε ∧ ε < 1 / 2 ∧
      IsNormMonoSubmod (ceObj k 2) ∧
      P.maxLevel = 0 ∧ P.baseRobust = d ∧ (d : ℝ) = ε ^ 2 * (k : ℝ) ∧
      P.baseWindow = w ∧ w = 2 ∧ (w : ℝ) = ε ^ 3 * (k : ℝ) ∧
      P.effEps = ε ∧ P.period ∣ n ∧
      (s : ℝ) = (d : ℝ) / ε ∧ (r : ℝ) = (1 - 2 * ε) * (k : ℝ) ∧
      t₁ < t₂ ∧ t₂ + w ≤ n ∧ t₂ = t₁ + d ∧
      isTransStart P τ 0 t₁ ∧ isTransStart P τ 0 t₂ ∧
      ({none}, (∅ : Finset (Option (Fin (2 * k + 2))))) ∈
        (robustGreedyPMF (ceObj k 2) s r (S.activeSet t₁)).support ∧
      (({none} ∩ S.activeSet (t₂ - 1)) ∪ (S.activeSet (t₂ - 1) \ S.activeSet t₁) :
        Finset (Option (Fin (2 * k + 2)))) = ∅ ∧
      (∀ p ∈ (robustGreedyPMF (ceObj k 2) s r (S.activeSet t₂)).support,
        p.1.card = r ∧ p.1 ⊆ S.activeSet (t₂ + w - 1) ∧
        ∀ alg : ℕ → Finset (Option (Fin (2 * k + 2))),
          alg (t₂ - 1) = ∅ →
          p.1 ⊆ alg (t₂ + w - 1) →
          ∃ t, t₂ ≤ t ∧ t < t₂ + w ∧ t < n ∧
            (10 : ℝ) / ε ^ 2 < ((alg t ∆ prevAlg alg t).card : ℝ)) :=
  cardinality_inv_sq_consistency_counterexample 10 2 (by norm_num)

end NontrivialWitnesses

end

end Papers.arxiv_2606_04946
