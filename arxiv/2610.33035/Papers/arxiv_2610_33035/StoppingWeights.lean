module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moon Duchin, Kristopher Tapp, "An
   autocomplete model for elections", arXiv:2610.33035 (v1), https://arxiv.org/abs/2610.33035.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33035.StoppingWeightsBase
public import Papers.arxiv_2610_33035.BallotStatsExamples

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Stopping Weights, Maximum-Entropy Preservation, and Full-Circulation Ballot Statistics

Formalization of Section 4.2 (`thm:stopping-weights`, Table `tab:ballot-stats`), Appendix B
(`P:increase_stop_weights`), and the reachable-cycle `.reject` property for Appendix D
(`prop:reject-limits`) of Duchin and Tapp (`arXiv:2610.33035v1`), building on the base simple-path,
suffix-absorption, and splitting-rule lemmas in `Papers.arxiv_2610_33035.StoppingWeightsBase`.

## Main declarations

- `stoppingWeight_reject_le`, `stoppingWeight_reject_lt_of_reachable_cycle`:
  weak `reject` bound and reachable-cycle strict `reject` bound.
- `stoppingWeight_iterateSuccession_le`, `stoppingWeight_iterateSuccession_le_profile`,
  `stoppingWeight_iterateSuccession_lt`: Proposition `P:increase_stop_weights` across `reject`,
  `terminate`, `keepFirst`, `lerw`, and `sarw`.
- `stationary_mention_flow_unique`, `distMentionFreq_eq_of_mention_flow`,
  `maxEntropyFeasible_successionMatrix_nonempty`, `distMentionFreq_and_distAvgLength_eq_profile`,
  `maxEntropy_preserves_mentionFreq_and_avgLength`: uniqueness of mention-flow solutions,
  feasibility via the empirical distribution, and exact preservation under `maxEntropy`.
- `full_circulation_ballot_statistics`, `ballot_length_not_preserved_reject_and_sarw`: Theorem
  `thm:stopping-weights` and Table `tab:ballot-stats`.

## Source correspondence

- Section 4.2 (`thm:stopping-weights`, Table `tab:ballot-stats`), Appendix B
  (`P:increase_stop_weights`), and Appendix D (`prop:reject-limits` support).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_33035

open scoped ENNReal

variable {C : Type*}

-- ## Loop-erased random walk (LERW) stopping-weight inequality

private lemma count_ofFn_eq_sum [DecidableEq C] : ∀ {n : ℕ} (f : Fin n → C) (i : C),
    ((List.ofFn f).count i : ℝ) = ∑ t : Fin n, if f t = i then (1 : ℝ) else 0
  | 0, _, _ => by simp
  | _ + 1, f, i => by
    rw [List.ofFn_succ, Fin.sum_univ_succ]; by_cases h0 : f 0 = i
    · rw [h0, List.count_cons_self, Nat.cast_add, Nat.cast_one, count_ofFn_eq_sum,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), add_comm]
    · rw [List.count_cons_of_ne h0, count_ofFn_eq_sum,
        ite_eq_right_iff.mpr (fun h ↦ absurd h h0), zero_add]

private lemma stoppingWeight_lerw_le_and_lt [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hstar : M none none = 0) (htot : ∑' w : RawWalk C, rawWalkWeight M w = 1) {i : C}
    (hden_pos : 0 < distMentionFreq (genBallotDist .lerw M) i)
    (hstop_pos : 0 < M (some i) none) (hreach : CanReachFromStar M i) :
    stoppingWeight M i ≤ stoppingWeight (iterateSuccession .lerw M) i ∧
      (IsTwoSided M → HasCandidateCycleThrough M i →
        stoppingWeight M i < stoppingWeight (iterateSuccession .lerw M) i) := by
  let ν := genBallotDist .lerw M
  have hsum_w := summable_rawWalkWeight_of_stochastic hstoch
  have hsum1_lerw := sum_lerwBallotProb_eq_one_of_tsum_eq_one hstoch htot
  let N_exp : ℝ := ∑' w : RawWalk C, (w.toList.count i : ℝ) * rawWalkWeight M w
  have hsum_N : Summable fun w : RawWalk C ↦ (w.toList.count i : ℝ) * rawWalkWeight M w :=
    Summable.of_nonneg_of_le (fun w ↦ mul_nonneg (Nat.cast_nonneg _)
      (rawWalkWeight_nonneg hstoch.1 w)) (fun w ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast
        (by simpa [RawWalk.length_toList] using List.count_le_length (a := i) (l := w.toList) :
          w.toList.count i ≤ w.1 + 1)) (rawWalkWeight_nonneg hstoch.1 w))
      (summable_rawWalk_length_mul_weight_of_tsum_eq_one hstoch hstar htot)
  let Visit := Σ w : RawWalk C, Fin (w.1 + 1)
  let e_visit : Visit ≃ RawWalk C × (Σ s : ℕ, Fin s → C) :=
    { toFun := fun ⟨⟨k, f⟩, t⟩ ↦
        (⟨t.1, fun u ↦ f ⟨u.1, by have := t.isLt; dsimp at *; omega⟩⟩,
         ⟨k - t.1, fun u ↦ f ⟨t.1 + 1 + u.1, by have := t.isLt; dsimp at *; omega⟩⟩)
      invFun := fun ⟨⟨r, f₁⟩, ⟨s, g₁⟩⟩ ↦
        ⟨appendRawWalk r s f₁ g₁, ⟨r, by rw [appendRawWalk_fst]; omega⟩⟩
      left_inv := fun ⟨⟨k, f⟩, t⟩ ↦ Sigma.ext
        (rawWalk_ext (by have : t.1 < k + 1 := t.isLt; omega) fun n h1 _ ↦ by
          by_cases hn : n < t.1 + 1
          · exact appendRawWalkFun_apply_left t.1 (k - t.1) _ _ hn h1
          · rw [appendRawWalkFun_apply_right t.1 (k - t.1) _ _ (by omega) h1]
            congr 1; ext; dsimp; omega)
        ((Fin.heq_ext_iff (by
          dsimp; have : t.1 < k + 1 := t.isLt; omega)).mpr rfl)
      right_inv := fun ⟨⟨r, f₁⟩, ⟨s, g₁⟩⟩ ↦ Prod.ext
        (rawWalk_ext rfl fun n _ h2 ↦ appendRawWalk_apply_left r s f₁ g₁ h2 (by omega))
        (sigma_fin_eq (Nat.add_sub_cancel_left r s) fun n _ _ ↦ by
          rw [appendRawWalk_apply_right r s f₁ g₁ (by dsimp; omega)
            (by change r + 1 + n < r + s + 1; omega)]; exact congrArg g₁ (Fin.ext (by simp))) }
  let visitW : Visit → ℝ := fun ⟨⟨k, f⟩, t⟩ ↦ if f t = i then rawWalkWeight M ⟨k, f⟩ else 0
  have hvisit_row (w : RawWalk C) :
      (∑' t : Fin (w.1 + 1), visitW ⟨w, t⟩) = (w.toList.count i : ℝ) * rawWalkWeight M w := by
    rcases w with ⟨k, f⟩; simp only [tsum_fintype, visitW, RawWalk.toList_def, count_ofFn_eq_sum,
      Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
  have hsum_visit : Summable visitW := (summable_sigma_of_nonneg (f := visitW) fun ⟨⟨_, _⟩, _⟩ ↦
      by dsimp only [visitW]
         split_ifs <;> [exact rawWalkWeight_nonneg hstoch.1 _; exact le_rfl]).mpr
    ⟨fun _ ↦ (hasSum_fintype _).summable, by simp_rw [hvisit_row]; exact hsum_N⟩
  have hsuff_sum := summable_suffixWeight_sigma_of_reach hstoch hstar htot hreach
  have hsuff_one := tsum_suffixWeight_sigma_eq_one_of_reach hstoch hstar htot hreach
  have hN_eq : N_exp = ∑' w : RawWalk C,
      if w.2 ⟨w.1, Nat.lt_succ_self w.1⟩ = i then openWalkWeight M w.1 w.2 else 0 := by
    have hprod_eq : (fun x : RawWalk C × (Σ s : ℕ, Fin s → C) ↦ visitW (e_visit.symm x)) =
        fun x ↦ (if x.1.2 ⟨x.1.1, Nat.lt_succ_self x.1.1⟩ = i then openWalkWeight M x.1.1 x.1.2
          else 0) * suffixWeight M x.2.1 i x.2.2 := by
      ext ⟨⟨r, f₁⟩, ⟨s, g₁⟩⟩
      change visitW ⟨appendRawWalk r s f₁ g₁, ⟨r, by rw [appendRawWalk_fst]; omega⟩⟩ = _
      dsimp only [visitW]
      rw [appendRawWalk_apply_left r s f₁ g₁ (Nat.lt_succ_self r) (by omega),
        rawWalkWeight_appendRawWalk]; split_ifs with hfi <;> simp [hfi]
    have hsum_prod : Summable fun x : RawWalk C × (Σ s : ℕ, Fin s → C) ↦
        (if x.1.2 ⟨x.1.1, Nat.lt_succ_self x.1.1⟩ = i then openWalkWeight M x.1.1 x.1.2 else 0) *
          suffixWeight M x.2.1 i x.2.2 :=
      hprod_eq ▸ (Equiv.summable_iff e_visit.symm).mpr hsum_visit
    rw [show N_exp = ∑' v : Visit, visitW v from ((hsum_visit.tsum_sigma' fun _ ↦
        (hasSum_fintype _).summable).trans (tsum_congr hvisit_row)).symm,
      ← Equiv.tsum_eq e_visit.symm visitW, hprod_eq, hsum_prod.tsum_prod]
    exact tsum_congr fun _ ↦ by split_ifs <;> simp [hsuff_sum.tsum_mul_left, hsuff_one]
  have hnum_eq : distPairFreq ν (some i) none = M (some i) none * N_exp := by
    rw [distPairFreq_def]; dsimp only [ν]; simp_rw [hasAdj_some_none_iff,
      genBallotDist_lerw_toReal_of_sum_eq_one hstoch.1 hsum1_lerw, lerwBallotProb_def]
    rw [sum_fiber_tsum_eq hstoch lerwWalk (fun σ ↦ σ.1.getLast? = some i)]
    have heq_f : (fun w : RawWalk C ↦ if (lerwWalk w).1.getLast? = some i then
          rawWalkWeight M w else 0) = fun w ↦ (if w.2 ⟨w.1, Nat.lt_succ_self w.1⟩ = i
          then openWalkWeight M w.1 w.2 else 0) * M (some i) none := by
      ext ⟨k, f⟩; simp only [coe_lerwWalk, List.getLast?_loopErase, RawWalk.toList_def,
        getLast?_ofFn_succ, Option.some.injEq, rawWalkWeight_eq_open_mul_stop]
      split_ifs with hfi <;> simp [hfi]
    have hsum_open_i : Summable fun w : RawWalk C ↦ if w.2 ⟨w.1, Nat.lt_succ_self w.1⟩ = i
        then openWalkWeight M w.1 w.2 else 0 := by
      have hsum_num := heq_f ▸ summable_ite_of_nonneg hsum_w (rawWalkWeight_nonneg hstoch.1)
        (fun w ↦ (lerwWalk w).1.getLast? = some i)
      simpa [mul_assoc, hstop_pos.ne'] using hsum_num.mul_right (M (some i) none)⁻¹
    rw [heq_f, hsum_open_i.tsum_mul_right, hN_eq, mul_comm]
  have hden_eq : distMentionFreq ν i =
      ∑' w : RawWalk C, if i ∈ (lerwWalk w).1 then rawWalkWeight M w else 0 := by
    rw [distMentionFreq_def]; simp_rw [ν,
      genBallotDist_lerw_toReal_of_sum_eq_one hstoch.1 hsum1_lerw, lerwBallotProb_def]
    exact sum_fiber_tsum_eq hstoch lerwWalk (fun σ ↦ i ∈ σ.1)
  have hsum_den := summable_ite_of_nonneg hsum_w (rawWalkWeight_nonneg hstoch.1)
    (fun w ↦ i ∈ (lerwWalk w).1)
  have hden_le_term (w : RawWalk C) : (if i ∈ (lerwWalk w).1 then rawWalkWeight M w else 0) ≤
      (w.toList.count i : ℝ) * rawWalkWeight M w := by
    split_ifs with hw
    · exact le_mul_of_one_le_left (rawWalkWeight_nonneg hstoch.1 w) (Nat.one_le_cast.mpr
        (List.count_pos_iff.mpr
          (List.loopErase_subset w.toList (by simpa [coe_lerwWalk] using hw))))
    · exact mul_nonneg (Nat.cast_nonneg _) (rawWalkWeight_nonneg hstoch.1 w)
  rw [stoppingWeight_eq, stoppingWeight_eq, iterateSuccession_def, distSuccessionMatrix_apply,
    distExtMentionFreq_some, le_div_iff₀ hden_pos, lt_div_iff₀ hden_pos, hnum_eq]
  refine ⟨mul_le_mul_of_nonneg_left (hden_eq ▸ hsum_den.tsum_le_tsum hden_le_term hsum_N)
      (hstoch.1 (some i) none), fun htwo hcyc ↦ ?_⟩
  have htwo' := (isTwoSided_iff M).mp htwo
  obtain ⟨k, γ, hγ0, _, hγstep, hγclose⟩ := exists_simple_candidateCycleThrough hcyc
  let w₀ : RawWalk C := ⟨k + 1, Fin.snoc γ i⟩
  have hw₀_pos : 0 < rawWalkWeight M w₀ := by
    rw [rawWalkWeight_eq_open_mul_stop, openWalkWeight_snoc,
      show (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) = Fin.last (k + 1) from rfl,
      Fin.snoc_last, openWalkWeight_def]
    exact mul_pos (mul_pos (mul_pos (hγ0 ▸ htwo'.1 i) (Finset.prod_pos fun t _ ↦ hγstep t))
      (by simpa [hγ0] using hγclose)) hstop_pos
  have hcount_ge2 : (2 : ℝ) ≤ w₀.toList.count i := Nat.cast_le.mpr (by
    rw [RawWalk.toList_def, List.ofFn_succ']; simp [w₀, Fin.snoc_last, hγ0, List.count_append])
  have hlt_w₀ : (if i ∈ (lerwWalk w₀).1 then rawWalkWeight M w₀ else 0) <
      (w₀.toList.count i : ℝ) * rawWalkWeight M w₀ := by
    have h1 : (if i ∈ (lerwWalk w₀).1 then rawWalkWeight M w₀ else 0) ≤ rawWalkWeight M w₀ := by
      split_ifs <;> [exact le_rfl; exact hw₀_pos.le]
    linarith [mul_lt_mul_of_pos_right (by linarith : (1 : ℝ) < w₀.toList.count i) hw₀_pos]
  exact mul_lt_mul_of_pos_left (hden_eq ▸ hsum_den.tsum_lt_tsum hden_le_term hlt_w₀ hsum_N)
    hstop_pos

-- ## Self-avoiding random walk (SARW) stopping-weight inequality

private noncomputable def sarwPrefixAux [Fintype C] [DecidableEq C]
    (M : Matrix (Option C) (Option C) ℝ) (x : Option C) (V : Finset C) : List C → ℝ
  | [] => 1
  | y :: ys => if y ∈ V then 0 else
    (M x (some y) / sarwAvailMass M x V) * sarwPrefixAux M (some y) (insert y V) ys

private lemma sarwAvailMass_pos_of_stop [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hM : ∀ x y, 0 ≤ M x y)
    {c : C} (hc : 0 < M (some c) none) (V : Finset C) : 0 < sarwAvailMass M (some c) V := by
  rw [sarwAvailMass_def]
  linarith [Finset.sum_nonneg (s := Finset.univ \ V) fun y _ ↦ hM (some c) (some y)]

private lemma sarwPrefixAux_nonneg [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hM : ∀ x y, 0 ≤ M x y)
    (x : Option C) (V : Finset C) : ∀ l : List C, 0 ≤ sarwPrefixAux M x V l
  | [] => by rw [sarwPrefixAux]; exact zero_le_one
  | y :: ys => by
    rw [sarwPrefixAux]; split_ifs; · exact le_rfl
    exact mul_nonneg (div_nonneg (hM _ _) (by
      rw [sarwAvailMass_def]; exact add_nonneg (hM _ _) (Finset.sum_nonneg fun _ _ ↦ hM _ _)))
      (sarwPrefixAux_nonneg hM (some y) (insert y V) ys)

private lemma sarwAux_append_of_getLast? [Fintype C] [DecidableEq C]
    (M : Matrix (Option C) (Option C) ℝ) :
    ∀ (l₁ l₂ : List C) (x : Option C) (V : Finset C) (i : C),
      l₁.Nodup → (∀ c ∈ l₁, c ∉ V) → l₁.getLast? = some i →
      sarwAux M x V (l₁ ++ l₂) = sarwPrefixAux M x V l₁ * sarwAux M (some i) (V ∪ l₁.toFinset) l₂
  | [], _, _, _, _, _, _, hlast => by simp at hlast
  | [a], l₂, x, V, i, _, hdisj, hlast => by
    obtain rfl : a = i := by simpa using hlast
    simp only [List.singleton_append, sarwAux_cons, sarwPrefixAux,
      hdisj a (List.mem_cons_self ..), ↓reduceIte, mul_one, List.toFinset_cons,
      List.toFinset_nil, insert_empty_eq]
    congr 2; ext c; simp
  | a :: b :: t, l₂, x, V, i, hnd, hdisj, hlast => by
    have haV := hdisj a (List.mem_cons_self ..); have hnd' := List.nodup_cons.mp hnd
    have ih := sarwAux_append_of_getLast? M (b :: t) l₂ (some a) (insert a V) i hnd'.2
      (fun c hc ↦ Finset.mem_insert.not.mpr (not_or.mpr ⟨fun hca ↦ hnd'.1 (hca ▸ hc),
        hdisj c (List.mem_cons_of_mem a hc)⟩)) (by simpa using hlast)
    rw [List.cons_append, sarwAux_cons, sarwPrefixAux,
      ite_eq_right_iff.mpr fun h ↦ absurd h haV, ite_eq_right_iff.mpr fun h ↦ absurd h haV, ih,
      mul_assoc, show insert a V ∪ (b :: t).toFinset = V ∪ (a :: b :: t).toFinset by
        ext c; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
        tauto]

private lemma sarwAvailMass_le_one [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (x : Option C) (V : Finset C) : sarwAvailMass M x V ≤ 1 := by
  rw [sarwAvailMass_def]; have hrow := hstoch.2 x; rw [Fintype.sum_option] at hrow
  linarith [Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ \ V) fun c ↦ hstoch.1 x (some c)]

private lemma stoppingWeight_sarw_le_and_lt [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hstar : M none none = 0) {i : C}
    (hden_pos : 0 < distMentionFreq (genBallotDist .sarw M) i)
    (hstop_pos : 0 < M (some i) none) :
    stoppingWeight M i ≤ stoppingWeight (iterateSuccession .sarw M) i ∧
      (IsTwoSided M → HasCandidateCycleThrough M i →
        stoppingWeight M i < stoppingWeight (iterateSuccession .sarw M) i) := by
  let ν := genBallotDist .sarw M
  have hden_eq : distMentionFreq ν i = ∑ q : NonemptyBallot C,
      if q.1.getLast? = some i then sarwPrefixAux M none ∅ q.1 else 0 := by
    rw [distMentionFreq_def]; dsimp only [ν]
    simp_rw [genBallotDist_sarw_toReal hstoch hstar, sarwBallotProb_def]
    rw [sum_ballots_mem_eq_sum_split i (sarwAux M none ∅)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_; split_ifs with hq
    · rw [← mul_one (sarwPrefixAux M none ∅ q.1), ← sum_sarwAux_eq_one hstoch.1
        (Finset.univ \ q.1.toFinset).card (some i) q.1.toFinset rfl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_; simp_rw [List.mem_toFinset]; split_ifs
      · rw [sarwAux_append_of_getLast? M q.1 s.1 none ∅ i q.2.1 (by simp) hq,
          Finset.empty_union]
      · rw [mul_zero]
    · rfl
  have hnum_eq : distPairFreq ν (some i) none = ∑ q : NonemptyBallot C, if q.1.getLast? = some i
      then sarwPrefixAux M none ∅ q.1 * (M (some i) none / sarwAvailMass M (some i) q.1.toFinset)
      else 0 := by
    rw [distPairFreq_def]; dsimp only [ν]
    simp_rw [hasAdj_some_none_iff, genBallotDist_sarw_toReal hstoch hstar, sarwBallotProb_def]
    refine Finset.sum_congr rfl fun q _ ↦ ?_; split_ifs with hq
    · have happ := sarwAux_append_of_getLast? M q.1 [] none ∅ i q.2.1 (by simp) hq
      have hm_pos := sarwAvailMass_pos_of_stop hstoch.1 hstop_pos q.1.toFinset
      simpa [sarwAux_nil, hm_pos.ne'] using happ
    · rfl
  have hterm_le (q : NonemptyBallot C) (_ : q.1.getLast? = some i) :
      M (some i) none * sarwPrefixAux M none ∅ q.1 ≤ sarwPrefixAux M none ∅ q.1 *
        (M (some i) none / sarwAvailMass M (some i) q.1.toFinset) := by
    have hm_pos := sarwAvailMass_pos_of_stop hstoch.1 hstop_pos q.1.toFinset
    rw [mul_comm (M (some i) none)]; refine mul_le_mul_of_nonneg_left ((le_div_iff₀ hm_pos).mpr
      (mul_le_of_le_one_right hstop_pos.le (sarwAvailMass_le_one hstoch _ _)))
      (sarwPrefixAux_nonneg hstoch.1 none ∅ q.1)
  rw [stoppingWeight_eq, stoppingWeight_eq, iterateSuccession_def, distSuccessionMatrix_apply,
    distExtMentionFreq_some, le_div_iff₀ hden_pos, lt_div_iff₀ hden_pos, hden_eq, hnum_eq,
    Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun q _ ↦ by split_ifs with hq <;> [exact hterm_le q hq; simp],
    fun htwo hcyc ↦ ?_⟩
  have htwo' := (isTwoSided_iff M).mp htwo
  obtain ⟨k, γ, hγ0, hγnd, hγstep, hγclose⟩ := exists_simple_candidateCycleThrough hcyc
  obtain ⟨q₀, y₀, _, hq_last, hy₀_mem, _, hy₀_step, hsteps⟩ :=
    cyclePrefix_of_simple hγ0 hγnd hγstep hγclose
  have hpre_aux : ∀ (l : List C) (x : Option C) (V : Finset C), 0 < sarwAvailMass M x V →
      l.Nodup → (∀ z ∈ l, z ∉ V) → (∀ a t, l = a :: t → 0 < M x (some a)) → (∀ t : ℕ,
        (ht : t + 1 < l.length) → 0 < M (some (l[t]'(by omega))) (some (l[t + 1]'ht))) →
      0 < sarwPrefixAux M x V l := fun l ↦ by
    induction l with
    | nil => intros; rw [sarwPrefixAux]; exact zero_lt_one
    | cons a t ih =>
      intro x V hm_x hnd hdisj hhead hs; have hnd' := List.nodup_cons.mp hnd
      rw [sarwPrefixAux, ite_eq_right_iff.mpr fun h ↦ absurd h (hdisj a (List.mem_cons_self ..))]
      exact mul_pos (div_pos (hhead a t rfl) hm_x) (ih (some a) (insert a V)
        (sarwAvailMass_pos_of_stop hstoch.1 (htwo'.2 a) _) hnd'.2 (fun z hz ↦
          Finset.mem_insert.not.mpr (not_or.mpr ⟨fun hza ↦ hnd'.1 (hza ▸ hz),
            hdisj z (List.mem_cons_of_mem a hz)⟩)) (fun b t' hbt ↦ by
          simpa [hbt] using hs 0 (by simp [hbt])) fun u hu ↦ hs (u + 1) (by simpa using hu))
  have hpre_pos : 0 < sarwPrefixAux M none ∅ q₀.1 := by
    have hrow0 := hstoch.2 none; rw [Fintype.sum_option, hstar, zero_add] at hrow0
    exact hpre_aux q₀.1 none ∅ (by simp [sarwAvailMass_def, hstar, hrow0]) q₀.2.1 (by simp)
      (fun a _ _ ↦ htwo'.1 a) hsteps
  have hm_lt1 : sarwAvailMass M (some i) q₀.1.toFinset < 1 := by
    rw [sarwAvailMass_def]; have hrow := hstoch.2 (some i); rw [Fintype.sum_option] at hrow
    have hq_pos : 0 < ∑ c ∈ q₀.1.toFinset, M (some i) (some c) := lt_of_lt_of_le hy₀_step
      (Finset.single_le_sum (fun c _ ↦ hstoch.1 _ _) (List.mem_toFinset.mpr hy₀_mem))
    linarith [(Finset.sum_sdiff (f := fun c ↦ M (some i) (some c))
      (Finset.subset_univ q₀.1.toFinset)).symm]
  refine Finset.sum_lt_sum (fun q _ ↦ by split_ifs with hq <;> [exact hterm_le q hq; simp])
    ⟨q₀, Finset.mem_univ q₀, ?_⟩
  simp only [hq_last, ↓reduceIte]; rw [mul_comm (M (some i) none)]
  exact mul_lt_mul_of_pos_left ((lt_div_iff₀ (sarwAvailMass_pos_of_stop hstoch.1 hstop_pos
    q₀.1.toFinset)).mpr (mul_lt_of_lt_one_right hstop_pos hm_lt1)) hpre_pos

-- ## Rejection rule stopping-weight inequalities

private noncomputable def rejectSuffixMass [Fintype C] [DecidableEq C]
    (M : Matrix (Option C) (Option C) ℝ) (q : NonemptyBallot C) (i : C) : ℝ :=
  ∑ s : Ballot C,
    if ∀ c ∈ s.1, c ∉ q.1 then suffixWeight M s.1.length i (fun t ↦ s.1[t.1]) else 0

private def listToRawWalk (l : List C) (hl : l ≠ []) : RawWalk C :=
  ⟨l.length - 1, fun t ↦ l[t.1]'(by have := List.length_pos_iff.mpr hl; omega)⟩

private lemma toList_listToRawWalk (l : List C) (hl : l ≠ []) :
    (listToRawWalk l hl).toList = l := by
  have hpos := List.length_pos_iff.mpr hl; rw [RawWalk.toList_def]
  exact List.ext_getElem (by simp [listToRawWalk]; omega) fun _ _ _ ↦
    by rw [List.getElem_ofFn]; rfl

private lemma sum_reject_split [Fintype C] [DecidableEq C]
    (M : Matrix (Option C) (Option C) ℝ) (i : C) :
    (∑ σ : NonemptyBallot C, if i ∈ σ.1 then rawWalkWeight M (rawWalkOfBallot σ) else 0) =
      ∑ q : NonemptyBallot C, if q.1.getLast? = some i then openWalkWeight M
        (rawWalkOfBallot q).1 (rawWalkOfBallot q).2 * rejectSuffixMass M q i else 0 := by
  let F : List C → ℝ := fun l ↦ if h : l = [] then 0 else rawWalkWeight M (listToRawWalk l h)
  have hF_bal (σ : NonemptyBallot C) : F σ.1 = rawWalkWeight M (rawWalkOfBallot σ) := by
    dsimp only [F]; split_ifs with h; · exact absurd h σ.2.2
    exact congrArg _
      (rawWalk_eq_of_toList_eq (by rw [toList_listToRawWalk, toList_rawWalkOfBallot]))
  simp_rw [← hF_bal]; rw [sum_ballots_mem_eq_sum_split i F]
  refine Finset.sum_congr rfl fun q _ ↦ ?_; split_ifs with hq
  · rw [rejectSuffixMass, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs with hdisj
    · have hne : q.1 ++ s.1 ≠ [] := List.append_ne_nil_of_left_ne_nil q.2.2 _
      dsimp only [F]; split_ifs with h; · exact absurd h hne
      rw [show listToRawWalk (q.1 ++ s.1) hne = appendRawWalk (rawWalkOfBallot q).1 s.1.length
          (rawWalkOfBallot q).2 (fun t ↦ s.1[t.1]) from rawWalk_eq_of_toList_eq (by
        rw [toList_listToRawWalk, appendRawWalk_toList, ← RawWalk.toList_def,
          toList_rawWalkOfBallot, List.ofFn_getElem]),
        rawWalkWeight_appendRawWalk, rawWalkOfBallot_last hq]
    · rw [mul_zero]
  · rfl

private lemma sum_reject_end_eq [Fintype C] [DecidableEq C] (M : Matrix (Option C) (Option C) ℝ)
    (i : C) : (∑ σ : NonemptyBallot C, if σ.1.getLast? = some i then
      rawWalkWeight M (rawWalkOfBallot σ) else 0) = ∑ q : NonemptyBallot C,
        if q.1.getLast? = some i then
          openWalkWeight M (rawWalkOfBallot q).1 (rawWalkOfBallot q).2 * M (some i) none else 0 :=
  Finset.sum_congr rfl fun q _ ↦ by
    split_ifs with hq <;> [rw [rawWalkWeight_eq_open_mul_stop, rawWalkOfBallot_last hq]; rfl]

private lemma sum_suffixWeight_fin_card_le_one [Fintype C] {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (i : C) :
    (∑ x : Σ len : Fin (Fintype.card C + 1), Fin len.1 → C, suffixWeight M x.1.1 i x.2) ≤ 1 := by
  let T : ℕ → ℝ := fun s ↦ ∑ g : Fin s → C, openSuffixWeight M s i g
  rw [Fintype.sum_sigma,
    Fin.sum_univ_eq_sum_range (fun l ↦ ∑ g : Fin l → C, suffixWeight M l i g)]
  simp_rw [show ∀ s, (∑ g : Fin s → C, suffixWeight M s i g) = T s - T (s + 1) from
    fun s ↦ by linarith [sum_openSuffixWeight_succ hstoch s i]]
  rw [Finset.sum_range_sub' T (Fintype.card C + 1),
    show T 0 = 1 by simp [T, openSuffixWeight_def]]
  linarith [Finset.sum_nonneg (s := Finset.univ)
    fun (g : Fin (Fintype.card C + 1) → C) _ ↦ openSuffixWeight_nonneg hstoch.1 _ i g]

private def toFinSigma [Fintype C] (s : Ballot C) :
    Σ len : Fin (Fintype.card C + 1), Fin len.1 → C :=
  ⟨⟨s.1.length, Nat.lt_succ_of_le s.2.length_le_card⟩, fun t ↦ s.1[t.1]⟩

private lemma toFinSigma_inj [Fintype C] : Function.Injective (toFinSigma (C := C)) :=
  fun _ _ h ↦ Subtype.ext (List.ext_getElem
    (by simpa [toFinSigma] using congrArg (Fin.val ∘ Sigma.fst) h) fun n hn1 hn2 ↦ by
      have hg := congrArg
        (fun x : Σ l : Fin (Fintype.card C + 1), Fin l.1 → C ↦ (List.ofFn x.2)[n]?) h
      simpa [toFinSigma, List.getElem?_eq_getElem hn1, List.getElem?_eq_getElem hn2] using hg)

private lemma rejectSuffixMass_le_one [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (q : NonemptyBallot C) (i : C) : rejectSuffixMass M q i ≤ 1 := by
  let fT : (Σ l : Fin (Fintype.card C + 1), Fin l.1 → C) → ℝ := fun x ↦ suffixWeight M x.1.1 i x.2
  refine (Finset.sum_le_sum fun s _ ↦ by
    split_ifs <;> [exact le_rfl; exact suffixWeight_nonneg hstoch.1 _ _ _]).trans ?_
  rw [show (∑ s : Ballot C, suffixWeight M s.1.length i fun t ↦ s.1[t.1]) =
      ∑ s : Ballot C, fT (toFinSigma s) from rfl,
    ← Finset.sum_image (f := fT) fun _ _ _ _ h ↦ toFinSigma_inj h]
  exact (Finset.sum_le_univ_sum_of_nonneg fun x ↦ suffixWeight_nonneg hstoch.1 _ _ _).trans
    (sum_suffixWeight_fin_card_le_one hstoch i)

private lemma reject_pointwise_le [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (i : C) (q : NonemptyBallot C) :
    M (some i) none * (if q.1.getLast? = some i then openWalkWeight M (rawWalkOfBallot q).1
        (rawWalkOfBallot q).2 * rejectSuffixMass M q i else 0) ≤
      if q.1.getLast? = some i then
        openWalkWeight M (rawWalkOfBallot q).1 (rawWalkOfBallot q).2 * M (some i) none
      else 0 := by
  split_ifs with hq
  · rw [← mul_assoc, mul_comm (M (some i) none), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hstoch.1 _ _)
      (rejectSuffixMass_le_one hstoch q i)) (openWalkWeight_nonneg hstoch.1 _ _)
  · simp

/-- Weak stopping-weight inequality for `reject` (Appendix B, `P:increase_stop_weights`): for any
row-stochastic matrix `M`, `m_{i ⋆}` times the valid-ballot mass mentioning `i` is at most the
valid-ballot mass ending at `i`. -/
theorem stoppingWeight_reject_le [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (i : C) :
    M (some i) none *
        (∑ σ : NonemptyBallot C, if i ∈ σ.1 then rawWalkWeight M (rawWalkOfBallot σ) else 0) ≤
      ∑ σ : NonemptyBallot C,
        if σ.1.getLast? = some i then rawWalkWeight M (rawWalkOfBallot σ) else 0 := by
  rw [sum_reject_split, sum_reject_end_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun q _ ↦ reject_pointwise_le hstoch i q

/-- Reachable-cycle strict stopping-weight increase under `reject` (Appendix D,
`prop:reject-limits` support): without assuming full two-sidedness, if `M` is row-stochastic with
positive stopping weights at all candidates, `i` is reachable from `none`, and `i` lies on a
positive-weight candidate cycle, then both valid-ballot denominators are positive and
`iterateSuccession .reject M` strictly increases the stopping weight at `i`. -/
theorem stoppingWeight_reject_lt_of_reachable_cycle [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hstop_pos : ∀ j : C, 0 < M (some j) none) {i : C}
    (hreach : CanReachFromStar M i) (hcyc : HasCandidateCycleThrough M i) :
    (0 < ∑ τ : NonemptyBallot C, rawWalkWeight M (rawWalkOfBallot τ)) ∧
    (0 < ∑ σ : NonemptyBallot C, if i ∈ σ.1 then rawWalkWeight M (rawWalkOfBallot σ) else 0) ∧
    M (some i) none < (∑ σ : NonemptyBallot C, if σ.1.getLast? = some i then
      rawWalkWeight M (rawWalkOfBallot σ) else 0) /
      (∑ σ : NonemptyBallot C, if i ∈ σ.1 then rawWalkWeight M (rawWalkOfBallot σ) else 0) := by
  obtain ⟨r, f, hflast, hfnd, _, _, _⟩ := exists_simple_path_from_star hreach
  let q₀ : NonemptyBallot C := ⟨List.ofFn f, hfnd, by simp⟩
  have hq₀_last : q₀.1.getLast? = some i := by dsimp [q₀]; rw [getLast?_ofFn_succ, hflast]
  have hopen_q₀ : 0 < openWalkWeight M (rawWalkOfBallot q₀).1 (rawWalkOfBallot q₀).2 := by
    rwa [show rawWalkOfBallot q₀ = ⟨r, f⟩ from
      rawWalk_eq_of_toList_eq (by rw [toList_rawWalkOfBallot, RawWalk.toList_def])]
  have hw₀_pos : 0 < rawWalkWeight M (rawWalkOfBallot q₀) := by
    rw [rawWalkWeight_eq_open_mul_stop, rawWalkOfBallot_last hq₀_last]
    exact mul_pos hopen_q₀ (hstop_pos i)
  have hmem_pos : 0 < ∑ σ : NonemptyBallot C,
      if i ∈ σ.1 then rawWalkWeight M (rawWalkOfBallot σ) else 0 := lt_of_lt_of_le
    (by simpa [List.mem_of_getLast? hq₀_last] using hw₀_pos) (Finset.single_le_sum (fun _ _ ↦ by
      split_ifs <;> [exact rawWalkWeight_nonneg hstoch.1 _; exact le_rfl]) (Finset.mem_univ q₀))
  refine ⟨lt_of_lt_of_le hw₀_pos (Finset.single_le_sum (fun _ _ ↦ rawWalkWeight_nonneg hstoch.1 _)
    (Finset.mem_univ q₀)), hmem_pos, (lt_div_iff₀ hmem_pos).mpr ?_⟩
  obtain ⟨k, γ, hγ0, hγnd, hγstep, hγclose⟩ := exists_simple_candidateCycleThrough hcyc
  obtain ⟨q_cyc, y₀, _, hqc_last, _, hqc_head, hy₀_step, hsteps⟩ :=
    cyclePrefix_of_simple hγ0 hγnd hγstep hγclose
  let S_disj := Finset.univ.filter fun s : Ballot C ↦ ∀ c ∈ s.1, c ∉ q₀.1
  let fT : (Σ l : Fin (Fintype.card C + 1), Fin l.1 → C) → ℝ := fun x ↦ suffixWeight M x.1.1 i x.2
  have hx_not_mem : toFinSigma ⟨q_cyc.1, q_cyc.2.1⟩ ∉ S_disj.image toFinSigma := by
    rw [Finset.mem_image]; rintro ⟨s, hs, h_eq⟩; exact (Finset.mem_filter.mp hs).2 i
      (toFinSigma_inj h_eq ▸ List.mem_of_getLast? hqc_last) (List.mem_of_getLast? hq₀_last)
  have hbad_pos : 0 < fT (toFinSigma ⟨q_cyc.1, q_cyc.2.1⟩) := by
    dsimp only [fT, toFinSigma]; rw [suffixWeight_def, openSuffixWeight_def]
    have hpos : 0 < q_cyc.1.length := List.length_pos_iff.mpr q_cyc.2.2
    refine mul_pos (Finset.prod_pos fun t _ ↦ ?_) ?_
    · by_cases ht0 : t.1 = 0
      · rw [show t.castSucc = 0 from Fin.ext ht0, Fin.cons_zero, Fin.cons_succ]
        simpa [ht0, ← List.head_eq_getElem q_cyc.2.2, hqc_head] using hy₀_step
      · rw [← show (⟨t.1 - 1, by omega⟩ : Fin q_cyc.1.length).succ = t.castSucc from
            Fin.ext (by simp; omega), Fin.cons_succ, Fin.cons_succ]
        simpa [show t.1 - 1 + 1 = t.1 by omega] using hsteps (t.1 - 1) (by omega)
    · rw [← show (⟨q_cyc.1.length - 1, by omega⟩ : Fin q_cyc.1.length).succ =
          ⟨q_cyc.1.length, Nat.lt_succ_self _⟩ from Fin.ext (by simp; omega), Fin.cons_succ,
        (List.getElem?_eq_some_iff.mp (List.getLast?_eq_getElem?.symm.trans hqc_last)).2]
      exact hstop_pos i
  have hsuff_lt1 : rejectSuffixMass M q₀ i < 1 := by
    have hrew : rejectSuffixMass M q₀ i = ∑ x ∈ S_disj.image toFinSigma, fT x := by
      rw [rejectSuffixMass, ← Finset.sum_filter]
      exact (Finset.sum_image (f := fT) fun _ _ _ _ h ↦ toFinSigma_inj h).symm
    exact (hrew ▸ Finset.sum_lt_sum_of_subset (Finset.subset_univ _)
      (Finset.mem_univ (toFinSigma ⟨q_cyc.1, q_cyc.2.1⟩)) hx_not_mem hbad_pos
      fun _ _ _ ↦ suffixWeight_nonneg hstoch.1 _ _ _).trans_le
      (sum_suffixWeight_fin_card_le_one hstoch i)
  rw [sum_reject_split, sum_reject_end_eq, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun q _ ↦ reject_pointwise_le hstoch i q) ⟨q₀, Finset.mem_univ q₀, ?_⟩
  simp only [hq₀_last, ↓reduceIte]; rw [← mul_assoc, mul_comm (M (some i) none), mul_assoc]
  exact mul_lt_mul_of_pos_left (by simpa using mul_lt_mul_of_pos_left hsuff_lt1 (hstop_pos i))
    hopen_q₀

private lemma stoppingWeight_reject_le_and_lt [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hvalid_pos : 0 < ∑ τ : NonemptyBallot C, rawWalkWeight M (rawWalkOfBallot τ)) {i : C}
    (hment_pos : 0 < distMentionFreq (genBallotDist .reject M) i) :
    stoppingWeight M i ≤ stoppingWeight (iterateSuccession .reject M) i ∧
      (IsTwoSided M → HasCandidateCycleThrough M i →
        stoppingWeight M i < stoppingWeight (iterateSuccession .reject M) i) := by
  let ν := genBallotDist .reject M
  let Z : ℝ := ∑ τ : NonemptyBallot C, rawWalkWeight M (rawWalkOfBallot τ)
  have hsum1 : ∑ σ : NonemptyBallot C, rejectBallotProb M σ = 1 := by
    simp only [rejectBallotProb_def, ← Finset.sum_div]; exact div_self hvalid_pos.ne'
  have hden_eq : distMentionFreq ν i = (∑ σ : NonemptyBallot C,
      if i ∈ σ.1 then rawWalkWeight M (rawWalkOfBallot σ) else 0) / Z := by
    rw [distMentionFreq_def]; simp_rw [ν, genBallotDist_reject_toReal_of_sum_eq_one hstoch.1 hsum1,
      rejectBallotProb_def, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [Z]
  have hnum_eq : distPairFreq ν (some i) none = (∑ σ : NonemptyBallot C,
      if σ.1.getLast? = some i then rawWalkWeight M (rawWalkOfBallot σ) else 0) / Z := by
    rw [distPairFreq_def]; simp_rw [hasAdj_some_none_iff, ν,
      genBallotDist_reject_toReal_of_sum_eq_one hstoch.1 hsum1, rejectBallotProb_def,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [Z]
  have hsum_pos : 0 < ∑ σ : NonemptyBallot C,
      if i ∈ σ.1 then rawWalkWeight M (rawWalkOfBallot σ) else 0 := by
    have hdp := hment_pos; rwa [hden_eq, lt_div_iff₀ hvalid_pos, zero_mul] at hdp
  rw [stoppingWeight_eq, stoppingWeight_eq, iterateSuccession_def, distSuccessionMatrix_apply,
    distExtMentionFreq_some, hnum_eq, hden_eq, div_div_div_cancel_right₀ hvalid_pos.ne']
  exact ⟨(le_div_iff₀ hsum_pos).mpr (stoppingWeight_reject_le hstoch i), fun htwo hcyc ↦
    let htwo' := (isTwoSided_iff M).mp htwo
    (stoppingWeight_reject_lt_of_reachable_cycle hstoch htwo'.2
      ((canReachFromStar_iff M i).mpr (Relation.TransGen.single (htwo'.1 i))) hcyc).2.2⟩

-- ## Proposition P:increase_stop_weights across all random-walk rules

/-- **Proposition `P:increase_stop_weights` (weak inequality)** (Appendix B, L853–860):
for every random-walk ballot-generation rule `R ∈ {reject, terminate, keepFirst, lerw, sarw}`,
every row-stochastic matrix `M` with `M none none = 0` and total raw-walk weight `1`, and every
candidate `i` occurring with positive mention frequency under `genBallotDist R M`,
`T_i(Φ_R(M)) ≥ T_i(M)`. -/
theorem stoppingWeight_iterateSuccession_le [Fintype C] [DecidableEq C] [Nonempty C]
    {R : GenerationRule} (hR : R ≠ .maxEntropy) {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (hstar : M none none = 0)
    (htot : ∑' w : RawWalk C, rawWalkWeight M w = 1) {i : C}
    (hment : 0 < distMentionFreq (genBallotDist R M) i) :
    stoppingWeight M i ≤ stoppingWeight (iterateSuccession R M) i := by
  by_cases hR_rej : R = .reject
  · subst hR_rej
    exact (stoppingWeight_reject_le_and_lt hstoch
      (exists_validBallot_pos_of_tsum_eq_one hstoch htot) hment).1
  · by_cases hstop0 : M (some i) none = 0
    · rw [stoppingWeight_eq, hstop0, stoppingWeight_eq, iterateSuccession_def,
        distSuccessionMatrix_apply, distExtMentionFreq_some]
      exact div_nonneg (distPairFreq_nonneg _ _ _) hment.le
    · have hstop : 0 < M (some i) none := lt_of_le_of_ne (hstoch.1 _ _) (Ne.symm hstop0)
      rcases eq_or_ne R .sarw with rfl | hnsarw
      · exact (stoppingWeight_sarw_le_and_lt hstoch hstar hment hstop).1
      · have hreach := canReachFromStar_of_distMentionFreq_pos hR hR_rej hnsarw hstoch htot hment
        cases R with
        | reject => exact absurd rfl hR_rej
        | terminate =>
          exact (stoppingWeight_terminate_le_and_lt hstoch hstar htot hment hstop hreach).1
        | keepFirst =>
          exact (stoppingWeight_keepFirst_le_and_lt hstoch hstar htot hment hstop hreach).1
        | lerw => exact (stoppingWeight_lerw_le_and_lt hstoch hstar htot hment hstop hreach).1
        | sarw => exact absurd rfl hnsarw
        | maxEntropy => exact absurd rfl hR

/-- **Proposition `P:increase_stop_weights` (strict inequality)** (Appendix B, L853–860):
if `M` is row-stochastic and two-sided with `M none none = 0`, and candidate `i` lies on a
positive-weight candidate cycle in `M`, then `T_i(Φ_R(M)) > T_i(M)` for every random-walk rule
`R ∈ {reject, terminate, keepFirst, lerw, sarw}`. -/
theorem stoppingWeight_iterateSuccession_lt [Fintype C] [DecidableEq C] [Nonempty C]
    {R : GenerationRule} (hR : R ≠ .maxEntropy) {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (htwo : IsTwoSided M)
    (hstar : M none none = 0) {i : C} (hcyc : HasCandidateCycleThrough M i) :
    stoppingWeight M i < stoppingWeight (iterateSuccession R M) i := by
  have htwo' := (isTwoSided_iff M).mp htwo
  have htot := tsum_rawWalkWeight_eq_one hstoch htwo hstar
  have hment := (hasPositiveMentions_iff _).mp
    (hasPositiveMentions_genBallotDist hR hstoch htwo hstar) i
  have hreach : CanReachFromStar M i :=
    (canReachFromStar_iff M i).mpr (Relation.TransGen.single (htwo'.1 i))
  cases R with
  | reject =>
    exact (stoppingWeight_reject_le_and_lt hstoch (validBallotSum_pos hstoch.1 htwo) hment).2
      htwo hcyc
  | terminate =>
    exact (stoppingWeight_terminate_le_and_lt hstoch hstar htot hment (htwo'.2 i) hreach).2
      htwo hcyc
  | keepFirst =>
    exact (stoppingWeight_keepFirst_le_and_lt hstoch hstar htot hment (htwo'.2 i) hreach).2
      htwo hcyc
  | lerw =>
    exact (stoppingWeight_lerw_le_and_lt hstoch hstar htot hment (htwo'.2 i) hreach).2
      htwo hcyc
  | sarw =>
    exact (stoppingWeight_sarw_le_and_lt hstoch hstar hment (htwo'.2 i)).2 htwo hcyc
  | maxEntropy => exact absurd rfl hR

private lemma successionMatrix_pos_of_mem [DecidableEq C] {P : Profile C}
    {σ : NonemptyBallot C} (hσ : σ ∈ P) {x y : Option C} (hadj : HasAdj σ x y) :
    0 < successionMatrix P x y := by
  have hP : P ≠ 0 := fun h0 ↦ Multiset.notMem_zero σ (h0 ▸ hσ)
  have hpair_pos : (0 : ℝ) < pairCount P x y :=
    Nat.cast_pos.mpr ((pairCount_pos_iff P x y).mpr ⟨σ, hσ, hadj⟩)
  cases x with
  | none =>
    rw [successionMatrix_none, pairFreq_def]
    exact div_pos hpair_pos (Nat.cast_pos.mpr (Multiset.card_pos.mpr hP))
  | some j =>
    have hj : j ∈ σ.1 := by
      cases y with
      | none => exact List.mem_of_getLast? ((hasAdj_some_none_iff σ j).mp hadj)
      | some k => obtain ⟨l₁, l₂, hl⟩ := (hasAdj_some_some_iff σ j k).mp hadj; rw [hl]; simp
    rw [successionMatrix_some]
    exact div_pos hpair_pos (Nat.cast_pos.mpr (mentionCount_pos_of_mem hσ hj))

/-- **Proposition `P:increase_stop_weights` (weak inequality for profiles)** (Appendix B,
L853–860): for any nonempty profile `P` in which every candidate is mentioned (without assuming
two-sidedness), `T_i(Φ_R(M(P))) ≥ T_i(M(P))` for every `R ∈ {reject, terminate, keepFirst, lerw,
sarw}` and every candidate `i`. -/
theorem stoppingWeight_iterateSuccession_le_profile [Fintype C] [DecidableEq C] [Nonempty C]
    {R : GenerationRule} (hR : R ≠ .maxEntropy) {P : Profile C} (hP : P ≠ 0)
    (hment : ∀ j : C, ∃ σ ∈ P, j ∈ σ.1) (i : C) :
    stoppingWeight (successionMatrix P) i ≤
      stoppingWeight (iterateSuccession R (successionMatrix P)) i := by
  let M := successionMatrix P
  have hstoch := isStochasticMatrix_successionMatrix hP hment
  have hstar := successionMatrix_none_none P
  have htot := tsum_rawWalkWeight_eq_one_of_profile hP hment
  obtain ⟨σ, hσ, hi⟩ := hment i
  have hpos := List.length_pos_iff.mpr σ.2.2
  have hhead : 0 < M none (some (σ.1.head σ.2.2)) := by
    refine successionMatrix_pos_of_mem hσ ((hasAdj_none_some_iff σ _).mpr ?_)
    rw [List.head_eq_getElem, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]
  have hlast : ∀ z, σ.1.getLast? = some z → 0 < M (some z) none := fun z hz ↦
    successionMatrix_pos_of_mem hσ ((hasAdj_some_none_iff σ z).mpr hz)
  have hsteps : ∀ t : ℕ, (ht : t + 1 < σ.1.length) →
      0 < M (some (σ.1[t]'(by omega))) (some (σ.1[t + 1]'ht)) := fun t ht ↦ by
    refine successionMatrix_pos_of_mem hσ ((hasAdj_some_some_iff σ _ _).mpr
      ⟨σ.1.take t, σ.1.drop (t + 2), ?_⟩)
    calc σ.1 = σ.1.take t ++ σ.1.drop t := (List.take_append_drop t σ.1).symm
      _ = σ.1.take t ++ σ.1[t]'(by omega) :: σ.1.drop (t + 1) := by
          rw [List.drop_eq_getElem_cons (by omega)]
      _ = σ.1.take t ++ σ.1[t]'(by omega) :: σ.1[t + 1]'ht :: σ.1.drop (t + 2) := by
          rw [List.drop_eq_getElem_cons ht]
  have hgl : σ.1.getLast? = some (σ.1[σ.1.length - 1]'(by omega)) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  have hw_pos : 0 < rawWalkWeight M (rawWalkOfBallot σ) := by
    rw [rawWalkWeight_eq_open_mul_stop, rawWalkOfBallot_last hgl]
    exact mul_pos (openWalkWeight_pos_of_steps σ hhead hsteps) (hlast _ hgl)
  have hσ_pos : 0 < (genBallotDist R M σ).toReal := by
    cases R with
    | maxEntropy => exact absurd rfl hR
    | reject =>
      have hvalid_pos : 0 < ∑ τ : NonemptyBallot C, rawWalkWeight M (rawWalkOfBallot τ) :=
        lt_of_lt_of_le hw_pos (Finset.single_le_sum
          (fun τ _ ↦ rawWalkWeight_nonneg hstoch.1 (rawWalkOfBallot τ)) (Finset.mem_univ σ))
      have hsum1 : ∑ τ : NonemptyBallot C, rejectBallotProb M τ = 1 := by
        simp only [rejectBallotProb_def, ← Finset.sum_div]; exact div_self hvalid_pos.ne'
      rw [genBallotDist_reject_toReal_of_sum_eq_one hstoch.1 hsum1, rejectBallotProb_def]
      exact div_pos hw_pos hvalid_pos
    | terminate =>
      rw [genBallotDist_terminate_toReal_of_sum_eq_one hstoch.1
        (sum_terminateBallotProb_eq_one_of_tsum_eq_one hstoch htot), terminateBallotProb_def]
      refine lt_of_lt_of_le hw_pos ?_
      simpa [show terminateWalk (rawWalkOfBallot σ) = σ from by
        ext1; simp [terminatePrefix_of_nodup σ.2.1]] using
          rawWalkWeight_le_tsum_fiber hstoch terminateWalk (rawWalkOfBallot σ)
    | keepFirst =>
      rw [genBallotDist_keepFirst_toReal_of_sum_eq_one hstoch.1
        (sum_keepFirstBallotProb_eq_one_of_tsum_eq_one hstoch htot), keepFirstBallotProb_def]
      refine lt_of_lt_of_le hw_pos ?_
      simpa [show keepFirstWalk (rawWalkOfBallot σ) = σ from by
        ext1; simp [keepFirstList_of_nodup σ.2.1]] using
          rawWalkWeight_le_tsum_fiber hstoch keepFirstWalk (rawWalkOfBallot σ)
    | lerw =>
      rw [genBallotDist_lerw_toReal_of_sum_eq_one hstoch.1
        (sum_lerwBallotProb_eq_one_of_tsum_eq_one hstoch htot), lerwBallotProb_def]
      refine lt_of_lt_of_le hw_pos ?_
      simpa [show lerwWalk (rawWalkOfBallot σ) = σ from by
        ext1; simp [List.Nodup.loopErase_eq σ.2.1]] using
          rawWalkWeight_le_tsum_fiber hstoch lerwWalk (rawWalkOfBallot σ)
    | sarw =>
      rw [genBallotDist_sarw_toReal hstoch hstar, sarwBallotProb_def]
      exact sarwAux_pos_of_pos hstoch.1 σ.1 none ∅ σ.2.1 (by simp) (fun h ↦ absurd h σ.2.2)
        (fun a t hat ↦ by
          have h0 : σ.1.head σ.2.2 = a := by simp [hat]
          exact h0 ▸ hhead)
        hsteps hlast
  have hment_i : 0 < distMentionFreq (genBallotDist R M) i := by
    rw [distMentionFreq_def]
    refine lt_of_lt_of_le hσ_pos ?_
    simpa [hi] using Finset.single_le_sum (f := fun τ : NonemptyBallot C ↦
      if i ∈ τ.1 then (genBallotDist R M τ).toReal else 0)
      (fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) (Finset.mem_univ σ)
  exact stoppingWeight_iterateSuccession_le hR hstoch hstar htot hment_i

-- ## Mention-flow uniqueness, maxEntropy preservation, and Theorem thm:stopping-weights

/-- Uniqueness of mention-flow solutions: if `M` is row-stochastic with strictly positive stopping
weights `M (some i) none > 0`, then any two solutions `u, v : C → ℝ` to the mention-flow
equations `w_j = m_{⋆ j} + ∑_i w_i m_{ij}` coincide. -/
theorem stationary_mention_flow_unique [Fintype C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hstop : ∀ i : C, 0 < M (some i) none) {u v : C → ℝ}
    (hu : ∀ j : C, u j = M none (some j) + ∑ i : C, u i * M (some i) (some j))
    (hv : ∀ j : C, v j = M none (some j) + ∑ i : C, v i * M (some i) (some j)) : u = v := by
  by_cases hne : Nonempty C; swap; · ext i; exact False.elim (hne ⟨i⟩)
  let ε := Finset.univ.inf' Finset.univ_nonempty (fun i : C ↦ M (some i) none)
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hstop i
  let d : C → ℝ := fun i ↦ u i - v i
  have hd_eq (j : C) : d j = ∑ i : C, d i * M (some i) (some j) := by
    dsimp only [d]; rw [hu j, hv j, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (sub_mul (u i) (v i) _).symm
  have hnorm_le : ∑ j : C, |d j| ≤ (∑ i : C, |d i|) * (1 - ε) := by
    refine ((Finset.sum_le_sum fun j _ ↦ by
      rw [hd_eq j]; exact Finset.abs_sum_le_sum_abs _ _).trans_eq Finset.sum_comm).trans
      ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (Finset.sum_mul _ _ _).symm)
    simp_rw [abs_mul, abs_of_nonneg (hstoch.1 _ _), ← Finset.mul_sum]
    have hrow := hstoch.2 (some i); rw [Fintype.sum_option] at hrow
    have hεi : ε ≤ M (some i) none := Finset.inf'_le _ (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hnn : 0 ≤ ∑ i : C, |d i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg (d i)).mp (by nlinarith)
  ext i; exact sub_eq_zero.mp (abs_eq_zero.mp (hz i (Finset.mem_univ i)))

/-- Any ballot distribution `ν` with positive mentions and `distSuccessionMatrix ν = M` (where
`M` is row-stochastic with positive stopping weights) has the same candidate mention frequencies
as any solution `u` to the mention-flow recurrence `u_j = m_{⋆ j} + ∑_i u_i m_{ij}`. -/
theorem distMentionFreq_eq_of_mention_flow [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hstop : ∀ i : C, 0 < M (some i) none) {ν : BallotDist C}
    (hment : HasPositiveMentions ν) (hM : distSuccessionMatrix ν = M) {u : C → ℝ}
    (hu : ∀ j : C, u j = M none (some j) + ∑ i : C, u i * M (some i) (some j)) :
    distMentionFreq ν = u := by
  refine stationary_mention_flow_unique hstoch hstop (fun j ↦ ?_) hu
  have hsum := sum_distPairFreq_some_right ν j; rw [Fintype.sum_option] at hsum
  rw [← hsum, show distPairFreq ν none (some j) = M none (some j) by
    simpa [distSuccessionMatrix_apply] using congrFun (congrFun hM none) (some j)]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ by
    have e := congrFun (congrFun hM (some i)) (some j)
    simp only [distSuccessionMatrix_apply, distExtMentionFreq_some] at e
    rw [← e, mul_div_cancel₀ _ ((hasPositiveMentions_iff ν).mp hment i).ne'])

/-- Expected ballot length under any ballot distribution equals the sum of its candidate mention
probabilities. -/
lemma distAvgLength_eq_sum_distMentionFreq [Fintype C] [DecidableEq C] (ν : BallotDist C) :
    distAvgLength ν = ∑ i : C, distMentionFreq ν i := by
  simp only [distAvgLength_def, distMentionFreq_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [show (σ.1.length : ℝ) = ∑ i : C, if i ∈ σ.1 then (1 : ℝ) else 0 by
      rw [← List.toFinset_card_of_nodup σ.2.1, show σ.1.toFinset =
          Finset.univ.filter (fun i : C ↦ i ∈ σ.1) from by ext; simp,
        Finset.card_filter, Nat.cast_sum]; simp, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring

private lemma card_filter_eq_sum_count [Fintype C] [DecidableEq C]
    (P : Profile C) (Q : NonemptyBallot C → Prop) [DecidablePred Q] :
    (P.filter Q).card = ∑ σ : NonemptyBallot C, if Q σ then P.count σ else 0 := by
  induction P using Multiset.induction_on with
  | empty => simp
  | @cons τ R ih =>
    rw [Multiset.filter_cons]; split_ifs with hQ <;>
      simp only [Multiset.card_add, Multiset.card_singleton, zero_add, ih]
    · rw [show (fun σ ↦ if Q σ then (τ ::ₘ R).count σ else 0) = fun σ ↦
          (if Q σ then R.count σ else 0) + (if σ = τ then 1 else 0) from by
        ext σ; rw [Multiset.count_cons]; by_cases h : σ = τ <;> simp [h, hQ],
        Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ τ]; simp [Nat.add_comm]
    · exact Finset.sum_congr rfl fun σ _ ↦ by
        rw [Multiset.count_cons]; by_cases h : σ = τ <;> simp [h, hQ]

private noncomputable def empBallotDist [Fintype C] [DecidableEq C]
    (P : Profile C) (hP : P ≠ 0) : BallotDist C :=
  PMF.ofFintype
    (fun σ : NonemptyBallot C ↦ ENNReal.ofReal ((P.count σ : ℝ) / (Multiset.card P : ℝ))) (by
      have hcard_pos : (0 : ℝ) < Multiset.card P := Nat.cast_pos.mpr (Multiset.card_pos.mpr hP)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ← Finset.sum_div,
        ← Nat.cast_sum, show (∑ σ : NonemptyBallot C, P.count σ) = Multiset.card P by simp,
        div_self hcard_pos.ne', ENNReal.ofReal_one])

private lemma empBallotDist_mem_and_mentionFreq [Fintype C] [DecidableEq C]
    {P : Profile C} (hP : P ≠ 0) (hment : ∀ i : C, ∃ σ ∈ P, i ∈ σ.1) :
    empBallotDist P hP ∈ maxEntropyFeasible (successionMatrix P) ∧
      ∀ i : C, distMentionFreq (empBallotDist P hP) i = mentionFreq P i := by
  let ν := empBallotDist P hP
  have hcard_pos : (0 : ℝ) < Multiset.card P := Nat.cast_pos.mpr (Multiset.card_pos.mpr hP)
  have htoReal (σ) : (ν σ).toReal = (P.count σ : ℝ) / (Multiset.card P : ℝ) := by
    dsimp only [ν, empBallotDist]; rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (by positivity)]
  have hsum_q (Q : NonemptyBallot C → Prop) [DecidablePred Q] :
      (∑ σ : NonemptyBallot C, if Q σ then (ν σ).toReal else 0) =
        ((P.filter Q).card : ℝ) / (Multiset.card P : ℝ) := by
    rw [card_filter_eq_sum_count P Q, Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [htoReal]; split_ifs <;> simp
  have hfreq (i : C) : distMentionFreq ν i = mentionFreq P i := by
    rw [distMentionFreq_def, mentionFreq_def, mentionCount_def, hsum_q]
  have hpair (x y : Option C) : distPairFreq ν x y = pairFreq P x y := by
    rw [distPairFreq_def, pairFreq_def, pairCount_def, hsum_q]
  refine ⟨(mem_maxEntropyFeasible_iff _ ν).mpr ⟨(hasPositiveMentions_iff ν).mpr fun i ↦ ?_,
    ?_⟩, hfreq⟩
  · obtain ⟨σ, hσ, hi⟩ := hment i; rw [hfreq, mentionFreq_def]
    exact div_pos (Nat.cast_pos.mpr (mentionCount_pos_of_mem hσ hi)) hcard_pos
  · ext x y; rw [distSuccessionMatrix_apply, hpair]; cases x with
    | none => rw [distExtMentionFreq_none, div_one, successionMatrix_none]
    | some i => rw [distExtMentionFreq_some, hfreq, successionMatrix_some, mentionFreq_def,
        pairFreq_def]; exact div_div_div_cancel_right₀ hcard_pos.ne' _ _

/-- For any nonempty profile `P` in which every candidate is ranked at least once, the
empirical ballot distribution witnesses that `maxEntropyFeasible (successionMatrix P)` is
nonempty. -/
theorem maxEntropyFeasible_successionMatrix_nonempty [Fintype C] [DecidableEq C]
    {P : Profile C} (hP : P ≠ 0) (hment : ∀ i : C, ∃ σ ∈ P, i ∈ σ.1) :
    (maxEntropyFeasible (successionMatrix P)).Nonempty :=
  ⟨empBallotDist P hP, (empBallotDist_mem_and_mentionFreq hP hment).1⟩

/-- Any positive-mention ballot distribution `ν` with `distSuccessionMatrix ν = successionMatrix P`
has the same candidate mention frequencies and expected ballot length as `P`, provided every
candidate in `P` is mentioned. -/
theorem distMentionFreq_and_distAvgLength_eq_profile [Fintype C] [DecidableEq C]
    {P : Profile C} (hP : P ≠ 0) (hment : ∀ i : C, ∃ σ ∈ P, i ∈ σ.1) {ν : BallotDist C}
    (hν_ment : HasPositiveMentions ν) (hν_M : distSuccessionMatrix ν = successionMatrix P) :
    (∀ i : C, distMentionFreq ν i = mentionFreq P i) ∧ distAvgLength ν = avgBallotLength P := by
  obtain ⟨hemp_mem, hemp_freq⟩ := empBallotDist_mem_and_mentionFreq hP hment
  have hfreq (i : C) : distMentionFreq ν i = mentionFreq P i :=
    (distMentionFreq_eq_of_mem_maxEntropyFeasible hemp_mem
      ((mem_maxEntropyFeasible_iff _ _).mpr ⟨hν_ment, hν_M⟩) i).trans (hemp_freq i)
  have hlen : avgBallotLength P = ∑ i : C, mentionFreq P i := by
    simp_rw [mentionFreq_def, avgBallotLength_def, ← Finset.sum_div, ← Nat.cast_sum,
      sum_mentionCount_eq_sum_length]; simp
  refine ⟨hfreq, ?_⟩
  rw [distAvgLength_eq_sum_distMentionFreq, hlen]
  exact Finset.sum_congr rfl fun i _ ↦ hfreq i

/-- **Maximum-entropy preservation** (Section 4.2, `thm:stopping-weights` and Table
`tab:ballot-stats`): for any nonempty profile `P` where every candidate is mentioned,
`genBallotDist .maxEntropy (successionMatrix P)` preserves all mention frequencies, expected
ballot length, and stopping weights. -/
theorem maxEntropy_preserves_mentionFreq_and_avgLength [Fintype C] [DecidableEq C] [Nonempty C]
    {P : Profile C} (hP : P ≠ 0) (hment : ∀ i : C, ∃ σ ∈ P, i ∈ σ.1) :
    let ν := genBallotDist .maxEntropy (successionMatrix P)
    (∀ i : C, distMentionFreq ν i = mentionFreq P i) ∧ distAvgLength ν = avgBallotLength P ∧
    (∀ i : C, stoppingWeight (iterateSuccession .maxEntropy (successionMatrix P)) i =
      stoppingWeight (successionMatrix P) i) := by
  have hne := maxEntropyFeasible_successionMatrix_nonempty hP hment
  have hmem := (mem_maxEntropyFeasible_iff (successionMatrix P) (genBallotDist .maxEntropy _)).mp
    (by rw [genBallotDist_maxEntropy]; exact maxEntropyDist_mem hne)
  obtain ⟨hfreq, hlen⟩ :=
    distMentionFreq_and_distAvgLength_eq_profile hP hment hmem.1 hmem.2
  exact ⟨hfreq, hlen, fun _ ↦ by rw [iterateSuccession_maxEntropy hne]⟩

/-- **Theorem `thm:stopping-weights`** (Section 4.2, L445–447 & Table `tab:ballot-stats`):
for any nonempty full-circulation profile `P` with succession matrix `M = successionMatrix P`:
1) under `terminate`, `keepFirst`, or `lerw`, expected ballot length strictly decreases and every
   candidate's stopping weight strictly increases;
2) under `reject` or `sarw`, every candidate's stopping weight strictly increases;
3) under `maxEntropy`, mention frequencies, expected ballot length, and stopping weights are
   all exactly preserved. -/
theorem full_circulation_ballot_statistics [Fintype C] [DecidableEq C] [Nonempty C]
    {P : Profile C} (hP : P ≠ 0) (hfull : IsFullCirculation P) :
    let M := successionMatrix P
    (∀ {R : GenerationRule}, (R = .terminate ∨ R = .keepFirst ∨ R = .lerw) →
      distAvgLength (genBallotDist R M) < avgBallotLength P ∧
      ∀ i : C, stoppingWeight M i < stoppingWeight (iterateSuccession R M) i) ∧
    (∀ {R : GenerationRule}, (R = .reject ∨ R = .sarw) →
      ∀ i : C, stoppingWeight M i < stoppingWeight (iterateSuccession R M) i) ∧
    ((∀ i : C, distMentionFreq (genBallotDist .maxEntropy M) i = mentionFreq P i) ∧
      distAvgLength (genBallotDist .maxEntropy M) = avgBallotLength P ∧
      ∀ i : C, stoppingWeight (iterateSuccession .maxEntropy M) i = stoppingWeight M i) := by
  have hfull' := (isFullCirculation_iff P).mp hfull
  have hment : ∀ i : C, ∃ σ ∈ P, i ∈ σ.1 := fun i ↦ by
    have hpos := hfull'.2.1 i; rw [successionMatrix_some] at hpos
    exact (mentionCount_pos_iff P i).mp (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hpos)
  have hstoch := isStochasticMatrix_successionMatrix hP hment
  have htwo := isTwoSided_of_isFullCirculation hfull; have hstar := successionMatrix_none_none P
  have hnot_ord : ¬ IsOrderedProfile P := fun hord ↦
    ((isAcyclicMatrix_iff _).mp ((isOrderedProfile_iff_isAcyclicMatrix P).mp hord))
      ((hasCandidateCycle_iff _).mpr ⟨Classical.arbitrary C, hfull'.2.2 _⟩)
  refine ⟨fun {R} hR ↦ ⟨ballot_shrinking_of_not_isOrderedProfile hR hP hment hnot_ord,
      fun i ↦ stoppingWeight_iterateSuccession_lt (by rcases hR with rfl | rfl | rfl <;> decide)
        hstoch htwo hstar (hfull'.2.2 i)⟩,
    fun {R} hR i ↦ stoppingWeight_iterateSuccession_lt (by rcases hR with rfl | rfl <;> decide)
      hstoch htwo hstar (hfull'.2.2 i),
    maxEntropy_preserves_mentionFreq_and_avgLength hP hment⟩

/-- **Table `tab:ballot-stats` (length non-preservation)** (Section 4.2 & Appendix B,
Examples 1–2): under `reject` and `sarw`, expected generated ballot length need not be preserved
and can strictly exceed the original profile's average ballot length. -/
theorem ballot_length_not_preserved_reject_and_sarw :
    avgBallotLength appendixB1Profile <
      distAvgLength (genBallotDist .reject (successionMatrix appendixB1Profile)) ∧
    avgBallotLength appendixB2Profile <
      distAvgLength (genBallotDist .sarw (successionMatrix appendixB2Profile)) :=
  ⟨reject_ballot_length_can_increase.2.2, sarw_ballot_length_can_increase.2.2⟩

end Papers.arxiv_2610_33035

end
