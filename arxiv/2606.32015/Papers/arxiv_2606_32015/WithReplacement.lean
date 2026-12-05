module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Dylan King, Clayton Mizgerd,
   "The online monotone array completion problem", arXiv:2606.32015 (v1),
   https://arxiv.org/abs/2606.32015. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2606_32015.PatienceSorting

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.List.FinRange
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.InfinitePi

/-!
# Online Monotone Array Completion: With-Replacement Upper Bound

Formalization of the probabilistic analysis of the with-replacement truncated patience-sorting
strategy $S'_r$ and the $O(n \sqrt{\log n})$ upper bound for the with-replacement online monotone
array completion problem:

- One-block failure bound via rank-permutation symmetry of continuous i.i.d. arrivals in $I_j$
  and permutation $\mathrm{LIS}$ counting.
- One-phase failure bound via multiplicative lower-tail Chernoff concentration for binomial hits
  and factorial decay.
- Fresh-phase conditional monotonicity from suffix monotonicity of truncated patience sorting and
  independence of future arrivals.
- Multi-phase geometric decay, tail-sum expectation bound $\mathbb{E}[\tau_{S_{\mathrm{rep}}^{(n)}}]
  = O(n \sqrt{\log n})$, $v_n^{\mathrm{rep}} = O(n \sqrt{\log n})$, and polynomial high-probability
  tail bounds.

## Main declarations

- `Papers.arxiv_2606_32015.repBlockHitCount`, `Papers.arxiv_2606_32015.repBlockUnfinished`,
  `Papers.arxiv_2606_32015.one_block_unfinished_prob_le`: one-block failure probability bound.
- `Papers.arxiv_2606_32015.repPhaseHits`, `Papers.arxiv_2606_32015.repPhaseSteps`,
  `Papers.arxiv_2606_32015.one_phase_block_unfinished_prob_le`,
  `Papers.arxiv_2606_32015.one_phase_any_unfinished_prob_le`: one-phase block and global failure
  probability bounds.
- `Papers.arxiv_2606_32015.condExp_indicator_repBlockUnfinished_le`: conditional fresh-phase
  monotonicity bound given past sample history.
- `Papers.arxiv_2606_32015.repUpperParam`, `Papers.arxiv_2606_32015.repUpperStrategy`,
  `Papers.arxiv_2606_32015.repUpperStrategy_phase_tail_le`,
  `Papers.arxiv_2606_32015.repExpectedTime_repUpperStrategy_le`,
  `Papers.arxiv_2606_32015.eventually_repExpectedTime_repUpperStrategy_le`,
  `Papers.arxiv_2606_32015.repExpectedTime_repUpperStrategy_isBigO`,
  `Papers.arxiv_2606_32015.eventually_optimalRepValue_le`,
  `Papers.arxiv_2606_32015.optimalRepValue_isBigO`,
  `Papers.arxiv_2606_32015.hp_replacement_upper_bound`,
  `Papers.arxiv_2606_32015.hp_replacement_upper_bound_prod`: expected and high-probability
  $O(n \sqrt{\log n})$ upper bounds for $S_{\mathrm{rep}}^{(n)}$ and $v_n^{\mathrm{rep}}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.32015v1`, Section 1.1,
lines 244–259, and Section 4, lines 1551–1771):

- Lemma: `repBlockHitCount`, `repBlockUnfinished`,
  `one_block_unfinished_prob_le`.
- Lemma: `repPhaseHits`, `repPhaseSteps`,
  `one_phase_block_unfinished_prob_le`, `one_phase_any_unfinished_prob_le`.
- Lemma: `condExp_indicator_repBlockUnfinished_le`.
- Theorem: `repUpperParam`, `repUpperStrategy`,
  `repUpperStrategy_phase_tail_le`, `repExpectedTime_repUpperStrategy_le`,
  `eventually_repExpectedTime_repUpperStrategy_le`, `repExpectedTime_repUpperStrategy_isBigO`,
  `eventually_optimalRepValue_le`, `optimalRepValue_isBigO`, `hp_replacement_upper_bound`,
  `hp_replacement_upper_bound_prod`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2606_32015

/-! ### One-Block Failure Estimate -/

section OneBlockFailure

/-- Number of samples among the first `T` arrivals of `seq` that fall in
`repBlockInterval n r j`. -/
noncomputable def repBlockHitCount (n r : ℕ) (j : Fin (repBlockCount n r))
    (seq : ℕ → ℝ) (T : ℕ) : ℕ :=
  (blockFilteredSeq n r j seq T).length

lemma repBlockHitCount_def (n r : ℕ) (j : Fin (repBlockCount n r)) (seq : ℕ → ℝ) (T : ℕ) :
    repBlockHitCount n r j seq T = (blockFilteredSeq n r j seq T).length := rfl

/-- Predicate asserting that block `B_j` has at least one empty (`none`) coordinate in `a`. -/
def repBlockUnfinished (n r : ℕ) (j : Fin (repBlockCount n r)) (a : PartialArray n) : Prop :=
  ∃ i : Fin n, repBlockOffset n r j ≤ i.val ∧
    i.val < repBlockOffset n r j + repBlockSize n r j ∧ a.entries i = none

lemma repBlockUnfinished_def (n r : ℕ) (j : Fin (repBlockCount n r)) (a : PartialArray n) :
    repBlockUnfinished n r j a =
      (∃ i : Fin n, repBlockOffset n r j ≤ i.val ∧
        i.val < repBlockOffset n r j + repBlockSize n r j ∧ a.entries i = none) := rfl

lemma repBlockUnfinished_iff (n r : ℕ) (j : Fin (repBlockCount n r)) (a : PartialArray n) :
    repBlockUnfinished n r j a ↔
      ∃ i : Fin n, repBlockOffset n r j ≤ i.val ∧
        i.val < repBlockOffset n r j + repBlockSize n r j ∧ a.entries i = none := Iff.rfl

private lemma measurableSet_repBlockUnfinished (n r : ℕ) (j : Fin (repBlockCount n r)) :
    MeasurableSet {a : PartialArray n | repBlockUnfinished n r j a} := by
  have ha := PartialArray.measurable_toBoolReal (n := n)
  have heq : {a : PartialArray n | repBlockUnfinished n r j a} =
      ⋃ i ∈ Finset.univ.filter (fun i : Fin n ↦
        repBlockOffset n r j ≤ i.val ∧ i.val < repBlockOffset n r j + repBlockSize n r j),
        (fun a : PartialArray n ↦ (a.entries i).isSome) ⁻¹' {false} := by
    ext a
    simp only [mem_ofPred_eq, repBlockUnfinished_iff, mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_preimage, mem_singleton_iff, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none]
    exact exists_congr fun _ ↦
      ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun i _ ↦ ?_
  exact (measurable_fst.comp ((measurable_pi_apply i).comp ha)) (measurableSet_singleton false)

private lemma repBlockUnfinished_repStateSeq_iff {n r : ℕ} (hr : 1 ≤ r) (hrn : r ^ 2 ≤ n)
    (seq : ℕ → ℝ) (t : ℕ) (hseq : ∀ s < t, seq s ∈ Icc (0 : ℝ) 1)
    (j : Fin (repBlockCount n r)) :
    repBlockUnfinished n r j (repStateSeq (repPatienceStrategy n r).toStrategy t () seq) ↔
      (patienceListTrunc (repBlockSize n r j) (blockFilteredSeq n r j seq t)).length <
        repBlockSize n r j := by
  let F : Finset (Fin (repBlockSize n r j)) :=
    Finset.univ.filter fun ℓ : Fin (repBlockSize n r j) ↦
      ((repStateSeq (repPatienceStrategy n r).toStrategy t () seq).entries
        (repBlockCoord hr hrn j ℓ.val ℓ.isLt)).isSome
  have hlt_iff : F.card < repBlockSize n r j ↔ F ≠ Finset.univ := by
    have huniv : (Finset.univ : Finset (Fin (repBlockSize n r j))).card = repBlockSize n r j :=
      Finset.card_fin _
    exact ⟨fun hlt heq ↦ by rw [heq, huniv] at hlt; exact lt_irrefl _ hlt,
      fun hne ↦ (Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ F, hne⟩)).trans_eq huniv⟩
  rw [← repStateSeq_block_filledCount hr hrn seq t hseq j]
  refine Iff.trans ?_ hlt_iff.symm
  constructor
  · rintro ⟨i, hi1, hi2, hnone⟩ heq
    let ℓ : Fin (repBlockSize n r j) := ⟨i.val - repBlockOffset n r j, by omega⟩
    have hcoord : repBlockCoord hr hrn j ℓ.val ℓ.isLt = i := by
      ext; change repBlockOffset n r j + (i.val - repBlockOffset n r j) = i.val; omega
    have hmem : ℓ ∈ F := heq ▸ Finset.mem_univ ℓ
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, hcoord, hnone] at hmem
    simp at hmem
  · intro hne
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin (repBlockSize n r j), ℓ ∉ F := by
      by_contra hnot; push Not at hnot; exact hne (Finset.eq_univ_iff_forall.mpr hnot)
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true,
      Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hℓ
    exact ⟨repBlockCoord hr hrn j ℓ.val ℓ.isLt, Nat.le_add_right _ _, Nat.add_lt_add_left ℓ.isLt _,
      hℓ⟩

private lemma exists_repBlock_of_fin {n r : ℕ} (hr : 1 ≤ r) (hrn : r ^ 2 ≤ n) (i : Fin n) :
    ∃ j : Fin (repBlockCount n r),
      repBlockOffset n r j ≤ i.val ∧ i.val < repBlockOffset n r j + repBlockSize n r j := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (n_pos_of_sq_le hr hrn)
  have hmem : (i.val : ℝ) / n ∈ ⋃ j : Fin (repBlockCount n r), repBlockInterval n r j := by
    rw [iUnion_repBlockInterval_eq_Icc hr hrn]
    exact ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast i.isLt.le)⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
  refine ⟨j, ?_, ?_⟩
  · have hlo : (repBlockOffset n r j : ℝ) / n ≤ (i.val : ℝ) / n := by
      rw [repBlockInterval_def] at hj; split_ifs at hj <;> exact hj.1
    exact_mod_cast (div_le_div_iff_of_pos_right hn_pos).mp hlo
  · rw [repBlockInterval_def] at hj
    split_ifs at hj with hlt
    · exact_mod_cast (div_lt_div_iff_of_pos_right hn_pos).mp hj.2
    · have hlast : j.val + 1 = repBlockCount n r := by have := j.isLt; omega
      rw [repBlockOffset_add_repBlockSize_eq_of_last hr hrn hlast]; exact i.isLt

private lemma repBlockUnfinished_of_lt_repCompletionTime {n r : ℕ} (hr : 1 ≤ r) (hrn : r ^ 2 ≤ n)
    {t : ℕ} {seq : ℕ → ℝ}
    (ht : (t : ℕ∞) < repCompletionTime (repPatienceStrategy n r).toStrategy ((), seq)) :
    ∃ j : Fin (repBlockCount n r),
      repBlockUnfinished n r j (repStateSeq (repPatienceStrategy n r).toStrategy t () seq) := by
  have hnot : ¬ (repStateSeq (repPatienceStrategy n r).toStrategy t () seq).isComplete := by
    rw [← not_le, repCompletionTime_le_iff (repPatienceStrategy n r).toStrategy ((), seq) t] at ht
    exact ht
  rw [PartialArray.isComplete_iff_forall_ne_none] at hnot
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  obtain ⟨j, hj1, hj2⟩ := exists_repBlock_of_fin hr hrn i
  exact ⟨j, i, hj1, hj2, hi⟩

private noncomputable def histFilteredList (n r : ℕ) (j : Fin (repBlockCount n r))
    {T : ℕ} (x : Fin T → ℝ) : List ℝ := by
  classical
  exact ((List.finRange T).filter (fun t ↦ decide (x t ∈ repBlockInterval n r j))).map x

private lemma finRange_succ_eq_append (T : ℕ) :
    List.finRange (T + 1) = (List.finRange T).map Fin.castSucc ++ [Fin.last T] := by
  have h1 : List.finRange (T + 1) = List.ofFn (id : Fin (T + 1) → Fin (T + 1)) :=
    (List.ofFn_id (T + 1)).symm
  rw [h1, List.ofFn_succ', List.concat_eq_append, ← List.ofFn_eq_map]; rfl

private lemma blockFilteredSeq_eq_histFilteredList (n r : ℕ) (j : Fin (repBlockCount n r))
    (seq : ℕ → ℝ) (T : ℕ) :
    blockFilteredSeq n r j seq T = histFilteredList n r j (prefixHist T seq) := by
  classical
  induction T with
  | zero => simp [histFilteredList]
  | succ T ih =>
    rw [blockFilteredSeq_succ, ih]
    simp only [histFilteredList, finRange_succ_eq_append, List.filter_append, List.map_append,
      List.filter_map, List.map_map, Function.comp_def, List.filter_cons, List.filter_nil]
    have h1 : (List.filter
        (fun t : Fin T ↦ decide (prefixHist (T + 1) seq t.castSucc ∈ repBlockInterval n r j))
        (List.finRange T)).map (fun t : Fin T ↦ prefixHist (T + 1) seq t.castSucc) =
        (List.filter (fun t : Fin T ↦ decide (prefixHist T seq t ∈ repBlockInterval n r j))
          (List.finRange T)).map (prefixHist T seq) := by congr 1
    rw [h1]
    by_cases hmem : seq T ∈ repBlockInterval n r j <;> simp [hmem, prefixHist_apply]

private noncomputable def hitFinset (n r : ℕ) (j : Fin (repBlockCount n r))
    {T : ℕ} (x : Fin T → ℝ) : Finset (Fin T) := by
  classical
  exact Finset.univ.filter (fun t : Fin T ↦ x t ∈ repBlockInterval n r j)

private lemma length_histFilteredList_eq_card_hitFinset (n r : ℕ) (j : Fin (repBlockCount n r))
    {T : ℕ} (x : Fin T → ℝ) :
    (histFilteredList n r j x).length = (hitFinset n r j x).card := by
  classical
  simp only [histFilteredList, List.length_map]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange T).filter _)]
  congr 1; ext t; simp [hitFinset]

private lemma length_take_filter_finRange {T K : ℕ} (S : Finset (Fin T)) (hS : K ≤ S.card) :
    (((List.finRange T).filter (fun t ↦ decide (t ∈ S))).take K).length = K := by
  classical
  rw [List.length_take, ← List.toFinset_card_of_nodup ((List.nodup_finRange T).filter _),
    show ((List.finRange T).filter (fun t ↦ decide (t ∈ S))).toFinset = S from by ext t; simp]
  exact Nat.min_eq_left hS

private noncomputable def kthIndex {T K : ℕ} (S : Finset (Fin T)) (hS : K ≤ S.card)
    (m : Fin K) : Fin T := by
  classical
  exact (((List.finRange T).filter (fun t ↦ decide (t ∈ S))).take K)[m.val]'(by
    rw [length_take_filter_finRange S hS]; exact m.isLt)

private lemma kthIndex_strictMono {T K : ℕ} (S : Finset (Fin T)) (hS : K ≤ S.card) :
    StrictMono (kthIndex S hS) := by
  classical
  have hpw_fr : (List.finRange T).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦ by simpa using hij
  have hpw : (((List.finRange T).filter (fun t ↦ decide (t ∈ S))).take K).Pairwise (· < ·) :=
    hpw_fr.sublist ((List.take_sublist _ _).trans List.filter_sublist)
  exact fun a b hab ↦ (List.pairwise_iff_getElem.mp hpw) a.val b.val _ _ hab

private lemma kthIndex_mem {T K : ℕ} (S : Finset (Fin T)) (hS : K ≤ S.card) (m : Fin K) :
    kthIndex S hS m ∈ S := by
  classical
  have hmem := List.getElem_mem (by rw [length_take_filter_finRange S hS]; exact m.isLt :
    m.val < (((List.finRange T).filter (fun t ↦ decide (t ∈ S))).take K).length)
  have hsub := List.take_subset K ((List.finRange T).filter (fun t ↦ decide (t ∈ S))) hmem
  exact of_decide_eq_true (List.mem_filter.mp hsub).2

private lemma take_histFilteredList_eq_ofFn (n r : ℕ) (j : Fin (repBlockCount n r))
    {T K : ℕ} (x : Fin T → ℝ) (hS : K ≤ (hitFinset n r j x).card) :
    (histFilteredList n r j x).take K =
      List.ofFn (fun m : Fin K ↦ x (kthIndex (hitFinset n r j x) hS m)) := by
  classical
  have hfilt : (List.finRange T).filter (fun t ↦ decide (x t ∈ repBlockInterval n r j)) =
      (List.finRange T).filter (fun t ↦ decide (t ∈ hitFinset n r j x)) := by
    congr 1; funext t; simp [hitFinset]
  have hlen := length_take_filter_finRange (hitFinset n r j x) hS
  simp only [histFilteredList, hfilt, ← List.map_take]
  refine List.ext_getElem (by rw [List.length_map, hlen, List.length_ofFn]) fun i hi _ ↦ ?_
  simp [kthIndex]

private lemma sublist_ofFn_comp_of_strictMono {K s : ℕ} (y : Fin K → ℝ)
    {idx : Fin s → Fin K} (hidx : StrictMono idx) :
    List.Sublist (List.ofFn (y ∘ idx)) (List.ofFn y) := by
  let fn : ℕ → ℕ := fun i ↦ if h : i < s then (idx ⟨i, h⟩).val else K + i
  have hfn : StrictMono fn := fun a b hab ↦ by
    dsimp only [fn]; split_ifs with ha hb hb
    · exact hidx (Fin.mk_lt_mk.mpr hab)
    · exact (idx ⟨a, ha⟩).isLt.trans_le (Nat.le_add_right K b)
    · omega
    · omega
  rw [List.sublist_iff_exists_orderEmbedding_getElem?_eq]
  refine ⟨OrderEmbedding.ofStrictMono fn hfn, fun i ↦ ?_⟩; rw [OrderEmbedding.coe_ofStrictMono]
  by_cases hi : i < s
  · rw [show fn i = (idx ⟨i, hi⟩).val from by simp [fn, hi],
      List.getElem?_eq_getElem (by simp [List.length_ofFn, hi]),
      List.getElem?_eq_getElem (by simp [List.length_ofFn])]; simp
  · rw [List.getElem?_eq_none (by simp only [List.length_ofFn]; exact not_lt.mp hi),
      List.getElem?_eq_none (by simp [List.length_ofFn, show K ≤ fn i from by simp [fn, hi]])]

private lemma measurableSet_listLIS_ofFn_lt (K s : ℕ) :
    MeasurableSet {y : Fin K → ℝ | listLIS (List.ofFn y) < s} := by
  have heq : {y : Fin K → ℝ | s ≤ listLIS (List.ofFn y)} =
      ⋃ idx ∈ (Finset.univ.filter fun idx : Fin s → Fin K ↦
        ∀ a b : Fin s, a < b → idx a < idx b),
        ⋂ a : Fin s, ⋂ b : Fin s, ⋂ (_ : a < b), {y : Fin K → ℝ | y (idx a) < y (idx b)} := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_iInter, exists_prop]
    constructor
    · intro hs
      obtain ⟨sub, hsub, hp, hlen⟩ := exists_sublist_length_eq_listLIS (List.ofFn y)
      obtain ⟨g, hg⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.mp hsub
      have hg_lt : ∀ i : Fin sub.length, g i.val < K := fun i ↦ by
        have h1 := hg i.val; rw [List.getElem?_eq_getElem i.isLt] at h1
        simpa [List.length_ofFn] using (List.getElem?_eq_some_iff.mp h1.symm).1
      have hsub_eq : sub = List.ofFn (fun i : Fin sub.length ↦ y ⟨g i.val, hg_lt i⟩) := by
        refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
        have hs' := (hg i).symm.trans (List.getElem?_eq_getElem hi)
        rw [List.getElem?_eq_getElem (by simp [List.length_ofFn, hg_lt ⟨i, hi⟩]),
          List.getElem_ofFn, Option.some.injEq] at hs'
        simpa using hs'.symm
      rw [hsub_eq, List.pairwise_ofFn] at hp
      refine ⟨fun a : Fin s ↦ ⟨g a.val, hg_lt ⟨a.val, a.isLt.trans_le (hlen ▸ hs)⟩⟩,
        fun _ _ hab ↦ Fin.mk_lt_mk.mpr (g.strictMono hab),
        fun a b hab ↦ @hp ⟨a.val, a.isLt.trans_le (hlen ▸ hs)⟩
          ⟨b.val, b.isLt.trans_le (hlen ▸ hs)⟩ (Fin.mk_lt_mk.mpr hab)⟩
    · rintro ⟨idx, hidx, hy⟩
      simpa [List.length_ofFn] using length_le_listLIS
        (sublist_ofFn_comp_of_strictMono y hidx) (List.pairwise_ofFn.mpr hy)
  rw [show {y : Fin K → ℝ | listLIS (List.ofFn y) < s} =
      {y : Fin K → ℝ | s ≤ listLIS (List.ofFn y)}ᶜ by ext; simp, heq]
  refine (Finset.measurableSet_biUnion _ fun idx _ ↦ ?_).compl
  exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (measurable_pi_apply (idx a)) (measurable_pi_apply (idx b))

private lemma measurable_tupleSort_fin {K : ℕ} [MeasurableSpace (Equiv.Perm (Fin K))] :
    Measurable (Tuple.sort : (Fin K → ℝ) → Equiv.Perm (Fin K)) := by
  intro s _; rw [← biUnion_of_singleton s, preimage_iUnion₂]
  refine MeasurableSet.biUnion (to_countable s) fun σ _ ↦ ?_
  rw [show Tuple.sort ⁻¹' ({σ} : Set (Equiv.Perm (Fin K))) =
      (⋂ i : Fin K, ⋂ j : Fin K, ⋂ (_ : i ≤ j), {f : Fin K → ℝ | f (σ i) ≤ f (σ j)}) ∩
      (⋂ i : Fin K, ⋂ j : Fin K, ⋂ (_ : i ≤ j),
        ({f : Fin K → ℝ | f (σ i) = f (σ j)}ᶜ ∪ {f : Fin K → ℝ | σ i ≤ σ j})) by
    ext f
    simp [eq_comm (a := Tuple.sort f), Tuple.eq_sort_iff, Monotone, IsStable, imp_iff_not_or]]
  exact (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_le (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_eq_fun (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))).compl.union
        (MeasurableSet.const _))

private lemma eq_uniformMeasure_of_singleton_eq {K : ℕ} [MeasurableSpace (Equiv.Perm (Fin K))]
    [MeasurableSingletonClass (Equiv.Perm (Fin K))]
    (ν : Measure (Equiv.Perm (Fin K))) [IsProbabilityMeasure ν]
    (hν : ∀ σ : Equiv.Perm (Fin K), ν {σ} = ν {1}) :
    ν = Equiv.Perm.uniformMeasure (Fin K) := by
  have huniv : (K.factorial : ℝ≥0∞) * ν {1} = 1 := by
    simpa [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype, smul_apply, hν,
      Fintype.card_perm, Fintype.card_fin] using
      congrArg (fun μ : Measure (Equiv.Perm (Fin K)) ↦ μ univ) ν.sum_smul_dirac
  have h1 : ν {1} = (K.factorial : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.inv_mul_cancel_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K))
      (ENNReal.natCast_ne_top K.factorial) (b := ν {1}), huniv, mul_one]
  rw [← ν.sum_smul_dirac, ← (Equiv.Perm.uniformMeasure (Fin K)).sum_smul_dirac]
  simp_rw [hν, h1, Equiv.Perm.uniformMeasure_singleton, Fintype.card_fin]

private lemma ae_injective_pi {K : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] :
    ∀ᵐ y ∂(Measure.pi fun _ : Fin K ↦ ν), Function.Injective y := by
  rw [← Measure.infinitePi_eq_pi]
  refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ _ ↦ hij
  · exact (TauCeti.Probability.ae_eval_ne_eval_infinitePi (fun _ : Fin K ↦ ν) hij).mono
      fun _ hne heq ↦ absurd heq hne

private lemma map_inv_tupleSort_eq_uniformMeasure {K : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin K))] [MeasurableSingletonClass (Equiv.Perm (Fin K))]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    (Measure.pi fun _ : Fin K ↦ ν).map (fun y : Fin K → ℝ ↦ (Tuple.sort y)⁻¹) =
      Equiv.Perm.uniformMeasure (Fin K) := by
  have hsort : (Measure.pi fun _ : Fin K ↦ ν).map Tuple.sort =
      Equiv.Perm.uniformMeasure (Fin K) := by
    have : IsProbabilityMeasure ((Measure.pi fun _ : Fin K ↦ ν).map Tuple.sort) :=
      (Measure.isProbabilityMeasure_map_iff measurable_tupleSort_fin.aemeasurable).mpr
        inferInstance
    refine eq_uniformMeasure_of_singleton_eq _ fun σ ↦ ?_
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin K ↦ ν) σ.symm
    rw [Measure.map_apply measurable_tupleSort_fin (measurableSet_singleton σ),
      Measure.map_apply measurable_tupleSort_fin (measurableSet_singleton 1),
      ← hmp.measure_preimage
        (measurable_tupleSort_fin (measurableSet_singleton 1)).nullMeasurableSet]
    refine measure_congr ?_
    filter_upwards [ae_injective_pi ν] with f hf
    have hsort_eq : Tuple.sort (f ∘ σ) = (Tuple.sort f).trans σ.symm := by
      symm; rw [Tuple.eq_sort_iff]
      have hmono : StrictMono ((f ∘ σ) ∘ ((Tuple.sort f).trans σ.symm)) := by
        rw [show (f ∘ σ) ∘ ((Tuple.sort f).trans σ.symm) = f ∘ Tuple.sort f by ext r; simp]
        exact (Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective)
      exact ⟨hmono.monotone, fun _ _ _ hfeq ↦
        (congrArg (fun r ↦ ((Tuple.sort f).trans σ.symm) r) (hmono.injective hfeq)).le⟩
    have hpi : (MeasurableEquiv.piCongrLeft (fun _ : Fin K ↦ ℝ) σ.symm) f = f ∘ σ := by
      ext i; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
    simp only [mem_preimage, mem_singleton_iff, hpi, hsort_eq]
    exact ⟨fun h ↦ by rw [h]; ext r; simp, fun h ↦ by
      ext r; simpa using congrArg (fun π : Equiv.Perm (Fin K) ↦ (σ (π r)).val) h⟩
  have hcomp : (fun y : Fin K → ℝ ↦ (Tuple.sort y)⁻¹) = (·⁻¹) ∘ Tuple.sort := rfl
  rw [hcomp, ← Measure.map_map (measurable_of_countable (·⁻¹)) measurable_tupleSort_fin, hsort]
  exact Equiv.Perm.map_inv_uniformMeasure

private lemma pi_const_smul {K : ℕ} {α : Type*} [MeasurableSpace α] (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (ν : Measure α) [IsProbabilityMeasure ν] :
    Measure.pi (fun _ : Fin K ↦ c • ν) = c ^ K • Measure.pi (fun _ : Fin K ↦ ν) := by
  have _ : ∀ _ : Fin K, IsFiniteMeasure (c • ν) := fun _ ↦
    ⟨by simp [smul_apply, measure_univ, hc.lt_top]⟩
  refine Measure.pi_eq fun s _ ↦ ?_
  simp [smul_apply, Finset.prod_mul_distrib]

private lemma pi_listLIS_lt_prob_le {n r K T : ℕ} (hr : 2 ≤ r) (hrn : r ^ 2 ≤ n) (hK : 1 ≤ K)
    (j : Fin (repBlockCount n r)) :
    (Measure.pi fun _ : Fin T ↦ unif01).real
        {x : Fin T → ℝ | K ≤ (hitFinset n r j x).card ∧
          listLIS ((histFilteredList n r j x).take K) < repBlockSize n r j} ≤
      (((repBlockSize n r j : ℝ) - 1) ^ (2 * K)) / (K.factorial : ℝ) := by
  classical
  let I_j := repBlockInterval n r j
  have hI_meas : MeasurableSet I_j := measurableSet_repBlockInterval n r j
  have hI_pos : 0 < unif01 I_j := by
    rw [unif01_repBlockInterval (by omega) hrn j, ENNReal.ofReal_pos]
    exact div_pos (Nat.cast_pos.mpr (by have := repBlockSize_ge n r j; omega))
      (Nat.cast_pos.mpr (n_pos_of_sq_le (by omega) hrn))
  have hI_ne : unif01 I_j ≠ 0 := hI_pos.ne'
  have hI_top : unif01 I_j ≠ ⊤ := measure_ne_top unif01 I_j
  let ν_j : Measure ℝ := unif01[|I_j]
  have _ : IsProbabilityMeasure ν_j := ProbabilityTheory.cond_isProbabilityMeasure hI_ne
  have _ : NullSingletonClass ν_j := ⟨fun x ↦ cond_absolutelyContinuous (measure_singleton x)⟩
  have hrest_eq : unif01.restrict I_j = unif01 I_j • ν_j := by
    simp only [ν_j, ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hI_ne hI_top,
      one_smul]
  let q : ℝ := (((repBlockSize n r j : ℝ) - 1) ^ (2 * K)) / (K.factorial : ℝ)
  have hq_nn : 0 ≤ q := div_nonneg (pow_nonneg (sub_nonneg.mpr (by
    exact_mod_cast (by have := repBlockSize_ge n r j; omega : 1 ≤ repBlockSize n r j))) _)
    (Nat.cast_nonneg _)
  let μ_T : Measure (Fin T → ℝ) := Measure.pi fun _ : Fin T ↦ unif01
  let μ_K : Measure (Fin K → ℝ) := Measure.pi fun _ : Fin K ↦ unif01
  let μ_K' : Measure (Fin K → ℝ) := Measure.pi fun _ : Fin K ↦ ν_j
  have hB_meas : MeasurableSet {y : Fin K → ℝ | listLIS (List.ofFn y) < repBlockSize n r j} :=
    measurableSet_listLIS_ofFn_lt K (repBlockSize n r j)
  have hK'_bound : μ_K'.real {y : Fin K → ℝ | listLIS (List.ofFn y) < repBlockSize n r j} ≤ q := by
    let _ : MeasurableSpace (Equiv.Perm (Fin K)) := ⊤
    have _ : MeasurableSingletonClass (Equiv.Perm (Fin K)) := ⟨fun _ ↦ trivial⟩
    have heq_ae : {y : Fin K → ℝ | listLIS (List.ofFn y) < repBlockSize n r j} =ᵐ[μ_K']
        ((fun y : Fin K → ℝ ↦ (Tuple.sort y)⁻¹) ⁻¹'
          {π : Equiv.Perm (Fin K) | π.lis < repBlockSize n r j}) := by
      filter_upwards [ae_injective_pi ν_j] with y hy
      simp only [mem_ofPred_eq, mem_preimage, listLIS_ofFn_eq_lis_inv_sort hy]
    have hmeas_inv : Measurable (fun y : Fin K → ℝ ↦ (Tuple.sort y)⁻¹) :=
      (measurable_of_countable (·⁻¹)).comp measurable_tupleSort_fin
    rw [measureReal_def, measure_congr heq_ae, ← Measure.map_apply hmeas_inv (by trivial),
      map_inv_tupleSort_eq_uniformMeasure ν_j]
    exact perm_uniformMeasure_top_real_lis_lt_le hK (by have := repBlockSize_ge n r j; omega)
  let B_K : Set (Fin K → ℝ) :=
    (Set.univ.pi fun _ : Fin K ↦ I_j) ∩ {y : Fin K → ℝ | listLIS (List.ofFn y) < repBlockSize n r j}
  have hBK_meas : MeasurableSet B_K := (MeasurableSet.univ_pi fun _ ↦ hI_meas).inter hB_meas
  have hBK_le : μ_K.real B_K ≤ (unif01.real I_j) ^ K * q := by
    have hrest_pi : μ_K B_K = (unif01 I_j) ^ K *
        μ_K' {y : Fin K → ℝ | listLIS (List.ofFn y) < repBlockSize n r j} := by
      rw [show B_K = {y | listLIS (List.ofFn y) < repBlockSize n r j} ∩
          (Set.univ.pi fun _ : Fin K ↦ I_j) from Set.inter_comm _ _,
        ← Measure.restrict_apply hB_meas, Measure.restrict_pi_pi]
      simp_rw [hrest_eq, pi_const_smul (unif01 I_j) hI_top ν_j]; simp [μ_K']
    rw [measureReal_def, hrest_pi, ENNReal.toReal_mul, ENNReal.toReal_pow, ← measureReal_def,
      ← measureReal_def]
    exact mul_le_mul_of_nonneg_left hK'_bound (pow_nonneg measureReal_nonneg K)
  let ℱ_K : Finset (Finset (Fin T)) :=
    (Finset.univ : Finset (Fin T)).powerset.filter (fun S ↦ K ≤ S.card)
  have hfiber : ∀ S : Finset (Fin T), (hS : K ≤ S.card) →
      μ_T.real {x : Fin T → ℝ | hitFinset n r j x = S ∧
        listLIS ((histFilteredList n r j x).take K) < repBlockSize n r j} ≤
        q * μ_T.real {x : Fin T → ℝ | hitFinset n r j x = S} := by
    intro S hS
    let ι_S := kthIndex S hS
    have hι_inj : Function.Injective ι_S := (kthIndex_strictMono S hS).injective
    let qp : Fin T → Prop := fun t ↦ ∃ m : Fin K, ι_S m = t
    let f_K : Fin K ≃ Subtype qp :=
      { toFun := fun m ↦ ⟨ι_S m, m, rfl⟩, invFun := fun t ↦ t.2.choose,
        left_inv := fun m ↦ hι_inj (⟨ι_S m, m, rfl⟩ : Subtype qp).2.choose_spec,
        right_inv := fun t ↦ Subtype.ext t.2.choose_spec }
    let e_split : (Fin T → ℝ) ≃ᵐ (Fin K → ℝ) × ({t : Fin T // ¬ qp t} → ℝ) :=
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin T ↦ ℝ) qp).trans
        ((MeasurableEquiv.piCongrLeft (fun _ : Subtype qp ↦ ℝ) f_K).symm.prodCongr
          (MeasurableEquiv.refl _))
    let μ_Rc : Measure ({t : Fin T // ¬ qp t} → ℝ) :=
      Measure.pi fun _ : {t : Fin T // ¬ qp t} ↦ unif01
    have hmp : MeasurePreserving e_split μ_T (μ_K.prod μ_Rc) :=
      ((measurePreserving_piCongrLeft (fun _ : Subtype qp ↦ unif01) f_K).symm.prod
        (MeasurePreserving.id μ_Rc)).comp
        (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin T ↦ unif01) qp)
    let C_S : Set ({t : Fin T // ¬ qp t} → ℝ) :=
      Set.univ.pi (fun t : {t : Fin T // ¬ qp t} ↦ if t.1 ∈ S then I_j else I_jᶜ)
    have hCS_meas : MeasurableSet C_S :=
      MeasurableSet.univ_pi fun t ↦ by split_ifs <;> [exact hI_meas; exact hI_meas.compl]
    have hhit_iff : ∀ x : Fin T → ℝ,
        hitFinset n r j x = S ↔ (∀ m : Fin K, x (ι_S m) ∈ I_j) ∧ (e_split x).2 ∈ C_S := by
      intro x; constructor
      · intro hhit; refine ⟨fun m ↦ (Finset.mem_filter.mp
            (by rw [hhit]; exact kthIndex_mem S hS m : ι_S m ∈ hitFinset n r j x)).2,
          fun t _ ↦ ?_⟩
        have ht : x t.1 ∈ I_j ↔ t.1 ∈ S := by rw [← hhit]; simp [hitFinset, I_j]
        dsimp only [C_S]; change x t.1 ∈ _; split_ifs with htS <;> simp [ht, htS]
      · rintro ⟨hm_mem, hC⟩; ext t
        simp only [hitFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases htp : qp t
        · obtain ⟨m, rfl⟩ := htp; exact iff_of_true (hm_mem m) (kthIndex_mem S hS m)
        · have hmem : x t ∈ (if t ∈ S then I_j else I_jᶜ) := hC ⟨t, htp⟩ trivial
          split_ifs at hmem with htS <;> [exact iff_of_true hmem htS; exact iff_of_false hmem htS]
    have htake : ∀ {x : Fin T → ℝ}, hitFinset n r j x = S →
        (histFilteredList n r j x).take K = List.ofFn (e_split x).1 := by
      intro x hhit; rw [take_histFilteredList_eq_ofFn n r j x (hhit.symm ▸ hS)]
      congr 1; funext m; simp only [kthIndex, hhit]; rfl
    have hpre_full : {x : Fin T → ℝ | hitFinset n r j x = S} =
        e_split ⁻¹' ((Set.univ.pi fun _ : Fin K ↦ I_j) ×ˢ C_S) := by
      ext x; simp only [mem_ofPred_eq, mem_preimage, mem_prod, Set.mem_pi, mem_univ, true_implies,
        hhit_iff]; rfl
    have hpre_bad : {x : Fin T → ℝ | hitFinset n r j x = S ∧
        listLIS ((histFilteredList n r j x).take K) < repBlockSize n r j} =
        e_split ⁻¹' (B_K ×ˢ C_S) := by
      ext x; simp only [mem_ofPred_eq, mem_preimage, mem_prod]; constructor
      · rintro ⟨hhit, hlis⟩; have hhit' := (hhit_iff x).mp hhit
        exact ⟨⟨fun m _ ↦ hhit'.1 m, by simpa only [mem_ofPred_eq, ← htake hhit] using hlis⟩,
          hhit'.2⟩
      · rintro ⟨⟨hm_mem, hlis⟩, hC⟩
        have hhit : hitFinset n r j x = S := (hhit_iff x).mpr ⟨fun m ↦ hm_mem m trivial, hC⟩
        exact ⟨hhit, by simpa only [mem_ofPred_eq, htake hhit] using hlis⟩
    have hμ_full : μ_T.real {x : Fin T → ℝ | hitFinset n r j x = S} =
        (unif01.real I_j) ^ K * μ_Rc.real C_S := by
      rw [measureReal_def, hpre_full, hmp.measure_preimage
        ((MeasurableSet.univ_pi fun _ ↦ hI_meas).prod hCS_meas).nullMeasurableSet,
        Measure.prod_prod, Measure.pi_pi]
      simp [measureReal_def]
    have hμ_bad : μ_T.real {x : Fin T → ℝ | hitFinset n r j x = S ∧
        listLIS ((histFilteredList n r j x).take K) < repBlockSize n r j} =
        μ_K.real B_K * μ_Rc.real C_S := by
      rw [measureReal_def, hpre_bad,
        hmp.measure_preimage (hBK_meas.prod hCS_meas).nullMeasurableSet,
        Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    rw [hμ_bad, hμ_full]
    exact (mul_le_mul_of_nonneg_right hBK_le measureReal_nonneg).trans_eq (by ring)
  let A_bad : Finset (Fin T) → Set (Fin T → ℝ) := fun S ↦
    {x : Fin T → ℝ | hitFinset n r j x = S ∧
      listLIS ((histFilteredList n r j x).take K) < repBlockSize n r j}
  let A_hit : Finset (Fin T) → Set (Fin T → ℝ) := fun S ↦ {x : Fin T → ℝ | hitFinset n r j x = S}
  have hmeas_hit : ∀ S : Finset (Fin T), MeasurableSet (A_hit S) := fun S ↦ by
    have heq : A_hit S = Set.univ.pi (fun t : Fin T ↦ if t ∈ S then I_j else I_jᶜ) := by
      ext x; simp only [A_hit, mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies, hitFinset]
      constructor
      · intro hhit t; have ht : x t ∈ I_j ↔ t ∈ S := by rw [← hhit]; simp [I_j]
        split_ifs with htS <;> simp [ht, htS]
      · intro hpi; ext t; have ht := hpi t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs at ht with htS <;> [exact iff_of_true ht htS; exact iff_of_false ht htS]
    rw [heq]
    exact MeasurableSet.univ_pi fun t ↦ by split_ifs <;> [exact hI_meas; exact hI_meas.compl]
  have hmeas_bad : ∀ S ∈ ℱ_K, MeasurableSet (A_bad S) := fun S hS ↦ by
    have hK_le : K ≤ S.card := (Finset.mem_filter.mp hS).2
    have heq : A_bad S = A_hit S ∩
        ((fun x : Fin T → ℝ ↦ fun m : Fin K ↦ x (kthIndex S hK_le m)) ⁻¹'
          {y : Fin K → ℝ | listLIS (List.ofFn y) < repBlockSize n r j}) := by
      ext x; simp only [A_bad, A_hit, mem_ofPred_eq, mem_inter_iff, mem_preimage]
      refine and_congr_right fun hhit ↦ ?_
      rw [take_histFilteredList_eq_ofFn n r j x (hhit.symm ▸ hK_le),
        show (fun m : Fin K ↦ x (kthIndex (hitFinset n r j x) (hhit.symm ▸ hK_le) m)) =
          (fun m : Fin K ↦ x (kthIndex S hK_le m)) from by funext m; simp only [kthIndex, hhit]]
    rw [heq]; exact (hmeas_hit S).inter ((measurable_pi_iff.mpr fun m ↦
      measurable_pi_apply (kthIndex S hK_le m)) hB_meas)
  have hdisj_bad : Set.PairwiseDisjoint (↑ℱ_K : Set (Finset (Fin T))) A_bad :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hne (hx1.1.symm.trans hx2.1)
  have hdisj_hit : Set.PairwiseDisjoint (↑ℱ_K : Set (Finset (Fin T))) A_hit :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hne (hx1.symm.trans hx2)
  have hunion_bad : {x : Fin T → ℝ | K ≤ (hitFinset n r j x).card ∧
      listLIS ((histFilteredList n r j x).take K) < repBlockSize n r j} =
      ⋃ S ∈ ℱ_K, A_bad S := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion, ℱ_K, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and]
    exact ⟨fun ⟨hK_le, hlis⟩ ↦ ⟨hitFinset n r j x, hK_le, ⟨rfl, hlis⟩⟩,
      fun ⟨S, hK_le, h⟩ ↦ by
        dsimp only [A_bad] at h; rcases h with ⟨rfl, hlis⟩; exact ⟨hK_le, hlis⟩⟩
  calc μ_T.real {x : Fin T → ℝ | K ≤ (hitFinset n r j x).card ∧
        listLIS ((histFilteredList n r j x).take K) < repBlockSize n r j}
      = μ_T.real (⋃ S ∈ ℱ_K, A_bad S) := by rw [hunion_bad]
    _ = ∑ S ∈ ℱ_K, μ_T.real (A_bad S) := measureReal_biUnion_finset hdisj_bad hmeas_bad
    _ ≤ ∑ S ∈ ℱ_K, q * μ_T.real (A_hit S) := Finset.sum_le_sum fun S hS ↦
        hfiber S (Finset.mem_filter.mp hS).2
    _ = q * μ_T.real (⋃ S ∈ ℱ_K, A_hit S) := by
        rw [← Finset.mul_sum, measureReal_biUnion_finset hdisj_hit (fun S _ ↦ hmeas_hit S)]
    _ ≤ q := (mul_le_mul_of_nonneg_left measureReal_le_one hq_nn).trans_eq (mul_one q)

/-- **One-block failure estimate**: starting from the empty array, for `2 ≤ r`, `r ^ 2 ≤ n`,
`1 ≤ K`, `T : ℕ`, and any block `j`, the probability that `B_j` is unfinished after `T` steps is
at most `ℙ(N_j(T) < K) + (s_j - 1) ^ (2 * K) / K!`. -/
theorem one_block_unfinished_prob_le {n r : ℕ} (hr : 2 ≤ r) (hrn : r ^ 2 ≤ n)
    {K : ℕ} (hK : 1 ≤ K) (T : ℕ) (j : Fin (repBlockCount n r)) :
    sampleLaw.real {seq : ℕ → ℝ |
        repBlockUnfinished n r j (repStateSeq (repPatienceStrategy n r).toStrategy T () seq)} ≤
      sampleLaw.real {seq : ℕ → ℝ | repBlockHitCount n r j seq T < K} +
        (((repBlockSize n r j : ℝ) - 1) ^ (2 * K)) / (K.factorial : ℝ) := by
  classical
  let μ_T : Measure (Fin T → ℝ) := Measure.pi fun _ : Fin T ↦ unif01
  have hmap : sampleLaw.map (prefixHist T) = μ_T := by
    rw [sampleLaw_def]
    change (Measure.infinitePi fun _ : ℕ ↦ unif01).map
      (fun x : ℕ → ℝ ↦ fun i : Fin T ↦ x i.val) = μ_T
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  let U_hist : Set (Fin T → ℝ) :=
    {x : Fin T → ℝ | repBlockUnfinished n r j (repStateOfHist n r T x)}
  let H_hist : Set (Fin T → ℝ) := {x : Fin T → ℝ | (histFilteredList n r j x).length < K}
  let L_hist : Set (Fin T → ℝ) :=
    {x : Fin T → ℝ | K ≤ (histFilteredList n r j x).length ∧
      listLIS ((histFilteredList n r j x).take K) < repBlockSize n r j}
  have hU_meas : MeasurableSet U_hist :=
    (measurableSet_repBlockUnfinished n r j).preimage (measurable_repStateOfHist n r T)
  have hH_meas : MeasurableSet H_hist := by
    have hlen_meas : Measurable (fun x : Fin T → ℝ ↦ (histFilteredList n r j x).length) := by
      simp_rw [length_histFilteredList_eq_card_hitFinset, hitFinset]
      rw [show (fun x : Fin T → ℝ ↦
          (Finset.univ.filter fun t : Fin T ↦ x t ∈ repBlockInterval n r j).card) =
          fun x : Fin T → ℝ ↦
            ∑ t : Fin T, if x t ∈ repBlockInterval n r j then (1 : ℕ) else 0 from by
        funext x; rw [Finset.card_filter]]
      exact Finset.measurable_sum _ fun t _ ↦ Measurable.ite
        ((measurableSet_repBlockInterval n r j).preimage (measurable_pi_apply t))
        measurable_const measurable_const
    exact (measurableSet_Iio (a := K)).preimage hlen_meas
  have hU_eq : sampleLaw.real {seq : ℕ → ℝ |
      repBlockUnfinished n r j (repStateSeq (repPatienceStrategy n r).toStrategy T () seq)} =
      μ_T.real U_hist := by
    rw [show {seq : ℕ → ℝ |
        repBlockUnfinished n r j (repStateSeq (repPatienceStrategy n r).toStrategy T () seq)} =
        prefixHist T ⁻¹' U_hist from by ext seq; simp [U_hist, repPatienceStrategy_stateSeq],
      measureReal_def, ← Measure.map_apply (measurable_prefixHist T) hU_meas, hmap,
      ← measureReal_def]
  have hH_eq : sampleLaw.real {seq : ℕ → ℝ | repBlockHitCount n r j seq T < K} =
      μ_T.real H_hist := by
    rw [show {seq : ℕ → ℝ | repBlockHitCount n r j seq T < K} = prefixHist T ⁻¹' H_hist from by
        ext seq; simp [H_hist, repBlockHitCount_def, blockFilteredSeq_eq_histFilteredList],
      measureReal_def, ← Measure.map_apply (measurable_prefixHist T) hH_meas, hmap,
      ← measureReal_def]
  have hae_icc : ∀ᵐ x ∂μ_T, ∀ t : Fin T, x t ∈ Icc (0 : ℝ) 1 := ae_all_iff.mpr fun t ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin T ↦ unif01) t
    exact (ae_map_iff hmp.measurable.aemeasurable measurableSet_Icc).mp
      (hmp.map_eq ▸ ae_mem_Icc_unif01)
  have hsub_ae : U_hist ≤ᵐ[μ_T] H_hist ∪ L_hist := by
    filter_upwards [hae_icc, ae_injective_pi unif01] with x hx_icc hx_inj hxU
    by_cases hxH : (histFilteredList n r j x).length < K
    · exact Or.inl hxH
    · refine Or.inr ⟨not_lt.mp hxH, ?_⟩
      let seq : ℕ → ℝ := fun s ↦ if hs : s < T then x ⟨s, hs⟩ else 0
      have hpref : prefixHist T seq = x := by ext t; simp [prefixHist_apply, seq, t.isLt]
      have hseq_icc : ∀ s < T, seq s ∈ Icc (0 : ℝ) 1 := fun s hs ↦ by
        simp only [seq, hs, ↓reduceDIte]; exact hx_icc ⟨s, hs⟩
      have hxU' : repBlockUnfinished n r j (repStateOfHist n r T x) := hxU
      have hunf_seq : repBlockUnfinished n r j
          (repStateSeq (repPatienceStrategy n r).toStrategy T () seq) := by
        simpa [repPatienceStrategy_stateSeq, hpref] using hxU'
      have hps_lt : (patienceListTrunc (repBlockSize n r j) (histFilteredList n r j x)).length <
          repBlockSize n r j := by
        have h := (repBlockUnfinished_repStateSeq_iff (by omega) hrn seq T hseq_icc j).mp hunf_seq
        rwa [blockFilteredSeq_eq_histFilteredList, hpref] at h
      have htake_le : (patienceListTrunc (repBlockSize n r j)
          ((histFilteredList n r j x).take K)).length ≤
          (patienceListTrunc (repBlockSize n r j) (histFilteredList n r j x)).length := by
        have hcat := length_patienceListTrunc_mono_prefix (repBlockSize n r j)
          ((histFilteredList n r j x).take K) ((histFilteredList n r j x).drop K)
        rwa [List.take_append_drop] at hcat
      have hnodup : ((histFilteredList n r j x).take K).Nodup :=
        ((List.nodup_finRange T).filter _ |>.map hx_inj).sublist (List.take_sublist _ _)
      have hlt_min : min (repBlockSize n r j)
          (listLIS ((histFilteredList n r j x).take K)) < repBlockSize n r j := by
        rw [← length_patienceListTrunc_eq_min_listLIS (repBlockSize n r j) hnodup]
        exact htake_le.trans_lt hps_lt
      exact (min_lt_iff.mp hlt_min).resolve_left (lt_irrefl _)
  have hμ_le : μ_T.real U_hist ≤ μ_T.real H_hist + μ_T.real L_hist := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ_T H_hist, measure_ne_top μ_T L_hist⟩)
      ((measure_mono_ae hsub_ae).trans (measure_union_le H_hist L_hist))
    rwa [ENNReal.toReal_add (measure_ne_top μ_T H_hist) (measure_ne_top μ_T L_hist)] at h1
  have hL_le : μ_T.real L_hist ≤
      (((repBlockSize n r j : ℝ) - 1) ^ (2 * K)) / (K.factorial : ℝ) := by
    simpa only [L_hist, length_histFilteredList_eq_card_hitFinset] using
      pi_listLIS_lt_prob_le (T := T) hr hrn hK j
  rw [hU_eq, hH_eq]; linarith [hμ_le, hL_le]

end OneBlockFailure

/-! ### One-Phase Failure Estimate -/

section OnePhaseFailure

/-- Phase hit threshold $K = \lceil C r^2 \rceil$ for block arrivals in a single phase. -/
noncomputable abbrev repPhaseHits (r : ℕ) (C : ℝ) : ℕ := Nat.ceil (C * (r : ℝ) ^ 2)

lemma repPhaseHits_def (r : ℕ) (C : ℝ) : repPhaseHits r C = Nat.ceil (C * (r : ℝ) ^ 2) := rfl

/-- Phase duration $T_C = \lceil 2 K n / r \rceil$ for block parameter `r` and constant `C`. -/
noncomputable abbrev repPhaseSteps (n r : ℕ) (C : ℝ) : ℕ :=
  Nat.ceil (2 * (repPhaseHits r C : ℝ) * (n : ℝ) / (r : ℝ))

lemma repPhaseSteps_def (n r : ℕ) (C : ℝ) :
    repPhaseSteps n r C = Nat.ceil (2 * (repPhaseHits r C : ℝ) * (n : ℝ) / (r : ℝ)) := rfl

private lemma repBlockHitCount_eq_sum_indicator (n r : ℕ) (j : Fin (repBlockCount n r))
    (seq : ℕ → ℝ) (T : ℕ) :
    (repBlockHitCount n r j seq T : ℝ) =
      ∑ t ∈ Finset.range T,
        (repBlockInterval n r j).indicator (fun _ ↦ (1 : ℝ)) (seq t) := by
  induction T with
  | zero => simp [repBlockHitCount_def]
  | succ T ih =>
    rw [repBlockHitCount_def, blockFilteredSeq_succ, Finset.sum_range_succ]
    split_ifs with hmem
    · simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      rw [← repBlockHitCount_def, ih, indicator_of_mem hmem]
    · rw [← repBlockHitCount_def, ih, indicator_of_notMem hmem, add_zero]

private lemma repBlockHitCount_lt_prob_le {n r : ℕ} (hr : 2 ≤ r) (hrn : r ^ 2 ≤ n)
    {C : ℝ} (hC : 100 ≤ C) (j : Fin (repBlockCount n r)) :
    sampleLaw.real
        {seq : ℕ → ℝ | repBlockHitCount n r j seq (repPhaseSteps n r C) < repPhaseHits r C} ≤
      Real.exp (-(repPhaseHits r C : ℝ) / 4) := by
  let K := repPhaseHits r C; let T_C := repPhaseSteps n r C
  let X : ℕ → (ℕ → ℝ) → ℝ := fun t seq ↦
    (repBlockInterval n r j).indicator (fun _ ↦ (1 : ℝ)) (seq t)
  have hI_meas : MeasurableSet (repBlockInterval n r j) := measurableSet_repBlockInterval n r j
  have hind : iIndepFun X sampleLaw := by
    rw [sampleLaw_def]
    exact (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ unif01)).comp
      (fun _ ↦ (repBlockInterval n r j).indicator (fun _ ↦ (1 : ℝ)))
      (fun _ ↦ measurable_const.indicator hI_meas)
  have hmean : ∀ t : ℕ, sampleLaw[X t] = (repBlockSize n r j : ℝ) / n := fun t ↦ by
    change ∫ seq, (repBlockInterval n r j).indicator (fun _ ↦ (1 : ℝ)) (seq t) ∂sampleLaw = _
    rw [← integral_map (measurable_pi_apply t).aemeasurable
      ((measurable_const.indicator hI_meas).stronglyMeasurable.aestronglyMeasurable),
      map_eval_sampleLaw t]
    change ∫ y : ℝ, (repBlockInterval n r j).indicator 1 y ∂unif01 = _
    rw [integral_indicator_one hI_meas, unif01_real_repBlockInterval (by omega) hrn j]
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (n_pos_of_sq_le (by omega) hrn)
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
  have hTC_ge : 2 * (K : ℝ) * (n : ℝ) / (r : ℝ) ≤ (T_C : ℝ) := Nat.le_ceil _
  have hs_ge : (r : ℝ) ≤ (repBlockSize n r j : ℝ) := Nat.cast_le.mpr (repBlockSize_ge n r j)
  have hm_ge : 2 * (K : ℝ) ≤ ∑ t ∈ Finset.range T_C, sampleLaw[X t] := by
    simp only [hmean, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc 2 * (K : ℝ) = (2 * (K : ℝ) * (n : ℝ) / (r : ℝ)) * ((r : ℝ) / (n : ℝ)) := by
          field_simp [hr_pos.ne', hn_pos.ne']
      _ ≤ (T_C : ℝ) * ((repBlockSize n r j : ℝ) / (n : ℝ)) := by gcongr
  have hsub : {seq : ℕ → ℝ | repBlockHitCount n r j seq T_C < K} ⊆
      {seq : ℕ → ℝ | ∑ t ∈ Finset.range T_C, X t seq ≤
        (1 - (1 / 2 : ℝ)) * (∑ t ∈ Finset.range T_C, sampleLaw[X t])} := by
    intro seq hlt; simp only [mem_ofPred_eq] at hlt ⊢
    rw [← repBlockHitCount_eq_sum_indicator]
    have hlt_real : (repBlockHitCount n r j seq T_C : ℝ) < (K : ℝ) := Nat.cast_lt.mpr hlt
    linarith
  have hchernoff := hind.measureReal_sum_le_one_sub_mul_le_exp (s := Finset.range T_C)
    (δ := (1 / 2 : ℝ))
    (fun t _ ↦ ((measurable_const.indicator hI_meas).comp (measurable_pi_apply t)).aemeasurable)
    (fun t _ ↦ Eventually.of_forall fun seq ↦ by
      dsimp only [X]; by_cases h : seq t ∈ repBlockInterval n r j <;> simp [h]) (by norm_num)
  exact (measureReal_mono hsub).trans (hchernoff.trans (Real.exp_le_exp.mpr (by linarith)))

private lemma sub_one_pow_two_mul_div_factorial_le_exp_neg {n r : ℕ} (hr : 2 ≤ r)
    {C : ℝ} (hC : 100 ≤ C) (j : Fin (repBlockCount n r)) :
    (((repBlockSize n r j : ℝ) - 1) ^ (2 * repPhaseHits r C)) /
      ((repPhaseHits r C).factorial : ℝ) ≤ Real.exp (-(repPhaseHits r C : ℝ)) := by
  let K := repPhaseHits r C; let s : ℝ := (repBlockSize n r j : ℝ)
  have hr_ge : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr
  have hs_ge : (2 : ℝ) ≤ s := (Nat.cast_le.mpr (repBlockSize_ge n r j)).trans' hr_ge
  have hs_le : s ≤ (r : ℝ) + 1 := by
    have h1 : (repBlockSize n r j : ℝ) ≤ ((r + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (repBlockSize_le n r j)
    push_cast at h1; exact h1
  have hs_sq : s ^ 2 ≤ (9 / 4 : ℝ) * (r : ℝ) ^ 2 := by nlinarith
  have hK_ge : 20 * s ^ 2 ≤ (K : ℝ) := by
    calc 20 * s ^ 2 ≤ 20 * ((9 / 4 : ℝ) * (r : ℝ) ^ 2) := by linarith
      _ ≤ C * (r : ℝ) ^ 2 := by nlinarith [sq_nonneg (r : ℝ)]
      _ ≤ (K : ℝ) := Nat.le_ceil _
  have hK_pos : 0 < (K : ℝ) := (by positivity : 0 < 20 * s ^ 2).trans_le hK_ge
  have hnum : (s - 1) ^ (2 * K) ≤ (s ^ 2) ^ K :=
    (pow_le_pow_left₀ (by linarith) (by linarith) (2 * K)).trans_eq (pow_mul s 2 K)
  have hratio : s ^ 2 / (K : ℝ) ≤ Real.exp (-2) := by
    have h1 : s ^ 2 / (K : ℝ) ≤ 1 / 20 := (div_le_iff₀ hK_pos).mpr (by linarith)
    have h3 : ((3 : ℝ) ^ 2)⁻¹ ≤ ((Real.exp 1) ^ 2)⁻¹ :=
      inv_anti₀ (pow_pos (Real.exp_pos 1) 2)
        (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 2)
    exact h1.trans ((by norm_num : (1 / 20 : ℝ) ≤ ((3 : ℝ) ^ 2)⁻¹).trans
      (h3.trans_eq (by rw [← Real.exp_nat_mul, ← Real.exp_neg]; norm_num)))
  calc (s - 1) ^ (2 * K) / (K.factorial : ℝ) ≤ (s ^ 2) ^ K / (K.factorial : ℝ) :=
      div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
    _ = (s ^ 2 / (K : ℝ)) ^ K * ((K : ℝ) ^ K / (K.factorial : ℝ)) := by
        rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero K hK_pos.ne')]
    _ ≤ (Real.exp (-2)) ^ K * Real.exp (K : ℝ) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hratio K)
          (Real.pow_div_factorial_le_exp (x := (K : ℝ)) (Nat.cast_nonneg K) K)
          (div_nonneg (pow_nonneg (Nat.cast_nonneg K) K) (Nat.cast_nonneg _))
          (pow_nonneg (Real.exp_pos (-2)).le K)
    _ = Real.exp (-(K : ℝ)) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

/-- **One-phase single-block failure estimate**: for `2 ≤ r`, `r ^ 2 ≤ n`, `100 ≤ C`,
`K = ⌈C r^2⌉`, and `T_C = ⌈2 K n / r⌉`, the probability that block `B_j` (started from empty)
remains unfinished after `T_C` steps is at most `2 * exp (-K / 4)`. -/
theorem one_phase_block_unfinished_prob_le {n r : ℕ} (hr : 2 ≤ r) (hrn : r ^ 2 ≤ n)
    {C : ℝ} (hC : 100 ≤ C) (j : Fin (repBlockCount n r)) :
    let K := Nat.ceil (C * (r : ℝ) ^ 2)
    let T_C := Nat.ceil (2 * (K : ℝ) * (n : ℝ) / (r : ℝ))
    sampleLaw.real {seq : ℕ → ℝ |
        repBlockUnfinished n r j (repStateSeq (repPatienceStrategy n r).toStrategy T_C () seq)} ≤
      2 * Real.exp (-(K : ℝ) / 4) := by
  dsimp only
  have hK1 : 1 ≤ repPhaseHits r C := by
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
  have h1 := one_block_unfinished_prob_le hr hrn hK1 (repPhaseSteps n r C) j
  have h2 := repBlockHitCount_lt_prob_le hr hrn hC j
  have h3 := sub_one_pow_two_mul_div_factorial_le_exp_neg hr hC j
  have h4 : Real.exp (-(repPhaseHits r C : ℝ)) ≤ Real.exp (-(repPhaseHits r C : ℝ) / 4) :=
    Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (repPhaseHits r C)])
  change sampleLaw.real {seq : ℕ → ℝ |
      repBlockUnfinished n r j
        (repStateSeq (repPatienceStrategy n r).toStrategy (repPhaseSteps n r C) () seq)} ≤
    2 * Real.exp (-(repPhaseHits r C : ℝ) / 4)
  linarith

/-- **One-phase global failure estimate**: under the hypotheses of
`one_phase_block_unfinished_prob_le`, the probability that the entire array is not yet complete
after `T_C` steps is at most `2 * m * exp (-K / 4)`. -/
theorem one_phase_any_unfinished_prob_le {n r : ℕ} (hr : 2 ≤ r) (hrn : r ^ 2 ≤ n)
    {C : ℝ} (hC : 100 ≤ C) :
    let K := Nat.ceil (C * (r : ℝ) ^ 2)
    let T_C := Nat.ceil (2 * (K : ℝ) * (n : ℝ) / (r : ℝ))
    sampleLaw.real {seq : ℕ → ℝ |
        (T_C : ℕ∞) < repCompletionTime (repPatienceStrategy n r).toStrategy ((), seq)} ≤
      2 * (repBlockCount n r : ℝ) * Real.exp (-(K : ℝ) / 4) := by
  dsimp only
  let T_C := repPhaseSteps n r C
  have hsub : {seq : ℕ → ℝ |
      (T_C : ℕ∞) < repCompletionTime (repPatienceStrategy n r).toStrategy ((), seq)} ⊆
      ⋃ j : Fin (repBlockCount n r), {seq : ℕ → ℝ |
        repBlockUnfinished n r j (repStateSeq (repPatienceStrategy n r).toStrategy T_C () seq)} :=
    fun _ hlt ↦ mem_iUnion.mpr (repBlockUnfinished_of_lt_repCompletionTime (by omega) hrn hlt)
  calc sampleLaw.real {seq : ℕ → ℝ |
        (T_C : ℕ∞) < repCompletionTime (repPatienceStrategy n r).toStrategy ((), seq)}
      ≤ sampleLaw.real (⋃ j : Fin (repBlockCount n r), {seq : ℕ → ℝ |
          repBlockUnfinished n r j
            (repStateSeq (repPatienceStrategy n r).toStrategy T_C () seq)}) :=
        measureReal_mono hsub
    _ ≤ ∑ j : Fin (repBlockCount n r), sampleLaw.real {seq : ℕ → ℝ |
          repBlockUnfinished n r j
            (repStateSeq (repPatienceStrategy n r).toStrategy T_C () seq)} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin (repBlockCount n r), 2 * Real.exp (-(repPhaseHits r C : ℝ) / 4) :=
        Finset.sum_le_sum fun j _ ↦ one_phase_block_unfinished_prob_le hr hrn hC j
    _ = 2 * (repBlockCount n r : ℝ) * Real.exp (-(repPhaseHits r C : ℝ) / 4) := by
        simp [mul_assoc, mul_left_comm]

end OnePhaseFailure

/-! ### Fresh-Phase Monotonicity -/

section FreshPhaseMonotonicity

private lemma blockFilteredSeq_add (n r : ℕ) (j : Fin (repBlockCount n r))
    (seq : ℕ → ℝ) (t₀ T : ℕ) :
    blockFilteredSeq n r j seq (t₀ + T) =
      blockFilteredSeq n r j seq t₀ ++ blockFilteredSeq n r j (fun s ↦ seq (t₀ + s)) T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [← Nat.add_assoc, blockFilteredSeq_succ, blockFilteredSeq_succ, ih]
    by_cases hmem : seq (t₀ + T) ∈ repBlockInterval n r j <;> simp [hmem]

private lemma measurableSet_repBlockUnfinished_seq (n r : ℕ) (j : Fin (repBlockCount n r))
    (t : ℕ) :
    MeasurableSet {seq : ℕ → ℝ |
      repBlockUnfinished n r j (repStateSeq (repPatienceStrategy n r).toStrategy t () seq)} := by
  have heq : {seq : ℕ → ℝ |
      repBlockUnfinished n r j (repStateSeq (repPatienceStrategy n r).toStrategy t () seq)} =
      (fun seq ↦ repStateOfHist n r t (prefixHist t seq)) ⁻¹'
        {a : PartialArray n | repBlockUnfinished n r j a} := by
    ext seq; simp [repPatienceStrategy_stateSeq]
  rw [heq]
  exact ((measurable_repStateOfHist n r t).comp (measurable_prefixHist t))
    (measurableSet_repBlockUnfinished n r j)

private lemma indepFun_prefixHist_shift (t₀ : ℕ) :
    IndepFun (prefixHist t₀) (fun (seq : ℕ → ℝ) (s : ℕ) ↦ seq (t₀ + s)) sampleLaw := by
  have hdisj : Disjoint (Set.range (Fin.val : Fin t₀ → ℕ)) (Set.range (fun s : ℕ ↦ t₀ + s)) := by
    rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨s, hs⟩
    have hlt : t₀ + s < t₀ := by dsimp only at hs; rw [hs]; exact i.isLt
    exact Nat.not_lt.mpr (Nat.le_add_right t₀ s) hlt
  have hshift_eq : (Measure.infinitePi fun _ : ℕ ↦ unif01).map
      (fun (seq : ℕ → ℝ) (s : ℕ) ↦ seq (t₀ + s)) = Measure.infinitePi (fun _ : ℕ ↦ unif01) :=
    Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h ↦ add_left_cancel h)
  rw [sampleLaw_def, indepFun_iff_map_prod_eq_prod_map_map (measurable_prefixHist t₀).aemeasurable
    (measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (t₀ + s)).aemeasurable, hshift_eq]
  exact TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ ↦ unif01)
    (e := (Fin.val : Fin t₀ → ℕ)) (g := fun s : ℕ ↦ t₀ + s) (fun _ _ h ↦ add_left_cancel h) hdisj

/-- **Fresh-phase monotonicity**: for `1 ≤ r`, `r ^ 2 ≤ n`, any block `j`, and any `t₀, T : ℕ`,
the conditional probability given the history up to `t₀` that block `B_j` is unfinished at time
`t₀ + T` is almost surely at most the unconditional probability that `B_j`, started from empty,
is unfinished at time `T`. -/
theorem condExp_indicator_repBlockUnfinished_le {n r : ℕ} (hr : 1 ≤ r) (hrn : r ^ 2 ≤ n)
    (j : Fin (repBlockCount n r)) (t₀ T : ℕ) :
    sampleLaw[{seq : ℕ → ℝ |
        repBlockUnfinished n r j
          (repStateSeq (repPatienceStrategy n r).toStrategy (t₀ + T) () seq)}.indicator
        (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap (prefixHist t₀) inferInstance] ≤ᵐ[sampleLaw]
    fun _ ↦ sampleLaw.real {seq : ℕ → ℝ |
      repBlockUnfinished n r j
        (repStateSeq (repPatienceStrategy n r).toStrategy T () seq)} := by
  have hm : MeasurableSpace.comap (prefixHist t₀) inferInstance ≤ MeasurableSpace.pi :=
    (measurable_prefixHist t₀).comap_le
  let E_tot : Set (ℕ → ℝ) := {seq : ℕ → ℝ |
    repBlockUnfinished n r j (repStateSeq (repPatienceStrategy n r).toStrategy (t₀ + T) () seq)}
  let E_T : Set (ℕ → ℝ) := {seq : ℕ → ℝ |
    repBlockUnfinished n r j (repStateSeq (repPatienceStrategy n r).toStrategy T () seq)}
  let Y : (ℕ → ℝ) → (ℕ → ℝ) := fun seq s ↦ seq (t₀ + s)
  have hY_meas : Measurable Y := measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (t₀ + s)
  have hET_meas : MeasurableSet E_T := measurableSet_repBlockUnfinished_seq n r j T
  have hEtot_meas : MeasurableSet E_tot := measurableSet_repBlockUnfinished_seq n r j (t₀ + T)
  have hae_icc : ∀ᵐ seq ∂sampleLaw, ∀ s < t₀ + T, seq s ∈ Icc (0 : ℝ) 1 := by
    simp_rw [← Finset.mem_range]
    refine (eventually_all_finset (Finset.range (t₀ + T))).mpr fun s _ ↦ ?_
    have hmp : MeasurePreserving (fun seq : ℕ → ℝ ↦ seq s) sampleLaw unif01 :=
      ⟨measurable_pi_apply s, map_eval_sampleLaw s⟩
    exact (ae_map_iff hmp.measurable.aemeasurable measurableSet_Icc).mp
      (hmp.map_eq ▸ ae_mem_Icc_unif01)
  have hpt_ae : E_tot.indicator (fun _ ↦ (1 : ℝ)) ≤ᵐ[sampleLaw]
      fun seq ↦ E_T.indicator (fun _ ↦ (1 : ℝ)) (Y seq) := by
    filter_upwards [hae_icc] with seq hseq
    by_cases hmem : seq ∈ E_tot
    · have hseq' : ∀ s < T, Y seq s ∈ Icc (0 : ℝ) 1 := fun s hs ↦ hseq (t₀ + s) (by omega)
      have hlen1 := (repBlockUnfinished_repStateSeq_iff hr hrn seq (t₀ + T) hseq j).mp hmem
      have hlen2 : (patienceListTrunc (repBlockSize n r j)
          (blockFilteredSeq n r j (Y seq) T)).length ≤
          (patienceListTrunc (repBlockSize n r j)
            (blockFilteredSeq n r j seq (t₀ + T))).length := by
        rw [blockFilteredSeq_add n r j seq t₀ T]
        exact length_patienceListTrunc_mono_suffix (repBlockSize n r j) _ _
      have hY_mem : Y seq ∈ E_T :=
        (repBlockUnfinished_repStateSeq_iff hr hrn (Y seq) T hseq' j).mpr (hlen2.trans_lt hlen1)
      simp [hmem, hY_mem]
    · rw [indicator_of_notMem hmem]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) (Y seq)
  have hint_shift : Integrable (fun seq : ℕ → ℝ ↦ E_T.indicator (fun _ ↦ (1 : ℝ)) (Y seq))
      sampleLaw := by
    rw [show (fun seq : ℕ → ℝ ↦ E_T.indicator (fun _ ↦ (1 : ℝ)) (Y seq)) =
      (Y ⁻¹' E_T).indicator (fun _ ↦ (1 : ℝ)) from rfl]
    exact (integrable_const (1 : ℝ)).indicator (hY_meas hET_meas)
  have hmono := condExp_mono (m := MeasurableSpace.comap (prefixHist t₀) inferInstance)
    ((integrable_const (1 : ℝ)).indicator hEtot_meas) hint_shift hpt_ae
  let f : Unit × (ℕ → ℝ) → ℝ := fun p ↦ E_T.indicator (fun _ ↦ (1 : ℝ)) p.2
  have hf_sm : StronglyMeasurable f :=
    ((measurable_const.indicator hET_meas).comp measurable_snd).stronglyMeasurable
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (X := fun _ : ℕ → ℝ ↦ ()) (Y := Y) hm measurable_const hY_meas
    (indepFun_prefixHist_shift t₀).symm hf_sm hint_shift
  have hmap_Y : sampleLaw.map Y = sampleLaw := by
    rw [sampleLaw_def]
    exact Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h ↦ add_left_cancel h)
  refine hmono.trans ((hce.trans (Eventually.of_forall fun _ ↦ ?_)).le)
  dsimp only [f]
  rw [hmap_Y, show (fun _ : ℕ → ℝ ↦ (1 : ℝ)) = (1 : (ℕ → ℝ) → ℝ) from rfl,
    integral_indicator_one hET_meas]

end FreshPhaseMonotonicity

/-! ### Main With-Replacement Upper Bound -/

section WithReplacementUpperBound

/-- Block-size parameter $r(n) = \max(2, \lceil \sqrt{\log n} \rceil)$ for the with-replacement
upper-bound strategy. -/
noncomputable def repUpperParam (n : ℕ) : ℕ :=
  max 2 (Nat.ceil (Real.sqrt (Real.log n)))

lemma repUpperParam_def (n : ℕ) :
    repUpperParam n = max 2 (Nat.ceil (Real.sqrt (Real.log n))) := rfl

/-- Deterministic with-replacement strategy $S_{\mathrm{rep}}^{(n)} = S'_{r(n)}$ achieving
expected completion time $O(n \sqrt{\log n})$. -/
noncomputable def repUpperStrategy (n : ℕ) : DetRepStrategy n :=
  repPatienceStrategy n (repUpperParam n)

lemma repUpperStrategy_def (n : ℕ) :
    repUpperStrategy n = repPatienceStrategy n (repUpperParam n) := rfl

private lemma measurableSet_lt_repCompletionTime {n : ℕ} (D : DetRepStrategy n) (t : ℕ) :
    MeasurableSet {seq : ℕ → ℝ | (t : ℕ∞) < repCompletionTime D.toStrategy ((), seq)} := by
  have heq : {seq : ℕ → ℝ | (t : ℕ∞) < repCompletionTime D.toStrategy ((), seq)} =
      (fun seq : ℕ → ℝ ↦ (repCompletionTime D.toStrategy ((), seq) : ℝ≥0∞)) ⁻¹'
        Set.Ioi (t : ℝ≥0∞) := by
    ext seq; simp only [mem_ofPred_eq, mem_preimage, mem_Ioi]
    cases repCompletionTime D.toStrategy ((), seq) with
    | top => simp [ENat.natCast_lt_top]
    | coe k => simp
  rw [heq]
  exact ((measurable_repCompletionTime D.toStrategy).comp measurable_prodMk_left) measurableSet_Ioi

private lemma phase_tail_prob_le {n r : ℕ} (hr : 2 ≤ r) (hrn : r ^ 2 ≤ n)
    {C : ℝ} (hC : 100 ≤ C) (ℓ : ℕ) :
    sampleLaw.real {seq : ℕ → ℝ |
        ((ℓ * repPhaseSteps n r C : ℕ) : ℕ∞) <
          repCompletionTime (repPatienceStrategy n r).toStrategy ((), seq)} ≤
      (2 * (repBlockCount n r : ℝ) * Real.exp (-(repPhaseHits r C : ℝ) / 4)) ^ ℓ := by
  let T_C := repPhaseSteps n r C
  let δ_C := 2 * (repBlockCount n r : ℝ) * Real.exp (-(repPhaseHits r C : ℝ) / 4)
  induction ℓ with
  | zero => simp only [zero_mul, pow_zero]; exact measureReal_le_one
  | succ ℓ ih =>
    have hstep : (ℓ + 1) * T_C = ℓ * T_C + T_C := Nat.succ_mul ℓ T_C
    let t₀ := ℓ * T_C
    have hm : MeasurableSpace.comap (prefixHist t₀) inferInstance ≤ MeasurableSpace.pi :=
      (measurable_prefixHist t₀).comap_le
    let A_prev : Set (ℕ → ℝ) := {seq : ℕ → ℝ |
      (t₀ : ℕ∞) < repCompletionTime (repPatienceStrategy n r).toStrategy ((), seq)}
    let A_next : Set (ℕ → ℝ) := {seq : ℕ → ℝ |
      ((t₀ + T_C : ℕ) : ℕ∞) < repCompletionTime (repPatienceStrategy n r).toStrategy ((), seq)}
    have hA_prev_meas_m :
        MeasurableSet[MeasurableSpace.comap (prefixHist t₀) inferInstance] A_prev :=
      ⟨repStateOfHist n r t₀ ⁻¹' {a : PartialArray n | ¬ a.isComplete},
        PartialArray.measurableSet_isComplete.compl.preimage (measurable_repStateOfHist n r t₀),
        by ext seq; simp only [A_prev, mem_ofPred_eq, mem_preimage, ← not_le,
          repCompletionTime_le_iff (repPatienceStrategy n r).toStrategy ((), seq) t₀,
          repPatienceStrategy_stateSeq]⟩
    have hA_prev_meas : MeasurableSet A_prev := hm A_prev hA_prev_meas_m
    have hA_next_meas : MeasurableSet A_next :=
      measurableSet_lt_repCompletionTime (repPatienceStrategy n r) (t₀ + T_C)
    have hsub_prev : A_next ⊆ A_prev := fun _ hseq ↦ by
      simp only [A_next, A_prev, mem_ofPred_eq] at hseq ⊢
      exact lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_add_right t₀ T_C)) hseq
    let E : Fin (repBlockCount n r) → Set (ℕ → ℝ) := fun j ↦ {seq : ℕ → ℝ |
      repBlockUnfinished n r j (repStateSeq (repPatienceStrategy n r).toStrategy (t₀ + T_C) () seq)}
    have hpt_sum : ∀ seq : ℕ → ℝ,
        A_next.indicator (fun _ ↦ (1 : ℝ)) seq ≤
          ∑ j : Fin (repBlockCount n r), (E j).indicator (fun _ ↦ (1 : ℝ)) seq := by
      intro seq; by_cases hseq : seq ∈ A_next
      · obtain ⟨j₀, hj₀⟩ := repBlockUnfinished_of_lt_repCompletionTime (by omega) hrn hseq
        rw [indicator_of_mem hseq]
        exact (indicator_of_mem (s := E j₀) hj₀ (fun _ ↦ (1 : ℝ))).symm.trans_le
          (Finset.single_le_sum (fun j _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) seq)
            (Finset.mem_univ j₀))
      · rw [indicator_of_notMem hseq]
        exact Finset.sum_nonneg fun j _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) seq
    have hAnext_eq : sampleLaw.real A_next =
        ∫ seq in A_prev, A_next.indicator (fun _ ↦ (1 : ℝ)) seq ∂sampleLaw := by
      rw [← integral_indicator hA_prev_meas,
        show A_prev.indicator (A_next.indicator (fun _ ↦ (1 : ℝ))) =
          A_next.indicator (fun _ ↦ (1 : ℝ)) from by
            funext seq; by_cases h1 : seq ∈ A_next
            · simp [h1, hsub_prev h1]
            · by_cases h2 : seq ∈ A_prev <;> simp [h1, h2],
        show (fun _ : ℕ → ℝ ↦ (1 : ℝ)) = (1 : (ℕ → ℝ) → ℝ) from rfl,
        integral_indicator_one hA_next_meas]
    have hstep_bound : sampleLaw.real A_next ≤ δ_C * sampleLaw.real A_prev := by
      rw [hAnext_eq]
      have hint_E : ∀ j, Integrable ((E j).indicator (fun _ ↦ (1 : ℝ))) sampleLaw :=
        fun j ↦ (integrable_const (1 : ℝ)).indicator
          (measurableSet_repBlockUnfinished_seq n r j (t₀ + T_C))
      have h1 : ∫ seq in A_prev, A_next.indicator (fun _ ↦ (1 : ℝ)) seq ∂sampleLaw ≤
          ∑ j : Fin (repBlockCount n r),
            ∫ seq in A_prev, (E j).indicator (fun _ ↦ (1 : ℝ)) seq ∂sampleLaw := by
        refine (setIntegral_mono_on
          ((integrable_const (1 : ℝ)).indicator hA_next_meas).integrableOn
          (integrable_finsetSum _ fun j _ ↦ hint_E j).integrableOn hA_prev_meas
          fun seq _ ↦ hpt_sum seq).trans_eq ?_
        exact integral_finsetSum _ fun j _ ↦ (hint_E j).integrableOn
      have h2 : ∀ j : Fin (repBlockCount n r),
          ∫ seq in A_prev, (E j).indicator (fun _ ↦ (1 : ℝ)) seq ∂sampleLaw ≤
            (2 * Real.exp (-(repPhaseHits r C : ℝ) / 4)) * sampleLaw.real A_prev := fun j ↦ by
        rw [← setIntegral_condExp hm (hint_E j) hA_prev_meas_m]
        have hae_res : sampleLaw[(E j).indicator (fun _ ↦ (1 : ℝ)) |
            MeasurableSpace.comap (prefixHist t₀) inferInstance] ≤ᵐ[sampleLaw.restrict A_prev]
            fun _ ↦ 2 * Real.exp (-(repPhaseHits r C : ℝ) / 4) :=
          ae_restrict_of_ae ((condExp_indicator_repBlockUnfinished_le (by omega) hrn j t₀ T_C).mono
            fun _ hseq ↦ hseq.trans (one_phase_block_unfinished_prob_le hr hrn hC j))
        exact (setIntegral_mono_ae_restrict integrable_condExp.integrableOn
          (integrable_const _).integrableOn hae_res).trans_eq (by simp [mul_comm])
      refine h1.trans ((Finset.sum_le_sum fun j _ ↦ h2 j).trans_eq ?_)
      simp [δ_C, mul_assoc, mul_left_comm]
    rw [hstep, pow_succ']
    exact hstep_bound.trans (mul_le_mul_of_nonneg_left ih (by positivity))

/-- **Multi-phase tail decay for `repUpperStrategy`**: whenever `(repUpperParam n) ^ 2 ≤ n` and
`100 ≤ C`, the probability that `repUpperStrategy n` takes more than `ℓ * T_C` steps is at most
`δ_C ^ ℓ`, where `K = ⌈C r(n)^2⌉`, `T_C = ⌈2 K n / r(n)⌉`, and `δ_C = 2 m exp (-K / 4)`. -/
theorem repUpperStrategy_phase_tail_le {n : ℕ} (hrn : (repUpperParam n) ^ 2 ≤ n)
    {C : ℝ} (hC : 100 ≤ C) (ℓ : ℕ) :
    let K := Nat.ceil (C * (repUpperParam n : ℝ) ^ 2)
    let T_C := Nat.ceil (2 * (K : ℝ) * (n : ℝ) / (repUpperParam n : ℝ))
    let δ_C := 2 * (repBlockCount n (repUpperParam n) : ℝ) * Real.exp (-(K : ℝ) / 4)
    sampleLaw.real {seq : ℕ → ℝ |
        ((ℓ * T_C : ℕ) : ℕ∞) <
          repCompletionTime (repUpperStrategy n).toStrategy ((), seq)} ≤ δ_C ^ ℓ :=
  phase_tail_prob_le (le_max_left 2 _) hrn hC ℓ

private lemma enat_toENNReal_le_mul_tsum_phase {T_C : ℕ} (hT : 1 ≤ T_C) (τ : ℕ∞) :
    (τ : ℝ≥0∞) ≤ (T_C : ℝ≥0∞) *
      ∑' ℓ : ℕ, if ((ℓ * T_C : ℕ) : ℕ∞) < τ then (1 : ℝ≥0∞) else 0 := by
  cases τ with
  | top =>
    have hconst : (∑' ℓ : ℕ, if ((ℓ * T_C : ℕ) : ℕ∞) < (⊤ : ℕ∞) then (1 : ℝ≥0∞) else 0) =
        ∑' _ : ℕ, (1 : ℝ≥0∞) := tsum_congr fun ℓ ↦ by
      split_ifs with h1; · rfl
      · exact absurd (ENat.natCast_lt_top (ℓ * T_C)) h1
    have htop : (∑' _ : ℕ, (1 : ℝ≥0∞)) = ⊤ := by
      refine le_antisymm le_top ?_; by_contra hlt; rw [not_le] at hlt
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hlt.ne
      have hsum : (N : ℝ≥0∞) ≤ ∑' _ : ℕ, (1 : ℝ≥0∞) :=
        (by simp : (N : ℝ≥0∞) = ∑ _ ∈ Finset.range N, (1 : ℝ≥0∞)).trans_le
          (sum_le_tsum (Finset.range N))
      exact absurd (hsum.trans_lt hN) (lt_irrefl _)
    rw [ENat.toENNReal_top, hconst, htop, ENNReal.mul_top (Nat.cast_ne_zero.mpr (by omega))]
  | coe k =>
    rw [ENat.toENNReal_coe]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · let m := (k - 1) / T_C
      have hk_le : k ≤ T_C * (m + 1) := by
        have hdiv := Nat.div_add_mod (k - 1) T_C
        have hmod := Nat.mod_lt (k - 1) (by omega : 0 < T_C)
        have hmul : T_C * (m + 1) = T_C * m + T_C := Nat.mul_succ T_C m
        dsimp only [m] at hmul ⊢; omega
      have hsum_le : ((m + 1 : ℕ) : ℝ≥0∞) ≤
          ∑' ℓ : ℕ, if ((ℓ * T_C : ℕ) : ℕ∞) < (k : ℕ∞) then (1 : ℝ≥0∞) else 0 := by
        have hrange : ((m + 1 : ℕ) : ℝ≥0∞) = ∑ ℓ ∈ Finset.range (m + 1),
            if ((ℓ * T_C : ℕ) : ℕ∞) < (k : ℕ∞) then (1 : ℝ≥0∞) else 0 := by
          have h1 : ∀ ℓ ∈ Finset.range (m + 1),
              (if ((ℓ * T_C : ℕ) : ℕ∞) < (k : ℕ∞) then (1 : ℝ≥0∞) else 0) = 1 := fun ℓ hℓ ↦ by
            rw [Finset.mem_range] at hℓ
            have hℓ_le : ℓ * T_C < k := by
              have hmul : ℓ * T_C ≤ m * T_C := Nat.mul_le_mul_right T_C (by omega)
              have hdiv_le : m * T_C ≤ k - 1 := Nat.div_mul_le_self (k - 1) T_C; omega
            split_ifs with h2; · rfl
            · exact absurd (ENat.natCast_lt_natCast.mpr hℓ_le) h2
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rw [hrange]; exact sum_le_tsum (Finset.range (m + 1))
      calc (k : ℝ≥0∞) ≤ ((T_C * (m + 1) : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr hk_le
        _ = (T_C : ℝ≥0∞) * ((m + 1 : ℕ) : ℝ≥0∞) := Nat.cast_mul T_C (m + 1)
        _ ≤ (T_C : ℝ≥0∞) *
            ∑' ℓ : ℕ, if ((ℓ * T_C : ℕ) : ℕ∞) < (k : ℕ∞) then (1 : ℝ≥0∞) else 0 :=
          mul_le_mul_right hsum_le (T_C : ℝ≥0∞)

/-- **Tail-sum expectation bound**: whenever `2 ≤ r`, `r ^ 2 ≤ n`, `100 ≤ C`, and
`δ_C = 2 m exp (-K / 4) < 1`, the expected completion time of `repPatienceStrategy n r` is at
most `T_C / (1 - δ_C)`. -/
theorem repExpectedTime_le_of_phase_lt_one {n r : ℕ} (hr : 2 ≤ r) (hrn : r ^ 2 ≤ n)
    {C : ℝ} (hC : 100 ≤ C)
    (hδ : 2 * (repBlockCount n r : ℝ) * Real.exp (-(repPhaseHits r C : ℝ) / 4) < 1) :
    let K := Nat.ceil (C * (r : ℝ) ^ 2)
    let T_C := Nat.ceil (2 * (K : ℝ) * (n : ℝ) / (r : ℝ))
    let δ_C := 2 * (repBlockCount n r : ℝ) * Real.exp (-(K : ℝ) / 4)
    repExpectedTime (repPatienceStrategy n r).toStrategy ≤
      ENNReal.ofReal ((T_C : ℝ) / (1 - δ_C)) := by
  dsimp only
  let K := repPhaseHits r C; let T_C := repPhaseSteps n r C
  let δ_C := 2 * (repBlockCount n r : ℝ) * Real.exp (-(K : ℝ) / 4)
  have hT_pos : 1 ≤ T_C := by
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (n_pos_of_sq_le (by omega) hrn)
    have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
    exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
  have hδ_nn : 0 ≤ δ_C := by positivity
  have hmeas : ∀ ℓ : ℕ, MeasurableSet {seq : ℕ → ℝ |
      ((ℓ * T_C : ℕ) : ℕ∞) < repCompletionTime (repPatienceStrategy n r).toStrategy ((), seq)} :=
    fun ℓ ↦ measurableSet_lt_repCompletionTime (repPatienceStrategy n r) (ℓ * T_C)
  have htsum_meas : Measurable (fun seq : ℕ → ℝ ↦
      ∑' ℓ : ℕ, {seq' : ℕ → ℝ | ((ℓ * T_C : ℕ) : ℕ∞) <
        repCompletionTime (repPatienceStrategy n r).toStrategy ((), seq')}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) seq) := by
    simp_rw [tsum_eq_iSup_sum]
    exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun ℓ _ ↦
      measurable_const.indicator (hmeas ℓ)
  have hlint : repExpectedTime (repPatienceStrategy n r).toStrategy ≤
      (T_C : ℝ≥0∞) * ∑' ℓ : ℕ, sampleLaw {seq : ℕ → ℝ |
        ((ℓ * T_C : ℕ) : ℕ∞) <
          repCompletionTime (repPatienceStrategy n r).toStrategy ((), seq)} := by
    rw [repExpectedTime_toStrategy]
    calc ∫⁻ seq : ℕ → ℝ,
          (repCompletionTime (repPatienceStrategy n r).toStrategy ((), seq) : ℝ≥0∞) ∂sampleLaw
        ≤ ∫⁻ seq : ℕ → ℝ, (T_C : ℝ≥0∞) *
            ∑' ℓ : ℕ, {seq' : ℕ → ℝ | ((ℓ * T_C : ℕ) : ℕ∞) <
              repCompletionTime (repPatienceStrategy n r).toStrategy ((), seq')}.indicator
              (fun _ ↦ (1 : ℝ≥0∞)) seq ∂sampleLaw := by
          refine lintegral_mono fun seq ↦ (enat_toENNReal_le_mul_tsum_phase hT_pos _).trans_eq ?_
          congr 1; refine tsum_congr fun ℓ ↦ ?_
          split_ifs with h
          · exact (indicator_of_mem h (fun _ ↦ (1 : ℝ≥0∞))).symm
          · exact (indicator_of_notMem h (fun _ ↦ (1 : ℝ≥0∞))).symm
      _ = (T_C : ℝ≥0∞) * ∑' ℓ : ℕ, sampleLaw {seq : ℕ → ℝ |
            ((ℓ * T_C : ℕ) : ℕ∞) <
              repCompletionTime (repPatienceStrategy n r).toStrategy ((), seq)} := by
          rw [lintegral_const_mul _ htsum_meas,
            lintegral_tsum fun ℓ ↦ (measurable_const.indicator (hmeas ℓ)).aemeasurable]
          congr 1; refine tsum_congr fun ℓ ↦ ?_
          rw [lintegral_indicator (hmeas ℓ), lintegral_one,
            Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have htsum_le : (∑' ℓ : ℕ, sampleLaw {seq : ℕ → ℝ |
      ((ℓ * T_C : ℕ) : ℕ∞) < repCompletionTime (repPatienceStrategy n r).toStrategy ((), seq)}) ≤
      ENNReal.ofReal ((1 - δ_C)⁻¹) := by
    calc (∑' ℓ : ℕ, sampleLaw {seq : ℕ → ℝ |
          ((ℓ * T_C : ℕ) : ℕ∞) < repCompletionTime (repPatienceStrategy n r).toStrategy ((), seq)})
        ≤ ∑' ℓ : ℕ, ENNReal.ofReal (δ_C ^ ℓ) := tsum_le_tsum fun ℓ ↦ by
          rw [← ENNReal.ofReal_toReal (measure_ne_top sampleLaw _), ← measureReal_def]
          exact ENNReal.ofReal_le_ofReal (phase_tail_prob_le hr hrn hC ℓ)
      _ = ENNReal.ofReal (∑' ℓ : ℕ, δ_C ^ ℓ) := (ENNReal.ofReal_tsum_of_nonneg
          (fun ℓ ↦ pow_nonneg hδ_nn ℓ) (summable_geometric_of_lt_one hδ_nn hδ)).symm
      _ = ENNReal.ofReal ((1 - δ_C)⁻¹) := by rw [tsum_geometric_of_lt_one hδ_nn hδ]
  calc repExpectedTime (repPatienceStrategy n r).toStrategy
      ≤ (T_C : ℝ≥0∞) * ENNReal.ofReal ((1 - δ_C)⁻¹) :=
        hlint.trans (mul_le_mul_right htsum_le (T_C : ℝ≥0∞))
    _ = ENNReal.ofReal ((T_C : ℝ) / (1 - δ_C)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg T_C), div_eq_mul_inv]

/-- **Tail-sum expectation bound for `repUpperStrategy`**: specialization of
`repExpectedTime_le_of_phase_lt_one` to `r = repUpperParam n`. -/
theorem repExpectedTime_repUpperStrategy_le {n : ℕ} (hrn : (repUpperParam n) ^ 2 ≤ n)
    {C : ℝ} (hC : 100 ≤ C)
    (hδ : 2 * (repBlockCount n (repUpperParam n) : ℝ) *
      Real.exp (-(repPhaseHits (repUpperParam n) C : ℝ) / 4) < 1) :
    let K := Nat.ceil (C * (repUpperParam n : ℝ) ^ 2)
    let T_C := Nat.ceil (2 * (K : ℝ) * (n : ℝ) / (repUpperParam n : ℝ))
    let δ_C := 2 * (repBlockCount n (repUpperParam n) : ℝ) * Real.exp (-(K : ℝ) / 4)
    repExpectedTime (repUpperStrategy n).toStrategy ≤
      ENNReal.ofReal ((T_C : ℝ) / (1 - δ_C)) :=
  repExpectedTime_le_of_phase_lt_one (le_max_left 2 _) hrn hC hδ

private lemma eventually_four_mul_log_le :
    ∀ᶠ n : ℕ in atTop, 4 * Real.log (n : ℝ) ≤ (n : ℝ) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine (hlog.eventually (eventually_ge_atTop (15 : ℝ))).mono fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by rintro rfl; norm_num at hn))
  let u : ℝ := Real.log (n : ℝ) / 5
  have hu3 : 3 ≤ u := by dsimp only [u]; linarith
  have hu5 : u ^ 5 ≤ (n : ℝ) := by
    calc u ^ 5 ≤ (Real.exp u) ^ 5 := pow_le_pow_left₀ (by linarith)
          ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp u)) 5
      _ = Real.exp (5 * u) := by rw [← Real.exp_nat_mul]; ring_nf
      _ = (n : ℝ) := by rw [show 5 * u = Real.log (n : ℝ) by dsimp only [u]; ring,
          Real.exp_log hn_pos]
  calc 4 * Real.log (n : ℝ) = 20 * u := by dsimp only [u]; ring
    _ ≤ u ^ 4 * u := mul_le_mul_of_nonneg_right
        ((by norm_num : (20 : ℝ) ≤ 3 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hu3 4))
        (by linarith)
    _ ≤ (n : ℝ) := by ring_nf at hu5 ⊢; exact hu5

private lemma eventually_repUpperParam_bounds :
    ∀ᶠ n : ℕ in atTop,
      2 ≤ repUpperParam n ∧ (repUpperParam n) ^ 2 ≤ n ∧
      Real.sqrt (Real.log (n : ℝ)) ≤ (repUpperParam n : ℝ) ∧
      (repUpperParam n : ℝ) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_four_mul_log_le, hlog.eventually (eventually_ge_atTop (4 : ℝ))] with
    n hn4 hlog4
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith
  have hsqrt_ge : 2 ≤ Real.sqrt (Real.log (n : ℝ)) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hlog4
  have hr_eq : repUpperParam n = Nat.ceil (Real.sqrt (Real.log (n : ℝ))) := by
    rw [repUpperParam_def, max_eq_right (by exact_mod_cast hsqrt_ge.trans (Nat.le_ceil _))]
  have hr_lo : Real.sqrt (Real.log (n : ℝ)) ≤ (repUpperParam n : ℝ) := by
    rw [hr_eq]; exact Nat.le_ceil _
  have hr_hi : (repUpperParam n : ℝ) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
    rw [hr_eq]; have hlt := Nat.ceil_lt_add_one (Real.sqrt_nonneg (Real.log (n : ℝ))); linarith
  have hr_sq : (repUpperParam n) ^ 2 ≤ n := by
    have hsq_real : (repUpperParam n : ℝ) ^ 2 ≤ (n : ℝ) := by
      calc (repUpperParam n : ℝ) ^ 2 ≤ (2 * Real.sqrt (Real.log (n : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hr_hi 2
        _ = 4 * Real.log (n : ℝ) := by rw [mul_pow, Real.sq_sqrt hlog_nn]; ring
        _ ≤ (n : ℝ) := hn4
    exact_mod_cast hsq_real
  exact ⟨le_max_left 2 _, hr_sq, hr_lo, hr_hi⟩

private lemma eventually_phase_bounds {C : ℝ} (hC : 100 ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      2 ≤ repUpperParam n ∧ (repUpperParam n) ^ 2 ≤ n ∧
      (repPhaseSteps n (repUpperParam n) C : ℝ) ≤
        16 * C * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) ∧
      2 * (repBlockCount n (repUpperParam n) : ℝ) *
        Real.exp (-(repPhaseHits (repUpperParam n) C : ℝ) / 4) ≤ 2 * (n : ℝ) ^ (1 - C / 4) := by
  filter_upwards [eventually_repUpperParam_bounds, eventually_ge_atTop (4 : ℕ)] with n hparam hn4
  rcases hparam with ⟨hr2, hrn, hr_lo, hr_hi⟩
  let r := repUpperParam n; let K := repPhaseHits r C; let T_C := repPhaseSteps n r C
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hCr2_ge : 1 ≤ C * (r : ℝ) ^ 2 := by
    have hr_ge2 : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr2; nlinarith [sq_nonneg (r : ℝ)]
  have hK_lo : C * (r : ℝ) ^ 2 ≤ (K : ℝ) := Nat.le_ceil _
  have hK_hi : (K : ℝ) ≤ 2 * C * (r : ℝ) ^ 2 := by
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ C * (r : ℝ) ^ 2)
    change (K : ℝ) < C * (r : ℝ) ^ 2 + 1 at hlt; linarith
  have harg_ge : 1 ≤ 2 * (K : ℝ) * (n : ℝ) / (r : ℝ) := by
    have hdiv_ge1 : 1 ≤ (n : ℝ) / (r : ℝ) := (one_le_div hr_pos).mpr
      (by exact_mod_cast (by nlinarith : r ≤ r ^ 2).trans hrn)
    calc (1 : ℝ) ≤ 2 * (K : ℝ) * 1 := by linarith [hCr2_ge.trans hK_lo]
      _ ≤ 2 * (K : ℝ) * ((n : ℝ) / (r : ℝ)) := mul_le_mul_of_nonneg_left hdiv_ge1 (by positivity)
      _ = 2 * (K : ℝ) * (n : ℝ) / (r : ℝ) := by ring
  have hTC_hi : (T_C : ℝ) ≤ 16 * C * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (K : ℝ) * (n : ℝ) / (r : ℝ))
    change (T_C : ℝ) < 2 * (K : ℝ) * (n : ℝ) / (r : ℝ) + 1 at hlt
    have h4 : 4 * (K : ℝ) * (n : ℝ) / (r : ℝ) = 2 * (2 * (K : ℝ) * (n : ℝ) / (r : ℝ)) := by ring
    calc (T_C : ℝ) ≤ 4 * (K : ℝ) * (n : ℝ) / (r : ℝ) := by linarith
      _ ≤ 4 * (2 * C * (r : ℝ) ^ 2) * (n : ℝ) / (r : ℝ) := by gcongr
      _ = 8 * C * (n : ℝ) * (r : ℝ) := by field_simp [hr_pos.ne']; ring
      _ ≤ 8 * C * (n : ℝ) * (2 * Real.sqrt (Real.log (n : ℝ))) := by gcongr
      _ = 16 * C * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by ring
  have hm_le : (repBlockCount n r : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n r
  have hK_log : C * Real.log (n : ℝ) ≤ (K : ℝ) := by
    calc C * Real.log (n : ℝ) = C * (Real.sqrt (Real.log (n : ℝ))) ^ 2 := by
          rw [Real.sq_sqrt hlog_nn]
      _ ≤ C * (r : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hr_lo 2) (by linarith)
      _ ≤ (K : ℝ) := hK_lo
  have hexp_le : Real.exp (-(K : ℝ) / 4) ≤ (n : ℝ) ^ (-(C / 4)) := by
    rw [Real.rpow_def_of_pos hn_pos]; refine Real.exp_le_exp.mpr ?_
    have : Real.log (n : ℝ) * -(C / 4) = -(C * Real.log (n : ℝ)) / 4 := by ring
    linarith
  have hδ_le :
      2 * (repBlockCount n r : ℝ) * Real.exp (-(K : ℝ) / 4) ≤ 2 * (n : ℝ) ^ (1 - C / 4) := by
    calc 2 * (repBlockCount n r : ℝ) * Real.exp (-(K : ℝ) / 4)
        ≤ 2 * (n : ℝ) * (n : ℝ) ^ (-(C / 4)) := by gcongr
      _ = 2 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(C / 4))) := by rw [mul_assoc, Real.rpow_one]
      _ = 2 * (n : ℝ) ^ (1 - C / 4) := by rw [← Real.rpow_add hn_pos]; congr 2
  exact ⟨hr2, hrn, hTC_hi, hδ_le⟩

/-- **Eventual `ℝ≥0∞` upper bound on `repExpectedTime (repUpperStrategy n).toStrategy`**: there
exists `C > 0` such that `𝔼[τ_{S_{rep}^{(n)}}] ≤ ENNReal.ofReal (C * n * √(log n))` for all
sufficiently large `n`. -/
theorem eventually_repExpectedTime_repUpperStrategy_le :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      repExpectedTime (repUpperStrategy n).toStrategy ≤
        ENNReal.ofReal (C * (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by
  refine ⟨16000 / 9, by norm_num, ?_⟩
  filter_upwards [eventually_phase_bounds (C := 100) le_rfl, eventually_ge_atTop (2 : ℕ)] with
    n hn hn2
  rcases hn with ⟨_, hrn, hTC_hi, hδ_le⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hδ_lt : 2 * (repBlockCount n (repUpperParam n) : ℝ) *
      Real.exp (-(repPhaseHits (repUpperParam n) 100 : ℝ) / 4) ≤ 1 / 10 := by
    have hpow : (n : ℝ) ^ ((1 : ℝ) - 100 / 4) = ((n : ℝ) ^ (24 : ℕ))⁻¹ := by
      rw [show (1 : ℝ) - 100 / 4 = -((24 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
        Real.rpow_natCast]
    have hinv : ((n : ℝ) ^ (24 : ℕ))⁻¹ ≤ 1 / 20 := by
      rw [one_div]; exact inv_anti₀ (by norm_num)
        ((by norm_num : (20 : ℝ) ≤ (2 : ℝ) ^ (24 : ℕ)).trans
          (pow_le_pow_left₀ (by norm_num) (Nat.cast_le.mpr hn2) 24))
    rw [hpow] at hδ_le; linarith
  refine (repExpectedTime_repUpperStrategy_le hrn le_rfl (hδ_lt.trans_lt (by norm_num))).trans
    (ENNReal.ofReal_le_ofReal ?_)
  set δ := 2 * (repBlockCount n (repUpperParam n) : ℝ) *
    Real.exp (-(repPhaseHits (repUpperParam n) 100 : ℝ) / 4)
  have hinv_le : (1 - δ)⁻¹ ≤ (9 / 10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
  calc (repPhaseSteps n (repUpperParam n) 100 : ℝ) / (1 - δ)
      = (1 - δ)⁻¹ * (repPhaseSteps n (repUpperParam n) 100 : ℝ) := by rw [div_eq_mul_inv, mul_comm]
    _ ≤ (10 / 9 : ℝ) * (16 * 100 * (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) :=
        mul_le_mul (hinv_le.trans_eq (by norm_num)) hTC_hi (Nat.cast_nonneg _) (by norm_num)
    _ = (16000 / 9 : ℝ) * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by ring

private lemma isBigO_n_sqrt_log_of_eventually_le {f : ℕ → ℝ≥0∞}
    (hf : ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      f n ≤ ENNReal.ofReal (C * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)))) :
    (fun n : ℕ ↦ (f n).toReal) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
  obtain ⟨C, _, hev⟩ := hf
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have htoReal : (f n).toReal ≤ C * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg,
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _))]
  exact htoReal.trans_eq (by ring)

/-- **Expected completion time asymptotic bound**:
`𝔼[τ_{S_{rep}^{(n)}}] = O(n √(log n))` as `n → ∞`. -/
theorem repExpectedTime_repUpperStrategy_isBigO :
    (fun n : ℕ ↦ (repExpectedTime (repUpperStrategy n).toStrategy).toReal) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) :=
  isBigO_n_sqrt_log_of_eventually_le eventually_repExpectedTime_repUpperStrategy_le

/-- **Eventual `ℝ≥0∞` upper bound on the optimal with-replacement value**: there exists `C > 0`
such that `v_n^{rep} ≤ ENNReal.ofReal (C * n * √(log n))` for all sufficiently large `n`. -/
theorem eventually_optimalRepValue_le :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      optimalRepValue n ≤ ENNReal.ofReal (C * (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by
  obtain ⟨C, hC_pos, hev⟩ := eventually_repExpectedTime_repUpperStrategy_le
  exact ⟨C, hC_pos,
    hev.mono fun n hn ↦ (optimalRepValue_le (repUpperStrategy n).toStrategy).trans hn⟩

/-- **Optimal with-replacement completion time bound**:
`v_n^{rep} = O(n √(log n))` as `n → ∞`. -/
theorem optimalRepValue_isBigO :
    (fun n : ℕ ↦ (optimalRepValue n).toReal) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) :=
  isBigO_n_sqrt_log_of_eventually_le eventually_optimalRepValue_le

private lemma natCast_lt_of_ofReal_lt_toENNReal {T : ℕ} {y : ℝ} {τ : ℕ∞}
    (hTy : (T : ℝ) ≤ y) (hτ : ENNReal.ofReal y < (τ : ℝ≥0∞)) : (T : ℕ∞) < τ := by
  have h1 : (T : ℝ≥0∞) < (τ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast T]; exact (ENNReal.ofReal_le_ofReal hTy).trans_lt hτ
  cases τ with
  | top => exact ENat.natCast_lt_top T
  | coe k => rw [ENat.toENNReal_coe, Nat.cast_lt] at h1; exact ENat.natCast_lt_natCast.mpr h1

/-- **High-probability with-replacement upper bound**: for every `D > 0`, there exists `C_D > 0`
such that for all sufficiently large `n`,
`ℙ(τ_{S_{rep}^{(n)}} > C_D n √(log n)) ≤ n ^ (-D)`. -/
theorem hp_replacement_upper_bound {D : ℝ} (hD : 0 < D) :
    ∃ C_D : ℝ, 0 < C_D ∧ ∀ᶠ n : ℕ in atTop,
      sampleLaw.real {seq : ℕ → ℝ |
          ENNReal.ofReal (C_D * (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) <
            (repCompletionTime (repUpperStrategy n).toStrategy ((), seq) : ℝ≥0∞)} ≤
        (n : ℝ) ^ (-D) := by
  let C : ℝ := 100 + 4 * D
  have hC100 : 100 ≤ C := by dsimp only [C]; linarith
  refine ⟨16 * C, by linarith, ?_⟩
  filter_upwards [eventually_phase_bounds hC100, eventually_ge_atTop (2 : ℕ)] with n hn hn2
  rcases hn with ⟨_, hrn, hTC_hi, hδ_le⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsub : {seq : ℕ → ℝ |
      ENNReal.ofReal (16 * C * (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) <
        (repCompletionTime (repUpperStrategy n).toStrategy ((), seq) : ℝ≥0∞)} ⊆
      {seq : ℕ → ℝ |
        ((1 * repPhaseSteps n (repUpperParam n) C : ℕ) : ℕ∞) <
          repCompletionTime (repUpperStrategy n).toStrategy ((), seq)} := by
    intro seq hseq; simp only [mem_ofPred_eq, one_mul] at hseq ⊢
    exact natCast_lt_of_ofReal_lt_toENNReal hTC_hi hseq
  have htail := repUpperStrategy_phase_tail_le hrn hC100 1
  dsimp only at htail; rw [pow_one] at htail
  have hexp_le : (n : ℝ) ^ (1 - C / 4) ≤ (n : ℝ) ^ (-D - 1) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
      (by dsimp only [C]; linarith)
  have hpow_split : 2 * (n : ℝ) ^ (-D - 1) ≤ (n : ℝ) ^ (-D) := by
    have h2n : 2 * (n : ℝ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hn_pos]; exact_mod_cast hn2
    rw [show (n : ℝ) ^ (-D - 1) = (n : ℝ) ^ (-D) * (n : ℝ)⁻¹ by
      rw [show -D - 1 = -D + (-1 : ℝ) by ring, Real.rpow_add hn_pos, Real.rpow_neg_one]]
    calc 2 * ((n : ℝ) ^ (-D) * (n : ℝ)⁻¹) = (2 * (n : ℝ)⁻¹) * (n : ℝ) ^ (-D) := by ring
      _ ≤ 1 * (n : ℝ) ^ (-D) := mul_le_mul_of_nonneg_right h2n (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-D) := one_mul _
  exact (measureReal_mono hsub).trans (htail.trans (hδ_le.trans
    ((mul_le_mul_of_nonneg_left hexp_le (by norm_num)).trans hpow_split)))

private lemma dirac_prod_sampleLaw_real (s : Set (Unit × (ℕ → ℝ))) (hs : MeasurableSet s) :
    ((Measure.dirac ()).prod sampleLaw).real s = sampleLaw.real {seq : ℕ → ℝ | ((), seq) ∈ s} := by
  rw [measureReal_def, prod_dirac_unit_eq_map_prodMk sampleLaw,
    Measure.map_apply measurable_prodMk_left hs, ← measureReal_def]; rfl

/-- **Product-space high-probability with-replacement upper bound**: for every `D > 0`, there
exists `C_D > 0` such that for all sufficiently large `n` and
`S = (repUpperStrategy n).toStrategy`,
`(S.ν.prod sampleLaw).real {z | ENNReal.ofReal (C_D * n * √(log n)) < repCompletionTime S z} ≤
n ^ (-D)`. -/
theorem hp_replacement_upper_bound_prod {D : ℝ} (hD : 0 < D) :
    ∃ C_D : ℝ, 0 < C_D ∧ ∀ᶠ n : ℕ in atTop,
      let S := (repUpperStrategy n).toStrategy
      (S.ν.prod sampleLaw).real {z : S.Υ × (ℕ → ℝ) |
          ENNReal.ofReal (C_D * (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) <
            (repCompletionTime S z : ℝ≥0∞)} ≤
        (n : ℝ) ^ (-D) := by
  obtain ⟨C_D, hCD_pos, hev⟩ := hp_replacement_upper_bound hD
  exact ⟨C_D, hCD_pos, hev.mono fun n hn ↦ (dirac_prod_sampleLaw_real _
    ((measurable_repCompletionTime (repUpperStrategy n).toStrategy) measurableSet_Ioi)).trans_le hn⟩

end WithReplacementUpperBound

end Papers.arxiv_2606_32015
