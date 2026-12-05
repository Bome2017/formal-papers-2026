module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Pawlowski, Vincent Froese,
   "Computational Complexity of the Interval Ordering Problem", arXiv:2604.24237,
   https://arxiv.org/abs/2604.24237. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24237.SuperadditiveProperty
public import Papers.arxiv_2604_24237.ParameterizedAlphaAlgo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parameterized Complexity by Proper Subinterval Count `s_ℐ` — Definitions and Subroutines

This module formalizes the parameter `s_ℐ`, agreeable instances (`s_ℐ = 0`), the
`O(n² · 2^{s_ℐ})` cardinality bound on `ℰ_ℐ`, and the `TimeM ℕ` FPT enumeration subroutines for
**Theorem 8 (`thm:fpt-subintervals`)** in Section 6 of Pawlowski and Froese (`arXiv:2604.24237`).
Correctness and running-time bounds of the full solver are proved in
`Papers.arxiv_2604_24237.ParameterizedSubintervals`.

## Main definitions

* `Papers.arxiv_2604_24237.subintervalParam`: `s_ℐ`, the maximum number of proper subintervals
  in `ℐ` of any `I ∈ ℐ`.
* `Papers.arxiv_2604_24237.IsAgreeable`: instances with no proper subinterval containment.
* `Papers.arxiv_2604_24237.computeExposedBySubintervalsM`, `solveBySubintervalsM`.

## Main results

* `subintervalParam_eq_zero_iff_isAgreeable`: `s_ℐ = 0 ↔ IsAgreeable ℐ`.
* `card_exposedPartsFinset_le_of_subintervals`: `|ℰ_ℐ| ≤ 2 · |ℐ|² · 2^{s_ℐ}`.
-/

public section

namespace Papers.arxiv_2604_24237

open scoped BigOperators
open Cslib.Algorithms.Lean (TimeM)

/-! ### Parameter `s_ℐ`, agreeable instances, and `O(n² · 2^{s_ℐ})` bound -/

/-- The parameter `s_ℐ`: the maximum number of proper subintervals in `ℐ` of any interval `I ∈ ℐ`
(or `0` when `ℐ = ∅`). -/
noncomputable def subintervalParam (ℐ : Finset RealInterval) : ℕ :=
  ℐ.sup fun I => (properSubintervals ℐ I).card

theorem subintervalParam_eq_sup (ℐ : Finset RealInterval) :
    subintervalParam ℐ = ℐ.sup fun I => (properSubintervals ℐ I).card := by
  unfold subintervalParam; rfl

theorem card_properSubintervals_le_subintervalParam {ℐ : Finset RealInterval} {I : RealInterval}
    (hI : I ∈ ℐ) :
    (properSubintervals ℐ I).card ≤ subintervalParam ℐ :=
  Finset.le_sup (f := fun J => (properSubintervals ℐ J).card) hI

theorem subintervalParam_le_card (ℐ : Finset RealInterval) :
    subintervalParam ℐ ≤ ℐ.card := by
  rw [subintervalParam_eq_sup]
  exact Finset.sup_le fun I _ =>
    Finset.card_le_card (fun K hK => (mem_properSubintervals.mp hK).1)

/-- An interval instance `ℐ` is *agreeable* if no interval in `ℐ` is a proper subinterval of
another interval in `ℐ`. -/
def IsAgreeable (ℐ : Finset RealInterval) : Prop :=
  ∀ I ∈ ℐ, ∀ J ∈ ℐ, ¬ IsProperSubinterval J I

theorem isAgreeable_iff (ℐ : Finset RealInterval) :
    IsAgreeable ℐ ↔ ∀ I ∈ ℐ, ∀ J ∈ ℐ, ¬ IsProperSubinterval J I :=
  Iff.rfl

theorem subintervalParam_eq_zero_iff_isAgreeable (ℐ : Finset RealInterval) :
    subintervalParam ℐ = 0 ↔ IsAgreeable ℐ := by
  rw [subintervalParam_eq_sup, isAgreeable_iff]
  constructor
  · intro h I hI J hJ hsub
    have hle : (properSubintervals ℐ I).card ≤ 0 :=
      h ▸ Finset.le_sup (f := fun X => (properSubintervals ℐ X).card) hI
    have hmem : J ∈ properSubintervals ℐ I := mem_properSubintervals.mpr ⟨hJ, hsub⟩
    have hpos : 0 < (properSubintervals ℐ I).card := Finset.card_pos.mpr ⟨J, hmem⟩
    omega
  · intro h
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun I hI => ?_)
    have hemp : properSubintervals ℐ I = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro J hJ
      obtain ⟨hJ_mem, hsub⟩ := mem_properSubintervals.mp hJ
      exact h I hI J hJ_mem hsub
    simp [hemp]

/-- **Theorem 8 (`thm:fpt-subintervals`), cardinality bound**:
`|ℰ_ℐ| ≤ 2 · |ℐ|² · 2^{s_ℐ}` (`O(n² · 2^{s_ℐ})`). -/
theorem card_exposedPartsFinset_le_of_subintervals (ℐ : Finset RealInterval) :
    (exposedPartsFinset ℐ).card ≤ 2 * ℐ.card ^ 2 * 2 ^ subintervalParam ℐ := by
  classical
  let ep := endpointsFinset ℐ
  let pairs : Finset (ℝ × ℝ) := (ep ×ˢ ep).filter fun p => p.1 < p.2
  have hpairs_card : pairs.card ≤ 2 * ℐ.card ^ 2 := by
    let pairsSwap : Finset (ℝ × ℝ) := pairs.image Prod.swap
    have hdisj : Disjoint pairs pairsSwap := by
      rw [Finset.disjoint_left]
      intro p hp hps
      obtain ⟨_, hp_lt⟩ := Finset.mem_filter.mp hp
      obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hps
      obtain ⟨_, hq_lt⟩ := Finset.mem_filter.mp hq
      have h1 : q.2 = p.1 := congrArg Prod.fst hqp
      have h2 : q.1 = p.2 := congrArg Prod.snd hqp
      linarith
    have hsub : pairs ∪ pairsSwap ⊆ ep ×ˢ ep := by
      intro p hp
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
        exact Finset.mem_product.mpr ⟨hq2, hq1⟩
    have hswap_card : pairsSwap.card = pairs.card :=
      Finset.card_image_of_injective pairs Prod.swap_injective
    have hep_le : ep.card ≤ 2 * ℐ.card := card_endpointsFinset_le ℐ
    have h2le : 2 * pairs.card ≤ (ep ×ˢ ep).card := by
      calc 2 * pairs.card = pairs.card + pairsSwap.card := by omega
        _ = (pairs ∪ pairsSwap).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (ep ×ˢ ep).card := Finset.card_le_card hsub
    rw [Finset.card_product] at h2le
    have hmul : ep.card * ep.card ≤ (2 * ℐ.card) * (2 * ℐ.card) :=
      Nat.mul_le_mul hep_le hep_le
    have hsq : (2 * ℐ.card) * (2 * ℐ.card) = 4 * ℐ.card ^ 2 := by ring
    omega
  let validPairs : Finset (ℝ × ℝ) := pairs.filter fun p =>
    ∃ h : p.1 < p.2, (properSubintervals ℐ ⟨p.1, p.2, h⟩).card ≤ subintervalParam ℐ
  let coverSet : ℝ × ℝ → Finset (Set ℝ) := fun p =>
    if h : p.1 < p.2 then
      (properSubintervals ℐ ⟨p.1, p.2, h⟩).powerset.image fun Q =>
        (⟨p.1, p.2, h⟩ : RealInterval).toSet \ coveredArea Q
    else ∅
  have hsub_biUnion : exposedPartsFinset ℐ ⊆ validPairs.biUnion coverSet := by
    intro E hE_fin
    have hE : E ∈ exposedParts ℐ := mem_exposedPartsFinset.mp hE_fin
    obtain ⟨hEne, I, hI_mem, P, hP_sub, _, hE_eq⟩ := mem_exposedParts_iff.mp hE
    obtain ⟨cs, hcs⟩ := exists_intervalDecomposition_of_mem_exposedParts hE
    have hcs_eq := intervalComponents_eq hcs
    have hcs_ne : cs ≠ [] := by
      intro h; obtain ⟨x, hx⟩ := hEne
      rw [hcs.union_eq, h] at hx; simp at hx
    have hlen_pos : 0 < cs.length := List.length_pos_of_ne_nil hcs_ne
    set c0 := cs[0]'hlen_pos
    set clast := cs[cs.length - 1]'(Nat.sub_lt hlen_pos Nat.zero_lt_one)
    have hc0_mem : c0 ∈ cs := List.getElem_mem hlen_pos
    have hclast_mem : clast ∈ cs := List.getElem_mem (Nat.sub_lt hlen_pos Nat.zero_lt_one)
    have hab : c0.startPt < clast.endPt := by
      by_cases h1 : cs.length = 1
      · have : clast = c0 := by dsimp only [clast, c0]; congr 1; omega
        rw [this]; exact c0.lt
      · have hpw := (List.pairwise_iff_getElem.mp hcs.pairwise) 0 (cs.length - 1) hlen_pos
          (by omega) (by omega)
        linarith [c0.lt, clast.lt]
    have ha_ep : c0.startPt ∈ ep :=
      (exposedPart_component_endpoints_mem hE (hcs_eq ▸ hc0_mem)).1
    have hb_ep : clast.endPt ∈ ep :=
      (exposedPart_component_endpoints_mem hE (hcs_eq ▸ hclast_mem)).2
    let J : RealInterval := ⟨c0.startPt, clast.endPt, hab⟩
    have hJ_sub_I : J.toSet ⊆ I.toSet := by
      refine (RealInterval.toSet_subset_iff J I).mpr ⟨?_, ?_⟩
      · have ha_E : c0.startPt ∈ E := hcs.mem_iff.mpr ⟨c0, hc0_mem, c0.startPt_mem⟩
        exact (hE_eq ▸ ha_E).1.1
      · by_contra hgt; push Not at hgt
        set y := (max clast.startPt I.endPt + clast.endPt) / 2
        have hy_clast : y ∈ clast.toSet := by
          dsimp only [y]
          exact ⟨by linarith [le_max_left clast.startPt I.endPt, max_lt clast.lt hgt],
            by linarith [max_lt clast.lt hgt]⟩
        have hy_E : y ∈ E := hcs.mem_iff.mpr ⟨clast, hclast_mem, hy_clast⟩
        have hy_I : y < I.endPt := (hE_eq ▸ hy_E).1.2
        dsimp only [y] at hy_I
        linarith [le_max_right clast.startPt I.endPt, max_lt clast.lt hgt]
    have hcard_J : (properSubintervals ℐ J).card ≤ subintervalParam ℐ := by
      refine le_trans (Finset.card_le_card fun K hK => ?_)
        (card_properSubintervals_le_subintervalParam hI_mem)
      obtain ⟨hK_in, hK_sub⟩ := mem_properSubintervals.mp hK
      exact mem_properSubintervals.mpr ⟨hK_in, hK_sub.of_subset hJ_sub_I⟩
    have hvp : (c0.startPt, clast.endPt) ∈ validPairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha_ep, hb_ep⟩, hab⟩,
        hab, hcard_J⟩
    let Q : Finset RealInterval := P ∩ properSubintervals ℐ J
    have hQ_sub : Q ⊆ properSubintervals ℐ J := Finset.inter_subset_right
    have hE_eq_Q : E = J.toSet \ coveredArea Q := by
      ext x
      constructor
      · intro hxE
        obtain ⟨C, hC_mem, hxC⟩ := hcs.mem_iff.mp hxE
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hC_mem
        have hx1 : c0.startPt ≤ x := by
          rcases eq_or_lt_of_le (Nat.zero_le idx) with rfl | hpos
          · exact hxC.1
          · have hpw := (List.pairwise_iff_getElem.mp hcs.pairwise) 0 idx hlen_pos hidx hpos
            linarith [c0.lt, hxC.1]
        have hx2 : x < clast.endPt := by
          rcases eq_or_lt_of_le (show idx ≤ cs.length - 1 by omega) with heq | hlt
          · have : cs[idx]'hidx = clast := by dsimp only [clast]; congr 1
            rw [this] at hxC; exact hxC.2
          · have hpw := (List.pairwise_iff_getElem.mp hcs.pairwise) idx (cs.length - 1) hidx
              (by omega) hlt
            linarith [clast.lt, hxC.2]
        refine ⟨⟨hx1, hx2⟩, fun hxQ => (hE_eq ▸ hxE).2 ?_⟩
        exact coveredArea_mono Finset.inter_subset_left hxQ
      · rintro ⟨hxJ, hx_notQ⟩
        rw [← hE_eq]
        refine ⟨hJ_sub_I hxJ, fun hxP => hx_notQ ?_⟩
        obtain ⟨K, hKP, hxK⟩ := mem_coveredArea.mp hxP
        have hKs : c0.startPt < K.startPt := by
          by_contra hle; push Not at hle
          have ha_K : c0.startPt ∈ K.toSet := ⟨hle, lt_of_le_of_lt hxJ.1 hxK.2⟩
          have ha_E : c0.startPt ∈ E := hcs.mem_iff.mpr ⟨c0, hc0_mem, c0.startPt_mem⟩
          exact (hE_eq ▸ ha_E).2 (mem_coveredArea.mpr ⟨K, hKP, ha_K⟩)
        have hKe : K.endPt < clast.endPt := by
          by_contra hge; push Not at hge
          have hK_lt_b : K.startPt < clast.endPt := lt_of_le_of_lt hxK.1 hxJ.2
          set y := (max K.startPt clast.startPt + clast.endPt) / 2
          have hyK : y ∈ K.toSet := by
            dsimp only [y]
            exact ⟨by linarith [le_max_left K.startPt clast.startPt, max_lt hK_lt_b clast.lt],
              by linarith [max_lt hK_lt_b clast.lt, hge]⟩
          have hyE : y ∈ E := by
            refine hcs.mem_iff.mpr ⟨clast, hclast_mem, ?_⟩
            dsimp only [y]
            exact ⟨by linarith [le_max_right K.startPt clast.startPt, max_lt hK_lt_b clast.lt],
              by linarith [max_lt hK_lt_b clast.lt]⟩
          exact (hE_eq ▸ hyE).2 (mem_coveredArea.mpr ⟨K, hKP, hyK⟩)
        have hK_prop : IsProperSubinterval K J :=
          (RealInterval.isProperSubinterval_iff K J).mpr
            ⟨le_of_lt hKs, le_of_lt hKe, Or.inl hKs⟩
        exact mem_coveredArea.mpr ⟨K,
          Finset.mem_inter.mpr ⟨hKP, mem_properSubintervals.mpr ⟨hP_sub hKP, hK_prop⟩⟩, hxK⟩
    refine Finset.mem_biUnion.mpr ⟨(c0.startPt, clast.endPt), hvp, ?_⟩
    dsimp only [coverSet]
    simp only [hab, ↓reduceDIte]
    exact Finset.mem_image.mpr ⟨Q, Finset.mem_powerset.mpr hQ_sub, hE_eq_Q.symm⟩
  calc (exposedPartsFinset ℐ).card
      ≤ (validPairs.biUnion coverSet).card := Finset.card_le_card hsub_biUnion
    _ ≤ ∑ p ∈ validPairs, (coverSet p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ validPairs, 2 ^ subintervalParam ℐ := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨_, hlt, hcard⟩ := Finset.mem_filter.mp hp
        dsimp only [coverSet]
        simp only [hlt, ↓reduceDIte]
        calc ((properSubintervals ℐ ⟨p.1, p.2, hlt⟩).powerset.image _).card
            ≤ (properSubintervals ℐ ⟨p.1, p.2, hlt⟩).powerset.card := Finset.card_image_le
          _ = 2 ^ (properSubintervals ℐ ⟨p.1, p.2, hlt⟩).card := Finset.card_powerset _
          _ ≤ 2 ^ subintervalParam ℐ := Nat.pow_le_pow_right (by omega) hcard
    _ = validPairs.card * 2 ^ subintervalParam ℐ := by simp
    _ ≤ 2 * ℐ.card ^ 2 * 2 ^ subintervalParam ℐ :=
        Nat.mul_le_mul_right _ (le_trans (Finset.card_filter_le _ _) hpairs_card)

/-! ### FPT `TimeM ℕ` enumerator and solver for **Theorem 8 (`thm:fpt-subintervals`)** -/

/-- Filter compressed intervals lying strictly inside `(s, t)`: `s < c.l ∧ c.r < t`. -/
@[expose] def filterStrictSubsM (s t : ℕ) :
    List CompressedInterval → TimeM ℕ (List CompressedInterval)
  | [] => do
    TimeM.tick 1
    return []
  | c :: rest => do
    TimeM.tick 1
    let tail ← filterStrictSubsM s t rest
    if s < c.l ∧ c.r < t then
      return c :: tail
    else
      return tail

/-- Enumerate all `2^{subs.length}` compressed run-lists obtained by subtracting every subset of
`subs` from `runs`, prepending each result onto `acc`. -/
@[expose] def enumSubsetsRunsM :
    List CompressedInterval → List (ℕ × ℕ) → List (List (ℕ × ℕ)) →
      TimeM ℕ (List (List (ℕ × ℕ)))
  | [], runs, acc => do
    TimeM.tick 1
    return runs :: acc
  | c :: rest, runs, acc => do
    TimeM.tick 1
    let acc1 ← enumSubsetsRunsM rest runs acc
    let subRuns ← subtractIntervalFromRunsM c.l c.r runs
    enumSubsetsRunsM rest subRuns acc1

/-- Compute the exact deduplicated list of all non-empty exposed parts `ℰ_ℐ` in
`O(n⁴ · 2^{s_ℐ})` FPT time. -/
@[expose] def computeExposedBySubintervalsM (ci : CompressedInstance) (isCovered : Array Bool) :
    TimeM ℕ (List (List (ℕ × ℕ))) := do
  let m := ci.pts.size
  let n := ci.intervals.length
  TimeM.tick (2 * m + 2)
  let extremes ← buildCovExtremesAuxM isCovered m m (Array.replicate m 0) (Array.replicate m 0)
  forPairLoopM m (fun _ => true)
    (fun s t acc => do
      let ok ← hasIntervalExposedWitnessM ci.intervals s t
        (extremes.1.getD s s) (extremes.2.getD t t)
      if ok then
        let strictSubs ← filterStrictSubsM s t ci.intervals
        let raw ← enumSubsetsRunsM strictSubs [(s, t)] []
        let sorted ← mergeSortCostM (n + 1) runsLexLe raw
        let dedup ← dedupSortedM (n + 1) (fun a b => decide (a = b)) sorted
        TimeM.tick dedup.length
        return (dedup ++ acc)
      else
        return acc)
    m []

/-- Full FPT solver for **Theorem 8 (`thm:fpt-subintervals`)**: computes `optCost f ℐ` in
`O((n + 1)⁵ · 2^{s_ℐ})` time. -/
@[expose] noncomputable def solveBySubintervalsM (L : List RealInterval) (f : ℝ → ℝ) :
    TimeM ℕ (Option ℝ) := do
  let ci ← compressIntervalsM L
  let pre ← preprocCoveredIntervalsM ci
  let expList ← computeExposedBySubintervalsM ci pre.2.1
  let dp ← algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f
  sumTableComponentsM ci.pts.size dp pre.2.2.2

theorem computeExposedBySubintervalsM_eq (ci : CompressedInstance) (isCovered : Array Bool) :
    computeExposedBySubintervalsM ci isCovered = (do
      let m := ci.pts.size
      let n := ci.intervals.length
      TimeM.tick (2 * m + 2)
      let extremes ← buildCovExtremesAuxM isCovered m m (Array.replicate m 0) (Array.replicate m 0)
      forPairLoopM m (fun _ => true)
        (fun s t acc => do
          let ok ← hasIntervalExposedWitnessM ci.intervals s t
            (extremes.1.getD s s) (extremes.2.getD t t)
          if ok then
            let strictSubs ← filterStrictSubsM s t ci.intervals
            let raw ← enumSubsetsRunsM strictSubs [(s, t)] []
            let sorted ← mergeSortCostM (n + 1) runsLexLe raw
            let dedup ← dedupSortedM (n + 1) (fun a b => decide (a = b)) sorted
            TimeM.tick dedup.length
            return (dedup ++ acc)
          else
            return acc)
        m []) :=
  rfl

theorem solveBySubintervalsM_eq (L : List RealInterval) (f : ℝ → ℝ) :
    solveBySubintervalsM L f = (do
      let ci ← compressIntervalsM L
      let pre ← preprocCoveredIntervalsM ci
      let expList ← computeExposedBySubintervalsM ci pre.2.1
      let dp ← algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f
      sumTableComponentsM ci.pts.size dp pre.2.2.2) :=
  rfl

/-! ### Subroutine time & specification proofs -/

/-- Whether compressed run-list `runs` covers elementary grid cell `k`. -/
def runsCoverCell (runs : List (ℕ × ℕ)) (k : ℕ) : Prop :=
  ∃ q ∈ runs, q.1 ≤ k ∧ k < q.2

theorem runsCoverCell_iff (runs : List (ℕ × ℕ)) (k : ℕ) :
    runsCoverCell runs k ↔ ∃ q ∈ runs, q.1 ≤ k ∧ k < q.2 :=
  Iff.rfl

theorem filterStrictSubsM_time (s t : ℕ) (ivs : List CompressedInterval) :
    (filterStrictSubsM s t ivs).time = ivs.length + 1 := by
  induction ivs with
  | nil => simp [filterStrictSubsM]
  | cons c rest ih =>
    unfold filterStrictSubsM
    simp only [TimeM.time_bind, TimeM.time_tick, ih, List.length_cons]
    split_ifs <;> simp <;> omega

theorem filterStrictSubsM_spec (s t : ℕ) (ivs : List CompressedInterval) :
    let out := (filterStrictSubsM s t ivs).ret
    (ivs.Nodup → out.Nodup) ∧
    (∀ c, c ∈ out ↔ c ∈ ivs ∧ s < c.l ∧ c.r < t) := by
  induction ivs with
  | nil => simp [filterStrictSubsM]
  | cons c rest ih =>
    obtain ⟨ih_nd, ih_mem⟩ := ih
    unfold filterStrictSubsM
    simp only [TimeM.ret_bind]
    split_ifs with h
    · simp only [TimeM.ret_pure, List.mem_cons]
      refine ⟨fun hnd => ?_, fun d => ?_⟩
      · obtain ⟨hc_not, hnd_r⟩ := List.nodup_cons.mp hnd
        exact List.nodup_cons.mpr ⟨fun hmem => hc_not ((ih_mem c).mp hmem).1, ih_nd hnd_r⟩
      · rw [ih_mem d]
        constructor
        · rintro (rfl | ⟨hd, h1, h2⟩)
          · exact ⟨Or.inl rfl, h⟩
          · exact ⟨Or.inr hd, h1, h2⟩
        · rintro ⟨rfl | hd, h1, h2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hd, h1, h2⟩
    · simp only [TimeM.ret_pure, List.mem_cons]
      refine ⟨fun hnd => ih_nd (List.nodup_cons.mp hnd).2, fun d => ?_⟩
      rw [ih_mem d]
      constructor
      · rintro ⟨hd, h1, h2⟩; exact ⟨Or.inr hd, h1, h2⟩
      · rintro ⟨rfl | hd, h1, h2⟩
        · exact absurd ⟨h1, h2⟩ h
        · exact ⟨hd, h1, h2⟩

theorem enumSubsetsRunsM_length (subs : List CompressedInterval) (runs : List (ℕ × ℕ))
    (acc : List (List (ℕ × ℕ))) :
    (enumSubsetsRunsM subs runs acc).ret.length = acc.length + 2 ^ subs.length := by
  induction subs generalizing runs acc with
  | nil => simp [enumSubsetsRunsM]
  | cons c rest ih =>
    unfold enumSubsetsRunsM
    simp only [TimeM.ret_bind, List.length_cons, ih]
    have hpow : 2 ^ (rest.length + 1) = 2 ^ rest.length + 2 ^ rest.length := by ring
    omega

theorem enumSubsetsRunsM_mem_acc {subs : List CompressedInterval} {runs : List (ℕ × ℕ)}
    {acc : List (List (ℕ × ℕ))} {x : List (ℕ × ℕ)} (hx : x ∈ acc) :
    x ∈ (enumSubsetsRunsM subs runs acc).ret := by
  induction subs generalizing runs acc with
  | nil =>
    unfold enumSubsetsRunsM
    simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_cons]
    exact Or.inr hx
  | cons c rest ih =>
    unfold enumSubsetsRunsM
    simp only [TimeM.ret_bind]
    exact ih (ih hx)

theorem enumSubsetsRunsM_time_le {m R : ℕ} (subs : List CompressedInterval)
    (hbd_s : ∀ c ∈ subs, c.r < m) :
    ∀ (runs : List (ℕ × ℕ)) (acc : List (List (ℕ × ℕ))),
      runs.Pairwise (fun p q => p.2 < q.1) →
      (∀ q ∈ runs, q.1 < q.2 ∧ q.2 < m) →
      runs.length + subs.length ≤ R →
      (enumSubsetsRunsM subs runs acc).time + (R + 2) ≤ (R + 3) * 2 ^ subs.length := by
  induction subs with
  | nil =>
    intro runs acc _ _ _
    simp [enumSubsetsRunsM]; omega
  | cons c rest ih =>
    intro runs acc hpw hbd hlen
    have hc_m : c.r < m := hbd_s c List.mem_cons_self
    have hrest_m : ∀ d ∈ rest, d.r < m := fun d hd => hbd_s d (List.mem_cons_of_mem _ hd)
    obtain ⟨hpw_s, hbd_s', hlen_s, _⟩ := subtractIntervalFromRunsM_spec c.lt hc_m runs hpw hbd
    unfold enumSubsetsRunsM
    simp only [TimeM.time_bind, TimeM.time_tick, subtractIntervalFromRunsM_time, List.length_cons]
    have ht1 := ih hrest_m runs acc hpw hbd (by simp only [List.length_cons] at hlen; omega)
    have ht2 := ih hrest_m (subtractIntervalFromRunsM c.l c.r runs).ret
      (enumSubsetsRunsM rest runs acc).ret hpw_s hbd_s'
      (by simp only [List.length_cons] at hlen; omega)
    have hpow : (R + 3) * 2 ^ (rest.length + 1) =
        (R + 3) * 2 ^ rest.length + (R + 3) * 2 ^ rest.length := by ring
    simp only [List.length_cons] at hlen
    omega

theorem enumSubsetsRunsM_spec {m : ℕ} (subs : List CompressedInterval)
    (hbd_s : ∀ c ∈ subs, c.r < m) :
    ∀ (runs : List (ℕ × ℕ)) (acc : List (List (ℕ × ℕ))),
      runs.Pairwise (fun p q => p.2 < q.1) →
      (∀ q ∈ runs, q.1 < q.2 ∧ q.2 < m) →
      (∀ out ∈ (enumSubsetsRunsM subs runs acc).ret,
        out ∈ acc ∨
          (out.Pairwise (fun p q => p.2 < q.1) ∧
           (∀ q ∈ out, q.1 < q.2 ∧ q.2 < m) ∧
           out.length ≤ runs.length + subs.length ∧
           ∃ sub : List CompressedInterval, sub.Sublist subs ∧
             ∀ k : ℕ, runsCoverCell out k ↔
               runsCoverCell runs k ∧ ∀ c ∈ sub, ¬ (c.l ≤ k ∧ k < c.r))) ∧
      (∀ sub : List CompressedInterval, sub.Sublist subs →
        ∃ out ∈ (enumSubsetsRunsM subs runs acc).ret,
          out.Pairwise (fun p q => p.2 < q.1) ∧
          (∀ q ∈ out, q.1 < q.2 ∧ q.2 < m) ∧
          ∀ k : ℕ, runsCoverCell out k ↔
            runsCoverCell runs k ∧ ∀ c ∈ sub, ¬ (c.l ≤ k ∧ k < c.r)) := by
  induction subs with
  | nil =>
    intro runs acc hpw hbd
    unfold enumSubsetsRunsM
    simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_cons]
    constructor
    · intro out hout
      rcases hout with rfl | hacc
      · exact Or.inr ⟨hpw, hbd, le_refl _, [], List.Sublist.slnil, fun k => by simp⟩
      · exact Or.inl hacc
    · intro sub hsub
      cases hsub
      exact ⟨runs, Or.inl rfl, hpw, hbd, fun k => by simp⟩
  | cons c rest ih =>
    intro runs acc hpw hbd
    have hc_m : c.r < m := hbd_s c List.mem_cons_self
    have hrest_m : ∀ d ∈ rest, d.r < m := fun d hd => hbd_s d (List.mem_cons_of_mem _ hd)
    obtain ⟨hpw_s, hbd_s', hlen_s, hiff_s⟩ := subtractIntervalFromRunsM_spec c.lt hc_m runs hpw hbd
    set subRuns := (subtractIntervalFromRunsM c.l c.r runs).ret
    set acc1 := (enumSubsetsRunsM rest runs acc).ret
    obtain ⟨h1_fwd, h1_bwd⟩ := ih hrest_m runs acc hpw hbd
    obtain ⟨h2_fwd, h2_bwd⟩ := ih hrest_m subRuns acc1 hpw_s hbd_s'
    unfold enumSubsetsRunsM
    simp only [TimeM.ret_bind]
    constructor
    · intro out hout
      rcases h2_fwd out hout with hacc1 | ⟨hpw_o, hbd_o, hlen_o, sub', hsub', hcov_o⟩
      · rcases h1_fwd out hacc1 with hacc | ⟨hpw_o, hbd_o, hlen_o, sub', hsub', hcov_o⟩
        · exact Or.inl hacc
        · exact Or.inr ⟨hpw_o, hbd_o, by simp only [List.length_cons]; omega,
            sub', hsub'.cons c, hcov_o⟩
      · refine Or.inr ⟨hpw_o, hbd_o, by simp only [List.length_cons]; omega,
          c :: sub', hsub'.cons_cons c, fun k => ?_⟩
        rw [hcov_o k]
        simp only [runsCoverCell_iff, List.mem_cons, forall_eq_or_imp, hiff_s k]
        tauto
    · intro sub hsub
      cases hsub with
      | cons _ hsub' =>
        obtain ⟨out, hout1, hpw_o, hbd_o, hcov_o⟩ := h1_bwd sub hsub'
        exact ⟨out, enumSubsetsRunsM_mem_acc hout1, hpw_o, hbd_o, hcov_o⟩
      | cons_cons _ hsub' =>
        rename_i sub'
        obtain ⟨out, hout2, hpw_o, hbd_o, hcov_o⟩ := h2_bwd sub' hsub'
        refine ⟨out, hout2, hpw_o, hbd_o, fun k => ?_⟩
        rw [hcov_o k]
        simp only [runsCoverCell_iff, List.mem_cons, forall_eq_or_imp, hiff_s k]
        tauto

/-- Every run-list obtained from `[(s, t)]` by subtracting strictly interior intervals
`s < c.l ∧ c.r < t` is non-empty, valid, and preserves exact outer span `(s, t)`. -/
theorem valid_and_span_of_strict_subs {m s t : ℕ} (hst : s < t)
    {out : List (ℕ × ℕ)} (hpw : out.Pairwise (fun p q => p.2 < q.1))
    (hbd : ∀ q ∈ out, q.1 < q.2 ∧ q.2 < m)
    {sub : List CompressedInterval} (hsub_in : ∀ c ∈ sub, s < c.l ∧ c.r < t)
    (hcov : ∀ k : ℕ, runsCoverCell out k ↔
      runsCoverCell [(s, t)] k ∧ ∀ c ∈ sub, ¬ (c.l ≤ k ∧ k < c.r)) :
    IsValidCompressedRuns m out ∧ alphaRunsSpan out = (s, t) := by
  have hs_cov : runsCoverCell out s := by
    refine (hcov s).mpr ⟨⟨(s, t), List.mem_cons_self, le_refl _, hst⟩, fun c hc h => ?_⟩
    have := (hsub_in c hc).1; omega
  have ht1_cov : runsCoverCell out (t - 1) := by
    refine (hcov (t - 1)).mpr ⟨⟨(s, t), List.mem_cons_self, by omega, by omega⟩, fun c hc h => ?_⟩
    have := (hsub_in c hc).2; omega
  have hne : out ≠ [] := by
    rintro rfl
    obtain ⟨q, hq, _⟩ := hs_cov
    exact List.not_mem_nil hq
  refine ⟨isValidCompressedRuns_iff.mpr ⟨hne, hpw, hbd⟩, ?_⟩
  obtain ⟨q0, qs, hcons⟩ := List.exists_cons_of_ne_nil hne
  have hq0_mem : q0 ∈ out := by rw [hcons]; exact List.mem_cons_self
  have hq0_bd := hbd q0 hq0_mem
  have hq0_ge : s ≤ q0.1 := by
    have hq0_cov : runsCoverCell out q0.1 := ⟨q0, hq0_mem, le_refl _, hq0_bd.1⟩
    obtain ⟨⟨p, hp, hp1, _⟩, _⟩ := (hcov q0.1).mp hq0_cov
    rw [List.mem_singleton.mp hp] at hp1
    exact hp1
  have hq0_le : q0.1 ≤ s := by
    obtain ⟨q, hq, hq1, _⟩ := hs_cov
    rw [hcons, List.mem_cons] at hq
    rcases hq with rfl | hq'
    · exact hq1
    · have hlt := (List.pairwise_cons.mp (hcons ▸ hpw)).1 q hq'
      omega
  set ql := (q0 :: qs).getLast (List.cons_ne_nil _ _)
  have hql_mem : ql ∈ out := by rw [hcons]; exact List.getLast_mem _
  have hql_bd := hbd ql hql_mem
  have hql_le : ql.2 ≤ t := by
    have hql_cov : runsCoverCell out (ql.2 - 1) := ⟨ql, hql_mem, by omega, by omega⟩
    obtain ⟨⟨p, hp, _, hp2⟩, _⟩ := (hcov (ql.2 - 1)).mp hql_cov
    rw [List.mem_singleton.mp hp] at hp2
    omega
  have hql_ge : t ≤ ql.2 := by
    obtain ⟨q, hq, _, hq2⟩ := ht1_cov
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hq
    have hlen_pos : 0 < out.length := List.length_pos_of_ne_nil hne
    have hlast_eq : ql = out[out.length - 1]'(Nat.sub_lt hlen_pos Nat.zero_lt_one) := by
      dsimp only [ql]
      subst hcons
      exact List.getLast_eq_getElem (List.cons_ne_nil q0 qs)
    rcases eq_or_lt_of_le (show idx ≤ out.length - 1 by omega) with heq | hlt
    · have : out[idx]'hidx = ql := by rw [hlast_eq]; congr 1
      rw [this] at hq2; omega
    · have hpw_i := (List.pairwise_iff_getElem.mp hpw) idx (out.length - 1) hidx (by omega) hlt
      rw [← hlast_eq] at hpw_i
      omega
  rw [hcons, alphaRunsSpan_cons]
  exact Prod.ext (le_antisymm hq0_le hq0_ge) (le_antisymm hql_le hql_ge)

/-- Loop time lemma for `forPairLoopM` with constant `guardS := fun _ => true`. -/
theorem sub_forPairLoopM_time_le (m : ℕ)
    (body : ℕ → ℕ → List (List (ℕ × ℕ)) → TimeM ℕ (List (List (ℕ × ℕ))))
    (k B : ℕ) (hB : ∀ s < k, ∀ t < m, s < t → ∀ acc, (body s t acc).time ≤ B)
    (acc : List (List (ℕ × ℕ))) :
    (forPairLoopM m (fun _ => true) body k acc).time ≤ k * (m * (B + 1) + 2) + 1 :=
  forPairLoopM_time_le m (fun _ => true) body k B (fun s hs _ t ht hst a => hB s hs t ht hst a) acc

/-- Loop correctness & `Nodup` lemma for `forPairLoopM` with `guardS := fun _ => true`. -/
theorem sub_forPairLoopM_spec (m : ℕ)
    (body : ℕ → ℕ → List (List (ℕ × ℕ)) → TimeM ℕ (List (List (ℕ × ℕ))))
    (P : ℕ → ℕ → List (ℕ × ℕ) → Prop) (k : ℕ)
    (hbody : ∀ s < k, ∀ t < m, s < t → ∀ acc,
      acc.Nodup → (∀ x ∈ acc, ¬ P s t x) →
      (body s t acc).ret.Nodup ∧ (∀ x, x ∈ (body s t acc).ret ↔ x ∈ acc ∨ P s t x))
    (hdisj : ∀ s₁ t₁ s₂ t₂, s₁ < k → s₂ < k → t₁ < m → t₂ < m →
      (s₁ ≠ s₂ ∨ t₁ ≠ t₂) → ∀ x, P s₁ t₁ x → ¬ P s₂ t₂ x)
    (acc : List (List (ℕ × ℕ))) (hnd : acc.Nodup)
    (hacc : ∀ s < k, ∀ t < m, s < t → ∀ x ∈ acc, ¬ P s t x) :
    (forPairLoopM m (fun _ => true) body k acc).ret.Nodup ∧
    ∀ x, x ∈ (forPairLoopM m (fun _ => true) body k acc).ret ↔
      x ∈ acc ∨ ∃ s < k, ∃ t < m, s < t ∧ P s t x := by
  obtain ⟨hnd_r, hmem_r⟩ := forPairLoopM_spec m (fun _ => true) body P k
    (fun s hs _ => hbody s hs) hdisj acc hnd (fun s hs _ => hacc s hs)
  exact ⟨hnd_r, fun x => by simpa using hmem_r x⟩

/-- Every point `x ∈ [pts[s], pts[t])` in a strictly sorted grid lies in an elementary cell
`[pts[k], pts[k + 1])` with `s ≤ k < t`. -/
theorem exists_cell_of_mem_Ico {g : EndpointGrid} {s t : ℕ} (hst : s < t)
    (htm : t < g.pts.length) {x : ℝ}
    (hx1 : g.pts[s]'(lt_trans hst htm) ≤ x) (hx2 : x < g.pts[t]'htm) :
    ∃ k : ℕ, s ≤ k ∧ ∃ hkt : k < t,
      g.pts[k]'(lt_trans hkt htm) ≤ x ∧ x < g.pts[k + 1]'(lt_of_le_of_lt hkt htm) := by
  classical
  let S : Finset ℕ := (Finset.Ico s t).filter fun j =>
    ∃ hj : j < g.pts.length, g.pts[j]'hj ≤ x
  have hSne : S.Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_refl s, hst⟩, lt_trans hst htm, hx1⟩⟩
  set k := S.max' hSne
  have hk_S := Finset.max'_mem S hSne
  obtain ⟨hk_ico, hkm, hkx⟩ := Finset.mem_filter.mp hk_S
  obtain ⟨hks, hkt⟩ := Finset.mem_Ico.mp hk_ico
  refine ⟨k, hks, hkt, hkx, ?_⟩
  by_cases hkt1 : k + 1 < t
  · by_contra hge; push Not at hge
    have hk1_S : k + 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by omega, hkt1⟩, lt_trans hkt1 htm, hge⟩
    have := Finset.le_max' S (k + 1) hk1_S
    omega
  · have hk1_eq : k + 1 = t := by omega
    convert hx2 using 2

/-- Membership in `setOfRuns pts runs` on an elementary cell `[pts[k], pts[k + 1])` corresponds
cell-by-cell to `runsCoverCell runs k`. -/
theorem mem_setOfRuns_iff_runsCoverCell {g : EndpointGrid} {pts : Array ℝ}
    (hpts_eq : pts.toList = g.pts) {runs : List (ℕ × ℕ)}
    (hbd : ∀ q ∈ runs, q.1 < q.2 ∧ q.2 < pts.size)
    {k : ℕ} (hk1 : k + 1 < pts.size) {x : ℝ}
    (hx1 : pts[k]'(by omega) ≤ x) (hx2 : x < pts[k + 1]'hk1) :
    x ∈ setOfRuns pts runs ↔ runsCoverCell runs k := by
  have hsz : pts.size = g.pts.length := by rw [← Array.length_toList, hpts_eq]
  have hget : ∀ (i : ℕ) (hi : i < pts.size), pts[i]'hi = g.pts[i]'(hsz ▸ hi) := by
    intro i hi; simp only [← hpts_eq, Array.getElem_toList]
  rw [mem_setOfRuns, runsCoverCell_iff]
  constructor
  · rintro ⟨q, hq, hxq⟩
    have hqb := hbd q hq
    rw [array_getD_eq_getElem pts (lt_trans hqb.1 hqb.2),
      array_getD_eq_getElem pts hqb.2] at hxq
    refine ⟨q, hq, ?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have hge := g.getElem_le_getElem (hsz ▸ hk1) (hsz ▸ lt_trans hqb.1 hqb.2) (by omega)
      rw [← hget (k + 1) hk1, ← hget q.1 (lt_trans hqb.1 hqb.2)] at hge
      linarith [hxq.1]
    · by_contra hge; push Not at hge
      have hle := g.getElem_le_getElem (hsz ▸ hqb.2) (hsz ▸ by omega) hge
      rw [← hget q.2 hqb.2, ← hget k (by omega)] at hle
      linarith [hxq.2]
  · rintro ⟨q, hq, hq1, hq2⟩
    have hqb := hbd q hq
    refine ⟨q, hq, ?_⟩
    rw [array_getD_eq_getElem pts (lt_trans hqb.1 hqb.2),
      array_getD_eq_getElem pts hqb.2]
    have hle1 := g.getElem_le_getElem (hsz ▸ lt_trans hqb.1 hqb.2) (hsz ▸ by omega) hq1
    have hle2 := g.getElem_le_getElem (hsz ▸ hk1) (hsz ▸ hqb.2) (by omega)
    rw [← hget q.1 (lt_trans hqb.1 hqb.2), ← hget k (by omega)] at hle1
    rw [← hget (k + 1) hk1, ← hget q.2 hqb.2] at hle2
    exact ⟨le_trans hle1 hx1, lt_of_lt_of_le hx2 hle2⟩

end Papers.arxiv_2604_24237
