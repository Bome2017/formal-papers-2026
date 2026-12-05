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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2606_32015.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Online Monotone Array Completion: Coupon-Collector Upper Bound and Asymptotics

Formalization of the coupon-collector upper bound for the online monotone array completion game:
partitioning $[0, 1]$ into $n$ equal-length intervals $A_0, \dots, A_{n-1}$, defining the
deterministic coupon-collector strategy that places an arriving sample $x \in A_i$ at index $i$
precisely when index $i$ is still empty, proving that the strategy is well-defined, measurable,
and always executes legal monotone placements, computing its exact expected completion time
$n H_n$ via finite inclusion-exclusion and the binomial-harmonic identity, and deriving the
bounds $n \le v_n \le n H_n \le n (1 + \log n)$ and $n H_n / (n \log n) \to 1$.

## Main declarations

- `Papers.arxiv_2606_32015.couponInterval`: equal-length interval partition of $[0, 1]$, with
  measurability, pairwise disjointness, full coverage, and `unif01` probability identities.
- `Papers.arxiv_2606_32015.couponCollectorStrategy`: deterministic coupon-collector strategy
  (`DetStrategy n`), with state invariant, legality, and completion-time characterization.
- `Papers.arxiv_2606_32015.sum_Icc_neg_one_pow_mul_choose_div`: finite binomial-harmonic
  identity $\sum_{k=1}^n (-1)^{k-1} \binom{n}{k} / k = H_n$.
- `Papers.arxiv_2606_32015.expectedTime_couponCollectorStrategy`: exact expected completion time
  `expectedTime (couponCollectorStrategy n).toStrategy = n * ENNReal.ofReal (harmonic n)`.
- `Papers.arxiv_2606_32015.optimalValue_le_mul_harmonic`,
  `Papers.arxiv_2606_32015.optimalValue_le_one_add_mul_log`,
  `Papers.arxiv_2606_32015.optimalValue_lt_top`,
  `Papers.arxiv_2606_32015.toReal_optimalValue_le_mul_harmonic`,
  `Papers.arxiv_2606_32015.natCast_le_toReal_optimalValue`,
  `Papers.arxiv_2606_32015.tendsto_mul_harmonic_div_mul_log`: upper bounds, finiteness, and
  logarithmic asymptotics for $v_n$ and $n H_n$.

## Source correspondence

Corresponds to the elementary lower bound and coupon-collector upper bound in
`main.tex` (`arXiv:2606.32015v1`, Section 1).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2606_32015

/-! ### Interval Partition of `[0, 1]` -/

section CouponInterval

/-- Partition of $[0, 1]$ into $n$ intervals of equal length $1 / n$:
$[(i)/n, (i+1)/n)$ for $i + 1 < n$, and $[(n-1)/n, 1]$ for $i + 1 = n$. -/
noncomputable def couponInterval (n : ℕ) (i : Fin n) : Set ℝ :=
  if i.val + 1 < n then Set.Ico ((i.val : ℝ) / n) (((i.val : ℝ) + 1) / n)
  else Set.Icc ((i.val : ℝ) / n) 1

lemma couponInterval_def (n : ℕ) (i : Fin n) :
    couponInterval n i =
      if i.val + 1 < n then Set.Ico ((i.val : ℝ) / n) (((i.val : ℝ) + 1) / n)
      else Set.Icc ((i.val : ℝ) / n) 1 := rfl

lemma couponInterval_of_lt {n : ℕ} {i : Fin n} (hi : i.val + 1 < n) :
    couponInterval n i = Set.Ico ((i.val : ℝ) / n) (((i.val : ℝ) + 1) / n) := by
  simp [couponInterval_def, hi]

lemma couponInterval_of_last {n : ℕ} {i : Fin n} (hi : i.val + 1 = n) :
    couponInterval n i = Set.Icc ((i.val : ℝ) / n) 1 := by
  have hnot : ¬ i.val + 1 < n := by omega
  simp [couponInterval_def, hnot]

lemma measurableSet_couponInterval (n : ℕ) (i : Fin n) :
    MeasurableSet (couponInterval n i) := by
  rw [couponInterval_def]
  split_ifs
  · exact measurableSet_Ico
  · exact measurableSet_Icc

lemma couponInterval_subset_Icc (n : ℕ) (i : Fin n) :
    couponInterval n i ⊆ Set.Icc (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  have hi_le : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  intro x hx
  rw [couponInterval_def] at hx
  split_ifs at hx with h
  · refine ⟨le_trans (by positivity) hx.1, ?_⟩
    exact hx.2.le.trans ((div_le_one hn_pos).mpr hi_le)
  · exact ⟨le_trans (by positivity) hx.1, hx.2⟩

private lemma mem_couponInterval_bounds {n : ℕ} {i : Fin n} {x : ℝ}
    (hx : x ∈ couponInterval n i) :
    (i.val : ℝ) / n ≤ x ∧ x ≤ ((i.val : ℝ) + 1) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  rw [couponInterval_def] at hx
  split_ifs at hx with h
  · exact ⟨hx.1, hx.2.le⟩
  · have hlast : i.val + 1 = n := by omega
    have h1 : (((i.val : ℝ) + 1) / n) = 1 := by
      have hcast : (i.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hlast
      rw [hcast, div_self hn_pos.ne']
    exact ⟨hx.1, hx.2.trans_eq h1.symm⟩

lemma pairwise_disjoint_couponInterval (n : ℕ) :
    Pairwise (fun i j : Fin n ↦ Disjoint (couponInterval n i) (couponInterval n j)) := by
  have wlog_lt : ∀ ⦃a b : Fin n⦄, a.val < b.val →
      Disjoint (couponInterval n a) (couponInterval n b) := by
    intro a b hab
    have ha_lt : a.val + 1 < n := Nat.lt_of_le_of_lt hab b.isLt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr b.pos
    rw [couponInterval_of_lt ha_lt, Set.disjoint_left]
    intro x hxa hxb
    have hxb_lo : (b.val : ℝ) / n ≤ x := (mem_couponInterval_bounds hxb).1
    have hab_real : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast hab
    have hdiv : ((a.val : ℝ) + 1) / n ≤ (b.val : ℝ) / n :=
      div_le_div_of_nonneg_right hab_real hn_pos.le
    linarith [hxa.2]
  intro i j hij
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact wlog_lt hlt
  · exact (wlog_lt hgt).symm

lemma iUnion_couponInterval_eq_Icc {n : ℕ} (hn : 0 < n) :
    (⋃ i : Fin n, couponInterval n i) = Set.Icc (0 : ℝ) 1 := by
  refine Set.Subset.antisymm (Set.iUnion_subset (couponInterval_subset_Icc n)) ?_
  intro x hx
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases hx.2.eq_or_lt with rfl | hx_lt
  · let i : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    have hi_last : i.val + 1 = n := Nat.sub_add_cancel hn
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rw [couponInterval_of_last hi_last]
    have hle : ((i.val : ℝ) / n) ≤ 1 := by
      rw [div_le_one hn_pos]
      exact_mod_cast i.isLt.le
    exact ⟨hle, le_rfl⟩
  · let k : ℕ := Nat.floor ((n : ℝ) * x)
    have hnx_nn : 0 ≤ (n : ℝ) * x := mul_nonneg hn_pos.le hx.1
    have hnx_lt : (n : ℝ) * x < n := by nlinarith
    have hk_lt : k < n := by
      by_contra hnot
      have hge : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_not_lt hnot
      linarith [Nat.floor_le hnx_nn]
    let i : Fin n := ⟨k, hk_lt⟩
    have hlo : (i.val : ℝ) / n ≤ x := by
      rw [div_le_iff₀ hn_pos, mul_comm]
      exact Nat.floor_le hnx_nn
    have hhi : x < ((i.val : ℝ) + 1) / n := by
      rw [lt_div_iff₀ hn_pos, mul_comm]
      exact Nat.lt_floor_add_one ((n : ℝ) * x)
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rw [couponInterval_def]
    split_ifs
    · exact ⟨hlo, hhi⟩
    · exact ⟨hlo, hx.2⟩

lemma unif01_couponInterval (n : ℕ) (i : Fin n) :
    unif01 (couponInterval n i) = ENNReal.ofReal (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  have hi_nn : 0 ≤ (i.val : ℝ) / n := by positivity
  rw [couponInterval_def]
  split_ifs with h
  · have hi1_le : ((i.val : ℝ) + 1) / n ≤ 1 := by
      rw [div_le_one hn_pos]
      exact_mod_cast h.le
    have hle : (i.val : ℝ) / n ≤ ((i.val : ℝ) + 1) / n :=
      div_le_div_of_nonneg_right (by linarith) hn_pos.le
    rw [unif01_Ico hi_nn hi1_le hle]
    congr 1
    field_simp
    ring
  · have hlast : i.val + 1 = n := by omega
    have hle : (i.val : ℝ) / n ≤ 1 := by
      rw [div_le_one hn_pos]
      exact_mod_cast i.isLt.le
    rw [unif01_Icc hi_nn le_rfl hle]
    congr 1
    have hcast : (i.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hlast
    rw [← div_self hn_pos.ne', ← hcast]
    field_simp
    ring

lemma unif01_real_couponInterval (n : ℕ) (i : Fin n) :
    unif01.real (couponInterval n i) = 1 / (n : ℝ) := by
  rw [measureReal_def, unif01_couponInterval, ENNReal.toReal_ofReal (by positivity)]

lemma unif01_biUnion_couponInterval {n : ℕ} (S : Finset (Fin n)) :
    unif01.real (⋃ i ∈ S, couponInterval n i) = (S.card : ℝ) / n := by
  have hdisj : Set.PairwiseDisjoint (↑S : Set (Fin n)) (couponInterval n) :=
    fun i _ j _ hij ↦ pairwise_disjoint_couponInterval n hij
  rw [measureReal_biUnion_finset hdisj (fun i _ ↦ measurableSet_couponInterval n i)]
  simp only [unif01_real_couponInterval, Finset.sum_const, nsmul_eq_mul]
  ring

lemma unif01_real_compl_biUnion_couponInterval {n : ℕ} (S : Finset (Fin n)) :
    unif01.real {x : ℝ | ∀ i ∈ S, x ∉ couponInterval n i} = 1 - (S.card : ℝ) / n := by
  have hset : {x : ℝ | ∀ i ∈ S, x ∉ couponInterval n i} = (⋃ i ∈ S, couponInterval n i)ᶜ := by
    ext x
    simp
  have hmeas : MeasurableSet (⋃ i ∈ S, couponInterval n i) :=
    Finset.measurableSet_biUnion S (fun i _ ↦ measurableSet_couponInterval n i)
  rw [hset, measureReal_compl hmeas, probReal_univ, unif01_biUnion_couponInterval S]

lemma unif01_compl_biUnion_couponInterval {n : ℕ} (S : Finset (Fin n)) :
    unif01 {x : ℝ | ∀ i ∈ S, x ∉ couponInterval n i} =
      ENNReal.ofReal (1 - (S.card : ℝ) / n) := by
  rw [← unif01_real_compl_biUnion_couponInterval S, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top unif01 _)]

end CouponInterval

/-! ### Coupon-Collector Deterministic Strategy -/

section CouponCollectorStrategy

/-- Single-step decision rule of the coupon-collector strategy for length `n`:
if `x ∈ couponInterval n i` and no prior sample in `hist` lies in `couponInterval n i`, place
`x` at coordinate `i`; otherwise discard `x`. -/
noncomputable def couponCollectorDecide (n t : ℕ) (hist : Fin t → ℝ) (x : ℝ) : Move n := by
  classical
  exact if h : ∃ i : Fin n, x ∈ couponInterval n i ∧ ∀ s : Fin t, hist s ∉ couponInterval n i then
    .place h.choose
  else
    .discard

lemma couponCollectorDecide_eq_place_iff {n t : ℕ} {hist : Fin t → ℝ} {x : ℝ} {j : Fin n} :
    couponCollectorDecide n t hist x = .place j ↔
      x ∈ couponInterval n j ∧ ∀ s : Fin t, hist s ∉ couponInterval n j := by
  classical
  dsimp only [couponCollectorDecide]
  split_ifs with h
  · constructor
    · intro hplace
      have hj : h.choose = j := Move.place.inj hplace
      exact hj ▸ h.choose_spec
    · rintro ⟨hxj, hhist⟩
      have hdisj : ¬ Disjoint (couponInterval n h.choose) (couponInterval n j) :=
        Set.not_disjoint_iff.mpr ⟨x, h.choose_spec.1, hxj⟩
      have hEq : h.choose = j := by
        by_contra hne
        exact hdisj (pairwise_disjoint_couponInterval n hne)
      rw [hEq]
  · constructor
    · intro hdisc
      cases hdisc
    · rintro ⟨hxj, hhist⟩
      exact absurd ⟨j, hxj, hhist⟩ h

lemma couponCollectorDecide_eq_discard_iff {n t : ℕ} {hist : Fin t → ℝ} {x : ℝ} :
    couponCollectorDecide n t hist x = .discard ↔
      ¬ ∃ i : Fin n, x ∈ couponInterval n i ∧ ∀ s : Fin t, hist s ∉ couponInterval n i := by
  classical
  dsimp only [couponCollectorDecide]
  split_ifs with h
  · simp [h]
  · simp [h]

private lemma measurableSet_preimage_couponCollectorDecide_place (n t : ℕ) (j : Fin n) :
    MeasurableSet {p : (Fin t → ℝ) × ℝ | couponCollectorDecide n t p.1 p.2 = .place j} := by
  have heq : {p : (Fin t → ℝ) × ℝ | couponCollectorDecide n t p.1 p.2 = .place j} =
      (Prod.snd ⁻¹' couponInterval n j) ∩
        ⋂ s : Fin t, (fun p : (Fin t → ℝ) × ℝ ↦ p.1 s) ⁻¹' (couponInterval n j)ᶜ := by
    ext p
    simp [couponCollectorDecide_eq_place_iff]
  rw [heq]
  refine (measurable_snd (measurableSet_couponInterval n j)).inter ?_
  refine MeasurableSet.iInter fun s ↦ ?_
  exact ((measurable_pi_apply s).comp measurable_fst) (measurableSet_couponInterval n j).compl

lemma measurable_couponCollectorDecide (n t : ℕ) :
    Measurable (fun p : (Fin t → ℝ) × ℝ ↦ couponCollectorDecide n t p.1 p.2) := by
  refine measurable_to_countable' fun mv ↦ ?_
  cases mv with
  | place j => exact measurableSet_preimage_couponCollectorDecide_place n t j
  | discard =>
    have heq : (fun p : (Fin t → ℝ) × ℝ ↦ couponCollectorDecide n t p.1 p.2) ⁻¹' {Move.discard} =
        (⋃ j : Fin n,
          {p : (Fin t → ℝ) × ℝ | couponCollectorDecide n t p.1 p.2 = .place j})ᶜ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq, couponCollectorDecide_eq_discard_iff,
        couponCollectorDecide_eq_place_iff]
    rw [heq]
    exact (MeasurableSet.iUnion (measurableSet_preimage_couponCollectorDecide_place n t)).compl

/-- The deterministic coupon-collector strategy for arrays of length `n`: reserves coordinate `i`
for `couponInterval n i` and places the first sample falling in `couponInterval n i` there. -/
noncomputable def couponCollectorStrategy (n : ℕ) : DetStrategy n where
  decide t hist x := couponCollectorDecide n t hist x
  measurable_decide t := measurable_couponCollectorDecide n t

lemma couponCollectorStrategy_decide (n t : ℕ) (hist : Fin t → ℝ) (x : ℝ) :
    (couponCollectorStrategy n).decide t hist x = couponCollectorDecide n t hist x := rfl

lemma couponCollectorStrategy_state_invariant (n t : ℕ) (seq : ℕ → ℝ) :
    (∀ i : Fin n,
        ((stateSeq (couponCollectorStrategy n).toStrategy t () seq).entries i).isSome = true ↔
          ∃ s < t, seq s ∈ couponInterval n i) ∧
      (∀ i : Fin n, ∀ y : ℝ,
        (stateSeq (couponCollectorStrategy n).toStrategy t () seq).entries i = some y →
          y ∈ couponInterval n i) := by
  induction t with
  | zero =>
    have h0 : stateSeq (couponCollectorStrategy n).toStrategy 0 () seq = PartialArray.empty n := rfl
    rw [h0]
    simp
  | succ t ih =>
    rcases ih with ⟨ih_some, ih_mem⟩
    let S := (couponCollectorStrategy n).toStrategy
    let a := stateSeq S t () seq
    have hstep : stateSeq S (t + 1) () seq =
        a.applyMove (seq t) (couponCollectorDecide n t (prefixHist t seq) (seq t)) := rfl
    by_cases hplace :
        ∃ j : Fin n, seq t ∈ couponInterval n j ∧
          ∀ s : Fin t, prefixHist t seq s ∉ couponInterval n j
    · rcases hplace with ⟨j, hxj, hhist⟩
      have hdec : couponCollectorDecide n t (prefixHist t seq) (seq t) = .place j :=
        couponCollectorDecide_eq_place_iff.mpr ⟨hxj, hhist⟩
      have hj_none : a.entries j = none := by
        cases hj_entry : a.entries j with
        | none => rfl
        | some y =>
          have htrue : (a.entries j).isSome = true := by simp [hj_entry]
          obtain ⟨s, hs_lt, hs_mem⟩ := (ih_some j).mp htrue
          exact absurd (by simpa using hs_mem) (hhist ⟨s, hs_lt⟩)
      have hj_can : a.CanPlaceAt (seq t) j := by
        refine ⟨couponInterval_subset_Icc n j hxj, ?_, ?_⟩
        · intro i hij y hy
          have hy_mem : y ∈ couponInterval n i := ih_mem i y hy
          have hy_hi : y ≤ ((i.val : ℝ) + 1) / n := (mem_couponInterval_bounds hy_mem).2
          have hx_lo : (j.val : ℝ) / n ≤ seq t := (mem_couponInterval_bounds hxj).1
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr j.pos
          have hij_real : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
          have hdiv : ((i.val : ℝ) + 1) / n ≤ (j.val : ℝ) / n :=
            div_le_div_of_nonneg_right hij_real hn_pos.le
          linarith
        · intro k hjk z hz
          have hz_mem : z ∈ couponInterval n k := ih_mem k z hz
          have hx_hi : seq t ≤ ((j.val : ℝ) + 1) / n := (mem_couponInterval_bounds hxj).2
          have hz_lo : (k.val : ℝ) / n ≤ z := (mem_couponInterval_bounds hz_mem).1
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr k.pos
          have hjk_real : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast hjk
          have hdiv : ((j.val : ℝ) + 1) / n ≤ (k.val : ℝ) / n :=
            div_le_div_of_nonneg_right hjk_real hn_pos.le
          linarith
      have ha_next : stateSeq S (t + 1) () seq = a.place (seq t) j hj_can := by
        rw [hstep, hdec, PartialArray.applyMove_of_legal hj_none hj_can]
      constructor
      · intro i
        rw [ha_next, PartialArray.place_entries]
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self, Option.isSome_some, true_iff]
          exact ⟨t, Nat.lt_succ_self t, hxj⟩
        · rw [Function.update_of_ne hij, ih_some i]
          have hxi_not : seq t ∉ couponInterval n i := by
            intro hxi
            exact Set.disjoint_left.mp (pairwise_disjoint_couponInterval n hij) hxi hxj
          constructor
          · rintro ⟨s, hs, hsmem⟩
            exact ⟨s, Nat.lt_succ_of_lt hs, hsmem⟩
          · rintro ⟨s, hs, hsmem⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
            · exact ⟨s, hlt, hsmem⟩
            · exact absurd hsmem hxi_not
      · intro i y hy
        rw [ha_next, PartialArray.place_entries] at hy
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self, Option.some.injEq] at hy
          exact hy ▸ hxj
        · rw [Function.update_of_ne hij] at hy
          exact ih_mem i y hy
    · have hdec : couponCollectorDecide n t (prefixHist t seq) (seq t) = .discard :=
        couponCollectorDecide_eq_discard_iff.mpr hplace
      have ha_next : stateSeq S (t + 1) () seq = a := by
        rw [hstep, hdec, PartialArray.applyMove_discard]
      constructor
      · intro i
        rw [ha_next, ih_some i]
        constructor
        · rintro ⟨s, hs, hsmem⟩
          exact ⟨s, Nat.lt_succ_of_lt hs, hsmem⟩
        · rintro ⟨s, hs, hsmem⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
          · exact ⟨s, hlt, hsmem⟩
          · by_contra hnot
            refine hplace ⟨i, hsmem, fun r hr ↦ ?_⟩
            exact hnot ⟨r.val, r.isLt, by simpa using hr⟩
      · intro i y hy
        rw [ha_next] at hy
        exact ih_mem i y hy

lemma couponCollectorStrategy_entries_isSome_iff (n t : ℕ) (seq : ℕ → ℝ) (i : Fin n) :
    ((stateSeq (couponCollectorStrategy n).toStrategy t () seq).entries i).isSome = true ↔
      ∃ s < t, seq s ∈ couponInterval n i :=
  (couponCollectorStrategy_state_invariant n t seq).1 i

lemma couponCollectorStrategy_entries_mem_couponInterval (n t : ℕ) (seq : ℕ → ℝ) (i : Fin n)
    {y : ℝ}
    (hy : (stateSeq (couponCollectorStrategy n).toStrategy t () seq).entries i = some y) :
    y ∈ couponInterval n i :=
  (couponCollectorStrategy_state_invariant n t seq).2 i y hy

lemma isLegalMove_couponCollectorStrategy (n t : ℕ) (seq : ℕ → ℝ) :
    (stateSeq (couponCollectorStrategy n).toStrategy t () seq).IsLegalMove (seq t)
      ((couponCollectorStrategy n).decide t (prefixHist t seq) (seq t)) := by
  rw [couponCollectorStrategy_decide]
  by_cases hplace :
      ∃ j : Fin n, seq t ∈ couponInterval n j ∧
        ∀ s : Fin t, prefixHist t seq s ∉ couponInterval n j
  · rcases hplace with ⟨j, hxj, hhist⟩
    rw [couponCollectorDecide_eq_place_iff.mpr ⟨hxj, hhist⟩, PartialArray.isLegalMove_place]
    have hj_none : (stateSeq (couponCollectorStrategy n).toStrategy t () seq).entries j = none := by
      cases hj_entry : (stateSeq (couponCollectorStrategy n).toStrategy t () seq).entries j with
      | none => rfl
      | some y =>
        have htrue :
            ((stateSeq (couponCollectorStrategy n).toStrategy t () seq).entries j).isSome =
              true := by
          simp [hj_entry]
        obtain ⟨s, hs_lt, hs_mem⟩ :=
          (couponCollectorStrategy_entries_isSome_iff n t seq j).mp htrue
        exact absurd (by simpa using hs_mem) (hhist ⟨s, hs_lt⟩)
    refine ⟨hj_none, couponInterval_subset_Icc n j hxj, ?_, ?_⟩
    · intro i hij y hy
      have hy_mem : y ∈ couponInterval n i :=
        couponCollectorStrategy_entries_mem_couponInterval n t seq i hy
      have hy_hi : y ≤ ((i.val : ℝ) + 1) / n := (mem_couponInterval_bounds hy_mem).2
      have hx_lo : (j.val : ℝ) / n ≤ seq t := (mem_couponInterval_bounds hxj).1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr j.pos
      have hij_real : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
      have hdiv : ((i.val : ℝ) + 1) / n ≤ (j.val : ℝ) / n :=
        div_le_div_of_nonneg_right hij_real hn_pos.le
      linarith
    · intro k hjk z hz
      have hz_mem : z ∈ couponInterval n k :=
        couponCollectorStrategy_entries_mem_couponInterval n t seq k hz
      have hx_hi : seq t ≤ ((j.val : ℝ) + 1) / n := (mem_couponInterval_bounds hxj).2
      have hz_lo : (k.val : ℝ) / n ≤ z := (mem_couponInterval_bounds hz_mem).1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr k.pos
      have hjk_real : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast hjk
      have hdiv : ((j.val : ℝ) + 1) / n ≤ (k.val : ℝ) / n :=
        div_le_div_of_nonneg_right hjk_real hn_pos.le
      linarith
  · rw [couponCollectorDecide_eq_discard_iff.mpr hplace]
    exact PartialArray.isLegalMove_discard _ _

lemma isComplete_stateSeq_couponCollectorStrategy_iff (n t : ℕ) (seq : ℕ → ℝ) :
    (stateSeq (couponCollectorStrategy n).toStrategy t () seq).isComplete ↔
      ∀ i : Fin n, ∃ s < t, seq s ∈ couponInterval n i := by
  rw [PartialArray.isComplete_iff]
  refine forall_congr' fun i ↦ ?_
  exact couponCollectorStrategy_entries_isSome_iff n t seq i

lemma completionTime_couponCollectorStrategy_le_iff (n : ℕ) (seq : ℕ → ℝ) (t : ℕ) :
    completionTime (couponCollectorStrategy n).toStrategy ((), seq) ≤ (t : ℕ∞) ↔
      ∀ i : Fin n, ∃ s < t, seq s ∈ couponInterval n i := by
  rw [completionTime_le_iff, isComplete_stateSeq_couponCollectorStrategy_iff]

lemma lt_completionTime_couponCollectorStrategy_iff (n : ℕ) (seq : ℕ → ℝ) (t : ℕ) :
    (t : ℕ∞) < completionTime (couponCollectorStrategy n).toStrategy ((), seq) ↔
      ∃ i : Fin n, ∀ s < t, seq s ∉ couponInterval n i := by
  rw [← not_le, completionTime_couponCollectorStrategy_le_iff]
  push Not
  rfl

end CouponCollectorStrategy

/-! ### Binomial-Harmonic Identity, Tail Sum, and Inclusion-Exclusion -/

section CombinatorialAndTailHelpers

/-- Finite alternating binomial-harmonic identity:
$\sum_{k=1}^n (-1)^{k-1} \binom{n}{k} / k = H_n$ for every $n \in \mathbb{N}$. -/
theorem sum_Icc_neg_one_pow_mul_choose_div (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) / (k : ℝ) = (harmonic n : ℝ) := by
  have hshift : ∀ m : ℕ,
      ∑ k ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (k - 1) * (m.choose k : ℝ) / (k : ℝ) =
        ∑ j ∈ Finset.range m,
          (-1 : ℝ) ^ j * (m.choose (j + 1) : ℝ) / ((j + 1 : ℕ) : ℝ) := by
    intro m
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · intro a ha b hb hab
      rw [Finset.mem_Icc] at ha hb
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Nat.sub_add_cancel hk.1]
  rw [hshift]
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit :
        ∑ j ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ j * ((n + 1).choose (j + 1) : ℝ) / ((j + 1 : ℕ) : ℝ) =
          (∑ j ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ j * (n.choose j : ℝ) / ((j + 1 : ℕ) : ℝ)) +
            (∑ j ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ j * (n.choose (j + 1) : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring
    have hB :
        ∑ j ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ j * (n.choose (j + 1) : ℝ) / ((j + 1 : ℕ) : ℝ) =
          (harmonic n : ℝ) := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
        Nat.cast_zero, mul_zero, zero_div, add_zero, ih]
    have halt :
        ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * ((n + 1).choose (j + 1) : ℝ) = 1 := by
      have hz := Int.alternating_sum_range_choose_of_ne (Nat.succ_ne_zero n)
      have hz_real :
          (∑ m ∈ Finset.range (n + 2), (-1 : ℝ) ^ m * ((n + 1).choose m : ℝ)) = 0 := by
        exact_mod_cast hz
      rw [Finset.sum_range_succ'] at hz_real
      simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one] at hz_real
      have hneg :
          (∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ (j + 1) * ((n + 1).choose (j + 1) : ℝ)) =
            - ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * ((n + 1).choose (j + 1) : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ']
        ring
      rw [hneg] at hz_real
      linarith
    have hA :
        ∑ j ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ j * (n.choose j : ℝ) / ((j + 1 : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ)⁻¹ := by
      have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hterm : ∀ j : ℕ,
          (-1 : ℝ) ^ j * (n.choose j : ℝ) / ((j + 1 : ℕ) : ℝ) =
            ((n + 1 : ℕ) : ℝ)⁻¹ * ((-1 : ℝ) ^ j * ((n + 1).choose (j + 1) : ℝ)) := by
        intro j
        have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
        have hnat : (n + 1) * n.choose j = (n + 1).choose (j + 1) * (j + 1) :=
          Nat.add_one_mul_choose_eq n j
        have hreal : ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ) =
            ((n + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        field_simp
        nlinarith
      simp_rw [hterm, ← Finset.mul_sum, halt, mul_one]
    rw [hsplit, hA, hB, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, add_comm]

private lemma enat_toENNReal_eq_tsum_ite (m : ℕ∞) :
    (m : ℝ≥0∞) = ∑' t : ℕ, if (t : ℕ∞) < m then (1 : ℝ≥0∞) else 0 := by
  cases m with
  | top =>
    have hconst : (∑' t : ℕ, if (t : ℕ∞) < (⊤ : ℕ∞) then (1 : ℝ≥0∞) else 0) =
        ∑' _ : ℕ, (1 : ℝ≥0∞) := by
      refine tsum_congr fun t ↦ ?_
      simp [ENat.natCast_lt_top t]
    rw [ENat.toENNReal_top, hconst]
    refine le_antisymm ?_ le_top
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hlt.ne
    have hsum : (N : ℝ≥0∞) ≤ ∑' _ : ℕ, (1 : ℝ≥0∞) := by
      calc (N : ℝ≥0∞) = ∑ _ ∈ Finset.range N, (1 : ℝ≥0∞) := by simp
        _ ≤ ∑' _ : ℕ, (1 : ℝ≥0∞) := sum_le_tsum (Finset.range N)
    exact absurd (hsum.trans_lt hN) (lt_irrefl _)
  | coe k =>
    rw [ENat.toENNReal_coe]
    have heq : (∑' t : ℕ, if (t : ℕ∞) < (k : ℕ∞) then (1 : ℝ≥0∞) else 0) =
        ∑ t ∈ Finset.range k, (if (t : ℕ∞) < (k : ℕ∞) then (1 : ℝ≥0∞) else 0) := by
      refine tsum_eq_sum fun t ht ↦ ?_
      rw [Finset.mem_range, not_lt] at ht
      have hnot : ¬ (t : ℕ∞) < (k : ℕ∞) := by
        rw [ENat.natCast_lt_natCast]
        omega
      simp [hnot]
    rw [heq]
    have hsum : ∑ t ∈ Finset.range k, (if (t : ℕ∞) < (k : ℕ∞) then (1 : ℝ≥0∞) else 0) =
        ∑ _ ∈ Finset.range k, (1 : ℝ≥0∞) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      have hlt : (t : ℕ∞) < (k : ℕ∞) := ENat.natCast_lt_natCast.mpr ht
      simp [hlt]
    rw [hsum]
    simp

lemma lintegral_toENNReal_eq_tsum_meas_lt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {τ : Ω → ℕ∞} (hτ : ∀ t : ℕ, MeasurableSet {ω | (t : ℕ∞) < τ ω}) :
    ∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ = ∑' t : ℕ, μ {ω | (t : ℕ∞) < τ ω} := by
  have heq : (fun ω ↦ (τ ω : ℝ≥0∞)) =
      fun ω ↦ ∑' t : ℕ, ({ω' | (t : ℕ∞) < τ ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) := by
    funext ω
    rw [enat_toENNReal_eq_tsum_ite (τ ω)]
    refine tsum_congr fun t ↦ ?_
    by_cases ht : (t : ℕ∞) < τ ω
    · simp [ht]
    · simp [ht]
  rw [heq, lintegral_tsum fun t ↦ (measurable_const.indicator (hτ t)).aemeasurable]
  refine tsum_congr fun t ↦ ?_
  rw [lintegral_indicator (hτ t), lintegral_one, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter]

lemma sampleLaw_real_tail_couponCollectorStrategy (n t : ℕ) :
    sampleLaw.real
        {x : ℕ → ℝ |
          (t : ℕ∞) < completionTime (couponCollectorStrategy n).toStrategy ((), x)} =
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) * (1 - (k : ℝ) / n) ^ t := by
  let E : Fin n → Set (ℕ → ℝ) := fun i ↦ {x : ℕ → ℝ | ∀ s < t, x s ∉ couponInterval n i}
  have hE_meas : ∀ i : Fin n, MeasurableSet (E i) := fun i ↦ by
    have heq : E i = ⋂ s ∈ Finset.range t, (fun x : ℕ → ℝ ↦ x s) ⁻¹' (couponInterval n i)ᶜ := by
      ext x
      simp [E]
    rw [heq]
    exact Finset.measurableSet_biInter (Finset.range t) fun s _ ↦
      measurable_pi_apply s (measurableSet_couponInterval n i).compl
  have htail_eq :
      {x : ℕ → ℝ |
          (t : ℕ∞) < completionTime (couponCollectorStrategy n).toStrategy ((), x)} =
        ⋃ i ∈ (Finset.univ : Finset (Fin n)), E i := by
    ext x
    simp [E, lt_completionTime_couponCollectorStrategy_iff]
  have hint_eq :
      sampleLaw.real (⋃ i ∈ (Finset.univ : Finset (Fin n)), E i) =
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (T.card - 1) * sampleLaw.real (⋂ i ∈ T, E i) := by
    rw [measureReal_biUnion_eq_sum_powerset (fun i _ ↦ hE_meas i)]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.mem_filter] at hT
    have hcard : 1 ≤ T.card := Finset.Nonempty.card_pos hT.2
    have hpow : (-1 : ℝ) ^ (T.card + 1) = (-1 : ℝ) ^ (T.card - 1) := by
      have hsplit : T.card + 1 = (T.card - 1) + 2 := by omega
      rw [hsplit, pow_add]
      norm_num
    rw [hpow]
  have hinter_prob : ∀ T : Finset (Fin n),
      sampleLaw.real (⋂ i ∈ T, E i) = (1 - (T.card : ℝ) / n) ^ t := by
    intro T
    let B : Set ℝ := {y : ℝ | ∀ i ∈ T, y ∉ couponInterval n i}
    have hB_meas : MeasurableSet B := by
      have heq : B = (⋃ i ∈ T, couponInterval n i)ᶜ := by
        ext y; simp [B]
      rw [heq]
      exact (Finset.measurableSet_biUnion T fun i _ ↦ measurableSet_couponInterval n i).compl
    have hpi_eq : (⋂ i ∈ T, E i) = Set.pi (Finset.range t : Set ℕ) (fun _ ↦ B) := by
      ext x
      simp only [Set.mem_iInter, E, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe,
        Finset.mem_range, B]
      exact ⟨fun h s hs i hi ↦ h i hi s hs, fun h i hi s hs ↦ h s hs i hi⟩
    rw [measureReal_def, hpi_eq, sampleLaw_def,
      Measure.infinitePi_pi (fun _ : ℕ ↦ unif01) (fun _ _ ↦ hB_meas),
      Finset.prod_const, Finset.card_range, ENNReal.toReal_pow, ← measureReal_def,
      unif01_real_compl_biUnion_couponInterval T]
  rw [htail_eq, hint_eq]
  simp_rw [hinter_prob]
  let g : ℕ → ℝ := fun k ↦ if k = 0 then 0 else (-1 : ℝ) ^ (k - 1) * (1 - (k : ℝ) / n) ^ t
  have hrewrite :
      (∑ T ∈ (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (T.card - 1) * (1 - (T.card : ℝ) / n) ^ t) =
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset, g T.card := by
    have hpart : (Finset.univ : Finset (Fin n)).powerset =
        insert ∅ ((Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty) := by
      ext T
      simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_filter,
        Finset.nonempty_iff_ne_empty, Finset.subset_univ, true_and]
      tauto
    have hnot : (∅ : Finset (Fin n)) ∉
        (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty := by simp
    conv_rhs => rw [hpart, Finset.sum_insert hnot]
    simp only [Finset.card_empty, ite_true, zero_add, g]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.mem_filter] at hT
    have hne : T.card ≠ 0 := (Finset.Nonempty.card_pos hT.2).ne'
    simp [hne]
  rw [hrewrite, Finset.sum_powerset_apply_card g, Finset.card_univ, Fintype.card_fin]
  have hrange :
      (∑ k ∈ Finset.range (n + 1), (n.choose k) • g k) =
        ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) * (1 - (k : ℝ) / n) ^ t := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
    simp only [g, ite_true, smul_zero, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk0 : k ≠ 0 := by omega
    simp only [hk0, ite_false, nsmul_eq_mul]
    ring
  exact hrange

end CombinatorialAndTailHelpers

/-! ### Exact Expectation and Asymptotic Bounds -/

section ExactAndAsymptotics

/-- Exact expected completion time of the coupon-collector strategy:
$T_{\mathrm{CC}}(n) = n H_n$ in $\mathbb{R}_{\ge 0}^\infty$ for every $n \in \mathbb{N}$. -/
theorem expectedTime_couponCollectorStrategy (n : ℕ) :
    expectedTime (couponCollectorStrategy n).toStrategy =
      (n : ℝ≥0∞) * ENNReal.ofReal (harmonic n : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : ∀ x : ℕ → ℝ, completionTime (couponCollectorStrategy 0).toStrategy ((), x) = 0 := by
      intro x
      refine le_antisymm ?_ bot_le
      change completionTime (couponCollectorStrategy 0).toStrategy ((), x) ≤ ((0 : ℕ) : ℕ∞)
      rw [completionTime_couponCollectorStrategy_le_iff]
      intro i
      exact Fin.elim0 i
    rw [expectedTime_toStrategy]
    simp [h0]
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  have hmeas_lt : ∀ t : ℕ,
      MeasurableSet
        {x : ℕ → ℝ |
          (t : ℕ∞) < completionTime (couponCollectorStrategy n).toStrategy ((), x)} := by
    intro t
    have heq :
        {x : ℕ → ℝ |
            (t : ℕ∞) < completionTime (couponCollectorStrategy n).toStrategy ((), x)} =
          ⋃ i : Fin n, {x : ℕ → ℝ | ∀ s < t, x s ∉ couponInterval n i} := by
      ext x
      simp [lt_completionTime_couponCollectorStrategy_iff]
    rw [heq]
    refine MeasurableSet.iUnion fun i ↦ ?_
    have heq_i : {x : ℕ → ℝ | ∀ s < t, x s ∉ couponInterval n i} =
        ⋂ s ∈ Finset.range t, (fun x : ℕ → ℝ ↦ x s) ⁻¹' (couponInterval n i)ᶜ := by
      ext x
      simp
    rw [heq_i]
    exact Finset.measurableSet_biInter (Finset.range t) fun s _ ↦
      measurable_pi_apply s (measurableSet_couponInterval n i).compl
  have htail_tsum :
      expectedTime (couponCollectorStrategy n).toStrategy =
        ∑' t : ℕ,
          sampleLaw
            {x : ℕ → ℝ |
              (t : ℕ∞) < completionTime (couponCollectorStrategy n).toStrategy ((), x)} := by
    rw [expectedTime_toStrategy, lintegral_toENNReal_eq_tsum_meas_lt sampleLaw hmeas_lt]
  let a : ℕ → ℕ → ℝ := fun k t ↦
    (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) * (1 - (k : ℝ) / n) ^ t
  have hsummable_k : ∀ k ∈ Finset.Icc 1 n, Summable (a k) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk.1)
    have hkn_le : (k : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hk.2)
    have hkn_pos : 0 < (k : ℝ) / n := div_pos hk_pos hn_pos
    have hr_nn : 0 ≤ 1 - (k : ℝ) / n := sub_nonneg.mpr hkn_le
    have hr_lt : 1 - (k : ℝ) / n < 1 := sub_lt_self 1 hkn_pos
    exact (summable_geometric_of_lt_one hr_nn hr_lt).mul_left _
  have hsummable_tail : Summable fun t : ℕ ↦
      sampleLaw.real
        {x : ℕ → ℝ |
          (t : ℕ∞) < completionTime (couponCollectorStrategy n).toStrategy ((), x)} := by
    simp_rw [sampleLaw_real_tail_couponCollectorStrategy n]
    exact summable_sum hsummable_k
  have htsum_real :
      (∑' t : ℕ,
          sampleLaw.real
            {x : ℕ → ℝ |
              (t : ℕ∞) < completionTime (couponCollectorStrategy n).toStrategy ((), x)}) =
        (n : ℝ) * (harmonic n : ℝ) := by
    simp_rw [sampleLaw_real_tail_couponCollectorStrategy n]
    rw [Summable.tsum_finsetSum hsummable_k]
    have hinner : ∀ k ∈ Finset.Icc 1 n,
        (∑' t : ℕ, a k t) =
          (n : ℝ) * ((-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) / (k : ℝ)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk.1)
      have hkn_le : (k : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hk.2)
      have hkn_pos : 0 < (k : ℝ) / n := div_pos hk_pos hn_pos
      have hr_nn : 0 ≤ 1 - (k : ℝ) / n := sub_nonneg.mpr hkn_le
      have hr_lt : 1 - (k : ℝ) / n < 1 := sub_lt_self 1 hkn_pos
      have hgeom : (∑' t : ℕ, (1 - (k : ℝ) / n) ^ t) = (1 - (1 - (k : ℝ) / n))⁻¹ :=
        tsum_geometric_of_lt_one hr_nn hr_lt
      have hinv : (1 - (1 - (k : ℝ) / n))⁻¹ = (n : ℝ) / (k : ℝ) := by
        rw [sub_sub_cancel, inv_div]
      calc (∑' t : ℕ, a k t)
          = (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) * ∑' t : ℕ, (1 - (k : ℝ) / n) ^ t := by
            simp only [a, tsum_mul_left]
        _ = (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) * (1 - (1 - (k : ℝ) / n))⁻¹ := by
            rw [hgeom]
        _ = (n : ℝ) * ((-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) / (k : ℝ)) := by
            rw [hinv]
            ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, sum_Icc_neg_one_pow_mul_choose_div n]
  rw [htail_tsum]
  have hofReal :
      (∑' t : ℕ,
          sampleLaw
            {x : ℕ → ℝ |
              (t : ℕ∞) < completionTime (couponCollectorStrategy n).toStrategy ((), x)}) =
        ENNReal.ofReal
          (∑' t : ℕ,
            sampleLaw.real
              {x : ℕ → ℝ |
                (t : ℕ∞) < completionTime (couponCollectorStrategy n).toStrategy ((), x)}) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsummable_tail]
    refine tsum_congr fun t ↦ ?_
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top sampleLaw _)]
  rw [hofReal, htsum_real, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]

/-- Real-valued exact expected completion time of the coupon-collector strategy:
$\mathbb{E}[\tau_{\mathrm{CC}}] = n H_n$. -/
theorem toReal_expectedTime_couponCollectorStrategy (n : ℕ) :
    (expectedTime (couponCollectorStrategy n).toStrategy).toReal = (n : ℝ) * (harmonic n : ℝ) := by
  have hnn : (0 : ℝ) ≤ (harmonic n : ℝ) := by
    simpa only [Rat.cast_natCast] using
      (Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)).trans (log_add_one_le_harmonic n)
  rw [expectedTime_couponCollectorStrategy n, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hnn]

/-- Coupon-collector upper bound on the optimal expected completion time: $v_n \le n H_n$. -/
theorem optimalValue_le_mul_harmonic (n : ℕ) :
    optimalValue n ≤ (n : ℝ≥0∞) * ENNReal.ofReal (harmonic n : ℝ) :=
  (optimalValue_le (couponCollectorStrategy n).toStrategy).trans_eq
    (expectedTime_couponCollectorStrategy n)

/-- Logarithmic upper bound on the optimal expected completion time for $n > 0$:
$v_n \le n (1 + \log n)$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem optimalValue_le_one_add_mul_log (n : ℕ) (hn : 0 < n) :
    optimalValue n ≤ (n : ℝ≥0∞) * (1 + ENNReal.ofReal (Real.log n)) := by
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  refine (optimalValue_le_mul_harmonic n).trans ?_
  refine mul_le_mul_right ?_ (n : ℝ≥0∞)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hlog_nn]
  exact ENNReal.ofReal_le_ofReal (harmonic_le_one_add_log n)

/-- Finiteness of the optimal expected completion time $v_n < \infty$ for all $n \in \mathbb{N}$. -/
theorem optimalValue_lt_top (n : ℕ) : optimalValue n < ⊤ :=
  (optimalValue_le_mul_harmonic n).trans_lt
    (ENNReal.mul_lt_top (ENNReal.natCast_ne_top n).lt_top ENNReal.ofReal_lt_top)

/-- Real-valued coupon-collector upper bound on the optimal value: $v_n \le n H_n$. -/
theorem toReal_optimalValue_le_mul_harmonic (n : ℕ) :
    (optimalValue n).toReal ≤ (n : ℝ) * (harmonic n : ℝ) := by
  have hnn : (0 : ℝ) ≤ (harmonic n : ℝ) :=
    (Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)).trans (log_add_one_le_harmonic n)
  have hfin : (n : ℝ≥0∞) * ENNReal.ofReal (harmonic n : ℝ) ≠ ⊤ :=
    (ENNReal.mul_lt_top (ENNReal.natCast_ne_top n).lt_top ENNReal.ofReal_lt_top).ne
  have h := ENNReal.toReal_mono hfin (optimalValue_le_mul_harmonic n)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hnn] at h

/-- Real-valued logarithmic upper bound on the optimal value:
$v_n \le n (1 + \log n)$ for all $n \in \mathbb{N}$. -/
theorem toReal_optimalValue_le_mul_one_add_log (n : ℕ) :
    (optimalValue n).toReal ≤ (n : ℝ) * (1 + Real.log n) :=
  (toReal_optimalValue_le_mul_harmonic n).trans
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (Nat.cast_nonneg n))

/-- Real-valued elementary lower bound on the optimal value: $n \le v_n$. -/
theorem natCast_le_toReal_optimalValue (n : ℕ) : (n : ℝ) ≤ (optimalValue n).toReal := by
  have h := ENNReal.toReal_mono (optimalValue_lt_top n).ne (natCast_le_optimalValue n)
  simpa only [ENNReal.toReal_natCast] using h

/-- First-order asymptotics of the coupon-collector upper bound:
$(n H_n) / (n \log n) \to 1$ as $n \to \infty$, i.e. $n H_n = (1 + o(1)) n \log n$. -/
theorem tendsto_mul_harmonic_div_mul_log :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) * (harmonic n : ℝ)) / ((n : ℝ) * Real.log n))
      Filter.atTop (nhds 1) := by
  have hlog_top : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_zero : Filter.Tendsto (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hlog_top
  have hupper :
      Filter.Tendsto (fun n : ℕ ↦ 1 + 1 / Real.log (n : ℝ)) Filter.atTop (nhds 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hinv_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · refine (eventually_ge_atTop (2 : ℕ)).mono fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog_le : Real.log (n : ℝ) ≤ (harmonic n : ℝ) := by
      have h1 : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n)
      exact h1.trans (log_add_one_le_harmonic n)
    rw [mul_div_mul_left _ _ hn_pos.ne', one_le_div hlog_pos]
    exact hlog_le
  · refine (eventually_ge_atTop (2 : ℕ)).mono fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [mul_div_mul_left _ _ hn_pos.ne']
    have hdiv : (harmonic n : ℝ) / Real.log (n : ℝ) ≤
        (1 + Real.log (n : ℝ)) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right (harmonic_le_one_add_log n) hlog_pos.le
    refine hdiv.trans_eq ?_
    rw [add_div, div_self hlog_pos.ne', add_comm]

end ExactAndAsymptotics

end Papers.arxiv_2606_32015
