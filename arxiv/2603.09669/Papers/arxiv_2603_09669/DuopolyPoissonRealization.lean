module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Baggiani, Martin Herdegen, Leandro
   Sanchez-Betancourt, "Competition between DEXs through Dynamic Fees", arXiv:2603.09669 (v1),
   https://arxiv.org/abs/2603.09669. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09669.Defs
public import Papers.arxiv_2603_09669.DuopolyHJB
public import Papers.arxiv_2603_09669.DuopolyVerification

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Nth
import Papers.arxiv_2603_09669.PoissonPathSpace

/-!
# Dynamic Fee Competition Between Decentralized Exchanges: Continuous-Time Poisson Realization

Constructs a genuine continuous-time Poisson-driven reflected jump-process realization on the
Section 3 constant-product market maker (CPMM) duopoly calibration of Baggiani, Herdegen, and
Sanchez-Betancourt (`arXiv:2603.09669v1`), proving joint non-vacuity of every hypothesis of
`duopoly_approxValue_hjb_verificationA` together with strictly positive expected cumulative fee
revenue.

## Main declarations

- `exists_nontrivial_duopoly_hjb_realization`

## Source correspondence

- `main_New.tex` (`arXiv:2603.09669v1`): Section 2
  (lines 265--484) and Section 3 (lines 496--503).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_09669

attribute [local instance] IsCompetitivePool.cfmm IsCompetitivePool.grid
  IsDuopolyMarket.poolA_ok IsDuopolyMarket.poolB_ok

section DuopolyPoissonRealization

/-! ### 1. Calibrated CPMM Pool and Reflected Inventory Walk -/

private def calibratedPool : DexPool := cpmmPool 5000 100 (1 / 10) 20 50 50 2 2
private def calibratedMarket : DuopolyMarket :=
  cpmmDuopolyMarket 1 calibratedPool calibratedPool 100 0

private lemma isComp_calibratedPool : IsCompetitivePool calibratedPool :=
  isCompetitivePool_cpmmPool (by norm_num) (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma isDuopoly_calibratedMarket : IsDuopolyMarket calibratedMarket := by
  let : IsCompetitivePool calibratedPool := isComp_calibratedPool
  exact isDuopolyMarket_cpmmDuopolyMarket (by norm_num) 100 0

private def stateAfterOf (isSell : ℕ → Bool) : ℕ → calibratedPool.NodeIdx
  | 0 => calibratedPool.centerIdx
  | k + 1 =>
    if isSell k then calibratedPool.sellNextIdx (stateAfterOf isSell k)
    else calibratedPool.buyNextIdx (stateAfterOf isSell k)

private def stateAfter (k : ℕ) (ω : DuopolyOmega) : calibratedPool.NodeIdx :=
  stateAfterOf (fun j ↦ rawIsSell j ω) k

private def isAccBuy (ω : DuopolyOmega) (k : ℕ) : Prop :=
  rawIsSell k ω = false ∧ 0 < (stateAfter k ω).val

private def isAccSell (ω : DuopolyOmega) (k : ℕ) : Prop :=
  rawIsSell k ω = true ∧ (stateAfter k ω).val < 2 * calibratedPool.reserveGrid.halfLen

private lemma acc_infinite (ω : DuopolyOmega) :
    (Set.ofPred (isAccBuy ω)).Infinite ∧ (Set.ofPred (isAccSell ω)).Infinite := by
  obtain ⟨hbuy_inf, hsell_inf⟩ := rawIsSell_inf ω
  have hmax_pos : 0 < 2 * calibratedPool.reserveGrid.halfLen := by
    change 0 < 2 * (cpmmPriceGrid 5000 100 (1 / 10) 20).halfLen
    rw [cpmmPriceGrid_halfLen]; omega
  have hbuy_step (k : ℕ) (h : rawIsSell k ω = false) :
      (stateAfter (k + 1) ω).val = (stateAfter k ω).val - 1 := by
    change (if rawIsSell k ω then calibratedPool.sellNextIdx (stateAfter k ω)
      else calibratedPool.buyNextIdx (stateAfter k ω)).val = (stateAfter k ω).val - 1
    rw [h]; simp only [Bool.false_eq_true, ↓reduceIte, DexPool.buyNextIdx_apply]
  have hsell_step (k : ℕ) (h : rawIsSell k ω = true) :
      (stateAfter (k + 1) ω).val =
        min ((stateAfter k ω).val + 1) (2 * calibratedPool.reserveGrid.halfLen) := by
    change (if rawIsSell k ω then calibratedPool.sellNextIdx (stateAfter k ω)
      else calibratedPool.buyNextIdx (stateAfter k ω)).val = _
    rw [h]; simp only [↓reduceIte, DexPool.sellNextIdx_apply]
    split_ifs with hlt
    · exact (min_eq_left (Nat.succ_le_of_lt hlt)).symm
    · have hlt_bd := (stateAfter k ω).isLt
      have hle : (stateAfter k ω).val = 2 * calibratedPool.reserveGrid.halfLen := by omega
      rw [hle, min_eq_right (Nat.le_succ _)]
  refine ⟨Set.infinite_of_forall_exists_gt fun N ↦ ?_,
    Set.infinite_of_forall_exists_gt fun N ↦ ?_⟩
  · by_contra hno; push Not at hno
    obtain ⟨k₁, hk₁, hs₁⟩ := hsell_inf (N + 1)
    have hnondec (d : ℕ) : 0 < (stateAfter (k₁ + 1 + d) ω).val := by
      induction d with
      | zero =>
        dsimp only [Nat.add_zero]; rw [hsell_step k₁ hs₁]; exact lt_min (Nat.succ_pos _) hmax_pos
      | succ d ih =>
        rw [← Nat.add_assoc]; cases hjs : rawIsSell (k₁ + 1 + d) ω
        · have := hno (k₁ + 1 + d) ⟨hjs, ih⟩; omega
        · rw [hsell_step _ hjs]; exact lt_min (Nat.succ_pos _) hmax_pos
    obtain ⟨k₂, hk₂, hb₂⟩ := hbuy_inf (k₁ + 1)
    have hk₂_pos : 0 < (stateAfter k₂ ω).val := by
      rw [← Nat.add_sub_of_le hk₂]; exact hnondec (k₂ - (k₁ + 1))
    have := hno k₂ ⟨hb₂, hk₂_pos⟩; omega
  · by_contra hno; push Not at hno
    obtain ⟨k₁, hk₁, hb₁⟩ := hbuy_inf (N + 1)
    have hstay (d : ℕ) :
        (stateAfter (k₁ + 1 + d) ω).val < 2 * calibratedPool.reserveGrid.halfLen := by
      induction d with
      | zero =>
        dsimp only [Nat.add_zero]; rw [hbuy_step k₁ hb₁]; have := (stateAfter k₁ ω).isLt; omega
      | succ d ih =>
        rw [← Nat.add_assoc]; cases hjs : rawIsSell (k₁ + 1 + d) ω
        · rw [hbuy_step _ hjs]; omega
        · have := hno (k₁ + 1 + d) ⟨hjs, ih⟩; omega
    obtain ⟨k₂, hk₂, hs₂⟩ := hsell_inf (k₁ + 1)
    have hk₂_lt : (stateAfter k₂ ω).val < 2 * calibratedPool.reserveGrid.halfLen := by
      rw [← Nat.add_sub_of_le hk₂]; exact hstay (k₂ - (k₁ + 1))
    have := hno k₂ ⟨hs₂, hk₂_lt⟩; omega

private def τBuy (n : ℕ) (ω : DuopolyOmega) : ℝ :=
  by classical exact rawTime (Nat.nth (isAccBuy ω) n) ω

private def τSell (n : ℕ) (ω : DuopolyOmega) : ℝ :=
  by classical exact rawTime (Nat.nth (isAccSell ω) n) ω

private def YProc (t : ℝ) (ω : DuopolyOmega) : calibratedPool.NodeIdx :=
  stateAfter (epochCount (fun k ↦ rawTime k ω) t) ω

private def rawLtCount (ω : DuopolyOmega) (t : ℝ) : ℕ :=
  by classical exact Nat.find (Filter.tendsto_atTop_atTop.mp (rawTime_isOrderly ω).2.2 t)

private def YLeftProc (t : ℝ) (ω : DuopolyOmega) : calibratedPool.NodeIdx :=
  stateAfter (rawLtCount ω t) ω

private lemma τBuy_isOrderly (ω : DuopolyOmega) : IsOrderlyJumpSeq (fun n ↦ τBuy n ω) := by
  classical
  have hord := rawTime_isOrderly ω; have hinf := (acc_infinite ω).1
  refine ⟨(rawTime_pos _ ω).le, hord.2.1.comp (Nat.nth_strictMono hinf),
    hord.2.2.comp (Nat.nth_strictMono hinf).tendsto_atTop⟩

private lemma τSell_isOrderly (ω : DuopolyOmega) : IsOrderlyJumpSeq (fun n ↦ τSell n ω) := by
  classical
  have hord := rawTime_isOrderly ω; have hinf := (acc_infinite ω).2
  refine ⟨(rawTime_pos _ ω).le, hord.2.1.comp (Nat.nth_strictMono hinf),
    hord.2.2.comp (Nat.nth_strictMono hinf).tendsto_atTop⟩

private lemma τBuy_disjoint_τSell (ω : DuopolyOmega) (n₁ n₂ : ℕ) :
    τBuy n₁ ω ≠ τSell n₂ ω := by
  classical
  intro heq
  have hk := (rawTime_isOrderly ω).2.1.injective heq
  have h1 := (Nat.nth_mem_of_infinite (acc_infinite ω).1 n₁).1
  have h2 := (Nat.nth_mem_of_infinite (acc_infinite ω).2 n₂).1
  rw [hk] at h1; simp [h1] at h2

private lemma ltCount_spec (ω : DuopolyOmega) (t : ℝ) :
    (∀ k < rawLtCount ω t, rawTime k ω < t) ∧ (∀ k, rawLtCount ω t ≤ k → t ≤ rawTime k ω) := by
  classical
  dsimp only [rawLtCount]
  let hspec := Filter.tendsto_atTop_atTop.mp (rawTime_isOrderly ω).2.2 t
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ Nat.find_spec hspec k hk⟩
  by_contra hge; push Not at hge
  exact Nat.find_min hspec hk fun j hj ↦ hge.trans ((rawTime_isOrderly ω).2.1.monotone hj)

private lemma YLeft_at_rawTime (ω : DuopolyOmega) (k : ℕ) :
    YLeftProc (rawTime k ω) ω = stateAfter k ω ∧ YProc (rawTime k ω) ω = stateAfter (k + 1) ω := by
  have hord := rawTime_isOrderly ω
  obtain ⟨hlt, hge⟩ := ltCount_spec ω (rawTime k ω)
  have hm_eq : rawLtCount ω (rawTime k ω) = k := by
    by_contra hne; rcases lt_or_gt_of_ne hne with h | h
    · exact absurd (hge _ le_rfl) (not_le.mpr (hord.2.1 h))
    · exact absurd (hlt k h) (lt_irrefl _)
  have hec : epochCount (fun j ↦ rawTime j ω) (rawTime k ω) = k + 1 :=
    le_antisymm
      ((epochCount_le_iff_lt hord (k + 1) (rawTime k ω)).mpr (hord.2.1 (Nat.lt_succ_self k)))
      ((add_one_le_epochCount_iff hord k (rawTime k ω)).mpr le_rfl)
  exact ⟨by dsimp only [YLeftProc]; rw [hm_eq], by dsimp only [YProc]; rw [hec]⟩

private lemma Y_const_and_left_and_jumps (ω : DuopolyOmega) :
    (∀ a b, 0 ≤ a → a ≤ b → (∀ n, τBuy n ω ∉ Set.Ioc a b) → (∀ n, τSell n ω ∉ Set.Ioc a b) →
      YProc b ω = YProc a ω) ∧
    (∀ b > 0, ∃ δ > 0, ∀ u, b - δ < u → u < b → YProc u ω = YLeftProc b ω) ∧
    (∀ n, YProc (τBuy n ω) ω = calibratedPool.buyNextIdx (YLeftProc (τBuy n ω) ω)) ∧
    (∀ n, YProc (τSell n ω) ω = calibratedPool.sellNextIdx (YLeftProc (τSell n ω) ω)) := by
  classical
  have hord := rawTime_isOrderly ω
  have hinfB := (acc_infinite ω).1; have hinfS := (acc_infinite ω).2
  refine ⟨fun a b _ hab hnoB hnoS ↦ ?_, fun b hb ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · have hmono := epochCount_mono hord hab
    have hstep : ∀ k, epochCount (fun j ↦ rawTime j ω) a ≤ k →
        k < epochCount (fun j ↦ rawTime j ω) b → stateAfter (k + 1) ω = stateAfter k ω := by
      intro k hka hkb
      have hgt : a < rawTime k ω := by
        by_contra hle; push Not at hle
        exact absurd ((add_one_le_epochCount_iff hord k a).mpr hle) (by omega)
      have hle : rawTime k ω ≤ b := (add_one_le_epochCount_iff hord k b).mp (by omega)
      cases hs : rawIsSell k ω
      · have h0 : (stateAfter k ω).val = 0 := by
          by_contra hpos
          have hacc : isAccBuy ω k := ⟨hs, Nat.pos_of_ne_zero hpos⟩
          have hnth : Nat.nth (isAccBuy ω) (Nat.count (isAccBuy ω) k) = k := Nat.nth_count hacc
          exact hnoB (Nat.count (isAccBuy ω) k) (by simpa [τBuy, hnth] using ⟨hgt, hle⟩)
        have hk0 : stateAfter k ω = 0 := Fin.ext h0
        change (if rawIsSell k ω then calibratedPool.sellNextIdx (stateAfter k ω)
          else calibratedPool.buyNextIdx (stateAfter k ω)) = stateAfter k ω
        rw [hs, hk0]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact calibratedPool.buyNextIdx_zero
      · have htop : ¬ (stateAfter k ω).val < 2 * calibratedPool.reserveGrid.halfLen := by
          intro hlt
          have hacc : isAccSell ω k := ⟨hs, hlt⟩
          have hnth : Nat.nth (isAccSell ω) (Nat.count (isAccSell ω) k) = k := Nat.nth_count hacc
          exact hnoS (Nat.count (isAccSell ω) k) (by simpa [τSell, hnth] using ⟨hgt, hle⟩)
        change (if rawIsSell k ω then calibratedPool.sellNextIdx (stateAfter k ω)
          else calibratedPool.buyNextIdx (stateAfter k ω)) = stateAfter k ω
        rw [hs]; simp only [↓reduceIte, DexPool.sellNextIdx_apply, dite_eq_right htop]
    dsimp only [YProc]
    have hrec : ∀ d, epochCount (fun j ↦ rawTime j ω) a + d ≤
        epochCount (fun j ↦ rawTime j ω) b →
        stateAfter (epochCount (fun j ↦ rawTime j ω) a + d) ω =
          stateAfter (epochCount (fun j ↦ rawTime j ω) a) ω := by
      intro d; induction d with
      | zero => intro _; rw [Nat.add_zero]
      | succ d ih =>
        intro hd; rw [← Nat.add_assoc, hstep _ (by omega) (by omega), ih (by omega)]
    have := hrec (epochCount (fun j ↦ rawTime j ω) b - epochCount (fun j ↦ rawTime j ω) a)
      (by omega)
    rwa [Nat.add_sub_of_le hmono] at this
  · obtain ⟨hlt, hge⟩ := ltCount_spec ω b
    cases hm : rawLtCount ω b with
    | zero =>
      refine ⟨b, hb, fun u _ hub ↦ ?_⟩
      have he0 : epochCount (fun j ↦ rawTime j ω) u = 0 :=
        (epochCount_eq_zero_iff hord u).mpr (hub.trans_le (hge 0 (by omega)))
      dsimp only [YProc, YLeftProc]; rw [he0, hm]
    | succ j =>
      have hj_lt : rawTime j ω < b := hlt j (by omega)
      refine ⟨b - rawTime j ω, sub_pos.mpr hj_lt, fun u hu1 hu2 ↦ ?_⟩
      have hju : rawTime j ω < u := by linarith
      have hec : epochCount (fun k ↦ rawTime k ω) u = j + 1 :=
        le_antisymm
          ((epochCount_le_iff_lt hord (j + 1) u).mpr (hu2.trans_le (hge (j + 1) (by omega))))
          ((add_one_le_epochCount_iff hord j u).mpr hju.le)
      dsimp only [YProc, YLeftProc]; rw [hec, hm]
  · obtain ⟨hL, hR⟩ := YLeft_at_rawTime ω (Nat.nth (isAccBuy ω) n)
    have hmem := (Nat.nth_mem_of_infinite hinfB n).1
    dsimp only [τBuy]; rw [hR, hL]
    change (if rawIsSell _ ω then calibratedPool.sellNextIdx (stateAfter _ ω)
      else calibratedPool.buyNextIdx (stateAfter _ ω)) = _
    rw [hmem]; rfl
  · obtain ⟨hL, hR⟩ := YLeft_at_rawTime ω (Nat.nth (isAccSell ω) n)
    have hmem := (Nat.nth_mem_of_infinite hinfS n).1
    dsimp only [τSell]; rw [hR, hL]
    change (if rawIsSell _ ω then calibratedPool.sellNextIdx (stateAfter _ ω)
      else calibratedPool.buyNextIdx (stateAfter _ ω)) = _
    rw [hmem]; rfl

private lemma YLeft_continuousWithinAt (ω : DuopolyOmega) {u : ℝ} (hu : 0 < u) :
    ContinuousWithinAt (fun s' ↦ YLeftProc s' ω) (Set.Iic u) u := by
  rw [ContinuousWithinAt, nhds_discrete, tendsto_pure, eventually_nhdsWithin_iff]
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := (Y_const_and_left_and_jumps ω).2.1 u hu
  filter_upwards [Ioi_mem_nhds (sub_lt_self u (lt_min hδ₁_pos hu))] with s' hs_gt hs_le
  rcases eq_or_lt_of_le hs_le with rfl | hs_lt; · rfl
  have hs'_pos : 0 < s' := by linarith [min_le_right δ₁ u, hs_gt.out]
  obtain ⟨δs, hδs_pos, hδs⟩ := (Y_const_and_left_and_jumps ω).2.1 s' hs'_pos
  let v : ℝ := (max (u - δ₁) (s' - δs) + s') / 2
  have hm_lt : max (u - δ₁) (s' - δs) < s' :=
    max_lt (by linarith [min_le_left δ₁ u, hs_gt.out]) (sub_lt_self s' hδs_pos)
  have hv_gt : max (u - δ₁) (s' - δs) < v := by dsimp only [v]; linarith
  have hv_lt : v < s' := by dsimp only [v]; linarith
  exact (hδs v ((le_max_right _ _).trans_lt hv_gt) hv_lt).symm.trans
    (hδ₁ v ((le_max_left _ _).trans_lt hv_gt) (hv_lt.trans hs_lt))

/-! ### 2. Adaptedness, Stopping-Time Property, and Thinned Jump Identities -/

private lemma adapted_processes :
    IsAdaptedStoppingSeq duopolyFiltration τBuy ∧
    IsAdaptedStoppingSeq duopolyFiltration τSell ∧
    Adapted duopolyFiltration YLeftProc ∧
    Measurable[duopolyFiltration 0] (YProc 0) := by
  classical
  have hclip_st (t : ℝ) (k : ℕ) (ω : DuopolyOmega) (hle : ∀ j < k, rawTime j ω ≤ t) :
      stateAfterOf (fun j ↦ clipSell t j ω) k = stateAfter k ω := by
    induction k with
    | zero => rfl
    | succ m ih =>
      change (if clipSell t m ω then calibratedPool.sellNextIdx _
        else calibratedPool.buyNextIdx _) =
        (if rawIsSell m ω then calibratedPool.sellNextIdx (stateAfter m ω)
          else calibratedPool.buyNextIdx (stateAfter m ω))
      rw [ih fun j hj ↦ hle j (Nat.lt_succ_of_lt hj),
        clipSell_eq_of_le (hle m (Nat.lt_succ_self m))]
  have hmeas_clipSt (t : ℝ) (k : ℕ) :
      Measurable[duopolyFiltration t] (fun ω ↦ stateAfterOf (fun j ↦ clipSell t j ω) k) := by
    let : MeasurableSpace DuopolyOmega := duopolyFiltration t
    induction k with
    | zero => exact measurable_const
    | succ m ih =>
      dsimp only [stateAfterOf]
      have hm1 : Measurable (calibratedPool.sellNextIdx ∘
          fun ω ↦ stateAfterOf (fun j ↦ clipSell t j ω) m) :=
        (Measurable.of_discrete (f := calibratedPool.sellNextIdx)).comp ih
      have hm2 : Measurable (calibratedPool.buyNextIdx ∘
          fun ω ↦ stateAfterOf (fun j ↦ clipSell t j ω) m) :=
        (Measurable.of_discrete (f := calibratedPool.buyNextIdx)).comp ih
      exact hm1.ite (measurableSet_eq_fun (measurable_clipSell t m) measurable_const) hm2
  have hAccStop (isSellTarget : Bool) :
      IsAdaptedStoppingSeq duopolyFiltration (if isSellTarget then τSell else τBuy) := by
    intro n t
    let : MeasurableSpace DuopolyOmega := duopolyFiltration t
    let ok (k : ℕ) (ω : DuopolyOmega) : Bool :=
      if isSellTarget then
        clipSell t k ω && decide ((stateAfterOf (fun j ↦ clipSell t j ω) k).val <
          2 * calibratedPool.reserveGrid.halfLen)
      else
        (!clipSell t k ω) && decide (0 < (stateAfterOf (fun j ↦ clipSell t j ω) k).val)
    have hok_meas (k : ℕ) : Measurable (fun ω ↦ ok k ω) := by
      let f : Bool × calibratedPool.NodeIdx → Bool := fun p ↦
        if isSellTarget then
          p.1 && decide (p.2.val < 2 * calibratedPool.reserveGrid.halfLen)
        else
          (!p.1) && decide (0 < p.2.val)
      exact (Measurable.of_discrete (f := f)).comp
        ((measurable_clipSell t k).prodMk (hmeas_clipSt t k))
    have hset : {ω : DuopolyOmega | (if isSellTarget then τSell else τBuy) n ω ≤ t} =
        ⋃ K : ℕ, ({ω | countingJumpTime ((Mtot ω).restrict (Set.Ioc 0 t)) K ≠ ∞} ∩
          {ω | n + 1 ≤ ∑ j ∈ Finset.range (K + 1), if ok j ω then 1 else 0}) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      have hord := rawTime_isOrderly ω
      let acc : ℕ → Prop := if isSellTarget then isAccSell ω else isAccBuy ω
      have hinf : (Set.ofPred acc).Infinite := by
        cases isSellTarget <;> [exact (acc_infinite ω).1; exact (acc_infinite ω).2]
      have hτ_eq : (if isSellTarget then τSell else τBuy) n ω = rawTime (Nat.nth acc n) ω := by
        cases isSellTarget <;> rfl
      have hok_eq (j : ℕ) (hj : rawTime j ω ≤ t) : (ok j ω = true) ↔ acc j := by
        have hst := hclip_st t j ω fun i hi ↦ (hord.2.1 hi).le.trans hj
        have hcs := clipSell_eq_of_le hj
        cases isSellTarget <;> simp [ok, acc, hcs, hst, isAccBuy, isAccSell]
      rw [hτ_eq]
      constructor
      · intro hle
        let K := Nat.nth acc n
        refine ⟨K, (countingJumpTime_restrict_Mtot_ne_top_iff t K ω).mpr hle, ?_⟩
        have hsub : (Finset.range (n + 1)).image (Nat.nth acc) ⊆
            (Finset.range (K + 1)).filter (fun j ↦ ok j ω = true) := by
          intro j hj; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
          have hjK : Nat.nth acc r ≤ K :=
            (Nat.nth_strictMono hinf).monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            (hok_eq _ ((hord.2.1.monotone hjK).trans hle)).mpr (Nat.nth_mem_of_infinite hinf r)⟩
        have hcard := Finset.card_le_card hsub
        rwa [Finset.card_image_of_injective _ (Nat.nth_strictMono hinf).injective,
          Finset.card_range, Finset.card_filter] at hcard
      · rintro ⟨K, hKne, hcnt⟩
        have hKle : rawTime K ω ≤ t := (countingJumpTime_restrict_Mtot_ne_top_iff t K ω).mp hKne
        rw [← Finset.card_filter] at hcnt
        have hle_cnt : n + 1 ≤ Nat.count acc (K + 1) := by
          rw [Nat.count_eq_card_filter_range]
          refine hcnt.trans (Finset.card_le_card fun j hj ↦ ?_)
          obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
          have hjle := (hord.2.1.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1))).trans hKle
          exact Finset.mem_filter.mpr ⟨hj1, (hok_eq j hjle).mp hj2⟩
        have hnth_le : Nat.nth acc n ≤ K := by
          by_contra hgt
          have hc : Nat.count acc (K + 1) ≤ n :=
            (Nat.count_le_iff_le_nth hinf).mpr (by omega : K + 1 ≤ Nat.nth acc n)
          omega
        exact (hord.2.1.monotone hnth_le).trans hKle
    rw [hset]; refine MeasurableSet.iUnion fun K ↦
      ((measurableSet_eq_fun (measurable_countingJumpTime_restrict_Mtot t K)
        measurable_const).compl).inter ?_
    have hsum_m :
        Measurable (fun ω ↦ ∑ j ∈ Finset.range (K + 1), if ok j ω then (1 : ℕ) else 0) :=
      Finset.measurable_sum _ fun j _ ↦
        Measurable.ite (measurableSet_eq_fun (hok_meas j) measurable_const)
          measurable_const measurable_const
    exact hsum_m measurableSet_Ici
  have hYLeft_adap : Adapted duopolyFiltration YLeftProc := by
    intro t
    let : MeasurableSpace DuopolyOmega := duopolyFiltration t
    refine measurable_to_countable' fun s ↦ ?_
    have hset : YLeftProc t ⁻¹' {s} =
        ⋃ k : ℕ, (({ω | k = 0 ∨
            (countingJumpTime ((Mtot ω).restrict (Set.Ioc 0 t)) (k - 1) ≠ ∞ ∧
              (countingJumpTime ((Mtot ω).restrict (Set.Ioc 0 t)) (k - 1)).toReal < t)} ∩
          {ω | countingJumpTime ((Mtot ω).restrict (Set.Ioc 0 t)) k = ∞ ∨
            t ≤ (countingJumpTime ((Mtot ω).restrict (Set.Ioc 0 t)) k).toReal}) ∩
          {ω | stateAfterOf (fun j ↦ clipSell t j ω) k = s}) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
        Set.mem_inter_iff, Set.mem_ofPred_eq]
      have hord := rawTime_isOrderly ω
      let m := rawLtCount ω t
      obtain ⟨hlt, hge⟩ := ltCount_spec ω t
      have hlt_iff (j : ℕ) := countingJumpTime_restrict_Mtot_lt_iff t j ω
      have hge_iff (j : ℕ) :
          (countingJumpTime ((Mtot ω).restrict (Set.Ioc 0 t)) j = ∞ ∨
            t ≤ (countingJumpTime ((Mtot ω).restrict (Set.Ioc 0 t)) j).toReal) ↔
            t ≤ rawTime j ω := by
        rw [← not_lt (a := rawTime j ω), ← hlt_iff j]
        exact ⟨fun h ⟨hne, hlt'⟩ ↦ h.elim hne (not_lt.mpr · hlt'), fun h ↦
          if hne : countingJumpTime ((Mtot ω).restrict (Set.Ioc 0 t)) j = ∞ then Or.inl hne
          else Or.inr (not_lt.mp fun hlt' ↦ h ⟨hne, hlt'⟩)⟩
      constructor
      · intro hY
        refine ⟨m, ⟨?_, (hge_iff m).mpr (hge m le_rfl)⟩,
          (hclip_st t m ω fun j hj ↦ (hlt j hj).le).trans hY⟩
        cases hm : m with
        | zero => exact Or.inl rfl
        | succ j => exact Or.inr ((hlt_iff j).mpr (hlt j (by omega)))
      · rintro ⟨k, ⟨hprev, hcur⟩, hst⟩
        have hkm : k = m := by
          have hk_ge : t ≤ rawTime k ω := (hge_iff k).mp hcur
          have hk_lt : ∀ j < k, rawTime j ω < t := fun j hj ↦ by
            rcases hprev with rfl | hp
            · omega
            · exact (hord.2.1.monotone (by omega : j ≤ k - 1)).trans_lt ((hlt_iff (k - 1)).mp hp)
          by_contra hne; rcases lt_or_gt_of_ne hne with h | h
          · exact absurd (hlt k h) (not_lt.mpr hk_ge)
          · exact absurd (hk_lt m h) (not_lt.mpr (hge m le_rfl))
        rw [hkm] at hst; dsimp only [YLeftProc]
        exact (hclip_st t m ω fun j hj ↦ (hlt j hj).le).symm.trans hst
    rw [hset]; refine MeasurableSet.iUnion fun k ↦ ?_
    have hm_prev : MeasurableSet {ω | k = 0 ∨
        (countingJumpTime ((Mtot ω).restrict (Set.Ioc 0 t)) (k - 1) ≠ ∞ ∧
          (countingJumpTime ((Mtot ω).restrict (Set.Ioc 0 t)) (k - 1)).toReal < t)} := by
      cases k with
      | zero => simp
      | succ j =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or, Nat.add_sub_cancel]
        have hj := measurable_countingJumpTime_restrict_Mtot t j
        exact ((measurableSet_eq_fun hj measurable_const).compl).inter
          (measurableSet_lt (ENNReal.measurable_toReal.comp hj) measurable_const)
    have hk := measurable_countingJumpTime_restrict_Mtot t k
    have hm_cur : MeasurableSet {ω | countingJumpTime ((Mtot ω).restrict (Set.Ioc 0 t)) k = ∞ ∨
        t ≤ (countingJumpTime ((Mtot ω).restrict (Set.Ioc 0 t)) k).toReal} :=
      (measurableSet_eq_fun hk measurable_const).union
        (measurableSet_le measurable_const (ENNReal.measurable_toReal.comp hk))
    exact (hm_prev.inter hm_cur).inter (measurableSet_eq_fun (hmeas_clipSt t k) measurable_const)
  have hY0 : Measurable[duopolyFiltration 0] (YProc 0) := by
    have heq : YProc 0 = fun _ ↦ calibratedPool.centerIdx := by
      ext1 ω; dsimp only [YProc]
      rw [(epochCount_eq_zero_iff (rawTime_isOrderly ω) 0).mpr (rawTime_pos 0 ω)]; rfl
    rw [heq]; exact @measurable_const _ _ _ (duopolyFiltration 0) _
  exact ⟨hAccStop false, hAccStop true, hYLeft_adap, hY0⟩

private lemma seqCountingProcess_thinned_eq (isSellCh : Bool) (t : ℝ) (ω : DuopolyOmega) :
    seqCountingProcess (if isSellCh then τSell else τBuy) t ω =
      jumpIntegralOn
        (fun n ω' ↦ (countingJumpTime (if isSellCh then M₂ ω' else M₁ ω') n).toReal)
        (fun u ω' ↦ if (if isSellCh then
            (YLeftProc u ω').val < 2 * calibratedPool.reserveGrid.halfLen
          else 0 < (YLeftProc u ω').val) then (1 : ℝ) else 0) 0 t ω := by
  classical
  have hordR := rawTime_isOrderly ω
  let τ := if isSellCh then τSell else τBuy
  let acc := if isSellCh then isAccSell ω else isAccBuy ω
  have hordA : IsOrderlyJumpSeq (fun n ↦ τ n ω) := by
    cases isSellCh <;> [exact τBuy_isOrderly ω; exact τSell_isOrderly ω]
  have hinfA : (Set.ofPred acc).Infinite := by
    cases isSellCh <;> [exact (acc_infinite ω).1; exact (acc_infinite ω).2]
  have hτ_eq (n : ℕ) : τ n ω = rawTime (Nat.nth acc n) ω := by cases isSellCh <;> rfl
  let K := epochCount (fun k ↦ rawTime k ω) t
  let N := epochCount (fun n ↦ τ n ω) t
  let S_K : Finset ℕ := (Finset.range K).filter acc
  have hLHS : N = S_K.card := by
    rw [← Finset.card_range N]
    refine Finset.card_bij (fun n _ ↦ Nat.nth acc n) (fun n hn ↦ ?_)
      (fun a _ b _ hab ↦ (Nat.nth_strictMono hinfA).injective hab) (fun k hk ↦ ?_)
    · have hn_le : rawTime (Nat.nth acc n) ω ≤ t := hτ_eq n ▸
        (add_one_le_epochCount_iff hordA n t).mp (Nat.succ_le_of_lt (Finset.mem_range.mp hn))
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        ((add_one_le_epochCount_iff hordR _ t).mpr hn_le), Nat.nth_mem_of_infinite hinfA n⟩
    · obtain ⟨hk_rng, hk_acc⟩ := Finset.mem_filter.mp hk
      refine ⟨Nat.count acc k, Finset.mem_range.mpr ?_, Nat.nth_count hk_acc⟩
      refine (add_one_le_epochCount_iff hordA _ t).mpr ?_
      rw [hτ_eq, Nat.nth_count hk_acc]
      exact (add_one_le_epochCount_iff hordR k t).mp
        (Nat.succ_le_of_lt (Finset.mem_range.mp hk_rng))
  let Mch := if isSellCh then M₂ ω else M₁ ω
  have hgoodM : GoodPoissonPath Mch := by
    cases isSellCh <;> [exact good_M₁ ω; exact good_M₂ ω]
  have hordM := good_isOrderlyJumpSeq hgoodM
  let Mcnt := epochCount (fun m ↦ (countingJumpTime Mch m).toReal) t
  let predNode (i : calibratedPool.NodeIdx) : Prop :=
    if isSellCh then i.val < 2 * calibratedPool.reserveGrid.halfLen else 0 < i.val
  let S_M : Finset ℕ := (Finset.range Mcnt).filter fun m ↦
    predNode (YLeftProc (countingJumpTime Mch m).toReal ω)
  have hRHS_sum : jumpIntegralOn
      (fun n ω' ↦ (countingJumpTime (if isSellCh then M₂ ω' else M₁ ω') n).toReal)
      (fun u ω' ↦ if (if isSellCh then
          (YLeftProc u ω').val < 2 * calibratedPool.reserveGrid.halfLen
        else 0 < (YLeftProc u ω').val) then (1 : ℝ) else 0) 0 t ω = (S_M.card : ℝ) := by
    rw [jumpIntegralOn_apply, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr (by cases isSellCh <;> rfl) fun m _ ↦ ?_
    have hpos : 0 < (countingJumpTime (if isSellCh then M₂ ω else M₁ ω) m).toReal :=
      good_countingJumpTime_pos hgoodM m
    simp only [hpos, ↓reduceIte, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, predNode, Mch]
  have hRHS : S_M.card = S_K.card := by
    cases isSellCh
    · dsimp only [Mch, acc, predNode, S_M, S_K]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine Finset.card_bij (fun m _ ↦ Classical.choose (rawTime_hits_M₁ ω m).exists)
        (fun m hm ↦ ?_) (fun a _ b _ hab ↦ ?_) (fun k hk ↦ ?_)
      · obtain ⟨hm_rng, hm_p⟩ := Finset.mem_filter.mp hm
        have hspec := Classical.choose_spec (rawTime_hits_M₁ ω m).exists
        have hle : rawTime (Classical.choose (rawTime_hits_M₁ ω m).exists) ω ≤ t :=
          hspec.1.trans_le ((add_one_le_epochCount_iff hordM m t).mp
            (Nat.succ_le_of_lt (Finset.mem_range.mp hm_rng)))
        have hYL := (YLeft_at_rawTime ω (Classical.choose (rawTime_hits_M₁ ω m).exists)).1
        rw [hspec.1] at hYL
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          ((add_one_le_epochCount_iff hordR _ t).mpr hle), hspec.2, hYL ▸ hm_p⟩
      · have ha := (Classical.choose_spec (rawTime_hits_M₁ ω a).exists).1
        have hb := (Classical.choose_spec (rawTime_hits_M₁ ω b).exists).1
        exact hordM.2.1.injective ((hab ▸ ha).symm.trans hb)
      · obtain ⟨hk_rng, hk_ch, hk_p⟩ := Finset.mem_filter.mp hk
        obtain ⟨m, hm_eq⟩ := (rawTime_channel_dichotomy k ω).1 hk_ch
        have hm_le : (countingJumpTime (M₁ ω) m).toReal ≤ t := hm_eq ▸
          (add_one_le_epochCount_iff hordR k t).mp (Nat.succ_le_of_lt (Finset.mem_range.mp hk_rng))
        have hYL : YLeftProc (countingJumpTime (M₁ ω) m).toReal ω = stateAfter k ω :=
          hm_eq ▸ (YLeft_at_rawTime ω k).1
        refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          ((add_one_le_epochCount_iff hordM m t).mpr hm_le), hYL.symm ▸ hk_p⟩, ?_⟩
        have hspec := Classical.choose_spec (rawTime_hits_M₁ ω m).exists
        exact (rawTime_hits_M₁ ω m).unique ⟨hspec.1, hspec.2⟩ ⟨hm_eq.symm, hk_ch⟩
    · dsimp only [Mch, acc, predNode, S_M, S_K]; simp only [↓reduceIte]
      refine Finset.card_bij (fun m _ ↦ Classical.choose (rawTime_hits_M₂ ω m).exists)
        (fun m hm ↦ ?_) (fun a _ b _ hab ↦ ?_) (fun k hk ↦ ?_)
      · obtain ⟨hm_rng, hm_p⟩ := Finset.mem_filter.mp hm
        have hspec := Classical.choose_spec (rawTime_hits_M₂ ω m).exists
        have hle : rawTime (Classical.choose (rawTime_hits_M₂ ω m).exists) ω ≤ t :=
          hspec.1.trans_le ((add_one_le_epochCount_iff hordM m t).mp
            (Nat.succ_le_of_lt (Finset.mem_range.mp hm_rng)))
        have hYL := (YLeft_at_rawTime ω (Classical.choose (rawTime_hits_M₂ ω m).exists)).1
        rw [hspec.1] at hYL
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          ((add_one_le_epochCount_iff hordR _ t).mpr hle), hspec.2, hYL ▸ hm_p⟩
      · have ha := (Classical.choose_spec (rawTime_hits_M₂ ω a).exists).1
        have hb := (Classical.choose_spec (rawTime_hits_M₂ ω b).exists).1
        exact hordM.2.1.injective ((hab ▸ ha).symm.trans hb)
      · obtain ⟨hk_rng, hk_ch, hk_p⟩ := Finset.mem_filter.mp hk
        obtain ⟨m, hm_eq⟩ := (rawTime_channel_dichotomy k ω).2 hk_ch
        have hm_le : (countingJumpTime (M₂ ω) m).toReal ≤ t := hm_eq ▸
          (add_one_le_epochCount_iff hordR k t).mp (Nat.succ_le_of_lt (Finset.mem_range.mp hk_rng))
        have hYL : YLeftProc (countingJumpTime (M₂ ω) m).toReal ω = stateAfter k ω :=
          hm_eq ▸ (YLeft_at_rawTime ω k).1
        refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          ((add_one_le_epochCount_iff hordM m t).mpr hm_le), hYL.symm ▸ hk_p⟩, ?_⟩
        have hspec := Classical.choose_spec (rawTime_hits_M₂ ω m).exists
        exact (rawTime_hits_M₂ ω m).unique ⟨hspec.1, hspec.2⟩ ⟨hm_eq.symm, hk_ch⟩
  rw [show seqCountingProcess (if isSellCh then τSell else τBuy) t ω = (N : ℝ) from
    seqCountingProcess_eq_epochCount hordA t, hRHS_sum]
  exact_mod_cast hLHS.trans hRHS.symm

/-! ### 3. Calibrated CPMM Bounds, Stationary Fees, and Non-Vacuity Theorem -/

private lemma cpmm_buy_sell_bounds :
    (∀ i : calibratedPool.NodeIdx, 0 < i.val →
      98 ≤ calibratedPool.buyRateAt i ∧ calibratedPool.buyRateAt i ≤ 102 ∧
      0 < calibratedPool.buyDeltaAt i ∧ calibratedPool.buyDeltaAt i ≤ 27 / 100) ∧
    (∀ i : calibratedPool.NodeIdx, i.val < 2 * calibratedPool.reserveGrid.halfLen →
      98 ≤ calibratedPool.sellRateAt i ∧ calibratedPool.sellRateAt i ≤ 102 ∧
      0 < calibratedPool.sellDeltaAt i ∧ calibratedPool.sellDeltaAt i ≤ 27 / 100) := by
  let : IsCompetitivePool calibratedPool := isComp_calibratedPool
  have hp : (0 : ℝ) < 5000 := by norm_num
  have hδ : (0 : ℝ) < 1 / 10 := by norm_num
  have hz : (0 : ℝ) < 100 - (1 / 10) * (20 : ℕ) := by norm_num
  have hhalf : calibratedPool.reserveGrid.halfLen = 20 := by
    change (cpmmPriceGrid 5000 100 (1 / 10) 20).halfLen = 20
    exact cpmmPriceGrid_halfLen _ _ _ _
  have hstep_bounds (j : Fin (2 * calibratedPool.reserveGrid.halfLen)) :
      98 ≤ calibratedPool.marketMaker.buyRate calibratedPool.reserveGrid j ∧
      calibratedPool.marketMaker.buyRate calibratedPool.reserveGrid j ≤ 102 ∧
      0 < calibratedPool.reserveGrid.stepDelta j ∧
      calibratedPool.reserveGrid.stepDelta j ≤ 27 / 100 := by
    have hj_lt : j.val < 40 := by have := j.isLt; omega
    let j' : Fin (2 * 20) := ⟨j.val, hj_lt⟩
    have hbr : calibratedPool.marketMaker.buyRate calibratedPool.reserveGrid j =
        Real.sqrt ((100 - (1 / 10 : ℝ) * ((j.val : ℝ) - 20)) *
          (100 - (1 / 10 : ℝ) * ((j.val : ℝ) + 1 - 20))) :=
      buyRate_cpmmPriceGrid hp hδ hz j'
    have hz1 : 98 ≤ 100 - (1 / 10 : ℝ) * ((j.val : ℝ) - 20) ∧
        100 - (1 / 10 : ℝ) * ((j.val : ℝ) - 20) ≤ 102 := by
      have : (j.val : ℝ) ≤ 39 := by exact_mod_cast Nat.le_of_lt_succ hj_lt
      have : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
      constructor <;> linarith
    have hz2 : 98 ≤ 100 - (1 / 10 : ℝ) * ((j.val : ℝ) + 1 - 20) ∧
        100 - (1 / 10 : ℝ) * ((j.val : ℝ) + 1 - 20) ≤ 102 := by
      have : (j.val : ℝ) ≤ 39 := by exact_mod_cast Nat.le_of_lt_succ hj_lt
      have : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
      constructor <;> linarith
    have h98 : 98 ≤ calibratedPool.marketMaker.buyRate calibratedPool.reserveGrid j := by
      rw [hbr, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 98)]; exact Real.sqrt_le_sqrt (by nlinarith)
    have h102 : calibratedPool.marketMaker.buyRate calibratedPool.reserveGrid j ≤ 102 := by
      rw [hbr, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 102)]; exact Real.sqrt_le_sqrt (by nlinarith)
    have hpos : 0 < calibratedPool.reserveGrid.stepDelta j :=
      calibratedPool.reserveGrid.stepDelta_pos j
    have hΔ_le : calibratedPool.reserveGrid.stepDelta j ≤ 27 / 100 := by
      rw [ReserveGrid.stepDelta_apply]
      have hg1 : calibratedPool.reserveGrid.grid j.castSucc =
          Real.sqrt (5000 ^ 2 / (100 - (1 / 10 : ℝ) * ((j.val : ℝ) - 20))) :=
        cpmmPriceGrid_grid 5000 100 (1 / 10) 20 ⟨j.val, by omega⟩
      have hg2 : calibratedPool.reserveGrid.grid j.succ =
          Real.sqrt (5000 ^ 2 / (100 - (1 / 10 : ℝ) * ((j.val : ℝ) + 1 - 20))) :=
        (cpmmPriceGrid_grid 5000 100 (1 / 10) 20 ⟨j.val + 1, by omega⟩).trans
          (by push_cast; rfl)
      set a := 100 - (1 / 10 : ℝ) * ((j.val : ℝ) - 20)
      set b := 100 - (1 / 10 : ℝ) * ((j.val : ℝ) + 1 - 20)
      have hab : a - b = 1 / 10 := by dsimp only [a, b]; ring
      have ha : 98 ≤ a := hz1.1; have hb : 98 ≤ b := hz2.1
      have hdiff_mul : (Real.sqrt (5000 ^ 2 / b) - Real.sqrt (5000 ^ 2 / a)) *
          (Real.sqrt (5000 ^ 2 / b) + Real.sqrt (5000 ^ 2 / a)) =
          5000 ^ 2 / b - 5000 ^ 2 / a := by
        nlinarith [Real.sq_sqrt (show 0 ≤ 5000 ^ 2 / b by positivity),
          Real.sq_sqrt (show 0 ≤ 5000 ^ 2 / a by positivity)]
      have hsum_ge : 2 * (5000 / Real.sqrt 102) ≤
          Real.sqrt (5000 ^ 2 / b) + Real.sqrt (5000 ^ 2 / a) := by
        have h1 : 5000 / Real.sqrt 102 ≤ Real.sqrt (5000 ^ 2 / b) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]; gcongr; exact hz2.2
        have h2 : 5000 / Real.sqrt 102 ≤ Real.sqrt (5000 ^ 2 / a) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]; gcongr; exact hz1.2
        linarith
      have hsq102 : Real.sqrt 102 ≤ 101 / 10 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 101 / 10)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hsum_num : (990 : ℝ) ≤ Real.sqrt (5000 ^ 2 / b) + Real.sqrt (5000 ^ 2 / a) := by
        have h1 : (990 : ℝ) ≤ 2 * (5000 / (101 / 10)) := by norm_num
        have h2 : 2 * (5000 / (101 / 10)) ≤ 2 * (5000 / Real.sqrt 102) := by gcongr
        linarith
      have hrhs_le : 5000 ^ 2 / b - 5000 ^ 2 / a ≤ 5000 ^ 2 * (1 / 10) / (98 * 98) := by
        rw [div_sub_div _ _ (by linarith) (by linarith), show 5000 ^ 2 * a - b * 5000 ^ 2 =
          5000 ^ 2 * (a - b) by ring, hab]; gcongr
      rw [hg1, hg2]
      have hnn : 0 ≤ Real.sqrt (5000 ^ 2 / b) - Real.sqrt (5000 ^ 2 / a) := by
        rw [sub_nonneg]; exact Real.sqrt_le_sqrt (by gcongr; linarith)
      nlinarith
    exact ⟨h98, h102, hpos, hΔ_le⟩
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have h := hstep_bounds ⟨i.val - 1, by omega⟩
    simpa [DexPool.buyRateAt_apply, DexPool.buyDeltaAt_apply,
      ConstantFunctionMarketMaker.buyRateAt_apply, ReserveGrid.buyDeltaAt_apply, hi] using h
  · have h := hstep_bounds ⟨i.val, hi⟩
    rw [ConstantFunctionMarketMaker.buyRate_eq_sellRate] at h
    simpa [DexPool.sellRateAt_apply, DexPool.sellDeltaAt_apply,
      ConstantFunctionMarketMaker.sellRateAt_apply, ReserveGrid.sellDeltaAt_apply, hi] using h

private lemma seven_halves_lt_log_fifty : (7 / 2 : ℝ) < Real.log 50 := by
  have hexp1 : Real.exp 1 < 28 / 10 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp7 : Real.exp 7 < (50 : ℝ) ^ 2 := by
    rw [show (7 : ℝ) = (7 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    calc (Real.exp 1) ^ 7 < (28 / 10 : ℝ) ^ 7 := by gcongr
      _ < (50 : ℝ) ^ 2 := by norm_num
  have hlog : (7 : ℝ) < Real.log ((50 : ℝ) ^ 2) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp7
  rw [Real.log_pow, Nat.cast_ofNat] at hlog; linarith

private def feeBuyStatic (i : calibratedPool.NodeIdx) : ℝ :=
  if 0 < i.val then
    ((200 + 2 * calibratedPool.buyRateAt calibratedPool.centerIdx -
      4 * calibratedPool.buyRateAt i) * calibratedPool.buyDeltaAt i + Real.log 50) /
    (4 * calibratedPool.buyRateAt i * calibratedPool.buyDeltaAt i)
  else 1

private def feeSellStatic (i : calibratedPool.NodeIdx) : ℝ :=
  if i.val < 2 * calibratedPool.reserveGrid.halfLen then
    ((4 * calibratedPool.sellRateAt i - 200 -
      2 * calibratedPool.sellRateAt calibratedPool.centerIdx) * calibratedPool.sellDeltaAt i +
      Real.log 50) /
    (4 * calibratedPool.sellRateAt i * calibratedPool.sellDeltaAt i)
  else 1

private lemma feeBuyStatic_intensity_and_lb (i : calibratedPool.NodeIdx) :
    controlledBuyIntensity calibratedPool calibratedPool 100 0 (feeBuyStatic i) i
      calibratedPool.centerIdx = (if 0 < i.val then 1 else 0) ∧
    (0 < i.val →
      13 / 200 ≤ feeBuyStatic i * calibratedPool.buyRateAt i * calibratedPool.buyDeltaAt i) := by
  let : IsCompetitivePool calibratedPool := isComp_calibratedPool
  have hlam : calibratedPool.lamBuy = 50 := rfl
  have hk0 : calibratedPool.kappaOracle = 2 := rfl
  have hk1 : calibratedPool.kappaComp = 2 := rfl
  constructor
  · rw [controlledBuyIntensity_apply]; split_ifs with hi
    · have hr := (calibratedPool.buyRateAt_pos hi).ne'
      have hd := (calibratedPool.buyDeltaAt_pos hi).ne'
      suffices hexp : (calibratedPool.kappaOracle *
            ((100 - 0) - calibratedPool.feeBuyRateAt i (feeBuyStatic i)) +
          calibratedPool.kappaComp * (calibratedPool.buyRateAt calibratedPool.centerIdx -
            calibratedPool.feeBuyRateAt i (feeBuyStatic i))) *
          calibratedPool.buyDeltaAt i = -Real.log 50 by
        rw [hlam, hexp, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      rw [hk0, hk1, DexPool.feeBuyRateAt_apply, feeBuyStatic,
        ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      field_simp; ring
    · rfl
  · intro hi
    have hbdA := cpmm_buy_sell_bounds.1 i hi
    have hbdB := cpmm_buy_sell_bounds.1 calibratedPool.centerIdx calibratedPool.centerIdx_val_pos
    have hdiff : |(200 + 2 * calibratedPool.buyRateAt calibratedPool.centerIdx -
        4 * calibratedPool.buyRateAt i) * calibratedPool.buyDeltaAt i| ≤ 324 / 100 := by
      rw [abs_mul]
      have h1 : |200 + 2 * calibratedPool.buyRateAt calibratedPool.centerIdx -
          4 * calibratedPool.buyRateAt i| ≤ 12 :=
        abs_le.mpr ⟨by linarith [hbdA.2.1, hbdB.1], by linarith [hbdA.1, hbdB.2.1]⟩
      have h2 : |calibratedPool.buyDeltaAt i| ≤ 27 / 100 :=
        (abs_of_pos hbdA.2.2.1).symm ▸ hbdA.2.2.2
      exact (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have hge_neg := neg_le_of_abs_le hdiff
    have hr : calibratedPool.buyRateAt i ≠ 0 := by linarith [hbdA.1]
    have hd := hbdA.2.2.1.ne'
    suffices hmul : feeBuyStatic i * calibratedPool.buyRateAt i * calibratedPool.buyDeltaAt i =
        ((200 + 2 * calibratedPool.buyRateAt calibratedPool.centerIdx -
          4 * calibratedPool.buyRateAt i) * calibratedPool.buyDeltaAt i + Real.log 50) / 4 by
      linarith [seven_halves_lt_log_fifty]
    rw [feeBuyStatic, ite_eq_left_iff.mpr fun h ↦ absurd hi h]; field_simp

private lemma feeSellStatic_intensity_and_lb (i : calibratedPool.NodeIdx) :
    controlledSellIntensity calibratedPool calibratedPool 100 0 (feeSellStatic i) i
      calibratedPool.centerIdx =
      (if i.val < 2 * calibratedPool.reserveGrid.halfLen then 1 else 0) ∧
    (i.val < 2 * calibratedPool.reserveGrid.halfLen →
      13 / 200 ≤ feeSellStatic i * calibratedPool.sellRateAt i * calibratedPool.sellDeltaAt i) := by
  let : IsCompetitivePool calibratedPool := isComp_calibratedPool
  have hlam : calibratedPool.lamSell = 50 := rfl
  have hk0 : calibratedPool.kappaOracle = 2 := rfl; have hk1 : calibratedPool.kappaComp = 2 := rfl
  constructor
  · rw [controlledSellIntensity_apply]; split_ifs with hi
    · have hr := (calibratedPool.sellRateAt_pos hi).ne'
      have hd := (calibratedPool.sellDeltaAt_pos hi).ne'
      suffices hexp : (calibratedPool.kappaOracle *
            (calibratedPool.feeSellRateAt i (feeSellStatic i) - (100 + 0)) +
          calibratedPool.kappaComp * (calibratedPool.feeSellRateAt i (feeSellStatic i) -
            calibratedPool.sellRateAt calibratedPool.centerIdx)) *
          calibratedPool.sellDeltaAt i = -Real.log 50 by
        rw [hlam, hexp, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      rw [hk0, hk1, DexPool.feeSellRateAt_apply, feeSellStatic,
        ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      field_simp; ring
    · rfl
  · intro hi
    have hbdA := cpmm_buy_sell_bounds.2 i hi
    have hbdB := cpmm_buy_sell_bounds.2 calibratedPool.centerIdx calibratedPool.centerIdx_val_lt
    have hdiff : |(4 * calibratedPool.sellRateAt i - 200 -
        2 * calibratedPool.sellRateAt calibratedPool.centerIdx) *
        calibratedPool.sellDeltaAt i| ≤ 324 / 100 := by
      rw [abs_mul]
      have h1 : |4 * calibratedPool.sellRateAt i - 200 -
          2 * calibratedPool.sellRateAt calibratedPool.centerIdx| ≤ 12 :=
        abs_le.mpr ⟨by linarith [hbdA.1, hbdB.2.1], by linarith [hbdA.2.1, hbdB.1]⟩
      have h2 : |calibratedPool.sellDeltaAt i| ≤ 27 / 100 :=
        (abs_of_pos hbdA.2.2.1).symm ▸ hbdA.2.2.2
      exact (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have hge_neg := neg_le_of_abs_le hdiff
    have hr : calibratedPool.sellRateAt i ≠ 0 := by linarith [hbdA.1]
    have hd := hbdA.2.2.1.ne'
    suffices hmul : feeSellStatic i * calibratedPool.sellRateAt i * calibratedPool.sellDeltaAt i =
        ((4 * calibratedPool.sellRateAt i - 200 -
          2 * calibratedPool.sellRateAt calibratedPool.centerIdx) * calibratedPool.sellDeltaAt i +
          Real.log 50) / 4 by
      linarith [seven_halves_lt_log_fifty]
    rw [feeSellStatic, ite_eq_left_iff.mpr fun h ↦ absurd hi h]; field_simp

/-- **Intended-domain continuous-time non-vacuity realization**: on the calibrated symmetric CPMM
duopoly market (`T = 1`, `s = 100`, `p = 5000`, `δ = 0.1`, `N = 20`, `λ⁺ = λ⁻ = 50`,
`k^{A,0} = k^{A,B} = 2`), there exists a genuine probability space driven by two independent
rate-`1` Poisson point processes with adapted reflected inventory dynamics and stationary fees
satisfying every hypothesis of `duopoly_approxValue_hjb_verificationA`, the HJB upper bound, and
strict positivity of expected cumulative fee revenue. -/
theorem exists_nontrivial_duopoly_hjb_realization :
    let M : DuopolyMarket := cpmmDuopolyMarket 1
      (cpmmPool 5000 100 (1 / 10) 20 50 50 2 2)
      (cpmmPool 5000 100 (1 / 10) 20 50 50 2 2) 100 0
    let j : M.poolB.NodeIdx := M.poolB.centerIdx
    ∃ (_ : IsDuopolyMarket M) (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ mΩ)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (τBuy τSell : ℕ → Ω → ℝ)
      (Y YLeft : ℝ → Ω → M.poolA.NodeIdx) (feeBuy feeSell : ℝ → Ω → ℝ),
      IsAdaptedStoppingSeq ℱ τBuy ∧
      IsAdaptedStoppingSeq ℱ τSell ∧
      (∀ ω, IsOrderlyJumpSeq (fun k ↦ τBuy k ω)) ∧
      (∀ ω, IsOrderlyJumpSeq (fun k ↦ τSell k ω)) ∧
      (∀ ω n₁ n₂, τBuy n₁ ω ∈ Set.Ioc 0 M.horizon → τBuy n₁ ω ≠ τSell n₂ ω) ∧
      IsStochasticIntensity ℱ μ (seqCountingProcess τBuy)
        (fun u ω ↦ controlledBuyIntensity M.poolA M.poolB 100 0 (feeBuy u ω) (YLeft u ω) j) ∧
      IsStochasticIntensity ℱ μ (seqCountingProcess τSell)
        (fun u ω ↦ controlledSellIntensity M.poolA M.poolB 100 0 (feeSell u ω) (YLeft u ω) j) ∧
      Measurable[ℱ 0] (Y 0) ∧
      Adapted ℱ YLeft ∧
      (∀ ω a b, 0 ≤ a → a ≤ b → b ≤ M.horizon →
        (∀ n, τBuy n ω ∉ Set.Ioc a b) → (∀ n, τSell n ω ∉ Set.Ioc a b) → Y b ω = Y a ω) ∧
      (∀ ω, ∀ b ∈ Set.Ioc 0 M.horizon, ∃ δ > 0, ∀ u, b - δ < u → u < b → Y u ω = YLeft b ω) ∧
      (∀ ω n, τBuy n ω ∈ Set.Ioc 0 M.horizon →
        Y (τBuy n ω) ω = M.poolA.buyNextIdx (YLeft (τBuy n ω) ω)) ∧
      (∀ ω n, τSell n ω ∈ Set.Ioc 0 M.horizon →
        Y (τSell n ω) ω = M.poolA.sellNextIdx (YLeft (τSell n ω) ω)) ∧
      Adapted ℱ feeBuy ∧ Adapted ℱ feeSell ∧
      (∃ C : ℝ, ∀ u ω, |feeBuy u ω| ≤ C) ∧ (∃ C : ℝ, ∀ u ω, |feeSell u ω| ≤ C) ∧
      (∀ ω, ∀ u ∈ Set.Ioc 0 M.horizon,
        ContinuousWithinAt (fun s' ↦ feeBuy s' ω) (Set.Iic u) u) ∧
      (∀ ω, ∀ u ∈ Set.Ioc 0 M.horizon,
        ContinuousWithinAt (fun s' ↦ feeSell s' ω) (Set.Iic u) u) ∧
      (∫ ω, cumFeeRevenue M.poolA τBuy τSell YLeft feeBuy feeSell 0 M.horizon ω ∂μ ≤
        ∫ ω, duopolyApproxValueA M 100 0 (Y 0 ω) j 0 ∂μ) ∧
      0 < ∫ ω, cumFeeRevenue M.poolA τBuy τSell YLeft feeBuy feeSell 0 M.horizon ω ∂μ := by
  change ∃ (_ : IsDuopolyMarket calibratedMarket) (Ω : Type) (mΩ : MeasurableSpace Ω)
    (ℱ : Filtration ℝ mΩ) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (τBuy' τSell' : ℕ → Ω → ℝ) (Y YLeft : ℝ → Ω → calibratedMarket.poolA.NodeIdx)
    (feeBuy' feeSell' : ℝ → Ω → ℝ), _
  have hhor : calibratedMarket.horizon = 1 := rfl
  let : IsCompetitivePool calibratedPool := isComp_calibratedPool
  let : IsDuopolyMarket calibratedMarket := isDuopoly_calibratedMarket
  let : IsProbabilityMeasure duopolyMeasure := isProb_duopolyMeasure
  obtain ⟨hτBuy_adap, hτSell_adap, hYLeft_adap, hY0⟩ := adapted_processes
  let feeBuy : ℝ → DuopolyOmega → ℝ := fun u ω ↦ feeBuyStatic (YLeftProc u ω)
  let feeSell : ℝ → DuopolyOmega → ℝ := fun u ω ↦ feeSellStatic (YLeftProc u ω)
  let hNodeAdap (g : calibratedPool.NodeIdx → ℝ) :
      Adapted duopolyFiltration (fun u ω ↦ g (YLeftProc u ω)) := fun u ↦ by
    let : MeasurableSpace DuopolyOmega := duopolyFiltration u
    exact (Measurable.of_discrete (f := g)).comp (hYLeft_adap u)
  let hNodeLC (g : calibratedPool.NodeIdx → ℝ) (ω : DuopolyOmega) {u : ℝ} (hu : 0 < u) :
      ContinuousWithinAt (fun s' ↦ g (YLeftProc s' ω)) (Set.Iic u) u :=
    (continuous_of_discreteTopology (f := g)).continuousAt.comp_continuousWithinAt
      (YLeft_continuousWithinAt ω hu)
  let gHBuy : calibratedPool.NodeIdx → ℝ := fun i ↦ if 0 < i.val then 1 else 0
  let gHSell : calibratedPool.NodeIdx → ℝ :=
    fun i ↦ if i.val < 2 * calibratedPool.reserveGrid.halfLen then 1 else 0
  let HBuy : ℝ → DuopolyOmega → ℝ := fun u ω ↦ gHBuy (YLeftProc u ω)
  let HSell : ℝ → DuopolyOmega → ℝ := fun u ω ↦ gHSell (YLeftProc u ω)
  have hrBuy : IsStochasticIntensity duopolyFiltration duopolyMeasure
      (seqCountingProcess τBuy)
      (fun u ω ↦ controlledBuyIntensity calibratedPool calibratedPool 100 0
        (feeBuy u ω) (YLeftProc u ω) calibratedPool.centerIdx) := by
    rw [show (fun u ω ↦ controlledBuyIntensity calibratedPool calibratedPool 100 0
        (feeBuy u ω) (YLeftProc u ω) calibratedPool.centerIdx) = HBuy from
      funext₂ fun u ω ↦ (feeBuyStatic_intensity_and_lb (YLeftProc u ω)).1]
    refine isStochasticIntensity_of_jumpIntegralOn isAdaptedStoppingSeq_M₁
      (fun ω ↦ good_isOrderlyJumpSeq (good_M₁ ω)) isStochasticIntensity_M₁
      hτBuy_adap τBuy_isOrderly (hNodeAdap gHBuy)
      (fun u ω ↦ by dsimp only [HBuy, gHBuy]; split_ifs <;> norm_num)
      (fun u ω ↦ by dsimp only [HBuy, gHBuy]; split_ifs <;> norm_num)
      (fun ω u hu ↦ hNodeLC gHBuy ω hu)
      (fun t _ ω ↦ seqCountingProcess_thinned_eq false t ω)
      (fun t ht ω ↦ by
        have hpos0 : 0 < τBuy 0 ω := by classical exact rawTime_pos _ ω
        rw [seqCountingProcess_eq_epochCount (τBuy_isOrderly ω) t,
          (epochCount_eq_zero_iff (τBuy_isOrderly ω) t).mpr (ht.trans_lt hpos0), Nat.cast_zero])
  have hrSell : IsStochasticIntensity duopolyFiltration duopolyMeasure
      (seqCountingProcess τSell)
      (fun u ω ↦ controlledSellIntensity calibratedPool calibratedPool 100 0
        (feeSell u ω) (YLeftProc u ω) calibratedPool.centerIdx) := by
    rw [show (fun u ω ↦ controlledSellIntensity calibratedPool calibratedPool 100 0
        (feeSell u ω) (YLeftProc u ω) calibratedPool.centerIdx) = HSell from
      funext₂ fun u ω ↦ (feeSellStatic_intensity_and_lb (YLeftProc u ω)).1]
    refine isStochasticIntensity_of_jumpIntegralOn isAdaptedStoppingSeq_M₂
      (fun ω ↦ good_isOrderlyJumpSeq (good_M₂ ω)) isStochasticIntensity_M₂
      hτSell_adap τSell_isOrderly (hNodeAdap gHSell)
      (fun u ω ↦ by dsimp only [HSell, gHSell]; split_ifs <;> norm_num)
      (fun u ω ↦ by dsimp only [HSell, gHSell]; split_ifs <;> norm_num)
      (fun ω u hu ↦ hNodeLC gHSell ω hu)
      (fun t _ ω ↦ seqCountingProcess_thinned_eq true t ω)
      (fun t ht ω ↦ by
        have hpos0 : 0 < τSell 0 ω := by classical exact rawTime_pos _ ω
        rw [seqCountingProcess_eq_epochCount (τSell_isOrderly ω) t,
          (epochCount_eq_zero_iff (τSell_isOrderly ω) t).mpr (ht.trans_lt hpos0), Nat.cast_zero])
  have hfeeBuy_adap : Adapted duopolyFiltration feeBuy := hNodeAdap feeBuyStatic
  have hfeeSell_adap : Adapted duopolyFiltration feeSell := hNodeAdap feeSellStatic
  have hfeeBuy_bdd : ∃ C : ℝ, ∀ u ω, |feeBuy u ω| ≤ C :=
    ⟨∑ i : calibratedPool.NodeIdx, |feeBuyStatic i|, fun u ω ↦
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (feeBuyStatic k)) (Finset.mem_univ _)⟩
  have hfeeSell_bdd : ∃ C : ℝ, ∀ u ω, |feeSell u ω| ≤ C :=
    ⟨∑ i : calibratedPool.NodeIdx, |feeSellStatic i|, fun u ω ↦
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (feeSellStatic k)) (Finset.mem_univ _)⟩
  have hfeeBuy_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 calibratedMarket.horizon,
      ContinuousWithinAt (fun s' ↦ feeBuy s' ω) (Set.Iic u) u :=
    fun ω u hu ↦ hNodeLC feeBuyStatic ω hu.1
  have hfeeSell_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 calibratedMarket.horizon,
      ContinuousWithinAt (fun s' ↦ feeSell s' ω) (Set.Iic u) u :=
    fun ω u hu ↦ hNodeLC feeSellStatic ω hu.1
  have hT_nn : (0 : ℝ) ≤ calibratedMarket.horizon := by rw [hhor]; norm_num
  have hver := (duopoly_approxValue_hjb_verificationA (M := calibratedMarket) (s := 100)
    (j := calibratedMarket.poolB.centerIdx) (t := 0) (cashA := 0) le_rfl hT_nn
    hτBuy_adap hτSell_adap τBuy_isOrderly τSell_isOrderly
    (fun ω n₁ n₂ _ ↦ τBuy_disjoint_τSell ω n₁ n₂) hrBuy hrSell hY0 hYLeft_adap
    (fun ω a b ha hab _ hnoB hnoS ↦ (Y_const_and_left_and_jumps ω).1 a b ha hab hnoB hnoS)
    (fun ω b hb ↦ (Y_const_and_left_and_jumps ω).2.1 b hb.1)
    (fun ω n _ ↦ (Y_const_and_left_and_jumps ω).2.2.1 n)
    (fun ω n _ ↦ (Y_const_and_left_and_jumps ω).2.2.2 n)
    hfeeBuy_adap hfeeSell_adap hfeeBuy_bdd hfeeSell_bdd hfeeBuy_lc hfeeSell_lc).1
  rw [zero_add] at hver
  have hyLeft_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 calibratedMarket.horizon,
      ContinuousWithinAt (fun s' ↦ YLeftProc s' ω) (Set.Iic u) u :=
    fun ω u hu ↦ YLeft_continuousWithinAt ω hu.1
  have hint_rev := integral_cumFeeRevenue_eq calibratedPool hτBuy_adap hτSell_adap
    τBuy_isOrderly τSell_isOrderly hrBuy hrSell hYLeft_adap hyLeft_lc
    hfeeBuy_adap hfeeSell_adap hfeeBuy_bdd hfeeSell_bdd hfeeBuy_lc hfeeSell_lc le_rfl hT_nn
  let gBuy : calibratedPool.NodeIdx → ℝ := fun i ↦ calibratedPool.buyRateAt i *
    calibratedPool.buyDeltaAt i
  let gSell : calibratedPool.NodeIdx → ℝ := fun i ↦ calibratedPool.sellRateAt i *
    calibratedPool.sellDeltaAt i
  let revRate (u : ℝ) (ω : DuopolyOmega) : ℝ :=
    (feeBuy u ω * calibratedPool.buyRateAt (YLeftProc u ω) *
        calibratedPool.buyDeltaAt (YLeftProc u ω)) *
      controlledBuyIntensity calibratedPool calibratedPool 100 0
        (feeBuy u ω) (YLeftProc u ω) calibratedPool.centerIdx +
    (feeSell u ω * calibratedPool.sellRateAt (YLeftProc u ω) *
        calibratedPool.sellDeltaAt (YLeftProc u ω)) *
      controlledSellIntensity calibratedPool calibratedPool 100 0
        (feeSell u ω) (YLeftProc u ω) calibratedPool.centerIdx
  have hBuyProp := integrable_and_integral_jumpIntegralOn_eq_on_Ioc
    (H := fun u ω ↦ feeBuy u ω * gBuy (YLeftProc u ω)) hτBuy_adap τBuy_isOrderly hrBuy
    (fun u _ ↦ adapted_fee_mul_node calibratedPool hYLeft_adap hfeeBuy_adap gBuy u)
    (let ⟨C, hC⟩ := bdd_fee_mul_node calibratedPool YLeftProc hfeeBuy_bdd gBuy;
      ⟨C, fun u _ ω ↦ hC u ω⟩)
    (fun ω u hu ↦ continuousWithinAt_fee_mul_node calibratedPool hyLeft_lc hfeeBuy_lc gBuy ω u hu)
    le_rfl hT_nn
  have hSellProp := integrable_and_integral_jumpIntegralOn_eq_on_Ioc
    (H := fun u ω ↦ feeSell u ω * gSell (YLeftProc u ω)) hτSell_adap τSell_isOrderly hrSell
    (fun u _ ↦ adapted_fee_mul_node calibratedPool hYLeft_adap hfeeSell_adap gSell u)
    (let ⟨C, hC⟩ := bdd_fee_mul_node calibratedPool YLeftProc hfeeSell_bdd gSell;
      ⟨C, fun u _ ω ↦ hC u ω⟩)
    (fun ω u hu ↦ continuousWithinAt_fee_mul_node calibratedPool hyLeft_lc hfeeSell_lc gSell ω u hu)
    le_rfl hT_nn
  have hRHS_int : Integrable
      (fun ω ↦ ∫ u in Set.Ioc 0 calibratedMarket.horizon, revRate u ω) duopolyMeasure := by
    refine (hBuyProp.2.1.add hSellProp.2.1).congr (ae_of_all duopolyMeasure fun ω ↦ ?_)
    dsimp only [Pi.add_apply]; rw [← integral_add (hBuyProp.2.2.1 ω) (hSellProp.2.2.1 ω)]
    exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by
      dsimp only [revRate, gBuy, gSell]; ring
  have hpt_ge (ω : DuopolyOmega) (u : ℝ) : (13 / 200 : ℝ) ≤ revRate u ω := by
    let idx := YLeftProc u ω
    have hb := feeBuyStatic_intensity_and_lb idx; have hs := feeSellStatic_intensity_and_lb idx
    have hhalf_pos : 0 < 2 * calibratedPool.reserveGrid.halfLen := by
      change 0 < 2 * (cpmmPriceGrid 5000 100 (1 / 10) 20).halfLen; rw [cpmmPriceGrid_halfLen]; omega
    change (13 / 200 : ℝ) ≤
      (feeBuyStatic idx * calibratedPool.buyRateAt idx * calibratedPool.buyDeltaAt idx) *
        controlledBuyIntensity calibratedPool calibratedPool 100 0 (feeBuyStatic idx) idx
          calibratedPool.centerIdx +
      (feeSellStatic idx * calibratedPool.sellRateAt idx * calibratedPool.sellDeltaAt idx) *
        controlledSellIntensity calibratedPool calibratedPool 100 0 (feeSellStatic idx) idx
          calibratedPool.centerIdx
    rw [hb.1, hs.1]; by_cases hi : 0 < idx.val
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, mul_one]; have hterm1 := hb.2 hi
      have hterm2 : 0 ≤ (feeSellStatic idx * calibratedPool.sellRateAt idx *
          calibratedPool.sellDeltaAt idx) *
          (if idx.val < 2 * calibratedPool.reserveGrid.halfLen then (1 : ℝ) else 0) := by
        split_ifs with hlt
        · rw [mul_one]; linarith [hs.2 hlt]
        · rw [mul_zero]
      linarith
    · have hi0 := Nat.eq_zero_of_not_pos hi
      have hlt : idx.val < 2 * calibratedPool.reserveGrid.halfLen := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, mul_zero, zero_add,
        ite_eq_left_iff.mpr fun h ↦ absurd hlt h, mul_one]; exact hs.2 hlt
  have hinner_ge (ω : DuopolyOmega) :
      (13 / 200 : ℝ) ≤ ∫ u in Set.Ioc 0 calibratedMarket.horizon, revRate u ω := by
    have hconst : (∫ _ in Set.Ioc 0 calibratedMarket.horizon, (13 / 200 : ℝ)) = 13 / 200 := by
      rw [setIntegral_const, smul_eq_mul, hhor, Real.volume_real_Ioc_of_le (by norm_num)]; norm_num
    have hint_ω : IntegrableOn (fun u ↦ revRate u ω) (Set.Ioc 0 calibratedMarket.horizon) :=
      ((hBuyProp.2.2.1 ω).add (hSellProp.2.2.1 ω)).congr_fun
        (fun u _ ↦ by dsimp only [Pi.add_apply, revRate, gBuy, gSell]; ring) measurableSet_Ioc
    exact hconst ▸ setIntegral_mono_on
      (integrableOn_const (by rw [hhor]; exact measure_Ioc_lt_top.ne))
      hint_ω measurableSet_Ioc fun u _ ↦ hpt_ge ω u
  have hpos_rev :
      0 < ∫ ω, cumFeeRevenue calibratedPool τBuy τSell YLeftProc feeBuy feeSell
        0 calibratedMarket.horizon ω ∂duopolyMeasure := by
    rw [hint_rev]
    have hconst_outer : (∫ _ : DuopolyOmega, (13 / 200 : ℝ) ∂duopolyMeasure) = 13 / 200 := by
      rw [integral_const, probReal_univ, one_smul]
    exact (by norm_num : (0 : ℝ) < 13 / 200).trans_le
      (hconst_outer ▸ integral_mono (integrable_const _) hRHS_int hinner_ge)
  exact ⟨isDuopoly_calibratedMarket, DuopolyOmega, inferInstance, duopolyFiltration,
    duopolyMeasure, isProb_duopolyMeasure, τBuy, τSell, YProc, YLeftProc, feeBuy, feeSell,
    hτBuy_adap, hτSell_adap, τBuy_isOrderly, τSell_isOrderly,
    fun ω n₁ n₂ _ ↦ τBuy_disjoint_τSell ω n₁ n₂, hrBuy, hrSell, hY0, hYLeft_adap,
    fun ω a b ha hab _ hnoB hnoS ↦ (Y_const_and_left_and_jumps ω).1 a b ha hab hnoB hnoS,
    fun ω b hb ↦ (Y_const_and_left_and_jumps ω).2.1 b hb.1,
    fun ω n _ ↦ (Y_const_and_left_and_jumps ω).2.2.1 n,
    fun ω n _ ↦ (Y_const_and_left_and_jumps ω).2.2.2 n,
    hfeeBuy_adap, hfeeSell_adap, hfeeBuy_bdd, hfeeSell_bdd, hfeeBuy_lc, hfeeSell_lc,
    hver, hpos_rev⟩

end DuopolyPoissonRealization

end Papers.arxiv_2603_09669

end
