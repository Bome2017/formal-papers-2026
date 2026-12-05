module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Renming Song, Li Wang, "Laws of
   the iterated logarithm for the range of once-reinforced random walk on $\mathbb{Z}$",
   arXiv:2610.36790 (v1), https://arxiv.org/abs/2610.36790v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36790.ReflectedHalfLineChung
public import Papers.arxiv_2610_36790.ReflectedHalfLineTilted
public import Papers.arxiv_2610_36790.HartmanWintnerLIL

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Probability.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Half-Line Hartman–Wintner Law of the Iterated Logarithm for Reflected ORRW

This module proves Remark 1.2 of `arXiv:2610.36790v1` for the once-reinforced
random walk reflected at `0` on `ℤ₊` for every reinforcement parameter `c > 0` under standard Lean
axioms.

Using exponential tilting on disjoint blocks along `k_n = n^n`, the reverse change-of-measure
lower bound from `ReflectedHalfLineTilted`, the Chung upper bound from `ReflectedHalfLineChung`, and
the second Borel–Cantelli lemma, we prove `liminf_{k → ∞} T_k^+ log log k / k^2 = c^2 / 2` almost
surely and invert via `MonotoneInversion` to obtain
`limsup_{n → ∞} c * M_n / √(2 n log log n) = 1` almost surely (as well as the `rangeWalk` form,
unscaled `1 / c` form, `EReal` form, `c = 1` reflected simple symmetric random walk specialization,
and joint canonical product-space witnesses on `canonicalReflectedORRWWalk`).

## Main declarations

* `IsReflectedOnceReinforcedWalk.iIndepFun_sum_reflectedIncrement_Ico`: mutual independence of
  disjoint block waiting-time sums along a strictly increasing positive sequence `k`.
* `IsReflectedOnceReinforcedWalk.liminf_ereal_reflectedHitTime_le`,
  `IsReflectedOnceReinforcedWalk.liminf_reflectedHitTime_le`,
  `IsReflectedOnceReinforcedWalk.liminf_ereal_reflectedHitTime_eq`,
  `IsReflectedOnceReinforcedWalk.liminf_reflectedHitTime_eq`: exact lower envelope
  `liminf_{k → ∞} T_k^+ log log k / k^2 = c^2 / 2` in `EReal` and `ℝ`.
* `IsReflectedOnceReinforcedWalk.halfLine_hartman_wintner_lil_range`,
  `IsReflectedOnceReinforcedWalk.halfLine_limsup_runningMax_div_sqrt_mul`,
  `IsReflectedOnceReinforcedWalk.halfLine_limsup_runningMax_div_sqrt_two_mul`,
  `IsReflectedOnceReinforcedWalk.halfLine_hartman_wintner_lil_runningMax_bounded`,
  `IsReflectedOnceReinforcedWalk.halfLine_hartman_wintner_lil_runningMax`,
  `IsReflectedOnceReinforcedWalk.halfLine_hartman_wintner_lil_runningMax_ereal`:
  Remark 1.2 half-line Hartman–Wintner LIL `limsup_{n → ∞} c M_n / √(2 n log log n) = 1`.
* `Papers.arxiv_2610_36790.reflectedORRWUpProb_one`,
  `IsReflectedOnceReinforcedWalk.halfLine_ssrw_runningMax_lils`,
  `Papers.arxiv_2610_36790.halfLine_hartman_wintner_lil_canonical`,
  `Papers.arxiv_2610_36790.canonical_reflected_orrw_lils`:
  `c = 1` reflected SSRW specialization and joint canonical product-space witness.

## Source correspondence

* Section 1, Remark 1.2 (`\label{rem-1.2}`, `LIL-ORRW-Hu-Song-Wang-10-27.tex:233-244`), and
  Section 2, Remark 2.3 (`\label{rem-2.3}`, Equation `\eqref{2.5}`) of `arXiv:2610.36790v1`.

## Formalization Notes

None.
-/

public section

open Asymptotics Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2610_36790

/-! ### 1. Mutual independence of disjoint reflected block sums -/

section HalfLineDisjointBlockIndependence

private lemma iIndepFun_sum_of_pairwiseDisjoint_ht
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℕ} (hZ : iIndepFun Z P) (hZ_meas : ∀ i : ℕ, Measurable (Z i))
    {I : ℕ → Finset ℕ} (hdisj : Pairwise (Disjoint on I)) :
    iIndepFun (fun m ω ↦ ∑ i ∈ I m, Z i ω) P := by
  classical
  let G : ℕ → Ω → ℕ := fun m ω ↦ ∑ i ∈ I m, Z i ω
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hsets
  induction s using Finset.induction_on with
  | empty => simp
  | @insert m₀ s hm₀ ih =>
    have hdisj_ST : Disjoint (I m₀) (s.biUnion I) := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      rcases Finset.mem_biUnion.mp hj2 with ⟨m, hm, hjm⟩
      exact Finset.disjoint_left.mp (hdisj fun h : m₀ = m ↦ hm₀ (h ▸ hm)) hj1 hjm
    let fS : Ω → (I m₀ → ℕ) := fun ω i ↦ Z i.1 ω
    let fT : Ω → (s.biUnion I → ℕ) := fun ω j ↦ Z j.1 ω
    have hind : IndepFun fS fT P := hZ.indepFun_finset (I m₀) (s.biUnion I) hdisj_ST hZ_meas
    let U : Set (I m₀ → ℕ) := (fun u : I m₀ → ℕ ↦ ∑ i : I m₀, u i) ⁻¹' sets m₀
    have hU_meas : MeasurableSet U :=
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
        MeasurableSet.of_discrete
    have hU_pre : fS ⁻¹' U = G m₀ ⁻¹' sets m₀ := by
      ext ω; simp only [U, fS, G, Set.mem_preimage]
      rw [Finset.sum_coe_sort (I m₀) (fun i ↦ Z i ω)]
    let φ : ℕ → (s.biUnion I → ℕ) → ℕ := fun m v ↦
      if hm : m ∈ s then ∑ i : I m, v ⟨i.1, Finset.subset_biUnion_of_mem I hm i.2⟩ else 0
    have hφ_meas : ∀ m : ℕ, Measurable (φ m) := fun m ↦ by
      by_cases hm : m ∈ s
      · simp only [φ, hm, ↓reduceDIte]
        exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply _
      · simp only [φ, hm, ↓reduceDIte]; exact measurable_const
    let V : Set (s.biUnion I → ℕ) := ⋂ m ∈ s, φ m ⁻¹' sets m
    have hV_meas : MeasurableSet V :=
      Finset.measurableSet_biInter s fun m _ ↦ (hφ_meas m) MeasurableSet.of_discrete
    have hV_pre : fT ⁻¹' V = ⋂ m ∈ s, G m ⁻¹' sets m := by
      ext ω; simp only [V, Set.mem_preimage, Set.mem_iInter]
      refine forall_congr' fun m ↦ imp_congr_right fun hm ↦ ?_
      simp only [φ, hm, ↓reduceDIte, fT, G]; rw [Finset.sum_coe_sort (I m) (fun i ↦ Z i ω)]
    rw [show (⋂ m ∈ insert m₀ s, G m ⁻¹' sets m) = (fS ⁻¹' U) ∩ (fT ⁻¹' V) by
      rw [hU_pre, hV_pre, Finset.set_biInter_insert],
      hind.measure_inter_preimage_eq_mul U V hU_meas hV_meas, hU_pre, hV_pre,
      ih (fun m hm ↦ hsets m (Finset.mem_insert_of_mem hm)), Finset.prod_insert hm₀]

/-- For any strictly increasing positive sequence `k : ℕ → ℕ`, the disjoint block waiting-time sums
`∑ j ∈ Finset.Ico (k (m + 1)) (k (m + 2)), reflectedIncrement X j ω` (`m : ℕ`) of a reflected
once-reinforced random walk are mutually independent under `P`. -/
theorem IsReflectedOnceReinforcedWalk.iIndepFun_sum_reflectedIncrement_Ico
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) {k : ℕ → ℕ}
    (hk_mono : StrictMonoOn k (Set.Ici 1)) (hk_pos : ∀ n ≥ 1, 1 ≤ k n) :
    iIndepFun
      (fun m ω ↦ ∑ j ∈ Finset.Ico (k (m + 1)) (k (m + 2)), reflectedIncrement X j ω) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let I : ℕ → Finset ℕ := fun m ↦ Finset.Ico (k (m + 1) - 1) (k (m + 2) - 1)
  have hdisj : Pairwise (Disjoint on I) := fun m₁ m₂ hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle := hk_mono.monotoneOn (by omega : 1 ≤ m₁ + 2) (by omega : 1 ≤ m₂ + 1) (by omega)
      exact Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [I, Finset.mem_Ico] at hj1 hj2; omega
    · have hle := hk_mono.monotoneOn (by omega : 1 ≤ m₂ + 2) (by omega : 1 ≤ m₁ + 1) (by omega)
      exact Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [I, Finset.mem_Ico] at hj1 hj2; omega
  convert iIndepFun_sum_of_pairwiseDisjoint_ht hX.iIndepFun_reflectedIncrement_succ
    (fun j ↦ measurable_reflectedIncrement hX.measurable_walk (j + 1)) hdisj using 1
  ext m ω
  have hsum := Finset.sum_Ico_add' (fun j ↦ reflectedIncrement X j ω)
    (k (m + 1) - 1) (k (m + 2) - 1) 1
  rw [Nat.sub_add_cancel (hk_pos _ (by omega)), Nat.sub_add_cancel (hk_pos _ (by omega))] at hsum
  exact hsum.symm

end HalfLineDisjointBlockIndependence

/-! ### 2. Upper `liminf` bound for `reflectedHitTime` via tilted block deviations -/

section HalfLineHitTimeUpperLiminf

private def selfPowSeq_ht (n : ℕ) : ℕ := n ^ n

private noncomputable def selfPowLL_ht (n : ℕ) : ℝ := Real.log (Real.log ((n ^ n : ℕ) : ℝ))

private noncomputable def selfPowMu_ht (c A : ℝ) (n : ℕ) : ℝ := c * selfPowLL_ht n / A

private noncomputable def blockTarget_ht (A : ℝ) (n : ℕ) : ℝ :=
  A * ((n ^ n : ℕ) : ℝ) ^ 2 / selfPowLL_ht n

private def blockWindowSet_ht (A ε : ℝ) (n : ℕ) : Set ℕ :=
  {b : ℕ | (1 - ε) * blockTarget_ht A n ≤ (b : ℝ) ∧ (b : ℝ) ≤ (1 + ε) * blockTarget_ht A n}

private noncomputable def blockWindowEvent_ht {Ω : Type*} (X : ℕ → Ω → ℤ) (A ε : ℝ) (n : ℕ) :
    Set Ω :=
  blockInvRange X selfPowSeq_ht n ⁻¹' blockWindowSet_ht A ε n

private noncomputable def blockSumWindowEvent_ht {Ω : Type*} (X : ℕ → Ω → ℤ) (A ε : ℝ)
    (m : ℕ) : Set Ω :=
  (fun ω ↦ ∑ j ∈ Finset.Ico (selfPowSeq_ht (m + 1)) (selfPowSeq_ht (m + 2)),
    reflectedIncrement X j ω) ⁻¹' blockWindowSet_ht A ε (m + 2)

private lemma ll_pos_of_ge_three_hrw {x : ℝ} (hx : 3 ≤ x) : 0 < Real.log (Real.log x) := by
  have he_lt : Real.exp 1 < x := Real.exp_one_lt_d9.trans_le (by linarith)
  exact Real.log_pos (by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) he_lt)

private lemma selfPowSeq_pos_ht {n : ℕ} (hn : 1 ≤ n) : 1 ≤ selfPowSeq_ht n := Nat.one_le_pow n n hn

private lemma selfPowSeq_ge_self_ht {n : ℕ} (hn : 1 ≤ n) : n ≤ selfPowSeq_ht n :=
  (pow_one n).symm.trans_le (Nat.pow_le_pow_right hn hn)

private lemma strictMonoOn_selfPowSeq_ht : StrictMonoOn selfPowSeq_ht (Set.Ici 1) :=
  strictMonoOn_self_pow

private lemma selfPowLL_pos_ht {n : ℕ} (hn : 2 ≤ n) : 0 < selfPowLL_ht n := by
  have h4 : selfPowSeq_ht 2 ≤ selfPowSeq_ht n :=
    strictMonoOn_selfPowSeq_ht.monotoneOn (by norm_num : (1 : ℕ) ≤ 2)
      (by change (1 : ℕ) ≤ n; omega) hn
  dsimp only [selfPowSeq_ht] at h4
  exact ll_pos_of_ge_three_hrw (by exact_mod_cast le_trans (by norm_num : 3 ≤ 4) h4)

private lemma selfPowMu_growth_ht {c A : ℝ} (hc : 0 < c) (hA : 0 < A) :
    (∀ n ≥ 2, 0 < selfPowMu_ht c A n) ∧ Tendsto (selfPowMu_ht c A) atTop atTop ∧
    selfPowMu_ht c A =o[atTop] (fun n : ℕ ↦ (selfPowSeq_ht n : ℝ)) ∧
    Tendsto (fun n : ℕ ↦ (selfPowSeq_ht (n - 1) : ℝ) * selfPowMu_ht c A n /
      (selfPowSeq_ht n : ℝ)) atTop (𝓝 0) := by
  have hμ_eq : selfPowMu_ht c A = fun n ↦ (c / A) * selfPowLL_ht n := funext fun _ ↦ by
    dsimp only [selfPowMu_ht]; ring
  refine ⟨fun n hn ↦ div_pos (mul_pos hc (selfPowLL_pos_ht hn)) hA,
    hμ_eq ▸ Tendsto.const_mul_atTop (div_pos hc hA) tendsto_ll_self_pow_atTop,
    hμ_eq ▸ ll_self_pow_isLittleO_self_pow.const_mul_left (c / A), ?_⟩
  have h0 := tendsto_self_pow_prev_mul_ll_div.const_mul (c / A)
  rw [mul_zero] at h0
  refine h0.congr' ((eventually_ge_atTop 1).mono fun n hn1 ↦ ?_)
  dsimp only [selfPowSeq_ht, selfPowMu_ht, selfPowLL_ht]
  rw [Nat.cast_pow (n - 1) (n - 1), Nat.cast_sub hn1, Nat.cast_one]; ring

private lemma measurableSet_blockWindowEvent_ht {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℤ} (hX : ∀ m : ℕ, Measurable (X m)) (A ε : ℝ) (n : ℕ) :
    MeasurableSet (blockWindowEvent_ht X A ε n) :=
  measurable_blockInvRange hX selfPowSeq_ht n MeasurableSet.of_discrete

private lemma measurableSet_blockSumWindowEvent_ht {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℤ} (hX : ∀ m : ℕ, Measurable (X m)) (A ε : ℝ) (m : ℕ) :
    MeasurableSet (blockSumWindowEvent_ht X A ε m) :=
  (Finset.measurable_sum _ fun j _ ↦ measurable_reflectedIncrement hX j) MeasurableSet.of_discrete

private lemma iIndepSet_blockSumWindowEvent_ht {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsReflectedOnceReinforcedWalk P c X)
    (A ε : ℝ) : iIndepSet (blockSumWindowEvent_ht X A ε) P := by
  have hind := hX.iIndepFun_sum_reflectedIncrement_Ico strictMonoOn_selfPowSeq_ht
    fun _ ↦ selfPowSeq_pos_ht
  rw [iIndepSet_iff_meas_biInter (measurableSet_blockSumWindowEvent_ht hX.measurable_walk A ε)]
  exact fun s ↦ hind.measure_inter_preimage_eq_mul s (fun _ _ ↦ MeasurableSet.of_discrete)

private lemma eventually_measureReal_blockWindowEvent_ge_ht
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) {A ε : ℝ} (hA : c ^ 2 / 2 < A)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hα_lt : (1 + ε) * c ^ 2 / (2 * A) < 1) :
    ∃ β : ℝ, β < 1 ∧
      ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-β) ≤ P.real (blockWindowEvent_ht X A ε n) := by
  have hc : 0 < c := hX.pos_param
  have hA0 : 0 < A := lt_trans (by positivity) hA
  rcases selfPowMu_growth_ht hc hA0 with ⟨hμ_pos, hμ_top, hμ_o, hμ_prev⟩
  let α : ℝ := (1 + ε) * c ^ 2 / (2 * A)
  let β : ℝ := (α + 1) / 2
  let η : ℝ := (β - α) / 4
  have hη_pos : 0 < η := by dsimp only [η, β]; linarith
  refine ⟨β, by dsimp only [β]; linarith, ?_⟩
  have hQ_one : Tendsto (fun n : ℕ ↦
      (tiltedBlockMeasure P X selfPowSeq_ht (selfPowMu_ht c A) n).real
        (blockWindowEvent_ht X A ε n)) atTop (𝓝 1) := by
    refine (hX.tendsto_tiltedBlockMeasure_window_one strictMonoOn_selfPowSeq_ht
      (fun _ ↦ selfPowSeq_pos_ht) hμ_pos hμ_top hμ_o hμ_prev hε0 hε1).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hll_ne : selfPowLL_ht n ≠ 0 := (selfPowLL_pos_ht hn2).ne'
    have hscale : c * (selfPowSeq_ht n : ℝ) ^ 2 / selfPowMu_ht c A n = blockTarget_ht A n := by
      dsimp only [selfPowSeq_ht, selfPowMu_ht, blockTarget_ht]; field_simp [hc.ne', hA0.ne', hll_ne]
    congr 1; ext ω; simp only [blockWindowEvent_ht, blockWindowSet_ht, Set.mem_preimage,
      Set.mem_ofPred_eq, hscale]
  have hQ_exp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-η * selfPowLL_ht n)) atTop (𝓝 0) := by
    have hbot := tendsto_neg_atTop_atBot.comp
      (Tendsto.const_mul_atTop hη_pos tendsto_ll_self_pow_atTop)
    exact (Real.tendsto_exp_atBot.comp hbot).congr fun _ ↦ by
      dsimp only [Function.comp_apply, selfPowLL_ht]; ring_nf
  have hH_ev := (Asymptotics.isLittleO_iff.mp (hX.blockLogMGF_add_mul_isLittleO
    strictMonoOn_selfPowSeq_ht (fun _ ↦ selfPowSeq_pos_ht) hμ_pos hμ_top hμ_o hμ_prev))
    (div_pos (mul_pos hA0 hη_pos) hc)
  have hquart_zero : Tendsto (fun n : ℕ ↦
      ((1 - ε) * c ^ 4 / (2 * A ^ 3)) * (selfPowLL_ht n / ((n ^ n : ℕ) : ℝ)) ^ 2)
      atTop (𝓝 0) := by
    have h0 := (ll_self_pow_isLittleO_self_pow.tendsto_div_nhds_zero.pow 2).const_mul
      ((1 - ε) * c ^ 4 / (2 * A ^ 3))
    rwa [zero_pow (by norm_num), mul_zero] at h0
  have hll_log : Tendsto (fun n : ℕ ↦ (α + 3 * η) * (selfPowLL_ht n / Real.log (n : ℝ)))
      atTop (𝓝 (α + 3 * η)) := by
    have h0 := tendsto_ll_self_pow_div_log.const_mul (α + 3 * η); rwa [mul_one] at h0
  filter_upwards [eventually_ge_atTop 2, (tendsto_order.mp hQ_one).1 (1 / 2) (by norm_num),
    (tendsto_order.mp hQ_exp_zero).2 (1 / 2) (by norm_num), hH_ev,
    (tendsto_order.mp hquart_zero).2 η hη_pos,
    (tendsto_order.mp hll_log).2 β (by dsimp only [η, β]; linarith)]
    with n hn2 hQ_gt hQ_exp hH_err hq_lt hrat_lt
  have hll_pos : 0 < selfPowLL_ht n := selfPowLL_pos_ht hn2
  have hkn_pos : (0 : ℝ) < ((n ^ n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (selfPowSeq_pos_ht (by omega))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hH_lb : -(c ^ 2 / A + η) * selfPowLL_ht n ≤
      blockLogMGF P X selfPowSeq_ht n (selfPowMu_ht c A n) := by
    simp only [Real.norm_eq_abs, abs_of_pos (hμ_pos n hn2)] at hH_err
    have h1 := neg_le_of_abs_le hH_err
    have h2 : A * η / c * selfPowMu_ht c A n = η * selfPowLL_ht n := by
      dsimp only [selfPowMu_ht]; field_simp [hc.ne', hA0.ne']
    have h3 : c * selfPowMu_ht c A n = (c ^ 2 / A) * selfPowLL_ht n := by
      dsimp only [selfPowMu_ht]; ring
    linarith
  set x : ℝ := (1 - ε) * blockTarget_ht A n
  set θ : ℝ := selfPowMu_ht c A n / ((n ^ n : ℕ) : ℝ)
  have hx_pos : 0 < x := mul_pos (by linarith) (by dsimp only [blockTarget_ht]; positivity)
  have hcosh_lb : (((1 - ε) * c ^ 2 / (2 * A)) - η) * selfPowLL_ht n ≤
      x * Real.log (Real.cosh θ) := by
    have h1 := mul_le_mul_of_nonneg_left (log_cosh_bounds θ).1 hx_pos.le
    have hquad : x * (θ ^ 2 / 2) = ((1 - ε) * c ^ 2 / (2 * A)) * selfPowLL_ht n := by
      dsimp only [x, θ, selfPowMu_ht, blockTarget_ht]
      field_simp [hll_pos.ne', hkn_pos.ne', hA0.ne']
    have hquart : x * (θ ^ 4 / 2) =
        (((1 - ε) * c ^ 4 / (2 * A ^ 3)) * (selfPowLL_ht n / ((n ^ n : ℕ) : ℝ)) ^ 2) *
          selfPowLL_ht n := by
      dsimp only [x, θ, selfPowMu_ht, blockTarget_ht]
      field_simp [hll_pos.ne', hkn_pos.ne', hA0.ne']
    linarith [hquart ▸ mul_le_mul_of_nonneg_right hq_lt.le hll_pos.le]
  have hrev := hX.mul_tiltedBlockMeasure_real_le_measureReal selfPowSeq_ht (selfPowMu_ht c A) n
    (measurableSet_blockWindowEvent_ht hX.measurable_walk A ε n) (x := x) (fun _ hω ↦ hω.1)
  have hprod_lb : Real.exp (-(α + 3 * η) * selfPowLL_ht n) ≤
      Real.exp (blockLogMGF P X selfPowSeq_ht n (selfPowMu_ht c A n)) * (Real.cosh θ) ^ x *
        (tiltedBlockMeasure P X selfPowSeq_ht (selfPowMu_ht c A) n).real
          (blockWindowEvent_ht X A ε n) := by
    have hcosh_rpow : Real.exp ((((1 - ε) * c ^ 2 / (2 * A)) - η) * selfPowLL_ht n) ≤
        (Real.cosh θ) ^ x := by
      rw [Real.rpow_def_of_pos (Real.cosh_pos θ), mul_comm (Real.log (Real.cosh θ)) x]
      exact Real.exp_le_exp.mpr hcosh_lb
    have hmul12 := mul_le_mul (Real.exp_le_exp.mpr hH_lb) hcosh_rpow
      (Real.exp_pos _).le (Real.exp_pos _).le
    have hmul123 := mul_le_mul hmul12 (hQ_exp.le.trans hQ_gt.le) (Real.exp_pos _).le
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Real.cosh_pos θ).le x))
    refine le_trans ?_ hmul123
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (le_of_eq (by dsimp only [α]; field_simp [hA0.ne']; ring))
  have hexp_n : (n : ℝ) ^ (-β) ≤ Real.exp (-(α + 3 * η) * selfPowLL_ht n) := by
    rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) (-β), Real.exp_le_exp]
    have hdiv : (α + 3 * η) * selfPowLL_ht n / Real.log (n : ℝ) < β := by
      simpa [mul_div_assoc] using hrat_lt
    linarith [(div_lt_iff₀ hlogn_pos).mp hdiv]
  exact hexp_n.trans (hprod_lb.trans hrev)

private lemma ae_frequently_blockWindowEvent_ht
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) {A ε : ℝ} (hA : c ^ 2 / 2 < A)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hα_lt : (1 + ε) * c ^ 2 / (2 * A) < 1) :
    ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop, ω ∈ blockWindowEvent_ht X A ε n := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let F' : ℕ → Set Ω := blockSumWindowEvent_ht X A ε
  have hF'_meas : ∀ m : ℕ, MeasurableSet (F' m) :=
    measurableSet_blockSumWindowEvent_ht hX.measurable_walk A ε
  have hae_eq : ∀ m : ℕ, F' m =ᵐ[P] blockWindowEvent_ht X A ε (m + 2) := fun m ↦ by
    filter_upwards [hX.ae_blockInvRange_eq_sum strictMonoOn_selfPowSeq_ht
      (fun _ ↦ selfPowSeq_pos_ht)] with ω hω
    have hsum := hω (m + 2) (by omega)
    rw [show m + 2 - 1 = m + 1 by omega] at hsum
    simp only [F', blockSumWindowEvent_ht, blockWindowEvent_ht, Set.mem_preimage, hsum]
  have htsum_top : (∑' m : ℕ, P (F' m)) = ⊤ := by
    by_contra hne_top
    obtain ⟨β, hβ_lt, hev⟩ := eventually_measureReal_blockWindowEvent_ge_ht hX hA hε0 hε1 hα_lt
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    have hsum_shift : Summable (fun m : ℕ ↦ P.real (F' (m + N₀))) :=
      (summable_nat_add_iff N₀).mpr (ENNReal.summable_toReal hne_top)
    have hdom : Summable (fun m : ℕ ↦ ((m + (N₀ + 2) : ℕ) : ℝ) ^ (-β)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hsum_shift
      rw [measureReal_congr (hae_eq (m + N₀)), show m + (N₀ + 2) = m + N₀ + 2 by omega]
      exact hN₀ (m + N₀ + 2) (by omega)
    linarith [Real.summable_nat_rpow.mp ((summable_nat_add_iff (N₀ + 2)).mp hdom)]
  have hbc : P (Filter.limsup F' atTop) = 1 :=
    ProbabilityTheory.measure_limsup_eq_one hF'_meas
      (iIndepSet_blockSumWindowEvent_ht hX A ε) htsum_top
  have hmeas_ls : MeasurableSet (Filter.limsup F' atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun m ↦
      MeasurableSet.iUnion fun _ ↦ hF'_meas m
  have hae_ls : ∀ᵐ ω ∂P, ω ∈ Filter.limsup F' atTop := by
    rw [ae_iff, show {ω | ω ∉ Filter.limsup F' atTop} = (Filter.limsup F' atTop)ᶜ from rfl,
      measure_compl hmeas_ls (measure_ne_top P _), measure_univ, hbc, tsub_self]
  filter_upwards [hae_ls, hX.ae_blockInvRange_eq_sum strictMonoOn_selfPowSeq_ht
    (fun _ ↦ selfPowSeq_pos_ht)] with ω hω_ls hω_sum
  have hfreq_m : ∃ᶠ m : ℕ in atTop, ω ∈ F' m := Filter.mem_limsup_iff_frequently_mem.mp hω_ls
  rw [frequently_atTop] at hfreq_m ⊢
  intro N
  obtain ⟨m, hmN, hmF⟩ := hfreq_m N
  refine ⟨m + 2, by omega, ?_⟩
  have hsum := hω_sum (m + 2) (by omega)
  rw [show m + 2 - 1 = m + 1 by omega] at hsum
  simpa only [F', blockSumWindowEvent_ht, blockWindowEvent_ht, Set.mem_preimage, hsum] using hmF

private lemma ae_tendsto_reflectedHitTime_selfPow_prev_div
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (reflectedHitTime X (selfPowSeq_ht (n - 1)) ω : ℝ) /
        ((selfPowSeq_ht n : ℝ) ^ 2 / selfPowLL_ht n))
      atTop (𝓝 0) := by
  filter_upwards [hX.limsup_reflectedHitTime_le] with ω ⟨hbdd, hsup⟩
  let C : ℝ := 8 / Real.pi ^ 2 + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  obtain ⟨J, hJ⟩ := eventually_atTop.mp
    (eventually_lt_of_limsup_lt (lt_of_le_of_lt hsup (lt_add_one _)) hbdd)
  have hhi : Tendsto (fun n : ℕ ↦
      C * ((((n - 1) ^ (n - 1) : ℝ) / ((n ^ n : ℕ) : ℝ)) ^ 2 * (selfPowLL_ht n) ^ 2))
      atTop (𝓝 0) := by
    have h0 := tendsto_self_pow_prev_sq_mul_ll_sq_div.const_mul C; rwa [mul_zero] at h0
  refine squeeze_zero' ((eventually_ge_atTop 2).mono fun n hn2 ↦
    div_nonneg (Nat.cast_nonneg _) (div_nonneg (sq_nonneg _) (selfPowLL_pos_ht hn2).le)) ?_ hhi
  filter_upwards [eventually_ge_atTop (max 4 (J + 1))] with n hn
  have hn4 : 4 ≤ n := (le_max_left 4 (J + 1)).trans hn
  have hnJ : J ≤ selfPowSeq_ht (n - 1) :=
    (by omega : J ≤ n - 1).trans (selfPowSeq_ge_self_ht (by omega))
  have hprev3 : 3 ≤ selfPowSeq_ht (n - 1) :=
    (by omega : 3 ≤ n - 1).trans (selfPowSeq_ge_self_ht (by omega))
  have hprev_pos : (0 : ℝ) < (selfPowSeq_ht (n - 1) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkn_pos : (0 : ℝ) < (selfPowSeq_ht n : ℝ) :=
    Nat.cast_pos.mpr (selfPowSeq_pos_ht (by omega))
  have hll_prev_pos : 0 < Real.log (Real.log (selfPowSeq_ht (n - 1) : ℝ)) :=
    ll_pos_of_ge_three_hrw (by exact_mod_cast hprev3)
  have hll_pos : 0 < selfPowLL_ht n := selfPowLL_pos_ht (by omega)
  have hle_k : selfPowSeq_ht (n - 1) ≤ selfPowSeq_ht n :=
    (strictMonoOn_selfPowSeq_ht (by omega : 1 ≤ n - 1) (by omega : 1 ≤ n) (by omega)).le
  have hll_le : Real.log (Real.log (selfPowSeq_ht (n - 1) : ℝ)) ≤ selfPowLL_ht n := by
    dsimp only [selfPowLL_ht, selfPowSeq_ht] at hprev3 hle_k ⊢
    exact Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < (n - 1) ^ (n - 1))))
      (Real.log_le_log hprev_pos (Nat.cast_le.mpr hle_k))
  have hden_prev : 0 < (selfPowSeq_ht (n - 1) : ℝ) ^ 2 *
      Real.log (Real.log (selfPowSeq_ht (n - 1) : ℝ)) := by positivity
  have hT_le : (reflectedHitTime X (selfPowSeq_ht (n - 1)) ω : ℝ) ≤
      C * (selfPowSeq_ht (n - 1) : ℝ) ^ 2 * selfPowLL_ht n := by
    have h1 := ((div_lt_iff₀ hden_prev).mp (hJ (selfPowSeq_ht (n - 1)) hnJ)).le
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hll_le (sq_nonneg (selfPowSeq_ht (n - 1) : ℝ))) hC_pos.le
    linarith
  have hcast : (selfPowSeq_ht (n - 1) : ℝ) = ((n - 1) ^ (n - 1) : ℝ) := by
    dsimp only [selfPowSeq_ht]; rw [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
  calc (reflectedHitTime X (selfPowSeq_ht (n - 1)) ω : ℝ) /
        ((selfPowSeq_ht n : ℝ) ^ 2 / selfPowLL_ht n)
      ≤ (C * (selfPowSeq_ht (n - 1) : ℝ) ^ 2 * selfPowLL_ht n) /
          ((selfPowSeq_ht n : ℝ) ^ 2 / selfPowLL_ht n) :=
        div_le_div_of_nonneg_right hT_le (div_pos (sq_pos_of_pos hkn_pos) hll_pos).le
    _ = C * ((((n - 1) ^ (n - 1) : ℝ) / ((n ^ n : ℕ) : ℝ)) ^ 2 * (selfPowLL_ht n) ^ 2) := by
        rw [hcast]; dsimp only [selfPowSeq_ht]; field_simp [hkn_pos.ne', hll_pos.ne']

private lemma ae_liminf_ereal_reflectedHitTime_le_of_params
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) {A ε : ℝ} (hA : c ^ 2 / 2 < A)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hα_lt : (1 + ε) * c ^ 2 / (2 * A) < 1) :
    ∀ᵐ ω ∂P, Filter.liminf
      (fun k : ℕ ↦
        (((reflectedHitTime X k ω : ℝ) * Real.log (Real.log k) / (k : ℝ) ^ 2 : ℝ) : EReal))
      atTop ≤ (((1 + 2 * ε) * A : ℝ) : EReal) := by
  have hA0 : 0 < A := lt_of_le_of_lt (by positivity) hA
  filter_upwards [hX.ae_reflectedHitTime_eq_one_add_sum, hX.ae_reflectedHitTime_eq_invRange,
    ae_frequently_blockWindowEvent_ht hX hA hε0 hε1 hα_lt,
    ae_tendsto_reflectedHitTime_selfPow_prev_div hX] with ω hsum heq_inv hfreq hprev0
  have hev_prev := (tendsto_order.mp hprev0).2 (ε * A) (mul_pos hε0 hA0)
  have hfreq_n : ∃ᶠ n : ℕ in atTop,
      2 ≤ n ∧ (reflectedHitTime X (selfPowSeq_ht n) ω : ℝ) * selfPowLL_ht n /
        (selfPowSeq_ht n : ℝ) ^ 2 ≤ (1 + 2 * ε) * A := by
    refine (hfreq.and_eventually ((eventually_ge_atTop 2).and hev_prev)).mono
      fun n ⟨hwin, hn2, hprev_lt⟩ ↦ ⟨hn2, ?_⟩
    have ha : 1 ≤ selfPowSeq_ht (n - 1) := selfPowSeq_pos_ht (by omega)
    have hab : selfPowSeq_ht (n - 1) ≤ selfPowSeq_ht n :=
      (strictMonoOn_selfPowSeq_ht (by omega : 1 ≤ n - 1) (by omega : 1 ≤ n) (by omega)).le
    have hmono_T : reflectedHitTime X (selfPowSeq_ht (n - 1)) ω ≤
        reflectedHitTime X (selfPowSeq_ht n) ω := by
      rw [hsum (selfPowSeq_ht (n - 1)) ha, hsum (selfPowSeq_ht n) (ha.trans hab)]
      exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hab)) 1
    have hadd_T : (reflectedHitTime X (selfPowSeq_ht n) ω : ℝ) =
        (reflectedHitTime X (selfPowSeq_ht (n - 1)) ω : ℝ) +
          (blockInvRange X selfPowSeq_ht n ω : ℝ) := by
      rw [blockInvRange_def, ← heq_inv (selfPowSeq_ht n), ← heq_inv (selfPowSeq_ht (n - 1))]
      exact_mod_cast (Nat.add_sub_of_le hmono_T).symm
    have hll_pos : 0 < selfPowLL_ht n := selfPowLL_pos_ht hn2
    have hkn_pos : (0 : ℝ) < (selfPowSeq_ht n : ℝ) :=
      Nat.cast_pos.mpr (selfPowSeq_pos_ht (by omega))
    have hscale_pos : 0 < (selfPowSeq_ht n : ℝ) ^ 2 / selfPowLL_ht n :=
      div_pos (sq_pos_of_pos hkn_pos) hll_pos
    have hprev_le :
        (reflectedHitTime X (selfPowSeq_ht (n - 1)) ω : ℝ) ≤ ε * blockTarget_ht A n := by
      have h1 := ((div_lt_iff₀ hscale_pos).mp hprev_lt).le
      simpa only [blockTarget_ht, selfPowSeq_ht, mul_div_assoc, mul_assoc] using h1
    have hB_le : (blockInvRange X selfPowSeq_ht n ω : ℝ) ≤ (1 + ε) * blockTarget_ht A n := hwin.2
    have hT_le : (reflectedHitTime X (selfPowSeq_ht n) ω : ℝ) ≤
        ((1 + 2 * ε) * A * (selfPowSeq_ht n : ℝ) ^ 2) / selfPowLL_ht n := by
      rw [hadd_T]
      have hsum_le : (reflectedHitTime X (selfPowSeq_ht (n - 1)) ω : ℝ) +
          (blockInvRange X selfPowSeq_ht n ω : ℝ) ≤ (1 + 2 * ε) * blockTarget_ht A n := by
        linarith
      simpa only [blockTarget_ht, selfPowSeq_ht, mul_div_assoc, mul_assoc] using hsum_le
    rw [div_le_iff₀ (sq_pos_of_pos hkn_pos)]
    linarith [(le_div_iff₀ hll_pos).mp hT_le]
  refine liminf_le_of_frequently_le' ?_
  rw [frequently_atTop] at hfreq_n ⊢
  intro K
  obtain ⟨n, hnK, hn2, hbound⟩ := hfreq_n (max 2 K)
  exact ⟨selfPowSeq_ht n, ((le_max_right 2 K).trans hnK).trans (selfPowSeq_ge_self_ht (by omega)),
    EReal.coe_le_coe_iff.mpr hbound⟩

private lemma ereal_le_coe_of_forall_pos_hrw {e : EReal} {L : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → e ≤ ((L + δ : ℝ) : EReal)) : e ≤ (L : EReal) := by
  induction e using EReal.rec with
  | bot => exact bot_le
  | coe r =>
    exact EReal.coe_le_coe_iff.mpr
      (le_of_forall_pos_le_add fun δ hδ ↦ EReal.coe_le_coe_iff.mp (h δ hδ))
  | top => exact absurd (h 1 one_pos) (not_le_of_gt (EReal.coe_lt_top _))

private lemma ae_liminf_ereal_reflectedHitTime_le_of_gt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) {A : ℝ} (hA : c ^ 2 / 2 < A) :
    ∀ᵐ ω ∂P, Filter.liminf
      (fun k : ℕ ↦
        (((reflectedHitTime X k ω : ℝ) * Real.log (Real.log k) / (k : ℝ) ^ 2 : ℝ) : EReal))
      atTop ≤ (A : EReal) := by
  have hc : 0 < c := hX.pos_param
  have hA0 : 0 < A := lt_trans (by positivity) hA
  let ε₀ : ℝ := min (1 / 3) ((2 * A - c ^ 2) / (2 * c ^ 2))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  let εseq : ℕ → ℝ := fun j ↦ ε₀ / ((j + 1 : ℕ) : ℝ)
  have hε_pos : ∀ j : ℕ, 0 < εseq j := fun j ↦ div_pos hε₀_pos (by positivity)
  have hε_le : ∀ j : ℕ, εseq j ≤ ε₀ := fun j ↦
    div_le_self hε₀_pos.le (by exact_mod_cast Nat.succ_pos j)
  have hε_lt_half : ∀ j : ℕ, εseq j < 1 / 2 := fun j ↦
    (hε_le j).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  have hα_lt : ∀ j : ℕ, (1 + εseq j) * c ^ 2 / (2 * A) < 1 := fun j ↦ by
    rw [div_lt_one (by positivity)]
    have h1 : εseq j ≤ (2 * A - c ^ 2) / (2 * c ^ 2) := (hε_le j).trans (min_le_right _ _)
    have h2 : εseq j * c ^ 2 ≤ (2 * A - c ^ 2) / 2 := by
      have hm := mul_le_mul_of_nonneg_right h1 (sq_nonneg c)
      rwa [show (2 * A - c ^ 2) / (2 * c ^ 2) * c ^ 2 = (2 * A - c ^ 2) / 2 by
        field_simp [(sq_pos_of_pos hc).ne']] at hm
    linarith
  have hlim : Tendsto (fun j : ℕ ↦ (1 + 2 * εseq j) * A) atTop (𝓝 A) := by
    have h0 : Tendsto εseq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h1 : Tendsto (fun j : ℕ ↦ 1 + 2 * εseq j) atTop (𝓝 (1 + 2 * 0)) :=
      tendsto_const_nhds.add (h0.const_mul 2)
    simpa using h1.mul_const A
  filter_upwards [ae_all_iff.mpr fun j ↦ ae_liminf_ereal_reflectedHitTime_le_of_params
    hX hA (hε_pos j) (hε_lt_half j) (hα_lt j)] with ω hω
  refine ereal_le_coe_of_forall_pos_hrw fun δ hδ ↦ ?_
  obtain ⟨j, hj⟩ := ((tendsto_order.mp hlim).2 (A + δ) (by linarith)).exists
  exact (hω j).trans (EReal.coe_le_coe_iff.mpr hj.le)

/-- Almost-sure upper `liminf` bound in `EReal` for `reflectedHitTime X k`:
`liminf_{k → ∞} T_k^+ log log k / k^2 ≤ c^2 / 2` almost surely for all `c > 0`. -/
theorem IsReflectedOnceReinforcedWalk.liminf_ereal_reflectedHitTime_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, Filter.liminf
      (fun k : ℕ ↦
        (((reflectedHitTime X k ω : ℝ) * Real.log (Real.log k) / (k : ℝ) ^ 2 : ℝ) : EReal))
      atTop ≤ ((c ^ 2 / 2 : ℝ) : EReal) := by
  let Aseq : ℕ → ℝ := fun j ↦ c ^ 2 / 2 + 1 / ((j + 1 : ℕ) : ℝ)
  have hA_gt : ∀ j : ℕ, c ^ 2 / 2 < Aseq j := fun j ↦ by
    dsimp only [Aseq]; linarith [show (0 : ℝ) < 1 / ((j + 1 : ℕ) : ℝ) by positivity]
  have hA_lim : Tendsto Aseq atTop (𝓝 (c ^ 2 / 2)) := by
    have h0 : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [Aseq] using tendsto_const_nhds.add h0
  filter_upwards [ae_all_iff.mpr fun j ↦ ae_liminf_ereal_reflectedHitTime_le_of_gt hX (hA_gt j)]
    with ω hω
  refine ereal_le_coe_of_forall_pos_hrw fun δ hδ ↦ ?_
  obtain ⟨j, hj⟩ := ((tendsto_order.mp hA_lim).2 (c ^ 2 / 2 + δ) (by linarith)).exists
  exact (hω j).trans (EReal.coe_le_coe_iff.mpr hj.le)

private lemma ereal_liminf_le_coe_iff_hrw {u : ℕ → ℝ} (hu : ∀ᶠ k in atTop, 0 ≤ u k) {b : ℝ} :
    Filter.liminf (fun k ↦ (u k : EReal)) atTop ≤ (b : EReal) ↔
      IsCoboundedUnder (· ≥ ·) atTop u ∧ Filter.liminf u atTop ≤ b := by
  have hbdd : IsBoundedUnder (· ≥ ·) atTop u := ⟨0, hu⟩
  refine ⟨fun hE ↦ ?_, fun ⟨hcob, hreal⟩ ↦ ?_⟩
  · have hlt := lt_of_le_of_lt hE (EReal.coe_lt_coe_iff.mpr (lt_add_one b))
    have hfreq := (frequently_lt_of_liminf_lt (hu := isCobounded_ge_of_top) hlt).mono
      fun _ hk ↦ (EReal.coe_lt_coe_iff.mp hk).le
    have hcob : IsCoboundedUnder (· ≥ ·) atTop u :=
      ⟨b + 1, fun a ha ↦
        let ⟨_, hak, hkb⟩ := ((eventually_map.mp ha).and_frequently hfreq).exists
        hak.trans hkb⟩
    rw [ereal_liminf_eq_coe_of_bounded hbdd hcob, EReal.coe_le_coe_iff] at hE
    exact ⟨hcob, hE⟩
  · rw [ereal_liminf_eq_coe_of_bounded hbdd hcob, EReal.coe_le_coe_iff]
    exact hreal

/-- Almost-sure upper `liminf` bound in `ℝ` for `reflectedHitTime X k`:
`T_k^+ log log k / k^2` is almost surely cobounded below along `atTop`, with real `liminf` at
most `c^2 / 2`. -/
theorem IsReflectedOnceReinforcedWalk.liminf_reflectedHitTime_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P,
      IsCoboundedUnder (· ≥ ·) atTop
        (fun k : ℕ ↦ (reflectedHitTime X k ω : ℝ) * Real.log (Real.log k) / (k : ℝ) ^ 2) ∧
      Filter.liminf
        (fun k : ℕ ↦ (reflectedHitTime X k ω : ℝ) * Real.log (Real.log k) / (k : ℝ) ^ 2)
        atTop ≤ c ^ 2 / 2 := by
  filter_upwards [hX.liminf_ereal_reflectedHitTime_le] with ω hω
  refine (ereal_liminf_le_coe_iff_hrw ?_).mp hω
  exact (eventually_ge_atTop 3).mono fun k hk3 ↦ div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (ll_pos_of_ge_three_hrw (by exact_mod_cast hk3)).le)
    (sq_nonneg _)

end HalfLineHitTimeUpperLiminf

/-! ### 3. Remark 1.2: half-line Hartman–Wintner LIL for all `c > 0` -/

section HalfLineHartmanWintnerRangeLIL

/-- Exact almost-sure lower envelope for `reflectedHitTime X k` in `EReal`:
`liminf_{k → ∞} T_k^+ log log k / k^2 = c^2 / 2` almost surely for all `c > 0`. -/
theorem IsReflectedOnceReinforcedWalk.liminf_ereal_reflectedHitTime_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, Filter.liminf
      (fun k : ℕ ↦
        (((reflectedHitTime X k ω : ℝ) * Real.log (Real.log k) / (k : ℝ) ^ 2 : ℝ) : EReal))
      atTop = ((c ^ 2 / 2 : ℝ) : EReal) := by
  filter_upwards [hX.liminf_ereal_reflectedHitTime_le, hX.le_liminf_ereal_reflectedHitTime]
    with _ hle hge
  exact le_antisymm hle hge

/-- Exact almost-sure lower envelope for `reflectedHitTime X k` in `ℝ`:
`liminf_{k → ∞} T_k^+ log log k / k^2 = c^2 / 2` almost surely for all `c > 0`. -/
theorem IsReflectedOnceReinforcedWalk.liminf_reflectedHitTime_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, Filter.liminf
      (fun k : ℕ ↦ (reflectedHitTime X k ω : ℝ) * Real.log (Real.log k) / (k : ℝ) ^ 2)
      atTop = c ^ 2 / 2 := by
  have hcob := hX.liminf_reflectedHitTime_le.mono fun _ h ↦ h.1
  filter_upwards [hX.liminf_reflectedHitTime_le,
    hX.le_liminf_reflectedHitTime_of_isCoboundedUnder hcob] with _ hle hge
  exact le_antisymm hle.2 hge

private lemma ae_liminf_ereal_invRange_eq_halfLine_hw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, Filter.liminf
      (fun k : ℕ ↦
        (((invRange X k ω : ℝ) * Real.log (Real.log k) / (k : ℝ) ^ 2 : ℝ) : EReal))
      atTop = ((c ^ 2 / 2 : ℝ) : EReal) := by
  filter_upwards [hX.liminf_ereal_reflectedHitTime_eq, hX.ae_reflectedHitTime_eq_invRange]
    with ω hlim heq
  simpa only [← heq] using hlim

private lemma half_sq_rpow_neg_half_hrw {c : ℝ} (hc : 0 < c) :
    (c ^ 2 / 2) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 / c := by
  have hnn : 0 ≤ c ^ 2 / 2 := by positivity
  rw [Real.rpow_neg hnn, ← Real.inv_rpow hnn, inv_div, ← Real.sqrt_eq_rpow,
    Real.sqrt_div two_pos.le, Real.sqrt_sq hc.le]

private lemma limsup_const_mul_of_bounded_hrw {α : ℝ} (hα : 0 < α) {u : ℕ → ℝ}
    (hbdd : IsBoundedUnder (· ≤ ·) atTop u) (hcob : IsCoboundedUnder (· ≤ ·) atTop u) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ α * u n) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ α * u n) ∧
      Filter.limsup (fun n ↦ α * u n) atTop = α * Filter.limsup u atTop := by
  rcases hbdd, hcob with ⟨⟨B, hB⟩, ⟨b, hb⟩⟩
  refine ⟨⟨α * B, eventually_map.mpr ((eventually_map.mp hB).mono fun _ hn ↦
      mul_le_mul_of_nonneg_left hn hα.le)⟩, ⟨α * b, fun a ha ↦ ?_⟩, ?_⟩
  · exact (le_div_iff₀' hα).mp (hb (a / α) (eventually_map.mpr
      ((eventually_map.mp ha).mono fun _ ↦ (le_div_iff₀' hα).mpr)))
  · exact (Monotone.map_limsSup_of_continuousAt (F := atTop.map u) (f := fun x : ℝ ↦ α * x)
      (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hα.le) (continuous_const_mul α).continuousAt
      ⟨B, hB⟩ ⟨b, hb⟩).symm

/-- Half-line Hartman–Wintner law in `ℝ` for the running maximum `M_n`, bundled with explicit
boundedness above and coboundedness above of `c * M_n / √(2 n log log n)` along `atTop`. -/
theorem IsReflectedOnceReinforcedWalk.halfLine_hartman_wintner_lil_runningMax_bounded
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P,
      IsBoundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦
          c * (runningMax X n ω : ℝ) / Real.sqrt (2 * (n : ℝ) * Real.log (Real.log n))) ∧
      IsCoboundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦
          c * (runningMax X n ω : ℝ) / Real.sqrt (2 * (n : ℝ) * Real.log (Real.log n))) ∧
      Filter.limsup
        (fun n : ℕ ↦ c * (runningMax X n ω : ℝ) / Real.sqrt (2 * (n : ℝ) * Real.log (Real.log n)))
        atTop = 1 := by
  have hc : 0 < c := hX.pos_param
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  filter_upwards [limsup_rangeWalk_bounded_of_liminf_ereal_invRange_of_ae
    hX.ae_isNearestNeighborPath (by positivity) (ae_liminf_ereal_invRange_eq_halfLine_hw hX),
    hX.ae_rangeWalk_eq_runningMax] with ω ⟨hbdd, hcob, hlim⟩ heq
  rw [half_sq_rpow_neg_half_hrw hc] at hlim
  have hfun_rng : (fun n : ℕ ↦
      c * (rangeWalk X n ω : ℝ) / Real.sqrt (2 * (n : ℝ) * Real.log (Real.log n))) =
      fun n : ℕ ↦ (c / Real.sqrt 2) *
        ((rangeWalk X n ω : ℝ) / Real.sqrt ((n : ℝ) * Real.log (Real.log n))) := by
    ext n; rw [mul_assoc 2, Real.sqrt_mul two_pos.le]; ring
  have hfun_eq : (fun n : ℕ ↦
      c * (runningMax X n ω : ℝ) / Real.sqrt (2 * (n : ℝ) * Real.log (Real.log n))) =
      fun n : ℕ ↦ c * (rangeWalk X n ω : ℝ) /
        Real.sqrt (2 * (n : ℝ) * Real.log (Real.log n)) := by
    ext n; rw [← heq n, Int.cast_natCast]
  rcases limsup_const_mul_of_bounded_hrw (div_pos hc hs2) hbdd hcob with ⟨hbdd', hcob', hmul⟩
  rw [hfun_eq, hfun_rng]
  refine ⟨hbdd', hcob', ?_⟩
  rw [hmul, hlim]; field_simp [hc.ne', hs2.ne']

/-- Remark 1.2 half-line Hartman–Wintner LIL for the running maximum `M_n`: for every `c > 0`,
almost surely `limsup_{n → ∞} c * M_n / √(2 n log log n) = 1`. -/
theorem IsReflectedOnceReinforcedWalk.halfLine_hartman_wintner_lil_runningMax
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, Filter.limsup
      (fun n : ℕ ↦ c * (runningMax X n ω : ℝ) / Real.sqrt (2 * (n : ℝ) * Real.log (Real.log n)))
      atTop = 1 :=
  hX.halfLine_hartman_wintner_lil_runningMax_bounded.mono fun _ h ↦ h.2.2

/-- Remark 1.2 half-line Hartman–Wintner LIL for the range `R_n`: for every `c > 0`, almost surely
`limsup_{n → ∞} c * R_n / √(2 n log log n) = 1`. -/
theorem IsReflectedOnceReinforcedWalk.halfLine_hartman_wintner_lil_range
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, Filter.limsup
      (fun n : ℕ ↦ c * (rangeWalk X n ω : ℝ) / Real.sqrt (2 * (n : ℝ) * Real.log (Real.log n)))
      atTop = 1 := by
  filter_upwards [hX.halfLine_hartman_wintner_lil_runningMax, hX.ae_rangeWalk_eq_runningMax]
    with ω hω heq
  simpa only [← heq, Int.cast_natCast] using hω

/-- Half-line Hartman–Wintner LIL in `EReal` for `runningMax X n` for every `c > 0`. -/
theorem IsReflectedOnceReinforcedWalk.halfLine_hartman_wintner_lil_runningMax_ereal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, Filter.limsup
      (fun n : ℕ ↦
        ((c * (runningMax X n ω : ℝ) / Real.sqrt (2 * (n : ℝ) * Real.log (Real.log n)) : ℝ) :
          EReal))
      atTop = (1 : EReal) := by
  have hc : 0 < c := hX.pos_param
  filter_upwards [hX.halfLine_hartman_wintner_lil_runningMax_bounded, hX.ae_nonneg]
    with ω ⟨hbdd, _, hlim⟩ hnn
  refine (ereal_limsup_eq_coe_iff (Eventually.of_forall fun n ↦ ?_)).mpr ⟨hbdd, hlim⟩
  have hM_nn : (0 : ℝ) ≤ (runningMax X n ω : ℝ) := by
    rw [runningMax_def]; exact_mod_cast (hnn 0).trans (le_pathMax (Nat.zero_le n))
  exact div_nonneg (mul_nonneg hc.le hM_nn) (Real.sqrt_nonneg _)

/-- Almost-sure upper envelope `limsup_{n → ∞} M_n / √(n log log n) = √2 / c` for a reflected
once-reinforced random walk on `ℤ₊` with `c > 0`. -/
theorem IsReflectedOnceReinforcedWalk.halfLine_limsup_runningMax_div_sqrt_mul
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, Filter.limsup
      (fun n : ℕ ↦ (runningMax X n ω : ℝ) / Real.sqrt ((n : ℝ) * Real.log (Real.log n)))
      atTop = Real.sqrt 2 / c := by
  have hc : 0 < c := hX.pos_param
  filter_upwards [limsup_rangeWalk_of_liminf_invRange_of_ae hX.ae_isNearestNeighborPath
    (by positivity) ((ae_liminf_ereal_invRange_eq_halfLine_hw hX).mono fun _ h ↦
      ((ereal_liminf_eq_coe_iff ((eventually_ge_atTop 3).mono fun k hk3 ↦ div_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (ll_pos_of_ge_three_hrw (by exact_mod_cast hk3)).le)
        (sq_nonneg _))).mp h).2), hX.ae_rangeWalk_eq_runningMax] with ω hω heq
  rw [half_sq_rpow_neg_half_hrw hc] at hω
  simpa only [← heq, Int.cast_natCast] using hω

/-- Unscaled half-line Hartman–Wintner LIL `limsup_{n → ∞} M_n / √(2 n log log n) = 1 / c`
for every `c > 0`. -/
theorem IsReflectedOnceReinforcedWalk.halfLine_limsup_runningMax_div_sqrt_two_mul
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, Filter.limsup
      (fun n : ℕ ↦ (runningMax X n ω : ℝ) / Real.sqrt (2 * (n : ℝ) * Real.log (Real.log n)))
      atTop = 1 / c := by
  have hc : 0 < c := hX.pos_param
  filter_upwards [hX.halfLine_hartman_wintner_lil_runningMax_bounded] with ω ⟨hbdd, hcob, hlim⟩
  have hfun : (fun n : ℕ ↦
      (runningMax X n ω : ℝ) / Real.sqrt (2 * (n : ℝ) * Real.log (Real.log n))) =
      fun n : ℕ ↦ c⁻¹ *
        (c * (runningMax X n ω : ℝ) / Real.sqrt (2 * (n : ℝ) * Real.log (Real.log n))) := by
    ext n; field_simp [hc.ne']
  rw [hfun, (limsup_const_mul_of_bounded_hrw (inv_pos.mpr hc) hbdd hcob).2.2, hlim,
    mul_one, one_div]

/-- When `c = 1`, the reflected upward step probability `reflectedORRWUpProb 1 x` equals `1` at `0`
and `1 / 2` at all positive states, reducing to the reflected simple symmetric random walk on
`ℤ₊`. -/
@[simp]
theorem reflectedORRWUpProb_one {n : ℕ} (x : Fin (n + 1) → ℤ) :
    reflectedORRWUpProb 1 x = if x (Fin.last n) ≤ 0 then 1 else 1 / 2 := by
  rw [reflectedORRWUpProb_def]; dsimp only
  split_ifs with h0 hM <;> norm_num

/-- Reflected simple symmetric random walk specialization (`c = 1`): for any walk satisfying
`IsReflectedOnceReinforcedWalk P 1 X`, almost surely both
`liminf_{n → ∞} M_n / √(n / log log n) = π / √8` and
`limsup_{n → ∞} M_n / √(2 n log log n) = 1`. -/
theorem IsReflectedOnceReinforcedWalk.halfLine_ssrw_runningMax_lils
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P 1 X) :
    ∀ᵐ ω ∂P,
      Filter.liminf
        (fun n : ℕ ↦ (runningMax X n ω : ℝ) / Real.sqrt ((n : ℝ) / Real.log (Real.log n)))
        atTop = Real.pi / Real.sqrt 8 ∧
      Filter.limsup
        (fun n : ℕ ↦ (runningMax X n ω : ℝ) / Real.sqrt (2 * (n : ℝ) * Real.log (Real.log n)))
        atTop = 1 := by
  filter_upwards [hX.halfLine_chung_lil_runningMax, hX.halfLine_hartman_wintner_lil_runningMax]
    with _ hchung hhw
  simp only [one_mul] at hhw; exact ⟨hchung, hhw⟩

/-- Canonical product-space specialization of the half-line Hartman–Wintner LIL (Remark 1.2) on
`(canonicalORRWMeasure c, canonicalReflectedORRWWalk)` for every `c > 0`. -/
theorem halfLine_hartman_wintner_lil_canonical {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂canonicalORRWMeasure c, Filter.limsup
      (fun n : ℕ ↦
        c * (runningMax canonicalReflectedORRWWalk n ω : ℝ) /
          Real.sqrt (2 * (n : ℝ) * Real.log (Real.log n)))
      atTop = 1 :=
  (isReflectedOnceReinforcedWalk_canonical hc).halfLine_hartman_wintner_lil_runningMax

/-- Joint canonical realization of Remarks 1.1 and 1.2 on
`(canonicalORRWMeasure c, canonicalReflectedORRWWalk)` for every `c > 0`: the reflected
once-reinforced random walk simultaneously satisfies both the Chung-type law (`π / √8`) and the
Hartman–Wintner law (`1`) almost surely. -/
theorem canonical_reflected_orrw_lils {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂canonicalORRWMeasure c,
      Filter.liminf
        (fun n : ℕ ↦
          (runningMax canonicalReflectedORRWWalk n ω : ℝ) /
            Real.sqrt ((n : ℝ) / Real.log (Real.log n)))
        atTop = Real.pi / Real.sqrt 8 ∧
      Filter.limsup
        (fun n : ℕ ↦
          c * (runningMax canonicalReflectedORRWWalk n ω : ℝ) /
            Real.sqrt (2 * (n : ℝ) * Real.log (Real.log n)))
        atTop = 1 := by
  have hX := isReflectedOnceReinforcedWalk_canonical hc
  filter_upwards [hX.halfLine_chung_lil_runningMax, hX.halfLine_hartman_wintner_lil_runningMax]
    with _ hchung hhw
  exact ⟨hchung, hhw⟩

end HalfLineHartmanWintnerRangeLIL

end Papers.arxiv_2610_36790
