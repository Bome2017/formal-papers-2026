module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamer Oraby, András Telcs, "Random walk in
   a non-homogeneous random environment on some random trees and the non-negative integers",
   arXiv:2609.30648, https://arxiv.org/abs/2609.30648. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30648.HalfLineVariance
public import TauCeti.Probability.Process.MarkovChain
public import Mathlib.Probability.Process.HittingTime

import PaperLib.Probability.CoveringHittingTimes.MeanHitting
import PaperLib.Probability.CoveringHittingTimes.TailBounds
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

/-!
# Half-Line Hitting Times, Crossing Increments, Moments, and Reflected-Block Comparison

First hitting times $T_n$, crossing increments $\tau_{k+1}$, and crossing blocks on `ℕ` for Oraby
and Telcs (`arXiv:2609.30648v1`), proved under standard Lean axioms: step support, geometric
tails, $L^2$ moments, strong Markov independence/shift laws, Lemma 9 (Eq. (3.4), parts
(a)–(b)), and the reflected-block comparison DP.

## Main declarations

* `halfLineHitting`, `crossingTime`, `crossingBlock`, `reflHitProb`;
  `ae_step_le_one_halfLineKernel`, `ae_step_abs_one_halfLineKernel`,
  `ae_eval_zero_one_halfLineKernel`, `markovChainLaw_halfLineHitting_ge_mul_le`,
  `ae_halfLineHitting_ne_top_of_le`, `ae_halfLineHitting_ne_top`,
  `memLp_halfLineHitting_toNat_two_of_le`, `memLp_halfLineHitting_toNat_two`,
  `memLp_crossingTime_two`, `ae_halfLineHitting_eq_sum_crossingTime`, `hasLaw_crossingTime`,
  `iIndepFun_crossingTime_nat`, `iIndepFun_crossingTime`, `ae_crossingBlock_eq_sum_crossingTime`,
  `iIndepFun_crossingBlock_nat`, `iIndepFun_crossingBlock`, `hasLaw_crossingBlock`,
  `integral_crossingTime_eq_meanCross`, `integral_halfLineHitting_eq_sum_meanCross`,
  `variance_crossingTime_eq_varCross`, `variance_halfLineHitting_eq_sum_varCross`,
  `markovChainLaw_halfLineHitting_block_lt_le_reflHitProb`, `exists_reflBlock_trunc_mean_ge`.

## Source correspondence

Corresponds to `main__1_.tex` (`arXiv:2609.30648v1`),
Section 1 (L129) and Section 3 (Lemma 9 / Eq. (3.4), L333–350, L403).
-/

public section

namespace Papers.arxiv_2609_30648

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

private noncomputable abbrev ker := halfLineKernel
private noncomputable abbrev sr := halfLineStepRatio
private noncomputable abbrev hlLaw (u : ℕ → ℝ≥0) (x) := markovChainLaw (Measure.dirac x) (ker u)
private lemma hlZero (u : ℕ → ℝ≥0) (x : ℕ) : ∀ᵐ ω ∂(hlLaw u x), ω 0 = x :=
  markovChainLaw_dirac_ae_apply_zero (ker u) x

/-! ### 1. Hitting times, crossing increments, and discrete path geometry -/
section Definitions
/-- First hitting time `T_n` of `{n}` by a coordinate path `ω : ℕ → ℕ`. -/
noncomputable def halfLineHitting (n : ℕ) (ω : ℕ → ℕ) : WithTop ℕ :=
  hittingAfter (fun k x ↦ x k) {n} 0 ω
theorem halfLineHitting_def (n : ℕ) :
    halfLineHitting n = hittingAfter (fun k (x : ℕ → ℕ) ↦ x k) {n} 0 := by rfl
@[simp, grind =] theorem halfLineHitting_apply (n : ℕ) (ω : ℕ → ℕ) :
    halfLineHitting n ω = hittingAfter (fun k x ↦ x k) {n} 0 ω := by rfl
theorem isStoppingTime_halfLineHitting (n : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ℕ)) (halfLineHitting n) :=
  Filtration.adapted_piLE.isStoppingTime_hittingAfter (measurableSet_singleton n)
@[fun_prop] theorem measurable_halfLineHitting (n : ℕ) : Measurable (halfLineHitting n) :=
  (isStoppingTime_halfLineHitting n).measurable'
private noncomputable abbrev hitT := halfLineHitting
private lemma hitT_apply (n ω) : hitT n ω = hittingAfter (fun k x ↦ x k) {n} 0 ω := rfl
private lemma mHit (n : ℕ) : Measurable (hitT n) := measurable_halfLineHitting n
private lemma mNatSub {m : MeasurableSpace (ℕ → ℕ)} {f g : (ℕ → ℕ) → ℕ}
    (hf : Measurable[m] f) (hg : Measurable[m] g) : Measurable[m] fun ω ↦ f ω - g ω :=
  (measurable_of_countable fun p : ℕ × ℕ ↦ p.1 - p.2).comp (hf.prodMk hg)
/-- Crossing increment `τ_{k+1} = T_{k+1} - T_k` on `ℕ → ℕ` (taking `WithTop.untopD 0`). -/
noncomputable def crossingTime (k : ℕ) (ω : ℕ → ℕ) : ℕ :=
  (halfLineHitting (k + 1) ω).untopD 0 - (halfLineHitting k ω).untopD 0
theorem crossingTime_def (k : ℕ) : crossingTime k = fun ω ↦
    (halfLineHitting (k + 1) ω).untopD 0 - (halfLineHitting k ω).untopD 0 := by rfl
@[simp, grind =] theorem crossingTime_apply (k : ℕ) (ω : ℕ → ℕ) : crossingTime k ω =
    (halfLineHitting (k + 1) ω).untopD 0 - (halfLineHitting k ω).untopD 0 := by rfl
@[fun_prop] theorem measurable_crossingTime (k : ℕ) : Measurable (crossingTime k) :=
  mNatSub ((mHit (k + 1)).untopD 0) ((mHit k).untopD 0)
/-- `L`-step crossing block `T_{(m+1)L} - T_{mL}` on `ℕ → ℕ`. -/
noncomputable def crossingBlock (m L : ℕ) (ω : ℕ → ℕ) : ℕ :=
  (halfLineHitting ((m + 1) * L) ω).untopD 0 - (halfLineHitting (m * L) ω).untopD 0
theorem crossingBlock_def (m L : ℕ) : crossingBlock m L = fun ω ↦
    (halfLineHitting ((m + 1) * L) ω).untopD 0 - (halfLineHitting (m * L) ω).untopD 0 := by rfl
@[simp, grind =] theorem crossingBlock_apply (m L : ℕ) (ω : ℕ → ℕ) : crossingBlock m L ω =
    (halfLineHitting ((m + 1) * L) ω).untopD 0 - (halfLineHitting (m * L) ω).untopD 0 := by rfl
@[fun_prop] theorem measurable_crossingBlock (m L : ℕ) : Measurable (crossingBlock m L) :=
  mNatSub ((mHit ((m + 1) * L)).untopD 0) ((mHit (m * L)).untopD 0)
end Definitions

private noncomputable abbrev hitNat (n : ℕ) (ω : ℕ → ℕ) : ℕ := (hitT n ω).untopD 0
private noncomputable abbrev hitReal (n : ℕ) (ω : ℕ → ℕ) : ℝ := (hitNat n ω : ℝ)
private noncomputable abbrev hitShift (k : ℕ) := stoppedValue (fun n ↦ (shift ℕ)^[n]) (hitT k)
private lemma stHit (n : ℕ) : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ℕ)) (hitT n) :=
  isStoppingTime_halfLineHitting n
private lemma mCastR : Measurable (fun n : ℕ ↦ (n : ℝ)) := measurable_of_countable _
private lemma mHitNat (n : ℕ) : Measurable (hitNat n) := (mHit n).untopD 0
private lemma mHitReal (n : ℕ) : Measurable (hitReal n) := mCastR.comp (mHitNat n)
private lemma mHitShift (k : ℕ) : Measurable (hitShift k) :=
  measurable_stoppedValue_of_countable measurable_shift_iterate (mHit k)
private lemma mSetHitGe (b t : ℕ) : MeasurableSet {ω | (t : WithTop ℕ) ≤ hitT b ω} :=
  Filtration.le _ t _ ((stHit b).measurableSet_ge_of_countable _)
private lemma mSetHitLt (b t : ℕ) : MeasurableSet {ω | hitT b ω < (t : WithTop ℕ)} :=
  Filtration.le _ t _ ((stHit b).measurableSet_lt_of_countable _)

section PathGeometry
private lemma coe_untopD {t : WithTop ℕ} (ht : t ≠ ⊤) : ((t.untopD 0 : ℕ) : WithTop ℕ) = t := by
  cases t <;> first | contradiction | rfl
private lemma untopD_add {a b : WithTop ℕ} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : (a + b).untopD 0 =
    a.untopD 0 + b.untopD 0 := by cases a <;> cases b <;> first | contradiction | rfl
private lemma untopD_le {a b : WithTop ℕ} (hab : a ≤ b) (hb : b ≠ ⊤) : a.untopD 0 ≤ b.untopD 0 :=
  (WithTop.untopD_le_iff (ne_top_of_le_ne_top hb hab)).mpr (hab.trans_eq (coe_untopD hb).symm)
private def IsLazyStepPath (ω : ℕ → ℕ) : Prop :=
  ∀ t, ω (t + 1) = ω t + 1 ∨ ω t = ω (t + 1) + 1 ∨ ω (t + 1) = ω t
private lemma discrete_ivt {ω : ℕ → ℕ} (hω : IsLazyStepPath ω) {a t : ℕ} (h0 : ω 0 ≤ a)
    (ht : a ≤ ω t) : ∃ j ≤ t, ω j = a := match t with
  | 0 => ⟨0, le_rfl, le_antisymm h0 ht⟩
  | t + 1 => if h : a ≤ ω t then (discrete_ivt hω h0 h).imp fun _ p ↦ ⟨p.1.trans t.le_succ, p.2⟩
    else by rcases hω t with _ | _ | _ <;> [exact ⟨t + 1, le_rfl, by omega⟩; omega; omega]
private lemma hitT_zero_of_eval {n : ℕ} {ω : ℕ → ℕ} (h0 : ω 0 = n) : hitT n ω = 0 :=
  le_bot_iff.mp (hittingAfter_le_of_mem (Nat.zero_le 0) h0)
private lemma eval_hitNat_eq {b : ℕ} {ω : ℕ → ℕ} (hb : hitT b ω ≠ ⊤) : ω (hitNat b ω) = b := by
  have hm := hittingAfter_mem_set_of_ne_top (u := fun k (x : ℕ → ℕ) ↦ x k) (s := {b}) hb
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hb
  rw [← hitT_apply, ← hk, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] at hm
  simp only [hitNat, ← hk, WithTop.untopD_coe]; exact Set.mem_singleton_iff.mp hm
private lemma hitT_le_of_le_ne_top {ω : ℕ → ℕ} (hω : IsLazyStepPath ω) {a b : ℕ} (h0 : ω 0 ≤ a)
    (hab : a ≤ b) (hb : hitT b ω ≠ ⊤) : hitT a ω ≤ hitT b ω :=
  let ⟨j, hjt, hj⟩ := discrete_ivt hω h0 (hab.trans_eq (eval_hitNat_eq hb).symm)
  coe_untopD hb ▸ (hittingAfter_le_of_mem j.zero_le hj).trans (WithTop.coe_le_coe.mpr hjt)
private lemma hitT_eq_one_add_shift {b : ℕ} {ω : ℕ → ℕ} (h0 : ω 0 ≠ b) :
    hitT b ω = 1 + hitT b (shift ℕ ω) := (WithTop.eq_of_forall_le_coe_iff fun _ ↦ by
  simp only [hitT_apply, hittingAfter_le_iff]
  exact ⟨fun ⟨j, ⟨_, h⟩, e⟩ ↦ ⟨j, ⟨Nat.pos_of_ne_zero fun z ↦ h0 (z ▸ e), h⟩, e⟩,
    fun ⟨j, ⟨_, h⟩, e⟩ ↦ ⟨j, ⟨j.zero_le, h⟩, e⟩⟩).trans
  (ProbabilityTheory.Kernel.hittingAfter_one_eq_one_add_shift ({b} : Set ℕ) ω)
private lemma hitT_eq_add_shift {ω : ℕ → ℕ} (hω : IsLazyStepPath ω) {a b : ℕ} (h0 : ω 0 ≤ a)
    (hab : a ≤ b) (hb : hitT b ω ≠ ⊤) :
    hitT b ω = hitT a ω + hitT b ((shift ℕ)^[hitNat a ω] ω) := by
  have hle := hitT_le_of_le_ne_top hω h0 hab hb; have ha := ne_top_of_le_ne_top hb hle
  let m := hitNat a ω; let n := hitNat b ω; have hmn : m ≤ n := untopD_le hle hb
  have hs : hitT b ((shift ℕ)^[m] ω) = ((n - m : ℕ) : WithTop ℕ) := le_antisymm
    (hittingAfter_le_of_mem (Nat.zero_le _) <| by
      change ((shift ℕ)^[m] ω) (n - m) = b; rw [shift_iterate_apply, Nat.sub_add_cancel hmn]
      exact eval_hitNat_eq hb)
    (not_lt.mp fun h ↦ by
      rw [hitT_apply, Nat.cast_withTop, hittingAfter_lt_iff] at h
      obtain ⟨j, ⟨_, hj⟩, hjb⟩ := h; rw [shift_iterate_apply] at hjb
      exact not_le.mpr (show ((j + m : ℕ) : WithTop ℕ) < hitT b ω from by
        rw [← coe_untopD hb]; exact_mod_cast (by dsimp only [m, n, hitNat] at hj ⊢; omega))
        (hittingAfter_le_of_mem (Nat.zero_le _) hjb))
  rw [← coe_untopD hb, hs, ← coe_untopD ha]; exact_mod_cast (Nat.add_sub_cancel' hmn).symm
private lemma nat_telescope {f : ℕ → ℕ} (h0 : f 0 = 0) :
    ∀ n, (∀ k < n, f k ≤ f (k + 1)) → f n = ∑ k ∈ Finset.range n, (f (k + 1) - f k)
  | 0, _ => by simp [h0]
  | n + 1, h => by have := h n n.lt_succ_self; rw [Finset.sum_range_succ,
      ← nat_telescope h0 n fun k hk ↦ h k (by omega)]; omega
end PathGeometry

/-! ### 2. Nearest-neighbor steps, geometric hitting tails, and `L²` moments -/
section TailAndMoments
private lemma ae_pair_notMem (u : ℕ → ℝ≥0) (ν : Measure ℕ) (S : Set (ℕ × ℕ))
    (hS : ∀ a y, (a, y) ∈ S → ker u a {y} = 0) :
    ∀ᵐ ω ∂(markovChainLaw ν (ker u)), ∀ t, (ω t, ω (t + 1)) ∉ S := by
  rw [ae_all_iff]; intro t; let p := fun ω : ℕ → ℕ ↦ (ω t, ω (t + 1))
  have hp : Measurable p := (measurable_pi_apply t).prodMk (measurable_pi_apply _)
  rw [ae_iff, show {ω : ℕ → ℕ | ¬ p ω ∉ S} = p ⁻¹' S by ext; simp, Measure.markovChainLaw_eq_comp,
    Measure.bind_apply (MeasurableSet.of_discrete.preimage hp) (Kernel.aemeasurable _)]
  refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun _ ↦ ?_); dsimp only
  rw [Kernel.markovChainKernel_apply, ← Measure.map_apply hp .of_discrete,
    markovChainLaw_map_pair_succ, Measure.compProd_apply .of_discrete]
  exact lintegral_eq_zero_of_ae_eq_zero (.of_forall fun a ↦ measure_mono_null (fun y hy ↦
    mem_iUnion.mpr ⟨⟨y, hy⟩, rfl⟩ : Prod.mk a ⁻¹' S ⊆ ⋃ y : {y // (a, y) ∈ S}, {y.1})
    (measure_iUnion_null fun ⟨y, hy⟩ ↦ hS a y hy))
/-- Trajectories under `markovChainLaw ν (halfLineKernel u)` take steps of size `≤ 1` a.s. -/
theorem ae_step_le_one_halfLineKernel (u : ℕ → ℝ≥0) (ν : Measure ℕ) :
    ∀ᵐ ω ∂(markovChainLaw ν (halfLineKernel u)),
      ∀ t, ω (t + 1) = ω t + 1 ∨ ω t = ω (t + 1) + 1 ∨ ω (t + 1) = ω t := by
  refine (ae_pair_notMem u ν {p | p.2 ≠ p.1 + 1 ∧ p.1 ≠ p.2 + 1 ∧ p.2 ≠ p.1} fun a y
    ⟨h1, h2, h3⟩ ↦ ?_).mono fun ω h t ↦ by_contra fun hn ↦ h t (by simpa [not_or] using hn)
  rw [halfLineKernel_apply, infConductanceKernel_apply]; split_ifs
  · rw [Measure.sum_smul_dirac_singleton, halfLineConductance_eq_zero_of_abs_ne_one u h1 h2]; simp
  · rw [Measure.dirac_apply' _ .of_discrete, indicator_of_notMem (by simpa [eq_comm] using h3)]
/-- If `∀ j, 0 < u j`, trajectories under `halfLineKernel u` take steps of exact size `1` a.s. -/
theorem ae_step_abs_one_halfLineKernel {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) (ν : Measure ℕ) :
    ∀ᵐ ω ∂(markovChainLaw ν (halfLineKernel u)),
      ∀ t, ω (t + 1) = ω t + 1 ∨ ω t = ω (t + 1) + 1 :=
  (ae_pair_notMem u ν {p | p.2 ≠ p.1 + 1 ∧ p.1 ≠ p.2 + 1} fun _ _ ⟨h1, h2⟩ ↦
    halfLineKernel_apply_singleton_eq_zero hu h1 h2).mono fun ω h t ↦
      by_contra fun hn ↦ h t (by simpa only [mem_ofPred_eq, not_or] using hn)
/-- Started from `0` with `0 < u 0`, the chain satisfies `ω 0 = 0` and `ω 1 = 1` almost surely. -/
theorem ae_eval_zero_one_halfLineKernel {u : ℕ → ℝ≥0} (hu0 : 0 < u 0) :
    ∀ᵐ ω ∂(markovChainLaw (Measure.dirac 0) (halfLineKernel u)), ω 0 = 0 ∧ ω 1 = 1 := by
  refine (hlZero u 0).and ?_; rw [ae_iff]; change hlLaw u 0 ((fun ω : ℕ → ℕ ↦ ω 1) ⁻¹' {1}ᶜ) = 0
  rw [← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton 1).compl,
    Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind (Kernel.measurable _),
    halfLineKernel_zero_of_pos hu0, Measure.dirac_apply' _ .of_discrete]; simp
private lemma hlStep1 (u : ℕ → ℝ≥0) (x : ℕ) : ∀ᵐ ω ∂(hlLaw u x), IsLazyStepPath ω :=
  ae_step_le_one_halfLineKernel u (Measure.dirac x)
private noncomputable def blkProb (u : ℕ → ℝ≥0) (b : ℕ) : ℝ :=
  ∏ j ∈ Finset.range b, (ker u j).real {j + 1}
private lemma block_prod_pos {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) (b : ℕ) :
    0 < blkProb u b ∧ blkProb u b ≤ 1 := ⟨prod_pos fun j _ ↦ match j with
  | 0 => by rw [halfLineKernel_zero_of_pos (hu 0)]; simp
  | k + 1 => by have := halfLineStepRatio_nonneg u (k + 1)
                rw [halfLineKernel_succ_real_right hu k]; positivity,
  prod_le_one₀ (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ measureReal_le_one)⟩
private lemma one_block_tail (u : ℕ → ℝ≥0) {x b : ℕ} (hxb : x ≤ b) :
    hlLaw u x {ω | ((b + 1 : ℕ) : WithTop ℕ) ≤ hitT b ω} ≤ ENNReal.ofReal (1 - blkProb u b) := by
  let w (i : Fin (b - x + 1)) := x + i.1; let f (ω : ℕ → ℕ) (i : Fin (b - x + 1)) := ω i.1
  have hm : Measurable f := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hge : ENNReal.ofReal (blkProb u b) ≤ hlLaw u x (f ⁻¹' {w}) := by
    rw [← Measure.map_apply hm .of_discrete, markovChainLaw_map_prefix_apply_singleton,
      show w 0 = x from rfl, Measure.dirac_apply' _ .of_discrete, indicator_of_mem rfl,
      Pi.one_apply, one_mul, prod_congr rfl (g := fun i : Fin (b - x) ↦ ker u (x + i.1)
        {x + i.1 + 1}) fun i _ ↦ (Nat.add_assoc x i.1 1 ▸ rfl), Fin.prod_univ_eq_prod_range
      (fun k ↦ ker u (x + k) {x + k + 1}), ← prod_Ico_eq_prod_range (fun k ↦ ker u k {k + 1}),
      blkProb, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ measureReal_nonneg]
    simp_rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact prod_le_prod_of_subset_of_le_one (fun _ h ↦ mem_range.mpr (Finset.mem_Ico.mp h).2)
      fun _ _ _ ↦ prob_le_one
  refine (measure_mono (t := (f ⁻¹' {w})ᶜ) fun ω hω hC ↦ ?_).trans ?_
  · have := congr_fun hC (Fin.last (b - x)); dsimp only [f, w, Fin.val_last] at this
    have hle := hω.trans (hittingAfter_le_of_mem (Nat.zero_le _) (by omega : ω (b - x) = b))
    rw [Nat.cast_withTop, WithTop.coe_le_coe] at hle; omega
  · rw [measure_compl ((measurableSet_singleton w).preimage hm) (measure_ne_top _ _),
      measure_univ, blkProb, ENNReal.ofReal_sub _ (prod_nonneg fun _ _ ↦ measureReal_nonneg),
      ENNReal.ofReal_one]; exact tsub_le_tsub_left (by simpa [blkProb] using hge) 1
/-- **Geometric upper-tail bound** for `halfLineHitting b` from any starting state `x ≤ b`. -/
theorem markovChainLaw_halfLineHitting_ge_mul_le {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j)
    {x b : ℕ} (hxb : x ≤ b) (m : ℕ) :
    markovChainLaw (Measure.dirac x) (halfLineKernel u)
        {ω | ((m * (b + 1) : ℕ) : WithTop ℕ) ≤ halfLineHitting b ω} ≤
      ENNReal.ofReal ((1 - ∏ j ∈ Finset.range b, (halfLineKernel u j).real {j + 1}) ^ m) := by
  let p := 1 - blkProb u b; have hp0 : 0 ≤ p := sub_nonneg.mpr (block_prod_pos hu b).2
  change hlLaw u x _ ≤ ENNReal.ofReal (p ^ m); induction m with | zero => simp | succ m ih =>
    let n := m * (b + 1); set Px := hlLaw u x; have hB1 := mSetHitGe b (b + 1)
    let Em : Set (ℕ → ℕ) := {ω | (n : WithTop ℕ) ≤ hitT b ω}
    let B1 : Set (ℕ → ℕ) := {ω | ((b + 1 : ℕ) : WithTop ℕ) ≤ hitT b ω}
    have hEm_pi : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℕ) n] Em := by simpa only
      [Em, halfLineHitting_def, Nat.cast_withTop] using (stHit b).measurableSet_ge_of_countable n
    obtain ⟨C, hC, hCE⟩ := (Filtration.piLE_eq_comap_prefix (α := ℕ) n) ▸ hEm_pi
    refine (measure_mono (t := (shift ℕ)^[n] ⁻¹' B1 ∩ Em) fun ω hω ↦
      ((hittingAfter_coord_ge_add_iff ({b} : Set ℕ) n (b + 1) ω).mp
        (by simpa [n, Nat.succ_mul] using hω)).symm).trans ?_
    rw [← Measure.restrict_apply (hB1.preimage (measurable_shift_iterate n)), ← Measure.map_apply
      (measurable_shift_iterate n) hB1, ← hCE, Measure.markovChainLaw_restrict_map_shift_iterate
      (Measure.dirac x) (ker u) n hC, hCE, Measure.markovChainLaw_eq_comp, Measure.bind_apply
      hB1 (Kernel.aemeasurable _), lintegral_map ((ker u).markovChainKernel.measurable_coe hB1)
      (measurable_pi_apply n)]
    refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal p) ?_).trans ?_
    · rw [ae_restrict_iff' (Filtration.le _ n _ hEm_pi)]
      filter_upwards [hlZero u x, hlStep1 u x] with ω hx0 hs hωm
      rw [Kernel.markovChainKernel_apply]; refine one_block_tail u (not_lt.mp fun hgt ↦ ?_)
      obtain ⟨j, hjn, hjb⟩ := discrete_ivt hs (hx0.le.trans hxb) (by omega : b ≤ ω n)
      have := le_antisymm (WithTop.coe_le_coe.mp (hωm.trans (hittingAfter_le_of_mem j.zero_le
        hjb))) hjn; rw [← this] at hjb; omega
    · rw [setLIntegral_const, mul_comm (ENNReal.ofReal p), pow_succ,
        ENNReal.ofReal_mul (pow_nonneg hp0 m)]; gcongr
/-- Starting at `x ≤ b`, `halfLineHitting b` is almost surely finite if `∀ j, 0 < u j`. -/
theorem ae_halfLineHitting_ne_top_of_le {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j)
    {x b : ℕ} (hxb : x ≤ b) :
    ∀ᵐ ω ∂(markovChainLaw (Measure.dirac x) (halfLineKernel u)), halfLineHitting b ω ≠ ⊤ := by
  obtain ⟨_, _⟩ := block_prod_pos hu b
  have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((1 - blkProb u b) ^ m)) atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith))
  rw [ae_iff]; refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun m ↦
    (measure_mono fun ω hω ↦ ?_).trans (markovChainLaw_halfLineHitting_ge_mul_le hu hxb m)) bot_le
  simp only [mem_ofPred_eq, ne_eq, not_not] at hω ⊢; rw [hω]; exact le_top
/-- Starting at `0`, every hitting time `halfLineHitting b` is almost surely finite. -/
theorem ae_halfLineHitting_ne_top {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) (b : ℕ) :
    ∀ᵐ ω ∂(markovChainLaw (Measure.dirac 0) (halfLineKernel u)), halfLineHitting b ω ≠ ⊤ :=
  ae_halfLineHitting_ne_top_of_le hu b.zero_le
private lemma hlNeTop {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) {x b : ℕ} (hxb : x ≤ b) :
    ∀ᵐ ω ∂(hlLaw u x), hitT b ω ≠ ⊤ := ae_halfLineHitting_ne_top_of_le hu hxb
/-- Starting at any `x ≤ b`, `(halfLineHitting b ·).untopD 0` belongs to `L²`. -/
theorem memLp_halfLineHitting_toNat_two_of_le {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j)
    {x b : ℕ} (hxb : x ≤ b) :
    MemLp (fun ω ↦ (((halfLineHitting b ω).untopD 0 : ℕ) : ℝ)) 2
      (markovChainLaw (Measure.dirac x) (halfLineKernel u)) := by
  have hm := mHitReal b; refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  let p := 1 - blkProb u b; obtain ⟨_, h1⟩ := block_prod_pos hu b; have hp0 := sub_nonneg.mpr h1
  let A (m : ℕ) : Set (ℕ → ℕ) := {ω | ((m * (b + 1) : ℕ) : WithTop ℕ) ≤ hitT b ω}
  let g (m : ℕ) : ℝ := ((m + 1 : ℝ) * ((b : ℝ) + 1)) ^ 2
  let F (m : ℕ) (ω : ℕ → ℕ) := (A m).indicator (fun _ ↦ ENNReal.ofReal (g m)) ω
  have hae : ∀ᵐ ω ∂(hlLaw u x), ‖hitReal b ω ^ 2‖ₑ ≤ ∑' m, F m ω := by
    filter_upwards [hlNeTop hu hxb] with ω hω; let q := hitNat b ω / (b + 1)
    have h : ω ∈ A q := (WithTop.coe_le_coe.mpr (Nat.div_mul_le_self _ _)).trans_eq (coe_untopD hω)
    have hlt := (Nat.lt_div_mul_add b.succ_pos (a := hitNat b ω)).trans_eq
      (Nat.succ_mul q (b + 1)).symm
    rw [Real.eNorm_of_nonneg (sq_nonneg _)]
    exact (ENNReal.ofReal_le_ofReal (by
      dsimp only [hitReal, g]; exact_mod_cast Nat.pow_le_pow_left hlt.le 2)).trans
      ((indicator_of_mem h _).symm.trans_le (le_tsum (f := (F · ω)) q))
  have hsum : Summable fun m : ℕ ↦ g m * p ^ m := by
    have hsp (k : ℕ) := summable_pow_mul_geometric_of_norm_lt_one k
      (by rw [Real.norm_of_nonneg hp0]; linarith)
    rw [show (fun m : ℕ ↦ g m * p ^ m) = fun m : ℕ ↦ ((b : ℝ) + 1) ^ 2 * ((m : ℝ) ^ 2 * p ^ m +
      2 * ((m : ℝ) ^ 1 * p ^ m) + (m : ℝ) ^ 0 * p ^ m) from funext fun m ↦ by dsimp [g]; ring]
    exact (((hsp 2).add ((hsp 1).mul_left 2)).add (hsp 0)).mul_left _
  refine ((lintegral_mono_ae hae).trans ?_).trans_lt (ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr
    (hsum.congr fun m ↦ (Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _)
      (pow_nonneg hp0 m))).symm)).lt_top
  rw [lintegral_tsum fun m ↦ (measurable_const.indicator (mSetHitGe b _)).aemeasurable]
  simp_rw [lintegral_indicator_const (mSetHitGe b _)]
  exact (tsum_le_tsum fun m ↦ mul_le_mul_right (markovChainLaw_halfLineHitting_ge_mul_le hu hxb m)
    _).trans_eq (tsum_congr fun m ↦ by rw [← ENNReal.ofReal_mul (sq_nonneg _)]; rfl)
/-- Starting at `0`, `(halfLineHitting b ·).untopD 0` belongs to `L²`. -/
theorem memLp_halfLineHitting_toNat_two {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) (b : ℕ) :
    MemLp (fun ω ↦ (((halfLineHitting b ω).untopD 0 : ℕ) : ℝ)) 2
      (markovChainLaw (Measure.dirac 0) (halfLineKernel u)) :=
  memLp_halfLineHitting_toNat_two_of_le hu b.zero_le
private lemma hlLp2 {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) {x b : ℕ} (hxb : x ≤ b) :
    MemLp (hitReal b) 2 (hlLaw u x) := memLp_halfLineHitting_toNat_two_of_le hu hxb
/-- Every crossing time `crossingTime k` belongs to `L²` under `P_0`. -/
theorem memLp_crossingTime_two {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) (k : ℕ) :
    MemLp (fun ω ↦ (crossingTime k ω : ℝ)) 2
      (markovChainLaw (Measure.dirac 0) (halfLineKernel u)) :=
  (hlLp2 hu (Nat.zero_le (k + 1))).mono
    (mCastR.comp (measurable_crossingTime k)).aestronglyMeasurable
    (.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast Nat.sub_le _ _)
/-- Almost surely under `P_0`, `(halfLineHitting n ·).untopD 0` telescopes into `crossingTime`. -/
theorem ae_halfLineHitting_eq_sum_crossingTime {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) (n : ℕ) :
    ∀ᵐ ω ∂(markovChainLaw (Measure.dirac 0) (halfLineKernel u)),
      (halfLineHitting n ω).untopD 0 = ∑ k ∈ Finset.range n, crossingTime k ω := by
  filter_upwards [hlZero u 0, hlStep1 u 0, ae_all_iff.mpr (ae_halfLineHitting_ne_top hu)]
    with ω hx0 hs hfin
  refine nat_telescope (f := fun k ↦ hitNat k ω) ?_ n fun k _ ↦ untopD_le (hitT_le_of_le_ne_top hs
    (hx0.le.trans k.zero_le) k.le_succ (hfin (k + 1))) (hfin (k + 1))
  dsimp only [hitNat]; rw [hitT_zero_of_eval hx0, WithTop.untopD_zero]
end TailAndMoments

/-! ### 3. Strong Markov shift laws and mutual independence -/
section StrongMarkovCrossing
private lemma stopped_inter_ne_top (u : ℕ → ℝ≥0) (x : ℕ) {k : ℕ} {A B : Set (ℕ → ℕ)}
    (hA : MeasurableSet[(stHit k).measurableSpace] A) (hBm : MeasurableSet B) :
    hlLaw u x (A ∩ {ω | hitT k ω ≠ ⊤} ∩ hitShift k ⁻¹' B) =
      hlLaw u x (A ∩ {ω | hitT k ω ≠ ⊤}) * hlLaw u k B := by
  have h := congr_arg (· B)
    (Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_eq_smul (Measure.dirac x)
      (ker u) (stHit k) hA fun _ ⟨_, hne⟩ ↦
        (stoppedValue_of_eq (coe_untopD hne).symm).trans (eval_hitNat_eq hne))
  rwa [Measure.map_apply (mHitShift k) hBm, Measure.restrict_apply ((mHitShift k) hBm), smul_apply,
    smul_eq_mul, Set.inter_comm (hitShift k ⁻¹' B)] at h
private lemma stopped_inter {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) {x k : ℕ} (hxk : x ≤ k)
    {A B : Set (ℕ → ℕ)} (hA : MeasurableSet[(stHit k).measurableSpace] A)
    (hBm : MeasurableSet B) : hlLaw u x (A ∩ hitShift k ⁻¹' B) = hlLaw u x A * hlLaw u k B := by
  have hfin : {ω | hitT k ω ≠ ⊤} =ᵐ[hlLaw u x] univ := ae_eq_univ.2 (hlNeTop hu hxk)
  have h := stopped_inter_ne_top u x hA hBm; rwa [measure_congr (inter_ae_eq_left_of_ae_eq_univ
    hfin), measure_congr ((inter_ae_eq_left_of_ae_eq_univ hfin).inter .rfl)] at h
private lemma shift_hitT {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) {x k : ℕ} (hxk : x ≤ k) :
    HasLaw (hitShift k) (hlLaw u k) (hlLaw u x) :=
  ⟨(mHitShift k).aemeasurable, Measure.ext fun B hBm ↦ by
    have h := stopped_inter hu hxk MeasurableSet.univ hBm
    rw [univ_inter, measure_univ, one_mul] at h; rwa [Measure.map_apply (mHitShift k) hBm]⟩
private lemma hlLaw_map_shift (u : ℕ → ℝ≥0) (x : ℕ) :
    (hlLaw u x).map (shift ℕ) = markovChainLaw (ker u x) (ker u) := by
  have h := Measure.markovChainLaw_map_shift_iterate (Measure.dirac x) (ker u) 1
  rwa [Function.iterate_one, pow_one, Measure.dirac_bind (Kernel.measurable _)] at h
private lemma ae_cross_shift {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) {x a b : ℕ} (hxa : x ≤ a)
    (hab : a ≤ b) : ∀ᵐ ω ∂(hlLaw u x), hitNat b ω - hitNat a ω = hitNat b (hitShift a ω) := by
  filter_upwards [hlZero u x, hlStep1 u x, hlNeTop hu hxa, hlNeTop hu (hxa.trans hab)] with
    ω hx0 hs ha hb
  have hsum := hitT_eq_add_shift hs (hx0.le.trans hxa) hab hb
  have hs_ne : hitT b ((shift ℕ)^[hitNat a ω] ω) ≠ ⊤ := fun ht ↦ hb (by rw [hsum, ht, add_top])
  have hθ : hitShift a ω = (shift ℕ)^[hitNat a ω] ω := stoppedValue_of_eq (coe_untopD ha).symm
  dsimp only [hitNat] at hsum ⊢; rw [hθ, hsum, untopD_add ha hs_ne]; omega
private lemma cross_interval {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) {a b : ℕ} (hab : a ≤ b) :
    HasLaw (fun ω ↦ hitNat b ω - hitNat a ω) ((hlLaw u a).map (hitNat b)) (hlLaw u 0) :=
  ((hasLaw_map (mHitNat b).aemeasurable).comp (shift_hitT hu a.zero_le)).congr
    (ae_cross_shift hu a.zero_le hab)
/-- Strong Markov shift law of `crossingTime k` under `P_0`. -/
theorem hasLaw_crossingTime {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) (k : ℕ) :
    HasLaw (crossingTime k)
      ((markovChainLaw (Measure.dirac k) (halfLineKernel u)).map
        (fun ω ↦ (halfLineHitting (k + 1) ω).untopD 0))
      (markovChainLaw (Measure.dirac 0) (halfLineKernel u)) :=
  cross_interval hu (Nat.le_succ k)
/-- Mutual independence of `crossingTime` (`ℕ`-valued) under `P_0`. -/
theorem iIndepFun_crossingTime_nat {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) :
    iIndepFun (fun k ω ↦ crossingTime k ω)
      (markovChainLaw (Measure.dirac 0) (halfLineKernel u)) := by
  set P0 := hlLaw u 0
  suffices h : ∀ N (S : Finset ℕ) (sets : ℕ → Set ℕ), (∀ i ∈ S, i < N) →
      P0 (⋂ i ∈ S, crossingTime i ⁻¹' sets i) = ∏ i ∈ S, P0 (crossingTime i ⁻¹' sets i) from
    iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S sets _ ↦
      h (S.sup id + 1) S sets fun i hi ↦ Nat.lt_succ_of_le (le_sup (f := id) hi)
  intro N; induction N with
  | zero => intro S _ hS; simp [Finset.eq_empty_of_forall_notMem fun i hi ↦
      Nat.not_lt_zero i (hS i hi)]
  | succ k ih =>
    intro S sets hS; by_cases hk : k ∈ S
    · let S' := S.erase k; let τ := hitT k; have hτ := stHit k
      have hS' : ∀ i ∈ S', i < k := fun i hi ↦
        (Nat.le_of_lt_succ (hS i (mem_erase.mp hi).2)).lt_of_ne (mem_erase.mp hi).1
      let H (i : ℕ) (ω : ℕ → ℕ) := min (hitT i ω) (τ ω)
      have hHm (i : ℕ) := ((stHit i).min hτ).measurable.mono
        (IsStoppingTime.measurableSpace_mono _ hτ fun _ ↦ min_le_right _ _) le_rfl
      let A := ⋂ i ∈ S', (fun ω ↦ (H (i + 1) ω).untopD 0 - (H i ω).untopD 0) ⁻¹' sets i
      let B := hitNat (k + 1) ⁻¹' sets k
      have hBm : MeasurableSet B := (mHitNat (k + 1)) .of_discrete
      have hA : MeasurableSet[hτ.measurableSpace] A := measurableSet_biInter _ fun i _ ↦
        (mNatSub ((hHm (i + 1)).untopD 0) ((hHm i).untopD 0)) .of_discrete
      have hae_A : (⋂ i ∈ S', crossingTime i ⁻¹' sets i) =ᵐ[P0] A := by
        filter_upwards [hlZero u 0, hlStep1 u 0, ae_all_iff.mpr (ae_halfLineHitting_ne_top hu)]
          with ω hx0 hs hfin
        simp only [mem_iInter, Set.mem_preimage, A, crossingTime_apply, H, τ]
        exact forall₂_congr fun i hi ↦ by rw [min_eq_left (hitT_le_of_le_ne_top hs
          (hx0.symm ▸ Nat.zero_le _) (hS' i hi) (hfin k)), min_eq_left (hitT_le_of_le_ne_top hs
          (hx0.symm ▸ Nat.zero_le _) (hS' i hi).le (hfin k))]
      have hae_B : crossingTime k ⁻¹' sets k =ᵐ[P0] hitShift k ⁻¹' B :=
        (ae_cross_shift hu k.zero_le k.le_succ).mono fun ω hω ↦ by
          simp only [Set.mem_preimage, B, crossingTime_apply]; rw [← hω]
      rw [(insert_erase hk).symm, prod_insert (notMem_erase k S), ← ih S' sets hS',
        set_biInter_insert, Set.inter_comm, measure_congr (hae_A.inter hae_B), stopped_inter hu
        k.zero_le hA hBm, ← (shift_hitT hu k.zero_le).map_eq, Measure.map_apply (mHitShift k) hBm,
        measure_congr hae_A, measure_congr hae_B, mul_comm]
    · exact ih S sets fun i hi ↦ (Nat.le_of_lt_succ (hS i hi)).lt_of_ne fun h ↦ hk (h ▸ hi)
/-- Mutual independence of `(crossingTime k · : ℝ)` under `P_0`. -/
theorem iIndepFun_crossingTime {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) :
    iIndepFun (fun k ω ↦ (crossingTime k ω : ℝ))
      (markovChainLaw (Measure.dirac 0) (halfLineKernel u)) :=
  (iIndepFun_crossingTime_nat hu).comp (fun _ n ↦ (n : ℝ)) fun _ ↦ mCastR
/-- Almost surely under `P_0`, `crossingBlock m L` equals the sum of `crossingTime k` over
`k ∈ Finset.Ico (m * L) ((m + 1) * L)`. -/
theorem ae_crossingBlock_eq_sum_crossingTime {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) (m L : ℕ) :
    ∀ᵐ ω ∂(markovChainLaw (Measure.dirac 0) (halfLineKernel u)),
      crossingBlock m L ω = ∑ k ∈ Finset.Ico (m * L) ((m + 1) * L), crossingTime k ω := by
  filter_upwards [ae_halfLineHitting_eq_sum_crossingTime hu ((m + 1) * L),
    ae_halfLineHitting_eq_sum_crossingTime hu (m * L)] with ω h1 h0
  have hmL : m * L ≤ (m + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ m)
  rw [crossingBlock_apply, h1, h0, ← sum_range_add_sum_Ico (fun k ↦ crossingTime k ω) hmL]; omega
/-- Mutual independence of `crossingBlock · L` (`ℕ`-valued) under `P_0`. -/
theorem iIndepFun_crossingBlock_nat {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) (L : ℕ) :
    iIndepFun (fun m ω ↦ crossingBlock m L ω)
      (markovChainLaw (Measure.dirac 0) (halfLineKernel u)) := by
  let B (m : ℕ) := Finset.Ico (m * L) ((m + 1) * L); let S (m ω) := ∑ k ∈ B m, crossingTime k ω
  refine (iIndepFun_congr (fun m ↦ ae_crossingBlock_eq_sum_crossingTime hu m L)).mpr ?_
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro T sets hT
  induction T using Finset.induction_on with | empty => simp | @insert m T hm ih =>
    let U := T.biUnion B; have hdisj : Disjoint (B m) U := disjoint_left.mpr fun k hk1 hk2 ↦ by
      rcases mem_biUnion.mp hk2 with ⟨j, hj, hk2⟩; simp only [B, Finset.mem_Ico] at hk1 hk2
      rcases lt_or_gt_of_ne (fun h ↦ hm (h ▸ hj) : m ≠ j) with h | h <;> nlinarith
    let g1 (v : B m → ℕ) := ∑ i, v i; let T2 := {w : T → ℕ | ∀ j : T, w j ∈ sets j.1}
    let g2 (v : U → ℕ) (j : T) := ∑ i : B j.1, v ⟨i.1, mem_biUnion.mpr ⟨j.1, j.2, i.2⟩⟩
    have hmul := (((iIndepFun_crossingTime_nat hu).indepFun_finset (B m) U hdisj
      measurable_crossingTime).comp (measurable_of_countable g1) (measurable_of_countable g2))
      |>.measure_inter_preimage_eq_mul .of_discrete .of_discrete (s := sets m) (t := T2)
    have hpre1 : (g1 ∘ fun ω (i : B m) ↦ crossingTime i.1 ω) ⁻¹' sets m = S m ⁻¹' sets m := by
      ext ω; simp only [Set.mem_preimage, Function.comp_apply, g1, S]
      rw [sum_coe_sort (B m) (fun k ↦ crossingTime k ω)]
    have hpre2 : (g2 ∘ fun ω (i : U) ↦ crossingTime i.1 ω) ⁻¹' T2 = ⋂ j ∈ T, S j ⁻¹' sets j := by
      ext ω; simp only [Set.mem_preimage, Function.comp_apply, T2, g2, S, Subtype.forall,
        mem_iInter]; exact forall₂_congr fun j _ ↦ by
        dsimp only; rw [sum_coe_sort (B j) (fun k ↦ crossingTime k ω)]
    rw [hpre1, hpre2] at hmul; rw [set_biInter_insert, prod_insert hm, hmul,
      ih fun i hi ↦ hT i (mem_insert_of_mem hi)]
/-- Mutual independence of `(crossingBlock m L · : ℝ)` under `P_0`. -/
theorem iIndepFun_crossingBlock {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) (L : ℕ) :
    iIndepFun (fun m ω ↦ (crossingBlock m L ω : ℝ))
      (markovChainLaw (Measure.dirac 0) (halfLineKernel u)) :=
  (iIndepFun_crossingBlock_nat hu L).comp (fun _ n ↦ (n : ℝ)) fun _ ↦ mCastR
/-- Strong Markov shift law of `crossingBlock m L` under `P_0`. -/
theorem hasLaw_crossingBlock {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) (m L : ℕ) :
    HasLaw (crossingBlock m L)
      ((markovChainLaw (Measure.dirac (m * L)) (halfLineKernel u)).map
        (fun ω ↦ (halfLineHitting ((m + 1) * L) ω).untopD 0))
      (markovChainLaw (Measure.dirac 0) (halfLineKernel u)) :=
  cross_interval hu (Nat.mul_le_mul_right L (Nat.le_succ m))
end StrongMarkovCrossing

/-! ### 4. Lemma 9 (Eq. (3.4)): crossing means and variances -/
section Lemma2Moments
private lemma hlKer_succ (u : ℕ → ℝ≥0) {k : ℕ} (hu1 : 0 < u (k + 1)) : let s := sr u (k + 1)
    ker u (k + 1) = ENNReal.ofReal (s / (1 + s)) • Measure.dirac k +
      ENNReal.ofReal (1 / (1 + s)) • Measure.dirac (k + 2) := by
  have h1 := NNReal.coe_pos.mpr hu1; have hpos : 0 < (u k : ℝ) + u (k + 1) := by positivity
  have hvc := infVertexConductance_halfLine_succ u k; dsimp only
  rw [show sr u (k + 1) / (1 + sr u (k + 1)) = (u k : ℝ) / ((u k : ℝ) + u (k + 1)) by
      rw [sr, halfLineStepRatio_succ]; field_simp [h1.ne', hpos.ne']; ring,
    show 1 / (1 + sr u (k + 1)) = (u (k + 1) : ℝ) / ((u k : ℝ) + u (k + 1)) by
      rw [sr, halfLineStepRatio_succ]; field_simp [h1.ne', hpos.ne']; ring]
  refine Measure.ext_of_singleton fun y ↦ ?_; rw [halfLineKernel_apply,
    infConductanceKernel_apply_singleton_of_pos ((isLocallyFiniteConductance_halfLine
    u).finite_support (k + 1)) (hvc ▸ hpos) y, hvc, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.dirac_apply' _ .of_discrete, Measure.dirac_apply' _ .of_discrete]
  rcases eq_or_ne y k with rfl | hy0; · rw [halfLineConductance_step_left]; simp
  rcases eq_or_ne y (k + 2) with rfl | hy2; · rw [halfLineConductance_step_right]; simp
  rw [halfLineConductance_eq_zero_of_abs_ne_one u hy2 (by omega)]; simp [hy0.symm, hy2.symm]
private lemma int_succ_decomp {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) (k : ℕ) {φ : ℝ → ℝ}
    (hφ : Measurable φ) (hk : Integrable (fun ω ↦ φ (1 + hitReal (k + 2) ω)) (hlLaw u k))
    (hk2 : Integrable (fun ω ↦ φ (1 + hitReal (k + 2) ω)) (hlLaw u (k + 2))) :
    (1 + sr u (k + 1)) * ∫ ω, φ (hitReal (k + 2) ω) ∂(hlLaw u (k + 1)) =
      sr u (k + 1) * (∫ ω, φ (1 + hitReal (k + 2) ω) ∂(hlLaw u k)) + φ 1 := by
  set Pk1 := hlLaw u (k + 1); have hs1 := halfLineStepRatio_nonneg u (k + 1)
  have hae1 : (fun ω ↦ φ (hitReal (k + 2) ω)) =ᵐ[Pk1]
      fun ω ↦ φ (1 + hitReal (k + 2) (shift ℕ ω)) := by
    filter_upwards [hlZero u (k + 1), hlNeTop hu (Nat.le_succ (k + 1))] with ω h0 hfin
    have heq := hitT_eq_one_add_shift (by omega : ω 0 ≠ k + 2)
    have hsh' : hitT (k + 2) (shift ℕ ω) ≠ ⊤ := fun ht ↦ hfin (by rw [heq, ht, add_top])
    dsimp only [hitReal, hitNat]; rw [heq, untopD_add (by simp) hsh', WithTop.untopD_one,
      Nat.cast_add, Nat.cast_one]
  have hae2 : (fun ω ↦ φ (1 + hitReal (k + 2) ω)) =ᵐ[hlLaw u (k + 2)] fun _ ↦ φ 1 :=
    (hlZero u (k + 2)).mono fun ω h0 ↦ by
      dsimp only [hitReal, hitNat]; rw [hitT_zero_of_eval h0, WithTop.untopD_zero]; simp
  have hsh : Pk1.map (shift ℕ) = ENNReal.ofReal (sr u (k + 1) / (1 + sr u (k + 1))) • hlLaw u k +
      ENNReal.ofReal (1 / (1 + sr u (k + 1))) • hlLaw u (k + 2) := by
    rw [hlLaw_map_shift, hlKer_succ u (hu (k + 1))]; ext s hs
    rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hs (Kernel.aemeasurable _),
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
      lintegral_dirac, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Kernel.markovChainKernel_apply, Kernel.markovChainKernel_apply]; rfl
  have hs0 : 1 + sr u (k + 1) ≠ 0 := by linarith
  rw [integral_congr_ae hae1]
  have hmap := integral_map (μ := Pk1) (measurable_shift_iterate 1).aemeasurable
    (f := fun ω ↦ φ (1 + hitReal (k + 2) ω))
    (hφ.comp (measurable_const.add (mHitReal (k + 2)))).aestronglyMeasurable
  simp only [Function.iterate_one] at hmap
  rw [← hmap, hsh,
    integral_add_measure (hk.smul_measure ENNReal.ofReal_ne_top)
    (hk2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), integral_congr_ae hae2, integral_const, probReal_univ,
    smul_eq_mul, one_mul]; field_simp
private lemma iv_hitT_succ {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) (k : ℕ) :
    (∫ ω, hitReal (k + 1) ω ∂(hlLaw u k) = meanCross (halfLineStepRatio u) k) ∧
      (variance (hitReal (k + 1)) (hlLaw u k) = varCross (halfLineStepRatio u) k) := by
  induction k with
  | zero =>
    have hae : hitReal 1 =ᵐ[hlLaw u 0] fun _ ↦ 1 := (ae_eval_zero_one_halfLineKernel (hu 0)).mono
      fun ω ⟨_, h1⟩ ↦ by dsimp only [hitReal, hitNat]; rw [hitT_eq_one_add_shift
        (by omega : ω 0 ≠ 1), hitT_zero_of_eval h1, add_zero, WithTop.untopD_one, Nat.cast_one]
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, mul_one, meanCross_zero,
      variance_congr hae, variance_eq_sub (memLp_const 1)]; simp [varCross_zero]
  | succ k ih =>
    set Pk := hlLaw u k; set Pk1 := hlLaw u (k + 1); let T1 := hitReal (k + 1)
    let T2 := hitReal (k + 2); let B (ω : ℕ → ℕ) := T2 (hitShift (k + 1) ω)
    let μ := meanCross (sr u); let σ2 := varCross (sr u); have h2m := mHitReal (k + 2)
    have hL2_T1 : MemLp T1 2 Pk := hlLp2 hu k.le_succ
    have hL2_T2k : MemLp T2 2 Pk := hlLp2 hu (Nat.le_add_right k 2)
    have hlaw_θ := shift_hitT hu k.le_succ; have hL2_T2k1 : MemLp T2 2 Pk1 :=
      hlLp2 hu (Nat.le_succ (k + 1))
    have hL2_B : MemLp B 2 Pk := hlaw_θ.memLp_comp hL2_T2k1
    have hInd : T1 ⟂ᵢ[Pk] B := indepFun_iff_measure_inter_preimage_eq_mul.mpr fun a b ha hb ↦ by
      have hpreB : B ⁻¹' b = hitShift (k + 1) ⁻¹' (T2 ⁻¹' b) := rfl
      rw [hpreB]
      have hst := stopped_inter hu k.le_succ (A := T1 ⁻¹' a) (B := T2 ⁻¹' b)
        ((mCastR.comp ((stHit (k + 1)).measurable.untopD 0)) ha) (h2m hb)
      rw [hst, ← Measure.map_apply (mHitShift (k + 1)) (h2m hb), hlaw_θ.map_eq]
    have hae_sum : T2 =ᵐ[Pk] fun ω ↦ T1 ω + B ω := by
      filter_upwards [hlZero u k, hlStep1 u k, hlNeTop hu (Nat.le_add_right k 2),
        ae_cross_shift hu k.le_succ (Nat.le_succ (k + 1))] with ω hx0 hs h2 hc
      have hle := untopD_le (hitT_le_of_le_ne_top hs (hx0.symm ▸ k.le_succ)
        (Nat.le_succ _) h2) h2
      dsimp only [T2, T1, B, hitReal, hitNat] at hc ⊢; rw [← hc]
      exact_mod_cast (Nat.add_sub_of_le hle).symm
    let m := ∫ ω, T2 ω ∂Pk1; let v := variance T2 Pk1
    have h1T2k : MemLp (fun ω ↦ 1 + T2 ω) 2 Pk := (memLp_const 1).add hL2_T2k
    have h1T2k2 : MemLp (fun ω ↦ 1 + T2 ω) 2 (hlLaw u (k + 2)) :=
      (memLp_const 1).add (hlLp2 hu le_rfl)
    have hB_int : ∫ ω, B ω ∂Pk = m := hlaw_θ.integral_comp h2m.aestronglyMeasurable
    have hPk_1T2 : ∫ ω, (1 + T2 ω) ∂Pk = 1 + μ k + m := by
      rw [integral_add (integrable_const 1) (hL2_T2k.integrable one_le_two), integral_const,
        probReal_univ, smul_eq_mul, mul_one, integral_congr_ae hae_sum, integral_add
        (hL2_T1.integrable one_le_two) (hL2_B.integrable one_le_two), ih.1, hB_int]; ring
    have hm_val : m = μ (k + 1) := by
      have h := int_succ_decomp hu k measurable_id (h1T2k.integrable one_le_two)
        (h1T2k2.integrable one_le_two)
      simp only [id_eq] at h; change (1 + sr u (k + 1)) * m = _ at h; rw [hPk_1T2] at h
      dsimp only [μ] at h ⊢; rw [meanCross_succ]; linarith
    have hvs : variance (fun ω ↦ 1 + T2 ω) Pk = σ2 k + v := by
      rw [variance_const_add h2m.aestronglyMeasurable 1, variance_congr hae_sum]
      change variance (T1 + B) Pk = _; rw [hInd.variance_add hL2_T1 hL2_B, ih.2]
      have hvarB : variance B Pk = v :=
        (((hasLaw_map h2m.aemeasurable).comp hlaw_θ).variance_eq).trans
          (variance_id_map h2m.aemeasurable)
      rw [hvarB]
    have hsub1 := variance_eq_sub h1T2k; have hsub2 := variance_eq_sub hL2_T2k1
    simp only [Pi.pow_apply] at hsub1 hsub2; rw [hvs, hPk_1T2] at hsub1; change v = _ at hsub2
    have hsq := int_succ_decomp hu k (measurable_id.pow_const 2)
      ((memLp_two_iff_integrable_sq h1T2k.aestronglyMeasurable).mp h1T2k)
      ((memLp_two_iff_integrable_sq h1T2k2.aestronglyMeasurable).mp h1T2k2)
    refine ⟨hm_val, ?_⟩; simp only [id_eq, one_pow] at hsq
    change (1 + sr u (k + 1)) * ∫ ω, T2 ω ^ 2 ∂Pk1 = _ at hsq
    rw [show ∫ ω, T2 ω ^ 2 ∂Pk1 = v + m ^ 2 by linarith, show ∫ ω, (1 + T2 ω) ^ 2 ∂Pk =
      σ2 k + v + (1 + μ k + m) ^ 2 by linarith, hm_val] at hsq
    dsimp only [μ, σ2] at hsq ⊢; rw [meanCross_succ] at hsq; rw [varCross_succ]; linarith
/-- **Lemma 9(a) — crossing mean**: `E_0[τ_{k+1}] = μ_k(s)`. -/
theorem integral_crossingTime_eq_meanCross {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) (k : ℕ) :
    ∫ ω, (crossingTime k ω : ℝ) ∂(markovChainLaw (Measure.dirac 0) (halfLineKernel u)) =
      meanCross (halfLineStepRatio u) k := by
  have h1 := (hasLaw_crossingTime hu k).integral_comp mCastR.aestronglyMeasurable
  rw [integral_map (mHitNat (k + 1)).aemeasurable mCastR.aestronglyMeasurable] at h1
  exact h1.symm ▸ (iv_hitT_succ hu k).1
/-- **Lemma 9(a) — hitting mean**: `E_0[T_n] = ∑_{k < n} μ_k(s)`. -/
theorem integral_halfLineHitting_eq_sum_meanCross {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) (n : ℕ) :
    ∫ ω, (((halfLineHitting n ω).untopD 0 : ℕ) : ℝ)
        ∂(markovChainLaw (Measure.dirac 0) (halfLineKernel u)) =
      ∑ k ∈ Finset.range n, meanCross (halfLineStepRatio u) k := by
  have hae : hitReal n =ᵐ[hlLaw u 0] fun ω ↦ ∑ k ∈ Finset.range n, (crossingTime k ω : ℝ) :=
    (ae_halfLineHitting_eq_sum_crossingTime hu n).mono fun ω hω ↦ by
      dsimp only [hitReal, hitNat]; rw [hω, Nat.cast_sum]
  rw [integral_congr_ae hae, integral_finsetSum _ fun k _ ↦
    (memLp_crossingTime_two hu k).integrable one_le_two]
  exact sum_congr rfl fun k _ ↦ integral_crossingTime_eq_meanCross hu k
/-- **Lemma 9(b) — crossing variance (Eq. (3.4))**: `Var_0(τ_{k+1}) = σ_k^2(s)`. -/
theorem variance_crossingTime_eq_varCross {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) (k : ℕ) :
    variance (fun ω ↦ (crossingTime k ω : ℝ))
        (markovChainLaw (Measure.dirac 0) (halfLineKernel u)) =
      varCross (halfLineStepRatio u) k := by
  have hlaw : HasLaw (fun ω ↦ (crossingTime k ω : ℝ)) ((hlLaw u k).map (hitReal (k + 1)))
      (hlLaw u 0) := (Measure.map_map mCastR (mHitNat (k + 1))) ▸
    ((hasLaw_map mCastR.aemeasurable).comp (hasLaw_crossingTime hu k))
  exact hlaw.variance_eq.trans ((variance_id_map (mHitReal (k + 1)).aemeasurable).trans
    (iv_hitT_succ hu k).2)
/-- **Lemma 9(b) — hitting variance**: `Var_0(T_n) = ∑_{k < n} σ_k^2(s)`. -/
theorem variance_halfLineHitting_eq_sum_varCross {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j) (n : ℕ) :
    variance (fun ω ↦ (((halfLineHitting n ω).untopD 0 : ℕ) : ℝ))
        (markovChainLaw (Measure.dirac 0) (halfLineKernel u)) =
      ∑ k ∈ Finset.range n, varCross (halfLineStepRatio u) k := by
  have hae : hitReal n =ᵐ[hlLaw u 0] (∑ k ∈ Finset.range n, fun ω ↦ (crossingTime k ω : ℝ)) :=
    (ae_halfLineHitting_eq_sum_crossingTime hu n).mono fun ω hω ↦ by
      simpa [sum_apply, hitReal, hitNat] using congrArg (Nat.cast (R := ℝ)) hω
  rw [variance_congr hae, IndepFun.variance_sum (fun k _ ↦ memLp_crossingTime_two hu k)
    (fun i _ j _ hij ↦ (iIndepFun_crossingTime hu).indepFun hij)]
  exact sum_congr rfl fun k _ ↦ variance_crossingTime_eq_varCross hu k
end Lemma2Moments

/-! ### 5. Reflected-block comparison DP -/
section ReflectedBlock
/-- Reflected-block hitting probability `g t j`: probability of hitting `L` strictly before time
`t` starting from `j`, with reflection `j = 0 → 1` and right step probability `p`. -/
def reflHitProb (L : ℕ) (p : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | t + 1, j => if L ≤ j then 1 else if j = 0 then reflHitProb L p t 1
    else (1 - p) * reflHitProb L p t (j - 1) + p * reflHitProb L p t (j + 1)
theorem reflHitProb_def (L : ℕ) (p : ℝ) : reflHitProb L p = Nat.rec (fun _ ↦ 0) (fun _ g j ↦
    if L ≤ j then 1 else if j = 0 then g 1 else (1 - p) * g (j - 1) + p * g (j + 1)) := by
  funext t j; induction t generalizing j <;> simp [reflHitProb, *]
@[simp, grind =] theorem reflHitProb_zero (L : ℕ) (p : ℝ) (j : ℕ) :
    reflHitProb L p 0 j = 0 := by rfl
@[simp, grind =] theorem reflHitProb_succ (L : ℕ) (p : ℝ) (t j : ℕ) :
    reflHitProb L p (t + 1) j = if L ≤ j then 1 else if j = 0 then reflHitProb L p t 1
      else (1 - p) * reflHitProb L p t (j - 1) + p * reflHitProb L p t (j + 1) := by rfl

private lemma refl_le {L} {p : ℝ} {t j} (h : L ≤ j) : reflHitProb L p (t + 1) j = 1 := by simp [h]
private lemma refl_zero {L} {p : ℝ} (hL : 0 < L) (t) :
    reflHitProb L p (t + 1) 0 = reflHitProb L p t 1 := by simp [show ¬ L ≤ 0 by omega]
private lemma refl_mid {L} {p : ℝ} {t j} (hj0 : 0 < j) (hjL : j < L) :
    reflHitProb L p (t + 1) j =
      (1 - p) * reflHitProb L p t (j - 1) + p * reflHitProb L p t (j + 1) := by
  simp [show ¬ L ≤ j by omega, hj0.ne']
private lemma refl_bdd {L} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ t j, 0 ≤ reflHitProb L p t j ∧ reflHitProb L p t j ≤ 1
  | 0, _ => ⟨le_rfl, zero_le_one⟩
  | t + 1, j => by
    have h1 := refl_bdd (L := L) hp0 hp1 t 1; have hl := refl_bdd (L := L) hp0 hp1 t (j - 1)
    have hr := refl_bdd (L := L) hp0 hp1 t (j + 1); rw [reflHitProb_succ]; split_ifs
    exacts [⟨zero_le_one, le_rfl⟩, h1, ⟨by nlinarith, by nlinarith⟩]
private lemma refl_mono_t {L} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ t j, reflHitProb L p t j ≤ reflHitProb L p (t + 1) j
  | 0, j => (refl_bdd hp0 hp1 1 j).1
  | t + 1, j => by
    have h1 := refl_mono_t (L := L) hp0 hp1 t 1; have hl := refl_mono_t (L := L) hp0 hp1 t (j - 1)
    have hr := refl_mono_t (L := L) hp0 hp1 t (j + 1); rw [reflHitProb_succ, reflHitProb_succ]
    split_ifs; exacts [le_rfl, h1, by nlinarith]
private lemma refl_mono_x {L} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ t, Monotone (reflHitProb L p t) := fun t ↦ monotone_nat_of_le_succ fun j ↦ by
  induction t generalizing j with | zero => simp | succ t ih =>
    by_cases hj1 : L ≤ j + 1; · rw [refl_le hj1]; exact (refl_bdd hp0 hp1 (t + 1) j).2
    by_cases hj0 : j = 0; · subst hj0; rw [refl_zero (by omega)]; exact refl_mono_t hp0 hp1 t 1
    have hjl := (show j - 1 + 1 = j by omega) ▸ ih (j - 1); have hjr := ih (j + 1)
    rw [refl_mid (Nat.pos_of_ne_zero hj0) (by omega), refl_mid (Nat.succ_pos j) (by omega),
      show j.succ - 1 = j by omega]; nlinarith
private noncomputable def pHit (u : ℕ → ℝ≥0) (b t x : ℕ) : ℝ :=
  (hlLaw u x).real {ω | hitT b ω < (t : WithTop ℕ)}
private lemma pHit_zero (u b x) : pHit u b 0 x = 0 := by simp [pHit]
private lemma pHit_self (u : ℕ → ℝ≥0) {b t : ℕ} (ht : 0 < t) : pHit u b t b = 1 := by
  rw [pHit, Measure.real, measure_congr (ae_eq_univ.2 ((hlZero u b).mono fun _ h0 ↦
    (hitT_zero_of_eval h0).symm ▸ (by exact_mod_cast ht))), measure_univ]; simp
private lemma pHit_mono (u : ℕ → ℝ≥0) {x y b : ℕ} (hxy : x ≤ y) (hyb : y ≤ b) (t : ℕ) :
    pHit u b t x ≤ pHit u b t y := by
  rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht; · simp [pHit_zero]
  rcases eq_or_lt_of_le hyb with rfl | hyb_lt; · rw [pHit_self u ht]; exact measureReal_le_one
  refine ENNReal.toReal_mono (measure_ne_top _ _) ((le_trans (measure_mono_ae ?_)
    (stopped_inter_ne_top u x (k := y) MeasurableSet.univ (mSetHitLt b t)).le).trans
    (mul_le_of_le_one_left' prob_le_one))
  filter_upwards [hlZero u x, hlStep1 u x] with ω hx0 hs hB
  have hb : hitT b ω ≠ ⊤ := fun h ↦ not_lt.mpr (le_top : (t : WithTop ℕ) ≤ ⊤) (h ▸ hB)
  have hy := ne_top_of_le_ne_top hb (hitT_le_of_le_ne_top hs (hx0.le.trans hxy) hyb_lt.le hb)
  refine ⟨⟨trivial, hy⟩, ?_⟩
  change hitT b (stoppedValue (fun n ↦ (shift ℕ)^[n]) (hitT y) ω) < _
  rw [stoppedValue_of_eq (coe_untopD hy).symm]; exact (le_add_self.trans_eq
    (hitT_eq_add_shift hs (hx0.le.trans hxy) hyb_lt.le hb).symm).trans_lt hB
private lemma pHit_succ {u : ℕ → ℝ≥0} {b t x : ℕ} (hxb : x ≠ b) : pHit u b (t + 1) x = (∫⁻ z,
    hlLaw u z {ω | hitT b ω < (t : WithTop ℕ)} ∂(ker u x)).toReal := by
  let B0 : Set (ℕ → ℕ) := {ω | hitT b ω < (t : WithTop ℕ)}; have hB0 := mSetHitLt b t
  have hae : {ω | hitT b ω < ((t + 1 : ℕ) : WithTop ℕ)} =ᵐ[hlLaw u x] (shift ℕ)^[1] ⁻¹' B0 :=
    (hlZero u x).mono fun ω h0 ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.iterate_one, B0,
        hitT_eq_one_add_shift (by omega : ω 0 ≠ b)]
      rw [show ((t + 1 : ℕ) : WithTop ℕ) = 1 + (t : WithTop ℕ) by
          rw [Nat.cast_add, Nat.cast_one, add_comm],
        WithTop.add_lt_add_iff_left (by simp)]
  rw [pHit, Measure.real, measure_congr hae, ← Measure.map_apply (measurable_shift_iterate 1) hB0,
    Function.iterate_one, hlLaw_map_shift, Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hB0 (Kernel.aemeasurable _)]
  congr 1; exact lintegral_congr fun z ↦ by rw [Kernel.markovChainKernel_apply]
private lemma pHit_zero_succ {u : ℕ → ℝ≥0} (hu0 : 0 < u 0) {b : ℕ} (hb : 0 < b) (t : ℕ) :
    pHit u b (t + 1) 0 = pHit u b t 1 := by
  rw [pHit_succ hb.ne, halfLineKernel_zero_of_pos hu0, lintegral_dirac]; rfl
private lemma pHit_succ_step {u : ℕ → ℝ≥0} {b t k : ℕ} (hkb : k + 1 ≠ b) (hu1 : 0 < u (k + 1)) :
    let s := sr u (k + 1)
    pHit u b (t + 1) (k + 1) = (s / (1 + s)) * pHit u b t k +
      (1 / (1 + s)) * pHit u b t (k + 2) := by
  have hs := halfLineStepRatio_nonneg u (k + 1)
  rw [pHit_succ hkb, hlKer_succ u hu1, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]; rfl
private lemma cvx_mono {q p q' p' x y x' y' : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) (h1 : q + p = 1)
    (h1' : q' + p' = 1) (hpp : p ≤ p') (hx : x ≤ x') (hy : y ≤ y') (hxy : x' ≤ y') :
    q * x + p * y ≤ q' * x' + p' * y' := by
  rw [eq_sub_of_add_eq h1, eq_sub_of_add_eq h1']; nlinarith [mul_nonneg hq (sub_nonneg.mpr hx),
    mul_nonneg hp (sub_nonneg.mpr hy), mul_nonneg (sub_nonneg.mpr hpp) (sub_nonneg.mpr hxy)]

/-- **Reflected-block DP comparison**: starting at `m * L` with step ratios `≥ 1 - ε` across
`0 < j < L`, the probability of hitting `(m + 1) * L` strictly before time `t` is bounded above by
`reflHitProb L (1 / (2 - ε)) t 0`. -/
theorem markovChainLaw_halfLineHitting_block_lt_le_reflHitProb
    (u : ℕ → ℝ≥0) {L m : ℕ} (hL : 2 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hs : ∀ j ∈ Finset.Ioo 0 L, 1 - ε ≤ halfLineStepRatio u (m * L + j)) (t : ℕ) :
    (markovChainLaw (Measure.dirac (m * L)) (halfLineKernel u)).real
        {ω | halfLineHitting ((m + 1) * L) ω < (t : WithTop ℕ)} ≤
      reflHitProb L (1 / (2 - ε)) t 0 := by
  let a := m * L; let b := (m + 1) * L; have hab : b = a + L := by dsimp [a, b]; ring
  let p : ℝ := 1 / (2 - ε); have hp0 : 0 ≤ p := div_nonneg zero_le_one (by linarith)
  have hp1 : p ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hu_pos : ∀ j < L, 0 < u (a + j) := fun j hj ↦ by
    by_contra h0; have h0' : u (a + j) = 0 := le_antisymm (not_lt.mp h0) bot_le
    rcases j with _ | j
    · have h1 := hs 1 (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)
      dsimp [a] at h0'; rw [halfLineStepRatio_succ, h0'] at h1; norm_num at h1; linarith
    · have h1 := hs (j + 1) (Finset.mem_Ioo.mpr ⟨by omega, hj⟩)
      rw [show m * L + (j + 1) = (a + j) + 1 by omega, halfLineStepRatio_succ,
        show a + j + 1 = a + (j + 1) by omega, h0'] at h1; norm_num at h1; linarith
  suffices ∀ t j, j ≤ L → pHit u b t (a + j) ≤ reflHitProb L p t j from this t 0 L.zero_le
  intro t; induction t with | zero => intro j _; simp [pHit_zero] | succ t ih =>
    intro j hjL; rcases eq_or_lt_of_le hjL with rfl | hj_lt
    · rw [refl_le le_rfl]; exact measureReal_le_one
    have hne : a + j ≠ b := by rw [hab]; omega
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj0
    · rw [refl_zero (by omega)]; refine le_trans ?_ (ih 1 (by omega))
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm0
      · have ha0 : a = 0 := by simp [a]
        rw [ha0, Nat.zero_add, pHit_zero_succ (by simpa [ha0] using hu_pos 0 (by omega))
          (by rw [hab, ha0]; omega)]
      · have hmL : a = (a - 1) + 1 := by have := Nat.mul_pos hm0 (by omega : 0 < L); omega
        rw [Nat.add_zero, hmL, pHit_succ_step (hmL ▸ hne) (hmL ▸ hu_pos 0 (by omega)), ← hmL,
          show a - 1 + 2 = a + 1 by omega]
        let s := sr u a; have hs0 := halfLineStepRatio_nonneg u a
        refine (add_le_add (mul_le_mul_of_nonneg_left (pHit_mono u (x := a - 1) (y := a + 1)
          (b := b) (by omega) (by rw [hab]; omega) t) (by positivity)) le_rfl).trans_eq ?_
        rw [← add_mul, ← add_div, add_comm s 1, div_self (by positivity), one_mul]
    · rw [refl_mid hj0 hj_lt]; have hx_eq : a + j = (a + j - 1) + 1 := by omega
      rw [hx_eq, pHit_succ_step (hx_eq ▸ hne) (hx_eq ▸ hu_pos j hj_lt), ← hx_eq,
        show a + j - 1 = a + (j - 1) by omega, show a + (j - 1) + 2 = a + (j + 1) by omega]
      let s := sr u (a + j); have hs0 := halfLineStepRatio_nonneg u (a + j)
      have hsj := hs j (Finset.mem_Ioo.mpr ⟨hj0, hj_lt⟩)
      exact cvx_mono (by positivity) (by positivity)
        (by rw [← add_div, add_comm _ 1, div_self (by positivity)]) (by ring)
        (one_div_le_one_div_of_le (by linarith) (by change 2 - ε ≤ 1 + s; dsimp [s]; linarith))
        (ih (j - 1) (by omega)) (ih (j + 1) (by omega)) (refl_mono_x hp0 hp1 t (by omega))

private lemma int_min_eq_sum {P : Measure (ℕ → ℕ)} [IsProbabilityMeasure P]
    {T : (ℕ → ℕ) → WithTop ℕ} (hTm : Measurable T) (hT_fin : ∀ᵐ ω ∂P, T ω ≠ ⊤) (K : ℕ) :
    ∫ ω, ((min ((T ω).untopD 0) K : ℕ) : ℝ) ∂P =
      ∑ t ∈ Finset.range K, (1 - P.real {ω | T ω < ((t + 1 : ℕ) : WithTop ℕ)}) := by
  have hm (t : ℕ) : MeasurableSet {ω | t < (T ω).untopD 0} :=
    measurableSet_lt measurable_const (hTm.untopD 0)
  have hsum (ω : ℕ → ℕ) : ((min ((T ω).untopD 0) K : ℕ) : ℝ) =
      ∑ t ∈ Finset.range K, {ω' | t < (T ω').untopD 0}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one, Finset.card_range, show (Finset.range K).filter (· < (T ω).untopD 0)
        = Finset.range (min ((T ω).untopD 0) K) by ext; simp [lt_min_iff, and_comm]]
  simp_rw [hsum]; rw [integral_finsetSum _ fun t _ ↦ (integrable_const (1 : ℝ)).indicator (hm t)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hae : ({ω | t < (T ω).untopD 0} : Set (ℕ → ℕ)) =ᵐ[P]
      ({ω | T ω < ((t + 1 : ℕ) : WithTop ℕ)} : Set (ℕ → ℕ))ᶜ := hT_fin.mono fun ω hfin ↦ by
    change (t < (T ω).untopD 0) ↔ ¬ (T ω < ((t + 1 : ℕ) : WithTop ℕ))
    nth_rw 2 [← coe_untopD hfin]; simp only [Nat.cast_withTop, WithTop.coe_lt_coe]
    omega
  change ∫ ω, {ω' | t < (T ω').untopD 0}.indicator 1 ω ∂P = _
  rw [integral_indicator_one (hm t), Measure.real, measure_congr hae, ← Measure.real,
    probReal_compl_eq_one_sub (measurableSet_lt hTm measurable_const)]

/-- **Uniform truncated block mean lower bound**: for every block length `L ≥ 2`, there exist
`ε ∈ (0, 1)` and `K ≥ 1` (depending only on `L`) such that whenever `1 - ε ≤ s_{mL+j}` for all
`0 < j < L`, `E_0[min(T_{(m+1)L} - T_{mL}, K)] ≥ L² / 2`. -/
theorem exists_reflBlock_trunc_mean_ge {L : ℕ} (hL : 2 ≤ L) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ K : ℕ, 1 ≤ K ∧
      ∀ (u : ℕ → ℝ≥0), (∀ j, 0 < u j) → ∀ (m : ℕ),
        (∀ j ∈ Finset.Ioo 0 L, 1 - ε ≤ halfLineStepRatio u (m * L + j)) →
        (L : ℝ) ^ 2 / 2 ≤ ∫ ω, (min (crossingBlock m L ω) K : ℝ)
            ∂(markovChainLaw (Measure.dirac 0) (halfLineKernel u)) := by
  let ε : ℝ := 1 / (4 * (L : ℝ)); have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hε0 : 0 < ε := div_pos one_pos (by positivity)
  have hε1 : ε < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  let c₀ : ℝ≥0 := ⟨(1 - ε)⁻¹, inv_nonneg.mpr (by linarith)⟩; let u₀ : ℕ → ℝ≥0 := fun k ↦ c₀ ^ k
  have hc₀ : 0 < (c₀ : ℝ) := inv_pos_of_pos (by linarith)
  have hu₀ (j) : 0 < u₀ j := pow_pos (NNReal.coe_pos.mp hc₀) j
  have hs₀ (k) : halfLineStepRatio u₀ (k + 1) = 1 - ε := by
    rw [halfLineStepRatio_succ]; dsimp only [u₀]; rw [NNReal.coe_pow, NNReal.coe_pow, pow_succ,
      div_mul_eq_div_div, div_self (pow_ne_zero k hc₀.ne'), one_div]; exact inv_inv (1 - ε)
  have hrefl : ∀ t j, j ≤ L → reflHitProb L (1 / (2 - ε)) t j = pHit u₀ L t j := fun t ↦ by
    induction t with | zero => intro j _; simp [pHit_zero] | succ t ih =>
      intro j hjL; rcases eq_or_lt_of_le hjL with rfl | hj_lt
      · rw [refl_le le_rfl, pHit_self u₀ (Nat.succ_pos t)]
      · rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj0
        · rw [refl_zero (by omega), ih 1 (by omega), pHit_zero_succ (hu₀ 0) (by omega)]
        · have hj_eq : j = (j - 1) + 1 := by omega
          rw [refl_mid hj0 hj_lt, ih (j - 1) (by omega), ih (j + 1) (by omega), hj_eq,
            pHit_succ_step (hj_eq ▸ hj_lt.ne) (hj_eq ▸ hu₀ j), ← hj_eq,
            show j - 1 + 2 = j + 1 by omega, show sr u₀ j = 1 - ε from hj_eq ▸ hs₀ (j - 1)]
          congr 1 <;> congr 1 <;> field_simp [show (2 : ℝ) - ε ≠ 0 by linarith] <;> ring
  set P0₀ := hlLaw u₀ 0
  have hmean : (L : ℝ) ^ 2 / 2 + 1 ≤ ∫ ω, hitReal L ω ∂P0₀ := by
    rw [integral_halfLineHitting_eq_sum_meanCross hu₀ L]
    have hterm : ∀ k < L, (k : ℝ) + 1 ≤ meanCross (halfLineStepRatio u₀) k := fun k hk ↦ by
      induction k with | zero => rw [meanCross_zero]; norm_num | succ k ih =>
        rw [meanCross_succ, hs₀]; have := ih (by omega)
        have hLe : (L : ℝ) * ε = 1 / 4 := by dsimp [ε]; field_simp
        have : (k : ℝ) + 1 ≤ L := by exact_mod_cast hk.le
        have : ((k : ℝ) + 1) * ε ≤ 1 / 4 := by nlinarith
        push_cast; nlinarith
    have hsum_id (n : ℕ) : 2 * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) = (n : ℝ) * (n + 1) := by
      induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ]; push_cast; linarith
    exact (by linarith [hsum_id L, show (L : ℝ) ^ 2 + 2 ≤ (L : ℝ) * (L + 1) by nlinarith] :
      (L : ℝ) ^ 2 / 2 + 1 ≤ ∑ k ∈ Finset.range L, ((k : ℝ) + 1)).trans
      (Finset.sum_le_sum fun k hk ↦ hterm k (Finset.mem_range.mp hk))
  let tr (K : ℕ) : ℕ → ℝ := fun n ↦ ((min n K : ℕ) : ℝ)
  have htm (K : ℕ) : Measurable (tr K) := measurable_of_countable _
  have htend : Tendsto (fun K : ℕ ↦ ∫ ω, tr K (hitNat L ω) ∂P0₀) atTop
      (𝓝 (∫ ω, hitReal L ω ∂P0₀)) := tendsto_integral_of_dominated_convergence (hitReal L)
    (fun K ↦ ((htm K).comp (mHitNat L)).aestronglyMeasurable) ((hlLp2 hu₀ L.zero_le).integrable
      one_le_two) (fun K ↦ .of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast min_le_left _ _)
    (.of_forall fun ω ↦ tendsto_atTop_of_eventually_const
      (i₀ := hitNat L ω) fun K hK ↦ by dsimp [tr]; rw [min_eq_left hK])
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (htend.eventually (le_mem_nhds (by linarith :
    (L : ℝ) ^ 2 / 2 < ∫ ω, hitReal L ω ∂P0₀)))
  let K : ℕ := max K₀ 1
  have hK_refl : (L : ℝ) ^ 2 / 2 ≤ ∑ t ∈ Finset.range K,
      (1 - reflHitProb L (1 / (2 - ε)) (t + 1) 0) := by
    have h1 := hK₀ K (le_max_left K₀ 1)
    rw [int_min_eq_sum (mHit L) (ae_halfLineHitting_ne_top hu₀ L) K] at h1
    exact h1.trans_eq (Finset.sum_congr rfl fun t _ ↦ by rw [hrefl (t + 1) 0 L.zero_le]; rfl)
  refine ⟨ε, ⟨hε0, hε1⟩, K, le_max_right K₀ 1, fun u hu m hs ↦ ?_⟩
  have hlaw := (hasLaw_crossingBlock hu m L).integral_comp (htm K).aestronglyMeasurable
  rw [integral_map (mHitNat ((m + 1) * L)).aemeasurable (htm K).aestronglyMeasurable] at hlaw
  dsimp only [Function.comp_def, tr] at hlaw; simp_rw [← Nat.cast_min]
  rw [hlaw, int_min_eq_sum (mHit ((m + 1) * L))
    (hlNeTop hu (Nat.mul_le_mul_right L (Nat.le_succ m))) K]
  exact hK_refl.trans (Finset.sum_le_sum fun t _ ↦ by
    linarith [markovChainLaw_halfLineHitting_block_lt_le_reflHitProb u hL hε0 hε1 hs (t + 1)])
end ReflectedBlock

end Papers.arxiv_2609_30648
