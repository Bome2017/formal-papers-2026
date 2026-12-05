module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "An Improved Lower Bound for
   the de Bruijn–Erdős Consecutive Gap Problem", arXiv:2605.30959 (v1),
   https://arxiv.org/abs/2605.30959v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2605_30959.ProtectedBlock

import PaperLib.Data.ZMod.CyclicMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting Protected Blocks Over Multiplicative Epochs

This module formalizes Section 4 (Proposition 4.1) of Samuel Korsky,
*An Improved Lower Bound for the de Bruijn–Erdős Consecutive Gap Problem* (`arXiv:2605.30959v1`)
under standard Lean axioms.

Given `2 ≤ r`, an injective sequence `x : ℕ → UnitAddCircle`, `η ∈ (0, 1)`, and an eventual
upper bound `R_n ≤ ρ`, each time `N ≥ 1` has a finite first subsequent time `N⁺ = epochEnd` at
which `M_{N⁺} ≤ β M_N` where `β = releaseFactor r η ρ = (r - 1)(ρ - 1 + η)`. Counting fast
steps, slow steps whose ancestor gap at time `N` lies within cyclic distance `r` of a fast-split
ancestor via a potential argument, and remaining slow steps whose ancestors form an `r`-separated
subset of `ZMod N` yields the linear epoch-length bound `N⁺ ≤ (1 + 1 / r) N + epochConst r η ρ`.

## Main declarations

* `Papers.arxiv_2605_30959.epochFastBound`, `Papers.arxiv_2605_30959.epochConst`: explicit
  epoch-counting constants `B₀ = ⌈log β / log (1 - η)⌉` and `C = 1 + (2r + 4) B₀`.
* `Papers.arxiv_2605_30959.releaseFactor_pos_of_eventually_blockRatio_le`,
  `Papers.arxiv_2605_30959.exists_epoch_drop`: positivity of `releaseFactor r η ρ` and
  existence of the multiplicative drop time after `N`.
* `Papers.arxiv_2605_30959.epochEnd`, `Papers.arxiv_2605_30959.lt_epochEnd`,
  `Papers.arxiv_2605_30959.maxBlockSum_epochEnd_le`,
  `Papers.arxiv_2605_30959.lt_maxBlockSum_of_lt_epochEnd`: first drop time `N⁺` and its
  minimality characterization.
* `Papers.arxiv_2605_30959.epochEnd_le`: Proposition 4.1, bounding
  `N⁺ ≤ (1 + 1 / r) N + C` for all sufficiently large `N`.

## Source correspondence

* Section 4 (`Stick_Breaking.tex`, lines 282–389):
  - Fast-step bound `B₀`: `epochFastBound`.
  - Epoch stopping time `N⁺`: `epochEnd`.
  - Proposition 4.1: `epochEnd_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_30959

/-! ### Epoch Stopping Time and Counting Constants -/

/-- Explicit upper bound `B₀ = ⌈log β / log (1 - η)⌉` on the number of fast steps before the
terminal step of an epoch. -/
def epochFastBound (r : ℕ) (η ρ : ℝ) : ℕ :=
  Nat.ceil (Real.log (releaseFactor r η ρ) / Real.log (1 - η))

/-- Definitional unfolding lemma for `epochFastBound`. -/
theorem epochFastBound_def (r : ℕ) (η ρ : ℝ) :
    epochFastBound r η ρ = Nat.ceil (Real.log (releaseFactor r η ρ) / Real.log (1 - η)) := by
  rfl

/-- Additive epoch-length constant `1 + (2r + 4) B₀` depending only on `r`, `η`, and `ρ`. -/
def epochConst (r : ℕ) (η ρ : ℝ) : ℝ :=
  1 + (2 * (r : ℝ) + 4) * (epochFastBound r η ρ : ℝ)

/-- Definitional unfolding lemma for `epochConst`. -/
theorem epochConst_def (r : ℕ) (η ρ : ℝ) :
    epochConst r η ρ = 1 + (2 * (r : ℝ) + 4) * (epochFastBound r η ρ : ℝ) := by
  rfl

/-- Under `∀ᶠ n in Filter.atTop, blockRatio x r n ≤ ρ`, `1 ≤ ρ` and hence
`0 < releaseFactor r η ρ` whenever `2 ≤ r` and `0 < η`. -/
theorem releaseFactor_pos_of_eventually_blockRatio_le {x : ℕ → UnitAddCircle}
    (hx : Function.Injective x) {r : ℕ} (hr : 2 ≤ r) {ρ η : ℝ} (hη0 : 0 < η)
    (hρ : ∀ᶠ n in Filter.atTop, blockRatio x r n ≤ ρ) :
    0 < releaseFactor r η ρ := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hρ
  have h1 : 1 ≤ max M 1 := le_max_right M 1
  have hle : max M 1 ≥ M := le_max_left M 1
  have hρ_ge1 : 1 ≤ ρ :=
    (one_le_blockRatio hx (by omega : 1 ≤ r) h1).trans (hM (max M 1) hle)
  exact releaseFactor_pos hr hη0 hρ_ge1

/-- Under `∀ᶠ n in Filter.atTop, blockRatio x r n ≤ ρ`, for every `N ≥ 1` and `η > 0` there is a
subsequent step `N + 1 + k` where `maxBlockSum x r` drops below `releaseFactor r η ρ` times its
value at `N`. -/
theorem exists_epoch_drop {x : ℕ → UnitAddCircle} (hx : Function.Injective x) {r N : ℕ}
    (hr : 2 ≤ r) (hN : 1 ≤ N) {ρ η : ℝ} (hη0 : 0 < η)
    (hρ : ∀ᶠ n in Filter.atTop, blockRatio x r n ≤ ρ) :
    ∃ k : ℕ, maxBlockSum x r (N + 1 + k) ≤ releaseFactor r η ρ * maxBlockSum x r N := by
  have hβ : 0 < releaseFactor r η ρ :=
    releaseFactor_pos_of_eventually_blockRatio_le hx hr hη0 hρ
  have hMN : 0 < maxBlockSum x r N := maxBlockSum_pos hx (by omega : 1 ≤ r) hN
  have htend : Filter.Tendsto (maxBlockSum x r) Filter.atTop (nhds 0) :=
    tendsto_maxBlockSum_zero_of_eventually_blockRatio_le hx (by omega : 1 ≤ r) hρ
  have hev : ∀ᶠ n in Filter.atTop,
      maxBlockSum x r n < releaseFactor r η ρ * maxBlockSum x r N :=
    htend.eventually (Iio_mem_nhds (mul_pos hβ hMN))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  let n := max (N + 1) M
  refine ⟨n - (N + 1), ?_⟩
  have hsum : N + 1 + (n - (N + 1)) = n := by omega
  rw [hsum]
  exact (hM n (le_max_right _ _)).le

/-- The first time `N⁺ > N` at which `maxBlockSum x r N⁺ ≤ releaseFactor r η ρ * maxBlockSum x r N`.
-/
def epochEnd (x : ℕ → UnitAddCircle) (hx : Function.Injective x) (r N : ℕ) (hr : 2 ≤ r)
    (hN : 1 ≤ N) {ρ η : ℝ} (hη0 : 0 < η) (hρ : ∀ᶠ n in Filter.atTop, blockRatio x r n ≤ ρ) :
    ℕ :=
  N + 1 + @Nat.find _ (Classical.decPred _) (exists_epoch_drop hx hr hN hη0 hρ)

/-- Every epoch end time `epochEnd` is strictly greater than `N`. -/
theorem lt_epochEnd {x : ℕ → UnitAddCircle} (hx : Function.Injective x) {r N : ℕ} (hr : 2 ≤ r)
    (hN : 1 ≤ N) {ρ η : ℝ} (hη0 : 0 < η) (hρ : ∀ᶠ n in Filter.atTop, blockRatio x r n ≤ ρ) :
    N < epochEnd x hx r N hr hN hη0 hρ := by
  rw [epochEnd]
  omega

/-- At `N⁺ = epochEnd`, the maximum `r`-block sum drops by at least `releaseFactor r η ρ`. -/
theorem maxBlockSum_epochEnd_le {x : ℕ → UnitAddCircle} (hx : Function.Injective x) {r N : ℕ}
    (hr : 2 ≤ r) (hN : 1 ≤ N) {ρ η : ℝ} (hη0 : 0 < η)
    (hρ : ∀ᶠ n in Filter.atTop, blockRatio x r n ≤ ρ) :
    maxBlockSum x r (epochEnd x hx r N hr hN hη0 hρ) ≤
      releaseFactor r η ρ * maxBlockSum x r N :=
  @Nat.find_spec _ (Classical.decPred _) (exists_epoch_drop hx hr hN hη0 hρ)

/-- Strictly before `N⁺ = epochEnd` (and after `N`), `maxBlockSum x r m` stays strictly above
`releaseFactor r η ρ * maxBlockSum x r N`. -/
theorem lt_maxBlockSum_of_lt_epochEnd {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {r N : ℕ} (hr : 2 ≤ r) (hN : 1 ≤ N) {ρ η : ℝ} (hη0 : 0 < η)
    (hρ : ∀ᶠ n in Filter.atTop, blockRatio x r n ≤ ρ) {m : ℕ} (hNm : N < m)
    (hm : m < epochEnd x hx r N hr hN hη0 hρ) :
    releaseFactor r η ρ * maxBlockSum x r N < maxBlockSum x r m := by
  have hm_lt : m - (N + 1) <
      @Nat.find _ (Classical.decPred _) (exists_epoch_drop hx hr hN hη0 hρ) := by
    rw [epochEnd] at hm
    omega
  have hnot := @Nat.find_min _ (Classical.decPred _)
    (exists_epoch_drop hx hr hN hη0 hρ) (m - (N + 1)) hm_lt
  have heq : N + 1 + (m - (N + 1)) = m := by omega
  rw [heq] at hnot
  exact lt_of_not_ge hnot

/-! ### `ZMod` Cyclic Ball and Packing Bounds -/

private theorem card_cyclicBall_le {N : ℕ} [NeZero N] (f : ZMod N) (r : ℕ) :
    (Finset.univ.filter (fun z : ZMod N ↦ ZMod.cyclicDist z f ≤ r)).card ≤ 2 * r + 2 := by
  let B₁ : Finset (ZMod N) := (Finset.range (r + 1)).image (fun d : ℕ ↦ f + (d : ZMod N))
  let B₂ : Finset (ZMod N) := (Finset.range (r + 1)).image (fun d : ℕ ↦ f - (d : ZMod N))
  have hsub : Finset.univ.filter (fun z : ZMod N ↦ ZMod.cyclicDist z f ≤ r) ⊆ B₁ ∪ B₂ := by
    intro z hz
    have hdist := (ZMod.cyclicDist_le_iff z f r).mp (Finset.mem_filter.mp hz).2
    rcases hdist with hzf | hfz
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(z - f).val,
        Finset.mem_range.mpr (Nat.lt_succ_of_le hzf), ?_⟩)
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(f - z).val,
        Finset.mem_range.mpr (Nat.lt_succ_of_le hfz), ?_⟩)
      rw [ZMod.natCast_zmod_val, sub_sub_cancel]
  calc (Finset.univ.filter (fun z : ZMod N ↦ ZMod.cyclicDist z f ≤ r)).card
      ≤ (B₁ ∪ B₂).card := Finset.card_le_card hsub
    _ ≤ B₁.card + B₂.card := Finset.card_union_le B₁ B₂
    _ ≤ (Finset.range (r + 1)).card + (Finset.range (r + 1)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * r + 2 := by rw [Finset.card_range]; omega

private theorem card_le_div_of_cyclicDist_ge {N r : ℕ} [NeZero N] (hrN : r ≤ N)
    (S : Finset (ZMod N)) (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r ≤ ZMod.cyclicDist a b) :
    S.card * r ≤ N := by
  let f : ZMod N × ℕ → ZMod N := fun p ↦ p.1 + (p.2 : ZMod N)
  have hinj : Set.InjOn f ↑(S ×ˢ Finset.range r) := by
    rintro ⟨a₁, t₁⟩ h₁ ⟨a₂, t₂⟩ h₂ heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h₁ h₂
    dsimp [f] at heq
    rcases eq_or_ne a₁ a₂ with rfl | hne
    · have ht : (t₁ : ZMod N) = (t₂ : ZMod N) := add_left_cancel heq
      have hval := congrArg ZMod.val ht
      rw [ZMod.val_natCast_of_lt (h₁.2.trans_le hrN),
        ZMod.val_natCast_of_lt (h₂.2.trans_le hrN)] at hval
      exact Prod.ext rfl hval
    · exfalso
      have hdist_lt : ∀ {a b : ZMod N} {u v : ℕ}, u ≤ v → v < r →
          a + (u : ZMod N) = b + (v : ZMod N) → ZMod.cyclicDist a b < r := by
        intro a b u v huv hvr heq'
        let δ := v - u
        have ha : a = b + (δ : ZMod N) := by
          dsimp [δ]; rw [Nat.cast_sub huv]
          calc a = (a + (u : ZMod N)) - (u : ZMod N) := by ring
            _ = (b + (v : ZMod N)) - (u : ZMod N) := by rw [heq']
            _ = b + ((v : ZMod N) - (u : ZMod N)) := by ring
        rw [ha, ZMod.cyclicDist_add_natCast_right b ((Nat.sub_le v u).trans_lt (hvr.trans_le hrN))]
        exact (min_le_left _ _).trans_lt (by omega)
      rcases le_total t₁ t₂ with hle | hle
      · exact (not_le_of_gt (hdist_lt hle h₂.2 heq)) (hsep a₁ h₁.1 a₂ h₂.1 hne)
      · exact (not_le_of_gt (hdist_lt hle h₁.2 heq.symm)) (hsep a₂ h₂.1 a₁ h₁.1 hne.symm)
  calc S.card * r
      = (S ×ˢ Finset.range r).card := by rw [Finset.card_product, Finset.card_range]
    _ = ((S ×ˢ Finset.range r).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (ZMod N)).card := Finset.card_le_univ _
    _ = N := ZMod.card N

/-! ### Fast-Step Bound and Protected-Block Consequence -/

private def isFastStep (x : ℕ → UnitAddCircle) (r : ℕ) (η : ℝ) (k : ℕ) : Prop :=
  maxBlockSum x r (k + 1) < (1 - η) * maxBlockSum x r k

private theorem card_inter_Ico_succ (S : Finset ℕ) {N k : ℕ} (hNk : N ≤ k) :
    (S ∩ Finset.Ico N (k + 1)).card =
      (S ∩ Finset.Ico N k).card + (if k ∈ S then 1 else 0) := by
  by_cases hmem : k ∈ S
  · have hset : S ∩ Finset.Ico N (k + 1) = insert k (S ∩ Finset.Ico N k) := by
      ext u; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_Ico]
      refine ⟨fun ⟨hu, h1, h2⟩ ↦ (eq_or_ne u k).imp_right fun hne ↦ ⟨hu, h1, by omega⟩, ?_⟩
      rintro (rfl | ⟨hu, h1, h2⟩)
      · exact ⟨hmem, hNk, Nat.lt_succ_self _⟩
      · exact ⟨hu, h1, by omega⟩
    have hnot : k ∉ S ∩ Finset.Ico N k := by simp
    rw [hset, Finset.card_insert_of_notMem hnot, ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
  · have hset : S ∩ Finset.Ico N (k + 1) = S ∩ Finset.Ico N k := by
      ext u; simp only [Finset.mem_inter, Finset.mem_Ico]
      exact ⟨fun ⟨hu, h1, h2⟩ ↦ ⟨hu, h1, by have : u ≠ k := fun h ↦ hmem (h ▸ hu); omega⟩,
        fun ⟨hu, h1, h2⟩ ↦ ⟨hu, h1, by omega⟩⟩
    rw [hset, ite_eq_right_iff.mpr (fun h ↦ absurd h hmem), Nat.add_zero]

private theorem maxBlockSum_add_le_pow_fast {x : ℕ → UnitAddCircle}
    (hx : Function.Injective x) (r : ℕ) {N : ℕ} (hN : 1 ≤ N) {η : ℝ} (hη1 : η < 1)
    (fast : Finset ℕ) (hfast : ∀ k ∈ fast, isFastStep x r η k) :
    ∀ d : ℕ, maxBlockSum x r (N + d) ≤
      (1 - η) ^ (fast ∩ Finset.Ico N (N + d)).card * maxBlockSum x r N := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    let k := N + d
    have hk_eq : N + (d + 1) = k + 1 := by omega
    have hNk : N ≤ k := Nat.le_add_right N d
    rw [hk_eq, card_inter_Ico_succ fast hNk]
    by_cases hk_mem : k ∈ fast
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk_mem h), pow_succ', mul_assoc]
      exact (hfast k hk_mem).le.trans (mul_le_mul_of_nonneg_left ih (by linarith))
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk_mem), Nat.add_zero]
      exact (maxBlockSum_succ_le hx r (hN.trans hNk)).trans ih

private theorem fastSteps_card_le {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {r N : ℕ} (hr : 2 ≤ r) (hN : 1 ≤ N) {ρ η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hρ : ∀ᶠ n in Filter.atTop, blockRatio x r n ≤ ρ)
    (fast : Finset ℕ)
    (hfast_sub : fast ⊆ Finset.Ico N (epochEnd x hx r N hr hN hη0 hρ - 1))
    (hfast_mem : ∀ k ∈ fast, isFastStep x r η k) :
    fast.card ≤ epochFastBound r η ρ := by
  set Nplus := epochEnd x hx r N hr hN hη0 hρ
  have hlt : N < Nplus := lt_epochEnd hx hr hN hη0 hρ
  by_cases h2 : N + 2 ≤ Nplus
  · have hsum : N + (Nplus - 1 - N) = Nplus - 1 := by omega
    have hpow := maxBlockSum_add_le_pow_fast hx r hN hη1 fast hfast_mem (Nplus - 1 - N)
    rw [hsum, Finset.inter_eq_left.mpr hfast_sub] at hpow
    have hdrop := lt_maxBlockSum_of_lt_epochEnd hx hr hN hη0 hρ (m := Nplus - 1)
      (by omega) (by omega)
    have hMN : 0 < maxBlockSum x r N := maxBlockSum_pos hx (by omega : 1 ≤ r) hN
    have hβ_lt_pow : releaseFactor r η ρ < (1 - η) ^ fast.card := by
      have hmul : releaseFactor r η ρ * maxBlockSum x r N <
          (1 - η) ^ fast.card * maxBlockSum x r N := hdrop.trans_le hpow
      exact lt_of_mul_lt_mul_right hmul hMN.le
    have hβ_pos : 0 < releaseFactor r η ρ :=
      releaseFactor_pos_of_eventually_blockRatio_le hx hr hη0 hρ
    have hlog_lt : Real.log (releaseFactor r η ρ) < (fast.card : ℝ) * Real.log (1 - η) := by
      have h1 := Real.log_lt_log hβ_pos hβ_lt_pow
      rwa [Real.log_pow] at h1
    have hlog_neg : Real.log (1 - η) < 0 := Real.log_neg (by linarith) (by linarith)
    have hb_lt_div : (fast.card : ℝ) < Real.log (releaseFactor r η ρ) / Real.log (1 - η) := by
      rw [lt_div_iff_of_neg hlog_neg]
      linarith
    have hb_le_ceil : (fast.card : ℝ) ≤ (epochFastBound r η ρ : ℝ) := by
      rw [epochFastBound_def]
      exact hb_lt_div.le.trans (Nat.le_ceil _)
    exact Nat.cast_le.mp hb_le_ceil
  · have hIco_empty : Finset.Ico N (Nplus - 1) = ∅ :=
      Finset.Ico_eq_empty_of_le (by omega)
    rw [hIco_empty, Finset.subset_empty] at hfast_sub
    rw [hfast_sub, Finset.card_empty]
    exact Nat.zero_le _

private theorem not_mem_markedInterval_of_slow {x : ℕ → UnitAddCircle}
    (hx : Function.Injective x) {r N : ℕ} (hr : 2 ≤ r) (hN : 1 ≤ N) {ρ η : ℝ}
    (hη0 : 0 < η) (hρ : ∀ᶠ n in Filter.atTop, blockRatio x r n ≤ ρ)
    (hR : ∀ n, N ≤ n → blockRatio x r n ≤ ρ) {k : ℕ}
    (hk : k ∈ Finset.Ico N (epochEnd x hx r N hr hN hη0 hρ - 1))
    (hslow : ¬ isFastStep x r η k) :
    ∀ t ∈ Finset.Ico (k + 1) (epochEnd x hx r N hr hN hη0 hρ - 1), ∀ j : Fin (2 * r),
      shiftedPt x t ∉ markedInterval x hx r (hN.trans (Finset.mem_Ico.mp hk).1) j := by
  classical
  set Nplus := epochEnd x hx r N hr hN hη0 hρ
  have hk_mem := Finset.mem_Ico.mp hk
  have hk1 : 1 ≤ k := hN.trans hk_mem.1
  have hslow' : (1 - η) * maxBlockSum x r k ≤ maxBlockSum x r (k + 1) :=
    not_lt.mp hslow
  intro t ht j hj_mem
  have ht_mem := Finset.mem_Ico.mp ht
  let P : ℕ → Prop := fun u ↦
    k + 1 ≤ u ∧ u < Nplus - 1 ∧ ∃ j' : Fin (2 * r), shiftedPt x u ∈ markedInterval x hx r hk1 j'
  have hex : ∃ u, P u := ⟨t, ht_mem.1, ht_mem.2, j, hj_mem⟩
  let t₀ := Nat.find hex
  have ht₀_spec := Nat.find_spec hex
  have hfirst : ∀ u ∈ Finset.Ico (k + 1) t₀, ∀ j' : Fin (2 * r),
      shiftedPt x u ∉ markedInterval x hx r hk1 j' := by
    intro u hu j' hj'
    have hu_mem := Finset.mem_Ico.mp hu
    exact Nat.find_min hex hu_mem.2 ⟨hu_mem.1, hu_mem.2.trans ht₀_spec.2.1, j', hj'⟩
  have hdrop := maxBlockSum_succ_le_releaseFactor_of_first_marked_split hx hr hk1 ht₀_spec.1
    hslow' (hR (k + 1) (by omega)) (hR (t₀ + 1) (by omega)) ht₀_spec.2.2 hfirst
  have hβ_nonneg : 0 ≤ releaseFactor r η ρ :=
    (releaseFactor_pos_of_eventually_blockRatio_le hx hr hη0 hρ).le
  have hM_le : maxBlockSum x r k ≤ maxBlockSum x r N :=
    maxBlockSum_le_of_le hx r hN hk_mem.1
  have hbad : maxBlockSum x r (t₀ + 1) ≤ releaseFactor r η ρ * maxBlockSum x r N :=
    hdrop.trans (mul_le_mul_of_nonneg_left hM_le hβ_nonneg)
  have hlt_lt : N < t₀ + 1 := by omega
  have hlt_end : t₀ + 1 < Nplus := by omega
  exact (not_le_of_gt (lt_maxBlockSum_of_lt_epochEnd hx hr hN hη0 hρ hlt_lt hlt_end)) hbad

/-! ### Ancestor Tracking and Bad Slow-Step Potential -/

private def anc (x : ℕ → UnitAddCircle) (hx : Function.Injective x) {N t : ℕ}
    (hN : 1 ≤ N) (ht : N ≤ t) (j : Fin t) : ZMod N :=
  ((ancestorIdx x hx hN ht j).val : ZMod N)

private theorem anc_self {x : ℕ → UnitAddCircle} (hx : Function.Injective x) {N : ℕ}
    (hN : 1 ≤ N) (j : Fin N) : anc x hx hN le_rfl j = (j.val : ZMod N) := by
  rw [anc, ← eq_ancestorIdx_of_subset hx hN le_rfl Set.Subset.rfl]

private theorem anc_succ_castSucc_of_lt {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {N t : ℕ} (hN : 1 ≤ N) (ht : N ≤ t) {j : Fin t}
    (hj : j < splitIdx x hx t (hN.trans ht)) :
    anc x hx hN (Nat.le_succ_of_le ht) j.castSucc = anc x hx hN ht j := by
  have heq := eq_ancestorIdx_of_subset hx hN (Nat.le_succ_of_le ht) (by
    rw [shiftedInterval_succ_castSucc_of_lt hx (hN.trans ht) hj]
    exact shiftedInterval_subset_ancestorIdx hx hN ht j)
  rw [anc, anc, ← heq]

private theorem anc_succ_succ_of_gt {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {N t : ℕ} (hN : 1 ≤ N) (ht : N ≤ t) {j : Fin t}
    (hj : splitIdx x hx t (hN.trans ht) < j) :
    anc x hx hN (Nat.le_succ_of_le ht) j.succ = anc x hx hN ht j := by
  have heq := eq_ancestorIdx_of_subset hx hN (Nat.le_succ_of_le ht) (by
    rw [shiftedInterval_succ_succ_of_gt hx (hN.trans ht) hj]
    exact shiftedInterval_subset_ancestorIdx hx hN ht j)
  rw [anc, anc, ← heq]

private theorem anc_succ_split_castSucc {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {N t : ℕ} (hN : 1 ≤ N) (ht : N ≤ t) :
    anc x hx hN (Nat.le_succ_of_le ht) (splitIdx x hx t (hN.trans ht)).castSucc =
      anc x hx hN ht (splitIdx x hx t (hN.trans ht)) := by
  have hunion := shiftedInterval_splitIdx_eq_union hx (hN.trans ht)
  have heq := eq_ancestorIdx_of_subset hx hN (Nat.le_succ_of_le ht)
    ((Set.subset_union_left.trans hunion.symm.subset).trans
      (shiftedInterval_subset_ancestorIdx hx hN ht _))
  rw [anc, anc, ← heq]

private theorem anc_succ_split_succ {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {N t : ℕ} (hN : 1 ≤ N) (ht : N ≤ t) :
    anc x hx hN (Nat.le_succ_of_le ht) (splitIdx x hx t (hN.trans ht)).succ =
      anc x hx hN ht (splitIdx x hx t (hN.trans ht)) := by
  have hunion := shiftedInterval_splitIdx_eq_union hx (hN.trans ht)
  have heq := eq_ancestorIdx_of_subset hx hN (Nat.le_succ_of_le ht)
    ((Set.subset_union_right.trans hunion.symm.subset).trans
      (shiftedInterval_subset_ancestorIdx hx hN ht _))
  rw [anc, anc, ← heq]

private def splitAnc (x : ℕ → UnitAddCircle) (hx : Function.Injective x) {N : ℕ}
    (hN : 1 ≤ N) (k : ℕ) : ZMod N :=
  if hk : N ≤ k then anc x hx hN hk (splitIdx x hx k (hN.trans hk)) else 0

private theorem splitAnc_of_le {x : ℕ → UnitAddCircle} (hx : Function.Injective x) {N k : ℕ}
    (hN : 1 ≤ N) (hk : N ≤ k) :
    splitAnc x hx hN k = anc x hx hN hk (splitIdx x hx k (hN.trans hk)) := by
  rw [splitAnc, dite_eq_left_of_eq_true (eq_true hk)]

private def stepMap {t : ℕ} (s j : Fin t) : Fin (t + 1) :=
  if j < s then j.castSucc else j.succ

private theorem stepMap_surj_ne {t : ℕ} (s : Fin t) {u : Fin (t + 1)} (hu1 : u ≠ s.castSucc)
    (hu2 : u ≠ s.succ) : ∃ j : Fin t, j ≠ s ∧ stepMap s j = u := by
  rcases lt_trichotomy u.val s.val with hlt | heq | hgt
  · refine ⟨⟨u.val, hlt.trans s.isLt⟩, fun h ↦ hu1 (congrArg Fin.castSucc h), ?_⟩
    dsimp [stepMap]
    exact ite_eq_left_iff.mpr (fun h ↦ absurd (show (⟨u.val, _⟩ : Fin t) < s from hlt) h)
  · exact (hu1 (Fin.ext heq)).elim
  · have hgt1 : s.val + 1 < u.val := by
      have hne : u.val ≠ s.val + 1 := fun h ↦ hu2 (Fin.ext h); omega
    refine ⟨⟨u.val - 1, by omega⟩, fun h ↦ ?_, ?_⟩
    · have hval : u.val - 1 = s.val := congrArg Fin.val h
      omega
    · dsimp [stepMap]
      have hnot : ¬ (⟨u.val - 1, by omega⟩ : Fin t) < s := by
        change ¬ u.val - 1 < s.val; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
      ext; dsimp; omega

private def activeSet (x : ℕ → UnitAddCircle) (hx : Function.Injective x)
    {N : ℕ} (M t : ℕ) (hN : 1 ≤ N) (ht : N ≤ t) (Bad : Finset (ZMod N)) : Finset (Fin t) := by
  classical
  exact Finset.univ.filter fun j : Fin t ↦ anc x hx hN ht j ∈ Bad ∧
    ∃ m ∈ Finset.Ico t M, shiftedPt x m ∈ shiftedInterval x hx t j

private theorem mem_activeSet_iff {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {N M t : ℕ} (hN : 1 ≤ N) (ht : N ≤ t) (Bad : Finset (ZMod N)) (j : Fin t) :
    j ∈ activeSet x hx M t hN ht Bad ↔
      anc x hx hN ht j ∈ Bad ∧
        ∃ m ∈ Finset.Ico t M, shiftedPt x m ∈ shiftedInterval x hx t j := by
  classical
  rw [activeSet, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ j)

private theorem activeSet_card_congr {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {N M t₁ t₂ : ℕ} (hteq : t₁ = t₂) (hN : 1 ≤ N) (ht1 : N ≤ t₁) (ht2 : N ≤ t₂)
    (Bad : Finset (ZMod N)) :
    (activeSet x hx M t₁ hN ht1 Bad).card = (activeSet x hx M t₂ hN ht2 Bad).card := by
  subst hteq
  rfl

private theorem activeSet_step_subset {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {N M t : ℕ} (hN : 1 ≤ N) (ht : N ≤ t) (Bad : Finset (ZMod N)) :
    let s := splitIdx x hx t (hN.trans ht)
    activeSet x hx M (t + 1) hN (Nat.le_succ_of_le ht) Bad ⊆
      ((activeSet x hx M t hN ht Bad).erase s).image (stepMap s) ∪
        ({s.castSucc, s.succ} : Finset (Fin (t + 1))).filter
          (fun u ↦ u ∈ activeSet x hx M (t + 1) hN (Nat.le_succ_of_le ht) Bad) := by
  intro s u hu
  by_cases hcs : u = s.castSucc ∨ u = s.succ
  · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, hu⟩)
    rcases hcs with rfl | rfl <;> simp
  · push Not at hcs
    obtain ⟨j, hjs, rfl⟩ := stepMap_surj_ne s hcs.1 hcs.2
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hjs, ?_⟩, rfl⟩)
    rw [mem_activeSet_iff] at hu ⊢
    rcases lt_or_gt_of_ne hjs with hj | hj
    · have hmap : stepMap s j = j.castSucc := by
        dsimp [stepMap]; exact ite_eq_left_iff.mpr (fun h ↦ absurd hj h)
      rw [hmap, anc_succ_castSucc_of_lt hx hN ht hj,
        shiftedInterval_succ_castSucc_of_lt hx (hN.trans ht) hj] at hu
      exact ⟨hu.1, let ⟨m, hm, hmem⟩ := hu.2;
        ⟨m, Finset.Ico_subset_Ico_left (Nat.le_succ t) hm, hmem⟩⟩
    · have hnot : ¬ j < s := not_lt.mpr hj.le
      have hmap : stepMap s j = j.succ := by
        dsimp [stepMap]; exact ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)
      rw [hmap, anc_succ_succ_of_gt hx hN ht hj,
        shiftedInterval_succ_succ_of_gt hx (hN.trans ht) hj] at hu
      exact ⟨hu.1, let ⟨m, hm, hmem⟩ := hu.2;
        ⟨m, Finset.Ico_subset_Ico_left (Nat.le_succ t) hm, hmem⟩⟩

private theorem slowBadSteps_card_le {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {r N : ℕ} (hr : 2 ≤ r) (hN : 1 ≤ N) [NeZero N] {ρ η : ℝ} (hη0 : 0 < η)
    (hρ : ∀ᶠ n in Filter.atTop, blockRatio x r n ≤ ρ)
    (hR : ∀ n, N ≤ n → blockRatio x r n ≤ ρ)
    (fast slowBad : Finset ℕ)
    (hfast_iff : ∀ k, k ∈ fast ↔ k ∈ Finset.Ico N (epochEnd x hx r N hr hN hη0 hρ - 1) ∧
      isFastStep x r η k)
    (hsb_iff : ∀ k, k ∈ slowBad ↔ k ∈ Finset.Ico N (epochEnd x hx r N hr hN hη0 hρ - 1) ∧
      ¬ isFastStep x r η k ∧
        splitAnc x hx hN k ∈ Finset.univ.filter (fun z : ZMod N ↦
          ∃ f ∈ fast.image (splitAnc x hx hN), ZMod.cyclicDist z f ≤ r)) :
    slowBad.card ≤ (2 * r + 3) * fast.card := by
  set Nplus := epochEnd x hx r N hr hN hη0 hρ
  let F := fast.image (splitAnc x hx hN)
  let Bad : Finset (ZMod N) := Finset.univ.filter (fun z : ZMod N ↦
    ∃ f ∈ F, ZMod.cyclicDist z f ≤ r)
  have hBad_card : Bad.card ≤ (2 * r + 2) * fast.card := by
    have hsub : Bad ⊆ F.biUnion (fun f ↦
        Finset.univ.filter (fun z : ZMod N ↦ ZMod.cyclicDist z f ≤ r)) := by
      intro z hz; rw [Finset.mem_filter] at hz; obtain ⟨f, hf, hdist⟩ := hz.2
      exact Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hdist⟩⟩
    calc Bad.card
        ≤ (F.biUnion (fun f ↦
            Finset.univ.filter (fun z : ZMod N ↦ ZMod.cyclicDist z f ≤ r))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ f ∈ F, (Finset.univ.filter (fun z : ZMod N ↦ ZMod.cyclicDist z f ≤ r)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _f ∈ F, (2 * r + 2) := Finset.sum_le_sum fun f _ ↦ card_cyclicBall_le f r
      _ = F.card * (2 * r + 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ fast.card * (2 * r + 2) := Nat.mul_le_mul_right _ Finset.card_image_le
      _ = (2 * r + 2) * fast.card := Nat.mul_comm _ _
  have hact_N : (activeSet x hx (Nplus - 1) N hN le_rfl Bad).card ≤ Bad.card := by
    let g : Fin N → ZMod N := fun j ↦ (j.val : ZMod N)
    have hinj : Function.Injective g := fun j₁ j₂ hj ↦ by
      have hval := congrArg ZMod.val hj
      rw [ZMod.val_natCast_of_lt j₁.isLt, ZMod.val_natCast_of_lt j₂.isLt] at hval
      exact Fin.ext hval
    have hsub : (activeSet x hx (Nplus - 1) N hN le_rfl Bad).image g ⊆ Bad := by
      intro z hz; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
      rw [mem_activeSet_iff, anc_self] at hj; exact hj.1
    rw [← Finset.card_image_of_injective _ hinj]; exact Finset.card_le_card hsub
  have hstep : ∀ {t : ℕ} (ht : N ≤ t) (ht_lt : t < Nplus - 1),
      (activeSet x hx (Nplus - 1) (t + 1) hN (Nat.le_succ_of_le ht) Bad).card +
        (if t ∈ slowBad then 1 else 0) ≤
      (activeSet x hx (Nplus - 1) t hN ht Bad).card + (if t ∈ fast then 1 else 0) := by
    intro t ht ht_lt
    let s := splitIdx x hx t (hN.trans ht)
    have hsub := activeSet_step_subset hx (M := Nplus - 1) hN ht Bad
    have hcard_le : (activeSet x hx (Nplus - 1) (t + 1) hN (Nat.le_succ_of_le ht) Bad).card ≤
        ((activeSet x hx (Nplus - 1) t hN ht Bad).erase s).card +
          (({s.castSucc, s.succ} : Finset (Fin (t + 1))).filter
            (fun u ↦ u ∈ activeSet x hx (Nplus - 1) (t + 1) hN
              (Nat.le_succ_of_le ht) Bad)).card :=
      (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le le_rfl))
    have hpair_zero : s.castSucc ∉
          activeSet x hx (Nplus - 1) (t + 1) hN (Nat.le_succ_of_le ht) Bad →
        s.succ ∉ activeSet x hx (Nplus - 1) (t + 1) hN (Nat.le_succ_of_le ht) Bad →
        (({s.castSucc, s.succ} : Finset (Fin (t + 1))).filter
          (fun u ↦ u ∈ activeSet x hx (Nplus - 1) (t + 1) hN
            (Nat.le_succ_of_le ht) Bad)).card = 0 := by
      intro h1 h2
      rw [Finset.filter_eq_empty_iff.mpr (by
        rintro u hu hmem
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact h1 hmem
        · rw [Finset.mem_singleton.mp hu'] at hmem; exact h2 hmem), Finset.card_empty]
    have ht_Ico : t ∈ Finset.Ico N (Nplus - 1) := Finset.mem_Ico.mpr ⟨ht, ht_lt⟩
    by_cases hBad_s : splitAnc x hx hN t ∈ Bad
    · have hs_mem : s ∈ activeSet x hx (Nplus - 1) t hN ht Bad := by
        rw [mem_activeSet_iff]
        refine ⟨?_, t, Finset.mem_Ico.mpr ⟨le_rfl, ht_lt⟩,
          shiftedPt_mem_shiftedInterval_splitIdx hx (hN.trans ht)⟩
        rwa [← splitAnc_of_le hx hN ht]
      have herase : ((activeSet x hx (Nplus - 1) t hN ht Bad).erase s).card + 1 =
          (activeSet x hx (Nplus - 1) t hN ht Bad).card := Finset.card_erase_add_one hs_mem
      by_cases hfast : isFastStep x r η t
      · have htf : t ∈ fast := (hfast_iff t).mpr ⟨ht_Ico, hfast⟩
        have htsb : t ∉ slowBad := fun h ↦ ((hsb_iff t).mp h).2.1 hfast
        have hfilt : (({s.castSucc, s.succ} : Finset (Fin (t + 1))).filter
            (fun u ↦ u ∈ activeSet x hx (Nplus - 1) (t + 1) hN
              (Nat.le_succ_of_le ht) Bad)).card ≤ 2 :=
          (Finset.card_filter_le _ _).trans Finset.card_le_two
        split_ifs; omega
      · have htf : t ∉ fast := fun h ↦ hfast ((hfast_iff t).mp h).2
        have htsb : t ∈ slowBad := (hsb_iff t).mpr ⟨ht_Ico, hfast, hBad_s⟩
        have hprot := not_mem_markedInterval_of_slow hx hr hN hη0 hρ hR ht_Ico hfast
        have hcast_not : s.castSucc ∉
            activeSet x hx (Nplus - 1) (t + 1) hN (Nat.le_succ_of_le ht) Bad := by
          rw [mem_activeSet_iff]; rintro ⟨_, m, hm, hm_mem⟩
          rw [← markedGapIdx_left_split hx (by omega : 1 ≤ r) (hN.trans ht),
            ← markedInterval_def] at hm_mem
          exact hprot m hm ⟨r - 1, by omega⟩ hm_mem
        have hsucc_not : s.succ ∉
            activeSet x hx (Nplus - 1) (t + 1) hN (Nat.le_succ_of_le ht) Bad := by
          rw [mem_activeSet_iff]; rintro ⟨_, m, hm, hm_mem⟩
          rw [← markedGapIdx_right_split hx (by omega : 1 ≤ r) (hN.trans ht),
            ← markedInterval_def] at hm_mem
          exact hprot m hm ⟨r, by omega⟩ hm_mem
        rw [hpair_zero hcast_not hsucc_not] at hcard_le; split_ifs; omega
    · have htf : t ∉ fast := by
        intro h; apply hBad_s; rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, splitAnc x hx hN t, Finset.mem_image_of_mem _ h, ?_⟩
        rw [ZMod.cyclicDist_self]; exact Nat.zero_le r
      have htsb : t ∉ slowBad := fun h ↦ hBad_s ((hsb_iff t).mp h).2.2
      have hcast_not : s.castSucc ∉
          activeSet x hx (Nplus - 1) (t + 1) hN (Nat.le_succ_of_le ht) Bad := by
        rw [mem_activeSet_iff]; rintro ⟨hanc, _⟩
        rw [anc_succ_split_castSucc hx hN ht, ← splitAnc_of_le hx hN ht] at hanc; exact hBad_s hanc
      have hsucc_not : s.succ ∉
          activeSet x hx (Nplus - 1) (t + 1) hN (Nat.le_succ_of_le ht) Bad := by
        rw [mem_activeSet_iff]; rintro ⟨hanc, _⟩
        rw [anc_succ_split_succ hx hN ht, ← splitAnc_of_le hx hN ht] at hanc; exact hBad_s hanc
      rw [hpair_zero hcast_not hsucc_not] at hcard_le
      have herase_le : ((activeSet x hx (Nplus - 1) t hN ht Bad).erase s).card ≤
          (activeSet x hx (Nplus - 1) t hN ht Bad).card := Finset.card_erase_le
      split_ifs; omega
  have htele : ∀ d : ℕ, (hd : N + d ≤ Nplus - 1) →
      (activeSet x hx (Nplus - 1) (N + d) hN (Nat.le_add_right N d) Bad).card +
        (slowBad ∩ Finset.Ico N (N + d)).card ≤
      (activeSet x hx (Nplus - 1) N hN le_rfl Bad).card +
        (fast ∩ Finset.Ico N (N + d)).card := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have hih := ih (by omega : N + d ≤ Nplus - 1)
      have hst := hstep (Nat.le_add_right N d) (by omega : N + d < Nplus - 1)
      have hact_eq := activeSet_card_congr hx (M := Nplus - 1)
        (show N + (d + 1) = (N + d) + 1 by omega) hN (Nat.le_add_right N (d + 1))
        (Nat.le_succ_of_le (Nat.le_add_right N d)) Bad
      have h1 := card_inter_Ico_succ slowBad (Nat.le_add_right N d)
      have h2 := card_inter_Ico_succ fast (Nat.le_add_right N d)
      rw [Nat.add_assoc] at h1 h2
      rw [hact_eq, h1, h2]
      omega
  have hlt_Nplus : N < Nplus := lt_epochEnd hx hr hN hη0 hρ
  have hfinal := htele (Nplus - 1 - N) (by omega)
  have hsum_end : N + (Nplus - 1 - N) = Nplus - 1 := by omega
  have hact_end : activeSet x hx (Nplus - 1) (N + (Nplus - 1 - N)) hN
      (Nat.le_add_right N (Nplus - 1 - N)) Bad = ∅ := by
    ext u
    simp only [mem_activeSet_iff, Finset.notMem_empty, iff_false, not_and]
    rintro _ ⟨m, hm, _⟩
    rw [hsum_end, Finset.Ico_self] at hm
    exact Finset.notMem_empty m hm
  have hsb_inter : slowBad ∩ Finset.Ico N (N + (Nplus - 1 - N)) = slowBad := by
    rw [hsum_end]
    exact Finset.inter_eq_left.mpr fun k hk ↦ ((hsb_iff k).mp hk).1
  have hf_inter : fast ∩ Finset.Ico N (N + (Nplus - 1 - N)) = fast := by
    rw [hsum_end]
    exact Finset.inter_eq_left.mpr fun k hk ↦ ((hfast_iff k).mp hk).1
  rw [hact_end, Finset.card_empty, Nat.zero_add, hsb_inter, hf_inter] at hfinal
  calc slowBad.card
      ≤ (activeSet x hx (Nplus - 1) N hN le_rfl Bad).card + fast.card := by omega
    _ ≤ (2 * r + 2) * fast.card + fast.card :=
        Nat.add_le_add_right (hact_N.trans hBad_card) _
    _ = (2 * r + 3) * fast.card := by ring

/-! ### Good Slow Steps via Cyclic Arcs -/

private theorem slowGoodSteps_dist_ge {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {r N : ℕ} (hr : 2 ≤ r) (hrN : r ≤ N) (hN : 1 ≤ N) [NeZero N] {ρ η : ℝ} (hη0 : 0 < η)
    (hρ : ∀ᶠ n in Filter.atTop, blockRatio x r n ≤ ρ)
    (hR : ∀ n, N ≤ n → blockRatio x r n ≤ ρ)
    (fast slowGood : Finset ℕ)
    (hfast_iff : ∀ k, k ∈ fast ↔ k ∈ Finset.Ico N (epochEnd x hx r N hr hN hη0 hρ - 1) ∧
      isFastStep x r η k)
    (hsg_iff : ∀ k, k ∈ slowGood ↔ k ∈ Finset.Ico N (epochEnd x hx r N hr hN hη0 hρ - 1) ∧
      ¬ isFastStep x r η k ∧
        splitAnc x hx hN k ∉ Finset.univ.filter (fun z : ZMod N ↦
          ∃ f ∈ fast.image (splitAnc x hx hN), ZMod.cyclicDist z f ≤ r)) :
    ∀ k₁ ∈ slowGood, ∀ k₂ ∈ slowGood, k₁ ≠ k₂ →
      r ≤ ZMod.cyclicDist (splitAnc x hx hN k₁) (splitAnc x hx hN k₂) := by
  classical
  set Nplus := epochEnd x hx r N hr hN hη0 hρ
  let F := fast.image (splitAnc x hx hN)
  let Bad : Finset (ZMod N) := Finset.univ.filter (fun z : ZMod N ↦
    ∃ f ∈ F, ZMod.cyclicDist z f ≤ r)
  have : Fact (1 < N) := ⟨by omega⟩
  intro k₁ hk₁ k₂ hk₂ hne
  by_contra hlt_dist
  have hspan_le :
      ZMod.cyclicSpan ({splitAnc x hx hN k₁, splitAnc x hx hN k₂} : Finset (ZMod N)) ≤ r - 1 := by
    rw [ZMod.cyclicSpan_pair]; omega
  obtain ⟨a₀, ha₀⟩ := ZMod.cyclicSpan_le_iff.mp hspan_le
  set d₁ := (splitAnc x hx hN k₁ - a₀).val
  set d₂ := (splitAnc x hx hN k₂ - a₀).val
  have hd₁ : d₁ ≤ r - 1 := ha₀ _ (Finset.mem_insert_self _ _)
  have hd₂ : d₂ ≤ r - 1 := ha₀ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have ha₁_eq : splitAnc x hx hN k₁ = a₀ + (d₁ : ZMod N) := by
    dsimp [d₁]; rw [ZMod.natCast_zmod_val, add_sub_cancel]
  have ha₂_eq : splitAnc x hx hN k₂ = a₀ + (d₂ : ZMod N) := by
    dsimp [d₂]; rw [ZMod.natCast_zmod_val, add_sub_cancel]
  set d_max := max d₁ d₂
  have hd_max : d_max ≤ r - 1 := max_le hd₁ hd₂
  let A : Finset (ZMod N) := (Finset.range (d_max + 1)).image (fun d : ℕ ↦ a₀ + (d : ZMod N))
  have ha₁_mem : splitAnc x hx hN k₁ ∈ A :=
    Finset.mem_image.mpr ⟨d₁, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _)),
      ha₁_eq.symm⟩
  have ha₂_mem : splitAnc x hx hN k₂ ∈ A :=
    Finset.mem_image.mpr ⟨d₂, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _)),
      ha₂_eq.symm⟩
  have hA_not_F : ∀ L ∈ A, L ∉ F := by
    intro L hL hLF
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hL
    have hd_le : d ≤ r - 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)).trans hd_max
    have hdist_r : ZMod.cyclicDist (splitAnc x hx hN k₁) (a₀ + (d : ZMod N)) ≤ r := by
      rw [ZMod.cyclicDist_le_iff, ha₁_eq]
      rcases le_total d d₁ with hdd₁ | hd₁d
      · left; rw [show a₀ + (d₁ : ZMod N) - (a₀ + (d : ZMod N)) = ((d₁ - d : ℕ) : ZMod N) by
          rw [Nat.cast_sub hdd₁]; ring, ZMod.val_natCast_of_lt (by omega)]; omega
      · right; rw [show a₀ + (d : ZMod N) - (a₀ + (d₁ : ZMod N)) = ((d - d₁ : ℕ) : ZMod N) by
          rw [Nat.cast_sub hd₁d]; ring, ZMod.val_natCast_of_lt (by omega)]; omega
    exact ((hsg_iff k₁).mp hk₁).2.2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₀ + (d : ZMod N), hLF, hdist_r⟩)
  let K_A := (Finset.Ico N (Nplus - 1)).filter (fun t ↦ splitAnc x hx hN t ∈ A)
  have hk₁_KA : k₁ ∈ K_A := Finset.mem_filter.mpr ⟨((hsg_iff k₁).mp hk₁).1, ha₁_mem⟩
  have hk₂_KA : k₂ ∈ K_A := Finset.mem_filter.mpr ⟨((hsg_iff k₂).mp hk₂).1, ha₂_mem⟩
  set k := K_A.min' ⟨k₁, hk₁_KA⟩
  have hk_KA : k ∈ K_A := Finset.min'_mem K_A ⟨k₁, hk₁_KA⟩
  have hk_Ico : k ∈ Finset.Ico N (Nplus - 1) := (Finset.mem_filter.mp hk_KA).1
  have hk_mem_A : splitAnc x hx hN k ∈ A := (Finset.mem_filter.mp hk_KA).2
  have hk_slow : ¬ isFastStep x r η k := fun hfast ↦
    hA_not_F _ hk_mem_A (Finset.mem_image_of_mem _ ((hfast_iff k).mpr ⟨hk_Ico, hfast⟩))
  obtain ⟨m, hm_sg, hkm, dm, hdm_le, hm_eq⟩ : ∃ m ∈ slowGood, k < m ∧ ∃ dm ≤ d_max,
      splitAnc x hx hN m = a₀ + (dm : ZMod N) := by
    by_cases hkk₁ : k = k₁
    · exact ⟨k₂, hk₂, by have := Finset.min'_le K_A k₂ hk₂_KA; omega, d₂, le_max_right _ _, ha₂_eq⟩
    · exact ⟨k₁, hk₁, by have := Finset.min'_le K_A k₁ hk₁_KA; omega, d₁, le_max_left _ _, ha₁_eq⟩
  obtain ⟨dk, hdk_range, hdk_eq⟩ := Finset.mem_image.mp hk_mem_A
  have hdk : dk ≤ d_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp hdk_range)
  have hk_ge_N : N ≤ k := (Finset.mem_Ico.mp hk_Ico).1
  have hk_pos : 1 ≤ k := hN.trans hk_ge_N
  have hm_Ico : m ∈ Finset.Ico N (Nplus - 1) := ((hsg_iff m).mp hm_sg).1
  have hm_ge_N : N ≤ m := (Finset.mem_Ico.mp hm_Ico).1
  have hm_pos : 1 ≤ m := hN.trans hm_ge_N
  let I : ℕ → Fin N := fun d ↦ ⟨(a₀ + (d : ZMod N)).val, ZMod.val_lt _⟩
  have huntouched : ∀ d ≤ d_max, ∀ t ∈ Finset.Ico N k,
      shiftedPt x t ∉ shiftedInterval x hx N (I d) := by
    intro d hd t ht hmem
    have ht_mem := Finset.mem_Ico.mp ht
    have hanc_eq : ancestorIdx x hx hN ht_mem.1 (splitIdx x hx t (hN.trans ht_mem.1)) = I d := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwise_disjoint_shiftedInterval hx N hne)
        (shiftedInterval_subset_ancestorIdx hx hN ht_mem.1 _
          (shiftedPt_mem_shiftedInterval_splitIdx hx (hN.trans ht_mem.1))) hmem
    have hsplit_eq : splitAnc x hx hN t = a₀ + (d : ZMod N) := by
      rw [splitAnc_of_le hx hN ht_mem.1, anc, hanc_eq]; dsimp [I]; exact ZMod.natCast_zmod_val _
    have := Finset.min'_le K_A t (Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨ht_mem.1, ht_mem.2.trans (Finset.mem_Ico.mp hk_Ico).2⟩,
        hsplit_eq ▸ Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr (Nat.lt_succ_of_le hd), rfl⟩⟩)
    omega
  have hsurv_ex : ∀ d, d ≤ d_max →
      ∃! j : Fin k, shiftedInterval x hx k j = shiftedInterval x hx N (I d) := fun d hd ↦
    existsUnique_intact_shiftedInterval_of_disjoint hx hk_ge_N (I d) (huntouched d hd)
  let surv : ℕ → Fin k := fun d ↦
    if hd : d ≤ d_max then Classical.choose (hsurv_ex d hd) else ⟨0, hk_pos⟩
  have hsurv : ∀ {d : ℕ} (hd : d ≤ d_max),
      shiftedInterval x hx k (surv d) = shiftedInterval x hx N (I d) := fun {d} hd ↦ by
    dsimp [surv]; rw [dite_eq_left_of_eq_true (eq_true hd)]
    exact (Classical.choose_spec (hsurv_ex d hd)).1
  have hsurv_val : ∀ d, d ≤ d_max → (surv d).val = ((surv 0).val + d) % k := by
    intro d; induction d with
    | zero => intro _; rw [Nat.add_zero, Nat.mod_eq_of_lt (surv 0).isLt]
    | succ d ih =>
      intro hd
      have hsucc_I : I (d + 1) = ⟨((I d).val + 1) % N, Nat.mod_lt _ hN⟩ := by
        ext; dsimp [I]; rw [Nat.cast_add, ← add_assoc, Nat.cast_one, ZMod.val_add, ZMod.val_one]
      rw [intact_cyclic_succ_of_shiftedInterval_eq hx hN hk_ge_N
          (hsurv (Nat.le_of_succ_le hd)) (by rw [hsurv hd, hsucc_I]),
        ih (Nat.le_of_succ_le hd), Nat.mod_add_mod, Nat.add_assoc]
  have hanc_eq : ∀ {t : ℕ} (ht : N ≤ t) (ht1 : 1 ≤ t) {d : ℕ},
      splitAnc x hx hN t = a₀ + (d : ZMod N) →
      ancestorIdx x hx hN ht (splitIdx x hx t ht1) = I d := by
    intro t ht ht1 d hd; ext
    have hcast_z : anc x hx hN ht (splitIdx x hx t ht1) = ((I d).val : ZMod N) := by
      rw [← splitAnc_of_le hx hN ht, hd]; dsimp [I]; rw [ZMod.natCast_zmod_val]
    have hcast := congrArg ZMod.val hcast_z; dsimp [anc] at hcast
    rwa [ZMod.val_natCast_of_lt (ancestorIdx x hx hN ht _).isLt,
      ZMod.val_natCast_of_lt (I d).isLt] at hcast
  let s := splitIdx x hx k hk_pos
  have hs_eq : surv dk = s := by
    have hsub : shiftedInterval x hx k s ⊆ shiftedInterval x hx k (surv dk) := by
      rw [hsurv hdk, ← hanc_eq hk_ge_N hk_pos hdk_eq.symm]
      exact shiftedInterval_subset_ancestorIdx hx hN hk_ge_N s
    obtain ⟨y, hy⟩ := shiftedInterval_nonempty hx s
    by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_shiftedInterval hx k (Ne.symm hne)) hy (hsub hy)
  have hm_mem : shiftedPt x m ∈ shiftedInterval x hx k (surv dm) := by
    rw [hsurv hdm_le, ← hanc_eq hm_ge_N hm_pos hm_eq]
    exact shiftedInterval_subset_ancestorIdx hx hN hm_ge_N _
      (shiftedPt_mem_shiftedInterval_splitIdx hx hm_pos)
  have hm_marked : ∃ j₀ : Fin (2 * r), shiftedPt x m ∈ markedInterval x hx r hk_pos j₀ := by
    have hs_val : s.val = ((surv 0).val + dk) % k := by rw [← hs_eq, hsurv_val dk hdk]
    have hmd_val : (surv dm).val = ((surv 0).val + dm) % k := hsurv_val dm hdm_le
    have hmul_le : r - 1 ≤ r * (k + 1) :=
      le_trans (Nat.sub_le r 1) (Nat.le_mul_of_pos_right r (Nat.succ_pos k))
    rcases lt_trichotomy dm dk with hmlt | hmeq | hmgt
    · let δ := dk - dm
      have hs_rot : s.val = ((surv dm).val + δ) % k := by
        rw [hs_val, hmd_val, Nat.mod_add_mod]; congr 1; omega
      let j₀ : Fin (2 * r) := ⟨r - 1 - δ, by omega⟩
      refine ⟨j₀, ?_⟩
      by_cases hsum : (surv dm).val + δ < k
      · have hs_eq_add : s.val = (surv dm).val + δ := by rw [hs_rot, Nat.mod_eq_of_lt hsum]
        have hlt_s : surv dm < s := by change (surv dm).val < s.val; omega
        have hj₀ : markedGapIdx x hx r hk_pos j₀ = (surv dm).castSucc := by
          ext; rw [markedGapIdx_def]; dsimp [j₀, s]
          rw [show s.val + (r * (k + 1) - (r - 1)) + (r - 1 - δ) =
              (surv dm).val + r * (k + 1) by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ((surv dm).isLt.trans (by omega))]
        rw [markedInterval_def, hj₀, shiftedInterval_succ_castSucc_of_lt hx hk_pos hlt_s]
        exact hm_mem
      · have hs_eq_sub : s.val = (surv dm).val + δ - k := by
          rw [hs_rot]; exact mod_eq_sub_of_ge_of_lt_two (not_lt.mp hsum) (by omega)
        have hs_lt : s < surv dm := by change s.val < (surv dm).val; omega
        have hj₀ : markedGapIdx x hx r hk_pos j₀ = (surv dm).succ := by
          ext; rw [markedGapIdx_def]; dsimp [j₀, s]
          have hmul : r * (k + 1) = (r - 1) * (k + 1) + (k + 1) := by
            have hr1 : r = (r - 1) + 1 := by omega
            nth_rw 1 [hr1]; rw [Nat.add_mul, Nat.one_mul]
          rw [show s.val + (r * (k + 1) - (r - 1)) + (r - 1 - δ) =
              ((surv dm).val + 1) + (r - 1) * (k + 1) by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.add_lt_add_right (surv dm).isLt 1)]
        rw [markedInterval_def, hj₀, shiftedInterval_succ_succ_of_gt hx hk_pos hs_lt]
        exact hm_mem
    · have hsurv_eq : surv dm = s := by ext; rw [hmd_val, hs_val, hmeq]
      rw [hsurv_eq, shiftedInterval_splitIdx_eq_union hx hk_pos] at hm_mem
      rcases hm_mem with hleft | hright
      · refine ⟨⟨r - 1, by omega⟩, ?_⟩
        rw [markedInterval_def, markedGapIdx_left_split hx (by omega : 1 ≤ r) hk_pos]; exact hleft
      · refine ⟨⟨r, by omega⟩, ?_⟩
        rw [markedInterval_def, markedGapIdx_right_split hx (by omega : 1 ≤ r) hk_pos]; exact hright
    · let δ := dm - dk
      have hmd_rot : (surv dm).val = (s.val + δ) % k := by
        rw [hmd_val, hs_val, Nat.mod_add_mod]; congr 1; omega
      let j₀ : Fin (2 * r) := ⟨r + δ, by omega⟩
      refine ⟨j₀, ?_⟩
      by_cases hsum : s.val + δ < k
      · have hmd_eq_add : (surv dm).val = s.val + δ := by rw [hmd_rot, Nat.mod_eq_of_lt hsum]
        have hs_lt : s < surv dm := by change s.val < (surv dm).val; omega
        have hj₀ : markedGapIdx x hx r hk_pos j₀ = (surv dm).succ := by
          ext; rw [markedGapIdx_def]; dsimp [j₀, s]
          rw [show s.val + (r * (k + 1) - (r - 1)) + (r + δ) =
              ((surv dm).val + 1) + r * (k + 1) by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.add_lt_add_right (surv dm).isLt 1)]
        rw [markedInterval_def, hj₀, shiftedInterval_succ_succ_of_gt hx hk_pos hs_lt]
        exact hm_mem
      · have hmd_eq_sub : (surv dm).val = s.val + δ - k := by
          rw [hmd_rot]; exact mod_eq_sub_of_ge_of_lt_two (not_lt.mp hsum) (by omega)
        have hlt_s : surv dm < s := by change (surv dm).val < s.val; omega
        have hj₀ : markedGapIdx x hx r hk_pos j₀ = (surv dm).castSucc := by
          ext; rw [markedGapIdx_def]; dsimp [j₀, s]
          have hmul : (r + 1) * (k + 1) = r * (k + 1) + (k + 1) := by ring
          rw [show s.val + (r * (k + 1) - (r - 1)) + (r + δ) =
              (surv dm).val + (r + 1) * (k + 1) by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ((surv dm).isLt.trans (by omega))]
        rw [markedInterval_def, hj₀, shiftedInterval_succ_castSucc_of_lt hx hk_pos hlt_s]
        exact hm_mem
  obtain ⟨j₀, hj₀⟩ := hm_marked
  exact not_mem_markedInterval_of_slow hx hr hN hη0 hρ hR hk_Ico hk_slow m
    (Finset.mem_Ico.mpr ⟨by omega, (Finset.mem_Ico.mp hm_Ico).2⟩) j₀ hj₀

/-! ### Epoch Length Bound -/

/-- Linear epoch-length bound: under `2 ≤ r`, `0 < η < 1`, and the eventual ratio bound
`∀ᶠ n in Filter.atTop, blockRatio x r n ≤ ρ`, there exists `N₀ ≥ 1` such that for all `N ≥ N₀`,
the first drop time `N⁺ = epochEnd x hx r N hr hN hη0 hρ` satisfies
`N⁺ ≤ (1 + 1 / r) N + epochConst r η ρ`. -/
theorem epochEnd_le {x : ℕ → UnitAddCircle} (hx : Function.Injective x) {r : ℕ} (hr : 2 ≤ r)
    {ρ η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hρ : ∀ᶠ n in Filter.atTop, blockRatio x r n ≤ ρ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N, N₀ ≤ N → ∀ hN : 1 ≤ N,
      (epochEnd x hx r N hr hN hη0 hρ : ℝ) ≤
        (1 + 1 / (r : ℝ)) * (N : ℝ) + epochConst r η ρ := by
  classical
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hρ
  refine ⟨max M r, by omega, fun N hN hN1 ↦ ?_⟩
  have hrN : r ≤ N := (le_max_right M r).trans hN
  have hR : ∀ n, N ≤ n → blockRatio x r n ≤ ρ := fun n hn ↦
    hM n ((le_max_left M r).trans (hN.trans hn))
  set Nplus := epochEnd x hx r N hr hN1 hη0 hρ
  have hlt : N < Nplus := lt_epochEnd hx hr hN1 hη0 hρ
  have : NeZero N := ⟨by omega⟩
  let J := Finset.Ico N (Nplus - 1)
  let fast := J.filter (isFastStep x r η)
  let F := fast.image (splitAnc x hx hN1)
  let Bad : Finset (ZMod N) := Finset.univ.filter (fun z : ZMod N ↦
    ∃ f ∈ F, ZMod.cyclicDist z f ≤ r)
  let slowBad := J.filter (fun k ↦ ¬ isFastStep x r η k ∧ splitAnc x hx hN1 k ∈ Bad)
  let slowGood := J.filter (fun k ↦ ¬ isFastStep x r η k ∧ splitAnc x hx hN1 k ∉ Bad)
  have hfast_iff : ∀ k, k ∈ fast ↔ k ∈ J ∧ isFastStep x r η k := fun k ↦
    Finset.mem_filter
  have hsb_iff : ∀ k, k ∈ slowBad ↔ k ∈ J ∧ ¬ isFastStep x r η k ∧ splitAnc x hx hN1 k ∈ Bad :=
    fun k ↦ Finset.mem_filter
  have hsg_iff : ∀ k, k ∈ slowGood ↔ k ∈ J ∧ ¬ isFastStep x r η k ∧ splitAnc x hx hN1 k ∉ Bad :=
    fun k ↦ Finset.mem_filter
  have hpart_J : J.card = fast.card + slowBad.card + slowGood.card := by
    have hdisj1 : Disjoint fast (slowBad ∪ slowGood) := by
      rw [Finset.disjoint_left]
      intro k hk hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact ((hsb_iff k).mp h).2.1 ((hfast_iff k).mp hk).2
      · exact ((hsg_iff k).mp h).2.1 ((hfast_iff k).mp hk).2
    have hdisj2 : Disjoint slowBad slowGood := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact ((hsg_iff k).mp hk2).2.2 ((hsb_iff k).mp hk1).2.2
    have hunion : J = fast ∪ (slowBad ∪ slowGood) := by
      ext k
      simp only [Finset.mem_union, fast, slowBad, slowGood, Finset.mem_filter]
      tauto
    rw [hunion, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2]
    ring
  have hfast_le : fast.card ≤ epochFastBound r η ρ :=
    fastSteps_card_le hx hr hN1 hη0 hη1 hρ fast
      (Finset.filter_subset _ _) (fun k hk ↦ ((hfast_iff k).mp hk).2)
  have hsb_le : slowBad.card ≤ (2 * r + 3) * fast.card :=
    slowBadSteps_card_le hx hr hN1 hη0 hρ hR fast slowBad hfast_iff hsb_iff
  have hsg_sep := slowGoodSteps_dist_ge hx hr hrN hN1 hη0 hρ hR fast slowGood hfast_iff hsg_iff
  have hsg_inj : Set.InjOn (splitAnc x hx hN1) slowGood := by
    intro k₁ hk₁ k₂ hk₂ heq
    by_contra hne
    have hdist := hsg_sep k₁ hk₁ k₂ hk₂ hne
    rw [heq, ZMod.cyclicDist_self] at hdist
    omega
  have hG_sep : ∀ a ∈ slowGood.image (splitAnc x hx hN1),
      ∀ b ∈ slowGood.image (splitAnc x hx hN1), a ≠ b → r ≤ ZMod.cyclicDist a b := by
    intro a ha b hb hab
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hb
    exact hsg_sep k₁ hk₁ k₂ hk₂ (fun h ↦ hab (congrArg _ h))
  have hsg_mul : slowGood.card * r ≤ N := by
    rw [← Finset.card_image_of_injOn hsg_inj]
    exact card_le_div_of_cyclicDist_ge hrN _ hG_sep
  have hNplus_eq : Nplus = N + 1 + fast.card + slowBad.card + slowGood.card := by
    have hJ : J.card = Nplus - 1 - N := Nat.card_Ico N (Nplus - 1)
    omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsg_real : (slowGood.card : ℝ) ≤ (N : ℝ) / (r : ℝ) := by
    rw [le_div_iff₀ hr_pos]
    exact_mod_cast hsg_mul
  have hfast_real : (fast.card : ℝ) ≤ (epochFastBound r η ρ : ℝ) := by exact_mod_cast hfast_le
  have hsb_real : (slowBad.card : ℝ) ≤ (2 * (r : ℝ) + 3) * (fast.card : ℝ) := by
    exact_mod_cast hsb_le
  have hr_nonneg : (0 : ℝ) ≤ 2 * (r : ℝ) + 4 := by positivity
  calc (Nplus : ℝ)
      = (N : ℝ) + 1 + (fast.card : ℝ) + (slowBad.card : ℝ) + (slowGood.card : ℝ) := by
          exact_mod_cast hNplus_eq
    _ ≤ (N : ℝ) + 1 + (fast.card : ℝ) + (2 * (r : ℝ) + 3) * (fast.card : ℝ) +
          (N : ℝ) / (r : ℝ) := by linarith
    _ = (1 + 1 / (r : ℝ)) * (N : ℝ) + (1 + (2 * (r : ℝ) + 4) * (fast.card : ℝ)) := by ring
    _ ≤ (1 + 1 / (r : ℝ)) * (N : ℝ) + (1 + (2 * (r : ℝ) + 4) * (epochFastBound r η ρ : ℝ)) := by
          gcongr
    _ = (1 + 1 / (r : ℝ)) * (N : ℝ) + epochConst r η ρ := by rw [epochConst_def]

end Papers.arxiv_2605_30959
