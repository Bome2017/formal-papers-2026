module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Cristi, Matteo Russo, Jiechen Zhang,
   "Moment Ambiguity and the Limits of Robust Stochastic Optimization", arXiv:2609.31090 (v3),
   https://arxiv.org/abs/2609.31090v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31090.ProphetBlocks
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Prophet Upper-Bound Witness via Block-Switching Hard Instances

This module establishes `prophet_upper_witness`, the core upper-bound witness argument of
`\label{thm:prophet}` (`sections/prophet.tex`) in `arXiv:2609.31090v3` under standard Lean axioms:
averaging across all `L` block-switching instances `\mathcal{I}_t` with weights
`\pi_t = 2^{-t} / Z_L` bounds every moment-based single-choice stopping policy by
`(prophetUpperConst r / Real.log m) * orderStatBenchmark r ψ` on some switch point `tStar`.

## Main declarations

* `Papers.arxiv_2609_31090.prophet_upper_witness`: explicit block-switching witness bound
  for every `r ≥ 1`, `m ≥ 4 * (prophetBlockBase r)^2`, and moment-based single-choice stopping
  policy.

## Source correspondence

* `sections/prophet.tex` and `figures/prophet_hard_instances.tex` in `arXiv:2609.31090v3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_31090

open MeasureTheory ProbabilityTheory Set
open scoped Topology

private lemma geometric_prefix_sum_le {L : ℕ} (j : Fin L) :
    ∑ t : Fin L, (if j.1 ≤ t.1 then ((1 / 2 : ℝ) ^ (t.1 + 1)) else 0) ≤
      (1 / 2 : ℝ) ^ j.1 := by
  have hsplit : ∑ t : Fin L, (if j.1 ≤ t.1 then ((1 / 2 : ℝ) ^ (t.1 + 1)) else 0) =
      ∑ k ∈ Finset.range (L - j.1), (1 / 2 : ℝ) ^ (j.1 + 1) * (1 / 2 : ℝ) ^ k := by
    refine Finset.sum_bij_ne_zero (fun t _ ht ↦ t.1 - j.1)
      (fun t _ ht ↦ Finset.mem_range.mpr (by
        have hj : j.1 ≤ t.1 := by by_contra h; simp [h] at ht
        omega))
      (fun t₁ _ ht₁ t₂ _ ht₂ heq ↦ by
        have h1 : j.1 ≤ t₁.1 := by by_contra h; simp [h] at ht₁
        have h2 : j.1 ≤ t₂.1 := by by_contra h; simp [h] at ht₂
        exact Fin.ext (by omega))
      (fun k hk _ ↦
        ⟨⟨j.1 + k, by have := j.2; rw [Finset.mem_range] at hk; omega⟩, Finset.mem_univ _,
          by simp only [Nat.le_add_right, ↓reduceIte]; positivity, by dsimp only; omega⟩)
      (fun t _ ht ↦ by
        have h1 : j.1 ≤ t.1 := by by_contra h; simp [h] at ht
        have hexp : j.1 + 1 + (t.1 - j.1) = t.1 + 1 := by omega
        simp only [h1, ↓reduceIte, ← pow_add, hexp])
  rw [hsplit, ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ (L - j.1) := by positivity
  have hgeom_le : ((1 / 2 : ℝ) ^ (L - j.1) - 1) / (1 / 2 - 1) ≤ 2 := by
    have hsimp : ((1 / 2 : ℝ) ^ (L - j.1) - 1) / (1 / 2 - 1) =
        2 - 2 * (1 / 2 : ℝ) ^ (L - j.1) := by ring
    linarith
  calc (1 / 2 : ℝ) ^ (j.1 + 1) * (((1 / 2 : ℝ) ^ (L - j.1) - 1) / (1 / 2 - 1))
      ≤ (1 / 2 : ℝ) ^ (j.1 + 1) * 2 := mul_le_mul_of_nonneg_left hgeom_le (by positivity)
    _ = (1 / 2 : ℝ) ^ j.1 := by rw [pow_succ']; ring

/-- Explicit block-switching witness bound for the upper half of `\label{thm:prophet}`:
for every `r ≥ 1`, `m ≥ 4 * (prophetBlockBase r)^2`, and every moment-based single-choice stopping
policy `pol`, there exists an admissible product instance `ψ` with strictly positive benchmark
`0 < orderStatBenchmark r ψ` on which `pol` achieves at most
`(prophetUpperConst r / Real.log m) * orderStatBenchmark r ψ`. -/
theorem prophet_upper_witness {r m : ℕ} (hr : 1 ≤ r)
    (hm : 4 * (prophetBlockBase r) ^ 2 ≤ m) (pol : MomentBasedStoppingPolicy m) :
    ∃ ψ : Fin m → Measure ℝ,
      IsAdmissibleProductInstance m ψ ∧
      0 < orderStatBenchmark r ψ ∧
      momentStoppedReward pol ψ ≤
        (prophetUpperConst r / Real.log (m : ℝ)) * orderStatBenchmark r ψ := by
  obtain ⟨hL1, hL_bound, _, hL_log⟩ := prophetNumBlocks_spec hm
  let L : ℕ := prophetNumBlocks r m
  let tLast : Fin L := ⟨L - 1, by omega⟩
  let J : Fin m → Measure ℝ := prophetInst r m L tLast
  let M₀ : Fin m → ℕ → ℝ := fun i ↦ momentSeq (J i)
  let τ : OnlineStoppingRule m := pol M₀
  have hτ_eq : ∀ t : Fin L, pol (fun i ↦ momentSeq (prophetInst r m L t i)) = τ := fun t ↦ by
    dsimp only [τ, M₀]; congr 1; exact momentSeq_prophetInst_eq r m t tLast
  let Z_L : ℝ := ∑ t : Fin L, (1 / 2 : ℝ) ^ (t.1 + 1)
  have hZL_ge : (1 / 2 : ℝ) ≤ Z_L := by
    have h0 := Finset.single_le_sum (s := Finset.univ)
      (f := fun t : Fin L ↦ (1 / 2 : ℝ) ^ (t.1 + 1)) (fun _ _ ↦ by positivity)
      (Finset.mem_univ (⟨0, hL1⟩ : Fin L))
    simpa [Z_L] using h0
  have hZL_lt : Z_L < 1 := by
    have hsum : Z_L = ∑ k ∈ Finset.range L, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      dsimp only [Z_L]
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) L]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [pow_succ']
    rw [hsum, ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hsimp : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ L - 1) / (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ L := by
      ring
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ L := by positivity
    linarith
  have hZL_pos : 0 < Z_L := by linarith
  let π : Fin L → ℝ := fun t ↦ (1 / 2 : ℝ) ^ (t.1 + 1) / Z_L
  have hπ_pos : ∀ t : Fin L, 0 < π t := fun t ↦ div_pos (by positivity) hZL_pos
  have hπ_sum : ∑ t : Fin L, π t = 1 := by
    dsimp only [π]; rw [← Finset.sum_div]; exact div_self hZL_pos.ne'
  let a : Fin L → ℝ := fun j ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ prophetBlockIdx r i.1 = j.1),
      ∫ z : Fin m → ℝ, onlineStopProbAt τ z i ∂Measure.pi J
  have ha_nn : ∀ j : Fin L, 0 ≤ a j := fun j ↦
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun z ↦ onlineStopProbAt_nonneg τ z i
  have ha_sum_le : ∑ j : Fin L, a j ≤ 1 := by
    have hadmJ := isAdmissibleProductInstance_iff.mp
      (isAdmissibleProductInstance_prophetInst r m tLast)
    have hprobJ : ∀ i : Fin m, IsProbabilityMeasure (J i) :=
      fun i ↦ (hadmJ i).1.isProbabilityMeasure
    have hint_stop : ∀ i : Fin m, Integrable (fun z : Fin m → ℝ ↦ onlineStopProbAt τ z i)
        (Measure.pi J) := fun i ↦
      Integrable.of_bound (measurable_onlineStopProbAt τ i).aestronglyMeasurable 1
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (onlineStopProbAt_nonneg τ z i)]
          exact onlineStopProbAt_le_one τ z i)
    have hsum_eq : ∑ j : Fin L, a j =
        ∫ z : Fin m → ℝ, (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ prophetBlockIdx r i.1 < L),
          onlineStopProbAt τ z i) ∂Measure.pi J := by
      dsimp only [a]
      rw [← Finset.sum_biUnion (fun j₁ _ j₂ _ hj12 ↦
        Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ hj12 (Fin.ext (h1.symm.trans h2))),
        show Finset.univ.biUnion (fun j : Fin L ↦ Finset.univ.filter
            (fun i : Fin m ↦ prophetBlockIdx r i.1 = j.1)) =
          Finset.univ.filter (fun i : Fin m ↦ prophetBlockIdx r i.1 < L) by
          ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
          exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.2, fun h ↦ ⟨⟨_, h⟩, rfl⟩⟩,
        integral_finsetSum _ fun i _ ↦ hint_stop i]
    rw [hsum_eq]
    have hbd_ae : ∀ z : Fin m → ℝ,
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ prophetBlockIdx r i.1 < L),
          onlineStopProbAt τ z i ≤ 1 := fun z ↦
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ ↦ onlineStopProbAt_nonneg τ z i)).trans (sum_onlineStopProbAt_le_one τ z)
    have _ : IsProbabilityMeasure (Measure.pi J) :=
      (isAdmissibleProductInstance_prophetInst r m tLast).isProbabilityMeasure_pi
    exact (integral_mono (integrable_finsetSum _ fun i _ ↦ hint_stop i) (integrable_const 1)
      hbd_ae).trans_eq (by simp)
  have hrew_bound : ∀ t : Fin L,
      momentStoppedReward pol (prophetInst r m L t) ≤
        3 * (∑ j : Fin L, if j.1 ≤ t.1 then (prophetBlockSize r j.1 : ℝ) * a j else 0) +
          3 + 12 / (prophetBlockBase r : ℝ) := by
    intro t
    have hadm := isAdmissibleProductInstance_prophetInst r m t
    have hadm' := isAdmissibleProductInstance_iff.mp hadm
    have hprob : ∀ i : Fin m, IsProbabilityMeasure (prophetInst r m L t i) :=
      fun i ↦ (hadm' i).1.isProbabilityMeasure
    have _ : IsProbabilityMeasure (Measure.pi (prophetInst r m L t)) := hadm.isProbabilityMeasure_pi
    have hadmJ := isAdmissibleProductInstance_iff.mp
      (isAdmissibleProductInstance_prophetInst r m tLast)
    have hprobJ : ∀ i : Fin m, IsProbabilityMeasure (J i) :=
      fun i ↦ (hadmJ i).1.isProbabilityMeasure
    have hpref_eq : ∀ i : Fin m, prophetBlockIdx r i.1 ≤ t.1 →
        ∫ z : Fin m → ℝ, onlineStopProbAt τ z i ∂Measure.pi (prophetInst r m L t) =
          ∫ z : Fin m → ℝ, onlineStopProbAt τ z i ∂Measure.pi J := by
      intro i hi
      refine integral_eq_of_eq_on_prefix (fun s : Fin m ↦ s ≤ i) hprob hprobJ (fun s hs ↦ ?_)
        fun z₁ z₂ hz ↦ ?_
      · exact prophetInst_eq_of_le ((prophetBlockIdx_mono r hs).trans hi)
          (((prophetBlockIdx_mono r hs).trans hi).trans (Nat.le_sub_one_of_lt t.2))
      · rw [onlineStopProbAt_apply, onlineStopProbAt_apply]
        have hvp : ∀ s : Fin m, s ≤ i → valuePrefix s z₁ = valuePrefix s z₂ := fun s hsi ↦ by
          ext u
          rw [valuePrefix_apply, valuePrefix_apply]
          have hu := Nat.lt_succ_iff.mp u.2
          exact hz ⟨u.1, by have := s.2; omega⟩ (Fin.le_def.mpr (hu.trans hsi))
        rw [hvp i le_rfl]
        congr 1
        exact Finset.prod_congr rfl fun s hs ↦ by
          rw [hvp s (Finset.mem_filter.mp hs).2.le]
    let tailCoord : Fin m → (Fin m → ℝ) → ℝ := fun i z ↦
      if prophetBlockIdx r i.1 < L then
        if binaryNode (prophetBlockSize r (prophetBlockIdx r i.1)) 3 3 ≤ z i then z i else 0
      else 0
    have hint_tail_coord : ∀ i : Fin m,
        Integrable (tailCoord i) (Measure.pi (prophetInst r m L t)) := fun i ↦ by
      dsimp only [tailCoord]; split_ifs with hjL
      · refine (integrable_eval_pi hprob (fun k ↦ (hadm' k).2.integrable_id) i).mono'
          ((Measurable.ite measurableSet_Ici measurable_id measurable_const).comp
            (measurable_pi_apply i)).aestronglyMeasurable ?_
        filter_upwards [ae_nonneg_pi (fun k ↦ (hadm' k).1)] with z hz
        rw [Real.norm_eq_abs]; split_ifs <;> [rw [abs_of_nonneg (hz i)]; simpa using hz i]
      · exact integrable_zero _ _ _
    let rhsFn : (Fin m → ℝ) → ℝ := fun z ↦
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ prophetBlockIdx r i.1 ≤ t.1),
        3 * (prophetBlockSize r (prophetBlockIdx r i.1) : ℝ) * onlineStopProbAt τ z i) +
      3 + ∑ i : Fin m, tailCoord i z
    have hint_stop_t : ∀ i : Fin m, Integrable (fun z : Fin m → ℝ ↦ onlineStopProbAt τ z i)
        (Measure.pi (prophetInst r m L t)) := fun i ↦
      Integrable.of_bound (measurable_onlineStopProbAt τ i).aestronglyMeasurable 1
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (onlineStopProbAt_nonneg τ z i)]
          exact onlineStopProbAt_le_one τ z i)
    have hint_rhs : Integrable rhsFn (Measure.pi (prophetInst r m L t)) :=
      ((integrable_finsetSum _ fun i _ ↦ (hint_stop_t i).const_mul _).add
        (integrable_const 3)).add (integrable_finsetSum Finset.univ fun i _ ↦ hint_tail_coord i)
    have hae_le : onlineStoppedRewardOn τ ≤ᵐ[Measure.pi (prophetInst r m L t)] rhsFn := by
      filter_upwards [ae_prophetInst_coord_bounds r m t] with z ⟨hz_nn, h_le, h_gt, h_z⟩
      have hterm : ∀ i : Fin m, z i * onlineStopProbAt τ z i ≤
          (if prophetBlockIdx r i.1 ≤ t.1 then
            3 * (prophetBlockSize r (prophetBlockIdx r i.1) : ℝ) * onlineStopProbAt τ z i
          else if prophetBlockIdx r i.1 < L then 3 * onlineStopProbAt τ z i else 0) +
            tailCoord i z := fun i ↦ by
        have hsp_nn := onlineStopProbAt_nonneg τ z i
        have hsp_le := onlineStopProbAt_le_one τ z i
        by_cases h1 : prophetBlockIdx r i.1 ≤ t.1
        · have hjL : prophetBlockIdx r i.1 < L := h1.trans_lt t.2
          have ht_nn : 0 ≤ tailCoord i z := by
            dsimp only [tailCoord]; simp only [hjL, ↓reduceIte]
            split_ifs <;> [exact hz_nn i; rfl]
          have hzi' : z i ≤
              3 * (prophetBlockSize r (prophetBlockIdx r i.1) : ℝ) + tailCoord i z := by
            simpa only [tailCoord, hjL, ↓reduceIte] using h_le i h1
          simp only [h1, ↓reduceIte]
          calc z i * onlineStopProbAt τ z i
              ≤ (3 * (prophetBlockSize r (prophetBlockIdx r i.1) : ℝ) + tailCoord i z) *
                  onlineStopProbAt τ z i := mul_le_mul_of_nonneg_right hzi' hsp_nn
            _ = 3 * (prophetBlockSize r (prophetBlockIdx r i.1) : ℝ) * onlineStopProbAt τ z i +
                  tailCoord i z * onlineStopProbAt τ z i := by ring
            _ ≤ 3 * (prophetBlockSize r (prophetBlockIdx r i.1) : ℝ) * onlineStopProbAt τ z i +
                  tailCoord i z := add_le_add le_rfl (mul_le_of_le_one_right ht_nn hsp_le)
        · by_cases hjL : prophetBlockIdx r i.1 < L
          · have hgt' : t.1 < prophetBlockIdx r i.1 := by omega
            have ht_nn : 0 ≤ tailCoord i z := by
              dsimp only [tailCoord]; simp only [hjL, ↓reduceIte]
              split_ifs <;> [exact hz_nn i; rfl]
            have hzi' : z i ≤ 3 + tailCoord i z := by
              simpa only [tailCoord, hjL, ↓reduceIte] using h_gt i hgt' hjL
            simp only [h1, hjL, ↓reduceIte]
            calc z i * onlineStopProbAt τ z i
                ≤ (3 + tailCoord i z) * onlineStopProbAt τ z i :=
                  mul_le_mul_of_nonneg_right hzi' hsp_nn
              _ = 3 * onlineStopProbAt τ z i + tailCoord i z * onlineStopProbAt τ z i := by ring
              _ ≤ 3 * onlineStopProbAt τ z i + tailCoord i z :=
                  add_le_add le_rfl (mul_le_of_le_one_right ht_nn hsp_le)
          · have hz0 : z i = 0 := h_z i (by omega)
            simp [h1, hjL, hz0, tailCoord]
      have hsum_terms := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦ hterm i
      rw [Finset.sum_add_distrib] at hsum_terms
      have hsplit_main :
          (∑ i : Fin m, if prophetBlockIdx r i.1 ≤ t.1 then
              3 * (prophetBlockSize r (prophetBlockIdx r i.1) : ℝ) * onlineStopProbAt τ z i
            else if prophetBlockIdx r i.1 < L then 3 * onlineStopProbAt τ z i else 0) ≤
          (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ prophetBlockIdx r i.1 ≤ t.1),
            3 * (prophetBlockSize r (prophetBlockIdx r i.1) : ℝ) * onlineStopProbAt τ z i) + 3 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin m ↦ prophetBlockIdx r i.1 ≤ t.1)]
        have hpart1 :
            ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ prophetBlockIdx r i.1 ≤ t.1),
              (if prophetBlockIdx r i.1 ≤ t.1 then
                3 * (prophetBlockSize r (prophetBlockIdx r i.1) : ℝ) * onlineStopProbAt τ z i
              else if prophetBlockIdx r i.1 < L then 3 * onlineStopProbAt τ z i else 0) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ prophetBlockIdx r i.1 ≤ t.1),
              3 * (prophetBlockSize r (prophetBlockIdx r i.1) : ℝ) * onlineStopProbAt τ z i :=
          Finset.sum_congr rfl fun i hi ↦ by simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte]
        have hpart2 :
            ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ prophetBlockIdx r i.1 ≤ t.1),
              (if prophetBlockIdx r i.1 ≤ t.1 then
                3 * (prophetBlockSize r (prophetBlockIdx r i.1) : ℝ) * onlineStopProbAt τ z i
              else if prophetBlockIdx r i.1 < L then 3 * onlineStopProbAt τ z i else 0) ≤ 3 := by
          calc ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ prophetBlockIdx r i.1 ≤ t.1),
                (if prophetBlockIdx r i.1 ≤ t.1 then _ else
                  if prophetBlockIdx r i.1 < L then 3 * onlineStopProbAt τ z i else 0)
              ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ prophetBlockIdx r i.1 ≤ t.1),
                  3 * onlineStopProbAt τ z i := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte]
                split_ifs
                · exact le_rfl
                · exact mul_nonneg (by norm_num) (onlineStopProbAt_nonneg τ z i)
            _ ≤ ∑ i : Fin m, 3 * onlineStopProbAt τ z i :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun i _ _ ↦ mul_nonneg (by norm_num) (onlineStopProbAt_nonneg τ z i))
            _ = 3 * ∑ i : Fin m, onlineStopProbAt τ z i := by rw [← Finset.mul_sum]
            _ ≤ 3 * 1 := mul_le_mul_of_nonneg_left (sum_onlineStopProbAt_le_one τ z) (by norm_num)
            _ = 3 := mul_one 3
        linarith
      rw [onlineStoppedRewardOn_apply]; dsimp only [rhsFn]; linarith
    have hint_rew := integral_mono_ae (integrable_onlineStoppedRewardOn τ hadm) hint_rhs hae_le
    have hrhs_eval :
        ∫ z : Fin m → ℝ, rhsFn z ∂Measure.pi (prophetInst r m L t) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ prophetBlockIdx r i.1 ≤ t.1),
            3 * (prophetBlockSize r (prophetBlockIdx r i.1) : ℝ) *
              ∫ z : Fin m → ℝ, onlineStopProbAt τ z i ∂Measure.pi J) +
          3 + ∑ i : Fin m, ∫ z : Fin m → ℝ, tailCoord i z ∂Measure.pi (prophetInst r m L t) := by
      have hint_main : Integrable (fun z : Fin m → ℝ ↦
          (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ prophetBlockIdx r i.1 ≤ t.1),
            3 * (prophetBlockSize r (prophetBlockIdx r i.1) : ℝ) * onlineStopProbAt τ z i) + 3)
          (Measure.pi (prophetInst r m L t)) :=
        (integrable_finsetSum _ fun i _ ↦ (hint_stop_t i).const_mul _).add (integrable_const 3)
      dsimp only [rhsFn]
      rw [integral_add hint_main (integrable_finsetSum Finset.univ fun i _ ↦ hint_tail_coord i),
        integral_add (integrable_finsetSum _ fun i _ ↦ (hint_stop_t i).const_mul _)
          (integrable_const 3),
        integral_finsetSum _ fun i _ ↦ (hint_stop_t i).const_mul _,
        integral_finsetSum Finset.univ fun i _ ↦ hint_tail_coord i,
        integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
      have hsum1 :
          (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ prophetBlockIdx r i.1 ≤ t.1),
            ∫ z : Fin m → ℝ,
              3 * (prophetBlockSize r (prophetBlockIdx r i.1) : ℝ) * onlineStopProbAt τ z i
              ∂Measure.pi (prophetInst r m L t)) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ prophetBlockIdx r i.1 ≤ t.1),
              3 * (prophetBlockSize r (prophetBlockIdx r i.1) : ℝ) *
                ∫ z : Fin m → ℝ, onlineStopProbAt τ z i ∂Measure.pi J := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [integral_const_mul, hpref_eq i (Finset.mem_filter.mp hi).2]
      rw [hsum1]
    have hmain_sum :
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ prophetBlockIdx r i.1 ≤ t.1),
          3 * (prophetBlockSize r (prophetBlockIdx r i.1) : ℝ) *
            ∫ z : Fin m → ℝ, onlineStopProbAt τ z i ∂Measure.pi J) =
          3 * ∑ j : Fin L, if j.1 ≤ t.1 then (prophetBlockSize r j.1 : ℝ) * a j else 0 := by
      have hbi := Finset.sum_biUnion (s := Finset.univ.filter (fun j : Fin L ↦ j.1 ≤ t.1))
        (t := fun j : Fin L ↦ Finset.univ.filter (fun i : Fin m ↦ prophetBlockIdx r i.1 = j.1))
        (f := fun i ↦ 3 * (prophetBlockSize r (prophetBlockIdx r i.1) : ℝ) *
          ∫ z : Fin m → ℝ, onlineStopProbAt τ z i ∂Measure.pi J)
        (fun j₁ _ j₂ _ hj12 ↦ Finset.disjoint_filter.mpr fun i _ h1 h2 ↦
          hj12 (Fin.ext (h1.symm.trans h2)))
      have hfilt_eq : Finset.univ.filter (fun i : Fin m ↦ prophetBlockIdx r i.1 ≤ t.1) =
          (Finset.univ.filter (fun j : Fin L ↦ j.1 ≤ t.1)).biUnion
            (fun j : Fin L ↦ Finset.univ.filter (fun i : Fin m ↦ prophetBlockIdx r i.1 = j.1)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_biUnion, true_and]
        exact ⟨fun hi ↦ ⟨⟨_, hi.trans_lt t.2⟩, hi, rfl⟩, fun ⟨j, hj, hidx⟩ ↦ hidx ▸ hj⟩
      have hinner : ∀ j : Fin L,
          (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ prophetBlockIdx r i.1 = j.1),
            3 * (prophetBlockSize r (prophetBlockIdx r i.1) : ℝ) *
              ∫ z : Fin m → ℝ, onlineStopProbAt τ z i ∂Measure.pi J) =
            3 * ((prophetBlockSize r j.1 : ℝ) * a j) := fun j ↦ by
        dsimp only [a]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [(Finset.mem_filter.mp hi).2]; ring
      rw [hfilt_eq, hbi, Finset.sum_congr rfl fun j _ ↦ hinner j, ← Finset.mul_sum,
        Finset.sum_filter (p := fun j : Fin L ↦ j.1 ≤ t.1)
          (f := fun j : Fin L ↦ (prophetBlockSize r j.1 : ℝ) * a j)]
    have htail_sum :
        (∑ i : Fin m, ∫ z : Fin m → ℝ, tailCoord i z ∂Measure.pi (prophetInst r m L t)) ≤
          12 / (prophetBlockBase r : ℝ) := by
      have hsplit_t :
          (∑ i : Fin m, ∫ z : Fin m → ℝ, tailCoord i z ∂Measure.pi (prophetInst r m L t)) =
            ∑ j : Fin L, ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ prophetBlockIdx r i.1 = j.1),
              ∫ z : Fin m → ℝ, (if binaryNode (prophetBlockSize r j.1) 3 3 ≤ z i then z i else 0)
                ∂Measure.pi (prophetInst r m L t) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin m ↦ prophetBlockIdx r i.1 < L)]
        have hzero_pad :
            ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ prophetBlockIdx r i.1 < L),
              ∫ z : Fin m → ℝ, tailCoord i z ∂Measure.pi (prophetInst r m L t) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hnot := (Finset.mem_filter.mp hi).2
            simp [tailCoord, hnot]
        rw [hzero_pad, add_zero]
        have hbi := Finset.sum_biUnion (s := (Finset.univ : Finset (Fin L)))
          (t := fun j : Fin L ↦ Finset.univ.filter (fun i : Fin m ↦ prophetBlockIdx r i.1 = j.1))
          (f := fun i ↦ ∫ z : Fin m → ℝ, tailCoord i z ∂Measure.pi (prophetInst r m L t))
          (fun j₁ _ j₂ _ hj12 ↦ Finset.disjoint_filter.mpr fun i _ h1 h2 ↦
            hj12 (Fin.ext (h1.symm.trans h2)))
        have hfilt_L : Finset.univ.filter (fun i : Fin m ↦ prophetBlockIdx r i.1 < L) =
            Finset.univ.biUnion (fun j : Fin L ↦
              Finset.univ.filter (fun i : Fin m ↦ prophetBlockIdx r i.1 = j.1)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_biUnion, true_and]
          exact ⟨fun h ↦ ⟨⟨_, h⟩, rfl⟩, fun ⟨j, h⟩ ↦ h ▸ j.2⟩
        rw [hfilt_L, hbi]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
        have hidx := (Finset.mem_filter.mp hi).2
        simp [tailCoord, hidx, j.2]
      have hgeom : (∑ j : Fin L, 6 / (prophetBlockSize r j.1 : ℝ)) ≤
          12 / (prophetBlockBase r : ℝ) := by
        have hN_pos : (0 : ℝ) < prophetBlockBase r := Nat.cast_pos.mpr (prophetBlockBase_pos r)
        have hrew : (∑ j : Fin L, 6 / (prophetBlockSize r j.1 : ℝ)) =
            (6 / (prophetBlockBase r : ℝ)) * ∑ j ∈ Finset.range L, (1 / 2 : ℝ) ^ j := by
          rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (1 / 2 : ℝ) ^ j) L, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [prophetBlockSize_apply, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          field_simp
          rw [← mul_pow]; norm_num
        rw [hrew, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ L := by positivity
        have hgeom_le : ((1 / 2 : ℝ) ^ L - 1) / (1 / 2 - 1) ≤ 2 := by
          have hsimp : ((1 / 2 : ℝ) ^ L - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ L := by ring
          linarith
        calc (6 / (prophetBlockBase r : ℝ)) * (((1 / 2 : ℝ) ^ L - 1) / (1 / 2 - 1))
            ≤ (6 / (prophetBlockBase r : ℝ)) * 2 :=
              mul_le_mul_of_nonneg_left hgeom_le (by positivity)
          _ = 12 / (prophetBlockBase r : ℝ) := by ring
      rw [hsplit_t]
      exact (Finset.sum_le_sum fun j _ ↦ prophet_block_tail_integral hr hL_bound t j).trans hgeom
    rw [momentStoppedReward_apply, hτ_eq t]
    linarith
  let N : ℝ := prophetBlockBase r
  let A : ℝ := 6 * N + 3 + 12 / N
  have havg_rew :
      (∑ t : Fin L, π t * momentStoppedReward pol (prophetInst r m L t)) ≤ A := by
    have h1 := Finset.sum_le_sum fun t (_ : t ∈ (Finset.univ : Finset (Fin L))) ↦
      mul_le_mul_of_nonneg_left (hrew_bound t) (hπ_pos t).le
    have hmain :
        (∑ t : Fin L, π t * (3 * (∑ j : Fin L,
            if j.1 ≤ t.1 then (prophetBlockSize r j.1 : ℝ) * a j else 0) + 3 + 12 / N)) ≤ A := by
      have hsplit_s :
          (∑ t : Fin L, π t * (3 * (∑ j : Fin L,
              if j.1 ≤ t.1 then (prophetBlockSize r j.1 : ℝ) * a j else 0) + 3 + 12 / N)) =
            3 * (∑ j : Fin L, (prophetBlockSize r j.1 : ℝ) * a j *
              (∑ t : Fin L, if j.1 ≤ t.1 then π t else 0)) + (3 + 12 / N) * ∑ t : Fin L, π t := by
        have hs1 : ∀ t : Fin L,
            π t * (3 * (∑ j : Fin L,
                if j.1 ≤ t.1 then (prophetBlockSize r j.1 : ℝ) * a j else 0) + 3 + 12 / N) =
              3 * (∑ j : Fin L, (prophetBlockSize r j.1 : ℝ) * a j *
                (if j.1 ≤ t.1 then π t else 0)) + (3 + 12 / N) * π t := fun t ↦ by
          rw [mul_add, mul_add, ← mul_assoc, mul_comm (π t) 3, mul_assoc, Finset.mul_sum]
          have hfin : ∑ j : Fin L,
                π t * (if j.1 ≤ t.1 then (prophetBlockSize r j.1 : ℝ) * a j else 0) =
              ∑ j : Fin L,
                (prophetBlockSize r j.1 : ℝ) * a j * (if j.1 ≤ t.1 then π t else 0) :=
            Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
          rw [hfin]; ring
        rw [Finset.sum_congr rfl fun t _ ↦ hs1 t, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, Finset.sum_comm]
        congr 1; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.mul_sum]
      have hterm_j : ∀ j : Fin L,
          (prophetBlockSize r j.1 : ℝ) * a j * (∑ t : Fin L, if j.1 ≤ t.1 then π t else 0) ≤
            2 * N * a j := fun j ↦ by
        have hsum_t : (∑ t : Fin L, if j.1 ≤ t.1 then π t else 0) ≤ 2 * (1 / 2 : ℝ) ^ j.1 := by
          have hpull : (∑ t : Fin L, if j.1 ≤ t.1 then π t else 0) =
              (∑ t : Fin L, if j.1 ≤ t.1 then (1 / 2 : ℝ) ^ (t.1 + 1) else 0) / Z_L := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> simp [π]
          rw [hpull]
          have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j.1 := by positivity
          exact (div_le_div_of_nonneg_right (geometric_prefix_sum_le j) hZL_pos.le).trans
            ((div_le_iff₀ hZL_pos).mpr (by nlinarith))
        have hprod_le : (prophetBlockSize r j.1 : ℝ) * (∑ t : Fin L, if j.1 ≤ t.1 then π t else 0) ≤
            2 * N := by
          refine (mul_le_mul_of_nonneg_left hsum_t (Nat.cast_nonneg _)).trans_eq ?_
          rw [prophetBlockSize_apply, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          have hpow : (2 : ℝ) ^ j.1 * (1 / 2 : ℝ) ^ j.1 = 1 := by
            rw [← mul_pow]; norm_num
          calc (N * (2 : ℝ) ^ j.1) * (2 * (1 / 2 : ℝ) ^ j.1)
              = 2 * N * ((2 : ℝ) ^ j.1 * (1 / 2 : ℝ) ^ j.1) := by ring
            _ = 2 * N := by rw [hpow, mul_one]
        calc (prophetBlockSize r j.1 : ℝ) * a j * (∑ t : Fin L, if j.1 ≤ t.1 then π t else 0)
            = (prophetBlockSize r j.1 : ℝ) * (∑ t : Fin L, if j.1 ≤ t.1 then π t else 0) *
                a j := by ring
          _ ≤ (2 * N) * a j := mul_le_mul_of_nonneg_right hprod_le (ha_nn j)
      rw [hsplit_s, hπ_sum, mul_one]
      have h3 : 3 * ∑ j : Fin L, (prophetBlockSize r j.1 : ℝ) * a j *
            (∑ t : Fin L, if j.1 ≤ t.1 then π t else 0) ≤ 6 * N := by
        calc 3 * ∑ j : Fin L, (prophetBlockSize r j.1 : ℝ) * a j *
                (∑ t : Fin L, if j.1 ≤ t.1 then π t else 0)
            ≤ 3 * ∑ j : Fin L, 2 * N * a j :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm_j j) (by norm_num)
          _ = 6 * N * ∑ j : Fin L, a j := by rw [← Finset.mul_sum]; ring
          _ ≤ 6 * N * 1 := mul_le_mul_of_nonneg_left ha_sum_le (by positivity)
          _ = 6 * N := mul_one _
      dsimp only [A]; linarith
    exact h1.trans hmain
  have havg_bm : (3 * kappaOrderStat r * N * (L : ℝ)) / 2 ≤
      ∑ t : Fin L, π t * orderStatBenchmark r (prophetInst r m L t) := by
    have h1 := Finset.sum_le_sum fun t (_ : t ∈ (Finset.univ : Finset (Fin L))) ↦
      mul_le_mul_of_nonneg_left (prophetInst_block_benchmark_ge hr hL_bound t) (hπ_pos t).le
    have hsum_eq :
        ∑ t : Fin L, π t * (3 * kappaOrderStat r * (prophetBlockSize r t.1 : ℝ)) =
          (3 * kappaOrderStat r * N * (L : ℝ)) / (2 * Z_L) := by
      have hterm_t : ∀ t : Fin L,
          π t * (3 * kappaOrderStat r * (prophetBlockSize r t.1 : ℝ)) =
            (3 * kappaOrderStat r * N) / (2 * Z_L) := fun t ↦ by
        dsimp only [π]
        rw [prophetBlockSize_apply, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ']
        have h2t : (2 : ℝ) ^ t.1 * (1 / 2 : ℝ) ^ t.1 = 1 := by rw [← mul_pow]; norm_num
        calc ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t.1 / Z_L) * (3 * kappaOrderStat r * (N * (2 : ℝ) ^ t.1))
            = (3 * kappaOrderStat r * N / (2 * Z_L)) * ((2 : ℝ) ^ t.1 * (1 / 2 : ℝ) ^ t.1) := by
              ring
          _ = (3 * kappaOrderStat r * N) / (2 * Z_L) := by rw [h2t, mul_one]
      rw [Finset.sum_congr rfl fun t _ ↦ hterm_t t, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    have hZ_le : (3 * kappaOrderStat r * N * (L : ℝ)) / 2 ≤
        (3 * kappaOrderStat r * N * (L : ℝ)) / (2 * Z_L) := by
      have hκ : 0 < kappaOrderStat r := kappaOrderStat_pos r
      have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (prophetBlockBase_pos r)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    linarith
  let C_L : ℝ := 2 * A / (3 * kappaOrderStat r * N * (L : ℝ))
  have hκ : 0 < kappaOrderStat r := kappaOrderStat_pos r
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (prophetBlockBase_pos r)
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL1
  have hA_pos : 0 < A := by positivity
  have hden_pos : 0 < 3 * kappaOrderStat r * N * (L : ℝ) := by positivity
  have hC_pos : 0 < C_L := by positivity
  have hdiff_le : ∑ t : Fin L, π t * (momentStoppedReward pol (prophetInst r m L t) -
      C_L * orderStatBenchmark r (prophetInst r m L t)) ≤ 0 := by
    have hlin : (∑ t : Fin L, π t * (momentStoppedReward pol (prophetInst r m L t) -
          C_L * orderStatBenchmark r (prophetInst r m L t))) =
        (∑ t : Fin L, π t * momentStoppedReward pol (prophetInst r m L t)) -
          C_L * ∑ t : Fin L, π t * orderStatBenchmark r (prophetInst r m L t) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun t _ ↦ by ring
    have hbm_mul : A ≤ C_L * ∑ t : Fin L, π t * orderStatBenchmark r (prophetInst r m L t) := by
      have h1 := mul_le_mul_of_nonneg_left havg_bm hC_pos.le
      refine h1.trans' ?_
      dsimp only [C_L]; field_simp; exact le_rfl
    linarith
  have hex_t : ∃ t : Fin L, momentStoppedReward pol (prophetInst r m L t) ≤
      C_L * orderStatBenchmark r (prophetInst r m L t) := by
    by_contra hnot; push Not at hnot
    have hpos_sum : 0 < ∑ t : Fin L, π t * (momentStoppedReward pol (prophetInst r m L t) -
        C_L * orderStatBenchmark r (prophetInst r m L t)) :=
      Finset.sum_pos (fun t _ ↦ mul_pos (hπ_pos t) (sub_pos.mpr (hnot t)))
        ⟨⟨0, hL1⟩, Finset.mem_univ _⟩
    linarith
  obtain ⟨tStar, htStar⟩ := hex_t
  have hbm_ge : 3 * kappaOrderStat r * (prophetBlockSize r tStar.1 : ℝ) ≤
      orderStatBenchmark r (prophetInst r m L tStar) :=
    prophetInst_block_benchmark_ge hr hL_bound tStar
  have hbm_pos : 0 < orderStatBenchmark r (prophetInst r m L tStar) := by
    have hnt_pos : (0 : ℝ) < (prophetBlockSize r tStar.1 : ℝ) := by
      rw [prophetBlockSize_apply]
      exact_mod_cast Nat.mul_pos (prophetBlockBase_pos r) (Nat.two_pow_pos _)
    exact lt_of_lt_of_le (by positivity) hbm_ge
  refine ⟨prophetInst r m L tStar, isAdmissibleProductInstance_prophetInst r m tStar, hbm_pos, ?_⟩
  have hC_le : C_L ≤ prophetUpperConst r / Real.log (m : ℝ) := by
    have hm2 : 2 ≤ m := by have := six_le_prophetBlockBase r; nlinarith
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [prophetUpperConst_def]
    dsimp only [C_L, N, A]
    have hdiv_le : Real.log (m : ℝ) / (2 * Real.log 2) ≤ (L : ℝ) := hL_log.le
    calc 2 * (6 * (prophetBlockBase r : ℝ) + 3 + 12 / (prophetBlockBase r : ℝ)) /
            (3 * kappaOrderStat r * (prophetBlockBase r : ℝ) * (L : ℝ))
        ≤ 2 * (6 * (prophetBlockBase r : ℝ) + 3 + 12 / (prophetBlockBase r : ℝ)) /
            (3 * kappaOrderStat r * (prophetBlockBase r : ℝ) *
              (Real.log (m : ℝ) / (2 * Real.log 2))) := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          exact mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = (4 * (6 * (prophetBlockBase r : ℝ) + 3 + 12 / (prophetBlockBase r : ℝ)) * Real.log 2 /
            (3 * kappaOrderStat r * (prophetBlockBase r : ℝ))) / Real.log (m : ℝ) := by
          field_simp; ring
  exact htStar.trans (mul_le_mul_of_nonneg_right hC_le hbm_pos.le)

end Papers.arxiv_2609_31090
