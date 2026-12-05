module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Penafiel, Kádmo Laxa,
   "Metastability and phase transition in a social network model with multiple opinions",
   arXiv:2607.19651v1, https://arxiv.org/abs/2607.19651v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19651.Process
public import PaperLib.Probability.MarkovProcess.CountableJumpStationary

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Kernel.Invariance

/-!
# Shared Finite-Combinatorial, Kac Non-Return, and Asymptotic Helpers

This module collects reusable helper lemmas shared across the unbiased and communication-biased
existence, concentration, and metastability arguments for Penafiel and Laxa (`arXiv:2607.19651`):
`Fin` distinct-witness lemmas, countable-space `Measure.real` `tsum` identities, finite mark-path
positivity, `kac_notMem_invariant_le` (Kac's lemma lower bound on return times outside an invariant
core `H` entered via a `K₀`-step `stepEv` prefix), hitting-time monotonicity, and double-exponential
limit bounds (`tendsto_pow_add_double_exp`).
-/

public section

namespace Papers.arxiv_2607_19651

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-- When `2 ≤ K`, every index `a : Fin K` admits a distinct index `b ≠ a`. -/
theorem exists_ne_fin {K : ℕ} (hK : 2 ≤ K) (a : Fin K) : ∃ b : Fin K, b ≠ a :=
  ⟨⟨if a.1 = 0 then 1 else 0, by split_ifs <;> omega⟩, fun h ↦ by
    have hv := congrArg Fin.val h; dsimp at hv; split_ifs at hv <;> omega⟩

/-- When `3 ≤ N`, every actor `a : Fin N` admits two distinct other actors `b₁ ≠ b₂`. -/
theorem exists_two_ne_fin {N : ℕ} (hN : 3 ≤ N) (a : Fin N) :
    ∃ b₁ b₂ : Fin N, b₁ ≠ a ∧ b₂ ≠ a ∧ b₁ ≠ b₂ := by
  let b₁ : Fin N := ⟨if a.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
  let b₂ : Fin N := ⟨if a.1 ≤ 1 then 2 else 1, by split_ifs <;> omega⟩
  refine ⟨b₁, b₂, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    have hv := congrArg Fin.val h <;> dsimp [b₁, b₂] at hv <;> split_ifs at hv <;> omega

/-- Every injective `k : Fin N → ℕ` attains a value `≥ N - 1` when `1 ≤ N`. -/
theorem exists_ge_pred_of_injective_nat {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ)
    (hinj : Function.Injective k) : ∃ a : Fin N, N - 1 ≤ k a := by
  by_contra hnone; push Not at hnone
  have hle := Fintype.card_le_of_injective (fun a : Fin N ↦ (⟨k a, by
    have := hnone a; omega⟩ : Fin (N - 1))) fun _ _ h ↦ hinj (congrArg Fin.val h)
  simp only [Fintype.card_fin] at hle; omega

/-- Elementary polynomial-vs-exponential bound `β * exp (-β / d) ≤ d * exp (-1)`. -/
theorem exp_mul_neg_div_le {d : ℝ} (hd : 0 < d) (β : ℝ) :
    β * Real.exp (-β / d) ≤ d * Real.exp (-1) := by
  have h1 : β / d ≤ Real.exp (β / d) * Real.exp (-1) := by
    rw [← Real.exp_add, ← sub_eq_add_neg]; linarith only [Real.add_one_le_exp (β / d - 1)]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-β / d))
  rw [mul_right_comm, ← Real.exp_add, show β / d + -β / d = 0 by ring, Real.exp_zero,
    one_mul] at h2
  calc β * Real.exp (-β / d) = d * ((β / d) * Real.exp (-β / d)) := by field_simp [hd.ne']
    _ ≤ d * Real.exp (-1) := by gcongr

/-- Coarse polynomial dominance `M * N + M^2 * N^2 ≤ 2 * N^3 * (M + 1)^3` for `1 ≤ N`. -/
theorem mn_add_mn_sq_le {M N : ℕ} (hN : 1 ≤ N) :
    (M : ℝ) * (N : ℝ) + (M : ℝ) ^ 2 * (N : ℝ) ^ 2 ≤
      2 * (N : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 3 := by
  have hMN1 : (M : ℝ) ≤ (M : ℝ) + 1 := by linarith
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h2 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ M from Nat.cast_nonneg M]
  have hM2_ge1 : (1 : ℝ) ≤ ((M : ℝ) + 1) ^ 2 := by nlinarith only [h2]
  have hM3 : (M : ℝ) ^ 2 ≤ ((M : ℝ) + 1) ^ 3 := by nlinarith only [hMN1, h2]
  have hN2 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by nlinarith only [h1]
  have ha : (M : ℝ) ^ 2 * (N : ℝ) ^ 2 ≤ ((M : ℝ) + 1) ^ 3 * (N : ℝ) ^ 3 := by
    nlinarith only [hM3, hN2]
  have hb : (M : ℝ) * (N : ℝ) ≤ ((M : ℝ) + 1) ^ 3 * (N : ℝ) ^ 3 := by
    nlinarith only [show (M : ℝ) ≤ ((M : ℝ) + 1) ^ 3 by nlinarith only [hMN1, hM2_ge1],
      show (N : ℝ) ≤ (N : ℝ) ^ 3 by nlinarith only [h1, hN2]]
  linarith only [ha, hb]

/-- Set monotonicity of hitting times: enlarging the target set decreases `hittingTime`. -/
theorem hittingTime_mono_set {S ι : Type*} [Fintype ι] [Nonempty ι]
    (M : MarkJumpProcess S ι) (u : S) {θ₁ θ₂ : Set S} (hsub : θ₁ ⊆ θ₂)
    (ω : JumpClockSpace ι) : M.hittingTime u θ₂ ω ≤ M.hittingTime u θ₁ ω :=
  (M.hittingTime_apply u θ₂ ω ▸ M.hittingTime_apply u θ₁ ω ▸
    sInf_le_sInf (Set.image_mono fun _ ⟨ht0, ht1⟩ ↦ ⟨ht0, hsub ht1⟩))

/-- Real-valued measure of a set on a countable discrete space as a `tsum` over singletons. -/
theorem measureReal_eq_tsum_indicator {S : Type*} [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [Countable S] (ν : Measure S) [IsFiniteMeasure ν] (A : Set S) :
    ν.real A = ∑' s : S, A.indicator (fun x ↦ ν.real {x}) s := by
  have hmeas : ν A = ∑' s : S, A.indicator (fun x ↦ ν {x}) s := by
    rw [← lintegral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet A),
      lintegral_countable']
    exact tsum_congr fun s ↦ by by_cases hs : s ∈ A <;> simp [hs]
  rw [Measure.real, hmeas, ENNReal.tsum_toReal_eq fun s ↦ by
    by_cases hs : s ∈ A <;> simp [hs, measure_ne_top ν]]
  exact tsum_congr fun s ↦ by by_cases hs : s ∈ A <;> simp [hs, Measure.real]

/-- Summability of singleton real masses on a countable discrete finite-measure space. -/
theorem summable_measureReal_singleton {S : Type*} [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [Countable S] (ν : Measure S) [IsFiniteMeasure ν] :
    Summable fun s : S ↦ ν.real {s} :=
  summable_of_sum_le (fun _ ↦ measureReal_nonneg) fun F ↦ by
    rw [sum_measureReal_singleton]; exact measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)

/-- Total `tsum` of singleton real masses equals `1` for a probability measure on a countable
discrete space. -/
theorem tsum_measureReal_singleton_univ {S : Type*} [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [Countable S] (ν : Measure S) [IsProbabilityMeasure ν] :
    ∑' s : S, ν.real {s} = 1 := by
  have h1 : ν.real Set.univ = 1 := probReal_univ
  rw [measureReal_eq_tsum_indicator ν Set.univ] at h1; simpa using h1

/-- Every finite prescribed sequence of jump marks `L : List ι` occurs with strictly positive
clock-space probability. -/
theorem markPath_pos_prob {S ι : Type*} [Fintype ι] [Nonempty ι]
    (M : MarkJumpProcess S ι) (u : S) (L : List ι) :
    0 < markJumpClockMeasure ι {ω | ∀ j : Fin L.length, M.markAtStep u ω j.1 = L[j]} := by
  induction L generalizing u with
  | nil =>
    rw [show {ω : JumpClockSpace ι | ∀ j : Fin ([] : List ι).length,
        M.markAtStep u ω j.1 = ([][j])} = Set.univ by ext ω; simp, measure_univ]
    exact zero_lt_one
  | cons i₀ L' ih =>
    let F : Set (JumpClockSpace ι) := {ω | M.stepMark u (ω 0) = i₀}
    let B : Set (JumpClockSpace ι) :=
      {ω' | ∀ j : Fin L'.length, M.markAtStep (M.step i₀ u) ω' j.1 = L'[j]}
    have hF_pre : IsPrefixMeasurableSet 1 F := isPrefixMeasurableSet_iff.mpr
      ⟨(fun p : Fin 1 → ι → ℝ ↦ p 0) ⁻¹' {w | M.stepMark u w = i₀},
        (M.measurableSet_stepMark_eq u i₀).preimage (measurable_pi_apply 0), rfl⟩
    have hB_meas : MeasurableSet B := by
      let _ : MeasurableSpace ι := ⊤
      rw [show B = ⋂ j : Fin L'.length,
          {ω' | M.markAtStep (M.step i₀ u) ω' j.1 = L'[j]} by ext ω'; simp [B]]
      exact MeasurableSet.iInter fun j ↦
        (measurableSet_singleton _).preimage (M.measurable_markAtStep _ j.1)
    have hEq : {ω : JumpClockSpace ι | ∀ j : Fin (i₀ :: L').length,
          M.markAtStep u ω j.1 = (i₀ :: L')[j]} = F ∩ shiftJumpClock 1 ⁻¹' B := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, F, B]
      refine ⟨fun h ↦ ?_, fun ⟨h0, htail⟩ j ↦ ?_⟩
      · have h0 : M.stepMark u (ω 0) = i₀ := by simpa using h ⟨0, by simp⟩
        refine ⟨h0, fun j ↦ ?_⟩
        rw [← show M.stateAtStep u ω 1 = M.step i₀ u by
          simp [MarkJumpProcess.stateAtStep_succ, h0], M.markAtStep_shiftJumpClock]
        exact h ⟨j.1 + 1, by simp⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
        · simpa [MarkJumpProcess.markAtStep_apply] using h0
        · have hk := htail k
          rwa [← show M.stateAtStep u ω 1 = M.step i₀ u by
            simp [MarkJumpProcess.stateAtStep_succ, h0], M.markAtStep_shiftJumpClock] at hk
    rw [hEq, markJumpClockMeasure_inter_preimage_shiftJumpClock hF_pre hB_meas]
    have hF_pos : 0 < markJumpClockMeasure ι F := by
      rw [show F = (fun ω ↦ ω 0) ⁻¹' {w | M.stepMark u w = i₀} from rfl,
        ← Measure.map_apply (measurable_pi_apply 0) (M.measurableSet_stepMark_eq u i₀),
        (hasLaw_eval_markJumpClockMeasure (ι := ι) 0).map_eq,
        M.jumpClockStepMeasure_stepMark_eq u i₀, ENNReal.ofReal_pos]
      exact div_pos (M.rate_pos u i₀) (M.totalRate_pos u)
    exact ENNReal.mul_pos hF_pos.ne' (ih _).ne'

/-- State reached after `L.length` jumps along a prescribed mark sequence `L`. -/
theorem stateAtStep_of_markPath {S ι : Type*} [Fintype ι] [Nonempty ι]
    (M : MarkJumpProcess S ι) (u : S) (L : List ι) {ω : JumpClockSpace ι}
    (hω : ∀ j : Fin L.length, M.markAtStep u ω j.1 = L[j]) :
    M.stateAtStep u ω L.length = L.foldl (fun s i ↦ M.step i s) u := by
  have hgen : ∀ k ≤ L.length,
      M.stateAtStep u ω k = (L.take k).foldl (fun s i ↦ M.step i s) u := fun k ↦ by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; rw [MarkJumpProcess.stateAtStep_succ, ← MarkJumpProcess.markAtStep_apply,
        ih (by omega), hω ⟨k, hk⟩, List.take_succ_eq_append_getElem hk, List.foldl_append]; rfl
  simpa using hgen L.length le_rfl

/-- Kac non-return bound for embedded invariant measures: if `u ∉ H` has probability at least
`ζ ^ K₀` of hitting `L ⊆ H` in `K₀` `stepEv`-steps (closed in `L`) and `H` is retained with
single-step probability `≥ η'`, then `μ.real {u} ≤ (1 - η') / ζ ^ K₀`. -/
theorem kac_notMem_invariant_le {S ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [Countable S]
    (P : MarkJumpProcess S ι) {μ : Measure S} [IsProbabilityMeasure μ]
    (hinv : P.embeddedKernel.Invariant μ) {K₀ : ℕ} (_hK₀ : 1 ≤ K₀) {L H : Set S} (hLH : L ⊆ H)
    (stepEv posEv : S → ι → Prop) {ζ η' : ℝ} (hζ : 0 < ζ) (hη0 : 0 ≤ η') (hη1 : η' < 1)
    (hpref_prob : ∀ u : S, ENNReal.ofReal (ζ ^ K₀) ≤
      markJumpClockMeasure ι {ω | ∀ j < K₀, stepEv (P.stateAtStep u ω j) (P.markAtStep u ω j)})
    (hpref_hit : ∀ (u : S) (ω : JumpClockSpace ι),
      (∀ j < K₀, stepEv (P.stateAtStep u ω j) (P.markAtStep u ω j)) → P.stateAtStep u ω K₀ ∈ L)
    (hL_closed : ∀ s ∈ L, ∀ i : ι, stepEv s i → P.step i s ∈ L)
    (hH_closed : ∀ s ∈ H, ∀ i : ι, posEv s i → P.step i s ∈ H)
    (hH_prob : ∀ s ∈ H, ENNReal.ofReal η' ≤ jumpClockStepMeasure ι {w | posEv s (P.stepMark s w)})
    {u : S} (hu : u ∉ H) : μ.real {u} ≤ (1 - η') / ζ ^ K₀ := by
  classical
  have hno_rev : ∀ {ω : JumpClockSpace ι},
      (∀ j < K₀, stepEv (P.stateAtStep u ω j) (P.markAtStep u ω j)) →
      ∀ j ∈ Finset.Icc 1 K₀, P.stateAtStep u ω j ≠ u := by
    intro ω hω m hm heq; obtain ⟨hm1, hmK⟩ := Finset.mem_Icc.mp hm
    let seq : ℕ → S := fun k ↦ P.stateAtStep u ω (k % m)
    let ω' : JumpClockSpace ι := fun k i ↦
      if i = P.markAtStep u ω (k % m) then 0 else P.rate (seq k) i
    have hmk_ω' (k : ℕ) (hk : P.stateAtStep u ω' k = seq k) :
        P.markAtStep u ω' k = P.markAtStep u ω (k % m) := by
      rw [P.markAtStep_apply, hk]
      refine P.stepMark_eq_of_lt _ (ω' k) fun j hj ↦ ?_
      dsimp only [ω']
      rw [P.scaledClock_apply, P.scaledClock_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hj, max_self, zero_div,
        max_eq_left (P.rate_pos _ _).le, div_self (P.rate_pos _ _).ne']; exact zero_lt_one
    have hω'_st : ∀ k : ℕ, P.stateAtStep u ω' k = seq k := fun k ↦ by
      induction k with
      | zero => simp [seq]
      | succ k ih =>
        rw [P.stateAtStep_succ, ← P.markAtStep_apply, ih, hmk_ω' k ih]; dsimp [seq]
        by_cases hmod : k % m + 1 < m
        · rw [show (k + 1) % m = k % m + 1 by
            rw [show k + 1 = m * (k / m) + (k % m + 1) by linarith [Nat.div_add_mod k m],
              Nat.mul_add_mod, Nat.mod_eq_of_lt hmod], P.stateAtStep_succ, ← P.markAtStep_apply]
        · have hmod_eq : k % m + 1 = m := by have := Nat.mod_lt k hm1; omega
          rw [show (k + 1) % m = 0 by
            rw [show k + 1 = m * (k / m + 1) by linarith [Nat.div_add_mod k m],
              Nat.mul_mod_right], P.stateAtStep_zero, P.markAtStep_apply,
            ← P.stateAtStep_succ, hmod_eq, heq]
    have hstep' (k : ℕ) : stepEv (P.stateAtStep u ω' k) (P.markAtStep u ω' k) := by
      rw [hω'_st k, hmk_ω' k (hω'_st k)]; exact hω (k % m) ((Nat.mod_lt k hm1).trans_le hmK)
    have hL_all (d : ℕ) : P.stateAtStep u ω' (K₀ + d) ∈ L := by
      induction d with
      | zero => simpa using hpref_hit u ω' fun j _ ↦ hstep' j
      | succ d ih =>
        rw [← Nat.add_assoc, P.stateAtStep_succ, ← P.markAtStep_apply]
        exact hL_closed _ ih _ (hstep' (K₀ + d))
    have hmem := hL_all (K₀ * m - K₀)
    rw [Nat.add_sub_cancel' (Nat.le_mul_of_pos_right K₀ hm1), hω'_st (K₀ * m)] at hmem
    dsimp [seq] at hmem; rw [Nat.mul_mod_left, P.stateAtStep_zero] at hmem; exact hu (hLH hmem)
  let G₀ : Set (JumpClockSpace ι) :=
    {ω | ∀ j < K₀, stepEv (P.stateAtStep u ω j) (P.markAtStep u ω j)}
  have hG₀_pre : IsPrefixMeasurableSet K₀ G₀ := by
    rw [show G₀ = ⋂ j ∈ Finset.range K₀,
        {ω | stepEv (P.stateAtStep u ω j) (P.markAtStep u ω j)} by ext ω; simp [G₀]]
    exact isPrefixMeasurableSet_biInter _ fun j hj ↦
      (P.isPrefixMeasurableSet_step_mark_pred u j stepEv).mono_le (Finset.mem_range.mp hj)
  have htail_ge (r : ℕ) : ENNReal.ofReal (ζ ^ K₀ * η' ^ r) ≤
      markJumpClockMeasure ι {ω | ∀ j ∈ Finset.Icc 1 (K₀ + r), P.stateAtStep u ω j ≠ u} := by
    let reach : (Fin K₀ → ι) → S := fun σ ↦ Fin.foldl K₀ (fun st k ↦ P.step (σ k) st) u
    have hreach_eq (σ : Fin K₀ → ι) (ω : JumpClockSpace ι)
        (hσ : ∀ k : Fin K₀, P.markAtStep u ω k.1 = σ k) : P.stateAtStep u ω K₀ = reach σ := by
      have hgen : ∀ (m : ℕ) (hm : m ≤ K₀), P.stateAtStep u ω m =
          Fin.foldl m (fun st (k : Fin m) ↦ P.step (σ ⟨k.1, k.2.trans_le hm⟩) st) u := fun m ↦ by
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm; rw [Fin.foldl_succ_last, P.stateAtStep_succ, ih (Nat.le_of_succ_le hm)]
          have hmk : P.stepMark (P.stateAtStep u ω m) (ω m) = σ ⟨m, hm⟩ := by
            simpa [P.markAtStep_apply] using hσ ⟨m, hm⟩
          rw [ih (Nat.le_of_succ_le hm)] at hmk; simp [hmk]
      simpa [reach] using hgen K₀ le_rfl
    let Gσ : (Fin K₀ → ι) → Set (JumpClockSpace ι) := fun σ ↦
      G₀ ∩ ⋂ k ∈ (Finset.univ : Finset (Fin K₀)), {ω | P.markAtStep u ω k.1 = σ k}
    have hG_union : G₀ = ⋃ σ ∈ (Finset.univ : Finset (Fin K₀ → ι)), Gσ σ := by
      ext ω; simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq, exists_true_left, Gσ]
      exact ⟨fun h ↦ ⟨fun k ↦ P.markAtStep u ω k.1, h, fun _ _ ↦ rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
    have hGσ_pre (σ) : IsPrefixMeasurableSet K₀ (Gσ σ) :=
      hG₀_pre.inter (isPrefixMeasurableSet_biInter _ fun k _ ↦
        (P.isPrefixMeasurableSet_step_mark_pred u k.1 (fun _ i ↦ i = σ k)).mono_le k.isLt)
    have hG_disj : ((Finset.univ : Finset (Fin K₀ → ι)) : Set (Fin K₀ → ι)).PairwiseDisjoint Gσ :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (funext fun k ↦
        ((Set.mem_iInter.mp (Set.mem_iInter.mp h1.2 k) (Finset.mem_univ k)).symm.trans
          (Set.mem_iInter.mp (Set.mem_iInter.mp h2.2 k) (Finset.mem_univ k))))
    let PosRun : S → Set (JumpClockSpace ι) := fun v ↦
      {ω' | ∀ j < r, posEv (P.stateAtStep v ω' j) (P.markAtStep v ω' j)}
    have hPos_meas (v) : MeasurableSet (PosRun v) := by
      rw [show PosRun v = ⋂ j ∈ Finset.range r,
          {ω' | posEv (P.stateAtStep v ω' j) (P.markAtStep v ω' j)} by ext ω'; simp [PosRun]]
      exact Finset.measurableSet_biInter _ fun j _ ↦
        (P.isPrefixMeasurableSet_step_mark_pred v j posEv).measurableSet
    let Hσ : (Fin K₀ → ι) → Set (JumpClockSpace ι) := fun σ ↦
      Gσ σ ∩ shiftJumpClock K₀ ⁻¹' PosRun (reach σ)
    have hH_disj : ((Finset.univ : Finset (Fin K₀ → ι)) : Set (Fin K₀ → ι)).PairwiseDisjoint Hσ :=
      fun σ₁ _ σ₂ _ hne ↦ (hG_disj (Finset.mem_univ σ₁) (Finset.mem_univ σ₂) hne).mono
        Set.inter_subset_left Set.inter_subset_left
    have hH_sub : (⋃ σ ∈ (Finset.univ : Finset (Fin K₀ → ι)), Hσ σ) ⊆
        {ω | ∀ j ∈ Finset.Icc 1 (K₀ + r), P.stateAtStep u ω j ≠ u} := by
      intro ω hω j hj
      simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff, Set.mem_preimage,
        exists_true_left, Hσ] at hω
      rcases hω with ⟨σ, ⟨hGω, hmk⟩, hpos⟩
      have hstK : P.stateAtStep u ω K₀ = reach σ := hreach_eq σ ω fun k ↦
        Set.mem_iInter.mp (Set.mem_iInter.mp hmk k) (Finset.mem_univ k)
      rw [Finset.mem_Icc] at hj
      by_cases hjK : j ≤ K₀
      · exact hno_rev hGω j (Finset.mem_Icc.mpr ⟨hj.1, hjK⟩)
      · obtain ⟨d, _⟩ := Nat.exists_eq_add_of_lt (by omega : K₀ < j)
        have hhat_all : ∀ s ≤ r, P.stateAtStep (reach σ) (shiftJumpClock K₀ ω) s ∈ H := fun s ↦ by
          induction s with
          | zero => intro _; simpa using hLH (hstK ▸ hpref_hit u ω hGω)
          | succ s ihs =>
            intro hs; rw [P.stateAtStep_succ, ← P.markAtStep_apply]
            exact hH_closed _ (ihs (by omega)) _ (hpos s (by omega))
        intro heq_u; have hmem := hhat_all (d + 1) (by omega)
        rw [← hstK, P.stateAtStep_shiftJumpClock, show d + 1 + K₀ = j by omega, heq_u] at hmem
        exact hu hmem
    calc ENNReal.ofReal (ζ ^ K₀ * η' ^ r)
        = ENNReal.ofReal (ζ ^ K₀) * ENNReal.ofReal (η' ^ r) :=
          ENNReal.ofReal_mul (pow_nonneg hζ.le _)
      _ ≤ markJumpClockMeasure ι G₀ * ENNReal.ofReal (η' ^ r) := by gcongr; exact hpref_prob u
      _ = ∑ σ : Fin K₀ → ι, markJumpClockMeasure ι (Gσ σ) * ENNReal.ofReal (η' ^ r) := by
          rw [← Finset.sum_mul, hG_union,
            measure_biUnion_finset hG_disj fun σ _ ↦ (hGσ_pre σ).measurableSet]
      _ ≤ ∑ σ : Fin K₀ → ι, markJumpClockMeasure ι (Hσ σ) :=
          Finset.sum_le_sum fun σ _ ↦ by
            change markJumpClockMeasure _ (Gσ σ) * ENNReal.ofReal (η' ^ r) ≤
              markJumpClockMeasure _ (Gσ σ ∩ shiftJumpClock K₀ ⁻¹' PosRun (reach σ))
            rw [markJumpClockMeasure_inter_preimage_shiftJumpClock (hGσ_pre σ) (hPos_meas _)]
            by_cases hne : (Gσ σ).Nonempty
            · obtain ⟨ω₀, hω₀⟩ := hne
              have hhat : reach σ ∈ H := hLH ((hreach_eq σ ω₀ fun k ↦
                Set.mem_iInter.mp (Set.mem_iInter.mp hω₀.2 k) (Finset.mem_univ k)) ▸
                hpref_hit u ω₀ hω₀.1)
              gcongr
              exact P.markJumpClockMeasure_stepPred_geom H posEv hη0 hH_closed hH_prob hhat r
            · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
      _ = markJumpClockMeasure ι (⋃ σ ∈ (Finset.univ : Finset (Fin K₀ → ι)), Hσ σ) :=
          (measure_biUnion_finset hH_disj fun σ _ ↦ (hGσ_pre σ).measurableSet.inter
            ((hPos_meas _).preimage (measurable_shiftJumpClock K₀))).symm
      _ ≤ markJumpClockMeasure ι {ω | ∀ j ∈ Finset.Icc 1 (K₀ + r), P.stateAtStep u ω j ≠ u} :=
          measure_mono hH_sub
  have hmean_ge : ENNReal.ofReal (ζ ^ K₀ / (1 - η')) ≤ P.embeddedKernel.meanReturnTime u := by
    rw [P.meanReturnTime_embeddedKernel_eq_tsum u]
    refine le_trans ?_ (Summable.tsum_le_tsum_of_inj (fun r ↦ K₀ + r)
      (fun _ _ h ↦ Nat.add_left_cancel h) (fun _ _ ↦ bot_le) (fun _ ↦ le_rfl)
      CompleteLattice.summable CompleteLattice.summable)
    rw [show ζ ^ K₀ / (1 - η') = ∑' r : ℕ, ζ ^ K₀ * η' ^ r by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hη0 hη1, div_eq_mul_inv],
      ENNReal.ofReal_tsum_of_nonneg (fun r ↦ mul_nonneg (pow_nonneg hζ.le _) (pow_nonneg hη0 r))
        ((summable_geometric_of_lt_one hη0 hη1).mul_left _)]
    exact tsum_le_tsum htail_ge
  have hinv_le : μ {u} ≤ ENNReal.ofReal ((1 - η') / ζ ^ K₀) :=
    (hinv.apply_singleton_le_inv_meanReturnTime u).trans ((ENNReal.inv_le_inv.mpr hmean_ge).trans_eq
      (by rw [← ENNReal.ofReal_inv_of_pos (div_pos (pow_pos hζ K₀) (sub_pos.mpr hη1)), inv_div]))
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hinv_le
  rwa [ENNReal.toReal_ofReal (div_nonneg (sub_pos.mpr hη1).le (pow_nonneg hζ.le K₀))] at hreal

/-- Asymptotic convergence to `0` of `(1 - z β ^ K) + K' * exp (-exp (β r) * exp (-β r (1-δ)) / K')`
when `z β → 1`, `r > 0`, and `δ > 0`. -/
theorem tendsto_pow_add_double_exp {z : ℝ → ℝ} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (K : ℕ) {K' : ℕ} (hK' : 0 < K') (hz : Filter.Tendsto z Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun β : ℝ ↦ (1 - z β ^ K) + (K' : ℝ) *
        Real.exp (-Real.exp (β * r) * (Real.exp (-β * r * (1 - δ)) / (K' : ℝ))))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun β : ℝ ↦ 1 - z β ^ K) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hz.pow K)
  have hhm := (tendsto_const_nhds (x := (K' : ℝ))).mul (Real.tendsto_exp_atBot.comp
    (Filter.tendsto_neg_atTop_atBot.comp ((Real.tendsto_exp_atTop.comp
      (Filter.Tendsto.atTop_mul_const (mul_pos hr hδ) Filter.tendsto_id)).atTop_div_const
        (Nat.cast_pos.mpr hK'))))
  rw [mul_zero] at hhm
  have h2 : Filter.Tendsto (fun β : ℝ ↦ (K' : ℝ) *
      Real.exp (-Real.exp (β * r) * (Real.exp (-β * r * (1 - δ)) / (K' : ℝ))))
      Filter.atTop (nhds 0) :=
    hhm.congr fun β ↦ by
      dsimp only [Function.comp_apply, id_eq]
      rw [show Real.exp (β * (r * δ)) = Real.exp (β * r) * Real.exp (-β * r * (1 - δ)) by
        rw [← Real.exp_add]; congr 1; ring]
      congr 2; ring
  simpa using h1.add h2

end Papers.arxiv_2607_19651
