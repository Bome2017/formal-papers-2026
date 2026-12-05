module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "On Constructive
   Connectedness Properties", arXiv:2606.08455 (v1, June 2026),
   https://arxiv.org/abs/2606.08455. Original paper copyright (c) 2026 Douglas S. Bridges,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_2606_08455.BrouwerianCounterexample

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Classical Topological Obstructions to Continuous `LLPO` and Root Selection

Classically under standard Lean axioms, `LLPO` holds (`llpo_classical`), so the Brouwerian
implications `(connected → O-connected) → LLPO` and `(connected → C-connected) → LLPO` have a
classically true conclusion. To capture the constructive non-computability content of Bishop's
counterexample (`On_constructive_connectedness_properties.tex`, ll. 356–384) as refutable
classical theorems, this module proves three topological impossibility witnesses:

1. No continuous selector `ξ : [-1 / 2, 1 / 2] → ℝ` chooses a root `ξ c ∈ [0, 1]` of
   `bishopCounterexampleFn c` across parameters `c ∈ [-1 / 2, 1 / 2]`
   (`not_exists_continuous_preimage_zero_bishopCounterexampleFn`).
2. On the sequential subspace `LLPOSeqSpace` of Baire space `ℕ → ℕ`, no Boolean decision function
   continuous at `zeroSeq` can decide `LLPO` (`not_continuousAt_llpo_selector`).
3. On `LLPOSeqSpace`, no selector `ξ : LLPOSeqSpace → ℝ` continuous at `zeroSeq` can choose a root
   `ξ a ∈ [0, 1]` of `bishopCounterexampleFn (bishopSignedReal a.1)`
   (`not_continuousAt_root_selector_on_llpoSeqSpace`).

## Main declarations

- `Papers.arxiv_2606_08455.not_exists_continuous_preimage_zero_bishopCounterexampleFn`
- `Papers.arxiv_2606_08455.LLPOSeqSpace`, `Papers.arxiv_2606_08455.zeroSeq`,
  `Papers.arxiv_2606_08455.singleOneSeq`, `Papers.arxiv_2606_08455.tendsto_singleOneSeq_atTop`
- `Papers.arxiv_2606_08455.not_continuousAt_llpo_selector`,
  `Papers.arxiv_2606_08455.not_continuousAt_root_selector_on_llpoSeqSpace`

## Source correspondence

- `On_constructive_connectedness_properties.tex`
  (`arXiv:2606.08455v1`), `\subsection{Concluding remarks}`, ll. 356–384 (essential
  non-constructivity of `connected → O-connected` and `connected → C-connected`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08455

open Filter Set
open scoped Topology

section TopologicalObstructions

/-- No continuous selector `ξ : [-1 / 2, 1 / 2] → ℝ` chooses a root `ξ c ∈ [0, 1]` of
`bishopCounterexampleFn c` for every parameter `c ∈ [-1 / 2, 1 / 2]`. -/
theorem not_exists_continuous_preimage_zero_bishopCounterexampleFn :
    ¬ ∃ ξ : ↥(Set.Icc (-1 / 2 : ℝ) (1 / 2)) → ℝ,
      Continuous ξ ∧
        ∀ c : ↥(Set.Icc (-1 / 2 : ℝ) (1 / 2)),
          ξ c ∈ Set.Icc (0 : ℝ) 1 ∧ bishopCounterexampleFn c.1 (ξ c) = 0 := by
  rintro ⟨ξ, hcont, hspec⟩
  let z₀ : ↥(Set.Icc (-1 / 2 : ℝ) (1 / 2)) := ⟨0, by norm_num, by norm_num⟩
  let cPos : ℕ → ↥(Set.Icc (-1 / 2 : ℝ) (1 / 2)) := fun n ↦
    ⟨(1 : ℝ) / (2 * ((n : ℝ) + 1)), by
      have hpos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
      have hle : (1 : ℝ) / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact ⟨by linarith, hle⟩⟩
  let cNeg : ℕ → ↥(Set.Icc (-1 / 2 : ℝ) (1 / 2)) := fun n ↦
    ⟨-(1 : ℝ) / (2 * ((n : ℝ) + 1)), by
      have hpos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
      have hle : (1 : ℝ) / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have heq : -(1 : ℝ) / (2 * ((n : ℝ) + 1)) = -(1 / (2 * ((n : ℝ) + 1))) := by ring
      rw [heq]
      exact ⟨by linarith, by linarith⟩⟩
  have hcPos_tendsto : Filter.Tendsto cPos Filter.atTop (𝓝 z₀) := by
    rw [Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff]
    have hfun : (Subtype.val ∘ cPos) = fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) :=
      funext fun n ↦ by dsimp [cPos]; field_simp
    rw [hfun]
    simpa [z₀] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)
  have hcNeg_tendsto : Filter.Tendsto cNeg Filter.atTop (𝓝 z₀) := by
    rw [Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff]
    have hfun : (Subtype.val ∘ cNeg) = fun n : ℕ ↦ (-1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) :=
      funext fun n ↦ by dsimp [cNeg]; field_simp
    rw [hfun]
    simpa [z₀] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (-1 / 2 : ℝ)
  have hlt_third : ∀ n : ℕ, ξ (cPos n) < 1 / 3 := fun n ↦ by
    by_contra hge
    have hc1 : (cPos n).1 < 1 := by
      have := (cPos n).2.2
      linarith
    have hle := le_zero_of_bishopCounterexampleFn_eq_zero_of_third_le hc1
      (le_of_not_gt hge) (hspec (cPos n)).2
    have hpos : (0 : ℝ) < (cPos n).1 := by dsimp only [cPos]; positivity
    linarith
  have hgt_two_thirds : ∀ n : ℕ, 2 / 3 < ξ (cNeg n) := fun n ↦ by
    by_contra hle
    have hc1 : (-1 : ℝ) < (cNeg n).1 := by
      have := (cNeg n).2.1
      linarith
    have hge := zero_le_of_bishopCounterexampleFn_eq_zero_of_le_two_thirds hc1
      (le_of_not_gt hle) (hspec (cNeg n)).2
    have hneg : (cNeg n).1 < 0 := by
      have heq : (cNeg n).1 = -(1 / (2 * ((n : ℝ) + 1))) := by dsimp only [cNeg]; ring
      rw [heq, neg_lt_zero]
      positivity
    linarith
  have hξ_le : ξ z₀ ≤ 1 / 3 :=
    le_of_tendsto (hcont.continuousAt.tendsto.comp hcPos_tendsto)
      (Filter.Eventually.of_forall fun n ↦ (hlt_third n).le)
  have hξ_ge : 2 / 3 ≤ ξ z₀ :=
    ge_of_tendsto (hcont.continuousAt.tendsto.comp hcNeg_tendsto)
      (Filter.Eventually.of_forall fun n ↦ (hgt_two_thirds n).le)
  linarith

/-- The sequential domain of binary sequences `a : ℕ → ℕ` with at most one term equal to `1`
(`a m * a n = 0` for `m ≠ n`), equipped with the subspace topology from Baire space `ℕ → ℕ`. -/
abbrev LLPOSeqSpace : Type :=
  {a : ℕ → ℕ // IsBinarySeq a ∧ AtMostOneOne a}

/-- The all-zero sequence in `LLPOSeqSpace`. -/
def zeroSeq : LLPOSeqSpace :=
  ⟨fun _ ↦ 0, isBinarySeq_iff.mpr fun _ ↦ Or.inl rfl,
    atMostOneOne_iff.mpr fun _ _ _ ↦ by simp⟩

/-- Equational unfolding of `zeroSeq`. -/
theorem zeroSeq_def :
    zeroSeq = ⟨fun _ ↦ 0, isBinarySeq_iff.mpr fun _ ↦ Or.inl rfl,
      atMostOneOne_iff.mpr fun _ _ _ ↦ by simp⟩ := by
  rfl

/-- Sequence value of `zeroSeq`. -/
@[simp]
theorem coe_zeroSeq (n : ℕ) : zeroSeq.1 n = 0 := by
  rfl

/-- The sequence in `LLPOSeqSpace` taking value `1` at index `m` and `0` elsewhere. -/
def singleOneSeq (m : ℕ) : LLPOSeqSpace :=
  ⟨fun n ↦ if n = m then 1 else 0,
    isBinarySeq_iff.mpr fun n ↦ by split_ifs <;> simp,
    atMostOneOne_iff.mpr fun i j hij ↦ by split_ifs with hi hj <;> simp_all⟩

/-- Equational unfolding of `singleOneSeq`. -/
theorem singleOneSeq_def (m : ℕ) :
    singleOneSeq m = ⟨fun n ↦ if n = m then 1 else 0,
      isBinarySeq_iff.mpr fun n ↦ by split_ifs <;> simp,
      atMostOneOne_iff.mpr fun i j hij ↦ by split_ifs with hi hj <;> simp_all⟩ := by
  rfl

/-- Sequence value of `singleOneSeq`. -/
@[simp]
theorem coe_singleOneSeq (m n : ℕ) : (singleOneSeq m).1 n = if n = m then 1 else 0 := by
  rfl

/-- The value of `bishopSignedReal` on `singleOneSeq m` is `(-1) ^ m / 2 ^ (m + 1)`. -/
theorem bishopSignedReal_singleOneSeq (m : ℕ) :
    bishopSignedReal (singleOneSeq m).1 = (-1 : ℝ) ^ m / (2 : ℝ) ^ (m + 1) :=
  bishopSignedReal_single_one (by simp) fun k hk ↦ by simp [hk]

/-- As `m → ∞`, `singleOneSeq m` converges to `zeroSeq` in `LLPOSeqSpace`. -/
theorem tendsto_singleOneSeq_atTop :
    Filter.Tendsto singleOneSeq Filter.atTop (𝓝 zeroSeq) := by
  rw [Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff, tendsto_pi_nhds]
  intro n
  refine tendsto_atTop_of_eventually_const (i₀ := n + 1) fun m hm ↦ ?_
  have hne : n ≠ m := by omega
  simp [hne]

/-- **Sequential topological impossibility of `LLPO`**: no Boolean decision function
`dec : LLPOSeqSpace → Bool` continuous at `zeroSeq` can validly decide `LLPO` on all sequences in
`LLPOSeqSpace`. -/
theorem not_continuousAt_llpo_selector (dec : LLPOSeqSpace → Bool)
    (hcont : ContinuousAt dec zeroSeq) :
    ¬ ∀ a : LLPOSeqSpace,
      (dec a = false → ∀ k : ℕ, a.1 (2 * k) = 0) ∧
      (dec a = true → ∀ k : ℕ, a.1 (2 * k + 1) = 0) := by
  intro hvalid
  have heven_tendsto : Filter.Tendsto (fun k : ℕ ↦ singleOneSeq (2 * k)) Filter.atTop (𝓝 zeroSeq) :=
    tendsto_singleOneSeq_atTop.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have hodd_tendsto :
      Filter.Tendsto (fun k : ℕ ↦ singleOneSeq (2 * k + 1)) Filter.atTop (𝓝 zeroSeq) :=
    tendsto_singleOneSeq_atTop.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  cases h0 : dec zeroSeq
  · have hev : ∀ᶠ k : ℕ in Filter.atTop, dec (singleOneSeq (2 * k)) = false := by
      have hnhds : {b : Bool | b = false} ∈ 𝓝 (dec zeroSeq) :=
        (isOpen_discrete _).mem_nhds h0
      exact (hcont.tendsto.comp heven_tendsto).eventually hnhds
    obtain ⟨k, hk⟩ := hev.exists
    have hbad := (hvalid (singleOneSeq (2 * k))).1 hk k
    simp at hbad
  · have hev : ∀ᶠ k : ℕ in Filter.atTop, dec (singleOneSeq (2 * k + 1)) = true := by
      have hnhds : {b : Bool | b = true} ∈ 𝓝 (dec zeroSeq) :=
        (isOpen_discrete _).mem_nhds h0
      exact (hcont.tendsto.comp hodd_tendsto).eventually hnhds
    obtain ⟨k, hk⟩ := hev.exists
    have hbad := (hvalid (singleOneSeq (2 * k + 1))).2 hk k
    simp at hbad

/-- **Sequential topological impossibility of root selection for Bishop's map**: no selector
`ξ : LLPOSeqSpace → ℝ` continuous at `zeroSeq` satisfies `ξ a ∈ [0, 1]` and
`bishopCounterexampleFn (bishopSignedReal a.1) (ξ a) = 0` for all `a : LLPOSeqSpace`. -/
theorem not_continuousAt_root_selector_on_llpoSeqSpace (ξ : LLPOSeqSpace → ℝ)
    (hcont : ContinuousAt ξ zeroSeq) :
    ¬ ∀ a : LLPOSeqSpace,
      ξ a ∈ Set.Icc (0 : ℝ) 1 ∧ bishopCounterexampleFn (bishopSignedReal a.1) (ξ a) = 0 := by
  intro hspec
  have heven_tendsto : Filter.Tendsto (fun k : ℕ ↦ singleOneSeq (2 * k)) Filter.atTop (𝓝 zeroSeq) :=
    tendsto_singleOneSeq_atTop.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have hodd_tendsto :
      Filter.Tendsto (fun k : ℕ ↦ singleOneSeq (2 * k + 1)) Filter.atTop (𝓝 zeroSeq) :=
    tendsto_singleOneSeq_atTop.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have heven_lt : ∀ k : ℕ, ξ (singleOneSeq (2 * k)) < 1 / 3 := fun k ↦ by
    by_contra hge
    have hc_mem := bishopSignedReal_mem_Ioo (singleOneSeq (2 * k)).2.1
      (singleOneSeq (2 * k)).2.2
    have hle := le_zero_of_bishopCounterexampleFn_eq_zero_of_third_le hc_mem.2
      (le_of_not_gt hge) (hspec (singleOneSeq (2 * k))).2
    rw [bishopSignedReal_singleOneSeq, Even.neg_one_pow (even_two_mul k)] at hle
    have hpos : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ (2 * k + 1) := by positivity
    linarith
  have hodd_gt : ∀ k : ℕ, 2 / 3 < ξ (singleOneSeq (2 * k + 1)) := fun k ↦ by
    by_contra hle
    have hc_mem := bishopSignedReal_mem_Ioo (singleOneSeq (2 * k + 1)).2.1
      (singleOneSeq (2 * k + 1)).2.2
    have hge := zero_le_of_bishopCounterexampleFn_eq_zero_of_le_two_thirds hc_mem.1
      (le_of_not_gt hle) (hspec (singleOneSeq (2 * k + 1))).2
    rw [bishopSignedReal_singleOneSeq, Odd.neg_one_pow (odd_two_mul_add_one k), neg_div] at hge
    have hpos : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ (2 * k + 2) := by positivity
    linarith
  have hξ_le : ξ zeroSeq ≤ 1 / 3 :=
    le_of_tendsto (hcont.tendsto.comp heven_tendsto)
      (Filter.Eventually.of_forall fun k ↦ (heven_lt k).le)
  have hξ_ge : 2 / 3 ≤ ξ zeroSeq :=
    ge_of_tendsto (hcont.tendsto.comp hodd_tendsto)
      (Filter.Eventually.of_forall fun k ↦ (hodd_gt k).le)
  linarith

end TopologicalObstructions

end Papers.arxiv_2606_08455
