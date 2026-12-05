module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Tang and Wenjing He,
   "On a problem of minimal additive complements for not eventually periodic S-difference sets",
   arXiv:2607.27059 (v1), https://arxiv.org/abs/2607.27059v1. Original paper copyright (c) 2026
   Min Tang and Wenjing He, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27059.CaseTwoParams

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.2 Step-Block Properties, FACT II, and Stage Bounds (`s₁ ≥ 2`)

This module establishes the extremal, consecutive-difference, interval-covering, and stage-bound
properties of the inductive blocks `V_m^{(1)}`, `V_m^{(2)}`, `V_m^{(3)}`, and `W_n` constructed in
`Papers.arxiv_2607_27059.CaseTwoParams` for Section 3.2 (Case 2: `s₁ ≥ 2`) of
`arXiv:2607.27059v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_27059.CaseTwo.V1_props`,
  `Papers.arxiv_2607_27059.CaseTwo.apFinset_wBase_subset_V1`:
  extrema, consecutive-difference property, and base-progression containment for `V_m^{(1)}`.
- `Papers.arxiv_2607_27059.CaseTwo.W0_add_C0_eq_Icc`,
  `Papers.arxiv_2607_27059.CaseTwo.dSeq_one_eq`,
  `Papers.arxiv_2607_27059.CaseTwo.mem_WSeq_add_CSeq_of_ge_A`,
  `Papers.arxiv_2607_27059.CaseTwo.dSeq_sub_le`,
  `Papers.arxiv_2607_27059.CaseTwo.dSeq_strictAnti`:
  initial sumset interval `W₀ + C₀`, negative interval coverage in `W_{m+1} + C_{m+1}`, and the
  consecutive-difference bound (FACT II) and strict anti-monotonicity of `d_n`.
- `Papers.arxiv_2607_27059.CaseTwo.buildV2Zero_props`,
  `Papers.arxiv_2607_27059.CaseTwo.buildStepBlock_props`,
  `Papers.arxiv_2607_27059.CaseTwo.buildV2UpTo_props`,
  `Papers.arxiv_2607_27059.CaseTwo.V2_props`:
  extrema, consecutive-difference property, and sub-block decomposition of `V_m^{(2)}`.
- `Papers.arxiv_2607_27059.CaseTwo.mid3`, `Papers.arxiv_2607_27059.CaseTwo.mid3_def`,
  `Papers.arxiv_2607_27059.CaseTwo.q3Val`, `Papers.arxiv_2607_27059.CaseTwo.q3Val_def`,
  `Papers.arxiv_2607_27059.CaseTwo.V3_eq_union`, `Papers.arxiv_2607_27059.CaseTwo.V3_props`:
  midpoint, tail length, decomposition, and extrema of `V_m^{(3)}`.
- `Papers.arxiv_2607_27059.CaseTwo.pref_props`,
  `Papers.arxiv_2607_27059.CaseTwo.WSeq_props`,
  `Papers.arxiv_2607_27059.CaseTwo.stage_bounds`,
  `Papers.arxiv_2607_27059.CaseTwo.WSeq_subset_of_le`,
  `Papers.arxiv_2607_27059.CaseTwo.WSeq_end_ext`:
  inductive extrema, consecutive differences, ordering bounds, and end-extension of `W_n`.

## Source correspondence

Corresponds to FACT II and properties `(iv-a)`–`(iv-h-2)` in Section 3.2 of `arXiv:2607.27059v1`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2607_27059.CaseTwo

/-! ### 1. Step 1 (`V1`) properties and FACT II -/

/-- Extrema and consecutive-difference property of the Step 1 block `V_m^{(1)}`. -/
theorem V1_props {S : Finset ℕ} (hS : IsCaseTwo S) (m : ℕ) :
    ∃ hne : (V1 S m).Nonempty,
      (V1 S m).min' hne = -2 * cVal S m (sMin S) + (sPick S : ℤ) ∧
      (V1 S m).max' hne = dSeq S (m + 1) - c1Seq S (m + 1) + (sMin S : ℤ) ∧
      HasConsecutiveDiffsIn (V1 S m) S := by
  have hs₁ := sMin_ge_two hS
  obtain ⟨_, hx_eq⟩ := xLenSeq_spec hS m
  let A := apFinset (-2 * cVal S m (sMin S)) (sPick S : ℤ) 1 (sMin S)
  let B := apFinset (wBase S m) (sMin S : ℤ) 1 (xLenSeq S m + 1)
  have hneA : A.Nonempty := apFinset_nonempty (by omega)
  have hneB : B.Nonempty := apFinset_nonempty (by omega)
  have hminA : A.min' hneA = -2 * cVal S m (sMin S) + (sPick S : ℤ) := by
    simpa [A] using min'_apFinset (by positivity) (show 1 ≤ sMin S by omega)
  have hmaxA : A.max' hneA = wBase S m := by
    simpa [A, wBase_def, mul_comm] using max'_apFinset (a := -2 * cVal S m (sMin S))
      (d := (sPick S : ℤ)) (by positivity) (show 1 ≤ sMin S by omega)
  have hminB : B.min' hneB = wBase S m + (sMin S : ℤ) := by
    simpa [B] using min'_apFinset (by positivity) (show 1 ≤ xLenSeq S m + 1 by omega)
  have hmaxB : B.max' hneB = dSeq S (m + 1) - c1Seq S (m + 1) + (sMin S : ℤ) := by
    have h := max'_apFinset (a := wBase S m) (d := (sMin S : ℤ))
      (by positivity) (show 1 ≤ xLenSeq S m + 1 by omega)
    dsimp only [B]; rw [h]; push_cast; linarith [hx_eq]
  have hltAB : A.max' hneA < B.min' hneB := by rw [hmaxA, hminB]; omega
  have hgapAB : ∃ s ∈ S, B.min' hneB - A.max' hneA = (s : ℤ) :=
    ⟨sMin S, sMin_mem hS, by rw [hmaxA, hminB]; ring⟩
  have hdiffA := hasConsecutiveDiffsIn_apFinset (a := -2 * cVal S m (sMin S))
    (d := (sPick S : ℤ)) (m := 1) (n := sMin S) (by linarith [sPick_pos_z hS])
    ⟨sPick S, sPick_mem hS, rfl⟩
  have hdiffB := hasConsecutiveDiffsIn_apFinset (a := wBase S m)
    (d := (sMin S : ℤ)) (m := 1) (n := xLenSeq S m + 1) (by omega) ⟨sMin S, sMin_mem hS, rfl⟩
  refine ⟨V1_eq_union S m ▸ hneA.mono Finset.subset_union_left, ?_, ?_,
    V1_eq_union S m ▸ hdiffA.union_of_lt hdiffB hneA hneB hltAB hgapAB⟩
  · simp only [V1_eq_union]; rw [min'_union_of_max'_le_min' hneA hneB hltAB.le, hminA]
  · simp only [V1_eq_union]; rw [max'_union_of_max'_le_min' hneA hneB hltAB.le, hmaxB]

/-- Inclusion of the `0`-indexed base progression `apFinset (wBase S m) s₁ 0 (x_m + 1)` into
`V_m^{(1)}`. -/
theorem apFinset_wBase_subset_V1 {S : Finset ℕ} (hS : IsCaseTwo S) (m : ℕ) :
    apFinset (wBase S m) (sMin S : ℤ) 0 (xLenSeq S m + 1) ⊆ V1 S m := by
  have hs₁ := sMin_ge_two hS
  intro z hz
  obtain ⟨t, _, htn, rfl⟩ := mem_apFinset_iff.mp hz
  rw [V1_eq_union, Finset.mem_union]
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · exact Or.inl (mem_apFinset_iff.mpr ⟨sMin S, by omega, le_rfl, by rw [wBase_def]; ring⟩)
  · exact Or.inr (mem_apFinset_iff.mpr ⟨t, ht_pos, htn, rfl⟩)

/-- Exact interval characterization `W₀ + C₀ = [-s₁ * s - s₁, s₁ * s + 2 s₁ - 1]`. -/
theorem W0_add_C0_eq_Icc {S : Finset ℕ} (hS : IsCaseTwo S) :
    WSeq S 0 + CSeq S 0 =
      Finset.Icc (-(sMin S : ℤ) * (S.brauerPosBound : ℤ) - (sMin S : ℤ))
        ((sMin S : ℤ) * (S.brauerPosBound : ℤ) + 2 * (sMin S : ℤ) - 1) := by
  have hs₁ := sMin_ge_two hS
  apply Finset.Subset.antisymm
  · intro z hz
    obtain ⟨w, hw, c, hc, rfl⟩ := Finset.mem_add.mp hz
    rw [WSeq_zero, mem_apFinset_iff] at hw
    obtain ⟨t, _, htn, rfl⟩ := hw
    rw [CSeq_zero, cBlock_def, c1Seq_zero, Finset.mem_Icc] at hc
    rw [Finset.mem_Icc]
    have ht_le : (t : ℤ) ≤ 2 * (S.brauerPosBound : ℤ) + 2 := by exact_mod_cast htn
    exact ⟨by nlinarith, by nlinarith⟩
  · have hsub := Icc_subset_apFinset_add_cBlock (s₁ := sMin S) (K := 2 * S.brauerPosBound + 2)
      (by omega) 0 (c1Seq S 0)
    rw [← WSeq_zero, ← CSeq_zero] at hsub
    refine Finset.Subset.trans (fun z hz ↦ ?_) hsub
    rw [Finset.mem_Icc] at hz ⊢; rw [c1Seq_zero]; push_cast; exact ⟨by linarith, by linarith⟩

/-- Explicit formula `d₁ = -s₁ * s - s₁ - r`. -/
theorem dSeq_one_eq {S : Finset ℕ} (hS : IsCaseTwo S) :
    dSeq S 1 = -(sMin S : ℤ) * (S.brauerPosBound : ℤ) - (sMin S : ℤ) - (rParam S : ℤ) := by
  have hs₁ := sMin_ge_two hS
  have hsB := sPick_lt_brauer hS
  let L : ℤ := -(sMin S : ℤ) * (S.brauerPosBound : ℤ) - (sMin S : ℤ)
  have hmax_eq : maxNegNotMem (WSeq S 0 + CSeq S 0) = L - 1 := by
    apply le_antisymm
    · by_contra! hgt
      let z := maxNegNotMem (WSeq S 0 + CSeq S 0)
      have hz0 : z < 0 := maxNegNotMem_lt_zero _
      have hz_mem : z ∈ WSeq S 0 + CSeq S 0 := by
        rw [W0_add_C0_eq_Icc hS, Finset.mem_Icc]
        exact ⟨by dsimp only [z]; omega, by dsimp only [L, z] at hgt hz0 ⊢; nlinarith⟩
      exact maxNegNotMem_notMem _ hz_mem
    · refine le_maxNegNotMem_of_notMem (by dsimp only [L]; nlinarith) ?_
      rw [W0_add_C0_eq_Icc hS, Finset.mem_Icc]; omega
  rw [dSeq_succ, hmax_eq]; dsimp only [L]; ring

/-- Negative integers in `[wBase S m + c_{m+1}^{(s₁)}, 0)` lie in `W_{m+1} + C_{m+1}`. -/
theorem mem_WSeq_add_CSeq_of_ge_A {S : Finset ℕ} (hS : IsCaseTwo S) (m : ℕ) {z : ℤ}
    (hlo : wBase S m + cVal S (m + 1) (sMin S) ≤ z) (hz0 : z < 0) :
    z ∈ WSeq S (m + 1) + CSeq S (m + 1) := by
  have hs₁ := sMin_ge_two hS
  have hr_lt : (rParam S : ℤ) < (sMin S : ℤ) := by exact_mod_cast rParam_lt_sMin hS
  obtain ⟨_, hx_eq⟩ := xLenSeq_spec hS m
  by_cases hhi : z ≤ dSeq S (m + 1) + (sMin S : ℤ)
  · have htiling := Icc_subset_apFinset_add_cBlock (s₁ := sMin S) (K := xLenSeq S m + 1)
      (by omega) (wBase S m) (c1Seq S (m + 1))
    have hz_in : z ∈ Finset.Icc (wBase S m + c1Seq S (m + 1) - (sMin S : ℤ) + 1)
        (wBase S m + c1Seq S (m + 1) + (sMin S : ℤ) * ((xLenSeq S m + 1 : ℕ) : ℤ)) := by
      rw [Finset.mem_Icc]
      have hA : wBase S m + c1Seq S (m + 1) - (sMin S : ℤ) + 1 =
          wBase S m + cVal S (m + 1) (sMin S) := by rw [cVal_def]; ring
      rw [hA]; push_cast; exact ⟨hlo, by linarith [hx_eq]⟩
    exact Finset.add_subset_add
      ((apFinset_wBase_subset_V1 hS m).trans (WSeq_succ_subsets S m).2.1)
      (CSeq_succ_subsets S m).2 (htiling hz_in)
  · have hgt_prev : maxNegNotMem (WSeq S m + CSeq S m) < z := by
      have := dSeq_succ S m; linarith
    exact Finset.add_subset_add (WSeq_succ_subsets S m).1 (CSeq_succ_subsets S m).1
      (mem_of_maxNegNotMem_lt hgt_prev hz0)

/-- Consecutive difference bound `d_{n+1} - d_n ≤ -s₁ * s - s₁ - r + 1`. -/
theorem dSeq_sub_le {S : Finset ℕ} (hS : IsCaseTwo S) (n : ℕ) :
    dSeq S (n + 1) - dSeq S n ≤
      -(sMin S : ℤ) * (S.brauerPosBound : ℤ) - (sMin S : ℤ) - (rParam S : ℤ) + 1 := by
  rcases n with _ | m
  · rw [dSeq_one_eq hS, dSeq_zero]; linarith
  · obtain ⟨hx_gt, hx_eq⟩ := xLenSeq_spec hS m
    have hxb : (sMin S : ℤ) * (S.brauerPosBound : ℤ) ≤ (sMin S : ℤ) * (xLenSeq S m : ℤ) :=
      mul_le_mul_of_nonneg_left
        (by exact_mod_cast (show S.brauerPosBound ≤ xLenSeq S m by omega)) (by positivity)
    have hmax_le : maxNegNotMem (WSeq S (m + 1) + CSeq S (m + 1)) ≤
        dSeq S (m + 1) - (sMin S : ℤ) * (S.brauerPosBound : ℤ) - (sMin S : ℤ) := by
      by_contra! hgt
      refine maxNegNotMem_notMem (WSeq S (m + 1) + CSeq S (m + 1))
        (mem_WSeq_add_CSeq_of_ge_A hS m ?_ (maxNegNotMem_lt_zero _))
      rw [cVal_def]; linarith
    rw [dSeq_succ S (m + 1)]; linarith

/-- Strict anti-monotonicity `d_{k₂} + s₁ * s + s₁ + r - 1 ≤ d_{k₁}` whenever `k₁ < k₂`. -/
theorem dSeq_strictAnti {S : Finset ℕ} (hS : IsCaseTwo S) {k₁ k₂ : ℕ} (hlt : k₁ < k₂) :
    dSeq S k₂ + (sMin S : ℤ) * (S.brauerPosBound : ℤ) + (sMin S : ℤ) + (rParam S : ℤ) - 1 ≤
      dSeq S k₁ := by
  have hs₁ := sMin_ge_two hS
  have hr := rParam_pos hS
  induction k₂ with
  | zero => omega
  | succ k₂ ih =>
    have hstep := dSeq_sub_le hS k₂
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt'
    · linarith
    · have hprev := ih hlt'; nlinarith

/-! ### 2. Step 2 (`V2`), Step 3 (`V3`), and stage bounds -/

/-- Brauer threshold gap `S.brauerPosBound < d_k - d_{k+1} - 1 - sⱼ * h` across consecutive
thresholds. -/
theorem step2_gap_gt_brauer {S : Finset ℕ} (hS : IsCaseTwo S) (k : ℕ) :
    (S.brauerPosBound : ℤ) <
      dSeq S k - dSeq S (k + 1) - 1 - (sPick S : ℤ) * (hParam S : ℤ) := by
  have hs₁ := sMin_ge_two hS
  have hr := rParam_pos hS
  have hd_diff := dSeq_sub_le hS k
  let sMax := S.max' (hneS hS)
  have hsj_h : sPick S * hParam S ≤ sMax * (sMin S - 1) :=
    Nat.mul_le_mul (S.le_max' _ (sPick_mem hS)) (hParam_le hS)
  have hsj_h_z : (sPick S : ℤ) * (hParam S : ℤ) ≤ (sMax : ℤ) * ((sMin S : ℤ) - 1) := by
    have hcast : ((sPick S * hParam S : ℕ) : ℤ) ≤ ((sMax * (sMin S - 1) : ℕ) : ℤ) :=
      Nat.cast_le.mpr hsj_h
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at hcast; exact hcast
  have hmul_z : (sMin S : ℤ) * (sMax : ℤ) ≤ (S.brauerPosBound : ℤ) := by
    exact_mod_cast sMin_mul_max_le_brauer hS
  nlinarith

/-- Extrema, consecutive-difference property, and prefix upper bound for a Brauer chain glued at
`mid` to a finite arithmetic-progression tail. -/
theorem apChain_union_tail_props {S : Finset ℕ} (hS : IsCaseTwo S)
    {steps : List ℕ} (hsteps : steps ≠ []) (hmem_steps : ∀ s ∈ steps, s ∈ S)
    (hspan_eq : ∀ c : ℕ → ℕ, apChainSpan c steps = ∑ s ∈ S, (s : ℤ) * (c s : ℤ))
    {start mid : ℤ} (hbrauer : (S.brauerPosBound : ℤ) < mid - start)
    {step tLen : ℕ} (hstep_mem : step ∈ S) :
    let U := apChain start (brauerPick S (mid - start)) steps ∪
      apFinset mid (step : ℤ) 0 tLen
    ∃ hne : U.Nonempty,
      U.min' hne = start + (steps.head hsteps : ℤ) ∧
      U.max' hne = mid + (step : ℤ) * (tLen : ℤ) ∧
      HasConsecutiveDiffsIn U S ∧
      (∀ x ∈ apChain start (brauerPick S (mid - start)) steps, x ≤ mid) := by
  intro U
  obtain ⟨hc_pos, hc_sum⟩ := brauerPick_spec hS.1 (posS hS) hS.2.2 hbrauer
  obtain ⟨hneA, hminA, hmaxA, hdiffA⟩ := apChain_props (S := S)
    (coeff := brauerPick S (mid - start)) steps start hsteps hmem_steps
    (fun s hs ↦ posS hS s (hmem_steps s hs)) (fun s hs ↦ hc_pos s (hmem_steps s hs))
  rw [hspan_eq, hc_sum] at hmaxA
  have hmaxA' : (apChain start (brauerPick S (mid - start)) steps).max' hneA = mid := by
    linarith
  let T := apFinset mid (step : ℤ) 0 tLen
  have hstep_pos : 0 < step := posS hS step hstep_mem
  have hneT : T.Nonempty := apFinset_nonempty (Nat.zero_le _)
  have hminT : T.min' hneT = mid := by
    simpa [T] using min'_apFinset (by positivity) (Nat.zero_le tLen)
  have hmaxT : T.max' hneT = mid + (step : ℤ) * (tLen : ℤ) :=
    max'_apFinset (by positivity) (Nat.zero_le tLen)
  have hdiffT : HasConsecutiveDiffsIn T S :=
    hasConsecutiveDiffsIn_apFinset (by exact_mod_cast hstep_pos) ⟨step, hstep_mem, rfl⟩
  have heqAT := hmaxA'.trans hminT.symm
  refine ⟨hneA.mono Finset.subset_union_left, ?_, ?_,
    hdiffA.union_of_max_eq_min hdiffT hneA hneT heqAT,
    fun x hx ↦ hmaxA' ▸ Finset.le_max' _ x hx⟩
  · rw [min'_union_of_max'_le_min' hneA hneT heqAT.le, hminA]
  · rw [max'_union_of_max'_le_min' hneA hneT heqAT.le, hmaxT]

/-- Extrema, consecutive-difference property, and tail decomposition of the initial Step 2
sub-block `V_m^{(2,0)}`. -/
theorem buildV2Zero_props {S : Finset ℕ} (hS : IsCaseTwo S) (m : ℕ) :
    let V0 := buildV2Zero S (dSeq S m) (dSeq S (m + 1)) (c1Seq S (m + 1))
    let mid := (dSeq S m - c1Seq S (m + 1) - 1) - (sPick S : ℤ) * (hParam S : ℤ)
    ∃ hne : V0.Nonempty,
      V0.min' hne = dSeq S (m + 1) - c1Seq S (m + 1) + (sMin S : ℤ) ∧
      V0.max' hne = dSeq S m - c1Seq S (m + 1) - 1 ∧ HasConsecutiveDiffsIn V0 S ∧
      (∀ x ∈ V0, x ≤ mid ∨ x ∈ apFinset mid (sPick S : ℤ) 0 (hParam S)) := by
  intro V0 mid
  have hgap : (S.brauerPosBound : ℤ) < mid - (dSeq S (m + 1) - c1Seq S (m + 1)) := by
    dsimp only [mid]; linarith [step2_gap_gt_brauer hS m]
  obtain ⟨hne, hmin, hmax, hdiff, hle⟩ := apChain_union_tail_props hS (List.cons_ne_nil _ _)
    (fun s hs ↦ (mem_sOrder_iff (sMin_mem hS)).mp hs) (apChainSpan_sOrder (sMin_mem hS)) hgap
    (tLen := hParam S) (sPick_mem hS)
  change V0.min' hne = _ at hmin; change V0.max' hne = _ at hmax
  simp only [List.head_cons] at hmin
  refine ⟨hne, hmin, by rw [hmax]; dsimp only [mid]; ring, hdiff, fun x hx ↦ ?_⟩
  exact (Finset.mem_union.mp hx).imp (hle x) id

/-- Extrema, consecutive-difference property, and tail decomposition of an intermediate Step 2
sub-block bridging `d_{k+1} - c_{m+1}^{(1)} - 1` to `d_k - c_{m+1}^{(1)} - 1`. -/
theorem buildStepBlock_props {S : Finset ℕ} (hS : IsCaseTwo S) (m k : ℕ) :
    let B := buildStepBlock S (dSeq S k) (dSeq S (k + 1)) (c1Seq S (m + 1))
    let mid := (dSeq S k - c1Seq S (m + 1) - 1) - (sPick S : ℤ) * (hParam S : ℤ)
    ∃ hne : B.Nonempty,
      B.min' hne = dSeq S (k + 1) - c1Seq S (m + 1) - 1 + (sPick S : ℤ) ∧
      B.max' hne = dSeq S k - c1Seq S (m + 1) - 1 ∧ HasConsecutiveDiffsIn B S ∧
      (∀ x ∈ B, x ≤ mid ∨ x ∈ apFinset mid (sPick S : ℤ) 0 (hParam S)) := by
  intro B mid
  have hgap : (S.brauerPosBound : ℤ) < mid - (dSeq S (k + 1) - c1Seq S (m + 1) - 1) := by
    dsimp only [mid]; linarith [step2_gap_gt_brauer hS k]
  obtain ⟨hne, hmin, hmax, hdiff, hle⟩ := apChain_union_tail_props hS (List.cons_ne_nil _ _)
    (fun s hs ↦ (mem_sOrder_iff (sPick_mem hS)).mp hs) (apChainSpan_sOrder (sPick_mem hS))
    hgap (tLen := hParam S) (sPick_mem hS)
  change B.min' hne = _ at hmin; change B.max' hne = _ at hmax
  simp only [List.head_cons] at hmin
  refine ⟨hne, hmin, by rw [hmax]; dsimp only [mid]; ring, hdiff, fun x hx ↦ ?_⟩
  exact (Finset.mem_union.mp hx).imp (hle x) id

/-- Extrema, consecutive-difference property, and membership decomposition of `buildV2UpTo` at
depth `t ≤ m`. -/
theorem buildV2UpTo_props {S : Finset ℕ} (hS : IsCaseTwo S) (m t : ℕ) (ht : t ≤ m) :
    let Vt := buildV2UpTo S (stage S (m + 1)).dArr m (c1Seq S (m + 1)) t
    ∃ hne : Vt.Nonempty,
      Vt.min' hne = dSeq S (m + 1) - c1Seq S (m + 1) + (sMin S : ℤ) ∧
      Vt.max' hne = dSeq S (m - t) - c1Seq S (m + 1) - 1 ∧ HasConsecutiveDiffsIn Vt S ∧
      ∀ x, x ∈ Vt ↔ x ∈ buildV2Zero S (dSeq S m) (dSeq S (m + 1)) (c1Seq S (m + 1)) ∨
        ∃ k, m - t ≤ k ∧ k < m ∧
          x ∈ buildStepBlock S (dSeq S k) (dSeq S (k + 1)) (c1Seq S (m + 1)) := by
  induction t with
  | zero =>
    have hd_m := stage_dArr_eq S (m := m + 1) (k := m) (by omega)
    have hd_m1 := stage_dArr_eq S (m := m + 1) (k := m + 1) le_rfl
    obtain ⟨hne, hmin, hmax, hdiff, _⟩ := buildV2Zero_props hS m
    simp only [buildV2UpTo_zero, hd_m, hd_m1, Nat.sub_zero]
    exact ⟨hne, hmin, hmax, hdiff, fun _ ↦
      ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, _, hlt, _⟩ ↦ absurd hlt (by omega)⟩⟩
  | succ t ih =>
    have hsj_pos := sPick_pos_z hS
    obtain ⟨hneA, hminA, hmaxA, hdiffA, hmemA⟩ := ih (by omega)
    let k := m - (t + 1)
    have hk_succ : k + 1 = m - t := by omega
    have hdk := stage_dArr_eq S (m := m + 1) (k := k) (by omega)
    have hdk1 := stage_dArr_eq S (m := m + 1) (k := k + 1) (by omega)
    obtain ⟨hneB, hminB, hmaxB, hdiffB, _⟩ := buildStepBlock_props hS m k
    let A := buildV2UpTo S (stage S (m + 1)).dArr m (c1Seq S (m + 1)) t
    let B := buildStepBlock S (dSeq S k) (dSeq S (k + 1)) (c1Seq S (m + 1))
    have hEq : buildV2UpTo S (stage S (m + 1)).dArr m (c1Seq S (m + 1)) (t + 1) = A ∪ B := by
      simp [buildV2UpTo_succ, A, B, k, hdk, hdk1]
    have hltAB : A.max' hneA < B.min' hneB := by rw [hmaxA, ← hk_succ, hminB]; omega
    have hgapAB : ∃ s ∈ S, B.min' hneB - A.max' hneA = (s : ℤ) :=
      ⟨sPick S, sPick_mem hS, by rw [hmaxA, ← hk_succ, hminB]; ring⟩
    refine ⟨hEq ▸ hneA.mono Finset.subset_union_left, ?_, ?_,
      hEq ▸ hdiffA.union_of_lt hdiffB hneA hneB hltAB hgapAB, fun x ↦ ?_⟩
    · simp only [hEq]; rw [min'_union_of_max'_le_min' hneA hneB hltAB.le, hminA]
    · simp only [hEq]; rw [max'_union_of_max'_le_min' hneA hneB hltAB.le, hmaxB]
    · rw [hEq, Finset.mem_union, hmemA x]
      refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim Or.inl fun ⟨j, _, hjlt, hxj⟩ ↦
          Or.inr ⟨j, by omega, hjlt, hxj⟩) (fun hxB ↦ Or.inr ⟨k, le_rfl, by omega, hxB⟩), ?_⟩
      rintro (hx0 | ⟨j, hjk, hjlt, hxj⟩)
      · exact Or.inl (Or.inl hx0)
      · rcases Nat.eq_or_lt_of_le hjk with rfl | _
        · exact Or.inr hxj
        · exact Or.inl (Or.inr ⟨j, by omega, hjlt, hxj⟩)

/-- Extrema, consecutive-difference property, and sub-block membership characterization of the
Step 2 block `V_m^{(2)}`. -/
theorem V2_props {S : Finset ℕ} (hS : IsCaseTwo S) (m : ℕ) :
    ∃ hne : (V2 S m).Nonempty,
      (V2 S m).min' hne = dSeq S (m + 1) - c1Seq S (m + 1) + (sMin S : ℤ) ∧
      (V2 S m).max' hne = dSeq S 0 - c1Seq S (m + 1) - 1 ∧ HasConsecutiveDiffsIn (V2 S m) S ∧
      ∀ x, x ∈ V2 S m ↔ x ∈ buildV2Zero S (dSeq S m) (dSeq S (m + 1)) (c1Seq S (m + 1)) ∨
        ∃ k < m, x ∈ buildStepBlock S (dSeq S k) (dSeq S (k + 1)) (c1Seq S (m + 1)) := by
  obtain ⟨hne, hmin, hmax, hdiff, hmem⟩ := buildV2UpTo_props hS m m le_rfl
  rw [Nat.sub_self] at hmax
  refine ⟨hne, hmin, hmax, hdiff, fun x ↦ ?_⟩
  have hx := hmem x; rw [Nat.sub_self] at hx; rw [V2_def]
  simpa only [Nat.zero_le, true_and] using hx

/-- Auxiliary midpoint `mid₃` separating the Step 3 Brauer chain from the step-`s₁` tail. -/
noncomputable def mid3 (S : Finset ℕ) (m : ℕ) : ℤ :=
  let s₁ : ℤ := (sMin S : ℤ)
  let uVal : ℤ := -2 * cVal S (m + 1) (sMin S) + cVal S m (sMin S) + c1Seq S (m + 1)
  0 - cVal S m (sMin S) - c1Seq S (m + 1) - (s₁ - uVal % s₁)

/-- Definitional unfolding of `mid3`. -/
theorem mid3_def (S : Finset ℕ) (m : ℕ) :
    mid3 S m =
      let s₁ : ℤ := (sMin S : ℤ)
      let uVal : ℤ := -2 * cVal S (m + 1) (sMin S) + cVal S m (sMin S) + c1Seq S (m + 1)
      0 - cVal S m (sMin S) - c1Seq S (m + 1) - (s₁ - uVal % s₁) := rfl

/-- Length `q₃` of the step-`s₁` arithmetic progression tail in `V_m^{(3)}`. -/
noncomputable def q3Val (S : Finset ℕ) (m : ℕ) : ℕ :=
  ((-2 * cVal S (m + 1) (sMin S) - mid3 S m) / (sMin S : ℤ)).toNat

/-- Definitional unfolding of `q3Val`. -/
theorem q3Val_def (S : Finset ℕ) (m : ℕ) :
    q3Val S m = ((-2 * cVal S (m + 1) (sMin S) - mid3 S m) / (sMin S : ℤ)).toNat := rfl

/-- Brauer span bound `S.brauerPosBound < mid3 S m - (-1 - c_{m+1}^{(1)} - 1)` for Step 3. -/
theorem mid3_span_gt_brauer {S : Finset ℕ} (hS : IsCaseTwo S) (m : ℕ) :
    (S.brauerPosBound : ℤ) < mid3 S m - (-1 - c1Seq S (m + 1) - 1) := by
  have hs₁ := sMin_ge_two hS
  have hc_prev := cVal_last_le_zero_sub hS m
  have ha_nn : 0 ≤ (-2 * cVal S (m + 1) (sMin S) + cVal S m (sMin S) + c1Seq S (m + 1)) %
      (sMin S : ℤ) := Int.emod_nonneg _ (by omega)
  dsimp only [mid3]; nlinarith

/-- Decomposition of `V_m^{(3)}` as the union of its Brauer chain and step-`s₁` tail. -/
theorem V3_eq_union (S : Finset ℕ) (m : ℕ) :
    V3 S m = apChain (-1 - c1Seq S (m + 1) - 1)
      (brauerPick S (mid3 S m - (-1 - c1Seq S (m + 1) - 1))) (sOrder S (sPick S)) ∪
      apFinset (mid3 S m) (sMin S : ℤ) 0 (q3Val S m) := by
  simp only [V3_def, buildV3_def, mid3, q3Val, cVal_def, zero_sub]

/-- Extrema, consecutive-difference property, tail inclusion, and endpoint equation of the
Step 3 block `V_m^{(3)}`. -/
theorem V3_props {S : Finset ℕ} (hS : IsCaseTwo S) (m : ℕ) :
    ∃ hne : (V3 S m).Nonempty,
      (V3 S m).min' hne = dSeq S 0 - c1Seq S (m + 1) - 1 + (sPick S : ℤ) ∧
      (V3 S m).max' hne = -2 * cVal S (m + 1) (sMin S) ∧
      HasConsecutiveDiffsIn (V3 S m) S ∧
      apFinset (mid3 S m) (sMin S : ℤ) 0 (q3Val S m) ⊆ V3 S m ∧
      mid3 S m + (sMin S : ℤ) * (q3Val S m : ℤ) = -2 * cVal S (m + 1) (sMin S) := by
  have hs₁ := sMin_ge_two hS
  let uVal : ℤ := -2 * cVal S (m + 1) (sMin S) + cVal S m (sMin S) + c1Seq S (m + 1)
  have hu_pos : 0 < uVal := by
    have hlt_c := cVal_last_strictAnti hS (Nat.lt_succ_self m)
    have hc_neg := (c1Seq_lt_cVal_last hS (m + 1)).2
    dsimp only [uVal]; rw [cVal_def] at hlt_c ⊢; linarith
  have hq3_mul : mid3 S m + (sMin S : ℤ) * (q3Val S m : ℤ) = -2 * cVal S (m + 1) (sMin S) := by
    have hdiff_eq : -2 * cVal S (m + 1) (sMin S) - mid3 S m =
        uVal + ((sMin S : ℤ) - uVal % (sMin S : ℤ)) := by dsimp only [mid3, uVal]; ring
    have hdiv_mod := Int.mul_ediv_add_emod uVal (sMin S : ℤ)
    have hq_eq : uVal + ((sMin S : ℤ) - uVal % (sMin S : ℤ)) =
        (sMin S : ℤ) * (uVal / (sMin S : ℤ) + 1) := by linarith
    have hq_nn : 0 ≤ uVal / (sMin S : ℤ) + 1 := by
      have := Int.ediv_nonneg hu_pos.le (by omega : (0 : ℤ) ≤ (sMin S : ℤ)); omega
    dsimp only [q3Val]
    rw [hdiff_eq, hq_eq, Int.mul_ediv_cancel_left _ (by omega), Int.toNat_of_nonneg hq_nn,
      ← hq_eq, ← hdiff_eq]; ring
  obtain ⟨hne, hmin, hmax, hdiff, _⟩ := apChain_union_tail_props hS (List.cons_ne_nil _ _)
    (fun s hs ↦ (mem_sOrder_iff (sPick_mem hS)).mp hs) (apChainSpan_sOrder (sPick_mem hS))
    (mid3_span_gt_brauer hS m) (tLen := q3Val S m) (sMin_mem hS)
  simp only [List.head_cons] at hmin
  have hEq := V3_eq_union S m
  refine ⟨hEq ▸ hne, ?_, ?_, hEq ▸ hdiff, hEq ▸ Finset.subset_union_right, hq3_mul⟩
  · simp only [hEq, dSeq_zero]; exact hmin
  · simp only [hEq]; exact hmax.trans hq3_mul

/-- Extrema and consecutive-difference property of the intermediate union
`W_m ∪ V_m^{(1)} ∪ V_m^{(2)}`. -/
theorem pref_props {S : Finset ℕ} (hS : IsCaseTwo S) (m : ℕ)
    {hneW : (WSeq S m).Nonempty} (hminW : (WSeq S m).min' hneW = 0)
    (hmaxW : (WSeq S m).max' hneW = -2 * cVal S m (sMin S))
    (hdiffW : HasConsecutiveDiffsIn (WSeq S m) S) :
    let Pref := WSeq S m ∪ V1 S m ∪ V2 S m
    ∃ hne : Pref.Nonempty,
      Pref.min' hne = 0 ∧ Pref.max' hne = dSeq S 0 - c1Seq S (m + 1) - 1 ∧
      HasConsecutiveDiffsIn Pref S := by
  have hsj_pos := sPick_pos_z hS
  obtain ⟨hne1, hmin1, hmax1, hdiff1⟩ := V1_props hS m
  obtain ⟨hne2, hmin2, hmax2, hdiff2, _⟩ := V2_props hS m
  have hlt01 : (WSeq S m).max' hneW < (V1 S m).min' hne1 := by rw [hmaxW, hmin1]; omega
  have hgap01 : ∃ s ∈ S, (V1 S m).min' hne1 - (WSeq S m).max' hneW = (s : ℤ) :=
    ⟨sPick S, sPick_mem hS, by rw [hmaxW, hmin1]; ring⟩
  let U1 := WSeq S m ∪ V1 S m
  have hneU1 : U1.Nonempty := hneW.mono Finset.subset_union_left
  have hminU1 : U1.min' hneU1 = 0 := by
    rw [min'_union_of_max'_le_min' hneW hne1 hlt01.le, hminW]
  have hmaxU1 : U1.max' hneU1 = dSeq S (m + 1) - c1Seq S (m + 1) + (sMin S : ℤ) := by
    rw [max'_union_of_max'_le_min' hneW hne1 hlt01.le, hmax1]
  have hdiffU1 := hdiffW.union_of_lt hdiff1 hneW hne1 hlt01 hgap01
  have heq12 := hmaxU1.trans hmin2.symm
  refine ⟨hneU1.mono Finset.subset_union_left, ?_, ?_,
    hdiffU1.union_of_max_eq_min hdiff2 hneU1 hne2 heq12⟩
  · rw [min'_union_of_max'_le_min' hneU1 hne2 heq12.le, hminU1]
  · rw [max'_union_of_max'_le_min' hneU1 hne2 heq12.le, hmax2]

/-- Inductive extrema `min' = 0`, `max' = -2 c_n^{(s₁)}`, and consecutive-difference property of
`W_n` for every stage `n`. -/
theorem WSeq_props {S : Finset ℕ} (hS : IsCaseTwo S) (n : ℕ) :
    ∃ hne : (WSeq S n).Nonempty,
      (WSeq S n).min' hne = 0 ∧ (WSeq S n).max' hne = -2 * cVal S n (sMin S) ∧
      HasConsecutiveDiffsIn (WSeq S n) S := by
  have hs₁ := sMin_ge_two hS
  have hsj_pos := sPick_pos_z hS
  induction n with
  | zero =>
    have hne0 : (WSeq S 0).Nonempty := apFinset_nonempty (Nat.zero_le _)
    refine ⟨hne0, ?_, ?_, ?_⟩
    · simpa [WSeq_zero] using min'_apFinset (by positivity)
        (Nat.zero_le (2 * S.brauerPosBound + 2))
    · have hmax0 : (WSeq S 0).max' hne0 = 0 + (sMin S : ℤ) * ↑(2 * S.brauerPosBound + 2) :=
        max'_apFinset (a := 0) (d := (sMin S : ℤ)) (by positivity)
          (Nat.zero_le (2 * S.brauerPosBound + 2))
      rw [hmax0, cVal_def, c1Seq_zero]; push_cast; ring
    · rw [WSeq_zero]
      exact hasConsecutiveDiffsIn_apFinset (by omega) ⟨sMin S, sMin_mem hS, rfl⟩
  | succ m ih =>
    obtain ⟨hneW, hminW, hmaxW, hdiffW⟩ := ih
    obtain ⟨hneP, hminP, hmaxP, hdiffP⟩ := pref_props hS m hminW hmaxW hdiffW
    obtain ⟨hne3, hmin3, hmax3, hdiff3, _, _⟩ := V3_props hS m
    have hlt23 : (WSeq S m ∪ V1 S m ∪ V2 S m).max' hneP < (V3 S m).min' hne3 := by
      rw [hmaxP, hmin3]; omega
    have hgap23 : ∃ s ∈ S, (V3 S m).min' hne3 - (WSeq S m ∪ V1 S m ∪ V2 S m).max' hneP = (s : ℤ) :=
      ⟨sPick S, sPick_mem hS, by rw [hmaxP, hmin3]; ring⟩
    have hEq := WSeq_succ S m
    refine ⟨hEq ▸ hneP.mono Finset.subset_union_left, ?_, ?_,
      hEq ▸ hdiffP.union_of_lt hdiff3 hneP hne3 hlt23 hgap23⟩
    · simp only [hEq]; rw [min'_union_of_max'_le_min' hneP hne3 hlt23.le, hminP]
    · simp only [hEq]; rw [max'_union_of_max'_le_min' hneP hne3 hlt23.le, hmax3]

/-- Joint interval bounds for `W_m`, `V_m^{(1)}`, `V_m^{(2)}`, and `V_m^{(3)}` at stage `m`. -/
theorem stage_bounds {S : Finset ℕ} (hS : IsCaseTwo S) (m : ℕ) :
    (∀ x ∈ WSeq S m, 0 ≤ x ∧ x ≤ -2 * cVal S m (sMin S)) ∧
    (∀ x ∈ V1 S m, -2 * cVal S m (sMin S) + (sPick S : ℤ) ≤ x ∧
      x ≤ dSeq S (m + 1) - c1Seq S (m + 1) + (sMin S : ℤ)) ∧
    (∀ x ∈ V2 S m, dSeq S (m + 1) - c1Seq S (m + 1) + (sMin S : ℤ) ≤ x ∧
      x ≤ dSeq S 0 - c1Seq S (m + 1) - 1) ∧
    (∀ x ∈ V3 S m, dSeq S 0 - c1Seq S (m + 1) - 1 + (sPick S : ℤ) ≤ x ∧
      x ≤ -2 * cVal S (m + 1) (sMin S)) ∧
    dSeq S (m + 1) - c1Seq S (m + 1) + (sMin S : ℤ) ≤ dSeq S 0 - c1Seq S (m + 1) - 1 ∧
    dSeq S 0 - c1Seq S (m + 1) - 1 + (sPick S : ℤ) ≤ -2 * cVal S (m + 1) (sMin S) := by
  obtain ⟨hneW, hminW, hmaxW, _⟩ := WSeq_props hS m
  obtain ⟨hne1, hmin1, hmax1, _⟩ := V1_props hS m
  obtain ⟨hne2, hmin2, hmax2, _, _⟩ := V2_props hS m
  obtain ⟨hne3, hmin3, hmax3, _, _, _⟩ := V3_props hS m
  exact ⟨fun x hx ↦ ⟨hminW ▸ Finset.min'_le _ x hx, hmaxW ▸ Finset.le_max' _ x hx⟩,
    fun x hx ↦ ⟨hmin1 ▸ Finset.min'_le _ x hx, hmax1 ▸ Finset.le_max' _ x hx⟩,
    fun x hx ↦ ⟨hmin2 ▸ Finset.min'_le _ x hx, hmax2 ▸ Finset.le_max' _ x hx⟩,
    fun x hx ↦ ⟨hmin3 ▸ Finset.min'_le _ x hx, hmax3 ▸ Finset.le_max' _ x hx⟩,
    hmin2 ▸ hmax2 ▸ Finset.min'_le_max' _ hne2,
    hmin3 ▸ hmax3 ▸ Finset.min'_le_max' _ hne3⟩

/-- Monotonicity `W_m ⊆ W_n` whenever `m ≤ n`. -/
theorem WSeq_subset_of_le {S : Finset ℕ} {m n : ℕ} (hmn : m ≤ n) :
    WSeq S m ⊆ WSeq S n := by
  induction n with
  | zero => obtain rfl : m = 0 := Nat.le_zero.mp hmn; exact Finset.Subset.rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact Finset.Subset.rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (WSeq_succ_subsets S n).1

/-- End-extension lower bound `-2 c_m^{(s₁)} + sⱼ ≤ y` for every newly adjoined element
`y ∈ W_{m+1} \ W_m`. -/
theorem WSeq_end_ext {S : Finset ℕ} (hS : IsCaseTwo S) (m : ℕ) {y : ℤ}
    (hy : y ∈ WSeq S (m + 1)) (hy_not : y ∉ WSeq S m) :
    -2 * cVal S m (sMin S) + (sPick S : ℤ) ≤ y := by
  have hs₁_z := sMin_ge_two_z hS
  obtain ⟨_, hb1, hb2, hb3, hle2, _⟩ := stage_bounds hS m
  obtain ⟨hx_gt, hx_eq⟩ := xLenSeq_spec hS m
  have hle1 : -2 * cVal S m (sMin S) + (sPick S : ℤ) ≤
      dSeq S (m + 1) - c1Seq S (m + 1) + (sMin S : ℤ) := by
    rw [wBase_def] at hx_eq; nlinarith [sPick_pos_z hS]
  rw [WSeq_succ, Finset.mem_union, Finset.mem_union, Finset.mem_union] at hy
  rcases hy with ((hyW | hy1) | hy2) | hy3
  · exact absurd hyW hy_not
  · exact (hb1 y hy1).1
  · linarith [(hb2 y hy2).1]
  · linarith [(hb3 y hy3).1, sPick_pos_z hS]

end Papers.arxiv_2607_27059.CaseTwo
