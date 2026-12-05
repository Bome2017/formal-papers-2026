module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MD Nazmul Alam Shanto, Md. Tanzeem Rahat,
   Md. Manzurul Hasan, "Permutation Matching Under Parikh Budgets: Linear-Time Detection,
   Packing, and Disjoint Selection", arXiv:2601.09577v1, https://arxiv.org/abs/2601.09577v1.
   Original paper copyright (c) 2026 MD Nazmul Alam Shanto, Md. Tanzeem Rahat, Md. Manzurul Hasan,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09577.WordRAM.MFSP
public import Papers.arxiv_2601_09577.WordRAM.Packing

/-!
# Concrete Non-Vacuity Witnesses and Figure Examples

This module provides non-degenerate intended-domain concrete witnesses corresponding to Figures 2,
3, and 4 of Shanto, Rahat, and Hasan (`arXiv:2601.09577v1`, `fig:prelim-diff`, `fig:mfsp`,
`fig:packing`), confirming joint satisfiability of all hypotheses in Theorems 1–6 and of the
Word-RAM admissibility predicates (`PermFits`, `MfspFits`, `GreedyScanFits`).

## Main definitions

* `Papers.arxiv_2601_09577.fig2Instance`: the Figure 2 (`fig:prelim-diff`, `main.tex:238-257`)
  instance `T = abcabd`, `P = bac` over `Σ = {a, b, c, d}`.
* `Papers.arxiv_2601_09577.fig3Instance`: the Figure 3 (`fig:mfsp`, `main.tex:485-490`) MFSP
  instance `T = abacbbadc`, `P = aabbc` (supply `a:2, b:2, c:1`) over `Σ = {a, b, c, d}`.
* `Papers.arxiv_2601_09577.packingInstance`: a non-trivial overlapping-cluster instance
  `T = dabcabdcbab`, `P = abc` over `Σ = {a, b, c, d}` with `ℳ = {1, 2, 3, 7, 8}` and optimal
  non-overlapping selection `{1, 7}`.

## Main results

* `fig2_permMatch_witness`: verifies Algorithm 1 (Theorems 1–2) and all-matches enumeration on
  `fig2Instance`, together with `PermFits fig2Instance 8`.
* `fig3_mfsp_witness`: verifies Algorithm 2 (Theorems 3–4) on `fig3Instance` (`L⋆ = 5`, optimal
  feasible substring of length `5`), together with `MfspFits fig3Instance 8`.
* `packing_witness`: verifies Algorithm 3 (Theorems 5–6) on `packingInstance`
  (`ℳ = {1, 2, 3, 7, 8}`, maximum non-overlapping packing `{1, 7}` of cardinality `2`), together
  with `PermFits` and `GreedyScanFits`.
-/

public section

namespace Papers.arxiv_2601_09577

open Cslib.WordRAM

/-- Figure 2 (`fig:prelim-diff`, `main.tex:238-257`): `T = abcabd`, `P = bac` over
`Σ = {0, 1, 2, 3}` (`a=0, b=1, c=2, d=3`). -/
def fig2Instance : BudgetInstance where
  sigma := 4
  pat := [1, 0, 2]
  txt := [0, 1, 2, 0, 1, 3]

/-- Figure 3 (`fig:mfsp`, `main.tex:485-490`): `T = abacbbadc`, `P = aabbc` (supply
`a:2, b:2, c:1, d:0`) over `Σ = {0, 1, 2, 3}`. -/
def fig3Instance : BudgetInstance where
  sigma := 4
  pat := [0, 0, 1, 1, 2]
  txt := [0, 1, 0, 2, 1, 1, 0, 3, 2]

/-- Overlapping-cluster packing instance (`Σ = {0, 1, 2, 3}`): `P = [0, 1, 2]` (`m = 3`) in
`T = [3, 0, 1, 2, 0, 1, 3, 2, 1, 0, 2]` (`n = 11`), with matches `ℳ = {1, 2, 3, 7, 8}` and
maximum disjoint selection `{1, 7}`. -/
def packingInstance : BudgetInstance where
  sigma := 4
  pat := [0, 1, 2]
  txt := [3, 0, 1, 2, 0, 1, 3, 2, 1, 0, 2]

/-- Standalone Algorithm 3 match-array input matching `packingInstance` (`ℳ = {1, 2, 3, 7, 8}`). -/
def packingScanInput : GreedyScanInput where
  patLen := 3
  matchBits := [0, 1, 1, 1, 0, 0, 0, 1, 1]

private theorem window3_eq {T : List ℕ} {i : ℕ} (h : i + 3 ≤ T.length) :
    window T i 3 = [T[i]'(by omega), T[i + 1]'(by omega), T[i + 2]'(by omega)] := by
  rw [window_cons_shift (by omega), window_cons_shift (by omega),
    window_cons_shift (by omega), window_zero_len]

private theorem length_eq_sum_freq4 :
    ∀ L : List ℕ, (∀ c ∈ L, c < 4) →
      L.length = freq L 0 + freq L 1 + freq L 2 + freq L 3
  | [], _ => by simp
  | a :: as, h => by
    have ha : a < 4 := h a (List.mem_cons_self ..)
    have ih := length_eq_sum_freq4 as fun c hc ↦ h c (List.mem_cons_of_mem a hc)
    simp only [List.length_cons, freq_cons]
    match a with
    | 0 | 1 | 2 | 3 => simp; omega
    | _ + 4 => omega

private theorem freq_pos_of_mem_nat : ∀ {L : List ℕ} {c : ℕ}, c ∈ L → 0 < freq L c
  | [], _, h => absurd h List.not_mem_nil
  | a :: as, c, h => by
    rw [freq_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · simp
    · have := freq_pos_of_mem_nat h'; omega

private theorem eq_of_pairwise_lt_mem {L₁ L₂ : List ℕ}
    (h₁ : L₁.Pairwise (· < ·)) (h₂ : L₂.Pairwise (· < ·))
    (hmem : ∀ i, i ∈ L₁ ↔ i ∈ L₂) : L₁ = L₂ :=
  ((List.perm_ext_iff_of_nodup (h₁.imp ne_of_lt) (h₂.imp ne_of_lt)).mpr hmem).eq_of_pairwise'
    (h₁.imp le_of_lt) (h₂.imp le_of_lt)

/-- Joint non-vacuity witness for Theorems 1 and 2 on `fig2Instance` (`T = abcabd`, `P = bac`):
`PermFits fig2Instance 8`, `hasPermMatch = 1`, `allMatches = [0, 1, 2]`, and `permMatchCode`
halts in `≤ 400` Word-RAM instructions with `out = 1`. -/
theorem fig2_permMatch_witness :
    PermFits fig2Instance 8 ∧
    fig2Instance.pat.length ≤ fig2Instance.txt.length ∧
    fig2Instance.hasPermMatch = 1 ∧
    fig2Instance.allMatches = [0, 1, 2] ∧
    (∃ y, ExecWithin 8 permMatchCode (Data.init fig2Instance.encode) y 400 ∧
      y.regs PermReg.out = 1) := by
  have hval : fig2Instance.Valid := by
    rw [BudgetInstance.valid_iff]
    decide
  have hfit : PermFits fig2Instance 8 := by
    refine ⟨hval, ?_⟩
    simp only [fig2Instance, Fits]
    norm_num
  have hmn : fig2Instance.pat.length ≤ fig2Instance.txt.length := by decide
  have hall : fig2Instance.allMatches = [0, 1, 2] := by
    rw [fig2Instance.allMatches_eq_permMatchAll hval]
    refine eq_of_pairwise_lt_mem (pairwise_lt_permMatchAll _ _) (by decide) fun i ↦ ?_
    rw [mem_permMatchAll_iff, freq_window_eq_iff_fin hval, fig2Instance.patFin_length,
      fig2Instance.txtFin_length]
    simp only [fig2Instance, List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil,
      or_false]
    constructor
    · rintro ⟨hi, hfreq⟩
      match i with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr (Or.inl rfl)
      | 2 => exact Or.inr (Or.inr rfl)
      | 3 =>
        exfalso
        have h3 := congrFun hfreq 3
        rw [window3_eq (by decide)] at h3
        simp at h3
      | _ + 4 => omega
    · rintro (rfl | rfl | rfl)
      · refine ⟨by omega, funext fun c ↦ ?_⟩
        rw [window3_eq (by decide)]; simp; omega
      · refine ⟨by omega, funext fun c ↦ ?_⟩
        rw [window3_eq (by decide)]; simp; omega
      · refine ⟨by omega, funext fun c ↦ ?_⟩
        rw [window3_eq (by decide)]; simp; omega
  have hdec : fig2Instance.hasPermMatch = 1 := by
    rw [fig2Instance.hasPermMatch_eq_decide hval]
    have h0 : 0 ∈ permMatchAll (fig2Instance.txtFin hval) (fig2Instance.patFin hval) := by
      rw [← fig2Instance.allMatches_eq_permMatchAll hval, hall]; simp
    have ht : permMatchDecide (fig2Instance.txtFin hval) (fig2Instance.patFin hval) = true := by
      rw [permMatchDecide_eq_true_iff]
      exact ⟨0, (mem_permMatchAll_iff ..).mp h0⟩
    rw [ite_eq_left ht]
  obtain ⟨y, hex, hout, _⟩ := permMatchCode_exec fig2Instance hfit
  exact ⟨hfit, hmn, hdec, hall, ⟨y, hex.mono (by simp [fig2Instance]), by rw [hout, hdec]⟩⟩

/-- Joint non-vacuity witness for Theorems 3 and 4 on `fig3Instance` (`T = abacbbadc`, `P = aabbc`):
`MfspFits fig3Instance 8`, `mfspSubstr` is feasible of optimal length `5`, and `mfspCode` halts
in `≤ 500` Word-RAM instructions computing `fig3Instance.mfspOutput`. -/
theorem fig3_mfsp_witness :
    MfspFits fig3Instance 8 ∧
    fig3Instance.pat.length ≤ fig3Instance.txt.length ∧
    IsFeasible fig3Instance.pat (mfspSubstr fig3Instance.txt fig3Instance.pat) ∧
    (mfspRun fig3Instance.txt fig3Instance.pat).bestLen = 5 ∧
    (mfspSubstr fig3Instance.txt fig3Instance.pat).length = 5 ∧
    (∃ y, ExecWithin 8 mfspCode (Data.init fig3Instance.encode) y 500 ∧
      outputList y.mem (y.regs MfspReg.out) = fig3Instance.mfspOutput) := by
  have hval : fig3Instance.Valid := by
    rw [BudgetInstance.valid_iff]
    decide
  have hfit : MfspFits fig3Instance 8 := by
    refine ⟨hval, ?_⟩
    simp only [fig3Instance, Fits]
    norm_num
  have hmn : fig3Instance.pat.length ≤ fig3Instance.txt.length := by decide
  have hfeas : IsFeasible fig3Instance.pat (mfspSubstr fig3Instance.txt fig3Instance.pat) :=
    mfsp_feasible fig3Instance.txt fig3Instance.pat
  have hlen_eq : (mfspSubstr fig3Instance.txt fig3Instance.pat).length =
      (mfspRun fig3Instance.txt fig3Instance.pat).bestLen :=
    mfsp_length_eq fig3Instance.txt fig3Instance.pat
  have hsub05 : subwordRange fig3Instance.txt 0 5 = [0, 1, 0, 2, 1] := by
    rw [subwordRange_extend_right (by omega) (by decide),
      subwordRange_extend_right (by omega) (by decide),
      subwordRange_extend_right (by omega) (by decide),
      subwordRange_extend_right (by omega) (by decide),
      subwordRange_extend_right (by omega) (by decide),
      subwordRange_eq_nil le_rfl]
    rfl
  have hfeas05 : IsFeasible fig3Instance.pat (subwordRange fig3Instance.txt 0 5) := by
    rw [hsub05, isFeasible_iff]
    intro c
    simp only [fig3Instance, freq_cons, freq_nil]
    omega
  have hge5 : 5 ≤ (mfspRun fig3Instance.txt fig3Instance.pat).bestLen := by
    have hfeas' : IsFeasible fig3Instance.pat (subword fig3Instance.txt 0 4) := by
      rwa [subword_eq_subwordRange]
    have h := mfsp_optimal fig3Instance.txt fig3Instance.pat (l := 0) (r := 4)
      (by omega) (by decide) hfeas'
    omega
  have hle5 : (mfspRun fig3Instance.txt fig3Instance.pat).bestLen ≤ 5 := by
    rw [← hlen_eq]
    have hlt4 : ∀ c ∈ mfspSubstr fig3Instance.txt fig3Instance.pat, c < 4 := by
      intro c hc
      have hfc : 0 < freq (mfspSubstr fig3Instance.txt fig3Instance.pat) c :=
        freq_pos_of_mem_nat hc
      have hfp : 0 < freq fig3Instance.pat c := lt_of_lt_of_le hfc ((isFeasible_iff ..).mp hfeas c)
      by_contra hge4
      have hcnot : c ∉ fig3Instance.pat := fun hmem ↦
        hge4 ((fig3Instance.valid_iff.mp hval).1 c hmem)
      rw [freq_eq_zero_of_notMem hcnot] at hfp
      omega
    rw [length_eq_sum_freq4 _ hlt4]
    have hf0 := (isFeasible_iff ..).mp hfeas 0
    have hf1 := (isFeasible_iff ..).mp hfeas 1
    have hf2 := (isFeasible_iff ..).mp hfeas 2
    have hf3 := (isFeasible_iff ..).mp hfeas 3
    have hp0 : freq fig3Instance.pat 0 = 2 := by simp [fig3Instance]
    have hp1 : freq fig3Instance.pat 1 = 2 := by simp [fig3Instance]
    have hp2 : freq fig3Instance.pat 2 = 1 := by simp [fig3Instance]
    have hp3 : freq fig3Instance.pat 3 = 0 := by simp [fig3Instance]
    omega
  have hbest5 : (mfspRun fig3Instance.txt fig3Instance.pat).bestLen = 5 := by omega
  obtain ⟨y, hex, hout, _, _, _⟩ := mfspCode_exec fig3Instance hfit
  exact ⟨hfit, hmn, hfeas, hbest5, by rw [hlen_eq, hbest5],
    ⟨y, hex.mono (by simp [fig3Instance]), hout⟩⟩

/-- Joint non-vacuity witness for Theorems 5 and 6 on `packingInstance` and `packingScanInput`:
`ℳ = {1, 2, 3, 7, 8}`, optimal non-overlapping selection is `{1, 7}` of cardinality `2`, and both
`greedyScanCode` and `packingCode` execute within `w = 8` words. -/
theorem packing_witness :
    PermFits packingInstance 8 ∧
    GreedyScanFits packingScanInput 8 ∧
    0 < packingInstance.pat.length ∧
    packingInstance.pat.length ≤ packingInstance.txt.length ∧
    packingInstance.allMatches = [1, 2, 3, 7, 8] ∧
    packingInstance.greedyPackingOutput = [1, 7] ∧
    greedyScanAux 3 8 packingScanInput.matchSet 0 = [1, 7] ∧
    (∃ y, ExecWithin 8 packingCode (Data.init packingInstance.encode) y 700 ∧
      outputList y.mem (y.regs PermReg.out) = [1, 7]) ∧
    (∃ y, ExecWithin 8 greedyScanCode (Data.init packingScanInput.encode) y 150 ∧
      outputList y.mem (y.regs ScanReg.out) = packingScanInput.output) := by
  have hval : packingInstance.Valid := by
    rw [BudgetInstance.valid_iff]
    decide
  have hfit : PermFits packingInstance 8 := by
    refine ⟨hval, ?_⟩
    simp only [packingInstance, Fits]
    norm_num
  have hsfit : GreedyScanFits packingScanInput 8 := by
    refine ⟨by decide, ?_⟩
    simp only [packingScanInput, Fits]
    norm_num
  have hm : 0 < packingInstance.pat.length := by decide
  have hmn : packingInstance.pat.length ≤ packingInstance.txt.length := by decide
  have hall : packingInstance.allMatches = [1, 2, 3, 7, 8] := by
    rw [packingInstance.allMatches_eq_permMatchAll hval]
    refine eq_of_pairwise_lt_mem (pairwise_lt_permMatchAll _ _) (by decide) fun i ↦ ?_
    rw [mem_permMatchAll_iff, freq_window_eq_iff_fin hval, packingInstance.patFin_length,
      packingInstance.txtFin_length]
    simp only [packingInstance, List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil,
      or_false]
    constructor
    · rintro ⟨hi, hfreq⟩
      match i with
      | 0 | 4 | 5 | 6 =>
        exfalso; have h := congrFun hfreq 3; rw [window3_eq (by decide)] at h; simp at h
      | 1 => exact Or.inl rfl
      | 2 => exact Or.inr (Or.inl rfl)
      | 3 => exact Or.inr (Or.inr (Or.inl rfl))
      | 7 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | 8 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      | _ + 9 => omega
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · refine ⟨by omega, funext fun c ↦ ?_⟩; rw [window3_eq (by decide)]; simp
      · refine ⟨by omega, funext fun c ↦ ?_⟩; rw [window3_eq (by decide)]; simp; omega
      · refine ⟨by omega, funext fun c ↦ ?_⟩; rw [window3_eq (by decide)]; simp; omega
      · refine ⟨by omega, funext fun c ↦ ?_⟩; rw [window3_eq (by decide)]; simp; omega
      · refine ⟨by omega, funext fun c ↦ ?_⟩; rw [window3_eq (by decide)]; simp; omega
  have hpack : packingInstance.greedyPackingOutput = [1, 7] := by
    rw [packingInstance.greedyPackingOutput_eq_greedyPackingList hval hm hmn,
      greedyPackingList_eq_greedyStream _ _ (by rw [packingInstance.patFin_length]; exact hm)
        (by rw [packingInstance.patFin_length, packingInstance.txtFin_length]; exact hmn),
      packingInstance.patFin_length, ← packingInstance.allMatches_eq_permMatchAll hval, hall]
    simp only [packingInstance, List.length_cons, List.length_nil, greedyStreamAux_cons,
      greedyStreamAux_nil]
    decide
  have hscan : greedyScanAux 3 8 packingScanInput.matchSet 0 = [1, 7] := by
    have h0 : 0 ∉ packingScanInput.matchSet := by
      rw [packingScanInput.mem_matchSet_iff]; rintro ⟨_, h⟩; exact h rfl
    have h1 : 1 ∈ packingScanInput.matchSet :=
      (packingScanInput.mem_matchSet_iff 1).mpr ⟨by decide, by decide⟩
    have h4 : 4 ∉ packingScanInput.matchSet := by
      rw [packingScanInput.mem_matchSet_iff]; rintro ⟨_, h⟩; exact h rfl
    have h5 : 5 ∉ packingScanInput.matchSet := by
      rw [packingScanInput.mem_matchSet_iff]; rintro ⟨_, h⟩; exact h rfl
    have h6 : 6 ∉ packingScanInput.matchSet := by
      rw [packingScanInput.mem_matchSet_iff]; rintro ⟨_, h⟩; exact h rfl
    have h7 : 7 ∈ packingScanInput.matchSet :=
      (packingScanInput.mem_matchSet_iff 7).mpr ⟨by decide, by decide⟩
    rw [greedyScanAux_step_notMem (by omega) (by omega) h0,
      greedyScanAux_step_mem (by omega) (by omega) h1,
      greedyScanAux_step_notMem (by omega) (by omega) h4,
      greedyScanAux_step_notMem (by omega) (by omega) h5,
      greedyScanAux_step_notMem (by omega) (by omega) h6,
      greedyScanAux_step_mem (by omega) (by omega) h7,
      greedyScanAux_eq_nil_of_gt (by omega)]
  obtain ⟨y₁, hex₁, hout₁, _, _, _⟩ := packingCode_exec packingInstance hfit
  obtain ⟨y₂, hex₂, hout₂, _, _, _⟩ := greedyScanCode_exec packingScanInput hsfit
  exact ⟨hfit, hsfit, hm, hmn, hall, hpack, hscan,
    ⟨y₁, hex₁.mono (by simp [packingInstance]), by rw [hout₁, hpack]⟩,
    ⟨y₂, hex₂.mono (by simp [packingScanInput]), hout₂⟩⟩

end Papers.arxiv_2601_09577
