module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Haruki Umezaki, Takuya
   Mieno, Yuto Nakashima, Shunsuke Inenaga, "Online computation of maximal closed substrings",
   arXiv:2607.00612, https://arxiv.org/abs/2607.00612. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00612.ApplicationsMRM
public import Papers.arxiv_2607_00612.ApplicationsNonOverlappingRmLZ

/-!
# Ground Witnesses and Joint Non-Vacuity Tests

This module provides concrete, nontrivial ground witnesses instantiating every main definition and
all 14 numbered results of Shibata, Umezaki, Mieno, Nakashima, and Inenaga, *Online computation
of maximal closed substrings* (`arXiv:2607.00612`), using pure kernel proofs (zero `native_decide`):

* **Paper Example 1 (`main.tex:89`)**: `T₁ = "aabbaba"` (encoded over `Fin 3`), proving `IsClosed`,
  `border = "ab"`, `IsMCS T₁ 1 5` (`"abbab"`), non-closedness of `"aabbab"` and `"abbaba"`, and
  membership `⟨1, 5, 2⟩ ∈ (OnlineMCSState.buildOnline T₁).ret.records`.
* **Paper Example 2 (`main.tex:419`, Fig. 2)**: `T₂ = "$bbaababaaba"` (`i = 11`, encoded over
  `Fin 3`), proving `HasLeadingSentinel T₂`, witnessing all three MCSufs `"aba"` (`l = 9`, border
  len `1`), `"abaaba"` (`l = 6`, border len `3`), and `"baababaaba"` (`l = 2`, border len `5`), and
  instantiating Lemma 2, Corollary 1, Lemma 3, Corollary 2, Theorem 2, Lemma 4, and Corollary 3.
* **Algorithm & Separation Witnesses**: instantiating Theorem 1 (`Fintype`), Lemma 5, Theorem 3,
  Proposition 1, Proposition 2 (`mrm_complexity` and `mrm_query_time_fintype` on hit + miss
  patterns), and Theorem 4, plus an explicit separation witness on `"aaaa"` where overlapping rmLZ
  and non-overlapping rmLZ genuinely differ.

## References

* Hiroki Shibata, Haruki Umezaki, Takuya Mieno, Yuto Nakashima, Shunsuke Inenaga,
  *Online computation of maximal closed substrings*, `arXiv:2607.00612`, 2026.
-/

public section

namespace Papers.arxiv_2607_00612

open Cslib.Algorithms.Lean.KMP

section GroundExamples

/-- Paper Example 1 (`main.tex:89`): `T₁ = "aabbaba"` over `Fin 3` (`0 = 'a'`, `1 = 'b'`). -/
@[expose] def exampleAabbaba : List (Fin 3) := [0, 0, 1, 1, 0, 1, 0]

/-- Paper Example 2 (`main.tex:419`, Fig. 2): `T₂ = "$bbaababaaba"` over `Fin 3`
(`0 = '$'`, `1 = 'a'`, `2 = 'b'`). -/
@[expose] def exampleFig2 : List (Fin 3) := [0, 2, 2, 1, 1, 2, 1, 2, 1, 1, 2, 1]

/-- Helper: verify `IsClosed w` and `maxBorderLen w = b.length` from a consecutive border `b`. -/
private theorem isClosed_and_maxBorderLen_of_border {α : Type*} [DecidableEq α] {w b : List α}
    (hw2 : 2 ≤ w.length) (hbne : b ≠ []) (hblt : b.length < w.length)
    (hpref : b <+: w) (hsuf : b <:+ w)
    (hno : ∀ i, 0 < i → i + b.length < w.length → (w.drop i).take b.length ≠ b) :
    IsClosed w ∧ border w = b ∧ maxBorderLen w = b.length := by
  have hcl : IsClosed w :=
    (isClosed_iff_consecutive_border hw2).mpr ⟨b, hbne, hblt, hpref, hsuf, hno⟩
  have hbd : border w = b := eq_border_of_consecutive_occ hblt hpref hsuf hno
  have hmb : maxBorderLen w = b.length := by
    have h1 := length_border (w := w) (by omega)
    rw [hbd] at h1; exact h1.symm
  exact ⟨hcl, hbd, hmb⟩

/-- Ground witness for `main.tex:89` and **Lemma 1 (`closed_maximality`)**: in `T₁ = "aabbaba"`,
`T₁[1..5] = "abbab"` is closed with border `"ab"` (length `2`), is an MCS (`IsMCS T₁ 1 5`), and
neither its left extension `"aabbab"` nor its right extension `"abbaba"` is closed. -/
theorem witness_lemma1_aabbaba :
    IsClosed (slice exampleAabbaba 1 5) ∧
    border (slice exampleAabbaba 1 5) = [0, 1] ∧
    maxBorderLen (slice exampleAabbaba 1 5) = 2 ∧
    IsMCS exampleAabbaba 1 5 ∧
    ¬ IsClosed (slice exampleAabbaba 0 5) ∧
    ¬ IsClosed (slice exampleAabbaba 1 6) := by
  have hsl : slice exampleAabbaba 1 5 = [0, 1, 1, 0, 1] := by decide
  have hcb : IsClosed (slice exampleAabbaba 1 5) ∧
      border (slice exampleAabbaba 1 5) = [0, 1] ∧
      maxBorderLen (slice exampleAabbaba 1 5) = 2 := by
    rw [hsl]
    refine isClosed_and_maxBorderLen_of_border (b := [0, 1]) (by decide) (by decide) (by decide)
      (by decide) (by decide) (fun i hi0 hilt => ?_)
    have : i = 1 ∨ i = 2 := by simp at hilt; omega
    rcases this with rfl | rfl <;> decide
  have hL1 := closed_maximality (T := exampleAabbaba) (l := 1) (r := 5)
    (by decide) (by decide) hcb.1
  have hlm : IsLeftMaximalClosed exampleAabbaba 1 5 := by
    refine hL1.1.mpr (Or.inr ⟨by decide, ?_⟩)
    simp only [exampleAabbaba]; decide
  have hrm : IsRightMaximalClosed exampleAabbaba 1 5 := by
    refine hL1.2.mpr (Or.inr ⟨by decide, ?_⟩)
    simp only [exampleAabbaba]; decide
  have hmcs : IsMCS exampleAabbaba 1 5 := isMCS_iff.mpr ⟨hlm, hrm⟩
  have hnotL : ¬ IsClosed (slice exampleAabbaba 0 5) := by
    have hsl0 : slice exampleAabbaba 0 5 = [0, 0, 1, 1, 0, 1] := by decide
    rw [hsl0]
    intro hcl
    obtain ⟨b, hbne, hblt, hpref, hsuf, _⟩ := (isClosed_iff_consecutive_border (by decide)).mp hcl
    have hbp : b = ([0, 0, 1, 1, 0, 1] : List (Fin 3)).take b.length :=
      List.prefix_iff_eq_take.mp hpref
    have hblpos : 0 < b.length := List.length_pos_of_ne_nil hbne
    have hbcases : b.length = 1 ∨ b.length = 2 ∨ b.length = 3 ∨ b.length = 4 ∨ b.length = 5 := by
      simp at hblt; omega
    rcases hbcases with hk | hk | hk | hk | hk <;>
      (rw [hk] at hbp; rw [hbp] at hsuf; exact absurd hsuf (by decide))
  have hnotR : ¬ IsClosed (slice exampleAabbaba 1 6) := by
    have hsl1 : slice exampleAabbaba 1 6 = [0, 1, 1, 0, 1, 0] := by decide
    rw [hsl1]
    intro hcl
    obtain ⟨b, hbne, hblt, hpref, hsuf, hno⟩ :=
      (isClosed_iff_consecutive_border (by decide)).mp hcl
    have hbp : b = ([0, 1, 1, 0, 1, 0] : List (Fin 3)).take b.length :=
      List.prefix_iff_eq_take.mp hpref
    have hblpos : 0 < b.length := List.length_pos_of_ne_nil hbne
    have hbcases : b.length = 1 ∨ b.length = 2 ∨ b.length = 3 ∨ b.length = 4 ∨ b.length = 5 := by
      simp at hblt; omega
    rcases hbcases with hk | hk | hk | hk | hk
    · rw [hk] at hbp
      exact hno 3 (by decide) (by rw [hk]; decide) (by rw [hbp]; decide)
    · rw [hk] at hbp; rw [hbp] at hsuf; exact absurd hsuf (by decide)
    · rw [hk] at hbp; rw [hbp] at hsuf; exact absurd hsuf (by decide)
    · rw [hk] at hbp; rw [hbp] at hsuf; exact absurd hsuf (by decide)
    · rw [hk] at hbp; rw [hbp] at hsuf; exact absurd hsuf (by decide)
  exact ⟨hcb.1, hcb.2.1, hcb.2.2, hmcs, hnotL, hnotR⟩

/-- Ground witness for `main.tex:419` (Fig. 2): `T₂ = "$bbaababaaba"` (`|T₂| = 12`, `i = 11`) has a
leading sentinel, and its suffixes `"aba"` (`l = 9`, border len `1`), `"abaaba"` (`l = 6`, border
len `3`), and `"baababaaba"` (`l = 2`, border len `5`) are all MCSufs of `T₂`. -/
theorem witness_fig2_mcsufs :
    HasLeadingSentinel exampleFig2 ∧
    exampleFig2.length = 12 ∧
    (IsMCSuf exampleFig2 9 ∧ maxBorderLen (slice exampleFig2 9 11) = 1) ∧
    (IsMCSuf exampleFig2 6 ∧ maxBorderLen (slice exampleFig2 6 11) = 3) ∧
    (IsMCSuf exampleFig2 2 ∧ maxBorderLen (slice exampleFig2 2 11) = 5) := by
  have hS : HasLeadingSentinel exampleFig2 := by
    let emb : Fin 2 → Fin 3 := fun x => ⟨x.1 + 1, by omega⟩
    have hfresh : ∀ x : Fin 2, emb x ≠ (0 : Fin 3) := by
      intro x h; have := congrArg Fin.val h; simp [emb] at this
    have heq : (0 : Fin 3) :: ([1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0] : List (Fin 2)).map emb =
        exampleFig2 := rfl
    rw [← heq]
    exact hasLeadingSentinel_cons_fresh hfresh _
  have hlen : exampleFig2.length = 12 := rfl
  -- MCSuf 1: `T₂[9..11] = "aba"`, border `"a"` (length 1).
  have h1 : IsMCSuf exampleFig2 9 ∧ maxBorderLen (slice exampleFig2 9 11) = 1 := by
    have hsl : slice exampleFig2 9 11 = [1, 2, 1] := by decide
    have hcb : IsClosed (slice exampleFig2 9 11) ∧
        border (slice exampleFig2 9 11) = [1] ∧
        maxBorderLen (slice exampleFig2 9 11) = 1 := by
      rw [hsl]
      refine isClosed_and_maxBorderLen_of_border (b := [1]) (by decide) (by decide) (by decide)
        (by decide) (by decide) (fun i hi0 hilt => ?_)
      have : i = 1 := by simp at hilt; omega
      subst this; decide
    have hlm := (closed_maximality (T := exampleFig2) (l := 9) (r := 11) (by decide) (by decide)
      hcb.1).1.mpr (Or.inr ⟨by decide, by simp only [exampleFig2]; decide⟩)
    exact ⟨(isMCSuf_iff_isLeftMaximalClosed (by decide)).mpr hlm, hcb.2.2⟩
  -- MCSuf 2: `T₂[6..11] = "abaaba"`, border `"aba"` (length 3).
  have h2 : IsMCSuf exampleFig2 6 ∧ maxBorderLen (slice exampleFig2 6 11) = 3 := by
    have hsl : slice exampleFig2 6 11 = [1, 2, 1, 1, 2, 1] := by decide
    have hcb : IsClosed (slice exampleFig2 6 11) ∧
        border (slice exampleFig2 6 11) = [1, 2, 1] ∧
        maxBorderLen (slice exampleFig2 6 11) = 3 := by
      rw [hsl]
      refine isClosed_and_maxBorderLen_of_border (b := [1, 2, 1]) (by decide)
        (by decide) (by decide) (by decide) (by decide) (fun i hi0 hilt => ?_)
      have : i = 1 ∨ i = 2 := by simp at hilt; omega
      rcases this with rfl | rfl <;> decide
    have hlm := (closed_maximality (T := exampleFig2) (l := 6) (r := 11) (by decide) (by decide)
      hcb.1).1.mpr (Or.inr ⟨by decide, by simp only [exampleFig2]; decide⟩)
    exact ⟨(isMCSuf_iff_isLeftMaximalClosed (by decide)).mpr hlm, hcb.2.2⟩
  -- MCSuf 3: `T₂[2..11] = "baababaaba"`, border `"baaba"` (length 5).
  have h3 : IsMCSuf exampleFig2 2 ∧ maxBorderLen (slice exampleFig2 2 11) = 5 := by
    have hsl : slice exampleFig2 2 11 = [2, 1, 1, 2, 1, 2, 1, 1, 2, 1] := by decide
    have hcb : IsClosed (slice exampleFig2 2 11) ∧
        border (slice exampleFig2 2 11) = [2, 1, 1, 2, 1] ∧
        maxBorderLen (slice exampleFig2 2 11) = 5 := by
      rw [hsl]
      refine isClosed_and_maxBorderLen_of_border
        (b := [2, 1, 1, 2, 1]) (by decide) (by decide) (by decide)
        (by decide) (by decide) (fun i hi0 hilt => ?_)
      have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by simp at hilt; omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    have hlm := (closed_maximality (T := exampleFig2) (l := 2) (r := 11) (by decide) (by decide)
      hcb.1).1.mpr (Or.inr ⟨by decide, by simp only [exampleFig2]; decide⟩)
    exact ⟨(isMCSuf_iff_isLeftMaximalClosed (by decide)).mpr hlm, hcb.2.2⟩
  exact ⟨hS, hlen, h1, h2, h3⟩

/-- Joint non-vacuity witness for **Lemma 2**, **Corollary 1**, **Lemma 3**, **Corollary 2**,
**Theorem 2**, **Lemma 4**, and **Corollary 3** on `T₂ = "$bbaababaaba"` (`i = 11`):
instantiates `lcst_online_complexity`, `lcst_solid_path_lastpos`, `lcst_edge_lastpos`,
`lcst_Di_lastpos_change`, `secondRightmostFromDi_correct`, `mcsuf_lastpos_characterization`, and
`cor_Di_MCSuf_borders_new` on the exact Fig. 2 string (`main.tex:419`). -/
theorem witness_lcst_and_mcsuf_fig2 :
    let res := LCSTState.buildOnline exampleFig2
    LCSTInv res.ret exampleFig2 ∧
    res.ret.spaceSize ≤ 14 * 12 + 3 ∧
    res.time ≤ 12 * (78 * Nat.log 2 14 + 174) ∧
    OnSolidPath exampleFig2 11 [] (leafStr exampleFig2 11) ∧
    (∃ e : List (Fin 3) × List (Fin 3),
      IsInDi exampleFig2 11 e.1 e.2 ∧
      e.1.reverse = [1, 2, 1] ∧
      (lcstIsSolid exampleFig2 11 e.1 e.2 ↔
        nodeLastPos (prefixOf exampleFig2 11) e.1 = nodeLastPos (prefixOf exampleFig2 11) e.2)) ∧
    (let st11 := (LCSTState.buildOnline (exampleFig2.take 11)).ret
     let step11 := LCSTState.step st11 (exampleFig2[11]'(by decide))
     (secondRightmostFromDi step11.ret.2 11 9).ret =
       lastPos (prefixOf exampleFig2 10) (slice (prefixOf exampleFig2 11) 9 11)) := by
  obtain ⟨hS, _, _, h2, _⟩ := witness_fig2_mcsufs
  have hThm2 := lcst_online_complexity exampleFig2 hS
  have hpre11 : prefixOf exampleFig2 11 = exampleFig2 := by decide
  have hroot_exp : IsExplicitNode (prefixOf exampleFig2 11) [] :=
    isExplicitNode_nil (prefixOf exampleFig2 11)
  have hroot_lp : nodeLastPos (prefixOf exampleFig2 11) [] = some 11 := by
    rw [nodeLastPos_nil (by decide)]
    decide
  have hsolid : OnSolidPath exampleFig2 11 [] (leafStr exampleFig2 11) :=
    (lcst_solid_path_lastpos hS (i := 11) (by decide) hroot_exp (j := 11) le_rfl).mpr hroot_lp
  -- From Lemma 4 & Corollary 3 on `l = 6` (`"abaaba"`, border `"aba"`), extract edge `e ∈ D_{11}`.
  have hmcsuf6 : IsMCSuf (prefixOf exampleFig2 11) 6 := hpre11.symm ▸ h2.1
  have _hL4 := (mcsuf_lastpos_characterization hS (i := 11) (by decide) (by decide)).2 6 hmcsuf6
  have hCor3 := (cor_Di_MCSuf_borders_new hS (i := 11) (by decide) (by decide)).2 6 hmcsuf6
  obtain ⟨⟨u, v⟩, ⟨hDi, j, hlp_j, hle_j, hl_eq⟩, _⟩ := hCor3
  dsimp only at hDi hlp_j hle_j hl_eq
  have hbd6 : border (slice (prefixOf exampleFig2 11) 6 11) = [1, 2, 1] := by
    rw [hpre11]
    have hsl : slice exampleFig2 6 11 = [1, 2, 1, 1, 2, 1] := by decide
    rw [hsl]
    refine eq_border_of_consecutive_occ (by decide) (by decide) (by decide) (fun i hi0 hilt => ?_)
    have : i = 1 ∨ i = 2 := by simp at hilt; omega
    rcases this with rfl | rfl <;> decide
  have hurev : u.reverse = [1, 2, 1] := by
    have hL4f := (cor_Di_MCSuf_borders_new hS (i := 11) (by decide) (by decide)).1 u v hDi
    obtain ⟨j', hlp_j', _, _, hbd_u⟩ := hL4f
    have hjeq : j' = j := Option.some.inj (hlp_j'.symm.trans hlp_j)
    rw [hjeq, ← hl_eq] at hbd_u
    exact hbd_u.symm.trans hbd6
  have hCor1 := lcst_edge_lastpos hS (i := 11) (by decide) hDi.2.1
  -- Instantiate Lemma 3 on `b = "aba"` (shows `MemBi` equivalence).
  have _hL3 := (lcst_Di_lastpos_change hS (i := 11) (by decide) (by decide) u.reverse).mp
    ⟨u, v, hDi, rfl⟩
  -- Instantiate Corollary 2 (`secondRightmostFromDi_correct`) on `step11`.
  have hstep11 := hThm2.2.2.2.1 11 (by decide)
  have hrep11 := (hstep11.2.2 (by decide)).1
  have hCor2 := secondRightmostFromDi_correct hS (i := 11) (by decide) (by decide) hrep11 9
  exact ⟨hThm2.1, hThm2.2.1, hThm2.2.2.1, hsolid, ⟨(u, v), hDi, hurev, hCor1⟩, hCor2⟩

/-- Joint non-vacuity witness for **Theorem 1** (`weiner_online_total_time_fintype` and
`weiner_online_step_amortized_fintype`), **Lemma 5** (`online_mcsuf_time`), **Theorem 3**
(`online_mcsset_time`), **Proposition 1** (`online_rmlz_complexity`), **Proposition 2**
(`mrm_complexity` and `mrm_query_time_fintype` on both a matching pattern `"ab"` with rightmost
start `4` and an absent pattern `[2, 2]`), and **Theorem 4**
(`online_nonoverlapping_rmlz_complexity`) on `T₁ = "aabbaba"` over `Fin 3`. -/
theorem witness_algorithms_aabbaba :
    (OnlineSTree.buildOnline exampleAabbaba).ret.Inv exampleAabbaba ∧
    (OnlineSTree.buildOnline exampleAabbaba).ret.spaceSize ≤ 71 ∧
    (⟨1, 5, 2⟩ : MCSRecord) ∈ (OnlineMCSState.buildOnline exampleAabbaba).ret.records ∧
    (OnlineMCSufState.runOnline exampleAabbaba).ret.2.length = 7 ∧
    IsRightmostLZ77 exampleAabbaba (OnlineRmLZState.buildOnline exampleAabbaba).ret.phrases ∧
    IsNonOverlappingRmLZ exampleAabbaba
      (OnlineNonOverlappingRmLZState.factorizeOnline exampleAabbaba).ret ∧
    ((MRMState.buildOnline exampleAabbaba).ret.find [0, 1]).ret = some 4 ∧
    ((MRMState.buildOnline exampleAabbaba).ret.find [2, 2]).ret = none := by
  have hT1 := OnlineSTree.weiner_online_total_time_fintype exampleAabbaba
  have hT1step := OnlineSTree.weiner_online_step_amortized_fintype hT1.1 (0 : Fin 3)
  have _ : (OnlineSTree.step (OnlineSTree.buildOnline exampleAabbaba).ret 0).ret.1.Inv
      (exampleAabbaba ++ [0]) := hT1step.1
  have hL5 := online_mcsuf_time exampleAabbaba
  have hT3 := online_mcsset_time exampleAabbaba
  have hW1 := witness_lemma1_aabbaba
  have hmem_mcs :
      (⟨1, 5, 2⟩ : MCSRecord) ∈ (OnlineMCSState.buildOnline exampleAabbaba).ret.records :=
    (hT3.2.2.2.1 ⟨1, 5, 2⟩).mpr ⟨hW1.2.2.2.1, hW1.2.2.1.symm⟩
  have hP1 := online_rmlz_complexity exampleAabbaba
  have hP2 := mrm_complexity exampleAabbaba
  have hP2fin := mrm_query_time_fintype hP2.1 [0, 1]
  have hP2miss := mrm_query_time_fintype hP2.1 [2, 2]
  have hT4 := online_nonoverlapping_rmlz_complexity exampleAabbaba
  -- Verify MRM hit: rightmost occurrence of `[0, 1]` in `[0, 0, 1, 1, 0, 1, 0]` starts at `4`.
  have hmrm_hit : ((MRMState.buildOnline exampleAabbaba).ret.find [0, 1]).ret = some 4 := by
    have hspec := hP2fin.1
    cases hret : ((MRMState.buildOnline exampleAabbaba).ret.find [0, 1]).ret with
    | none =>
      rw [hret] at hspec
      exact absurd ⟨[0, 0, 1, 1], [0], rfl⟩ hspec.2
    | some p =>
      rw [hret] at hspec
      obtain ⟨hp_lt, hmatch, hmax⟩ := hspec
      have hge4 : 4 ≤ p := hmax 4 (by decide) (by decide)
      have hp_cases : p = 4 ∨ p = 5 := by
        simp [exampleAabbaba] at hp_lt; omega
      rcases hp_cases with rfl | rfl
      · rfl
      · exact absurd hmatch (by decide)
  -- Verify MRM miss: `[2, 2]` does not occur in `[0, 0, 1, 1, 0, 1, 0]`.
  have hmrm_miss : ((MRMState.buildOnline exampleAabbaba).ret.find [2, 2]).ret = none := by
    have hspec := hP2miss.1
    cases hret : ((MRMState.buildOnline exampleAabbaba).ret.find [2, 2]).ret with
    | none => rfl
    | some p =>
      rw [hret] at hspec
      obtain ⟨hp_lt, hmatch, _⟩ := hspec
      have hp_cases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by
        simp [exampleAabbaba] at hp_lt; omega
      rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hmatch (by decide)
  exact ⟨hT1.1, hT1.2.1, hmem_mcs, hL5.2.2.2.1, hP1.1, hT4.1, hmrm_hit, hmrm_miss⟩

/-- Separation witness between **Proposition 1** (`IsRightmostLZ77`, overlapping allowed) and
**Theorem 4** (`IsNonOverlappingRmLZ`, non-overlapping required) on `T = "aaaa"` (`[0, 0, 0, 0]`):
* The overlapping rmLZ factorization is `[⟨0, 1, none⟩, ⟨1, 3, some 0⟩]` (`"a" | "aaa"`).
* The non-overlapping rmLZ factorization is `[⟨0, 1, none⟩, ⟨1, 1, some 0⟩, ⟨2, 2, some 0⟩]`
  (`"a" | "a" | "aa"`).
* The overlapping factorization is strictly NOT a valid non-overlapping rmLZ factorization. -/
theorem witness_rmlz_vs_nonoverlapping_aaaa :
    let T : List (Fin 2) := [0, 0, 0, 0]
    let fOverlap : List RmLZPhrase := [⟨0, 1, none⟩, ⟨1, 3, some 0⟩]
    let fNonOverlap : List RmLZPhrase := [⟨0, 1, none⟩, ⟨1, 1, some 0⟩, ⟨2, 2, some 0⟩]
    IsRightmostLZ77 T fOverlap ∧
    ¬ IsNonOverlappingRmLZ T fOverlap ∧
    IsNonOverlappingRmLZ T fNonOverlap ∧
    ¬ IsRightmostLZ77 T fNonOverlap := by
  let T : List (Fin 2) := [0, 0, 0, 0]
  let fOverlap : List RmLZPhrase := [⟨0, 1, none⟩, ⟨1, 3, some 0⟩]
  let fNonOverlap : List RmLZPhrase := [⟨0, 1, none⟩, ⟨1, 1, some 0⟩, ⟨2, 2, some 0⟩]
  have hov : IsRightmostLZ77 T fOverlap := by
    refine ⟨⟨?_, ?_, rfl⟩, ?_⟩
    · intro ph hph
      simp only [fOverlap, List.mem_cons, List.not_mem_nil, or_false] at hph
      rcases hph with rfl | rfl <;> decide
    · intro k hk
      have : k = 0 ∨ k = 1 := by simp [fOverlap] at hk; omega
      rcases this with rfl | rfl <;> rfl
    · intro ph hph
      simp only [fOverlap, List.mem_cons, List.not_mem_nil, or_false] at hph
      rcases hph with rfl | rfl
      · exact ⟨by decide, by decide, rfl, fun r hr => by dsimp only at hr; omega⟩
      · refine ⟨by decide, by decide, by decide, by decide, Or.inl rfl,
          fun r' hr' _ => by dsimp only at hr'; omega⟩
  have hnot_nov : ¬ IsNonOverlappingRmLZ T fOverlap := by
    intro h
    have hph := h.2 ⟨1, 3, some 0⟩ (by simp [fOverlap])
    have hno := hph.2.2.1
    dsimp only at hno; omega
  have hnov : IsNonOverlappingRmLZ T fNonOverlap := by
    refine ⟨⟨?_, ?_, rfl⟩, ?_⟩
    · intro ph hph
      simp only [fNonOverlap, List.mem_cons, List.not_mem_nil, or_false] at hph
      rcases hph with rfl | rfl | rfl <;> decide
    · intro k hk
      have : k = 0 ∨ k = 1 ∨ k = 2 := by simp [fNonOverlap] at hk; omega
      rcases this with rfl | rfl | rfl <;> rfl
    · intro ph hph
      simp only [fNonOverlap, List.mem_cons, List.not_mem_nil, or_false] at hph
      rcases hph with rfl | rfl | rfl
      · exact ⟨by decide, by decide, rfl, fun r hr => by dsimp only at hr; omega⟩
      · exact ⟨by decide, by decide, by decide, by decide,
          Or.inr (fun r' hr' => by dsimp only at hr'; omega),
          fun r' hr' _ => by dsimp only at hr'; omega⟩
      · exact ⟨by decide, by decide, by decide, by decide, Or.inl rfl,
          fun r' hr' _ => by dsimp only at hr'; omega⟩
  have hnot_ov : ¬ IsRightmostLZ77 T fNonOverlap := by
    intro h
    have hph := h.2 ⟨1, 1, some 0⟩ (by simp [fNonOverlap])
    rcases hph.2.2.2.2.1 with hend | hmax
    · exact absurd hend (by decide)
    · exact hmax 0 (by decide) (by decide)
  exact ⟨hov, hnot_nov, hnov, hnot_ov⟩

end GroundExamples

end Papers.arxiv_2607_00612
