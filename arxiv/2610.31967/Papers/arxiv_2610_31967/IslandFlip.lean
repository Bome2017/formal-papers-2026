module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Naimi, "Swapping Compatible Words",
   arXiv:2610.31967, https://arxiv.org/abs/2610.31967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_31967.Islands
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Find

/-!
# Island Flip Preservation and the Unconditional Swap Property

This module formalizes the remaining results of Section 7.1 (*Islands*, lines 6298–6344) and the
unconditional `{p, q}`-swap property of `wordFlip` from Section 7 of Ramin Naimi,
*Swapping compatible words* (`arXiv:2610.31967`):

- Bridges between islands (`IsIslandBridge`, lines 6326–6330) and the Observation (`L6334–6344`)
  that slices disjoint from all islands and island bridges (in particular, slices of length at
  least `|p|` disjoint from all islands) are fixed by `wordFlip`
  (`wordFlip_slice_eq_of_no_island_no_bridge`, `wordFlip_slice_eq_of_no_island_ge_p`).
- Lemma `lem-islandFlipIsIsland` (`IsIsland.wordFlip`, `IsIsland.wordFlip_of_inWordDomain`,
  lines 6298–6314): for every island `I` inside `Ω` allowing tight coflips, `flipIsland p q I` is
  an island inside `wordFlip p q Ω` at the same span `[bI, eI)`.
- Unconditional swap theorem (`wordFlip_isPqSwap`, `wordFlip_isPqSwap_of_inWordDomain`,
  lines 6211–6212 and 6488–6493): for every `Ω` allowing tight coflips (in particular every
  `Ω ∈ W(p, q)`), `Ω` and `wordFlip p q Ω` are `{p, q}`-swaps of each other, even when `{p, q}`
  has a dual tripartition.

## Main declarations

- `Papers.arxiv_2610_31967.IsIslandBridge`: bridge between two islands (`L6326–6330`).
- `Papers.arxiv_2610_31967.wordFlip_slice_eq_of_no_island_no_bridge`,
  `Papers.arxiv_2610_31967.wordFlip_slice_eq_of_no_island_ge_p`: Observation (`L6334–6344`).
- `Papers.arxiv_2610_31967.IsIsland.wordFlip`,
  `Papers.arxiv_2610_31967.IsIsland.wordFlip_of_inWordDomain`: `lem-islandFlipIsIsland`
  (`L6298–6314`).
- `Papers.arxiv_2610_31967.wordFlip_isPqSwap`,
  `Papers.arxiv_2610_31967.wordFlip_isPqSwap_of_inWordDomain`: `IsPqSwap p q Ω (wordFlip p q Ω)`.

## Source correspondence

- Lemma `lem-islandFlipIsIsland` (`L6298–6314`) -> `Papers.arxiv_2610_31967.IsIsland.wordFlip`
- Bridge between islands & Observation (`L6326–6344`) ->
  `Papers.arxiv_2610_31967.IsIslandBridge`,
  `Papers.arxiv_2610_31967.wordFlip_slice_eq_of_no_island_no_bridge`,
  `Papers.arxiv_2610_31967.wordFlip_slice_eq_of_no_island_ge_p`
- Swap half of `thm-main` (`L6211–6212`, `L6488–6493`) ->
  `Papers.arxiv_2610_31967.wordFlip_isPqSwap`
-/

@[expose] public section

namespace Papers.arxiv_2610_31967

section IslandBridgesAndObservation

variable {A : Type*}

private lemma affixSeqAt_len_ge_p' {p q Ω : List A} {isPre : Bool} {S : List (List A)} {b e : ℕ}
    (h : IsAffixSeqAt p q Ω isPre S b e) : p.length ≤ e - b ∧ b < e := by
  have hpq := h.1.length_eq
  cases isPre
  · have hS := (isAffixSeq_false _ _ _).mp h.1
    have h0 := hS.pos_length
    have hy0_len := (hS.head_inPair h0).length_eq hpq
    have hp_pos := List.length_pos_of_ne_nil hS.p_ne_nil
    have hfl : p.length ≤ S.flatten.length := by
      rcases S with _ | ⟨y0, ys⟩
      · simp at h0
      · simp at hy0_len ⊢; omega
    have hlen := h.2.length_eq
    exact ⟨by omega, by omega⟩
  · have hS := (isAffixSeq_true _ _ _).mp h.1
    have hlast : S.length - 1 < S.length := Nat.sub_lt hS.pos_length Nat.zero_lt_one
    have hzl_len := (hS.last_inPair hS.pos_length).length_eq hpq
    have hp_pos := List.length_pos_of_ne_nil hS.p_ne_nil
    have hsl_l := isSliceAt_affixElem h.2 hlast
    have hlen_l := hsl_l.length_eq
    have he_le := affixElemEnd_le h.2 (S.length - 1)
    have hb_le := le_affixElemStart b S (S.length - 1)
    exact ⟨by omega, by omega⟩

/-- Any tight `{p, q}`-affix sequence inside `Ω` that intersects an island `[bI, eI)` lies
entirely inside `[bI, eI)`. -/
lemma IsIsland.subinterval_of_tight_intersect {p q Ω : List A} {I : List (IslandElem A)}
    {isPre : Bool} {R : List (List A)} {bI eI bR eR : ℕ}
    (hI : IsIsland p q Ω I bI eI) (hR : IsTightAffixSeqAt p q Ω isPre R bR eR)
    (hinter : SliceIntersect bI eI bR eR) : bI ≤ bR ∧ eR ≤ eI := by
  rw [sliceIntersect_iff] at hinter
  rcases hI.2.2.1 with ⟨Z₀, e₀, _, hZ₀cap⟩
  rcases hI.2.2.2.1 with ⟨Yₘ, bₘ, _, hYₘcap⟩
  have hbI_lt_e₀ : bI < e₀ :=
    (affixSeqAt_len_ge_p' ⟨(isAffixSeq_true _ _ _).mpr hZ₀cap.1.1, hZ₀cap.1.2⟩).2
  have hbₘ_lt_eI : bₘ < eI :=
    (affixSeqAt_len_ge_p' ⟨(isAffixSeq_false _ _ _).mpr hYₘcap.1.1, hYₘcap.1.2⟩).2
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have hle := hZ₀cap.2 isPre R bR eR hR (by rw [sliceIntersect_iff]; omega)
    omega
  · by_contra hgt
    have hle := hYₘcap.2 isPre R bR eR hR (by rw [sliceIntersect_iff]; omega)
    omega

lemma bridge_transfer_same_ends {p q Ω : List A} {Y₁ Z₁ Y₂ Z₂ : List (List A)}
    {b₁ e₁ b₂ e₂ b₁' e₂' : ℕ} {α β γ : List A} (hc : IsCompatible p q)
    (hY₁ : IsSufSeqAt p q Ω Y₁ b₁ e₁) (hZ₁ : IsPreSeqAt p q Ω Z₁ b₂ e₂)
    (hY₂ : IsSufSeqAt p q Ω Y₂ b₁' e₁) (hZ₂ : IsPreSeqAt p q Ω Z₂ b₂ e₂')
    (hbr : IsBridge p q Y₁ Z₁ α β γ) :
    IsBridge p q Y₂ Z₂ α β γ := by
  have hpq : p.length = q.length := hc.length_eq
  obtain ⟨hY₁_ge, _⟩ := affixSeqAt_len_ge_p' ⟨(isAffixSeq_false _ _ _).mpr hY₁.1, hY₁.2⟩
  obtain ⟨hY₂_ge, _⟩ := affixSeqAt_len_ge_p' ⟨(isAffixSeq_false _ _ _).mpr hY₂.1, hY₂.2⟩
  obtain ⟨hZ₁_ge, _⟩ := affixSeqAt_len_ge_p' ⟨(isAffixSeq_true _ _ _).mpr hZ₁.1, hZ₁.2⟩
  obtain ⟨hZ₂_ge, _⟩ := affixSeqAt_len_ge_p' ⟨(isAffixSeq_true _ _ _).mpr hZ₂.1, hZ₂.2⟩
  have htri := hbr.2.2.1
  have habg_len : α.length + β.length + γ.length = p.length := by
    have := htri.1.length_eq hpq; simp only [List.length_append] at this; exact this
  have ha_le_p : (flp p q α).length ≤ p.length := by rw [length_flp hpq]; omega
  have hg_le_p : (flp p q γ).length ≤ p.length := by rw [length_flp hpq]; omega
  have hfa_suf₂ : flp p q α <:+ Y₂.flatten := by
    rcases hbr.2.2.2.1 with ⟨l1, hl1⟩
    have hl1_len : l1.length = e₁ - b₁ - (flp p q α).length := by
      have := congrArg List.length hl1; rw [List.length_append, hY₁.2.length_eq] at this; omega
    have hw1 := wordSlice_wordSlice (w := Ω) (a := b₁) (b := e₁)
      (i := e₁ - b₁ - (flp p q α).length) (j := e₁ - b₁) (by omega)
    rw [hY₁.2.2.2, ← hY₁.2.length_eq, wordSlice_length_right, hY₁.2.length_eq, ← hl1,
      List.drop_left' hl1_len] at hw1
    have hw2 := wordSlice_wordSlice (w := Ω) (a := b₁') (b := e₁)
      (i := e₁ - b₁' - (flp p q α).length) (j := e₁ - b₁') (by omega)
    rw [hY₂.2.2.2, ← hY₂.2.length_eq, wordSlice_length_right, hY₂.2.length_eq] at hw2
    have heq_idx : b₁ + (e₁ - b₁ - (flp p q α).length) =
        b₁' + (e₁ - b₁' - (flp p q α).length) := by omega
    have hdrop : Y₂.flatten.drop (e₁ - b₁' - (flp p q α).length) = flp p q α := by
      rw [hw2, show b₁' + (e₁ - b₁') = b₁ + (e₁ - b₁) by omega, ← heq_idx, ← hw1]
    rw [← hdrop]; exact List.drop_suffix _ _
  have hfg_pre₂ : flp p q γ <+: Z₂.flatten := by
    have hp1 := List.prefix_iff_eq_take.mp hbr.2.2.2.2
    have hw1 := wordSlice_wordSlice (w := Ω) (a := b₂) (b := e₂)
      (i := 0) (j := (flp p q γ).length) (by omega)
    rw [hZ₁.2.2.2, wordSlice_zero_left, ← hp1, Nat.add_zero] at hw1
    have hw2 := wordSlice_wordSlice (w := Ω) (a := b₂) (b := e₂')
      (i := 0) (j := (flp p q γ).length) (by omega)
    rw [hZ₂.2.2.2, wordSlice_zero_left, Nat.add_zero] at hw2
    rw [hw1, ← hw2]; exact List.take_prefix _ _
  exact ⟨hY₂.1, hZ₂.1, htri, hfa_suf₂, hfg_pre₂⟩

/-- `(α, β, γ)` is a bridge from island `I` (at `[bI, eI)`) to island `J` (at `[bJ, eJ)`) inside
`Ω` (`L6326–6330`): `β` is the slice of `Ω` on `[eI, bJ)` and `(α, β, γ)` is a bridge from the last
entry `Y_m` of `I` to the first entry `Z_1` of `J`. -/
def IsIslandBridge (p q Ω : List A) (I J : List (IslandElem A)) (bI eI bJ eJ : ℕ)
    (α β γ : List A) : Prop :=
  IsIsland p q Ω I bI eI ∧
  IsIsland p q Ω J bJ eJ ∧
  eI ≤ bJ ∧
  IsSliceAt Ω β eI bJ ∧
  ∃ Y bₘ Z f₁,
    I[I.length - 1]? = some (false, Y, bₘ, eI) ∧
    J[0]? = some (true, Z, bJ, f₁) ∧
    IsBridge p q Y Z α β γ

lemma exists_islandBridge_of_cappedBridged {p q Ω : List A} {Y Z : List (List A)}
    {b₁ e₁ b₂ e₂ : ℕ} {α β γ : List A} (hc : IsCompatible p q)
    (hYt : IsTightSufSeq p q Y) (hZt : IsTightPreSeq p q Z)
    (hcb : IsCappedBridgedWith p q Ω Y Z b₁ e₁ b₂ e₂ α β γ) :
    ∃ I J bI eJ, IsIslandBridge p q Ω I J bI e₁ b₂ eJ α β γ := by
  obtain ⟨I, bI, eI, hI, hbI_b₁, he₁_eI⟩ :=
    exists_island_covering ⟨(isTightAffixSeq_false _ _ _).mpr hYt, hcb.1.1.2⟩
  have heI_eq : eI = e₁ := hI.end_eq_of_cappedSufSeq hcb.1 hbI_b₁ he₁_eI
  subst heI_eq
  obtain ⟨J, bJ, eJ, hJ, hbJ_b₂, he₂_eJ⟩ :=
    exists_island_covering ⟨(isTightAffixSeq_true _ _ _).mpr hZt, hcb.2.1.1.2⟩
  have hbJ_eq : bJ = b₂ := hJ.start_eq_of_cappedPreSeq hcb.2.1 hbJ_b₂ he₂_eJ
  subst hbJ_eq
  rcases hI.2.2.2.1 with ⟨Yₘ, bₘ, hI_last, hYₘcap⟩
  rcases hJ.2.2.1 with ⟨Z₁, f₁, hJ_first, hZ₁cap⟩
  have hbr' := bridge_transfer_same_ends hc hcb.1.1 hcb.2.1.1 hYₘcap.1 hZ₁cap.1 hcb.2.2.2.2
  exact ⟨I, J, bI, eJ, hI, hJ, hcb.2.2.1, hcb.2.2.2.1, Yₘ, bₘ, Z₁, f₁, hI_last, hJ_first, hbr'⟩

lemma getElem_of_isSliceAt {Ω w : List A} {b e d : ℕ} (hw : IsSliceAt Ω w b e)
    (hd : d < w.length) :
    w[d]'hd = Ω[b + d]'(by rw [hw.length_eq] at hd; have := hw.2.1; omega) := by
  have h : ∀ {L₁ L₂ : List A} (hL : L₁ = L₂) (h₁ : d < L₁.length) (h₂ : d < L₂.length),
      L₁[d]'h₁ = L₂[d]'h₂ := by intro _ _ hL _ _; subst hL; rfl
  rw [h hw.2.2.symm hd (by rw [length_wordSlice_of_le Ω hw.2.1, ← hw.length_eq]; exact hd)]
  simp [wordSlice_def]

/-- Observation (`L6335–6338`): if a slice `w` at `[b, e)` in `Ω` intersects neither any island
inside `Ω` nor the gap `[eI, bJ)` of any bridge between islands inside `Ω`, then `wordFlip p q Ω`
leaves `[b, e)` unchanged (`Φ(w) = w`). -/
theorem wordFlip_slice_eq_of_no_island_no_bridge {p q Ω w : List A} {b e : ℕ}
    (hc : IsCompatible p q) (hw : IsSliceAt Ω w b e)
    (hno_isl : ∀ I bI eI, IsIsland p q Ω I bI eI → ¬ SliceIntersect bI eI b e)
    (hno_br : ∀ I J bI eI bJ eJ α β γ,
      IsIslandBridge p q Ω I J bI eI bJ eJ α β γ → ¬ SliceIntersect eI bJ b e) :
    IsSliceAt (wordFlip p q Ω) w b e := by
  refine ⟨hw.1, by rw [length_wordFlip]; exact hw.2.1, ?_⟩
  have hwl₁ : (wordSlice (wordFlip p q Ω) b e).length = e - b :=
    length_wordSlice_of_le _ (by rw [length_wordFlip]; exact hw.2.1)
  have hwl₂ : w.length = e - b := hw.length_eq
  refine List.ext_getElem (hwl₁.trans hwl₂.symm) fun d hd₁ hd₂ ↦ ?_
  rw [hwl₁] at hd₁
  let k := b + d
  have hk_Ω : k < Ω.length := by have := hw.2.1; omega
  have hnot1 : ¬ IsTightAtIndex p q Ω k := by
    rintro ⟨ip, S, bS, eS, hS, hbS_k, hk_eS⟩
    obtain ⟨I, bI, eI, hI, hbI_bS, heS_eI⟩ := exists_island_covering hS
    exact hno_isl I bI eI hI (by rw [sliceIntersect_iff]; omega)
  have hnot2 : ¬ IsBridgeGapAtIndex p q Ω k := by
    rintro ⟨Y, Z, b₁, e₁, b₂, e₂, α, β, γ, hYt, hZt, hcb, he₁_k, hk_b₂⟩
    obtain ⟨I, J, bI, eJ, hibr⟩ := exists_islandBridge_of_cappedBridged hc hYt hZt hcb
    exact hno_br I J bI e₁ b₂ eJ α β γ hibr (by rw [sliceIntersect_iff]; omega)
  have hg₁ : (wordSlice (wordFlip p q Ω) b e)[d]'(by rw [hwl₁]; exact hd₁) =
      (wordFlip p q Ω)[k]'(by rw [length_wordFlip]; exact hk_Ω) := by
    simp [wordSlice_def, k]
  have hg₂ : w[d]'hd₂ = Ω[k]'hk_Ω := getElem_of_isSliceAt hw hd₂
  rw [hg₁, hg₂, wordFlip_getElem_of_outside hk_Ω hnot1 hnot2]

/-- Observation (`L6339–6344`): if `w` at `[b, e)` in `Ω` has `|w| ≥ |p|` and intersects no island
inside `Ω`, then `wordFlip p q Ω` leaves `[b, e)` unchanged (`Φ(w) = w`). -/
theorem wordFlip_slice_eq_of_no_island_ge_p {p q Ω w : List A} {b e : ℕ}
    (hc : IsCompatible p q) (hw : IsSliceAt Ω w b e) (hlen : p.length ≤ e - b)
    (hno_isl : ∀ I bI eI, IsIsland p q Ω I bI eI → ¬ SliceIntersect bI eI b e) :
    IsSliceAt (wordFlip p q Ω) w b e := by
  refine wordFlip_slice_eq_of_no_island_no_bridge hc hw hno_isl ?_
  rintro I J bI eI bJ eJ α β γ hibr hinter
  rw [sliceIntersect_iff] at hinter
  have hpq : p.length = q.length := hc.length_eq
  rcases hibr.2.2.2.2 with ⟨Y, bₘ, Z, f₁, _, _, hbr⟩
  have htri := hbr.2.2.1
  have hβ_lt_p : bJ - eI < p.length := by
    have habg := htri.1.length_eq hpq
    have ha := List.length_pos_of_ne_nil htri.alpha_ne_nil
    have hg := List.length_pos_of_ne_nil htri.gamma_ne_nil
    have hb := hibr.2.2.2.1.length_eq
    simp only [List.length_append] at habg; omega
  have hbI_lt := hibr.1.bounds.1
  have hbJ_lt := hibr.2.1.bounds.1
  by_cases hlt : b < eI
  · exact hno_isl I bI eI hibr.1 (by rw [sliceIntersect_iff]; omega)
  · exact hno_isl J bJ eJ hibr.2.1 (by rw [sliceIntersect_iff]; omega)

end IslandBridgesAndObservation

section IslandFlipPreservation

variable {A : Type*}

private lemma isSuffix_of_le_if {a b c : List A}
    (ha : a <:+ c) (hb : b <:+ c) (hlen : a.length ≤ b.length) : a <:+ b := by
  have hbl := hb.length_le
  rw [List.suffix_iff_eq_drop] at ha hb ⊢
  have hdr := congrArg (List.drop (b.length - a.length)) hb
  rw [List.drop_drop, show c.length - b.length + (b.length - a.length) =
      c.length - a.length by omega] at hdr
  exact ha.trans hdr.symm

private lemma exists_sufSeqElem_of_lt_flatten_if (S : List (List A)) {m : ℕ}
    (hm : m < S.flatten.length) :
    ∃ i : ℕ, ∃ _ : i < S.length, sufSeqElemStart S i ≤ m ∧ m < sufSeqElemEnd S i := by
  induction S generalizing m with
  | nil => simp at hm
  | cons w ws ih =>
    simp only [List.flatten_cons, List.length_append] at hm
    by_cases hmw : m < w.length
    · refine ⟨0, by simp, by simp, ?_⟩
      simpa [sufSeqElemEnd_eq_add (Y := w :: ws) (k := 0) (by simp)] using hmw
    · obtain ⟨i, hi, hs, he⟩ := ih (m := m - w.length) (by omega)
      refine ⟨i + 1, Nat.succ_lt_succ hi, ?_, ?_⟩
      · rw [sufSeqElemStart_def, List.take_succ_cons, List.flatten_cons, List.length_append]
        rw [sufSeqElemStart_def] at hs; omega
      · rw [sufSeqElemEnd_def, List.take_succ_cons, List.flatten_cons, List.length_append]
        rw [sufSeqElemEnd_def] at he; omega

private lemma exists_min_elem_past_if {S : List (List A)} {bS eS yEnd : ℕ}
    (hS_ne : S ≠ []) (h_end : affixElemEnd bS S (S.length - 1) = eS) (hlt : yEnd < eS) :
    ∃ k : ℕ, ∃ _ : k < S.length,
      yEnd < affixElemEnd bS S k ∧
      ∀ i : ℕ, i < k → affixElemEnd bS S i ≤ yEnd := by
  classical
  have hex : ∃ k : ℕ, k < S.length ∧ yEnd < affixElemEnd bS S k :=
    ⟨S.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hS_ne) Nat.zero_lt_one, h_end ▸ hlt⟩
  let k := Nat.find hex
  obtain ⟨hk_lt, hk_gt⟩ := Nat.find_spec hex
  refine ⟨k, hk_lt, hk_gt, fun i hi ↦ ?_⟩
  by_contra hnot
  exact Nat.find_min hex hi ⟨Nat.lt_trans hi hk_lt, Nat.lt_of_not_ge hnot⟩

/-- Local-window-to-global tight suffix sequence bound: if `(flipSufSeq p q Y)` sits at `[bₘ, eI)`
inside `Ω'`, is capped inside the local window `wordSlice Ω' bₘ eWin` at `[0, eI - bₘ)`, and
`eI + p.length ≤ eWin` (or `eR ≤ eWin`), then no tight `{p, q}`-suffix sequence `R` inside `Ω'`
can intersect `[bₘ, eI)` and end strictly past `eI`. -/
private lemma no_tightSufSeq_past_local_capped {p q Ω' : List A} {Y R : List (List A)}
    {bₘ eI eWin bR eR : ℕ} (hc : IsCompatible p q) (hYt : IsTightSufSeq p q Y)
    (heI_win : eI ≤ eWin) (hwin_Ω : eWin ≤ Ω'.length)
    (hY'_sl : IsSliceAt Ω' (flipSufSeq p q Y).flatten bₘ eI)
    (hY'_cap : IsCappedSufSeq p q (wordSlice Ω' bₘ eWin) (flipSufSeq p q Y) 0 (eI - bₘ))
    (hRt : IsTightSufSeq p q R) (hR_sl : IsSliceAt Ω' R.flatten bR eR)
    (hinter : SliceIntersect bₘ eI bR eR)
    (hwin_bound : eR ≤ eWin ∨ eI + p.length ≤ eWin) :
    eR ≤ eI := by
  by_contra h_gt
  have hpq : p.length = q.length := hc.length_eq
  have heI_lt : eI < eR := Nat.lt_of_not_ge h_gt
  rw [sliceIntersect_iff] at hinter
  have hbR_lt_eI : bR < eI := by omega
  have hy_len : Y.flatten.length = eI - bₘ := by
    have := hY'_sl.length_eq; rwa [length_flatten_flipSufSeq hpq] at this
  have hy_ge_p : p.length ≤ eI - bₘ := by
    have h0 := hYt.1.pos_length
    have hy0_len := (hYt.1.head_inPair h0).length_eq hpq
    rcases Y with _ | ⟨y0, ys⟩
    · simp at h0
    · simp at hy0_len hy_len; omega
  have hR_last_end : affixElemEnd bR R (R.length - 1) = eR := by
    rw [affixElemEnd_def, sufSeqElemEnd_def,
      show R.length - 1 + 1 = R.length by have := hRt.1.pos_length; omega, List.take_length]
    exact hR_sl.end_eq.symm
  obtain ⟨k, hk, hk_end_gt, hk_min⟩ := exists_min_elem_past_if hRt.1.ne_nil hR_last_end heI_lt
  set s_k := affixElemStart bR R k
  set e_k := affixElemEnd bR R k
  have he_k_le_eR : e_k ≤ eR := affixElemEnd_le hR_sl k
  have he_k_eq : e_k = s_k + R[k].length := affixElemEnd_eq_add hk
  have hs_k_le_eI : s_k ≤ eI := by
    by_cases hk0 : k = 0
    · subst hk0; simp [s_k, affixElemStart_zero, hbR_lt_eI.le]
    · rw [show s_k = affixElemEnd bR R (k - 1) by
          conv_lhs => dsimp only [s_k]; rw [show k = (k - 1) + 1 by omega, affixElemStart_succ]]
      exact hk_min (k - 1) (by omega)
  have he_k_le_win : e_k ≤ eWin := by
    rcases hwin_bound with h1 | h2
    · exact he_k_le_eR.trans h1
    · by_cases hk0 : k = 0
      · subst hk0
        have hr0_len : R[0].length = p.length := (hRt.1.head_inPair hk).length_eq hpq
        simp only [s_k, affixElemStart_zero] at he_k_eq; omega
      · have hrk_lt : R[k].length < p.length := hRt.1.get_lt_length (Nat.pos_of_ne_zero hk0) hk
        omega
  set W' := wordSlice Ω' bₘ eWin
  have hW'_len : W'.length = eWin - bₘ := length_wordSlice_of_le Ω' hwin_Ω
  by_cases hk0 : k = 0
  · subst hk0
    have hr0_in : InPair p q R[0] := hRt.1.head_inPair hk
    have hr0_len : R[0].length = p.length := hr0_in.length_eq hpq
    simp only [s_k, affixElemStart_zero] at he_k_eq
    have hbₘ_le_bR : bₘ ≤ bR := by omega
    have hr0_sl_Ω' : IsSliceAt Ω' R[0] bR e_k := isSliceAt_affixElem hR_sl hk
    have hr0_sl_W' : IsSliceAt W' [R[0]].flatten (bR - bₘ) (e_k - bₘ) := by
      rw [List.flatten_singleton]
      refine ⟨by omega, by rw [hW'_len]; omega, ?_⟩
      have hw := wordSlice_wordSlice (w := Ω') (a := bₘ) (b := eWin)
        (i := bR - bₘ) (j := e_k - bₘ) (by omega)
      rw [show bₘ + (bR - bₘ) = bR by omega, show bₘ + (e_k - bₘ) = e_k by omega,
        hr0_sl_Ω'.2.2] at hw
      exact hw
    have hr0_tight : IsTightAffixSeqAt p q W' false [R[0]] (bR - bₘ) (e_k - bₘ) :=
      ⟨(isTightAffixSeq_false _ _ _).mpr (isTightSufSeq_singleton hpq hr0_in
        (hRt.1.get_ne_nil hk)), hr0_sl_W'⟩
    have hle := hY'_cap.2 false [R[0]] (bR - bₘ) (e_k - bₘ) hr0_tight
      (by rw [sliceIntersect_iff]; omega)
    omega
  · have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hrk_lt_p : R[k].length < p.length := hRt.1.get_lt_length hk_pos hk
    have hRk_take_sl : IsSliceAt Ω' (R.take k).flatten bR s_k := by
      refine ⟨by dsimp only [s_k]; rw [affixElemStart_def]; exact Nat.le_add_right _ _,
        hs_k_le_eI.trans hY'_sl.2.1, ?_⟩
      have hsp : (R.take k).flatten ++ (R.drop k).flatten = R.flatten := by
        rw [← List.flatten_append, List.take_append_drop]
      have hw := wordSlice_wordSlice (w := Ω') (a := bR) (b := eR)
        (i := 0) (j := (R.take k).flatten.length)
        (by rw [hR_sl.end_eq, ← hsp, List.length_append]; omega)
      rw [hR_sl.2.2, wordSlice_zero_left, ← hsp, List.take_left, Nat.add_zero] at hw
      simpa [s_k, affixElemStart_def, sufSeqElemStart_def] using hw.symm
    have hRk_ge_p : p.length ≤ s_k - bR := by
      have h0_lt : 0 < R.length := hRt.1.pos_length
      have hr0_len : R[0].length = p.length := (hRt.1.head_inPair h0_lt).length_eq hpq
      have hsp := congrArg List.flatten (List.take_append_drop 1 (R.take k))
      have h1 : (R.take k).take 1 = [R[0]] := by
        rcases R with _ | ⟨x, xs⟩
        · simp at h0_lt
        · cases k with | zero => omega | succ _ => simp
      rw [List.flatten_append, h1, List.flatten_singleton] at hsp
      have hlen := congrArg List.length hsp
      rw [List.length_append, hr0_len, hRk_take_sl.length_eq] at hlen; omega
    rcases eq_or_lt_of_le hs_k_le_eI with hs_k_eq | hs_k_lt
    · have hco := (sufSeqs_coflip hc ⟨hYt.1.flip hc, hY'_sl⟩
        ⟨hRt.1.take hk_pos, hs_k_eq ▸ hRk_take_sl⟩).1
      rw [affixSeqsCoflip_def, flipAffixSeq_false, flipAffixSeq_false,
        hYt.1.flipSufSeq_flipSufSeq, slicesCoflip_iff, Nat.min_self] at hco
      let b₀ := max bₘ bR
      let u := wordSlice Y.flatten (b₀ - bₘ) (eI - bₘ)
      have hu_len : u.length = eI - b₀ := by
        dsimp only [u]; rw [length_wordSlice_of_le _ (by omega)]; omega
      have hu_ge_p : p.length ≤ u.length := by rw [hu_len]; dsimp only [b₀]; omega
      have hu_suf_Y : u <:+ Y.flatten := by
        dsimp only [u]; rw [← hy_len, wordSlice_length_right]; exact List.drop_suffix _ _
      have hu_suf_fRk : u <:+ (flipSufSeq p q (R.take k)).flatten := by
        have hfl_len : (flipSufSeq p q (R.take k)).flatten.length = eI - bR := by
          rw [length_flatten_flipSufSeq hpq, hRk_take_sl.length_eq, hs_k_eq]
        dsimp only [u, b₀]
        rw [hco, ← hfl_len, wordSlice_length_right]; exact List.drop_suffix _ _
      obtain ⟨t, ht_in, ht_suf⟩ :
          ∃ t, InPair p q t ∧ t <:+ (flipSufSeq p q (R.take k)).flatten ++ R[k] := by
        rcases hRt.1.get_suffix_inPair hk_pos hk with hp | hq <;>
          [exact ⟨p, Or.inl rfl, hp⟩; exact ⟨q, Or.inr rfl, hq⟩]
      have ht_len : t.length = p.length := ht_in.length_eq hpq
      have ht_suf_u : t <:+ u ++ R[k] := by
        refine isSuffix_of_le_if ht_suf ?_ (by rw [List.length_append, ht_len]; omega)
        rcases hu_suf_fRk with ⟨l, hl⟩
        exact ⟨l, by simpa [List.append_assoc] using congrArg (· ++ R[k]) hl⟩
      have ht_suf_Y : t <:+ Y.flatten ++ R[k] := by
        rcases ht_suf_u with ⟨l1, hl1⟩
        rcases hu_suf_Y with ⟨l2, hl2⟩
        exact ⟨l2 ++ l1, by simp [← hl2, ← hl1, List.append_assoc]⟩
      have hY'Rk : IsSufSeq p q (flipSufSeq p q Y ++ [R[k]]) := by
        refine (hYt.1.flip hc).snoc (hRt.1.get_ne_nil hk) hrk_lt_p (hRt.1.get_isSuffix hk) ?_
        rw [hYt.1.flipSufSeq_flipSufSeq]
        rcases ht_in with rfl | rfl <;> [exact Or.inl ht_suf_Y; exact Or.inr ht_suf_Y]
      obtain ⟨w₀, hw₀_ne, hw₀_pre, hw₀_tight⟩ :=
        (hYt.flip hc).exists_tight_snoc_of_isSufSeq_snoc hY'Rk
      have hw₀_pos : 0 < w₀.length := List.length_pos_of_ne_nil hw₀_ne
      have hw₀_le : w₀.length ≤ R[k].length := hw₀_pre.length_le
      have hrk_sl : IsSliceAt Ω' R[k] eI e_k := by
        rw [← hs_k_eq]; exact isSliceAt_affixElem hR_sl hk
      have hw₀_sl_W' : IsSliceAt W' (flipSufSeq p q Y ++ [w₀]).flatten
          0 ((eI - bₘ) + w₀.length) := by
        refine ⟨Nat.zero_le _, by rw [hW'_len]; omega, ?_⟩
        have hsp := wordSlice_append_split W' (Nat.zero_le (eI - bₘ))
          (Nat.le_add_right (eI - bₘ) w₀.length)
        have h1 : wordSlice W' 0 (eI - bₘ) = (flipSufSeq p q Y).flatten := by
          have hw := wordSlice_wordSlice (w := Ω') (a := bₘ) (b := eWin)
            (i := 0) (j := eI - bₘ) (by omega)
          rwa [Nat.add_zero, show bₘ + (eI - bₘ) = eI by omega, hY'_sl.2.2] at hw
        have h2 : wordSlice W' (eI - bₘ) ((eI - bₘ) + w₀.length) = w₀ := by
          have hw := wordSlice_wordSlice (w := Ω') (a := bₘ) (b := eWin)
            (i := eI - bₘ) (j := (eI - bₘ) + w₀.length) (by omega)
          have hw' := wordSlice_wordSlice (w := Ω') (a := eI) (b := e_k)
            (i := 0) (j := w₀.length) (by omega)
          rw [hrk_sl.2.2, wordSlice_zero_left, ← List.prefix_iff_eq_take.mp hw₀_pre,
            Nat.add_zero] at hw'
          rwa [show bₘ + (eI - bₘ) = eI by omega,
            show bₘ + ((eI - bₘ) + w₀.length) = eI + w₀.length by omega, ← hw'] at hw
        rw [← hsp, h1, h2, List.flatten_append, List.flatten_singleton]
      have hle := hY'_cap.2 false (flipSufSeq p q Y ++ [w₀]) 0 ((eI - bₘ) + w₀.length)
        ⟨(isTightAffixSeq_false _ _ _).mpr hw₀_tight, hw₀_sl_W'⟩
        (by rw [sliceIntersect_iff]; omega)
      omega
    · have hbₘ_lt_sk : bₘ < s_k := by omega
      obtain ⟨m, hm, hsm_le, hsm_lt_end⟩ :=
        exists_sufSeqElem_of_lt_flatten_if Y (m := s_k - bₘ) (by omega)
      rcases eq_or_lt_of_le hsm_le with hsm_eq | hsm_lt
      · have hm_pos : 1 ≤ m := by
          by_contra hm0
          have hmz : m = 0 := by omega
          rw [hmz, sufSeqElemStart_zero] at hsm_eq; omega
        have hYm_sl : IsSliceAt Ω' (flipSufSeq p q (Y.take m)).flatten bₘ s_k := by
          refine ⟨hbₘ_lt_sk.le, hs_k_lt.le.trans hY'_sl.2.1, ?_⟩
          have hw := wordSlice_wordSlice (w := Ω') (a := bₘ) (b := eI)
            (i := 0) (j := s_k - bₘ) (by omega)
          rw [Nat.add_zero, show bₘ + (s_k - bₘ) = s_k by omega, hY'_sl.2.2,
            wordSlice_zero_left] at hw
          have hsp : (flipSufSeq p q (Y.take m)).flatten ++
              (flipSufSeq p q (Y.drop m)).flatten = (flipSufSeq p q Y).flatten := by
            rw [← List.flatten_append, ← flipSufSeq_append, List.take_append_drop]
          have hlen_m : (flipSufSeq p q (Y.take m)).flatten.length = s_k - bₘ := by
            rw [length_flatten_flipSufSeq hpq, ← sufSeqElemStart_def, hsm_eq]
          rw [← hsp, List.take_left' hlen_m] at hw
          exact hw.symm
        have hYm_ge_p : p.length ≤ s_k - bₘ := by
          have h0 := hYt.1.pos_length
          have hy0_len := (hYt.1.head_inPair h0).length_eq hpq
          have hsp := congrArg List.flatten (List.take_append_drop 1 (Y.take m))
          have h1 : (Y.take m).take 1 = [Y[0]] := by
            rcases Y with _ | ⟨x, xs⟩
            · simp at h0
            · cases m with | zero => omega | succ _ => simp
          rw [List.flatten_append, h1, List.flatten_singleton] at hsp
          have hlen := congrArg List.length hsp
          rw [List.length_append, hy0_len, ← sufSeqElemStart_def, hsm_eq] at hlen; omega
        have hco := (sufSeqs_coflip hc ⟨(hYt.1.take hm_pos).flip hc, hYm_sl⟩
          ⟨hRt.1.take hk_pos, hRk_take_sl⟩).1
        rw [affixSeqsCoflip_def, flipAffixSeq_false, flipAffixSeq_false,
          (hYt.1.take hm_pos).flipSufSeq_flipSufSeq, slicesCoflip_iff, Nat.min_self] at hco
        let b₀ := max bₘ bR
        let u := wordSlice (Y.take m).flatten (b₀ - bₘ) (s_k - bₘ)
        have hu_len : u.length = s_k - b₀ := by
          dsimp only [u]; rw [length_wordSlice_of_le _ (by
            rw [← sufSeqElemStart_def, hsm_eq])]; omega
        have hu_suf_Ym : u <:+ (Y.take m).flatten := by
          have hlen_m : (Y.take m).flatten.length = s_k - bₘ := by
            rw [← sufSeqElemStart_def, hsm_eq]
          dsimp only [u]; rw [← hlen_m, wordSlice_length_right]; exact List.drop_suffix _ _
        have hu_suf_fRk : u <:+ (flipSufSeq p q (R.take k)).flatten := by
          have hfl_len : (flipSufSeq p q (R.take k)).flatten.length = s_k - bR := by
            rw [length_flatten_flipSufSeq hpq, hRk_take_sl.length_eq]
          dsimp only [u, b₀]
          rw [hco, ← hfl_len, wordSlice_length_right]; exact List.drop_suffix _ _
        have hm_f : m < (flipSufSeq p q Y).length := by rwa [length_flipSufSeq]
        have hext_m := (hYt.1.flip hc).get_suffix_inPair hm_pos hm_f
        have hget_f : (flipSufSeq p q Y)[m] = sflp p q Y[m] := by simp [flipSufSeq_def]
        have htk_f : (flipSufSeq p q ((flipSufSeq p q Y).take m)).flatten = (Y.take m).flatten := by
          rw [← flipSufSeq_take, hYt.1.flipSufSeq_flipSufSeq]
        rw [htk_f, hget_f] at hext_m
        obtain ⟨tm, htm_in, htm_suf⟩ :
            ∃ tm, InPair p q tm ∧ tm <:+ (Y.take m).flatten ++ sflp p q Y[m] := by
          rcases hext_m with hp | hq <;> [exact ⟨p, Or.inl rfl, hp⟩; exact ⟨q, Or.inr rfl, hq⟩]
        have htm_len : tm.length = p.length := htm_in.length_eq hpq
        have hsym_len : (sflp p q Y[m]).length = Y[m].length := length_sflp hpq
        have hym_pos : 0 < Y[m].length := List.length_pos_of_ne_nil (hYt.1.get_ne_nil hm)
        have hym_lt_p : Y[m].length < p.length := hYt.1.get_lt_length hm_pos hm
        have htm_suf_u : tm <:+ u ++ sflp p q Y[m] := by
          refine isSuffix_of_le_if htm_suf ?_ ?_
          · rcases hu_suf_Ym with ⟨l, hl⟩
            exact ⟨l, by simpa [List.append_assoc] using congrArg (· ++ sflp p q Y[m]) hl⟩
          · rw [List.length_append, hu_len, hsym_len, htm_len]; dsimp only [b₀]; omega
        have htm_suf_Rk : tm <:+ (flipSufSeq p q (R.take k)).flatten ++ sflp p q Y[m] := by
          rcases htm_suf_u with ⟨l1, hl1⟩
          rcases hu_suf_fRk with ⟨l2, hl2⟩
          exact ⟨l2 ++ l1, by simp [← hl2, ← hl1, List.append_assoc]⟩
        have hsym_pre_Rk : sflp p q Y[m] <+: R[k] := by
          have hs_ym : IsSliceAt Ω' (sflp p q Y[m]) s_k (bₘ + sufSeqElemEnd Y m) := by
            have hs := isSliceAt_affixElem hY'_sl hm_f
            rwa [affixElemStart_def, sufSeqElemStart_flipSufSeq hpq, hsm_eq,
              show bₘ + (s_k - bₘ) = s_k by omega, affixElemEnd_def,
              sufSeqElemEnd_flipSufSeq hpq, hget_f] at hs
          have hs_rk : IsSliceAt Ω' R[k] s_k e_k := isSliceAt_affixElem hR_sl hk
          have he_ym_le : bₘ + sufSeqElemEnd Y m ≤ eI := by
            have := sufSeqElemEnd_le_flatten Y m; omega
          have hsp := wordSlice_append_split Ω' (by omega : s_k ≤ bₘ + sufSeqElemEnd Y m)
            (he_ym_le.trans hk_end_gt.le)
          rw [hs_ym.2.2, hs_rk.2.2] at hsp
          exact ⟨_, hsp⟩
        have hym_lt_rk : Y[m].length < R[k].length := by
          have he_ym : sufSeqElemEnd Y m ≤ Y.flatten.length := sufSeqElemEnd_le_flatten Y m
          rw [sufSeqElemEnd_eq_add hm, hsm_eq] at he_ym
          omega
        rcases htm_suf_Rk with ⟨l1, hl1⟩
        rcases hsym_pre_Rk with ⟨r1, hr1⟩
        set fRk := (flipSufSeq p q (R.take k)).flatten
        have hfRk_ge : p.length ≤ fRk.length := by
          dsimp only [fRk]; rw [length_flatten_flipSufSeq hpq, hRk_take_sl.length_eq]; omega
        have hsp_wk : fRk ++ R[k] = l1 ++ tm ++ r1 := by
          rw [← hr1, ← List.append_assoc, ← hl1, List.append_assoc]
        have hsl_tm := isSliceAt_of_eq_append hsp_wk
        have hl1_len : l1.length = fRk.length + Y[m].length - p.length := by
          have := congrArg List.length hl1
          rw [List.length_append, List.length_append, htm_len, hsym_len] at this; omega
        dsimp only [fRk] at hl1_len hfRk_ge
        exact hRt.2 k hk hk_pos l1.length tm htm_in hsl_tm
          ⟨by rw [hl1_len]; omega, by rw [hl1_len]; omega,
            by rw [List.length_append, hl1_len]; omega⟩
      · have hm_f : m < (flipSufSeq p q Y).length := by rwa [length_flipSufSeq]
        have he_ym_le : bₘ + sufSeqElemEnd Y m ≤ eI := by
          have := sufSeqElemEnd_le_flatten Y m; omega
        have hov : SliceBeforeOverlap
            (affixElemStart bₘ (flipSufSeq p q Y) m) (affixElemEnd bₘ (flipSufSeq p q Y) m)
            s_k e_k := by
          rw [sliceBeforeOverlap_iff, affixElemStart_def, sufSeqElemStart_flipSufSeq hpq,
            affixElemEnd_def, sufSeqElemEnd_flipSufSeq hpq]
          exact ⟨by omega, by omega, he_ym_le.trans hk_end_gt.le⟩
        obtain ⟨t, ht_in, ht_suf⟩ := (sufSeqs_coflip hc ⟨hYt.1.flip hc, hY'_sl⟩
          ⟨hRt.1, hR_sl⟩).2.1 m k hm_f hk hov
        have ht_len : t.length = p.length := ht_in.length_eq hpq
        have hRk1_sl : IsSliceAt Ω' (R.take (k + 1)).flatten bR e_k := by
          refine ⟨by dsimp only [e_k]; rw [affixElemEnd_def]; omega, he_k_le_eR.trans hR_sl.2.1, ?_⟩
          have hsp : (R.take (k + 1)).flatten ++ (R.drop (k + 1)).flatten = R.flatten := by
            rw [← List.flatten_append, List.take_append_drop]
          have hw := wordSlice_wordSlice (w := Ω') (a := bR) (b := eR)
            (i := 0) (j := (R.take (k + 1)).flatten.length)
            (by rw [hR_sl.end_eq, ← hsp, List.length_append]; omega)
          rw [hR_sl.2.2, wordSlice_zero_left, ← hsp, List.take_left, Nat.add_zero] at hw
          simpa [e_k, affixElemEnd_def, sufSeqElemEnd_def] using hw.symm
        rcases ht_suf with ⟨lt, hlt_eq⟩
        have ht_le_k1 : p.length ≤ e_k - bR := by
          have := hRk1_sl.length_eq
          have := congrArg List.length hlt_eq; rw [List.length_append, ht_len] at this; omega
        have ht_sl_Ω' : IsSliceAt Ω' t (e_k - p.length) e_k := by
          refine ⟨by omega, he_k_le_eR.trans hR_sl.2.1, ?_⟩
          have hlen_k1 := hRk1_sl.length_eq
          have hw := wordSlice_wordSlice (w := Ω') (a := bR) (b := e_k)
            (i := e_k - bR - p.length) (j := e_k - bR) (by omega)
          rw [hRk1_sl.2.2, ← hlen_k1, wordSlice_length_right, hlen_k1, ← hlt_eq,
            List.drop_left' (by
              have := congrArg List.length hlt_eq; rw [List.length_append, ht_len] at this; omega)]
            at hw
          simpa [show bR + (e_k - bR - p.length) = e_k - p.length by omega,
            show bR + (e_k - bR) = e_k by omega] using hw.symm
        have ht_sl_W' : IsSliceAt W' [t].flatten (e_k - p.length - bₘ) (e_k - bₘ) := by
          rw [List.flatten_singleton]
          refine ⟨by omega, by rw [hW'_len]; omega, ?_⟩
          have hw := wordSlice_wordSlice (w := Ω') (a := bₘ) (b := eWin)
            (i := e_k - p.length - bₘ) (j := e_k - bₘ) (by omega)
          rw [show bₘ + (e_k - p.length - bₘ) = e_k - p.length by omega,
            show bₘ + (e_k - bₘ) = e_k by omega, ht_sl_Ω'.2.2] at hw
          exact hw
        have ht_tight : IsTightAffixSeqAt p q W' false [t] (e_k - p.length - bₘ) (e_k - bₘ) :=
          ⟨(isTightAffixSeq_false _ _ _).mpr (isTightSufSeq_singleton hpq ht_in
            (List.ne_nil_of_length_pos (by rw [ht_len]; omega))), ht_sl_W'⟩
        have hle := hY'_cap.2 false [t] (e_k - p.length - bₘ) (e_k - bₘ) ht_tight
          (by rw [sliceIntersect_iff]; omega)
        omega

private lemma lift_isSliceAt_wordSlice {Ω S : List A} {a b i j : ℕ}
    (hab : a ≤ b) (hb : b ≤ Ω.length) (hs : IsSliceAt (wordSlice Ω a b) S i j) :
    IsSliceAt Ω S (a + i) (a + j) := by
  have hwl : (wordSlice Ω a b).length = b - a := length_wordSlice_of_le Ω hb
  have hj_le : j ≤ b - a := hwl ▸ hs.2.1
  refine ⟨Nat.add_le_add_left hs.1 a, by omega, ?_⟩
  have hw := wordSlice_wordSlice (w := Ω) (a := a) (b := b) (i := i) (j := j) (by omega)
  exact hw.symm.trans hs.2.2

private lemma cappedSuf_in_wordSlice {p q Ω : List A} {Y : List (List A)} {bₘ eI eWin : ℕ}
    (heI_win : eI ≤ eWin) (hwin_Ω : eWin ≤ Ω.length) (hcap : IsCappedSufSeq p q Ω Y bₘ eI) :
    IsCappedSufSeq p q (wordSlice Ω bₘ eWin) Y 0 (eI - bₘ) := by
  have hwl : (wordSlice Ω bₘ eWin).length = eWin - bₘ := length_wordSlice_of_le Ω hwin_Ω
  have hY_sl : IsSliceAt (wordSlice Ω bₘ eWin) Y.flatten 0 (eI - bₘ) := by
    refine ⟨Nat.zero_le _, by rw [hwl]; omega, ?_⟩
    have hw := wordSlice_wordSlice (w := Ω) (a := bₘ) (b := eWin) (i := 0) (j := eI - bₘ)
      (by have := hcap.1.2.1; omega)
    rw [Nat.add_zero, show bₘ + (eI - bₘ) = eI by have := hcap.1.2.1; omega, hcap.1.2.2.2] at hw
    exact hw
  refine ⟨⟨hcap.1.1, hY_sl⟩, fun isPre R bR eR hR hinter ↦ ?_⟩
  have hR_Ω : IsTightAffixSeqAt p q Ω isPre R (bₘ + bR) (bₘ + eR) :=
    ⟨hR.1, lift_isSliceAt_wordSlice (hcap.1.2.1.trans heI_win) hwin_Ω hR.2⟩
  rw [sliceIntersect_iff] at hinter
  have hle := hcap.2 isPre R (bₘ + bR) (bₘ + eR) hR_Ω
    (by rw [sliceIntersect_iff]; have := hcap.1.2.1; omega)
  have := hcap.1.2.1; omega

private lemma cappedPre_in_wordSlice {p q Ω : List A} {Z : List (List A)} {bₘ bJ f₁ : ℕ}
    (hbₘ_bJ : bₘ ≤ bJ) (hf₁_Ω : f₁ ≤ Ω.length) (hcap : IsCappedPreSeq p q Ω Z bJ f₁) :
    IsCappedPreSeq p q (wordSlice Ω bₘ f₁) Z (bJ - bₘ) (f₁ - bₘ) := by
  have hwl : (wordSlice Ω bₘ f₁).length = f₁ - bₘ := length_wordSlice_of_le Ω hf₁_Ω
  have hZ_sl : IsSliceAt (wordSlice Ω bₘ f₁) Z.flatten (bJ - bₘ) (f₁ - bₘ) := by
    refine ⟨by have := hcap.1.2.1; omega, by rw [hwl], ?_⟩
    have hw := wordSlice_wordSlice (w := Ω) (a := bₘ) (b := f₁)
      (i := bJ - bₘ) (j := f₁ - bₘ) (by have := hcap.1.2.1; omega)
    rw [show bₘ + (bJ - bₘ) = bJ by omega,
      show bₘ + (f₁ - bₘ) = f₁ by have := hcap.1.2.1; omega, hcap.1.2.2.2] at hw
    exact hw
  refine ⟨⟨hcap.1.1, hZ_sl⟩, fun isPre R bR eR hR hinter ↦ ?_⟩
  have hR_Ω : IsTightAffixSeqAt p q Ω isPre R (bₘ + bR) (bₘ + eR) :=
    ⟨hR.1, lift_isSliceAt_wordSlice (hbₘ_bJ.trans hcap.1.2.1) hf₁_Ω hR.2⟩
  rw [sliceIntersect_iff] at hinter
  have hle := hcap.2 isPre R (bₘ + bR) (bₘ + eR) hR_Ω
    (by rw [sliceIntersect_iff]; have := hcap.1.2.1; omega)
  omega

/-- Analysis of the region immediately to the right of an island `(I, bI, eI)` inside `Ω` (whose
last entry is `(false, Yₘ, bₘ, eI)`):
- Either no island in `Ω` starts at `≥ eI`, in which case `[eI, |Ω|)` contains no `{p, q}`-affix
  sequence, is fixed by `wordFlip`, and `flipSufSeq p q Yₘ` is capped in `wordSlice Ω' bₘ |Ω'|`;
- Or there is a minimum `bJ ≥ eI` of an island `(J, bJ, eJ)` in `Ω` (with first entry
  `(true, Z₁, bJ, f₁)`), in which case `flipSufSeq p q Yₘ` is capped in `wordSlice Ω' bₘ f₁`, and
  either `bJ - eI < |p|` or `[eI, bJ)` has no `{p, q}`-affix sequence and is fixed by `wordFlip`. -/
private lemma island_right_window_analysis {p q Ω : List A} {I : List (IslandElem A)}
    {Yₘ : List (List A)} {bI bₘ eI : ℕ} (hc : IsCompatible p q) (hco : AllowsTightCoflips p q Ω)
    (hI : IsIsland p q Ω I bI eI) (hI_last : I[I.length - 1]? = some (false, Yₘ, bₘ, eI))
    (hYₘcap : IsCappedSufSeq p q Ω Yₘ bₘ eI) :
    let Ω' := wordFlip p q Ω
    (HasNoAffixSeq p q (wordSlice Ω eI Ω.length) ∧
      wordSlice Ω' eI Ω'.length = wordSlice Ω eI Ω.length ∧
      IsCappedSufSeq p q (wordSlice Ω' bₘ Ω'.length) (flipSufSeq p q Yₘ) 0 (eI - bₘ)) ∨
    ∃ J bJ eJ Z₁ f₁,
      IsIsland p q Ω J bJ eJ ∧
      eI ≤ bJ ∧
      (∀ J' bJ' eJ', IsIsland p q Ω J' bJ' eJ' → eI ≤ bJ' → bJ ≤ bJ') ∧
      J[0]? = some (true, Z₁, bJ, f₁) ∧
      eI + p.length ≤ f₁ ∧
      f₁ ≤ Ω'.length ∧
      (bJ - eI < p.length ∨
        (HasNoAffixSeq p q (wordSlice Ω eI bJ) ∧ wordSlice Ω' eI bJ = wordSlice Ω eI bJ)) ∧
      IsCappedSufSeq p q (wordSlice Ω' bₘ f₁) (flipSufSeq p q Yₘ) 0 (eI - bₘ) := by
  dsimp only
  have hpq : p.length = q.length := hc.length_eq
  set Ω' := wordFlip p q Ω
  have hΩ'_len : Ω'.length = Ω.length := length_wordFlip p q Ω
  have hl_lt : I.length - 1 < I.length := by have := hI.1; omega
  have hl_eq : I[I.length - 1]'hl_lt = (false, Yₘ, bₘ, eI) := by
    rw [List.getElem?_eq_getElem hl_lt, Option.some.injEq] at hI_last; exact hI_last
  have hYₘ_tight_at : IsTightAffixSeqAt p q Ω false Yₘ bₘ eI := by
    have ht := hI.2.1 I[I.length - 1] (List.getElem_mem hl_lt)
    rwa [hl_eq] at ht
  have hYₘt : IsTightSufSeq p q Yₘ := (isTightAffixSeq_false _ _ _).mp hYₘ_tight_at.1
  have hbI_lt_eI : bI < eI := hI.bounds.1
  have heI_Ω : eI ≤ Ω.length := hI.bounds.2.1
  have hbₘ_le_eI : bₘ ≤ eI := hYₘcap.1.2.1
  have hy_len : Yₘ.flatten.length = eI - bₘ := hYₘcap.1.2.length_eq
  have hy'_len : (flipSufSeq p q Yₘ).flatten.length = eI - bₘ := by
    rw [length_flatten_flipSufSeq hpq, hy_len]
  have hYₘ'_sl : IsSliceAt Ω' (flipSufSeq p q Yₘ).flatten bₘ eI := by
    rw [← flipAffixSeq_false]; exact wordFlip_slice_of_tightAffixSeqAt hco hYₘ_tight_at
  by_cases hexJ : ∃ bJ : ℕ, eI ≤ bJ ∧ ∃ J eJ, IsIsland p q Ω J bJ eJ
  · right
    obtain ⟨bJ, heI_bJ, J, eJ, hJ, hbJ_min⟩ :
        ∃ bJ : ℕ, eI ≤ bJ ∧ ∃ J eJ, IsIsland p q Ω J bJ eJ ∧
          ∀ J' bJ' eJ', IsIsland p q Ω J' bJ' eJ' → eI ≤ bJ' → bJ ≤ bJ' := by
      classical
      obtain ⟨hge, J, eJ, hJ⟩ := Nat.find_spec hexJ
      refine ⟨Nat.find hexJ, hge, J, eJ, hJ, fun J' bJ' eJ' hJ' hge' ↦ ?_⟩
      by_contra hlt
      exact Nat.find_min hexJ (Nat.lt_of_not_ge hlt) ⟨hge', J', eJ', hJ'⟩
    rcases hJ.2.2.1 with ⟨Z₁, f₁, hJ0, hZ₁cap⟩
    have h0_lt : 0 < J.length := by have := hJ.1; omega
    have h0_eq : J[0]'h0_lt = (true, Z₁, bJ, f₁) := by
      rw [List.getElem?_eq_getElem h0_lt, Option.some.injEq] at hJ0; exact hJ0
    have hZ₁_tight_at : IsTightAffixSeqAt p q Ω true Z₁ bJ f₁ := by
      have ht := hJ.2.1 J[0] (List.getElem_mem h0_lt); rwa [h0_eq] at ht
    have hZ₁t : IsTightPreSeq p q Z₁ := (isTightAffixSeq_true _ _ _).mp hZ₁_tight_at.1
    obtain ⟨hz_ge_p, hbJ_lt_f₁⟩ := affixSeqAt_len_ge_p' hZ₁_tight_at.isAffixSeqAt
    have hf₁_Ω : f₁ ≤ Ω.length := hZ₁cap.1.2.2.1
    have hz_len : Z₁.flatten.length = f₁ - bJ := hZ₁cap.1.2.length_eq
    have hz'_len : (flipPreSeq p q Z₁).flatten.length = f₁ - bJ := by
      rw [length_flatten_flipPreSeq hpq, hz_len]
    have hZ₁'_sl : IsSliceAt Ω' (flipPreSeq p q Z₁).flatten bJ f₁ := by
      rw [← flipAffixSeq_true]; exact wordFlip_slice_of_tightAffixSeqAt hco hZ₁_tight_at
    set δ := wordSlice Ω eI bJ
    have hδ_len : δ.length = bJ - eI := length_wordSlice_of_le Ω (hf₁_Ω.trans' hbJ_lt_f₁.le)
    have hδ_sl_Ω : IsSliceAt Ω δ eI bJ := ⟨heI_bJ, hbJ_lt_f₁.le.trans hf₁_Ω, rfl⟩
    have hno_tight_in_δ : ∀ ip S bS eS, IsTightAffixSeqAt p q Ω ip S bS eS →
        eI ≤ bS → bJ ≤ bS ∨ bJ < eS := by
      intro ip S bS eS hS_at hge
      by_contra hboth
      push Not at hboth
      obtain ⟨_, hbS_lt_eS⟩ := affixSeqAt_len_ge_p' hS_at.isAffixSeqAt
      obtain ⟨K, bK, eK, hK, hbK_bS, heS_eK⟩ := exists_island_covering hS_at
      by_cases hbK_lt : bK < eI
      · obtain ⟨_, he_eq⟩ := hI.eq_span_of_intersect hK (by rw [sliceIntersect_iff]; omega)
        omega
      · have hle := hbJ_min K bK eK hK (Nat.le_of_not_lt hbK_lt)
        omega
    have hδ_no : HasNoAffixSeq p q δ := by
      rw [hasNoAffixSeq_iff_no_inPair hpq hYₘt.1.p_ne_nil]
      intro bt t ht hsl
      have ht_len : t.length = p.length := ht.length_eq hpq
      have ht_pos : 0 < t.length := ht_len ▸ List.length_pos_of_ne_nil hYₘt.1.p_ne_nil
      have ht_Ω : IsTightAffixSeqAt p q Ω false [t] (eI + bt) (eI + (bt + t.length)) :=
        ⟨(isTightAffixSeq_false _ _ _).mpr (isTightSufSeq_singleton hpq ht
          (List.ne_nil_of_length_pos ht_pos)),
          by rw [List.flatten_singleton]; exact lift_isSliceAt_wordSlice heI_bJ hδ_sl_Ω.2.1 hsl⟩
      have hbd := hno_tight_in_δ false [t] (eI + bt) (eI + (bt + t.length)) ht_Ω
        (Nat.le_add_right _ _)
      have := hsl.2.1; rw [hδ_len] at this; omega
    set U := wordSlice Ω bₘ f₁
    have hU_eq : U = Yₘ.flatten ++ δ ++ Z₁.flatten := by
      dsimp only [U, δ]
      have hsp1 := wordSlice_append_split Ω hbₘ_le_eI heI_bJ
      have hsp2 := wordSlice_append_split Ω (hbₘ_le_eI.trans heI_bJ) hbJ_lt_f₁.le
      rw [← hsp2, ← hsp1, hYₘcap.1.2.2.2, hZ₁cap.1.2.2.2]
    have hYₘ_cap_U : IsCappedSufSeq p q (Yₘ.flatten ++ δ ++ Z₁.flatten) Yₘ 0 Yₘ.flatten.length := by
      rw [← hU_eq, hy_len]; exact cappedSuf_in_wordSlice (heI_bJ.trans hbJ_lt_f₁.le) hf₁_Ω hYₘcap
    have hZ₁_cap_U : IsCappedPreSeq p q (Yₘ.flatten ++ δ ++ Z₁.flatten) Z₁
        (Yₘ.flatten.length + δ.length) (Yₘ.flatten ++ δ ++ Z₁.flatten).length := by
      have hlen_U : (Yₘ.flatten ++ δ ++ Z₁.flatten).length = f₁ - bₘ := by
        rw [← hU_eq]; exact length_wordSlice_of_le Ω hf₁_Ω
      rw [← hU_eq, hy_len, hδ_len, show eI - bₘ + (bJ - eI) = bJ - bₘ by omega,
        show U.length = f₁ - bₘ from length_wordSlice_of_le Ω hf₁_Ω]
      exact cappedPre_in_wordSlice (hbₘ_le_eI.trans heI_bJ) hf₁_Ω hZ₁cap
    refine ⟨J, bJ, eJ, Z₁, f₁, hJ, heI_bJ, hbJ_min, hJ0, by omega,
      by rw [hΩ'_len]; exact hf₁_Ω, ?_, ?_⟩
    · by_cases hlt_p : bJ - eI < p.length
      · exact Or.inl hlt_p
      · right
        refine ⟨hδ_no, ?_⟩
        have hno_isl_δ : ∀ K bK eK, IsIsland p q Ω K bK eK → ¬ SliceIntersect bK eK eI bJ := by
          intro K bK eK hK hinter
          rw [sliceIntersect_iff] at hinter
          by_cases hbK_lt : bK < eI
          · obtain ⟨_, he_eq⟩ := hI.eq_span_of_intersect hK (by rw [sliceIntersect_iff]; omega)
            omega
          · have hle := hbJ_min K bK eK hK (Nat.le_of_not_lt hbK_lt)
            omega
        exact (wordFlip_slice_eq_of_no_island_ge_p hc hδ_sl_Ω (Nat.le_of_not_lt hlt_p)
          hno_isl_δ).2.2
    · by_cases hbr_ex : ∃ α γ, IsBridge p q Yₘ Z₁ α δ γ
      · rcases hbr_ex with ⟨α, γ, hbr⟩
        have hcb_Ω : IsCappedBridgedWith p q Ω Yₘ Z₁ bₘ eI bJ f₁ α δ γ :=
          ⟨hYₘcap, hZ₁cap, heI_bJ, hδ_sl_Ω, hbr⟩
        have hδ_U : IsSliceAt (Yₘ.flatten ++ δ ++ Z₁.flatten) δ Yₘ.flatten.length
            (Yₘ.flatten.length + δ.length) := by
          refine ⟨Nat.le_add_right _ _,
            by rw [List.length_append, List.length_append]; exact Nat.le_add_right _ _, ?_⟩
          rw [List.append_assoc]
          have ha := wordSlice_append_left Yₘ.flatten (δ ++ Z₁.flatten) 0 δ.length
          rwa [Nat.add_zero, wordSlice_append_right δ Z₁.flatten le_rfl, wordSlice_zero_left,
            List.take_length] at ha
        have hcb_U : IsCappedBridgedWith p q (Yₘ.flatten ++ δ ++ Z₁.flatten) Yₘ Z₁
            0 Yₘ.flatten.length (Yₘ.flatten.length + δ.length)
            (Yₘ.flatten ++ δ ++ Z₁.flatten).length α δ γ :=
          ⟨hYₘ_cap_U, hZ₁_cap_U, Nat.le_add_right _ _, hδ_U, hbr⟩
        have hbg_sl := wordFlip_slice_of_cappedBridged hc hYₘt hZ₁t hcb_Ω
        have hW'_eq : wordSlice Ω' bₘ f₁ =
            (flipSufSeq p q Yₘ).flatten ++ bridgeFlipGap p q Yₘ Z₁ α δ γ ++
              (flipPreSeq p q Z₁).flatten := by
          have hsp1 := wordSlice_append_split Ω' hbₘ_le_eI heI_bJ
          have hsp2 := wordSlice_append_split Ω' (hbₘ_le_eI.trans heI_bJ) hbJ_lt_f₁.le
          rw [← hsp2, ← hsp1, hYₘ'_sl.2.2, hbg_sl.2.2, hZ₁'_sl.2.2]
        rw [hW'_eq, ← hy'_len]
        exact (capped_after_bridge_flip hc hYₘt hZ₁t hcb_U).1
      · have hYₘ_blk_U : IsBlockedSufSeq p q (Yₘ.flatten ++ δ ++ Z₁.flatten) Yₘ
            0 Yₘ.flatten.length := by
          refine ⟨hYₘ_cap_U, ?_⟩
          rintro ⟨S, bS, eS, α, β_S, γ, hSt, hcb_S⟩
          rw [← hU_eq] at hcb_S
          have hbₘ_le_f₁ : bₘ ≤ f₁ := (hbₘ_le_eI.trans heI_bJ).trans hbJ_lt_f₁.le
          have hS_Ω : IsTightAffixSeqAt p q Ω true S (bₘ + bS) (bₘ + eS) :=
            ⟨(isTightAffixSeq_true _ _ _).mpr hSt,
              lift_isSliceAt_wordSlice hbₘ_le_f₁ hf₁_Ω hcb_S.2.1.1.2⟩
          obtain ⟨_, hbS_lt_eS⟩ := affixSeqAt_len_ge_p' hS_Ω.isAffixSeqAt
          have heS_le_U : eS ≤ f₁ - bₘ := by
            have := hcb_S.2.1.1.2.2.1; rwa [length_wordSlice_of_le Ω hf₁_Ω] at this
          have heI_le_bS : eI ≤ bₘ + bS := by have := hcb_S.2.2.1; omega
          have hbJ_lt_eS : bJ < bₘ + eS := by
            by_contra hle_bJ
            have hS_δ : IsSliceAt δ S.flatten (bₘ + bS - eI) (bₘ + eS - eI) := by
              refine ⟨by omega, by rw [hδ_len]; omega, ?_⟩
              have hw := wordSlice_wordSlice (w := Ω) (a := eI) (b := bJ)
                (i := bₘ + bS - eI) (j := bₘ + eS - eI) (by omega)
              rwa [show eI + (bₘ + bS - eI) = bₘ + bS by omega,
                show eI + (bₘ + eS - eI) = bₘ + eS by omega, hS_Ω.2.2.2] at hw
            exact hδ_no ⟨true, S, bₘ + bS - eI, bₘ + eS - eI,
              (isAffixSeq_true _ _ _).mpr hSt.1, hS_δ⟩
          have hbJ_le_bS : bJ ≤ bₘ + bS :=
            hZ₁cap.2 true S (bₘ + bS) (bₘ + eS) hS_Ω (by rw [sliceIntersect_iff]; omega)
          have hZ₁_U : IsTightAffixSeqAt p q U true Z₁ (bJ - bₘ) (f₁ - bₘ) := by
            refine ⟨(isTightAffixSeq_true _ _ _).mpr hZ₁t, ?_⟩
            have hlen_U : (Yₘ.flatten ++ δ ++ Z₁.flatten).length = f₁ - bₘ := by
              rw [← hU_eq]; exact length_wordSlice_of_le Ω hf₁_Ω
            rw [hU_eq, ← hlen_U, show bJ - bₘ = Yₘ.flatten.length + δ.length by omega]
            exact hZ₁_cap_U.1.2
          have hbS_le_bJ : bS ≤ bJ - bₘ :=
            hcb_S.2.1.2 true Z₁ (bJ - bₘ) (f₁ - bₘ) hZ₁_U (by rw [sliceIntersect_iff]; omega)
          have hbS_eq : bS = bJ - bₘ := by omega
          have hβ_eq : β_S = δ := by
            have hw := lift_isSliceAt_wordSlice hbₘ_le_f₁ hf₁_Ω hcb_S.2.2.2.1
            rw [hy_len, hbS_eq, show bₘ + (eI - bₘ) = eI by omega,
              show bₘ + (bJ - bₘ) = bJ by omega] at hw
            exact hw.2.2.symm
          subst β_S
          have hS_pre_Ω : IsPreSeqAt p q Ω S bJ (bₘ + eS) :=
            ⟨hSt.1, by have h := hS_Ω.2; rwa [show bₘ + bS = bJ by omega] at h⟩
          exact hbr_ex ⟨α, γ, bridge_transfer_same_ends hc hYₘcap.1 hS_pre_Ω
            hYₘcap.1 hZ₁cap.1 hcb_S.2.2.2.2⟩
        have hZ₁_blk_U : IsBlockedPreSeq p q (Yₘ.flatten ++ δ ++ Z₁.flatten) Z₁
            (Yₘ.flatten.length + δ.length) (Yₘ.flatten ++ δ ++ Z₁.flatten).length := by
          refine ⟨hZ₁_cap_U, ?_⟩
          rintro ⟨S, bS, eS, α, β_S, γ, hSt, hcb_S⟩
          rw [← hU_eq] at hcb_S
          have hbₘ_le_f₁ : bₘ ≤ f₁ := (hbₘ_le_eI.trans heI_bJ).trans hbJ_lt_f₁.le
          have hS_Ω : IsTightAffixSeqAt p q Ω false S (bₘ + bS) (bₘ + eS) :=
            ⟨(isTightAffixSeq_false _ _ _).mpr hSt,
              lift_isSliceAt_wordSlice hbₘ_le_f₁ hf₁_Ω hcb_S.1.1.2⟩
          obtain ⟨_, hbS_lt_eS⟩ := affixSeqAt_len_ge_p' hS_Ω.isAffixSeqAt
          have heS_le_bJ : bₘ + eS ≤ bJ := by
            have := hcb_S.2.2.1; rw [hy_len, hδ_len] at this; omega
          have hbS_lt_eI : bₘ + bS < eI := by
            by_contra hge_eI
            have hS_δ : IsSliceAt δ S.flatten (bₘ + bS - eI) (bₘ + eS - eI) := by
              refine ⟨by omega, by rw [hδ_len]; omega, ?_⟩
              have hw := wordSlice_wordSlice (w := Ω) (a := eI) (b := bJ)
                (i := bₘ + bS - eI) (j := bₘ + eS - eI) (by omega)
              rwa [show eI + (bₘ + bS - eI) = bₘ + bS by omega,
                show eI + (bₘ + eS - eI) = bₘ + eS by omega, hS_Ω.2.2.2] at hw
            exact hδ_no ⟨false, S, bₘ + bS - eI, bₘ + eS - eI,
              (isAffixSeq_false _ _ _).mpr hSt.1, hS_δ⟩
          have heS_le_eI : bₘ + eS ≤ eI :=
            hYₘcap.2 false S (bₘ + bS) (bₘ + eS) hS_Ω (by rw [sliceIntersect_iff]; omega)
          have hYₘ_U : IsTightAffixSeqAt p q U false Yₘ 0 (eI - bₘ) := by
            rw [hU_eq, ← hy_len]
            exact ⟨(isTightAffixSeq_false _ _ _).mpr hYₘt, hYₘ_cap_U.1.2⟩
          have heI_le_eS : eI - bₘ ≤ eS :=
            hcb_S.1.2 false Yₘ 0 (eI - bₘ) hYₘ_U (by rw [sliceIntersect_iff]; omega)
          have heS_eq : eS = eI - bₘ := by omega
          have hβ_eq : β_S = δ := by
            have hw := lift_isSliceAt_wordSlice hbₘ_le_f₁ hf₁_Ω hcb_S.2.2.2.1
            rw [heS_eq, hy_len, hδ_len, show bₘ + (eI - bₘ) = eI by omega,
              show bₘ + (eI - bₘ + (bJ - eI)) = bJ by omega] at hw
            exact hw.2.2.symm
          subst β_S
          have hS_suf_Ω : IsSufSeqAt p q Ω S (bₘ + bS) eI :=
            ⟨hSt.1, by have h := hS_Ω.2; rwa [show bₘ + eS = eI by omega] at h⟩
          exact hbr_ex ⟨α, γ, bridge_transfer_same_ends hc hS_suf_Ω hZ₁cap.1
            hYₘcap.1 hZ₁cap.1 hcb_S.2.2.2.2⟩
        have hδ_fixed : IsSliceAt Ω' δ eI bJ := by
          refine wordFlip_slice_eq_of_no_island_no_bridge hc hδ_sl_Ω ?_ ?_
          · intro K bK eK hK hinter
            rw [sliceIntersect_iff] at hinter
            by_cases hbK_lt : bK < eI
            · obtain ⟨_, he_eq⟩ := hI.eq_span_of_intersect hK (by rw [sliceIntersect_iff]; omega)
              omega
            · have hle := hbJ_min K bK eK hK (Nat.le_of_not_lt hbK_lt)
              omega
          · intro I₀ J₀ bI₀ eI₀ bJ₀ eJ₀ α₀ β₀ γ₀ hibr hinter
            rw [sliceIntersect_iff] at hinter
            rcases hibr.2.2.2.2 with ⟨Y₀, bₘ₀, Z₀, f₁₀, hI₀_l, hJ₀_0, hbr₀⟩
            have htri₀ := hbr₀.2.2.1
            have hβ₀_lt : bJ₀ - eI₀ < p.length := by
              have habg := htri₀.1.length_eq hpq
              have ha := List.length_pos_of_ne_nil htri₀.alpha_ne_nil
              have hg := List.length_pos_of_ne_nil htri₀.gamma_ne_nil
              have hb := hibr.2.2.2.1.length_eq
              simp only [List.length_append] at habg; omega
            have heI₀_eq : eI₀ = eI := by
              rcases lt_trichotomy eI₀ eI with hlt | rfl | hgt
              · exfalso
                by_cases hbI_lt₀ : bI < eI₀
                · obtain ⟨_, heq⟩ := hI.eq_span_of_intersect hibr.1
                    (by rw [sliceIntersect_iff]; have := hibr.1.bounds.1; omega)
                  omega
                · have := hI.bounds.2.2; omega
              · rfl
              · exfalso
                by_cases hbI₀_lt : bI₀ < eI
                · obtain ⟨_, heq⟩ := hI.eq_span_of_intersect hibr.1
                    (by rw [sliceIntersect_iff]; have := hibr.1.bounds.1; omega)
                  omega
                · have hle := hbJ_min I₀ bI₀ eI₀ hibr.1 (Nat.le_of_not_lt hbI₀_lt)
                  have := hibr.1.bounds.1; omega
            have hbJ₀_eq : bJ₀ = bJ := by
              have hle_bJ₀ : bJ ≤ bJ₀ := hbJ_min J₀ bJ₀ eJ₀ hibr.2.1 (by omega)
              rcases eq_or_lt_of_le hle_bJ₀ with rfl | hlt
              · rfl
              · exfalso
                by_cases hbJ₀_lt_eJ : bJ₀ < eJ
                · obtain ⟨heq, _⟩ := hJ.eq_span_of_intersect hibr.2.1
                    (by rw [sliceIntersect_iff]; have := hibr.2.1.bounds.1; omega)
                  omega
                · have := hJ.bounds.2.2; omega
            subst eI₀ bJ₀
            have hβ₀_eq : β₀ = δ := hibr.2.2.2.1.2.2.symm
            subst β₀
            rcases hibr.1.2.2.2.1 with ⟨Y₀', bₘ₀', hI₀_l', hY₀'cap⟩
            rcases hibr.2.1.2.2.1 with ⟨Z₀', f₁₀', hJ₀_0', hZ₀'cap⟩
            rw [hI₀_l] at hI₀_l'; simp only [Option.some.injEq, Prod.mk.injEq] at hI₀_l'
            rcases hI₀_l' with ⟨_, rfl, rfl, _⟩
            rw [hJ₀_0] at hJ₀_0'; simp only [Option.some.injEq, Prod.mk.injEq] at hJ₀_0'
            rcases hJ₀_0' with ⟨_, rfl, _, rfl⟩
            exact hbr_ex ⟨α₀, γ₀, bridge_transfer_same_ends hc hY₀'cap.1 hZ₀'cap.1
              hYₘcap.1 hZ₁cap.1 hbr₀⟩
        have hW'_eq : wordSlice Ω' bₘ f₁ =
            (flipSufSeq p q Yₘ).flatten ++ δ ++ (flipPreSeq p q Z₁).flatten := by
          have hsp1 := wordSlice_append_split Ω' hbₘ_le_eI heI_bJ
          have hsp2 := wordSlice_append_split Ω' (hbₘ_le_eI.trans heI_bJ) hbJ_lt_f₁.le
          rw [← hsp2, ← hsp1, hYₘ'_sl.2.2, hδ_fixed.2.2, hZ₁'_sl.2.2]
        rw [hW'_eq, ← hy'_len]
        exact (blocked_after_yz_flip hc hYₘt hZ₁t hδ_no hYₘ_blk_U hZ₁_blk_U).1.1
  · left
    set δ := wordSlice Ω eI Ω.length
    have hδ_len : δ.length = Ω.length - eI := length_wordSlice_of_le Ω le_rfl
    have hδ_sl_Ω : IsSliceAt Ω δ eI Ω.length := ⟨heI_Ω, le_rfl, rfl⟩
    have hno_isl_ge : ∀ J bJ eJ, IsIsland p q Ω J bJ eJ → eJ ≤ eI := by
      intro J bJ eJ hJ
      by_contra hgt
      by_cases hbJ_lt : bJ < eI
      · obtain ⟨_, he_eq⟩ := hI.eq_span_of_intersect hJ (by rw [sliceIntersect_iff]; omega)
        omega
      · exact hexJ ⟨bJ, Nat.le_of_not_lt hbJ_lt, J, eJ, hJ⟩
    have hδ_no : HasNoAffixSeq p q δ := by
      rw [hasNoAffixSeq_iff_no_inPair hpq hYₘt.1.p_ne_nil]
      intro bt t ht hsl
      have ht_len : t.length = p.length := ht.length_eq hpq
      have hp_pos := List.length_pos_of_ne_nil hYₘt.1.p_ne_nil
      have ht_Ω : IsTightAffixSeqAt p q Ω false [t] (eI + bt) (eI + (bt + t.length)) :=
        ⟨(isTightAffixSeq_false _ _ _).mpr (isTightSufSeq_singleton hpq ht
          (List.ne_nil_of_length_pos (ht_len ▸ hp_pos))),
          by rw [List.flatten_singleton]; exact lift_isSliceAt_wordSlice heI_Ω le_rfl hsl⟩
      obtain ⟨J, bJ, eJ, hJ, _, he_eJ⟩ := exists_island_covering ht_Ω
      have := hno_isl_ge J bJ eJ hJ; omega
    have hδ_fixed : IsSliceAt Ω' δ eI Ω.length := by
      refine wordFlip_slice_eq_of_no_island_no_bridge hc hδ_sl_Ω ?_ ?_
      · intro K bK eK hK hinter
        rw [sliceIntersect_iff] at hinter; have := hno_isl_ge K bK eK hK; omega
      · intro I₀ J₀ bI₀ eI₀ bJ₀ eJ₀ α₀ β₀ γ₀ hibr hinter
        rw [sliceIntersect_iff] at hinter
        have := hno_isl_ge J₀ bJ₀ eJ₀ hibr.2.1
        have := hibr.2.1.bounds.1; omega
    have hU_eq : wordSlice Ω bₘ Ω.length = Yₘ.flatten ++ δ := by
      have hsp := wordSlice_append_split Ω hbₘ_le_eI heI_Ω
      rw [← hsp, hYₘcap.1.2.2.2]
    have hYₘ_blk_U : IsBlockedSufSeq p q (Yₘ.flatten ++ δ) Yₘ 0 Yₘ.flatten.length := by
      have hcap_U : IsCappedSufSeq p q (Yₘ.flatten ++ δ) Yₘ 0 Yₘ.flatten.length := by
        rw [← hU_eq, hy_len]; exact cappedSuf_in_wordSlice heI_Ω le_rfl hYₘcap
      refine ⟨hcap_U, ?_⟩
      rintro ⟨S, bS, eS, _, _, _, hSt, hcb_S⟩
      have hy_le_bS : Yₘ.flatten.length ≤ bS := hcb_S.2.2.1
      have hbS_le_eS : bS ≤ eS := hcb_S.2.1.1.2.1
      have heS_le : eS ≤ Yₘ.flatten.length + δ.length := by
        have := hcb_S.2.1.1.2.2.1; rwa [List.length_append] at this
      have hS_δ : IsSliceAt δ S.flatten (bS - Yₘ.flatten.length) (eS - Yₘ.flatten.length) := by
        refine ⟨by omega, by omega, ?_⟩
        have ha := wordSlice_append_left Yₘ.flatten δ
          (bS - Yₘ.flatten.length) (eS - Yₘ.flatten.length)
        rw [show Yₘ.flatten.length + (bS - Yₘ.flatten.length) = bS by omega,
          show Yₘ.flatten.length + (eS - Yₘ.flatten.length) = eS by omega,
          hcb_S.2.1.1.2.2.2] at ha
        exact ha.symm
      exact hδ_no ⟨true, S, bS - Yₘ.flatten.length, eS - Yₘ.flatten.length,
        (isAffixSeq_true _ _ _).mpr hSt.1, hS_δ⟩
    have hW'_eq : wordSlice Ω' bₘ Ω'.length = (flipSufSeq p q Yₘ).flatten ++ δ := by
      rw [hΩ'_len]
      have hsp := wordSlice_append_split Ω' hbₘ_le_eI heI_Ω
      rw [← hsp, hYₘ'_sl.2.2, hδ_fixed.2.2]
    refine ⟨hδ_no, by rw [hΩ'_len]; exact hδ_fixed.2.2, ?_⟩
    rw [hW'_eq, ← hy'_len]
    exact (blocked_after_y_flip hc hYₘt hδ_no hYₘ_blk_U).1

private lemma no_tightSufSeq_past_island_end {p q Ω : List A} {I : List (IslandElem A)}
    {R : List (List A)} {bI eI bR eR : ℕ} (hc : IsCompatible p q)
    (hco : AllowsTightCoflips p q Ω) (hI : IsIsland p q Ω I bI eI)
    (hRt : IsTightSufSeq p q R) (hR_sl : IsSliceAt (wordFlip p q Ω) R.flatten bR eR)
    (hinter : SliceIntersect bI eI bR eR) : eR ≤ eI := by
  by_contra h_gt
  have heI_lt : eI < eR := Nat.lt_of_not_ge h_gt
  rcases hI.2.2.2.1 with ⟨Yₘ, bₘ, hI_last, hYₘcap⟩
  have hl_lt : I.length - 1 < I.length := by have := hI.1; omega
  have hl_eq : I[I.length - 1]'hl_lt = (false, Yₘ, bₘ, eI) := by
    rw [List.getElem?_eq_getElem hl_lt, Option.some.injEq] at hI_last; exact hI_last
  have hYₘ_tight_at : IsTightAffixSeqAt p q Ω false Yₘ bₘ eI := by
    have ht := hI.2.1 I[I.length - 1] (List.getElem_mem hl_lt); rwa [hl_eq] at ht
  have hYₘt : IsTightSufSeq p q Yₘ := (isTightAffixSeq_false _ _ _).mp hYₘ_tight_at.1
  have hbₘ_lt_eI : bₘ < eI := (affixSeqAt_len_ge_p' hYₘ_tight_at.isAffixSeqAt).2
  rw [sliceIntersect_iff] at hinter
  have hinter_Yₘ : SliceIntersect bₘ eI bR eR := by rw [sliceIntersect_iff]; omega
  have hYₘ'_sl : IsSliceAt (wordFlip p q Ω) (flipSufSeq p q Yₘ).flatten bₘ eI := by
    simpa using wordFlip_slice_of_tightAffixSeqAt hco hYₘ_tight_at
  rcases island_right_window_analysis hc hco hI hI_last hYₘcap with
      ⟨_, _, hcap_end⟩ | ⟨J, bJ, eJ, Z₁, f₁, _, _, _, _, heI_p_f₁, hf₁_len, _, hcap_f₁⟩
  · have hle := no_tightSufSeq_past_local_capped hc hYₘt
      (by rw [length_wordFlip]; exact hI.bounds.2.1) le_rfl hYₘ'_sl hcap_end
      hRt hR_sl hinter_Yₘ (Or.inl hR_sl.2.1)
    omega
  · have hle := no_tightSufSeq_past_local_capped hc hYₘt
      (by omega) hf₁_len hYₘ'_sl hcap_f₁ hRt hR_sl hinter_Yₘ (Or.inr heI_p_f₁)
    omega

private lemma no_tightPreSeq_before_island_start {p q Ω : List A} {J : List (IslandElem A)}
    {R : List (List A)} {bJ eJ bR eR : ℕ} (hc : IsCompatible p q)
    (hco : AllowsTightCoflips p q Ω) (hJ : IsIsland p q Ω J bJ eJ)
    (hRt : IsTightPreSeq p q R) (hR_sl : IsSliceAt (wordFlip p q Ω) R.flatten bR eR)
    (hinter : SliceIntersect bJ eJ bR eR) : bJ ≤ bR := by
  have heJ_Ω : eJ ≤ Ω.length := hJ.bounds.2.1
  have hbJ_le : bJ ≤ eJ := hJ.bounds.1.le
  have hJr := hJ.reverse
  have hRr_sl : IsSliceAt (wordFlip p.reverse q.reverse Ω.reverse) (revWordSeq R).flatten
      (Ω.length - eR) (Ω.length - bR) := by
    rw [← wordFlip_reverse hc hco, flatten_revWordSeq]
    have hr := hR_sl.reverse
    rwa [length_wordFlip] at hr
  have heR_Ω : eR ≤ Ω.length := by have := hR_sl.2.1; rwa [length_wordFlip] at this
  have hbR_eR : bR ≤ eR := hR_sl.1
  rw [sliceIntersect_iff] at hinter
  have hinter_r : SliceIntersect (Ω.length - eJ) (Ω.length - bJ)
      (Ω.length - eR) (Ω.length - bR) := by
    rw [sliceIntersect_iff]; omega
  have hle := no_tightSufSeq_past_island_end hc.reverse hco.reverse hJr
    (isTightPreSeq_iff_isTightSufSeq_reverse.mp hRt) hRr_sl hinter_r
  omega

private lemma isCappedSufSeq_last_of_island {p q Ω : List A} {I : List (IslandElem A)}
    {Yₘ : List (List A)} {bI bₘ eI : ℕ} (hc : IsCompatible p q) (hco : AllowsTightCoflips p q Ω)
    (hI : IsIsland p q Ω I bI eI) (hI_last : I[I.length - 1]? = some (false, Yₘ, bₘ, eI))
    (hYₘcap : IsCappedSufSeq p q Ω Yₘ bₘ eI) :
    IsCappedSufSeq p q (wordFlip p q Ω) (flipSufSeq p q Yₘ) bₘ eI := by
  have hpq : p.length = q.length := hc.length_eq
  set Ω' := wordFlip p q Ω
  have hΩ'_len : Ω'.length = Ω.length := length_wordFlip p q Ω
  have hl_lt : I.length - 1 < I.length := by have := hI.1; omega
  have hl_eq : I[I.length - 1]'hl_lt = (false, Yₘ, bₘ, eI) := by
    rw [List.getElem?_eq_getElem hl_lt, Option.some.injEq] at hI_last; exact hI_last
  have hYₘ_tight_at : IsTightAffixSeqAt p q Ω false Yₘ bₘ eI := by
    have ht := hI.2.1 I[I.length - 1] (List.getElem_mem hl_lt); rwa [hl_eq] at ht
  have hYₘt : IsTightSufSeq p q Yₘ := (isTightAffixSeq_false _ _ _).mp hYₘ_tight_at.1
  have hbI_le_bₘ : bI ≤ bₘ := (hI.mem_subinterval (hl_eq ▸ List.getElem_mem hl_lt)).1
  have hYₘ'_sl : IsSliceAt Ω' (flipSufSeq p q Yₘ).flatten bₘ eI := by
    rw [← flipAffixSeq_false]; exact wordFlip_slice_of_tightAffixSeqAt hco hYₘ_tight_at
  refine ⟨⟨hYₘt.1.flip hc, hYₘ'_sl⟩, fun isPre R bR eR hR hinter ↦ ?_⟩
  rw [sliceIntersect_iff] at hinter
  have hinter_I : SliceIntersect bI eI bR eR := by rw [sliceIntersect_iff]; omega
  cases isPre
  · exact no_tightSufSeq_past_island_end hc hco hI
      ((isTightAffixSeq_false _ _ _).mp hR.1) hR.2 hinter_I
  · by_contra h_gt
    have heI_lt : eI < eR := Nat.lt_of_not_ge h_gt
    have hRt := (isTightAffixSeq_true _ _ _).mp hR.1
    let n := R.length - 1
    have hn_lt : n < R.length := Nat.sub_lt hRt.1.pos_length Nat.zero_lt_one
    have hrn_in := hRt.1.last_inPair hRt.1.pos_length
    have hrn_len : R[n].length = p.length := hrn_in.length_eq hpq
    have hrn_sl := isSliceAt_affixElem hR.2 hn_lt
    have hend_n : affixElemEnd bR R n = eR := by
      dsimp only [n]; rw [affixElemEnd_def, sufSeqElemEnd_def,
        show R.length - 1 + 1 = R.length by have := hRt.1.pos_length; omega, List.take_length]
      exact hR.2.end_eq.symm
    rw [hend_n] at hrn_sl
    set bRn := affixElemStart bR R n
    have hbRn_le_eR : bRn ≤ eR := hrn_sl.1
    have hbRn_eq : bRn + p.length = eR := by
      have := affixElemEnd_eq_add (b := bR) hn_lt; omega
    have heI_le_bRn : eI ≤ bRn := by
      by_contra hlt_n
      have hrn_tight := isTightSufSeq_singleton hpq hrn_in (hRt.1.get_ne_nil hn_lt)
      have hle_n := no_tightSufSeq_past_island_end hc hco hI hrn_tight
        ⟨hrn_sl.1, hrn_sl.2.1, by rw [List.flatten_singleton]; exact hrn_sl.2.2⟩
        (by rw [sliceIntersect_iff]; have := hI.bounds.2.2; omega)
      omega
    rcases island_right_window_analysis hc hco hI hI_last hYₘcap with
        ⟨hδ_no, hδ_eq, _⟩ | ⟨J, bJ, eJ, _, _, hJ, heI_bJ, _, _, _, _, hgap, _⟩
    · have hrn_δ : IsSliceAt (wordSlice Ω eI Ω.length) R[n] (bRn - eI) (eR - eI) := by
        refine ⟨by omega, by
            rw [length_wordSlice_of_le Ω le_rfl]; have := hR.2.2.1; rw [hΩ'_len] at this; omega, ?_⟩
        rw [← hδ_eq]
        have hw := wordSlice_wordSlice (w := Ω') (a := eI) (b := Ω'.length)
          (i := bRn - eI) (j := eR - eI) (by have := hR.2.2.1; omega)
        rwa [show eI + (bRn - eI) = bRn by omega,
          show eI + (eR - eI) = eR by omega, hrn_sl.2.2] at hw
      exact (hasNoAffixSeq_iff_no_inPair hpq hYₘt.1.p_ne_nil).mp hδ_no (bRn - eI) R[n] hrn_in
        (by rwa [show bRn - eI + R[n].length = eR - eI by omega])
    · have heR_le_bJ : eR ≤ bJ := by
        by_contra hgt_bJ
        have hle_bR := no_tightPreSeq_before_island_start hc hco hJ hRt hR.2
          (by rw [sliceIntersect_iff]; have := hJ.bounds.1; omega)
        omega
      rcases hgap with hlt_p | ⟨hδ_no, hδ_eq⟩
      · have hp_pos := List.length_pos_of_ne_nil hYₘt.1.p_ne_nil; omega
      · have hrn_δ : IsSliceAt (wordSlice Ω eI bJ) R[n] (bRn - eI) (eR - eI) := by
          refine ⟨by omega, by
              rw [length_wordSlice_of_le Ω (hJ.bounds.1.le.trans hJ.bounds.2.1)]; omega, ?_⟩
          rw [← hδ_eq]
          have hw := wordSlice_wordSlice (w := Ω') (a := eI) (b := bJ)
            (i := bRn - eI) (j := eR - eI) (by omega)
          rwa [show eI + (bRn - eI) = bRn by omega,
            show eI + (eR - eI) = eR by omega, hrn_sl.2.2] at hw
        exact (hasNoAffixSeq_iff_no_inPair hpq hYₘt.1.p_ne_nil).mp hδ_no (bRn - eI) R[n] hrn_in
          (by rwa [show bRn - eI + R[n].length = eR - eI by omega])

private lemma isCappedPreSeq_first_of_island {p q Ω : List A} {I : List (IslandElem A)}
    {Z₀ : List (List A)} {bI e₀ eI : ℕ} (hc : IsCompatible p q) (hco : AllowsTightCoflips p q Ω)
    (hI : IsIsland p q Ω I bI eI) (hI_first : I[0]? = some (true, Z₀, bI, e₀))
    (hZ₀cap : IsCappedPreSeq p q Ω Z₀ bI e₀) :
    IsCappedPreSeq p q (wordFlip p q Ω) (flipPreSeq p q Z₀) bI e₀ := by
  have heI_Ω : eI ≤ Ω.length := hI.bounds.2.1
  have hbI_le : bI ≤ eI := hI.bounds.1.le
  have he₀_eI : e₀ ≤ eI := by
    have h0_lt : 0 < I.length := by have := hI.1; omega
    have h0_eq : I[0]'h0_lt = (true, Z₀, bI, e₀) := by
      rw [List.getElem?_eq_getElem h0_lt, Option.some.injEq] at hI_first; exact hI_first
    exact (hI.mem_subinterval (h0_eq ▸ List.getElem_mem h0_lt)).2
  have hIr := hI.reverse
  have hIr_last : (revIsland Ω.length I)[(revIsland Ω.length I).length - 1]? =
      some (false, revWordSeq Z₀, Ω.length - e₀, Ω.length - bI) := by
    have h0_lt : 0 < I.length := by have := hI.1; omega
    rw [List.getElem?_eq_getElem (by simp; omega)]
    rw [List.getElem?_eq_getElem h0_lt, Option.some.injEq] at hI_first
    simp [revIsland_def, hI_first]
  have hZ₀r_cap := (isCappedPreSeq_reverse_iff hZ₀cap.1.2.1 (he₀_eI.trans heI_Ω)).mpr hZ₀cap
  have hcap_r := isCappedSufSeq_last_of_island hc.reverse hco.reverse hIr hIr_last hZ₀r_cap
  rw [← wordFlip_reverse hc hco, ← revWordSeq_flipPreSeq,
    ← length_wordFlip p q Ω] at hcap_r
  exact (isCappedPreSeq_reverse_iff hZ₀cap.1.2.1
    (by rw [length_wordFlip]; exact he₀_eI.trans heI_Ω)).mp hcap_r

/-- Lemma `lem-islandFlipIsIsland` (`L6298–6314`): if `{p, q}` is compatible and `Ω` allows tight
coflips, then for every island `I` inside `Ω` at `[bI, eI)`, `flipIsland p q I` is an island
inside `wordFlip p q Ω` at `[bI, eI)`. -/
theorem IsIsland.wordFlip {p q Ω : List A} {I : List (IslandElem A)} {bI eI : ℕ}
    (hc : IsCompatible p q) (hco : AllowsTightCoflips p q Ω)
    (hI : IsIsland p q Ω I bI eI) :
    IsIsland p q (Papers.arxiv_2610_31967.wordFlip p q Ω) (flipIsland p q I) bI eI := by
  refine ⟨by rw [length_flipIsland]; exact hI.1, ?_, ?_, ?_, ?_⟩
  · intro item hmem
    simp only [flipIsland_def, List.mem_map] at hmem
    rcases hmem with ⟨orig, horig, rfl⟩
    have ht := hI.2.1 orig horig
    exact ⟨ht.1.flip hc, wordFlip_slice_of_tightAffixSeqAt hco ht⟩
  · rcases hI.2.2.1 with ⟨Z₀, e₀, h0, hZ₀cap⟩
    refine ⟨flipPreSeq p q Z₀, e₀, ?_,
      isCappedPreSeq_first_of_island hc hco hI h0 hZ₀cap⟩
    have h0_lt : 0 < I.length := by have := hI.1; omega
    rw [List.getElem?_eq_getElem h0_lt, Option.some.injEq] at h0
    rw [List.getElem?_eq_getElem (by rw [length_flipIsland]; exact h0_lt)]
    simp [flipIsland_def, h0]
  · rcases hI.2.2.2.1 with ⟨Yₘ, bₘ, hl, hYₘcap⟩
    refine ⟨flipSufSeq p q Yₘ, bₘ, ?_,
      isCappedSufSeq_last_of_island hc hco hI hl hYₘcap⟩
    have hl_lt : I.length - 1 < I.length := by have := hI.1; omega
    rw [List.getElem?_eq_getElem hl_lt, Option.some.injEq] at hl
    rw [length_flipIsland, List.getElem?_eq_getElem (by rw [length_flipIsland]; exact hl_lt)]
    simp [flipIsland_def, hl]
  · intro i hi
    rw [length_flipIsland] at hi
    simpa [flipIsland_def] using hI.2.2.2.2 i hi

/-- Specialization of `IsIsland.wordFlip` to `Ω ∈ W(p, q)` (`InWordDomain p q Ω`), matching the
exact wording of `lem-islandFlipIsIsland` (`L6298–6304`). -/
theorem IsIsland.wordFlip_of_inWordDomain {p q Ω : List A} {I : List (IslandElem A)} {bI eI : ℕ}
    (hc : IsCompatible p q) (hdom : InWordDomain p q Ω) (hI : IsIsland p q Ω I bI eI) :
    IsIsland p q (Papers.arxiv_2610_31967.wordFlip p q Ω) (flipIsland p q I) bI eI :=
  hI.wordFlip hc (hdom.allowsTightCoflips hc)

end IslandFlipPreservation

section UnconditionalSwap

variable {A : Type*}

private lemma slicesCoflip_getElem_eq_if {F₁ F₂ : List A} {b₁ e₁ b₂ e₂ k : ℕ}
    (hco : SlicesCoflip b₁ e₁ F₁ b₂ e₂ F₂)
    (hF₁ : F₁.length = e₁ - b₁) (hF₂ : F₂.length = e₂ - b₂)
    (hk₁ : b₁ ≤ k ∧ k < e₁) (hk₂ : b₂ ≤ k ∧ k < e₂) :
    F₁[k - b₁]'(by omega) = F₂[k - b₂]'(by omega) := by
  have hsub := hco.eq_on_subinterval (b := k) (e := k + 1)
    ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega⟩
  have hget := congrArg (fun L ↦ L[0]?) hsub
  have hg : ∀ (F : List A) (b e : ℕ) (hlen : F.length = e - b) (hbk : b ≤ k) (hke : k < e),
      (wordSlice F (k - b) (k + 1 - b))[0]? = some (F[k - b]'(by omega)) := by
    intro F b e hlen hbk hke
    rw [List.getElem?_eq_getElem (by rw [length_wordSlice_of_le F (by omega)]; omega)]
    simp [wordSlice_def]
  rw [hg F₁ b₁ e₁ hF₁ hk₁.1 hk₁.2, hg F₂ b₂ e₂ hF₂ hk₂.1 hk₂.2, Option.some.injEq] at hget
  exact hget

/-- Unconditional swap theorem (`L6211–6212`, `L6488–6493`): if `{p, q}` is compatible and `Ω`
allows tight coflips, then `Ω` and `wordFlip p q Ω` are `{p, q}`-swaps of each other (even when
`{p, q}` has a dual tripartition). -/
theorem wordFlip_isPqSwap {p q Ω : List A} (hc : IsCompatible p q)
    (hco : AllowsTightCoflips p q Ω) :
    IsPqSwap p q Ω (wordFlip p q Ω) := by
  have hpq : p.length = q.length := hc.length_eq
  set Ω' := wordFlip p q Ω
  have hΩ'_len : Ω'.length = Ω.length := length_wordFlip p q Ω
  refine ⟨hΩ'_len.symm, fun i tag ↦ ?_⟩
  have ht_len : (pickPair p q tag).length = p.length := length_pickPair hpq tag
  have ht'_len : (pickPair p q (!tag)).length = p.length := length_pickPair hpq (!tag)
  by_cases hp0 : p = []
  · have hq0 : q = [] := List.eq_nil_of_length_eq_zero (hpq.symm.trans (by simp [hp0]))
    have hp0_l : p.length = 0 := by simp [hp0]
    have ht0 : pickPair p q tag = [] := by cases tag <;> simp [pickPair_def, hp0, hq0]
    have ht'0 : pickPair p q (!tag) = [] := by cases tag <;> simp [pickPair_def, hp0, hq0]
    rw [ht0, ht'0]
    simp only [List.length_nil, Nat.add_zero]
    constructor
    · intro hs; exact ⟨le_rfl, by rw [hΩ'_len]; exact hs.2.1, wordSlice_self_right _ _⟩
    · intro hs'; exact ⟨le_rfl, by rw [← hΩ'_len]; exact hs'.2.1, wordSlice_self_right _ _⟩
  · have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp0
    let t := pickPair p q tag
    let t' := pickPair p q (!tag)
    have ht_in : InPair p q t := inPair_pickPair p q tag
    have ht'_in : InPair p q t' := inPair_pickPair p q (!tag)
    have ht_ne : t ≠ [] := List.ne_nil_of_length_pos (by dsimp only [t]; omega)
    have ht'_ne : t' ≠ [] := List.ne_nil_of_length_pos (by dsimp only [t']; omega)
    have hflp_t : flp p q t = t' := by
      dsimp only [t, t']
      rw [flp_def, pflp_of_isPrefix_pickPair List.prefix_rfl, ht_len, ← ht'_len, List.take_length]
    have hflp_t' : flp p q t' = t := by
      dsimp only [t, t']
      rw [flp_def, pflp_of_isPrefix_pickPair List.prefix_rfl, ht'_len, Bool.not_not, ← ht_len,
        List.take_length]
    constructor
    · intro hs
      have htwo_t := hc.isTwoWayBorder (inPair_isAnyBorder ht_in)
      have ht_tight : IsTightAffixSeqAt p q Ω false [t] i (i + t.length) :=
        ⟨(isTightAffixSeq_false _ _ _).mpr (isTightSufSeq_singleton hpq ht_in ht_ne),
          by rwa [List.flatten_singleton]⟩
      have hsl' := wordFlip_slice_of_tightAffixSeqAt hco ht_tight
      have hfl_eq : (flipAffixSeq p q false [t]).flatten = t' := by
        rw [flipAffixSeq_false, flipSufSeq_cons, flipSufSeq_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil, ← htwo_t.flp_eq_sflp, hflp_t]
      rw [hfl_eq] at hsl'
      rwa [show t'.length = t.length by dsimp only [t, t']; omega]
    · intro hs'
      have hi_end_Ω : i + p.length ≤ Ω.length := by
        have := hs'.2.1; dsimp only [t'] at *; rw [ht'_len, hΩ'_len] at this; exact this
      have hex_isl : ∃ I bI eI, IsIsland p q Ω I bI eI ∧ SliceIntersect bI eI i (i + p.length) := by
        by_contra hno
        push Not at hno
        have hw_Ω : IsSliceAt Ω (wordSlice Ω i (i + p.length)) i (i + p.length) :=
          ⟨Nat.le_add_right _ _, hi_end_Ω, rfl⟩
        have hfix := wordFlip_slice_eq_of_no_island_ge_p hc hw_Ω (by omega) hno
        have ht'_Ω : IsSliceAt Ω [t'].flatten i (i + p.length) := by
          rw [List.flatten_singleton]
          refine ⟨Nat.le_add_right _ _, hi_end_Ω, ?_⟩
          have hs'_eq : wordSlice Ω' i (i + p.length) = t' := by
            dsimp only [t'] at hs' ⊢; rw [← ht'_len]; exact hs'.2.2
          exact hfix.2.2.symm.trans hs'_eq
        have ht'_tight_Ω : IsTightAffixSeqAt p q Ω false [t'] i (i + p.length) :=
          ⟨(isTightAffixSeq_false _ _ _).mpr (isTightSufSeq_singleton hpq ht'_in ht'_ne), ht'_Ω⟩
        obtain ⟨I, bI, eI, hI, hbI_i, hi_eI⟩ := exists_island_covering ht'_tight_Ω
        exact hno I bI eI hI (by rw [sliceIntersect_iff]; omega)
      rcases hex_isl with ⟨I, bI, eI, hI, hinter⟩
      have hI' := hI.wordFlip hc hco
      have ht'_tight_Ω' : IsTightAffixSeqAt p q Ω' false [t'] i (i + p.length) :=
        ⟨(isTightAffixSeq_false _ _ _).mpr (isTightSufSeq_singleton hpq ht'_in ht'_ne),
          by rw [List.flatten_singleton]; dsimp only [t'] at hs' ⊢; rwa [← ht'_len]⟩
      obtain ⟨hbI_le_i, hi_end_le_eI⟩ := hI'.subinterval_of_tight_intersect ht'_tight_Ω' hinter
      refine ⟨Nat.le_add_right _ _, by rwa [ht_len], ?_⟩
      have hwl₁ : (wordSlice Ω i (i + t.length)).length = p.length := by
        rw [length_wordSlice_of_le Ω (by dsimp only [t]; rwa [ht_len])]; dsimp only [t]; omega
      refine List.ext_getElem (hwl₁.trans ht_len.symm) fun d hd₁ hd₂ ↦ ?_
      rw [hwl₁] at hd₁
      let k := i + d
      obtain ⟨item, hmem, hbk, hke⟩ := hI.exists_mem_containing (k := k) (by omega) (by omega)
      rcases item with ⟨ip, S, bS, eS⟩
      dsimp only at hbk hke
      have hS_tight : IsTightAffixSeqAt p q Ω ip S bS eS := hI.2.1 (ip, S, bS, eS) hmem
      have hS'_sl := wordFlip_slice_of_tightAffixSeqAt hco hS_tight
      have htwo_t' := hc.isTwoWayBorder (inPair_isAnyBorder ht'_in)
      have hcf : SlicesCoflip bS eS S.flatten i (i + p.length) t := by
        cases ip
        · have h1 : IsSufSeqAt p q Ω' (flipSufSeq p q S) bS eS :=
            ⟨((isTightAffixSeq_false _ _ _).mp hS_tight.1).1.flip hc,
              by rw [← flipAffixSeq_false]; exact hS'_sl⟩
          have h2 : IsSufSeqAt p q Ω' [t'] i (i + p.length) :=
            ⟨isSufSeq_singleton hpq ht'_in ht'_ne, ht'_tight_Ω'.2⟩
          have hc_s := (sufSeqs_coflip hc h1 h2).1
          have hsf_t' : sflp p q t' = t := by
            rw [← htwo_t'.flp_eq_sflp, hflp_t']
          simpa [affixSeqsCoflip_def,
            ((isTightAffixSeq_false _ _ _).mp hS_tight.1).1.flipSufSeq_flipSufSeq, hsf_t']
            using hc_s
        · have h1 : IsPreSeqAt p q Ω' (flipPreSeq p q S) bS eS :=
            ⟨((isTightAffixSeq_true _ _ _).mp hS_tight.1).1.flip hc,
              by rw [← flipAffixSeq_true]; exact hS'_sl⟩
          have h2 : IsPreSeqAt p q Ω' [t'] i (i + p.length) :=
            ⟨isPreSeq_singleton hpq ht'_in ht'_ne, ht'_tight_Ω'.2⟩
          have hc_p := (preSeqs_coflip hc h1 h2).1
          have hpf_t' : pflp p q t' = t := by
            rw [← flp_def, hflp_t']
          simpa [affixSeqsCoflip_def,
            ((isTightAffixSeq_true _ _ _).mp hS_tight.1).1.flipPreSeq_flipPreSeq, hpf_t']
            using hc_p
      have hget_eq := slicesCoflip_getElem_eq_if hcf hS_tight.2.length_eq
        (by dsimp only [t]; omega) ⟨hbk, hke⟩ ⟨Nat.le_add_right i d, by omega⟩
      have hg_Ω : (wordSlice Ω i (i + t.length))[d]'(by rw [hwl₁]; exact hd₁) =
          S.flatten[k - bS]'(by rw [hS_tight.2.length_eq]; dsimp only [k] at *; omega) := by
        have h1 : (wordSlice Ω i (i + t.length))[d]'(by rw [hwl₁]; exact hd₁) =
            Ω[k]'(by omega) := by simp [wordSlice_def, k]
        have h2 : S.flatten[k - bS]'(by rw [hS_tight.2.length_eq]; dsimp only [k] at *; omega) =
            Ω[k]'(by omega) := by
          rw [getElem_of_isSliceAt hS_tight.2]
          congr 1; omega
        exact h1.trans h2.symm
      rw [hg_Ω, hget_eq]
      dsimp only [t, k]
      congr 1; omega

/-- Specialization of `wordFlip_isPqSwap` to `Ω ∈ W(p, q)` (`InWordDomain p q Ω`). -/
theorem wordFlip_isPqSwap_of_inWordDomain {p q Ω : List A} (hc : IsCompatible p q)
    (hdom : InWordDomain p q Ω) :
    IsPqSwap p q Ω (wordFlip p q Ω) :=
  wordFlip_isPqSwap hc (hdom.allowsTightCoflips hc)

end UnconditionalSwap

end Papers.arxiv_2610_31967
