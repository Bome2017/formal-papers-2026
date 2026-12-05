module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Naimi, "Swapping Compatible Words",
   arXiv:2610.31967, https://arxiv.org/abs/2610.31967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_31967.IslandFlip
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Function.Basic
import Mathlib.Data.List.Infix

/-!
# Accounted-For Affix Sequences, Main Theorem, and Dual-Tripartition Counterexample

This module completes Section 7 (*Main Theorem*, lines 6193–6494) of Ramin Naimi,
*Swapping compatible words* (`arXiv:2610.31967`):

- Repaired Lemma `lem-everypqasIsAccountedFor` (`tightAffixSeq_accounted_for`,
  `tightAffixSeq_accounted_for_of_not_hasDualTripartition`, lines 6354–6389).
- Pointwise involution of `wordFlip` (`wordFlip_involutive_of_allowsTightCoflips`, lines 6417–6480).
- Theorem `thm-main` (`L6203–6214`):
  * Unconditional global permutation when `{p, q}` has no dual tripartition
    (`main_theorem_no_dual`, `wordFlipPermOfNoDual`), where `W(p, q)` is all finite words.
  * General compatible bijection on the maximal `wordFlip`-closed subdomain `InBijectionDomain` of
    `W(p, q)` (`main_theorem`, `wordFlipEquiv`, `inBijectionDomain_maximal`,
    `inBijectionDomain_iff_of_not_hasDualTripartition`).
- Public counterexample theorem `everypqas_and_wordDomain_counterexample` refuting the literal
  unrestricted statements of `lem-everypqasIsAccountedFor` (`L6354–6359`) and domain closure
  `Φ(W(p, q)) ⊆ W(p, q)` in `thm-main` (`L6203–6214`) when `{p, q}` has a dual tripartition.

## Main declarations

- `Papers.arxiv_2610_31967.tightAffixSeq_accounted_for`,
  `Papers.arxiv_2610_31967.tightAffixSeq_accounted_for_of_not_hasDualTripartition`:
  `lem-everypqasIsAccountedFor` (`L6354–6389`).
- `Papers.arxiv_2610_31967.wordFlip_involutive_of_allowsTightCoflips`: `Φ(Φ(Ω)) = Ω`.
- `Papers.arxiv_2610_31967.InBijectionDomain`: maximal `Φ`-invariant subdomain `W*(p, q)` of
  `W(p, q)` (equal to all of `List A` when `¬ HasDualTripartition p q`).
- `Papers.arxiv_2610_31967.main_theorem_no_dual`,
  `Papers.arxiv_2610_31967.wordFlipPermOfNoDual`: `thm-main` when `¬ HasDualTripartition p q`.
- `Papers.arxiv_2610_31967.main_theorem`, `Papers.arxiv_2610_31967.wordFlipEquiv`:
  general `thm-main` (`L6203–6214`, `L6417–6494`).
- `Papers.arxiv_2610_31967.everypqas_and_wordDomain_counterexample`: counterexample when
  `HasDualTripartition p q`.

## Source correspondence

- Lemma `lem-everypqasIsAccountedFor` (`L6354–6389`) ->
  `Papers.arxiv_2610_31967.tightAffixSeq_accounted_for`,
  `Papers.arxiv_2610_31967.tightAffixSeq_accounted_for_of_not_hasDualTripartition`
- Theorem `thm-main` (`L6203–6214`, `L6417–6494`) ->
  `Papers.arxiv_2610_31967.main_theorem_no_dual`,
  `Papers.arxiv_2610_31967.wordFlipPermOfNoDual`,
  `Papers.arxiv_2610_31967.main_theorem`, `Papers.arxiv_2610_31967.wordFlipEquiv`

## Formalization Notes

- **`lem-everypqasIsAccountedFor` (`L6354–6389`) and `thm-main` (`L6203–6214`) when
  `HasDualTripartition p q`**:
  In the proof of `lem-everypqasIsAccountedFor` (`L6385–6387`), after showing `S'_C ⊆ (I_0')_C`
  inside `Φ(Ω)`, the paper concludes `Φ⁻¹(S'_C) = S_C` inside `Ω` by invoking that *`Ω` allows
  coflips*. However, `S'` and the entries of `I_0'` live inside `Φ(Ω)`, so opposite-polarity
  coflipping between `S'` and `I_0'` requires `Φ(Ω)` (not just `Ω`) to allow tight coflips. When
  `HasDualTripartition p q`, `Ω ∈ W(p, q)` does not force `Φ(Ω) ∈ W(p, q)`
  (`everypqas_and_wordDomain_counterexample`): for
  `p = [1, 2, 1, 4, 3, 3, 4, 3, 3, 4, 1, 2, 1]`,
  `q = [3, 4, 3, 3, 4, 1, 2, 1, 4, 3, 3, 4, 3]`, and `Ω = q ++ [2, 1, 4, 3] ++ q ∈ W(p, q)`, we
  have `Φ(Ω) = p ++ [4, 3, 3, 4] ++ p ∉ W(p, q)` and tight `S = [p.take 12, q]` has `S'` at
  `[5, 30)` in `Φ(Ω)` while `S` is not at `[5, 30)` in `Ω`. Requiring
  `AllowsTightCoflips p q (Φ(Ω))` (automatic when `¬ HasDualTripartition p q`, and captured
  generally by the maximal `Φ`-invariant subdomain `InBijectionDomain p q`) restores both
  `lem-everypqasIsAccountedFor` and `thm-main`.
-/

@[expose] public section

namespace Papers.arxiv_2610_31967

section AccountedForAndInvolution

variable {A : Type*}

private lemma slicesCoflip_getElem_eq_mt {F₁ F₂ : List A} {b₁ e₁ b₂ e₂ k : ℕ}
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

private lemma exists_inPair_slice_of_affixSeqAt {p q W : List A} {isPre : Bool}
    {S : List (List A)} {b e : ℕ} (h : IsAffixSeqAt p q W isPre S b e) :
    0 < p.length ∧ ∃ bt tag, b ≤ bt ∧ bt + p.length ≤ e ∧
      IsSliceAt W (pickPair p q tag) bt (bt + (pickPair p q tag).length) := by
  have hpq := h.1.length_eq
  cases isPre
  · have hS := (isAffixSeq_false _ _ _).mp h.1
    have h0 := hS.pos_length
    have hp_pos := List.length_pos_of_ne_nil hS.p_ne_nil
    obtain ⟨tag, htag⟩ := inPair_iff_exists_pickPair.mp (hS.head_inPair h0)
    have hsl := isSliceAt_affixElem h.2 h0
    have hend_le := affixElemEnd_le h.2 0
    rw [affixElemEnd_eq_add h0, affixElemStart_zero] at hsl hend_le
    refine ⟨hp_pos, b, tag, le_rfl, ?_, ?_⟩
    · rw [htag, length_pickPair hpq] at hend_le; exact hend_le
    · rwa [htag] at hsl
  · have hS := (isAffixSeq_true _ _ _).mp h.1
    have hpos := hS.pos_length
    have hp_pos := List.length_pos_of_ne_nil hS.p_ne_nil
    have hlast : S.length - 1 < S.length := Nat.sub_lt hpos Nat.zero_lt_one
    obtain ⟨tag, htag⟩ := inPair_iff_exists_pickPair.mp (hS.last_inPair hpos)
    have hsl := isSliceAt_affixElem h.2 hlast
    have hb_le := le_affixElemStart b S (S.length - 1)
    have hend_le := affixElemEnd_le h.2 (S.length - 1)
    rw [affixElemEnd_eq_add hlast] at hsl hend_le
    refine ⟨hp_pos, affixElemStart b S (S.length - 1), tag, hb_le, ?_, ?_⟩
    · rw [htag, length_pickPair hpq] at hend_le; exact hend_le
    · rwa [htag] at hsl

/-- Repaired Lemma `lem-everypqasIsAccountedFor` (`L6354–6389`): if `{p, q}` is compatible, both
`Ω` and `wordFlip p q Ω` allow tight coflips, and `S` is a tight `{p, q}`-affix sequence whose
flip `flipAffixSeq p q isPre S` sits inside `wordFlip p q Ω` at `[b, e)`, then `S` sits inside `Ω`
at `[b, e)`. -/
theorem tightAffixSeq_accounted_for {p q Ω : List A} {isPre : Bool} {S : List (List A)}
    {b e : ℕ} (hc : IsCompatible p q) (hco : AllowsTightCoflips p q Ω)
    (hco' : AllowsTightCoflips p q (wordFlip p q Ω))
    (hSt : IsTightAffixSeq p q isPre S)
    (hS'_sl : IsSliceAt (wordFlip p q Ω) (flipAffixSeq p q isPre S).flatten b e) :
    IsSliceAt Ω S.flatten b e := by
  have hpq : p.length = q.length := hc.length_eq
  set Ω' := wordFlip p q Ω
  have hS'_tight : IsTightAffixSeqAt p q Ω' isPre (flipAffixSeq p q isPre S) b e :=
    ⟨hSt.flip hc, hS'_sl⟩
  obtain ⟨hp_pos, bt, tag', hb_bt, hbt_e, hs_t'⟩ :=
    exists_inPair_slice_of_affixSeqAt hS'_tight.isAffixSeqAt
  have hswap := wordFlip_isPqSwap hc hco
  have hs_t : IsSliceAt Ω (pickPair p q (!tag')) bt (bt + (pickPair p q (!tag')).length) := by
    have h1 := (hswap.2 bt (!tag')).mpr (by rw [Bool.not_not]; exact hs_t')
    exact h1
  have ht_ne : pickPair p q (!tag') ≠ [] :=
    List.ne_nil_of_length_pos (by rw [length_pickPair hpq]; exact hp_pos)
  have ht_tight_Ω : IsTightAffixSeqAt p q Ω false [pickPair p q (!tag')] bt (bt + p.length) :=
    ⟨(isTightAffixSeq_false _ _ _).mpr
      (isTightSufSeq_singleton hpq (inPair_pickPair p q (!tag')) ht_ne),
      by rw [List.flatten_singleton, ← length_pickPair hpq (!tag')]; exact hs_t⟩
  obtain ⟨I₀, bI, eI, hI₀, hbI_bt, hbt_eI⟩ := exists_island_covering ht_tight_Ω
  have hI₀' := hI₀.wordFlip hc hco
  obtain ⟨hbI_b, he_eI⟩ := hI₀'.subinterval_of_tight_intersect hS'_tight
    (by rw [sliceIntersect_iff]; omega)
  have he_Ω : e ≤ Ω.length := he_eI.trans hI₀.bounds.2.1
  refine ⟨hS'_sl.1, he_Ω, ?_⟩
  have hwl₁ : (wordSlice Ω b e).length = e - b := length_wordSlice_of_le Ω he_Ω
  have hwl₂ : S.flatten.length = e - b := by
    have := hS'_sl.length_eq; rwa [length_flatten_flipAffixSeq hpq] at this
  refine List.ext_getElem (hwl₁.trans hwl₂.symm) fun d hd₁ hd₂ ↦ ?_
  rw [hwl₁] at hd₁
  let k := b + d
  obtain ⟨item, hmem, hbk, hke⟩ := hI₀.exists_mem_containing (k := k) (by omega) (by omega)
  rcases item with ⟨ipY, Y, bY, eY⟩
  dsimp only at hbk hke
  have hY_tight : IsTightAffixSeqAt p q Ω ipY Y bY eY := hI₀.2.1 (ipY, Y, bY, eY) hmem
  have hY'_tight : IsTightAffixSeqAt p q Ω' ipY (flipAffixSeq p q ipY Y) bY eY :=
    ⟨hY_tight.1.flip hc, wordFlip_slice_of_tightAffixSeqAt hco hY_tight⟩
  have hcf := hco' ipY (flipAffixSeq p q ipY Y) bY eY isPre (flipAffixSeq p q isPre S) b e
    hY'_tight hS'_tight
  rw [affixSeqsCoflip_def, hY_tight.1.isAffixSeq.flipAffixSeq_flipAffixSeq,
    hSt.isAffixSeq.flipAffixSeq_flipAffixSeq] at hcf
  have hget := slicesCoflip_getElem_eq_mt hcf hY_tight.2.length_eq hwl₂
    ⟨hbk, hke⟩ ⟨Nat.le_add_right b d, by omega⟩
  have hg_Ω : (wordSlice Ω b e)[d]'(by rw [hwl₁]; exact hd₁) =
      Y.flatten[k - bY]'(by rw [hY_tight.2.length_eq]; dsimp only [k] at *; omega) := by
    have h1 : (wordSlice Ω b e)[d]'(by rw [hwl₁]; exact hd₁) = Ω[k]'(by omega) := by
      simp [wordSlice_def, k]
    have h2 : Y.flatten[k - bY]'(by rw [hY_tight.2.length_eq]; dsimp only [k] at *; omega) =
        Ω[k]'(by omega) := by
      rw [getElem_of_isSliceAt hY_tight.2]
      congr 1; omega
    exact h1.trans h2.symm
  rw [hg_Ω, hget]
  dsimp only [k]
  congr 1; omega

/-- Unconditional form of `lem-everypqasIsAccountedFor` (`L6354–6389`) when `{p, q}` has no dual
tripartition. -/
theorem tightAffixSeq_accounted_for_of_not_hasDualTripartition {p q Ω : List A} {isPre : Bool}
    {S : List (List A)} {b e : ℕ} (hc : IsCompatible p q) (hno : ¬ HasDualTripartition p q)
    (hSt : IsTightAffixSeq p q isPre S)
    (hS'_sl : IsSliceAt (wordFlip p q Ω) (flipAffixSeq p q isPre S).flatten b e) :
    IsSliceAt Ω S.flatten b e :=
  tightAffixSeq_accounted_for hc
    (allowsCoflips_of_not_hasDualTripartition hc hno Ω).allowsTightCoflips
    (allowsCoflips_of_not_hasDualTripartition hc hno (wordFlip p q Ω)).allowsTightCoflips
    hSt hS'_sl

private lemma lift_isSliceAt_mt {Ω S : List A} {a b i j : ℕ}
    (hab : a ≤ b) (hb : b ≤ Ω.length) (hs : IsSliceAt (wordSlice Ω a b) S i j) :
    IsSliceAt Ω S (a + i) (a + j) := by
  have hwl : (wordSlice Ω a b).length = b - a := length_wordSlice_of_le Ω hb
  have hj_le : j ≤ b - a := hwl ▸ hs.2.1
  refine ⟨Nat.add_le_add_left hs.1 a, by omega, ?_⟩
  have hw := wordSlice_wordSlice (w := Ω) (a := a) (b := b) (i := i) (j := j) (by omega)
  exact hw.symm.trans hs.2.2

private lemma cappedSuf_in_slice_mt {p q Ω : List A} {Y : List (List A)} {bₘ e₁ f₁ : ℕ}
    (he₁_f₁ : e₁ ≤ f₁) (hf₁_Ω : f₁ ≤ Ω.length) (hcap : IsCappedSufSeq p q Ω Y bₘ e₁) :
    IsCappedSufSeq p q (wordSlice Ω bₘ f₁) Y 0 (e₁ - bₘ) := by
  have hwl : (wordSlice Ω bₘ f₁).length = f₁ - bₘ := length_wordSlice_of_le Ω hf₁_Ω
  have hY_sl : IsSliceAt (wordSlice Ω bₘ f₁) Y.flatten 0 (e₁ - bₘ) := by
    refine ⟨Nat.zero_le _, by rw [hwl]; omega, ?_⟩
    have hw := wordSlice_wordSlice (w := Ω) (a := bₘ) (b := f₁) (i := 0) (j := e₁ - bₘ)
      (by have := hcap.1.2.1; omega)
    rwa [Nat.add_zero, show bₘ + (e₁ - bₘ) = e₁ by have := hcap.1.2.1; omega, hcap.1.2.2.2] at hw
  refine ⟨⟨hcap.1.1, hY_sl⟩, fun isPre R bR eR hR hinter ↦ ?_⟩
  have hR_Ω : IsTightAffixSeqAt p q Ω isPre R (bₘ + bR) (bₘ + eR) :=
    ⟨hR.1, lift_isSliceAt_mt (hcap.1.2.1.trans he₁_f₁) hf₁_Ω hR.2⟩
  rw [sliceIntersect_iff] at hinter
  have hle := hcap.2 isPre R (bₘ + bR) (bₘ + eR) hR_Ω
    (by rw [sliceIntersect_iff]; have := hcap.1.2.1; omega)
  have := hcap.1.2.1; omega

private lemma cappedPre_in_slice_mt {p q Ω : List A} {Z : List (List A)} {bₘ b₂ f₁ : ℕ}
    (hbₘ_b₂ : bₘ ≤ b₂) (hf₁_Ω : f₁ ≤ Ω.length) (hcap : IsCappedPreSeq p q Ω Z b₂ f₁) :
    IsCappedPreSeq p q (wordSlice Ω bₘ f₁) Z (b₂ - bₘ) (f₁ - bₘ) := by
  have hwl : (wordSlice Ω bₘ f₁).length = f₁ - bₘ := length_wordSlice_of_le Ω hf₁_Ω
  have hZ_sl : IsSliceAt (wordSlice Ω bₘ f₁) Z.flatten (b₂ - bₘ) (f₁ - bₘ) := by
    refine ⟨by have := hcap.1.2.1; omega, by rw [hwl], ?_⟩
    have hw := wordSlice_wordSlice (w := Ω) (a := bₘ) (b := f₁)
      (i := b₂ - bₘ) (j := f₁ - bₘ) (by have := hcap.1.2.1; omega)
    rwa [show bₘ + (b₂ - bₘ) = b₂ by omega,
      show bₘ + (f₁ - bₘ) = f₁ by have := hcap.1.2.1; omega, hcap.1.2.2.2] at hw
  refine ⟨⟨hcap.1.1, hZ_sl⟩, fun isPre R bR eR hR hinter ↦ ?_⟩
  have hR_Ω : IsTightAffixSeqAt p q Ω isPre R (bₘ + bR) (bₘ + eR) :=
    ⟨hR.1, lift_isSliceAt_mt (hbₘ_b₂.trans hcap.1.2.1) hf₁_Ω hR.2⟩
  rw [sliceIntersect_iff] at hinter
  have hle := hcap.2 isPre R (bₘ + bR) (bₘ + eR) hR_Ω
    (by rw [sliceIntersect_iff]; have := hcap.1.2.1; omega)
  omega

/-- Pointwise involution of `wordFlip` (`L6417–6480`): whenever `{p, q}` is compatible and both `Ω`
and `wordFlip p q Ω` allow tight coflips, `wordFlip p q (wordFlip p q Ω) = Ω`. -/
theorem wordFlip_involutive_of_allowsTightCoflips {p q Ω : List A}
    (hc : IsCompatible p q) (hco : AllowsTightCoflips p q Ω)
    (hco' : AllowsTightCoflips p q (wordFlip p q Ω)) :
    wordFlip p q (wordFlip p q Ω) = Ω := by
  have hpq : p.length = q.length := hc.length_eq
  set Ω' := wordFlip p q Ω
  have hΩ'_len : Ω'.length = Ω.length := length_wordFlip p q Ω
  refine List.ext_getElem (by rw [length_wordFlip, hΩ'_len]) fun k hk₁ hk₂ ↦ ?_
  have hk_Ω' : k < Ω'.length := by rwa [hΩ'_len]
  by_cases h1 : IsTightAtIndex p q Ω k
  · rcases h1 with ⟨isPre, S, b, e, hS, hbk, hke⟩
    have hS'_tight : IsTightAffixSeqAt p q Ω' isPre (flipAffixSeq p q isPre S) b e :=
      ⟨hS.1.flip hc, wordFlip_slice_of_tightAffixSeqAt hco hS⟩
    rw [wordFlip_getElem_of_tightAffixSeqAt hco' hS'_tight hbk hke]
    simp only [hS.1.isAffixSeq.flipAffixSeq_flipAffixSeq]
    rw [getElem_of_isSliceAt hS.2]
    congr 1; omega
  · by_cases h2 : IsBridgeGapAtIndex p q Ω k
    · rcases h2 with ⟨Y, Z, b₁, e₁, b₂, e₂, α, β, γ, hYt, hZt, hcb, he₁_k, hk_b₂⟩
      obtain ⟨I, J, bI, eJ, hibr⟩ := exists_islandBridge_of_cappedBridged hc hYt hZt hcb
      rcases hibr.2.2.2.2 with ⟨Yₘ, bₘ, Z₁, f₁, hI_last, hJ_first, hbr_m⟩
      rcases hibr.1.2.2.2.1 with ⟨Yₘ', bₘ', hI_last', hYₘcap⟩
      rcases hibr.2.1.2.2.1 with ⟨Z₁', f₁', hJ_first', hZ₁cap⟩
      rw [hI_last] at hI_last'; simp only [Option.some.injEq, Prod.mk.injEq] at hI_last'
      rcases hI_last' with ⟨_, rfl, rfl, _⟩
      rw [hJ_first] at hJ_first'; simp only [Option.some.injEq, Prod.mk.injEq] at hJ_first'
      rcases hJ_first' with ⟨_, rfl, _, rfl⟩
      have hl_lt : I.length - 1 < I.length := by have := hibr.1.1; omega
      have h0_lt : 0 < J.length := by have := hibr.2.1.1; omega
      have hl_eq : I[I.length - 1]'hl_lt = (false, Yₘ, bₘ, e₁) := by
        rw [List.getElem?_eq_getElem hl_lt, Option.some.injEq] at hI_last; exact hI_last
      have h0_eq : J[0]'h0_lt = (true, Z₁, b₂, f₁) := by
        rw [List.getElem?_eq_getElem h0_lt, Option.some.injEq] at hJ_first; exact hJ_first
      have hYₘt : IsTightSufSeq p q Yₘ :=
        (isTightAffixSeq_false _ _ _).mp
          (hl_eq ▸ hibr.1.2.1 I[I.length - 1] (List.getElem_mem hl_lt)).1
      have hZ₁t : IsTightPreSeq p q Z₁ :=
        (isTightAffixSeq_true _ _ _).mp
          (h0_eq ▸ hibr.2.1.2.1 J[0] (List.getElem_mem h0_lt)).1
      have hcb_m : IsCappedBridgedWith p q Ω Yₘ Z₁ bₘ e₁ b₂ f₁ α β γ :=
        ⟨hYₘcap, hZ₁cap, hibr.2.2.1, hibr.2.2.2.1, hbr_m⟩
      have hf₁_Ω : f₁ ≤ Ω.length := hZ₁cap.1.2.2.1
      have hbₘ_e₁ : bₘ ≤ e₁ := hYₘcap.1.2.1
      have hb₂_f₁ : b₂ ≤ f₁ := hZ₁cap.1.2.1
      have hy_len : Yₘ.flatten.length = e₁ - bₘ := hYₘcap.1.2.length_eq
      have hβ_len : β.length = b₂ - e₁ := hibr.2.2.2.1.length_eq
      have hU_eq : wordSlice Ω bₘ f₁ = Yₘ.flatten ++ β ++ Z₁.flatten := by
        have hsp1 := wordSlice_append_split Ω hbₘ_e₁ hibr.2.2.1
        have hsp2 := wordSlice_append_split Ω (hbₘ_e₁.trans hibr.2.2.1) hb₂_f₁
        rw [← hsp2, ← hsp1, hYₘcap.1.2.2.2, hibr.2.2.2.1.2.2, hZ₁cap.1.2.2.2]
      have hδ_U : IsSliceAt (Yₘ.flatten ++ β ++ Z₁.flatten) β Yₘ.flatten.length
          (Yₘ.flatten.length + β.length) := by
        refine ⟨Nat.le_add_right _ _,
          by rw [List.length_append, List.length_append]; exact Nat.le_add_right _ _, ?_⟩
        rw [List.append_assoc]
        have ha := wordSlice_append_left Yₘ.flatten (β ++ Z₁.flatten) 0 β.length
        rwa [Nat.add_zero, wordSlice_append_right β Z₁.flatten le_rfl, wordSlice_zero_left,
          List.take_length] at ha
      have hcb_U : IsCappedBridgedWith p q (Yₘ.flatten ++ β ++ Z₁.flatten) Yₘ Z₁
          0 Yₘ.flatten.length (Yₘ.flatten.length + β.length)
          (Yₘ.flatten ++ β ++ Z₁.flatten).length α β γ := by
        refine ⟨?_, ?_, Nat.le_add_right _ _, hδ_U, hbr_m⟩
        · rw [← hU_eq, hy_len]
          exact cappedSuf_in_slice_mt (hibr.2.2.1.trans hb₂_f₁) hf₁_Ω hYₘcap
        · have hlen_U : (Yₘ.flatten ++ β ++ Z₁.flatten).length = f₁ - bₘ := by
            rw [← hU_eq]; exact length_wordSlice_of_le Ω hf₁_Ω
          rw [← hU_eq, hy_len, hβ_len, show e₁ - bₘ + (b₂ - e₁) = b₂ - bₘ by omega,
            show (wordSlice Ω bₘ f₁).length = f₁ - bₘ from length_wordSlice_of_le Ω hf₁_Ω]
          exact cappedPre_in_slice_mt (hbₘ_e₁.trans hibr.2.2.1) hf₁_Ω hZ₁cap
      obtain ⟨_, α', γ', hcb_U', hbg_inv⟩ := bridge_after_bridgeFlipGap hc hYₘt hZ₁t hcb_U
      set β' := bridgeFlipGap p q Yₘ Z₁ α β γ
      have hI' := hibr.1.wordFlip hc hco
      have hJ' := hibr.2.1.wordFlip hc hco
      have hYₘ'_cap : IsCappedSufSeq p q Ω' (flipSufSeq p q Yₘ) bₘ e₁ := by
        rcases hI'.2.2.2.1 with ⟨Yf, bf, hfl, hYf_cap⟩
        have hfl_eq : (flipIsland p q I)[(flipIsland p q I).length - 1]? =
            some (false, flipSufSeq p q Yₘ, bₘ, e₁) := by
          rw [length_flipIsland, List.getElem?_eq_getElem (by rw [length_flipIsland]; exact hl_lt)]
          simp [flipIsland_def, hl_eq]
        rw [hfl_eq] at hfl; simp only [Option.some.injEq, Prod.mk.injEq] at hfl
        rcases hfl with ⟨_, rfl, rfl, _⟩
        exact hYf_cap
      have hZ₁'_cap : IsCappedPreSeq p q Ω' (flipPreSeq p q Z₁) b₂ f₁ := by
        rcases hJ'.2.2.1 with ⟨Zf, ff, hf0, hZf_cap⟩
        have hf0_eq : (flipIsland p q J)[0]? = some (true, flipPreSeq p q Z₁, b₂, f₁) := by
          rw [List.getElem?_eq_getElem (by rw [length_flipIsland]; exact h0_lt)]
          simp [flipIsland_def, h0_eq]
        rw [hf0_eq] at hf0; simp only [Option.some.injEq, Prod.mk.injEq] at hf0
        rcases hf0 with ⟨_, rfl, _, rfl⟩
        exact hZf_cap
      have hβ'_sl : IsSliceAt Ω' β' e₁ b₂ :=
        wordFlip_slice_of_cappedBridged hc hYₘt hZ₁t hcb_m
      have hcb_m' : IsCappedBridgedWith p q Ω' (flipSufSeq p q Yₘ) (flipPreSeq p q Z₁)
          bₘ e₁ b₂ f₁ α' β' γ' :=
        ⟨hYₘ'_cap, hZ₁'_cap, hibr.2.2.1, hβ'_sl, hcb_U'.2.2.2.2⟩
      rw [wordFlip_getElem_of_cappedBridged hc (hYₘt.flip hc) (hZ₁t.flip hc) hcb_m' he₁_k hk_b₂]
      simp only [hbg_inv]
      rw [getElem_of_isSliceAt hibr.2.2.2.1]
      congr 1; omega
    · have hnot1' : ¬ IsTightAtIndex p q Ω' k := by
        rintro ⟨ip, S', b, e, hS', hbk, hke⟩
        let S := flipAffixSeq p q ip S'
        have hSt : IsTightAffixSeq p q ip S := hS'.1.flip hc
        have hS'_eq : flipAffixSeq p q ip S = S' := hS'.1.isAffixSeq.flipAffixSeq_flipAffixSeq
        have hS_sl := tightAffixSeq_accounted_for hc hco hco' hSt (by rw [hS'_eq]; exact hS'.2)
        exact h1 ⟨ip, S, b, e, ⟨hSt, hS_sl⟩, hbk, hke⟩
      have hnot2' : ¬ IsBridgeGapAtIndex p q Ω' k := by
        rintro ⟨Y', Z', b₁, e₁, b₂, e₂, α', β', γ', hY't, hZ't, hcb', he₁_k, hk_b₂⟩
        let Y := flipSufSeq p q Y'
        let Z := flipPreSeq p q Z'
        have hYt : IsTightSufSeq p q Y := hY't.flip hc
        have hZt : IsTightPreSeq p q Z := hZ't.flip hc
        have hY_sl : IsSliceAt Ω Y.flatten b₁ e₁ :=
          tightAffixSeq_accounted_for hc hco hco' ((isTightAffixSeq_false _ _ _).mpr hYt)
            (by rw [flipAffixSeq_false]; dsimp only [Y]; rw [hY't.1.flipSufSeq_flipSufSeq];
                exact hcb'.1.1.2)
        have hZ_sl : IsSliceAt Ω Z.flatten b₂ e₂ :=
          tightAffixSeq_accounted_for hc hco hco' ((isTightAffixSeq_true _ _ _).mpr hZt)
            (by rw [flipAffixSeq_true]; dsimp only [Z]; rw [hZ't.1.flipPreSeq_flipPreSeq];
                exact hcb'.2.1.1.2)
        obtain ⟨I, bI, eI, hI, hbI_b₁, he₁_eI⟩ :=
          exists_island_covering ⟨(isTightAffixSeq_false _ _ _).mpr hYt, hY_sl⟩
        obtain ⟨J, bJ, eJ, hJ, hbJ_b₂, he₂_eJ⟩ :=
          exists_island_covering ⟨(isTightAffixSeq_true _ _ _).mpr hZt, hZ_sl⟩
        have hI' := hI.wordFlip hc hco
        have hJ' := hJ.wordFlip hc hco
        have heI_eq : eI = e₁ := hI'.end_eq_of_cappedSufSeq hcb'.1 hbI_b₁ he₁_eI
        have hbJ_eq : bJ = b₂ := hJ'.start_eq_of_cappedPreSeq hcb'.2.1 hbJ_b₂ he₂_eJ
        subst eI bJ
        rcases hI.2.2.2.1 with ⟨Yₘ, bₘ, hI_last, hYₘcap⟩
        rcases hJ.2.2.1 with ⟨Z₁, f₁, hJ_first, hZ₁cap⟩
        have hl_lt : I.length - 1 < I.length := by have := hI.1; omega
        have h0_lt : 0 < J.length := by have := hJ.1; omega
        have hl_eq : I[I.length - 1]'hl_lt = (false, Yₘ, bₘ, e₁) := by
          rw [List.getElem?_eq_getElem hl_lt, Option.some.injEq] at hI_last; exact hI_last
        have h0_eq : J[0]'h0_lt = (true, Z₁, b₂, f₁) := by
          rw [List.getElem?_eq_getElem h0_lt, Option.some.injEq] at hJ_first; exact hJ_first
        have hYₘt : IsTightSufSeq p q Yₘ :=
          (isTightAffixSeq_false _ _ _).mp
            (hl_eq ▸ hI.2.1 I[I.length - 1] (List.getElem_mem hl_lt)).1
        have hZ₁t : IsTightPreSeq p q Z₁ :=
          (isTightAffixSeq_true _ _ _).mp
            (h0_eq ▸ hJ.2.1 J[0] (List.getElem_mem h0_lt)).1
        set δ := wordSlice Ω e₁ b₂
        have hf₁_Ω : f₁ ≤ Ω.length := hZ₁cap.1.2.2.1
        have hbₘ_e₁ : bₘ ≤ e₁ := hYₘcap.1.2.1
        have hb₂_f₁ : b₂ ≤ f₁ := hZ₁cap.1.2.1
        have hδ_sl_Ω : IsSliceAt Ω δ e₁ b₂ := ⟨hcb'.2.2.1, hb₂_f₁.trans hf₁_Ω, rfl⟩
        have hβ'_lt_p : b₂ - e₁ < p.length := by
          have htri' := hcb'.2.2.2.2.2.2.1
          have habg := htri'.1.length_eq hpq
          have ha := List.length_pos_of_ne_nil htri'.alpha_ne_nil
          have hg := List.length_pos_of_ne_nil htri'.gamma_ne_nil
          have hb := hcb'.2.2.2.1.length_eq
          simp only [List.length_append] at habg; omega
        have hδ_len : δ.length = b₂ - e₁ := length_wordSlice_of_le Ω (hb₂_f₁.trans hf₁_Ω)
        by_cases hbr_ex : ∃ α γ, IsBridge p q Yₘ Z₁ α δ γ
        · rcases hbr_ex with ⟨α, γ, hbr⟩
          exact h2 ⟨Yₘ, Z₁, bₘ, e₁, b₂, f₁, α, δ, γ, hYₘt, hZ₁t,
            ⟨hYₘcap, hZ₁cap, hcb'.2.2.1, hδ_sl_Ω, hbr⟩, he₁_k, hk_b₂⟩
        · have hδ_no : HasNoAffixSeq p q δ := by
            rw [hasNoAffixSeq_iff_no_inPair hpq hYₘt.1.p_ne_nil]
            intro bt t ht hsl
            have := hsl.2.1; rw [ht.length_eq hpq, hδ_len] at this; omega
          have hy_len : Yₘ.flatten.length = e₁ - bₘ := hYₘcap.1.2.length_eq
          have hz_len : Z₁.flatten.length = f₁ - b₂ := hZ₁cap.1.2.length_eq
          have hU_eq : wordSlice Ω bₘ f₁ = Yₘ.flatten ++ δ ++ Z₁.flatten := by
            have hsp1 := wordSlice_append_split Ω hbₘ_e₁ hcb'.2.2.1
            have hsp2 := wordSlice_append_split Ω (hbₘ_e₁.trans hcb'.2.2.1) hb₂_f₁
            rw [← hsp2, ← hsp1, hYₘcap.1.2.2.2, hZ₁cap.1.2.2.2]
          have hYₘ_cap_U : IsCappedSufSeq p q (Yₘ.flatten ++ δ ++ Z₁.flatten) Yₘ
              0 Yₘ.flatten.length := by
            rw [← hU_eq, hy_len]
            exact cappedSuf_in_slice_mt (hcb'.2.2.1.trans hb₂_f₁) hf₁_Ω hYₘcap
          have hZ₁_cap_U : IsCappedPreSeq p q (Yₘ.flatten ++ δ ++ Z₁.flatten) Z₁
              (Yₘ.flatten.length + δ.length) (Yₘ.flatten ++ δ ++ Z₁.flatten).length := by
            rw [← hU_eq, hy_len, hδ_len, show e₁ - bₘ + (b₂ - e₁) = b₂ - bₘ by omega,
              show (wordSlice Ω bₘ f₁).length = f₁ - bₘ from length_wordSlice_of_le Ω hf₁_Ω]
            exact cappedPre_in_slice_mt (hbₘ_e₁.trans hcb'.2.2.1) hf₁_Ω hZ₁cap
          have hYₘ_blk_U : IsBlockedSufSeq p q (Yₘ.flatten ++ δ ++ Z₁.flatten) Yₘ
              0 Yₘ.flatten.length := by
            refine ⟨hYₘ_cap_U, ?_⟩
            rintro ⟨S, bS, eS, α, β_S, γ, hSt, hcb_S⟩
            rw [← hU_eq] at hcb_S
            have hbₘ_le_f₁ : bₘ ≤ f₁ := hbₘ_e₁.trans (hcb'.2.2.1.trans hb₂_f₁)
            have hS_Ω : IsTightAffixSeqAt p q Ω true S (bₘ + bS) (bₘ + eS) :=
              ⟨(isTightAffixSeq_true _ _ _).mpr hSt,
                lift_isSliceAt_mt hbₘ_le_f₁ hf₁_Ω hcb_S.2.1.1.2⟩
            have hbS_lt_eS : bS < eS := by
              obtain ⟨hp_pos, _, _, hb_bt, hbt_e, _⟩ :=
                exists_inPair_slice_of_affixSeqAt hS_Ω.isAffixSeqAt
              omega
            have heS_le_U : eS ≤ f₁ - bₘ := by
              have := hcb_S.2.1.1.2.2.1; rwa [length_wordSlice_of_le Ω hf₁_Ω] at this
            have he₁_le_bS : e₁ ≤ bₘ + bS := by have := hcb_S.2.2.1; omega
            have hb₂_lt_eS : b₂ < bₘ + eS := by
              by_contra hle_b₂
              have hS_δ : IsSliceAt δ S.flatten (bₘ + bS - e₁) (bₘ + eS - e₁) := by
                refine ⟨by omega, by rw [hδ_len]; omega, ?_⟩
                have hw := wordSlice_wordSlice (w := Ω) (a := e₁) (b := b₂)
                  (i := bₘ + bS - e₁) (j := bₘ + eS - e₁) (by omega)
                rwa [show e₁ + (bₘ + bS - e₁) = bₘ + bS by omega,
                  show e₁ + (bₘ + eS - e₁) = bₘ + eS by omega, hS_Ω.2.2.2] at hw
              exact hδ_no ⟨true, S, bₘ + bS - e₁, bₘ + eS - e₁,
                (isAffixSeq_true _ _ _).mpr hSt.1, hS_δ⟩
            have hb₂_le_bS : b₂ ≤ bₘ + bS :=
              hZ₁cap.2 true S (bₘ + bS) (bₘ + eS) hS_Ω (by rw [sliceIntersect_iff]; omega)
            have hZ₁_U : IsTightAffixSeqAt p q (wordSlice Ω bₘ f₁) true Z₁
                (b₂ - bₘ) (f₁ - bₘ) := by
              refine ⟨(isTightAffixSeq_true _ _ _).mpr hZ₁t, ?_⟩
              have hlen_U : (Yₘ.flatten ++ δ ++ Z₁.flatten).length = f₁ - bₘ := by
                rw [← hU_eq]; exact length_wordSlice_of_le Ω hf₁_Ω
              rw [hU_eq, ← hlen_U, show b₂ - bₘ = Yₘ.flatten.length + δ.length by omega]
              exact hZ₁_cap_U.1.2
            have hbS_le_b₂ : bS ≤ b₂ - bₘ :=
              hcb_S.2.1.2 true Z₁ (b₂ - bₘ) (f₁ - bₘ) hZ₁_U (by rw [sliceIntersect_iff]; omega)
            have hbS_eq : bS = b₂ - bₘ := by omega
            have hβ_eq : β_S = δ := by
              have hw := lift_isSliceAt_mt hbₘ_le_f₁ hf₁_Ω hcb_S.2.2.2.1
              rw [hy_len, hbS_eq, show bₘ + (e₁ - bₘ) = e₁ by omega,
                show bₘ + (b₂ - bₘ) = b₂ by omega] at hw
              exact hw.2.2.symm
            subst β_S
            have hS_pre_Ω : IsPreSeqAt p q Ω S b₂ (bₘ + eS) :=
              ⟨hSt.1, by have h := hS_Ω.2; rwa [show bₘ + bS = b₂ by omega] at h⟩
            exact hbr_ex ⟨α, γ, bridge_transfer_same_ends hc hYₘcap.1 hS_pre_Ω
              hYₘcap.1 hZ₁cap.1 hcb_S.2.2.2.2⟩
          have hZ₁_blk_U : IsBlockedPreSeq p q (Yₘ.flatten ++ δ ++ Z₁.flatten) Z₁
              (Yₘ.flatten.length + δ.length) (Yₘ.flatten ++ δ ++ Z₁.flatten).length := by
            refine ⟨hZ₁_cap_U, ?_⟩
            rintro ⟨S, bS, eS, α, β_S, γ, hSt, hcb_S⟩
            rw [← hU_eq] at hcb_S
            have hbₘ_le_f₁ : bₘ ≤ f₁ := hbₘ_e₁.trans (hcb'.2.2.1.trans hb₂_f₁)
            have hS_Ω : IsTightAffixSeqAt p q Ω false S (bₘ + bS) (bₘ + eS) :=
              ⟨(isTightAffixSeq_false _ _ _).mpr hSt,
                lift_isSliceAt_mt hbₘ_le_f₁ hf₁_Ω hcb_S.1.1.2⟩
            have heS_le_b₂ : bₘ + eS ≤ b₂ := by
              have := hcb_S.2.2.1; rw [hy_len, hδ_len] at this; omega
            have hbS_lt_eS : bS < eS := by
              obtain ⟨hp_pos, _, _, hb_bt, hbt_e, _⟩ :=
                exists_inPair_slice_of_affixSeqAt hS_Ω.isAffixSeqAt
              omega
            have hbS_lt_e₁ : bₘ + bS < e₁ := by
              by_contra hge_e₁
              have hS_δ : IsSliceAt δ S.flatten (bₘ + bS - e₁) (bₘ + eS - e₁) := by
                refine ⟨by omega, by rw [hδ_len]; omega, ?_⟩
                have hw := wordSlice_wordSlice (w := Ω) (a := e₁) (b := b₂)
                  (i := bₘ + bS - e₁) (j := bₘ + eS - e₁) (by omega)
                rwa [show e₁ + (bₘ + bS - e₁) = bₘ + bS by omega,
                  show e₁ + (bₘ + eS - e₁) = bₘ + eS by omega, hS_Ω.2.2.2] at hw
              exact hδ_no ⟨false, S, bₘ + bS - e₁, bₘ + eS - e₁,
                (isAffixSeq_false _ _ _).mpr hSt.1, hS_δ⟩
            have heS_le_e₁ : bₘ + eS ≤ e₁ :=
              hYₘcap.2 false S (bₘ + bS) (bₘ + eS) hS_Ω (by rw [sliceIntersect_iff]; omega)
            have hYₘ_U : IsTightAffixSeqAt p q (wordSlice Ω bₘ f₁) false Yₘ 0 (e₁ - bₘ) := by
              rw [hU_eq, ← hy_len]
              exact ⟨(isTightAffixSeq_false _ _ _).mpr hYₘt, hYₘ_cap_U.1.2⟩
            have he₁_le_eS : e₁ - bₘ ≤ eS :=
              hcb_S.1.2 false Yₘ 0 (e₁ - bₘ) hYₘ_U (by rw [sliceIntersect_iff]; omega)
            have heS_eq : eS = e₁ - bₘ := by omega
            have hβ_eq : β_S = δ := by
              have hw := lift_isSliceAt_mt hbₘ_le_f₁ hf₁_Ω hcb_S.2.2.2.1
              rw [heS_eq, hy_len, hδ_len, show bₘ + (e₁ - bₘ) = e₁ by omega,
                show bₘ + (e₁ - bₘ + (b₂ - e₁)) = b₂ by omega] at hw
              exact hw.2.2.symm
            subst β_S
            have hS_suf_Ω : IsSufSeqAt p q Ω S (bₘ + bS) e₁ :=
              ⟨hSt.1, by have h := hS_Ω.2; rwa [show bₘ + eS = e₁ by omega] at h⟩
            exact hbr_ex ⟨α, γ, bridge_transfer_same_ends hc hS_suf_Ω hZ₁cap.1
              hYₘcap.1 hZ₁cap.1 hcb_S.2.2.2.2⟩
          have hδ_fixed : IsSliceAt Ω' δ e₁ b₂ := by
            refine wordFlip_slice_eq_of_no_island_no_bridge hc hδ_sl_Ω ?_ ?_
            · intro K bK eK hK hinter
              rw [sliceIntersect_iff] at hinter
              have := hK.bounds
              by_cases hbK_lt : bK < e₁
              · obtain ⟨_, heq⟩ := hI.eq_span_of_intersect hK
                  (by rw [sliceIntersect_iff]; have := hI.bounds.1; omega)
                omega
              · obtain ⟨heq, _⟩ := hJ.eq_span_of_intersect hK
                  (by rw [sliceIntersect_iff]; have := hJ.bounds.1; omega)
                omega
            · intro I₀ J₀ bI₀ eI₀ bJ₀ eJ₀ α₀ β₀ γ₀ hibr₀ hinter
              rw [sliceIntersect_iff] at hinter
              rcases hibr₀.2.2.2.2 with ⟨Y₀, bₘ₀, Z₀, f₁₀, hI₀_l, hJ₀_0, hbr₀⟩
              have htri₀ := hbr₀.2.2.1
              have hβ₀_lt : bJ₀ - eI₀ < p.length := by
                have habg := htri₀.1.length_eq hpq
                have ha := List.length_pos_of_ne_nil htri₀.alpha_ne_nil
                have hg := List.length_pos_of_ne_nil htri₀.gamma_ne_nil
                have hb := hibr₀.2.2.2.1.length_eq
                simp only [List.length_append] at habg; omega
              have heI₀_eq : eI₀ = e₁ := by
                rcases lt_trichotomy eI₀ e₁ with hlt | rfl | hgt
                · exfalso
                  by_cases hbI_lt₀ : bI < eI₀
                  · obtain ⟨_, heq⟩ := hI.eq_span_of_intersect hibr₀.1
                      (by rw [sliceIntersect_iff]; have := hibr₀.1.bounds.1; omega)
                    omega
                  · have := hI.bounds.2.2; omega
                · rfl
                · exfalso
                  by_cases hbI₀_lt : bI₀ < e₁
                  · obtain ⟨_, heq⟩ := hI.eq_span_of_intersect hibr₀.1
                      (by rw [sliceIntersect_iff]; have := hI.bounds.1;
                          have := hibr₀.1.bounds.1; omega)
                    omega
                  · obtain ⟨heq, _⟩ := hJ.eq_span_of_intersect hibr₀.1
                      (by rw [sliceIntersect_iff]; have := hJ.bounds.1;
                          have := hibr₀.1.bounds.2.2; omega)
                    have := hibr₀.1.bounds.1; omega
              have hbJ₀_eq : bJ₀ = b₂ := by
                rcases lt_trichotomy bJ₀ b₂ with hlt | rfl | hgt
                · exfalso
                  by_cases hbJ₀_lt : bJ₀ < e₁
                  · omega
                  · obtain ⟨heq, _⟩ := hJ.eq_span_of_intersect hibr₀.2.1
                      (by rw [sliceIntersect_iff]; have := hJ.bounds.1;
                          have := hibr₀.2.1.bounds.2.2; omega)
                    omega
                · rfl
                · exfalso
                  by_cases hbJ₀_lt_eJ : bJ₀ < eJ
                  · obtain ⟨heq, _⟩ := hJ.eq_span_of_intersect hibr₀.2.1
                      (by rw [sliceIntersect_iff]; have := hibr₀.2.1.bounds.1; omega)
                    omega
                  · have := hJ.bounds.2.2; omega
              subst eI₀ bJ₀
              have hβ₀_eq : β₀ = δ := hibr₀.2.2.2.1.2.2.symm
              subst β₀
              rcases hibr₀.1.2.2.2.1 with ⟨Y₀', bₘ₀', hI₀_l', hY₀'cap⟩
              rcases hibr₀.2.1.2.2.1 with ⟨Z₀', f₁₀', hJ₀_0', hZ₀'cap⟩
              rw [hI₀_l] at hI₀_l'; simp only [Option.some.injEq, Prod.mk.injEq] at hI₀_l'
              rcases hI₀_l' with ⟨_, rfl, rfl, _⟩
              rw [hJ₀_0] at hJ₀_0'; simp only [Option.some.injEq, Prod.mk.injEq] at hJ₀_0'
              rcases hJ₀_0' with ⟨_, rfl, _, rfl⟩
              exact hbr_ex ⟨α₀, γ₀, bridge_transfer_same_ends hc hY₀'cap.1 hZ₀'cap.1
                hYₘcap.1 hZ₁cap.1 hbr₀⟩
          have hYₘ'_sl : IsSliceAt Ω' (flipSufSeq p q Yₘ).flatten bₘ e₁ := by
            have ht := hI.2.1 I[I.length - 1] (List.getElem_mem hl_lt)
            rw [hl_eq] at ht
            rw [← flipAffixSeq_false]
            exact wordFlip_slice_of_tightAffixSeqAt hco ht
          have hZ₁'_sl : IsSliceAt Ω' (flipPreSeq p q Z₁).flatten b₂ f₁ := by
            have ht := hJ.2.1 J[0] (List.getElem_mem h0_lt)
            rw [h0_eq] at ht
            rw [← flipAffixSeq_true]
            exact wordFlip_slice_of_tightAffixSeqAt hco ht
          have hW'_eq : wordSlice Ω' bₘ f₁ =
              (flipSufSeq p q Yₘ).flatten ++ δ ++ (flipPreSeq p q Z₁).flatten := by
            have hsp1 := wordSlice_append_split Ω' hbₘ_e₁ hcb'.2.2.1
            have hsp2 := wordSlice_append_split Ω' (hbₘ_e₁.trans hcb'.2.2.1) hb₂_f₁
            rw [← hsp2, ← hsp1, hYₘ'_sl.2.2, hδ_fixed.2.2, hZ₁'_sl.2.2]
          have hblk' := (blocked_after_yz_flip hc hYₘt hZ₁t hδ_no hYₘ_blk_U hZ₁_blk_U).1
          have hβ'_eq_δ : β' = δ := hcb'.2.2.2.1.2.2.symm.trans hδ_fixed.2.2
          subst β'
          have hYₘ'_cap_Ω' : IsCappedSufSeq p q Ω' (flipSufSeq p q Yₘ) bₘ e₁ := by
            rcases hI'.2.2.2.1 with ⟨Yf, bf, hfl, hYf_cap⟩
            have hfl_eq : (flipIsland p q I)[(flipIsland p q I).length - 1]? =
                some (false, flipSufSeq p q Yₘ, bₘ, e₁) := by
              rw [length_flipIsland,
                List.getElem?_eq_getElem (by rw [length_flipIsland]; exact hl_lt)]
              simp [flipIsland_def, hl_eq]
            rw [hfl_eq] at hfl; simp only [Option.some.injEq, Prod.mk.injEq] at hfl
            rcases hfl with ⟨_, rfl, rfl, _⟩
            exact hYf_cap
          have hZ₁'_cap_Ω' : IsCappedPreSeq p q Ω' (flipPreSeq p q Z₁) b₂ f₁ := by
            rcases hJ'.2.2.1 with ⟨Zf, ff, hf0, hZf_cap⟩
            have hf0_eq : (flipIsland p q J)[0]? = some (true, flipPreSeq p q Z₁, b₂, f₁) := by
              rw [List.getElem?_eq_getElem (by rw [length_flipIsland]; exact h0_lt)]
              simp [flipIsland_def, h0_eq]
            rw [hf0_eq] at hf0; simp only [Option.some.injEq, Prod.mk.injEq] at hf0
            rcases hf0 with ⟨_, rfl, _, rfl⟩
            exact hZf_cap
          have hbr_m' : IsBridge p q (flipSufSeq p q Yₘ) (flipPreSeq p q Z₁) α' δ γ' :=
            bridge_transfer_same_ends hc hcb'.1.1 hcb'.2.1.1 hYₘ'_cap_Ω'.1 hZ₁'_cap_Ω'.1
              hcb'.2.2.2.2
          have hy'_len : (flipSufSeq p q Yₘ).flatten.length = e₁ - bₘ := by
            rw [length_flatten_flipSufSeq hpq, hy_len]
          have hf₁_Ω' : f₁ ≤ Ω'.length := by rwa [hΩ'_len]
          have hZ₁'_cap_W' : IsCappedPreSeq p q
              ((flipSufSeq p q Yₘ).flatten ++ δ ++ (flipPreSeq p q Z₁).flatten)
              (flipPreSeq p q Z₁) ((flipSufSeq p q Yₘ).flatten.length + δ.length)
              ((flipSufSeq p q Yₘ).flatten ++ δ ++ (flipPreSeq p q Z₁).flatten).length := by
            have hlen_W' : ((flipSufSeq p q Yₘ).flatten ++ δ ++
                (flipPreSeq p q Z₁).flatten).length = f₁ - bₘ := by
              rw [← hW'_eq]; exact length_wordSlice_of_le Ω' hf₁_Ω'
            rw [← hW'_eq, hy'_len, hδ_len, show e₁ - bₘ + (b₂ - e₁) = b₂ - bₘ by omega,
              show (wordSlice Ω' bₘ f₁).length = f₁ - bₘ from length_wordSlice_of_le Ω' hf₁_Ω']
            exact cappedPre_in_slice_mt (hbₘ_e₁.trans hcb'.2.2.1) hf₁_Ω' hZ₁'_cap_Ω'
          have hδ_W' : IsSliceAt
              ((flipSufSeq p q Yₘ).flatten ++ δ ++ (flipPreSeq p q Z₁).flatten) δ
              (flipSufSeq p q Yₘ).flatten.length
              ((flipSufSeq p q Yₘ).flatten.length + δ.length) := by
            refine ⟨Nat.le_add_right _ _,
              by rw [List.length_append, List.length_append]; exact Nat.le_add_right _ _, ?_⟩
            rw [List.append_assoc]
            have ha := wordSlice_append_left (flipSufSeq p q Yₘ).flatten
              (δ ++ (flipPreSeq p q Z₁).flatten) 0 δ.length
            rwa [Nat.add_zero, wordSlice_append_right δ _ le_rfl, wordSlice_zero_left,
              List.take_length] at ha
          exact hblk'.2 ⟨flipPreSeq p q Z₁, (flipSufSeq p q Yₘ).flatten.length + δ.length,
            ((flipSufSeq p q Yₘ).flatten ++ δ ++ (flipPreSeq p q Z₁).flatten).length,
            α', δ, γ', hZ₁t.flip hc, hblk'.1, hZ₁'_cap_W', Nat.le_add_right _ _, hδ_W', hbr_m'⟩
      rw [wordFlip_getElem_of_outside hk_Ω' hnot1' hnot2',
        wordFlip_getElem_of_outside hk₂ h1 h2]

end AccountedForAndInvolution

section MainTheorem

variable {A : Type*}

/-- Repaired bijection domain `W*(p, q)` for Theorem `thm-main` (`L6203–6214`): words `Ω ∈ W(p, q)`
whose flip `wordFlip p q Ω` also belongs to `W(p, q)`. When `¬ HasDualTripartition p q`, this
coincides with `InWordDomain p q Ω` and holds for all finite words `Ω : List A`. -/
def InBijectionDomain (p q Ω : List A) : Prop :=
  InWordDomain p q Ω ∧ InWordDomain p q (wordFlip p q Ω)

lemma inBijectionDomain_def (p q Ω : List A) :
    InBijectionDomain p q Ω = (InWordDomain p q Ω ∧ InWordDomain p q (wordFlip p q Ω)) := rfl

lemma inBijectionDomain_iff_of_not_hasDualTripartition {p q Ω : List A}
    (hno : ¬ HasDualTripartition p q) :
    InBijectionDomain p q Ω ↔ True := by
  simp [InBijectionDomain, inWordDomain_of_not_hasDualTripartition hno]

/-- Maximality of `InBijectionDomain`: every subset `D ⊆ W(p, q)` closed under `wordFlip p q` is
contained in `InBijectionDomain p q`. -/
theorem inBijectionDomain_maximal {p q : List A} {D : List A → Prop}
    (hsub : ∀ Ω, D Ω → InWordDomain p q Ω)
    (hclosed : ∀ Ω, D Ω → D (wordFlip p q Ω)) :
    ∀ Ω, D Ω → InBijectionDomain p q Ω :=
  fun Ω hΩ ↦ ⟨hsub Ω hΩ, hsub (wordFlip p q Ω) (hclosed Ω hΩ)⟩

/-- Theorem `thm-main` (`L6203–6214`) when `{p, q}` has no dual tripartition: `wordFlip p q` is an
involutive bijection on all finite words `List A`, preserving word length and swapping `p` and `q`
on every word `Ω`. -/
theorem main_theorem_no_dual {p q : List A} (hc : IsCompatible p q)
    (hno : ¬ HasDualTripartition p q) :
    Function.Involutive (wordFlip p q) ∧
    Function.Bijective (wordFlip p q) ∧
    ∀ Ω : List A,
      (wordFlip p q Ω).length = Ω.length ∧
      IsPqSwap p q Ω (wordFlip p q Ω) := by
  have hinv : Function.Involutive (wordFlip p q) := fun Ω ↦
    wordFlip_involutive_of_allowsTightCoflips hc
      (allowsCoflips_of_not_hasDualTripartition hc hno Ω).allowsTightCoflips
      (allowsCoflips_of_not_hasDualTripartition hc hno (wordFlip p q Ω)).allowsTightCoflips
  exact ⟨hinv, hinv.bijective, fun Ω ↦
    ⟨length_wordFlip p q Ω,
      wordFlip_isPqSwap hc (allowsCoflips_of_not_hasDualTripartition hc hno Ω).allowsTightCoflips⟩⟩

/-- Bundled self-inverse permutation `Equiv.Perm (List A)` given by `wordFlip p q` when `{p, q}` is
compatible and has no dual tripartition. -/
noncomputable def wordFlipPermOfNoDual {p q : List A} (hc : IsCompatible p q)
    (hno : ¬ HasDualTripartition p q) : Equiv.Perm (List A) where
  toFun := wordFlip p q
  invFun := wordFlip p q
  left_inv := (main_theorem_no_dual hc hno).1
  right_inv := (main_theorem_no_dual hc hno).1

/-- General Theorem `thm-main` (`L6203–6214`, `L6417–6494`) for arbitrary compatible `{p, q}`:
`wordFlip p q` maps `InBijectionDomain p q` into `InBijectionDomain p q`, satisfies
`wordFlip p q (wordFlip p q Ω) = Ω`, preserves word length, and swaps `p` and `q`. -/
theorem main_theorem {p q Ω : List A} (hc : IsCompatible p q)
    (hdom : InBijectionDomain p q Ω) :
    InBijectionDomain p q (wordFlip p q Ω) ∧
    wordFlip p q (wordFlip p q Ω) = Ω ∧
    (wordFlip p q Ω).length = Ω.length ∧
    IsPqSwap p q Ω (wordFlip p q Ω) := by
  have hco := hdom.1.allowsTightCoflips hc
  have hco' := hdom.2.allowsTightCoflips hc
  have hinv := wordFlip_involutive_of_allowsTightCoflips hc hco hco'
  refine ⟨⟨hdom.2, ?_⟩, hinv, length_wordFlip p q Ω, wordFlip_isPqSwap hc hco⟩
  rw [hinv]; exact hdom.1

/-- Bundled self-inverse equivalence on `{Ω : List A // InBijectionDomain p q Ω}` induced by
`wordFlip p q` for any compatible `{p, q}` (`thm-main`, `L6203–6214`). -/
noncomputable def wordFlipEquiv {p q : List A} (hc : IsCompatible p q) :
    {Ω : List A // InBijectionDomain p q Ω} ≃ {Ω : List A // InBijectionDomain p q Ω} where
  toFun x := ⟨wordFlip p q x.1, (main_theorem hc x.2).1⟩
  invFun x := ⟨wordFlip p q x.1, (main_theorem hc x.2).1⟩
  left_inv x := Subtype.ext (main_theorem hc x.2).2.1
  right_inv x := Subtype.ext (main_theorem hc x.2).2.1

end MainTheorem

section Counterexample

private lemma slicesCoflip_of_common_ambient {A : Type*} {W F₁ F₂ : List A} {b₁ e₁ b₂ e₂ : ℕ}
    (hs₁ : IsSliceAt W F₁ b₁ e₁) (hs₂ : IsSliceAt W F₂ b₂ e₂) :
    SlicesCoflip b₁ e₁ F₁ b₂ e₂ F₂ := by
  rw [slicesCoflip_iff]
  by_cases hlt : max b₁ b₂ < min e₁ e₂
  · have hw₁ := wordSlice_wordSlice (w := W) (a := b₁) (b := e₁)
      (i := max b₁ b₂ - b₁) (j := min e₁ e₂ - b₁) (by omega)
    have hw₂ := wordSlice_wordSlice (w := W) (a := b₂) (b := e₂)
      (i := max b₁ b₂ - b₂) (j := min e₁ e₂ - b₂) (by omega)
    rw [hs₁.2.2, show b₁ + (max b₁ b₂ - b₁) = max b₁ b₂ by omega,
      show b₁ + (min e₁ e₂ - b₁) = min e₁ e₂ by omega] at hw₁
    rw [hs₂.2.2, show b₂ + (max b₁ b₂ - b₂) = max b₁ b₂ by omega,
      show b₂ + (min e₁ e₂ - b₂) = min e₁ e₂ by omega] at hw₂
    exact hw₁.trans hw₂.symm
  · rw [wordSlice_eq_take_drop, wordSlice_eq_take_drop,
      show (min e₁ e₂ - b₁) - (max b₁ b₂ - b₁) = 0 by omega,
      show (min e₁ e₂ - b₂) - (max b₁ b₂ - b₂) = 0 by omega,
      List.take_zero, List.take_zero]

/-- Counterexample to the literal unrestricted statements of `lem-everypqasIsAccountedFor`
(`L6354–6359`) and domain closure `Φ(W(p, q)) ⊆ W(p, q)` in `thm-main` (`L6203–6214`) when `{p, q}`
has a dual tripartition:
for `p = [1, 2, 1, 4, 3, 3, 4, 3, 3, 4, 1, 2, 1]`,
`q = [3, 4, 3, 3, 4, 1, 2, 1, 4, 3, 3, 4, 3]`, and `Ω = q ++ [2, 1, 4, 3] ++ q`,
1. `{p, q}` is compatible and has a dual tripartition;
2. `Ω ∈ W(p, q)` (`InWordDomain p q Ω`);
3. `wordFlip p q Ω = p ++ [4, 3, 3, 4] ++ p`;
4. `S := [p.take 12, q]` is a tight `{p, q}`-prefix sequence whose flip `flipPreSeq p q S` sits
   inside `wordFlip p q Ω` at `[5, 30)`, yet `S` does NOT sit inside `Ω` at `[5, 30)`;
5. `wordFlip p q Ω` fails `AllowsTightCoflips p q` and hence `wordFlip p q Ω ∉ W(p, q)`. -/
theorem everypqas_and_wordDomain_counterexample :
    let p : List ℕ := [1, 2, 1, 4, 3, 3, 4, 3, 3, 4, 1, 2, 1]
    let q : List ℕ := [3, 4, 3, 3, 4, 1, 2, 1, 4, 3, 3, 4, 3]
    let Ω : List ℕ := q ++ [2, 1, 4, 3] ++ q
    let S : List (List ℕ) := [p.take 12, q]
    IsCompatible p q ∧
    HasDualTripartition p q ∧
    InWordDomain p q Ω ∧
    wordFlip p q Ω = p ++ [4, 3, 3, 4] ++ p ∧
    IsTightPreSeq p q S ∧
    IsSliceAt (wordFlip p q Ω) (flipPreSeq p q S).flatten 5 30 ∧
    ¬ IsSliceAt Ω S.flatten 5 30 ∧
    ¬ AllowsTightCoflips p q (wordFlip p q Ω) ∧
    ¬ InWordDomain p q (wordFlip p q Ω) := by
  dsimp only
  set p : List ℕ := [1, 2, 1, 4, 3, 3, 4, 3, 3, 4, 1, 2, 1]
  set q : List ℕ := [3, 4, 3, 3, 4, 1, 2, 1, 4, 3, 3, 4, 3]
  set Ω : List ℕ := q ++ [2, 1, 4, 3] ++ q
  set Wf : List ℕ := p ++ [4, 3, 3, 4] ++ p
  set S : List (List ℕ) := [p.take 12, q]
  have hc : IsCompatible p q := isCompatible_of_range (rfl : p.length = q.length) (by decide)
  have hdual : HasDualTripartition p q := by
    let α : List ℕ := [1]
    let β : List ℕ := [2, 1, 4, 3]
    let γ : List ℕ := [3, 4, 3, 3, 4, 1, 2, 1]
    let γ₀ : List ℕ := [1, 2, 1, 4, 3, 3, 4, 3]
    let β₀ : List ℕ := [3, 4, 1, 2]
    let α₀ : List ℕ := [1]
    have ha_b : IsAnyBorder p q α :=
      Or.inl ⟨⟨[1, 2, 1, 4, 3, 3, 4, 3, 3, 4, 1, 2], rfl⟩,
        ⟨[2, 1, 4, 3, 3, 4, 3, 3, 4, 1, 2, 1], rfl⟩⟩
    have hg_b : IsAnyBorder p q γ :=
      Or.inr (Or.inl ⟨⟨[1, 2, 1, 4, 3], rfl⟩, ⟨[4, 3, 3, 4, 3], rfl⟩⟩)
    have hfa : flp p q α = [3] := by simp only [flp_def, pflp_def, α, p, q]; decide
    have hfg : flp p q γ = γ₀ := by simp only [flp_def, pflp_def, γ, γ₀, p, q]; decide
    have hfg₀ : flp p q γ₀ = γ := by simp only [flp_def, pflp_def, γ, γ₀, p, q]; decide
    have hm : mflp p q α β γ = [4, 3, 3, 4] := by
      simp only [mflp_def, α, β, γ, p, q]; decide
    have hm₀ : mflp p q γ₀ β₀ α₀ = [4, 3, 3, 4] := by
      simp only [mflp_def, γ₀, β₀, α₀, p, q]; decide
    refine ⟨α, β, γ, γ₀, β₀, α₀,
      ⟨Or.inl (by decide), hc.isTwoWayBorder ha_b, hc.isTwoWayBorder hg_b,
        by rw [hfa]; decide, by rw [hfg]; decide, Or.inl (by rw [hm]; decide)⟩,
      Or.inl rfl, Or.inr hfg.symm, Or.inl (by decide),
      by rw [hm, hm₀], Or.inr ⟨⟨[1, 2, 1, 4, 3, 3, 4], by rw [hfa]; decide⟩,
        ⟨[4, 3, 3, 4, 1, 2, 1], by change flp p q α ++ _ = γ; rw [hfa]; decide⟩⟩⟩
  have h_inPair_pos : ∀ i t, InPair p q t → IsSliceAt Ω t i (i + t.length) →
      (i = 0 ∨ i = 17) ∧ t = q := by
    intro i t ht hs
    have htl : t.length = 13 := by rcases ht with h | h <;> rw [h] <;> rfl
    have hi_le : i ≤ 17 := by have := hs.2.1; simp [Ω, q, htl] at this; omega
    have hw : wordSlice Ω i (i + 13) = t := by rw [← htl]; exact hs.2.2
    have hdec : ∀ k ∈ List.range 18,
        (wordSlice Ω k (k + 13) = p ∨ wordSlice Ω k (k + 13) = q) →
        (k = 0 ∨ k = 17) ∧ wordSlice Ω k (k + 13) = q := by decide
    have hres := hdec i (List.mem_range.mpr (by omega)) (hw.symm ▸ ht)
    exact ⟨hres.1, hw.symm.trans hres.2⟩
  have hflp_q_suf : (flipSufSeq p q [q]).flatten = p := by
    rw [flipSufSeq_def]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      sflp_def, pflp_def, p, q]
    decide
  have hflp_q_pre : (flipPreSeq p q [q]).flatten = p := by
    rw [flipPreSeq_def]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      pflp_def, p, q]
    decide
  have hflp_qp1 : (flipSufSeq p q [q, p.drop 1]).flatten = p ++ q.drop 1 := by
    rw [flipSufSeq_def]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      sflp_def, pflp_def, p, q]
    decide
  have h_suf_class : ∀ R bR eR, IsSufSeqAt p q Ω R bR eR →
      (R = [q] ∧ bR = 0 ∧ eR = 13) ∨
      (R = [q, p.drop 1] ∧ bR = 0 ∧ eR = 25) ∨
      (R = [q] ∧ bR = 17 ∧ eR = 30) := by
    rintro R bR eR ⟨hR, hsR⟩
    have hpos_R : 0 < R.length := hR.pos_length
    have hr0_in := hR.head_inPair hpos_R
    have hr0_sl : IsSliceAt Ω R[0] bR (bR + R[0].length) := by
      simpa [affixElemStart_zero, affixElemEnd_eq_add hpos_R] using isSliceAt_affixElem hsR hpos_R
    obtain ⟨hbR_or, hr0_eq⟩ := h_inPair_pos bR R[0] hr0_in hr0_sl
    rcases hbR_or with rfl | rfl
    · by_cases hlen1 : R.length = 1
      · left
        rcases List.length_eq_one_iff.mp hlen1 with ⟨x, hx⟩
        subst hx
        simp only [List.getElem_cons_zero] at hr0_eq
        subst hr0_eq
        exact ⟨rfl, rfl, by simpa [q] using hsR.end_eq⟩
      · right; left
        have hgt1 : 1 < R.length := by omega
        rcases R with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
        · simp at hgt1
        · simp at hgt1
        simp only [List.getElem_cons_zero] at hr0_eq; subst hr0_eq
        have hs1 := isSliceAt_affixElem hsR (k := 1) (by simp)
        rw [affixElemEnd_eq_add (k := 1) (by simp)] at hs1
        have htk1 : (q :: x1 :: xs).take 1 = [q] := rfl
        rw [affixElemStart_def, sufSeqElemStart_def, htk1] at hs1
        have hql : [q].flatten.length = 13 := by decide
        rw [hql, Nat.zero_add] at hs1
        have hx1_lt : x1.length < 13 := hR.get_lt_length (j := 1) le_rfl (by simp)
        have hx1_pos : 1 ≤ x1.length := List.length_pos_of_ne_nil (hR.get_ne_nil (j := 1) (by simp))
        have hext1 := hR.get_suffix_inPair (j := 1) le_rfl (by simp)
        have hg1_eq : (q :: x1 :: xs)[1] = x1 := rfl
        rw [htk1, hflp_q_suf, hg1_eq] at hext1
        rw [hg1_eq] at hs1
        have hdec1 : ∀ m ∈ List.range 13, 1 ≤ m →
            ((p ++ wordSlice Ω 13 (13 + m)).drop m = p ∨
              (p ++ wordSlice Ω 13 (13 + m)).drop m = q) → m = 12 := by decide
        have hm12 : x1.length = 12 := by
          apply hdec1 x1.length (List.mem_range.mpr hx1_lt) hx1_pos
          have hx1_eq_sl : x1 = wordSlice Ω 13 (13 + x1.length) := hs1.2.2.symm
          rw [← hx1_eq_sl]
          rcases hext1 with hp1 | hq1
          · left
            have hd := List.suffix_iff_eq_drop.mp hp1
            rw [List.length_append, show p.length + x1.length - p.length = x1.length by omega] at hd
            exact hd.symm
          · right
            have hd := List.suffix_iff_eq_drop.mp hq1
            rw [List.length_append, show p.length + x1.length - q.length = x1.length by
              have : p.length = 13 := rfl; have : q.length = 13 := rfl; omega] at hd
            exact hd.symm
        have hx1_eq : x1 = p.drop 1 := by
          have := hs1.2.2; rw [hm12] at this; exact this.symm.trans (by decide)
        subst hx1_eq
        rcases xs with _ | ⟨x2, rest⟩
        · have hf := hsR.end_eq
          exact ⟨rfl, rfl, by simpa [p, q] using hf⟩
        · exfalso
          have hs2 := isSliceAt_affixElem hsR (k := 2) (by simp)
          have he2 := affixElemEnd_le hsR 2
          rw [affixElemEnd_eq_add (k := 2) (by simp)] at hs2 he2
          have htk2 : (q :: p.drop 1 :: x2 :: rest).take 2 = [q, p.drop 1] := rfl
          rw [affixElemStart_def, sufSeqElemStart_def, htk2] at hs2 he2
          have hqp1_l : [q, p.drop 1].flatten.length = 25 := by decide
          have hg2_eq : (q :: p.drop 1 :: x2 :: rest)[2] = x2 := rfl
          rw [hqp1_l, Nat.zero_add, hg2_eq] at hs2 he2
          have hx2_pos : 1 ≤ x2.length :=
            List.length_pos_of_ne_nil (hR.get_ne_nil (j := 2) (by simp))
          have hx2_le5 : x2.length ≤ 5 := by
            have := hsR.2.1; simp [Ω, q] at this; omega
          have hext2 := hR.get_suffix_inPair (j := 2) (by decide) (by simp)
          rw [htk2, hflp_qp1, hg2_eq] at hext2
          have hdec2 : ∀ m ∈ List.range 6, 1 ≤ m →
              ((p ++ q.drop 1) ++ wordSlice Ω 25 (25 + m)).drop (12 + m) ≠ p ∧
              ((p ++ q.drop 1) ++ wordSlice Ω 25 (25 + m)).drop (12 + m) ≠ q := by decide
          obtain ⟨hnp2, hnq2⟩ := hdec2 x2.length (List.mem_range.mpr (by omega)) hx2_pos
          have hx2_sl : wordSlice Ω 25 (25 + x2.length) = x2 := hs2.2.2
          rw [hx2_sl] at hnp2 hnq2
          rcases hext2 with hp2 | hq2
          · have hd := List.suffix_iff_eq_drop.mp hp2
            have hsub : ((p ++ q.drop 1) ++ x2).length - p.length = 12 + x2.length := by
              rw [List.length_append]
              have hlq : (p ++ q.drop 1).length = 25 := by decide
              have hlp : p.length = 13 := by decide
              rw [hlq, hlp]; omega
            rw [hsub] at hd; exact hnp2 hd.symm
          · have hd := List.suffix_iff_eq_drop.mp hq2
            have hsub : ((p ++ q.drop 1) ++ x2).length - q.length = 12 + x2.length := by
              rw [List.length_append]
              have hlq : (p ++ q.drop 1).length = 25 := by decide
              have hlq0 : q.length = 13 := by decide
              rw [hlq, hlq0]; omega
            rw [hsub] at hd; exact hnq2 hd.symm
    · right; right
      by_cases hlen1 : R.length = 1
      · rcases List.length_eq_one_iff.mp hlen1 with ⟨x, hx⟩
        subst hx
        simp only [List.getElem_cons_zero] at hr0_eq
        subst hr0_eq
        exact ⟨rfl, rfl, by simpa [q] using hsR.end_eq⟩
      · exfalso
        have hgt1 : 1 < R.length := by omega
        rcases R with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
        · simp at hgt1
        · simp at hgt1
        simp only [List.getElem_cons_zero] at hr0_eq; subst hr0_eq
        have he1 := affixElemEnd_le hsR 1
        rw [affixElemEnd_eq_add (k := 1) (by simp)] at he1
        have htk1 : (q :: x1 :: xs).take 1 = [q] := rfl
        rw [affixElemStart_def, sufSeqElemStart_def, htk1] at he1
        have hql : [q].flatten.length = 13 := by decide
        have hg1_eq : (q :: x1 :: xs)[1] = x1 := rfl
        have hx1_pos : 1 ≤ x1.length := List.length_pos_of_ne_nil (hR.get_ne_nil (j := 1) (by simp))
        have heR_le : eR ≤ 30 := by simpa [Ω, q] using hsR.2.1
        rw [hql, hg1_eq] at he1; omega
  have h_pre_class : ∀ R bR eR, IsPreSeqAt p q Ω R bR eR →
      (R = [q] ∧ bR = 0 ∧ eR = 13) ∨
      (R = [q] ∧ bR = 17 ∧ eR = 30) := by
    rintro R bR eR ⟨hR, hsR⟩
    have hpos_R : 0 < R.length := hR.pos_length
    have hlast_lt : R.length - 1 < R.length := Nat.sub_lt hpos_R Nat.zero_lt_one
    have hrl_in := hR.last_inPair hpos_R
    have hrl_sl := isSliceAt_affixElem hsR hlast_lt
    have hend_eq : affixElemEnd bR R (R.length - 1) = eR := by
      rw [affixElemEnd_def, sufSeqElemEnd_def,
        show R.length - 1 + 1 = R.length by omega, List.take_length]
      exact hsR.end_eq.symm
    have hrl_len : R[R.length - 1].length = 13 := by
      rcases hrl_in with h | h <;> rw [h] <;> rfl
    have hst_add : affixElemStart bR R (R.length - 1) + 13 = eR := by
      rw [← hend_eq, affixElemEnd_eq_add hlast_lt, hrl_len]
    rw [hend_eq] at hrl_sl
    obtain ⟨hst_or, hrl_eq⟩ := h_inPair_pos (affixElemStart bR R (R.length - 1)) R[R.length - 1]
      hrl_in (by rwa [hrl_len, hst_add])
    rcases hst_or with hst0 | hst17
    · left
      have hbR0 : bR = 0 := by have := le_affixElemStart bR R (R.length - 1); omega
      subst hbR0
      have heR13 : eR = 13 := by omega
      subst heR13
      have hlen1 : R.length = 1 := by
        by_contra hne1
        have hk : R.length - 2 < R.length := by omega
        have hk_pos : 1 ≤ R[R.length - 2].length :=
          List.length_pos_of_ne_nil (hR.get_ne_nil hk)
        have hk_end : affixElemEnd 0 R (R.length - 2) = 0 := by
          rw [← affixElemStart_succ, show R.length - 2 + 1 = R.length - 1 by omega, hst0]
        rw [affixElemEnd_eq_add hk] at hk_end; omega
      rcases List.length_eq_one_iff.mp hlen1 with ⟨x, hx⟩
      subst hx
      simp only [List.length_cons, List.length_nil, Nat.sub_self, List.getElem_cons_zero] at hrl_eq
      subst hrl_eq
      exact ⟨rfl, rfl, rfl⟩
    · right
      have heR30 : eR = 30 := by omega
      subst heR30
      by_cases hlen1 : R.length = 1
      · rcases List.length_eq_one_iff.mp hlen1 with ⟨x, hx⟩
        have h0 : R.length - 1 = 0 := by omega
        rw [h0, affixElemStart_zero] at hst17
        subst hx
        simp only [List.length_cons, List.length_nil, Nat.sub_self, List.getElem_cons_zero]
          at hrl_eq
        subst hrl_eq
        exact ⟨rfl, hst17, rfl⟩
      · exfalso
        let k := R.length - 2
        have hk1 : k + 1 < R.length := by omega
        have hk_end : affixElemEnd bR R k = 17 := by
          rw [← affixElemStart_succ, show k + 1 = R.length - 1 by omega, hst17]
        have hk_sl := isSliceAt_affixElem hsR (by omega : k < R.length)
        have hlen_k : R[k].length < 13 := hR.get_lt_length hk1
        have hpos_k : 1 ≤ R[k].length := List.length_pos_of_ne_nil (hR.get_ne_nil (by omega))
        have hst_k : affixElemStart bR R k = 17 - R[k].length := by
          have := affixElemEnd_eq_add (b := bR) (S := R) (k := k) (by omega)
          have := hk_sl.1; omega
        rw [hst_k, hk_end] at hk_sl
        have hdr_eq : R.drop (k + 1) = [q] := by
          rw [show k + 1 = R.length - 1 by omega, List.drop_eq_getElem_cons hlast_lt,
            List.drop_of_length_le (by omega), hrl_eq]
        have hext := hR.get_prefix_inPair hk1
        rw [hdr_eq, hflp_q_pre] at hext
        have hdec_pre : ∀ m ∈ List.range 13, 1 ≤ m →
            (wordSlice Ω (17 - m) 17 ++ p).take 13 ≠ p ∧
            (wordSlice Ω (17 - m) 17 ++ p).take 13 ≠ q := by decide
        obtain ⟨hnp, hnq⟩ := hdec_pre R[k].length (List.mem_range.mpr hlen_k) hpos_k
        have hk_sl_eq : wordSlice Ω (17 - R[k].length) 17 = R[k] := hk_sl.2.2
        rw [← hk_sl_eq] at hext
        rcases hext with hp1 | hq1
        · exact hnp (List.prefix_iff_eq_take.mp hp1).symm
        · exact hnq (List.prefix_iff_eq_take.mp hq1).symm
  have hsl_Wf_affix : ∀ isPre R bR eR, IsAffixSeqAt p q Ω isPre R bR eR →
      IsSliceAt Wf (flipAffixSeq p q isPre R).flatten bR eR := by
    intro isPre R bR eR hR
    cases isPre
    · rcases h_suf_class R bR eR ⟨(isAffixSeq_false _ _ _).mp hR.1, hR.2⟩ with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [flipAffixSeq_false, hflp_q_suf]; exact ⟨by decide, by decide, by decide⟩
      · rw [flipAffixSeq_false, hflp_qp1]; exact ⟨by decide, by decide, by decide⟩
      · rw [flipAffixSeq_false, hflp_q_suf]; exact ⟨by decide, by decide, by decide⟩
    · rcases h_pre_class R bR eR ⟨(isAffixSeq_true _ _ _).mp hR.1, hR.2⟩ with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [flipAffixSeq_true, hflp_q_pre]; exact ⟨by decide, by decide, by decide⟩
      · rw [flipAffixSeq_true, hflp_q_pre]; exact ⟨by decide, by decide, by decide⟩
  have hco_Ω : AllowsCoflips p q Ω := fun ip₁ S₁ b₁ e₁ ip₂ S₂ b₂ e₂ h₁ h₂ ↦
    slicesCoflip_of_common_ambient (hsl_Wf_affix ip₁ S₁ b₁ e₁ h₁) (hsl_Wf_affix ip₂ S₂ b₂ e₂ h₂)
  have hdom_Ω : InWordDomain p q Ω := inWordDomain_of_allowsCoflips hco_Ω
  have hqp1_suf : IsSufSeq p q [q, p.drop 1] := by
    refine (isSufSeq_singleton (p := p) (q := q) rfl (Or.inr rfl) (by decide)).snoc
      (show p.drop 1 ≠ [] by decide) (by decide) (Or.inl ⟨[1], by decide⟩) ?_
    rw [hflp_q_suf]; exact Or.inl ⟨[1, 2, 1, 4, 3, 3, 4, 3, 3, 4, 1, 2], by decide⟩
  have hqp1_tight : IsTightSufSeq p q [q, p.drop 1] := by
    refine ⟨hqp1_suf, fun j hj hj0 i t ht hs ho ↦ ?_⟩
    have hj1 : j = 1 := by simp at hj; omega
    subst hj1
    have htk : ([q, p.drop 1] : List (List ℕ)).take 1 = [q] := rfl
    have hgt : ([q, p.drop 1] : List (List ℕ))[1] = p.drop 1 := rfl
    rw [htk, hflp_q_suf, hgt] at hs ho
    have htl : t.length = 13 := by rcases ht with h | h <;> rw [h] <;> rfl
    have hi_lt : i < 13 := by simpa [p] using ho.1
    have hdec : ∀ k ∈ List.range 13,
        13 < k + 13 → k + 13 < 25 →
        wordSlice (p ++ p.drop 1) k (k + 13) ≠ p ∧
        wordSlice (p ++ p.drop 1) k (k + 13) ≠ q := by decide
    have ho2 : 13 < i + 13 := by
      have := ho.2.1; have hlp : p.length = 13 := by decide
      rw [hlp, htl] at this; exact this
    have ho3 : i + 13 < 25 := by
      have := ho.2.2; rw [List.length_append] at this
      have hlp : p.length = 13 := by decide
      have hlpd : (p.drop 1).length = 12 := by decide
      rw [hlp, hlpd, htl] at this; omega
    obtain ⟨hnp, hnq⟩ := hdec i (List.mem_range.mpr hi_lt) ho2 ho3
    have hw : wordSlice (p ++ p.drop 1) i (i + 13) = t := by rw [← htl]; exact hs.2.2
    rcases ht with rfl | rfl <;> [exact hnp hw; exact hnq hw]
  have hqp1_at : IsTightAffixSeqAt p q Ω false [q, p.drop 1] 0 25 :=
    ⟨(isTightAffixSeq_false _ _ _).mpr hqp1_tight, by decide, by decide, by decide⟩
  have hq17_at : IsTightAffixSeqAt p q Ω false [q] 17 30 :=
    ⟨(isTightAffixSeq_false _ _ _).mpr
      (isTightSufSeq_singleton (rfl : p.length = q.length) (Or.inr rfl) (by decide)),
      by decide, by decide, by decide⟩
  have hWf_eq : wordFlip p q Ω = Wf := by
    have hs_0_25 := wordFlip_slice_of_tightAffixSeqAt hco_Ω.allowsTightCoflips hqp1_at
    have hs_17_30 := wordFlip_slice_of_tightAffixSeqAt hco_Ω.allowsTightCoflips hq17_at
    rw [flipAffixSeq_false, hflp_qp1] at hs_0_25
    rw [flipAffixSeq_false, hflp_q_suf] at hs_17_30
    have hlen_wf : (wordFlip p q Ω).length = 30 := by
      rw [length_wordFlip]; decide
    refine List.ext_getElem (by rw [hlen_wf]; decide) fun k hk₁ hk₂ ↦ ?_
    rw [hlen_wf] at hk₁
    by_cases hk25 : k < 25
    · have hg1 : (wordFlip p q Ω)[k]'(by omega) =
          (wordSlice (wordFlip p q Ω) 0 25)[k]'(by
            rw [length_wordSlice_of_le _ hs_0_25.2.1]; omega) := by
        simp [wordSlice_def]
      have hg2 : Wf[k]'hk₂ = (p ++ q.drop 1)[k]'(by simp [p, q]; omega) := by
        have hw : wordSlice Wf 0 25 = p ++ q.drop 1 := by decide
        conv_lhs => rw [show Wf[k]'hk₂ = (wordSlice Wf 0 25)[k]'(by
          rw [length_wordSlice_of_le Wf (by decide)]; omega) by simp [wordSlice_def]]
        simp [hw]
      rw [hg1, hg2]; simp [hs_0_25.2.2]
    · have hg1 : (wordFlip p q Ω)[k]'(by omega) =
          (wordSlice (wordFlip p q Ω) 17 30)[k - 17]'(by
            rw [length_wordSlice_of_le _ hs_17_30.2.1]; omega) := by
        simp [wordSlice_def, show 17 + (k - 17) = k by omega]
      have hg2 : Wf[k]'hk₂ = p[k - 17]'(by simp [p]; omega) := by
        have hw : wordSlice Wf 17 30 = p := by decide
        conv_lhs => rw [show Wf[k]'hk₂ = (wordSlice Wf 17 30)[k - 17]'(by
          rw [length_wordSlice_of_le Wf (by decide)]; omega) by
          simp [wordSlice_def, show 17 + (k - 17) = k by omega]]
        simp [hw]
      rw [hg1, hg2]; simp [hs_17_30.2.2]
  have hS_pre : IsPreSeq p q S := by
    dsimp only [S]
    refine (isPreSeq_singleton (p := p) (q := q) rfl (Or.inr rfl) (by decide)).snoc_left
      (show p.take 12 ≠ [] by decide) (by decide) (Or.inl ⟨[1], by decide⟩) ?_
    rw [hflp_q_pre]; exact Or.inl ⟨[2, 1, 4, 3, 3, 4, 3, 3, 4, 1, 2, 1], by decide⟩
  have hSt : IsTightPreSeq p q S := by
    refine ⟨hS_pre, fun j hj i t ht hs ho ↦ ?_⟩
    have hj0 : j = 0 := by simp [S] at hj; omega
    subst hj0
    have hdr : S.drop 1 = [q] := rfl
    have hgt : S[0] = p.take 12 := rfl
    rw [hdr, hflp_q_pre] at hs
    rw [hgt] at hs ho
    have htl : t.length = 13 := by rcases ht with h | h <;> rw [h] <;> rfl
    have hi_lt : i < 12 := by
      have := ho.2.1; simp [p] at this; omega
    have hdec : ∀ k ∈ List.range 12, 0 < k → k < 12 → 12 < k + 13 →
        wordSlice (p.take 12 ++ p) k (k + 13) ≠ p ∧
        wordSlice (p.take 12 ++ p) k (k + 13) ≠ q := by decide
    obtain ⟨hnp, hnq⟩ := hdec i (List.mem_range.mpr hi_lt) ho.1 hi_lt
      (by
        have := ho.2.2; have hpt : (p.take 12).length = 12 := by decide
        rw [hpt, htl] at this; exact this)
    have hw : wordSlice (p.take 12 ++ p) i (i + 13) = t := by rw [← htl]; exact hs.2.2
    rcases ht with rfl | rfl <;> [exact hnp hw; exact hnq hw]
  have hflp_S : (flipPreSeq p q S).flatten = q.take 12 ++ p := by
    dsimp only [S]
    rw [flipPreSeq_def]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      pflp_def, p, q]
    decide
  have hS'_in_Wf : IsSliceAt (wordFlip p q Ω) (flipPreSeq p q S).flatten 5 30 := by
    rw [hWf_eq, hflp_S]; exact ⟨by decide, by decide, by decide⟩
  have hS_not_in_Ω : ¬ IsSliceAt Ω S.flatten 5 30 := by
    intro hs
    have hdec : wordSlice Ω 5 30 ≠ S.flatten := by decide
    exact hdec hs.2.2
  have hnot_co_Wf : ¬ AllowsTightCoflips p q (wordFlip p q Ω) := by
    rw [hWf_eq]
    intro hco_w
    let T₁ := flipSufSeq p q [q, p.drop 1]
    have hT₁_tight : IsTightAffixSeqAt p q Wf false T₁ 0 25 :=
      ⟨(isTightAffixSeq_false _ _ _).mpr (hqp1_tight.flip hc), by
        dsimp only [T₁]; rw [hflp_qp1]; exact ⟨by decide, by decide, by decide⟩⟩
    have hS'_tight : IsTightAffixSeqAt p q Wf true (flipPreSeq p q S) 5 30 :=
      ⟨(isTightAffixSeq_true _ _ _).mpr (hSt.flip hc), by
        rw [hflp_S]; exact ⟨by decide, by decide, by decide⟩⟩
    have hcf := hco_w false T₁ 0 25 true (flipPreSeq p q S) 5 30 hT₁_tight hS'_tight
    rw [affixSeqsCoflip_def, flipAffixSeq_false, flipAffixSeq_true,
      hqp1_suf.flipSufSeq_flipSufSeq, hS_pre.flipPreSeq_flipPreSeq, slicesCoflip_iff] at hcf
    have hneq : wordSlice ([q, p.drop 1] : List (List ℕ)).flatten (max 0 5 - 0) (min 25 30 - 0) ≠
        wordSlice S.flatten (max 0 5 - 5) (min 25 30 - 5) := by decide
    exact hneq hcf
  have hnot_dom_Wf : ¬ InWordDomain p q (wordFlip p q Ω) :=
    fun hdom ↦ hnot_co_Wf (hdom hdual).allowsTightCoflips
  exact ⟨hc, hdual, hdom_Ω, hWf_eq, hSt, hS'_in_Wf, hS_not_in_Ω, hnot_co_Wf, hnot_dom_Wf⟩

end Counterexample

end Papers.arxiv_2610_31967
