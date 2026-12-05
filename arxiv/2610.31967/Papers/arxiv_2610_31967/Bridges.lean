module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Naimi, "Swapping Compatible Words",
   arXiv:2610.31967, https://arxiv.org/abs/2610.31967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_31967.BetaFlipSteps
public import Papers.arxiv_2610_31967.SufSeqCoflip
import Mathlib.Data.List.Infix

/-!
# The `β`-Flip Lemma, Dual Bridges, Tunnels, and Coflipping

This module completes Sections 5 and 6 of Ramin Naimi, *Swapping compatible words*
(`arXiv:2610.31967`):

- Step 4 and the full `β`-Flip Lemma (`beta_flip_lemma`, `beta_flip_lemma_borders`,
  `lem-betaflip`, lines 3390–4519).
- The Dual Bridge Lemma (`IsDualBridgeWith.exists_slice`, `dual_bridge_of_slice`,
  `dual_bridge_iff`, `IsDualBridgeWith.eq_of_slice`, `lem-dualbridge`, lines 4527–4599), plus the
  empty-`β` counterexample `dualBridge_counterexample_nil_beta`.
- The Coflip-or-Tunnel Lemma (`coflip_or_tunnel`, `lem-coflipORtunnel`, lines 4942–5141).
- Global coflipping when `{p, q}` has no dual tripartition
  (`allowsCoflips_of_not_hasDualTripartition`, `lem-coflipIfNoTripartition`, lines 5209–5227).

## Main declarations

- `Papers.arxiv_2610_31967.beta_flip_lemma`: `lem-betaflip` (`L3390–4519`).
- `Papers.arxiv_2610_31967.dual_bridge_iff`: `lem-dualbridge` (`L4527–4599`, for `β ≠ []`).
- `Papers.arxiv_2610_31967.dualBridge_counterexample_nil_beta`: counterexample when `β = []`.
- `Papers.arxiv_2610_31967.coflip_or_tunnel`: `lem-coflipORtunnel` (`L4942–5141`).
- `Papers.arxiv_2610_31967.allowsCoflips_of_not_hasDualTripartition`:
  `lem-coflipIfNoTripartition` (`L5209–5227`).

## Formalization Notes

- **`lem-dualbridge` (`WS-arxiv-2026-10-22.tex`, lines 4527–4538) when `β = []`**:
  `IsTripartition` (`L1147`) and `IsBridge` (`L1184`) permit `β = []`, whereas the proof of
  `lem-dualbridge` invokes `lem-betaflip` (`L3398`), which requires `β ≠ mflp β` (forcing `β ≠ []`).
  When `β = []`, the forward implication fails (`dualBridge_counterexample_nil_beta`): for
  `p = [0, 1, 0]`, `q = [1, 0, 1]`, `Y = [[1, 0, 1], [1]]`, `Z = [[0, 1, 0]]`, `([0], [], [1, 0])`
  is a bridge from `Y` to `Z` and `t = [0, 1, 0]` inside `Y'_C ++ mflp [] ++ Z'_C` intersects both
  `Y'_C` and `Z'_C`, yet `([0], [], [1, 0])` is not a dual bridge from `Y` to `Z`. Requiring
  `β ≠ []` restores the forward implication and intersection uniqueness (and all downstream callers
  have `β ≠ []`).
-/

@[expose] public section

namespace Papers.arxiv_2610_31967

section BetaFlipLemma

variable {A : Type*}

private lemma isPrefix_of_le {a b c : List A}
    (ha : a <+: c) (hb : b <+: c) (hlen : a.length ≤ b.length) : a <+: b := by
  rw [List.prefix_iff_eq_take] at ha hb ⊢
  have htk := congrArg (List.take a.length) hb
  rw [List.take_take, Nat.min_eq_left hlen] at htk; exact ha.trans htk.symm

private lemma isSuffix_of_le {a b c : List A}
    (ha : a <:+ c) (hb : b <:+ c) (hlen : a.length ≤ b.length) : a <:+ b := by
  rw [← List.reverse_prefix] at ha hb ⊢; exact isPrefix_of_le ha hb (by simpa using hlen)

private lemma eq_of_isPrefix_len {a b c : List A}
    (ha : a <+: c) (hb : b <+: c) (hlen : a.length = b.length) : a = b := by
  rw [List.prefix_iff_eq_take.mp ha, List.prefix_iff_eq_take.mp hb, hlen]

private lemma eq_of_isSuffix_len {a b c : List A}
    (ha : a <:+ c) (hb : b <:+ c) (hlen : a.length = b.length) : a = b := by
  rw [List.suffix_iff_eq_drop.mp ha, List.suffix_iff_eq_drop.mp hb, hlen]

private lemma pickPair_flip_nil_mid {p q a b : List A} (hpq : p.length = q.length) {tag : Bool}
    (h : a ++ b = pickPair p q tag) :
    pflp p q a ++ sflp p q b = pickPair p q (!tag) := by
  have h1 := pickPair_eq_pflp_mflp_sflp hpq (α := a) (β := []) (γ := b) (by simpa using h)
  rw [mflp_nil_mid, List.append_nil] at h1; exact h1.symm

private lemma flp_inPair {p q t : List A} (hpq : p.length = q.length) (ht : InPair p q t) :
    InPair p q (flp p q t) ∧ flp p q (flp p q t) = t := by
  obtain ⟨bt, rfl⟩ := inPair_iff_exists_pickPair.mp ht
  have hft : flp p q (pickPair p q bt) = pickPair p q (!bt) := by
    rw [flp_def, pflp_of_isPrefix_pickPair List.prefix_rfl, length_pickPair hpq,
      ← length_pickPair hpq (!bt), List.take_length]
  have hft2 : flp p q (pickPair p q (!bt)) = pickPair p q bt := by
    rw [flp_def, pflp_of_isPrefix_pickPair List.prefix_rfl, Bool.not_not, length_pickPair hpq,
      ← length_pickPair hpq bt, List.take_length]
  exact ⟨hft ▸ inPair_pickPair p q (!bt), by rw [hft, hft2]⟩

/-- Bounded-length criterion for `IsCompatible p q`, enabling direct verification on concrete words
via `decide`. -/
lemma isCompatible_of_range {p q : List A} (hpq : p.length = q.length)
    (h : ∀ k ∈ List.range (p.length + 1),
      (p.take k = p.drop (p.length - k) ↔ q.take k = q.drop (q.length - k)) ∧
      (q.take k = p.drop (p.length - k) ↔ p.take k = q.drop (q.length - k))) :
    IsCompatible p q := by
  have hbord : ∀ (r s : List A) (k : ℕ), r.length = p.length → s.length = p.length →
      ((∃ b, IsBorder r s b ∧ b.length = k) ↔ k ≤ p.length ∧ s.take k = r.drop (r.length - k)) := by
    intro r s k hr hs; constructor
    · rintro ⟨b, ⟨hbs, hbp⟩, rfl⟩
      have hle : b.length ≤ p.length := hr ▸ hbs.length_le
      exact ⟨hle, (List.prefix_iff_eq_take.mp hbp).symm.trans (List.suffix_iff_eq_drop.mp hbs)⟩
    · rintro ⟨hle, heq⟩
      refine ⟨s.take k, ⟨?_, List.take_prefix k s⟩, List.length_take_of_le (hs ▸ hle)⟩
      rw [heq]; exact List.drop_suffix _ _
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [hbord p p k rfl rfl, hbord q q k hpq.symm hpq.symm]
    by_cases hk : k ≤ p.length
    · have hmem : k ∈ List.range (p.length + 1) := List.mem_range.mpr (by omega)
      exact and_congr_right fun _ ↦ (h k hmem).1
    · simp [hk]
  · rw [hbord p q k rfl hpq.symm, hbord q p k hpq.symm rfl]
    by_cases hk : k ≤ p.length
    · have hmem : k ∈ List.range (p.length + 1) := List.mem_range.mpr (by omega)
      exact and_congr_right fun _ ↦ (h k hmem).2
    · simp [hk]

/-- The `β`-Flip Lemma (`lem-betaflip`, lines 3390–4519): under compatibility of `{p, q}`,
a `{p, q}`-tripartition `(α, β, γ)` with `β ≠ []`, and slices `α ++ mflp β ++ γ` at `b₁`,
`t₂ = α₂ ++ β₂ ++ γ₂ ∈ {p, q}` at `b₂`, and `t₃ = α₃ ++ β₃ ++ γ₃ ∈ {p, q}` at
`b₁ + |α| + |β|` with `b₁ ≤ b₂ < b₁ + |α|`, we have `|γ| < |α|` and `(α, β, γ)` is a dual
`{p, q}`-tripartition whose counterpart `(γ₀, β₀, α₀)` satisfies `γ₀ ++ β₀ ++ α₀ = flp p q t₂`,
`flp p q γ₀ = α₁ ∩ α₂`, and `flp p q α₀ = t₂ ∩ t₃`. -/
theorem beta_flip_lemma {p q α β γ α₂ β₂ γ₂ α₃ β₃ γ₃ Ω : List A} {b₁ b₂ : ℕ}
    (hc : IsCompatible p q) (htri : IsTripartition p q α β γ) (hbn : β ≠ [])
    (ht₂_mem : InPair p q (α₂ ++ β₂ ++ γ₂)) (ha₂_len : α₂.length = α.length)
    (hb₂_len : β₂.length = β.length) (hg₂_len : γ₂.length = γ.length)
    (ht₃_mem : InPair p q (α₃ ++ β₃ ++ γ₃)) (ha₃_len : α₃.length = α.length)
    (hb₃_len : β₃.length = β.length) (hg₃_len : γ₃.length = γ.length)
    (hs₁ : IsSliceAt Ω (α ++ mflp p q α β γ ++ γ) b₁ (b₁ + p.length))
    (hs₂ : IsSliceAt Ω (α₂ ++ β₂ ++ γ₂) b₂ (b₂ + p.length))
    (hs₃ : IsSliceAt Ω (α₃ ++ β₃ ++ γ₃)
      (b₁ + α.length + β.length) (b₁ + α.length + β.length + p.length))
    (hb₁₂ : b₁ ≤ b₂ ∧ b₂ < b₁ + α.length) :
    γ.length < α.length ∧ ∃ γ₀ β₀ α₀ : List A,
      IsDualTripartitionWith p q α β γ γ₀ β₀ α₀ ∧ γ₀ ++ β₀ ++ α₀ = flp p q (α₂ ++ β₂ ++ γ₂) ∧
      flp p q γ₀ = spanInter Ω b₁ (b₁ + α.length) b₂ (b₂ + α₂.length) ∧
      flp p q α₀ = spanInter Ω b₂ (b₂ + p.length)
        (b₁ + α.length + β.length) (b₁ + α.length + β.length + p.length) := by
  have hpq : p.length = q.length := hc.length_eq
  have habg_len : α.length + β.length + γ.length = p.length := by
    have := htri.1.length_eq hpq; simp only [List.length_append] at this; exact this
  have hm_len : (mflp p q α β γ).length = β.length := length_mflp hpq
  obtain ⟨hg_eq_lα, hg_lt_a⟩ := betaFlip_length_gamma_eq hc htri hbn
    ht₂_mem ha₂_len hb₂_len hg₂_len ht₃_mem ha₃_len hb₃_len hg₃_len hs₁ hs₂ hs₃ hb₁₂
  obtain ⟨hb_lt, _, _, hw_sub, _, _, hlα_add, ha_eq, ha₂_eq, _, _, _⟩ :=
    betaFlip_shift_bounds hc htri hbn ht₂_mem ha₂_len hb₂_len hg₂_len hs₁ hs₂ hb₁₂
  set t₂ := α₂ ++ β₂ ++ γ₂
  have ht₂_len : t₂.length = p.length := ht₂_mem.length_eq hpq
  have hft₂_len : (flp p q t₂).length = p.length := by rw [length_flp hpq, ht₂_len]
  have hb_shift : b₂ - b₁ = α.length - γ.length := by omega
  let γ₀ := (flp p q t₂).take γ.length
  let β₀ := wordSlice (flp p q t₂) γ.length (γ.length + β.length)
  let α₀ := (flp p q t₂).drop ((flp p q t₂).length - α.length)
  have hcba_eq : γ₀ ++ β₀ ++ α₀ = flp p q t₂ := by
    dsimp only [γ₀, β₀, α₀]
    rw [show (flp p q t₂).length - α.length = γ.length + β.length by omega]
    exact take_append_wordSlice_append_drop (flp p q t₂) (Nat.le_add_right _ _)
  have hcba_in : InPair p q (γ₀ ++ β₀ ++ α₀) := hcba_eq ▸ (flp_inPair hpq ht₂_mem).1
  obtain ⟨sg₂, hgpre₂_s, hfgpre₂_s, _⟩ := htri.2.2.1.take_inPair hpq ht₂_mem
  have hg₀_in : γ₀ = γ ∨ γ₀ = flp p q γ := by
    dsimp only [γ₀]; rw [hfgpre₂_s]; cases sg₂ <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hfg₀_eq : flp p q γ₀ = t₂.take γ.length := by
    dsimp only [γ₀]; rw [hfgpre₂_s, hgpre₂_s]
    cases sg₂ <;> simp [htri.2.2.1.flp_flp hpq]
  obtain ⟨su₂, hasuf₂_s, hfasuf₂_s, _⟩ := htri.2.1.drop_inPair hpq ht₂_mem
  have ha₀_in : α₀ = α ∨ α₀ = flp p q α := by
    dsimp only [α₀]; rw [hfasuf₂_s]; cases su₂ <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hfa₀_eq : flp p q α₀ = t₂.drop (t₂.length - α.length) := by
    dsimp only [α₀]; rw [hfasuf₂_s, hasuf₂_s]
    cases su₂ <;> simp [htri.2.1.flp_flp hpq]
  have ht₂_take : t₂.take γ.length = wordSlice Ω b₂ (b₁ + α.length) := by
    dsimp only [t₂]
    rw [List.append_assoc, List.take_append_of_le_length (by rw [ha₂_len]; exact hg_lt_a.le),
      ha₂_eq, hg_eq_lα, List.take_left]
  have hfg₀_suf_a : flp p q γ₀ <:+ α := by
    rw [hfg₀_eq, ht₂_take]; exact ⟨_, ha_eq.symm⟩
  have hspan_g₀ : flp p q γ₀ = spanInter Ω b₁ (b₁ + α.length) b₂ (b₂ + α₂.length) := by
    rw [hfg₀_eq, ht₂_take, spanInter_def, Nat.max_eq_right hb₁₂.1,
      Nat.min_eq_left (by omega)]
  have ht₂_drop : t₂.drop (t₂.length - α.length) =
      wordSlice Ω (b₁ + α.length + β.length) (b₂ + p.length) := by
    have hs := wordSlice_of_isSliceAt hs₂ (i := p.length - α.length) (j := p.length)
      (by rw [ht₂_len])
    rw [← ht₂_len, wordSlice_length_right] at hs
    rw [ht₂_len, show b₂ + (p.length - α.length) = b₁ + α.length + β.length by omega] at hs
    rw [ht₂_len]; exact hs.symm
  have hspan_a₀ : flp p q α₀ = spanInter Ω b₂ (b₂ + p.length)
      (b₁ + α.length + β.length) (b₁ + α.length + β.length + p.length) := by
    rw [hfa₀_eq, ht₂_drop, spanInter_def, Nat.max_eq_right (by omega),
      Nat.min_eq_left (by omega)]
  obtain ⟨_, hs₁_mb, hs₁_g⟩ := slice_parts_of_isSliceAt hs₁ rfl hm_len rfl habg_len
  have hg_pre_fa₀ : γ <+: flp p q α₀ := by
    rw [hfa₀_eq, ht₂_drop, ← hs₁_g]
    have hsp := wordSlice_append_split Ω (i := b₁ + α.length + β.length) (k := b₁ + p.length)
      (j := b₂ + p.length) (by omega) (by omega)
    exact ⟨_, hsp⟩
  have ha₀_two : IsTwoWayBorder p q α₀ := by
    rcases ha₀_in with h_eq | h_eq <;> rw [h_eq] <;>
      [exact htri.2.1; exact htri.2.1.flp_isTwoWayBorder hpq]
  have hfg_pre_a₀ : flp p q γ <+: α₀ := by
    have hfa₀_two := ha₀_two.flp_isTwoWayBorder hpq
    obtain ⟨ba, hba⟩ : ∃ b : Bool, flp p q α₀ <+: pickPair p q b := by
      rcases (isAnyBorder_iff_suffix_and_prefix.mp hfa₀_two.1).2 with h | h <;>
        [exact ⟨false, h⟩; exact ⟨true, h⟩]
    have h1 := flp_isPrefix_pickPair (hg_pre_fa₀.trans hba)
    have h2 := flp_isPrefix_pickPair hba
    rw [ha₀_two.flp_flp hpq] at h2
    exact isPrefix_of_le h1 h2
      (by rw [length_flp hpq, show α₀.length = α.length by rcases ha₀_in with h_eq | h_eq <;>
          simp [h_eq, length_flp hpq]]; exact hg_lt_a.le)
  have hmflp_eq : mflp p q γ₀ β₀ α₀ = mflp p q α β γ := by
    obtain ⟨bt₂, hbt₂⟩ := inPair_iff_exists_pickPair.mp hcba_in
    have hfl := pickPair_eq_pflp_mflp_sflp hpq hbt₂
    have hft_cba : flp p q (γ₀ ++ β₀ ++ α₀) = t₂ := by
      rw [hcba_eq, (flp_inPair hpq ht₂_mem).2]
    have hft_pick : flp p q (pickPair p q bt₂) = pickPair p q (!bt₂) := by
      rw [flp_def, pflp_of_isPrefix_pickPair List.prefix_rfl, length_pickPair hpq,
        ← length_pickPair hpq (!bt₂), List.take_length]
    rw [hbt₂, hft_pick] at hft_cba
    rw [hft_cba, ← flp_def, ← ha₀_two.flp_eq_sflp] at hfl
    have hg₀_len : (flp p q γ₀).length = γ.length := by rw [hfg₀_eq]; simp [ht₂_len]; omega
    have hm₀_len : (mflp p q γ₀ β₀ α₀).length = β.length := by
      rw [length_mflp hpq]; dsimp only [β₀]
      rw [length_wordSlice_of_le _ (by omega)]; omega
    have hw1 : wordSlice t₂ γ.length (γ.length + β.length) = mflp p q γ₀ β₀ α₀ := by
      conv_lhs => rw [hfl, List.append_assoc]
      have h1 := wordSlice_append_left (flp p q γ₀) (mflp p q γ₀ β₀ α₀ ++ flp p q α₀) 0 β.length
      have h1' : wordSlice (mflp p q γ₀ β₀ α₀ ++ flp p q α₀) 0 β.length = mflp p q γ₀ β₀ α₀ := by
        rw [wordSlice_append_right _ _ (by rw [hm₀_len]), wordSlice_zero_left, ← hm₀_len,
          List.take_length]
      rw [hg₀_len, Nat.add_zero, h1'] at h1
      exact h1
    have hw2 := wordSlice_of_isSliceAt hs₂ (i := γ.length) (j := γ.length + β.length)
      (by rw [ht₂_len]; omega)
    rw [hw1, show b₂ + γ.length = b₁ + α.length by omega,
      show b₂ + (γ.length + β.length) = b₁ + α.length + β.length by omega, hs₁_mb] at hw2
    exact hw2.symm
  exact ⟨hg_lt_a, γ₀, β₀, α₀,
    ⟨htri, ha₀_in, hg₀_in, hcba_in, hmflp_eq, Or.inl ⟨hfg₀_suf_a, hfg_pre_a₀⟩⟩,
    hcba_eq, hspan_g₀, hspan_a₀⟩

/-- Literal-hypothesis form of `lem-betaflip` (`L3390–3426`) taking `IsAnyBorder` and
`β ≠ mflp p q α β γ` directly. -/
theorem beta_flip_lemma_borders {p q α β γ α₂ β₂ γ₂ α₃ β₃ γ₃ Ω : List A} {b₁ b₂ : ℕ}
    (hc : IsCompatible p q) (habg : InPair p q (α ++ β ++ γ))
    (ha_b : IsAnyBorder p q α) (hg_b : IsAnyBorder p q γ)
    (ha_ne : α ≠ flp p q α) (hb_ne : β ≠ mflp p q α β γ) (hg_ne : γ ≠ flp p q γ)
    (ht₂_mem : InPair p q (α₂ ++ β₂ ++ γ₂)) (ha₂_len : α₂.length = α.length)
    (hb₂_len : β₂.length = β.length) (hg₂_len : γ₂.length = γ.length)
    (ht₃_mem : InPair p q (α₃ ++ β₃ ++ γ₃)) (ha₃_len : α₃.length = α.length)
    (hb₃_len : β₃.length = β.length) (hg₃_len : γ₃.length = γ.length)
    (hs₁ : IsSliceAt Ω (α ++ mflp p q α β γ ++ γ) b₁ (b₁ + p.length))
    (hs₂ : IsSliceAt Ω (α₂ ++ β₂ ++ γ₂) b₂ (b₂ + p.length))
    (hs₃ : IsSliceAt Ω (α₃ ++ β₃ ++ γ₃)
      (b₁ + α.length + β.length) (b₁ + α.length + β.length + p.length))
    (hb₁₂ : b₁ ≤ b₂ ∧ b₂ < b₁ + α.length) :
    γ.length < α.length ∧ ∃ γ₀ β₀ α₀ : List A,
      IsDualTripartitionWith p q α β γ γ₀ β₀ α₀ ∧ γ₀ ++ β₀ ++ α₀ = flp p q (α₂ ++ β₂ ++ γ₂) ∧
      flp p q γ₀ = spanInter Ω b₁ (b₁ + α.length) b₂ (b₂ + α₂.length) ∧
      flp p q α₀ = spanInter Ω b₂ (b₂ + p.length)
        (b₁ + α.length + β.length) (b₁ + α.length + β.length + p.length) := by
  have hbn : β ≠ [] := by intro rfl; exact hb_ne (mflp_nil_mid p q α γ).symm
  exact beta_flip_lemma hc
    ⟨habg, hc.isTwoWayBorder ha_b, hc.isTwoWayBorder hg_b, ha_ne, hg_ne, Or.inl hb_ne⟩
    hbn ht₂_mem ha₂_len hb₂_len hg₂_len ht₃_mem ha₃_len hb₃_len hg₃_len hs₁ hs₂ hs₃ hb₁₂

end BetaFlipLemma

section DualBridgeLemma

variable {A : Type*}

private lemma exists_mutation_suf_R {p q : List A} (hc : IsCompatible p q) {Y : List (List A)}
    (hY : IsSufSeq p q Y) :
    ∃ R : List (List A), IsMutation p q (flipSufSeq p q Y) R ∧ p.length ≤ R.flatten.length := by
  have hpq : p.length = q.length := hc.length_eq
  have hpos : 0 < Y.length := hY.pos_length
  have hlast_lt : Y.length - 1 < Y.length := Nat.sub_lt hpos Nat.zero_lt_one
  let R := Y.take (Y.length - 1) ++ [sflp p q (Y[Y.length - 1]'hlast_lt)]
  have hR_len : R.length = Y.length := by
    simp only [R, List.length_append, List.length_take, List.length_singleton]; omega
  have hfc : IsFlipChoice p q (flipSufSeq p q Y) R := by
    refine ⟨by rw [hR_len, length_flipSufSeq], fun i hi hi' ↦ ?_⟩
    rw [length_flipSufSeq] at hi
    have hget_f : (flipSufSeq p q Y)[i]'(by rwa [length_flipSufSeq]) = sflp p q Y[i] := by
      simp [flipSufSeq_def]
    by_cases hlt : i < Y.length - 1
    · right
      have hRi : R[i]'hi' = Y[i] := by
        dsimp only [R]
        rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
      rw [hRi, hget_f, sflp_sflp hpq (hY.get_isSuffix hi)]
    · left
      have hieq : i = Y.length - 1 := by omega
      subst hieq
      have htk_len : (Y.take (Y.length - 1)).length = Y.length - 1 :=
        List.length_take_of_le (Nat.sub_le _ _)
      have hRi : R[Y.length - 1]'hi' = sflp p q Y[Y.length - 1] := by
        dsimp only [R]
        rw [List.getElem_append_right (by rw [htk_len])]
        simp [htk_len]
      rw [hRi, hget_f]
  have hlast_eq : R.getLast? = (flipSufSeq p q Y).getLast? := by
    have hR_ne : R ≠ [] := List.ne_nil_of_length_pos (hR_len ▸ hpos)
    have hY'_ne : flipSufSeq p q Y ≠ [] :=
      List.ne_nil_of_length_pos (by rw [length_flipSufSeq]; exact hpos)
    rw [List.getLast?_eq_some_getLast hR_ne, List.getLast?_eq_some_getLast hY'_ne,
      Option.some.injEq, List.getLast_eq_getElem, List.getLast_eq_getElem]
    have htk_len : (Y.take (Y.length - 1)).length = Y.length - 1 :=
      List.length_take_of_le (Nat.sub_le _ _)
    simp only [hR_len, length_flipSufSeq]
    dsimp only [R]
    rw [List.getElem_append_right (by rw [htk_len])]
    simp [htk_len, flipSufSeq_def]
  have hplen : p.length ≤ R.flatten.length := by
    rcases eq_or_ne Y.length 1 with h1 | hgt
    · have h0 : Y.length - 1 = 0 := by omega
      dsimp only [R]
      simp only [h0, List.take_zero, List.nil_append, List.flatten_singleton, length_sflp hpq]
      rw [(hY.head_inPair hpos).length_eq hpq]
    · rcases hY.2.1 with ⟨y₀, ys, rfl, hy₀⟩
      have h1' : (y₀ :: ys).length - 1 = ((y₀ :: ys).length - 2) + 1 := by omega
      have htk_ne : (y₀ :: ys).take ((y₀ :: ys).length - 1) =
          y₀ :: ys.take ((y₀ :: ys).length - 2) := by
        rw [h1']; exact List.take_succ_cons
      dsimp only [R]
      rw [List.flatten_append, htk_ne, List.flatten_cons, List.length_append, List.length_append,
        hy₀.length_eq hpq]
      omega
  exact ⟨R, ⟨hfc, hlast_eq⟩, hplen⟩

private lemma exists_mutation_pre_S {p q : List A} (hc : IsCompatible p q) {Z : List (List A)}
    (hZ : IsPreSeq p q Z) :
    ∃ S : List (List A), IsMutationPre p q (flipPreSeq p q Z) S ∧
      ∃ t₃ : List A, InPair p q t₃ ∧ t₃ <+: S.flatten := by
  have hpq : p.length = q.length := hc.length_eq
  have hYr : IsSufSeq p.reverse q.reverse (revWordSeq Z) := isPreSeq_iff_isSufSeq_reverse.mp hZ
  let S := [pflp p q (Z[0]'hZ.pos_length)] ++ Z.drop 1
  have hS_len : S.length = Z.length := by
    simp only [S, List.length_append, List.length_singleton, List.length_drop]
    have := hZ.pos_length; omega
  have hfc : IsFlipChoicePre p q (flipPreSeq p q Z) S := by
    refine ⟨by rw [hS_len, length_flipPreSeq], fun i hi hi' ↦ ?_⟩
    rw [length_flipPreSeq] at hi
    have hget_f : (flipPreSeq p q Z)[i]'(by rwa [length_flipPreSeq]) = pflp p q Z[i] := by
      simp [flipPreSeq_def]
    cases i with
    | zero => left; simp [S, hget_f]
    | succ m =>
      right
      have hSi : S[m + 1]'hi' = Z[m + 1] := by simp [S]
      rw [hSi, hget_f, pflp_pflp hpq (hZ.get_isPrefix hi)]
  have hhead : S.head? = (flipPreSeq p q Z).head? := by
    rcases List.exists_cons_of_ne_nil hZ.ne_nil with ⟨z, zs, hZeq⟩
    simp [S, hZeq]
  have ht₃ : ∃ t₃ : List A, InPair p q t₃ ∧ t₃ <+: S.flatten := by
    have hZ' := hZ.flip hc
    rcases eq_or_ne Z.length 1 with h1 | hgt
    · rcases List.exists_cons_of_ne_nil hZ.ne_nil with ⟨z₀, zs, hZeq⟩
      have hzs : zs = [] := by simpa [hZeq] using h1
      subst hzs
      have hz₀_in : InPair p q (pflp p q z₀) := by
        simpa [hZeq] using hZ'.last_inPair hZ'.pos_length
      exact ⟨pflp p q z₀, hz₀_in, by simp [S, hZeq]⟩
    · have hk0 : 0 + 1 < (flipPreSeq p q Z).length := by
        rw [length_flipPreSeq]; have := hZ.pos_length; omega
      have hpre := hZ'.get_prefix_inPair hk0
      have hdrop_eq : flipPreSeq p q ((flipPreSeq p q Z).drop 1) = Z.drop 1 := by
        rw [← flipPreSeq_drop, hZ.flipPreSeq_flipPreSeq]
      have h0_eq : (flipPreSeq p q Z)[0]'(by omega) = pflp p q (Z[0]'hZ.pos_length) := by
        simp [flipPreSeq_def]
      rw [h0_eq, hdrop_eq] at hpre
      have hS_flat : S.flatten = pflp p q (Z[0]'hZ.pos_length) ++ (Z.drop 1).flatten := by
        simp [S]
      rw [← hS_flat] at hpre
      rcases hpre with hp | hq
      · exact ⟨p, Or.inl rfl, hp⟩
      · exact ⟨q, Or.inr rfl, hq⟩
  exact ⟨S, ⟨hfc, hhead⟩, ht₃⟩

/-- Unconditional converse of the Dual Bridge Lemma (`lem-dualbridge`, lines 4588–4598): if
`(α, β, γ)` is a dual bridge from `Y` to `Z` with counterpart `(γ₀, β₀, α₀)`, then
`t := flp p q γ₀ ++ mflp p q γ₀ β₀ α₀ ++ flp p q α₀ ∈ {p, q}` occurs inside
`W := (flipSufSeq p q Y).flatten ++ mflp p q α β γ ++ (flipPreSeq p q Z).flatten`, intersecting
both `(flipSufSeq p q Y).flatten` (in `flp p q γ₀`) and `(flipPreSeq p q Z).flatten` (in
`flp p q α₀`). -/
theorem IsDualBridgeWith.exists_slice {p q : List A} (hc : IsCompatible p q)
    {Y Z : List (List A)} {α β γ γ₀ β₀ α₀ : List A}
    (h : IsDualBridgeWith p q Y Z α β γ γ₀ β₀ α₀) :
    let Y' := (flipSufSeq p q Y).flatten
    let Z' := (flipPreSeq p q Z).flatten
    let mb := mflp p q α β γ
    let W := Y' ++ mb ++ Z'
    let t := flp p q γ₀ ++ mflp p q γ₀ β₀ α₀ ++ flp p q α₀
    InPair p q t ∧
    ∃ bt : ℕ,
      IsSliceAt W t bt (bt + t.length) ∧
      SliceIntersect 0 Y'.length bt (bt + t.length) ∧
      SliceIntersect (Y'.length + mb.length) W.length bt (bt + t.length) ∧
      spanInter W 0 Y'.length bt (bt + t.length) = flp p q γ₀ ∧
      spanInter W bt (bt + t.length) (Y'.length + mb.length) W.length = flp p q α₀ := by
  dsimp only
  have hpq : p.length = q.length := hc.length_eq
  have hc_dual := h.2.1.counterpart hc
  have ht_eq : flp p q (γ₀ ++ β₀ ++ α₀) = flp p q γ₀ ++ mflp p q γ₀ β₀ α₀ ++ flp p q α₀ :=
    hc_dual.1.flp_append3 hpq
  have ht_in : InPair p q (flp p q γ₀ ++ mflp p q γ₀ β₀ α₀ ++ flp p q α₀) :=
    ht_eq ▸ (flp_inPair hpq h.2.1.2.2.2.1).1
  have hm_eq : mflp p q γ₀ β₀ α₀ = mflp p q α β γ := h.2.1.2.2.2.2.1
  rcases h.2.2.2.2.2.1 with ⟨lY, hlY⟩
  rcases h.2.2.2.2.2.2 with ⟨rZ, hrZ⟩
  set Y' := (flipSufSeq p q Y).flatten
  set Z' := (flipPreSeq p q Z).flatten
  set mb := mflp p q α β γ
  set W := Y' ++ mb ++ Z'
  set t := flp p q γ₀ ++ mflp p q γ₀ β₀ α₀ ++ flp p q α₀
  have hW_split : W = lY ++ t ++ rZ := by
    change Y' ++ mb ++ Z' = lY ++ (flp p q γ₀ ++ mflp p q γ₀ β₀ α₀ ++ flp p q α₀) ++ rZ
    rw [hm_eq, ← hlY, ← hrZ]; simp [List.append_assoc]
  have hsl : IsSliceAt W t lY.length (lY.length + t.length) := isSliceAt_of_eq_append hW_split
  have hfg₀_pos : 0 < (flp p q γ₀).length := by
    rw [length_flp hpq]; exact List.length_pos_of_ne_nil hc_dual.1.alpha_ne_nil
  have hfa₀_pos : 0 < (flp p q α₀).length := by
    rw [length_flp hpq]; exact List.length_pos_of_ne_nil hc_dual.1.gamma_ne_nil
  have hY'_len : Y'.length = lY.length + (flp p q γ₀).length := by
    rw [← hlY, List.length_append]
  have hZ'_len : Z'.length = (flp p q α₀).length + rZ.length := by
    rw [← hrZ, List.length_append]
  have ht_len : t.length = (flp p q γ₀).length + mb.length + (flp p q α₀).length := by
    change (flp p q γ₀ ++ mflp p q γ₀ β₀ α₀ ++ flp p q α₀).length = _
    rw [hm_eq, List.length_append, List.length_append]
  have hW_len : W.length = Y'.length + mb.length + Z'.length := by
    change (Y' ++ mb ++ Z').length = _
    rw [List.length_append, List.length_append]
  refine ⟨ht_in, lY.length, hsl, ?_, ?_, ?_, ?_⟩
  · rw [sliceIntersect_iff]; omega
  · rw [sliceIntersect_iff]; omega
  · rw [spanInter_def, Nat.max_eq_right (Nat.zero_le _), Nat.min_eq_left (by omega)]
    have hw := wordSlice_of_isSliceAt hsl (i := 0) (j := (flp p q γ₀).length) (by omega)
    rw [Nat.add_zero, ← hY'_len] at hw
    rw [hw, wordSlice_zero_left]
    change (flp p q γ₀ ++ mflp p q γ₀ β₀ α₀ ++ flp p q α₀).take _ = _
    rw [List.append_assoc, List.take_left]
  · rw [spanInter_def, Nat.max_eq_right (by omega), Nat.min_eq_left (by omega)]
    have hw := wordSlice_of_isSliceAt hsl
      (i := (flp p q γ₀).length + mb.length) (j := t.length) le_rfl
    rw [show lY.length + ((flp p q γ₀).length + mb.length) = Y'.length + mb.length by omega,
      wordSlice_length_right] at hw
    rw [hw]
    change (flp p q γ₀ ++ mflp p q γ₀ β₀ α₀ ++ flp p q α₀).drop _ = _
    rw [hm_eq, ← show (flp p q γ₀ ++ mb).length = (flp p q γ₀).length + mb.length by
        rw [List.length_append], List.drop_left]

private lemma dual_bridge_of_slice_caseA {p q : List A} (hc : IsCompatible p q)
    {Y Z : List (List A)} {α β γ t : List A} {bt : ℕ}
    (hbr : IsBridge p q Y Z α β γ) (hbn : β ≠ []) (ht : InPair p q t)
    (hs_t : IsSliceAt ((flipSufSeq p q Y).flatten ++ mflp p q α β γ ++ (flipPreSeq p q Z).flatten)
      t bt (bt + t.length))
    (hinter_Y : SliceIntersect 0 (flipSufSeq p q Y).flatten.length bt (bt + t.length))
    (hinter_Z : SliceIntersect ((flipSufSeq p q Y).flatten.length + (mflp p q α β γ).length)
      ((flipSufSeq p q Y).flatten ++ mflp p q α β γ ++ (flipPreSeq p q Z).flatten).length
      bt (bt + t.length))
    (hcaseA : (flipSufSeq p q Y).flatten.length - α.length ≤ bt) :
    let Y' := (flipSufSeq p q Y).flatten; let Z' := (flipPreSeq p q Z).flatten
    let mb := mflp p q α β γ; let W := Y' ++ mb ++ Z'
    ∃ γ₀ β₀ α₀ : List A, IsDualBridgeWith p q Y Z α β γ γ₀ β₀ α₀ ∧
      t = flp p q γ₀ ++ mflp p q γ₀ β₀ α₀ ++ flp p q α₀ ∧
      spanInter W 0 Y'.length bt (bt + t.length) = flp p q γ₀ ∧
      spanInter W bt (bt + t.length) (Y'.length + mb.length) W.length = flp p q α₀ := by
  dsimp only
  have hpq : p.length = q.length := hc.length_eq
  have habg_len : α.length + β.length + γ.length = p.length := by
    have := hbr.2.2.1.1.length_eq hpq; simp only [List.length_append] at this; exact this
  have hm_len : (mflp p q α β γ).length = β.length := length_mflp hpq
  have ht_len : t.length = p.length := ht.length_eq hpq
  set Y' := (flipSufSeq p q Y).flatten; set Z' := (flipPreSeq p q Z).flatten
  set mb := mflp p q α β γ; set W := Y' ++ mb ++ Z'
  rw [sliceIntersect_iff] at hinter_Y hinter_Z
  have hbt_lt_Y : bt < Y'.length := by omega
  have hZm_lt_end : Y'.length + mb.length < bt + t.length := by omega
  have hW_len : W.length = Y'.length + mb.length + Z'.length := by
    change (Y' ++ mb ++ Z').length = _; rw [List.length_append, List.length_append]
  have ht_end_le : bt + t.length ≤ W.length := hs_t.2.1
  let uY := wordSlice W bt Y'.length
  let vZ := wordSlice W (Y'.length + mb.length) (bt + t.length)
  have hmb_W : wordSlice W Y'.length (Y'.length + mb.length) = mb := by
    dsimp only [W]; rw [List.append_assoc]
    have h1 := wordSlice_append_left Y' (mb ++ Z') 0 mb.length
    rwa [Nat.add_zero, wordSlice_append_right mb Z' le_rfl, wordSlice_zero_left,
      List.take_length] at h1
  have ht_split : uY ++ mb ++ vZ = t := by
    have h1 := wordSlice_append_split W hbt_lt_Y.le (Nat.le_add_right Y'.length mb.length)
    have h2 := wordSlice_append_split W (by omega : bt ≤ Y'.length + mb.length) hZm_lt_end.le
    rw [hmb_W] at h1; rw [← h1] at h2; exact h2.trans hs_t.2.2
  have huY_len : uY.length = Y'.length - bt := length_wordSlice_of_le W (by omega)
  have hvZ_len : vZ.length = bt + t.length - (Y'.length + mb.length) :=
    length_wordSlice_of_le W ht_end_le
  have huY_suf : uY <:+ Y' := by
    have hw : uY = wordSlice Y' bt Y'.length := by
      dsimp only [uY, W]; rw [List.append_assoc]; exact wordSlice_append_right Y' (mb ++ Z') le_rfl
    rw [hw, wordSlice_length_right]; exact List.drop_suffix _ _
  have hvZ_pre : vZ <+: Z' := by
    have hw : vZ = wordSlice Z' 0 (bt + t.length - (Y'.length + mb.length)) := by
      dsimp only [vZ, W]
      have h1 := wordSlice_append_left (Y' ++ mb) Z' 0 (bt + t.length - (Y'.length + mb.length))
      rwa [List.length_append, Nat.add_zero,
        show Y'.length + mb.length + (bt + t.length - (Y'.length + mb.length)) =
          bt + t.length by omega] at h1
    rw [hw, wordSlice_zero_left]; exact List.take_prefix _ _
  have huY_pre_pq : uY <+: p ∨ uY <+: q := by
    have hpre_t : uY <+: t := ⟨mb ++ vZ, by simpa [List.append_assoc] using ht_split⟩
    rcases ht with rfl | rfl <;> [exact Or.inl hpre_t; exact Or.inr hpre_t]
  have hvZ_suf_pq : vZ <:+ p ∨ vZ <:+ q := by
    have hsuf_t : vZ <:+ t := ⟨uY ++ mb, ht_split⟩
    rcases ht with rfl | rfl <;> [exact Or.inl hsuf_t; exact Or.inr hsuf_t]
  obtain ⟨R, hmut_R, hR_plen⟩ := exists_mutation_suf_R hc hbr.1
  obtain ⟨S, hmut_S, t₃, ht₃_mem, ht₃_pre_S⟩ := exists_mutation_pre_S hc hbr.2.1
  have huY_suf_R : uY <:+ R.flatten :=
    ((hbr.1.flip hc).mutation hc huY_pre_pq huY_suf).2.1 R hmut_R
  have hvZ_pre_S : vZ <+: S.flatten :=
    ((hbr.2.1.flip hc).mutation hc hvZ_suf_pq hvZ_pre).2.1 S hmut_S
  have ha_suf_Y' : α <:+ Y' := hbr.alpha_suffix_flip hc
  have hg_pre_Z' : γ <+: Z' := hbr.gamma_prefix_flip hc
  have ha_pre_pq : α <+: p ∨ α <+: q :=
    (isAnyBorder_iff_suffix_and_prefix.mp hbr.2.2.1.2.1.1).2
  have hg_suf_pq : γ <:+ p ∨ γ <:+ q :=
    (isAnyBorder_iff_suffix_and_prefix.mp hbr.2.2.1.2.2.1.1).1
  have ha_suf_R : α <:+ R.flatten :=
    ((hbr.1.flip hc).mutation hc ha_pre_pq ha_suf_Y').2.1 R hmut_R
  have hg_pre_S : γ <+: S.flatten :=
    ((hbr.2.1.flip hc).mutation hc hg_suf_pq hg_pre_Z').2.1 S hmut_S
  let Ω_RS := R.flatten ++ mb ++ S.flatten
  let b₁ := R.flatten.length - α.length
  let b₂ := R.flatten.length - uY.length
  have ha_le_R : α.length ≤ R.flatten.length := ha_suf_R.length_le
  have huY_le_a : uY.length ≤ α.length := by omega
  have ht₃_len : t₃.length = p.length := ht₃_mem.length_eq hpq
  have hS_plen : p.length ≤ S.flatten.length := ht₃_len ▸ ht₃_pre_S.length_le
  have hs₁ : IsSliceAt Ω_RS (α ++ mb ++ γ) b₁ (b₁ + p.length) := by
    rcases ha_suf_R with ⟨lR, hlR⟩
    rcases hg_pre_S with ⟨rS, hrS⟩
    have hsplit : Ω_RS = lR ++ (α ++ mb ++ γ) ++ rS := by
      dsimp only [Ω_RS]; rw [← hlR, ← hrS]; simp only [List.append_assoc]
    have hsl := isSliceAt_of_eq_append hsplit
    have hlR_len : lR.length = b₁ := by
      have := congrArg List.length hlR; rw [List.length_append] at this; omega
    have hlen1 : (α ++ mb ++ γ).length = p.length := by
      rw [List.length_append, List.length_append, hm_len, habg_len]
    rwa [hlR_len, hlen1] at hsl
  let α₂ := t.take α.length
  let β₂ := wordSlice t α.length (α.length + β.length)
  let γ₂ := t.drop (α.length + β.length)
  have ht₂_split : α₂ ++ β₂ ++ γ₂ = t :=
    take_append_wordSlice_append_drop t (Nat.le_add_right _ _)
  have ha₂_len : α₂.length = α.length := List.length_take_of_le (by omega)
  have hb₂_len : β₂.length = β.length := by
    dsimp only [β₂]; rw [length_wordSlice_of_le t (by omega)]; omega
  have hg₂_len : γ₂.length = γ.length := by
    dsimp only [γ₂]; rw [List.length_drop]; omega
  have hs₂ : IsSliceAt Ω_RS (α₂ ++ β₂ ++ γ₂) b₂ (b₂ + p.length) := by
    rw [ht₂_split, ← ht_split]
    rcases huY_suf_R with ⟨lR, hlR⟩
    rcases hvZ_pre_S with ⟨rS, hrS⟩
    have hsplit : Ω_RS = lR ++ (uY ++ mb ++ vZ) ++ rS := by
      dsimp only [Ω_RS]; rw [← hlR, ← hrS]; simp only [List.append_assoc]
    have hsl := isSliceAt_of_eq_append hsplit
    have hlR_len : lR.length = b₂ := by
      have := congrArg List.length hlR; rw [List.length_append] at this; omega
    have hlen2 : (uY ++ mb ++ vZ).length = p.length := by rw [ht_split, ht_len]
    rwa [hlR_len, hlen2] at hsl
  let α₃ := t₃.take α.length
  let β₃ := wordSlice t₃ α.length (α.length + β.length)
  let γ₃ := t₃.drop (α.length + β.length)
  have ht₃_split : α₃ ++ β₃ ++ γ₃ = t₃ :=
    take_append_wordSlice_append_drop t₃ (Nat.le_add_right _ _)
  have ha₃_len : α₃.length = α.length := List.length_take_of_le (by omega)
  have hb₃_len : β₃.length = β.length := by
    dsimp only [β₃]; rw [length_wordSlice_of_le t₃ (by omega)]; omega
  have hg₃_len : γ₃.length = γ.length := by
    dsimp only [γ₃]; rw [List.length_drop]; omega
  have hs₃ : IsSliceAt Ω_RS (α₃ ++ β₃ ++ γ₃)
      (b₁ + α.length + β.length) (b₁ + α.length + β.length + p.length) := by
    rw [ht₃_split]
    rcases ht₃_pre_S with ⟨rS, hrS⟩
    have hsplit : Ω_RS = (R.flatten ++ mb) ++ t₃ ++ rS := by
      dsimp only [Ω_RS]; rw [← hrS]; simp only [List.append_assoc]
    have hsl := isSliceAt_of_eq_append hsplit
    have hlen_Rm : (R.flatten ++ mb).length = b₁ + α.length + β.length := by
      rw [List.length_append, hm_len]; omega
    rwa [hlen_Rm, ht₃_len] at hsl
  obtain ⟨hg_lt_a, γ₀, β₀, α₀, hdual, hcba_eq, hfg₀_sp, hfa₀_sp⟩ :=
    beta_flip_lemma hc hbr.2.2.1 hbn (ht₂_split ▸ ht) ha₂_len hb₂_len hg₂_len
      (ht₃_split ▸ ht₃_mem) ha₃_len hb₃_len hg₃_len hs₁ hs₂ hs₃ ⟨by omega, by omega⟩
  rw [ht₂_split] at hcba_eq
  have hfg₀_uY : flp p q γ₀ = uY := by
    rw [hfg₀_sp, spanInter_def, Nat.max_eq_right (by omega),
      Nat.min_eq_left (by rw [ha₂_len]; omega),
      show b₁ + α.length = R.flatten.length by omega]
    dsimp only [Ω_RS]; rw [List.append_assoc, wordSlice_append_right _ _ le_rfl,
      wordSlice_length_right]
    exact (List.suffix_iff_eq_drop.mp huY_suf_R).symm
  have hfa₀_vZ : flp p q α₀ = vZ := by
    have hb₂_p : b₂ + p.length = R.flatten.length + mb.length + vZ.length := by omega
    rw [hfa₀_sp, spanInter_def,
      show b₁ + α.length + β.length = R.flatten.length + mb.length by omega,
      Nat.max_eq_right (by omega), Nat.min_eq_left (by omega), hb₂_p]
    dsimp only [Ω_RS]
    have h1 := wordSlice_append_left (R.flatten ++ mb) S.flatten 0 vZ.length
    rw [List.length_append, Nat.add_zero, wordSlice_zero_left] at h1
    exact h1.trans (List.prefix_iff_eq_take.mp hvZ_pre_S).symm
  have hdual_c := hdual.counterpart hc
  have hbr_c : IsBridge p q (flipSufSeq p q Y) (flipPreSeq p q Z) γ₀ β₀ α₀ :=
    ⟨hbr.1.flip hc, hbr.2.1.flip hc, hdual_c.1, hfg₀_uY ▸ huY_suf, hfa₀_vZ ▸ hvZ_pre⟩
  have ht_flp : t = flp p q γ₀ ++ mflp p q γ₀ β₀ α₀ ++ flp p q α₀ := by
    have hf := hdual_c.1.flp_append3 hpq
    rw [hcba_eq, (flp_inPair hpq ht).2] at hf; exact hf
  have hspan_Y : spanInter W 0 Y'.length bt (bt + t.length) = uY := by
    rw [spanInter_def, Nat.max_eq_right (Nat.zero_le _), Nat.min_eq_left (by omega)]
  have hspan_Z : spanInter W bt (bt + t.length) (Y'.length + mb.length) W.length = vZ := by
    rw [spanInter_def, Nat.max_eq_right (by omega), Nat.min_eq_left ht_end_le]
  exact ⟨γ₀, β₀, α₀, ⟨hbr, hdual, hbr_c⟩, ht_flp,
    hspan_Y.trans hfg₀_uY.symm, hspan_Z.trans hfa₀_vZ.symm⟩

/-- Forward direction and intersection characterization of the Dual Bridge Lemma (`lem-dualbridge`,
lines 4527–4586) under `β ≠ []`: if `(α, β, γ)` is a bridge from `Y` to `Z` with `β ≠ []` and
some `t ∈ {p, q}` inside `W := (flipSufSeq p q Y).flatten ++ mflp p q α β γ ++
(flipPreSeq p q Z).flatten` intersects both `(flipSufSeq p q Y).flatten` and
`(flipPreSeq p q Z).flatten`, then `(α, β, γ)` is a dual bridge from `Y` to `Z` with counterpart
`(γ₀, β₀, α₀)` satisfying `t = flp p q γ₀ ++ mflp p q γ₀ β₀ α₀ ++ flp p q α₀`,
`Y'_C ∩ t = flp p q γ₀`, and `t ∩ Z'_C = flp p q α₀`. -/
theorem dual_bridge_of_slice {p q : List A} (hc : IsCompatible p q)
    {Y Z : List (List A)} {α β γ t : List A} {bt : ℕ}
    (hbr : IsBridge p q Y Z α β γ) (hbn : β ≠ []) (ht : InPair p q t)
    (hs_t : IsSliceAt ((flipSufSeq p q Y).flatten ++ mflp p q α β γ ++ (flipPreSeq p q Z).flatten)
      t bt (bt + t.length))
    (hinter_Y : SliceIntersect 0 (flipSufSeq p q Y).flatten.length bt (bt + t.length))
    (hinter_Z : SliceIntersect ((flipSufSeq p q Y).flatten.length + (mflp p q α β γ).length)
      ((flipSufSeq p q Y).flatten ++ mflp p q α β γ ++ (flipPreSeq p q Z).flatten).length
      bt (bt + t.length)) :
    let Y' := (flipSufSeq p q Y).flatten; let Z' := (flipPreSeq p q Z).flatten
    let mb := mflp p q α β γ; let W := Y' ++ mb ++ Z'
    ∃ γ₀ β₀ α₀ : List A, IsDualBridgeWith p q Y Z α β γ γ₀ β₀ α₀ ∧
      t = flp p q γ₀ ++ mflp p q γ₀ β₀ α₀ ++ flp p q α₀ ∧
      spanInter W 0 Y'.length bt (bt + t.length) = flp p q γ₀ ∧
      spanInter W bt (bt + t.length) (Y'.length + mb.length) W.length = flp p q α₀ := by
  by_cases hcaseA : (flipSufSeq p q Y).flatten.length - α.length ≤ bt
  · exact dual_bridge_of_slice_caseA hc hbr hbn ht hs_t hinter_Y hinter_Z hcaseA
  · dsimp only
    have hpq : p.length = q.length := hc.length_eq
    have habg_len : α.length + β.length + γ.length = p.length := by
      have := hbr.2.2.1.1.length_eq hpq; simp only [List.length_append] at this; exact this
    have hm_len : (mflp p q α β γ).length = β.length := length_mflp hpq
    have ht_len : t.length = p.length := ht.length_eq hpq
    set Y' := (flipSufSeq p q Y).flatten; set Z' := (flipPreSeq p q Z).flatten
    set mb := mflp p q α β γ; set W := Y' ++ mb ++ Z'
    have hW_len : W.length = Y'.length + mb.length + Z'.length := by
      change (Y' ++ mb ++ Z').length = _
      rw [List.length_append, List.length_append]
    have hW_rev : W.reverse =
        (flipSufSeq p.reverse q.reverse (revWordSeq Z)).flatten ++
          mflp p.reverse q.reverse γ.reverse β.reverse α.reverse ++
          (flipPreSeq p.reverse q.reverse (revWordSeq Y)).flatten := by
      dsimp only [W, Y', Z', mb]
      rw [← revWordSeq_flipPreSeq, ← revWordSeq_flipSufSeq, flatten_revWordSeq,
        flatten_revWordSeq, ← mflp_reverse hpq hbr.2.2.1.1]
      simp [List.append_assoc]
    have hZ'_rev_len :
        (flipSufSeq p.reverse q.reverse (revWordSeq Z)).flatten.length = Z'.length := by
      rw [← revWordSeq_flipPreSeq, flatten_revWordSeq, List.length_reverse]
    have hmb_rev_len :
        (mflp p.reverse q.reverse γ.reverse β.reverse α.reverse).length = mb.length := by
      rw [← mflp_reverse hpq hbr.2.2.1.1, List.length_reverse]
    let bt_r := W.length - (bt + t.length)
    have hbt_end_le : bt + t.length ≤ W.length := hs_t.2.1
    have hs_tr : IsSliceAt
        ((flipSufSeq p.reverse q.reverse (revWordSeq Z)).flatten ++
          mflp p.reverse q.reverse γ.reverse β.reverse α.reverse ++
          (flipPreSeq p.reverse q.reverse (revWordSeq Y)).flatten)
        t.reverse bt_r (bt_r + t.reverse.length) := by
      have hr := hs_t.reverse
      rw [hW_rev, show W.length - bt = bt_r + t.reverse.length by
          rw [List.length_reverse]; omega] at hr
      exact hr
    rw [sliceIntersect_iff] at hinter_Y hinter_Z
    have hinter_Yr : SliceIntersect 0
        (flipSufSeq p.reverse q.reverse (revWordSeq Z)).flatten.length
        bt_r (bt_r + t.reverse.length) := by
      rw [sliceIntersect_iff, hZ'_rev_len, List.length_reverse]; omega
    have hinter_Zr : SliceIntersect
        ((flipSufSeq p.reverse q.reverse (revWordSeq Z)).flatten.length +
          (mflp p.reverse q.reverse γ.reverse β.reverse α.reverse).length)
        ((flipSufSeq p.reverse q.reverse (revWordSeq Z)).flatten ++
          mflp p.reverse q.reverse γ.reverse β.reverse α.reverse ++
          (flipPreSeq p.reverse q.reverse (revWordSeq Y)).flatten).length
        bt_r (bt_r + t.reverse.length) := by
      rw [sliceIntersect_iff, ← hW_rev, List.length_reverse, hZ'_rev_len, hmb_rev_len,
        List.length_reverse]; omega
    have hcaseA_r : (flipSufSeq p.reverse q.reverse (revWordSeq Z)).flatten.length -
        γ.reverse.length ≤ bt_r := by
      rw [hZ'_rev_len, List.length_reverse]; omega
    obtain ⟨a₀r, b₀r, g₀r, hdb_r, htr_eq, hsp_Yr, hsp_Zr⟩ :=
      dual_bridge_of_slice_caseA hc.reverse hbr.reverse (by simp [hbn])
        (inPair_reverse.mpr ht) hs_tr hinter_Yr hinter_Zr hcaseA_r
    let γ₀ := g₀r.reverse
    let β₀ := b₀r.reverse
    let α₀ := a₀r.reverse
    have hg₀r : g₀r = γ₀.reverse := by simp [γ₀]
    have hb₀r : b₀r = β₀.reverse := by simp [β₀]
    have ha₀r : a₀r = α₀.reverse := by simp [α₀]
    have hdb : IsDualBridgeWith p q Y Z α β γ γ₀ β₀ α₀ := by
      have hr := hdb_r.reverse
      simpa [γ₀, β₀, α₀] using hr
    have hc_dual := hdb.2.1.counterpart hc
    have ht_eq : t = flp p q γ₀ ++ mflp p q γ₀ β₀ α₀ ++ flp p q α₀ := by
      rw [hg₀r, hb₀r, ha₀r] at htr_eq
      have hr := congrArg List.reverse htr_eq
      rw [List.reverse_append, List.reverse_append,
        hc_dual.1.2.1.flp_reverse, hc_dual.1.2.2.1.flp_reverse,
        ← mflp_reverse hpq hc_dual.1.1] at hr
      simpa [List.append_assoc] using hr
    have hsp_Y : spanInter W 0 Y'.length bt (bt + t.length) = flp p q γ₀ := by
      rw [hg₀r, ← hW_rev, hZ'_rev_len, hmb_rev_len, List.length_reverse] at hsp_Zr
      have hr := congrArg List.reverse hsp_Zr
      rw [spanInter_def, wordSlice_reverse W.reverse
          (by rw [List.length_reverse]; dsimp only [bt_r]; omega)
          ((Nat.min_le_right _ _).trans (by rw [List.length_reverse])),
        List.reverse_reverse, List.length_reverse, hc_dual.1.2.1.flp_reverse,
        List.reverse_reverse] at hr
      have hmax : W.length - min (bt_r + t.length) W.length =
          max 0 bt := by dsimp only [bt_r]; omega
      have hmin : W.length - max bt_r (Z'.length + mb.length) =
          min Y'.length (bt + t.length) := by dsimp only [bt_r]; omega
      rw [hmax, hmin] at hr
      simpa [spanInter_def] using hr
    have hsp_Z : spanInter W bt (bt + t.length) (Y'.length + mb.length) W.length =
        flp p q α₀ := by
      rw [ha₀r, ← hW_rev, hZ'_rev_len] at hsp_Yr
      have hr := congrArg List.reverse hsp_Yr
      rw [spanInter_def, wordSlice_reverse W.reverse (by dsimp only [bt_r]; omega)
          ((Nat.min_le_left _ _).trans (by rw [List.length_reverse]; omega)),
        List.reverse_reverse, List.length_reverse, hc_dual.1.2.2.1.flp_reverse,
        List.reverse_reverse] at hr
      have hmax : W.length - min Z'.length (bt_r + t.reverse.length) =
          max bt (Y'.length + mb.length) := by rw [List.length_reverse]; dsimp only [bt_r]; omega
      have hmin : W.length - max 0 bt_r = min (bt + t.length) W.length := by
        dsimp only [bt_r]; omega
      rw [hmax, hmin] at hr
      simpa [spanInter_def] using hr
    exact ⟨γ₀, β₀, α₀, hdb, ht_eq, hsp_Y, hsp_Z⟩

/-- Repaired Dual Bridge Lemma (`lem-dualbridge`, lines 4527–4533) for nonempty `β`: when `{p, q}`
is compatible and `(α, β, γ)` is a bridge from `Y` to `Z` with `β ≠ []`, there exists `t ∈ {p, q}`
inside `Y'_C ++ mflp β ++ Z'_C` intersecting both `Y'_C` and `Z'_C` if and only if `(α, β, γ)` is a
dual bridge from `Y` to `Z`. -/
theorem dual_bridge_iff {p q : List A} (hc : IsCompatible p q) {Y Z : List (List A)}
    {α β γ : List A} (hbr : IsBridge p q Y Z α β γ) (hbn : β ≠ []) :
    (let Y' := (flipSufSeq p q Y).flatten; let Z' := (flipPreSeq p q Z).flatten
     let mb := mflp p q α β γ; let W := Y' ++ mb ++ Z'
     ∃ bt : ℕ, ∃ t : List A, InPair p q t ∧ IsSliceAt W t bt (bt + t.length) ∧
       SliceIntersect 0 Y'.length bt (bt + t.length) ∧
       SliceIntersect (Y'.length + mb.length) W.length bt (bt + t.length)) ↔
    IsDualBridge p q Y Z α β γ := by
  constructor
  · rintro ⟨bt, t, ht, hs_t, hinter_Y, hinter_Z⟩
    obtain ⟨γ₀, β₀, α₀, hdb, _, _, _⟩ :=
      dual_bridge_of_slice hc hbr hbn ht hs_t hinter_Y hinter_Z
    exact ⟨γ₀, β₀, α₀, hdb⟩
  · rintro ⟨γ₀, β₀, α₀, hdb⟩
    obtain ⟨ht_in, bt, hs_t, hinter_Y, hinter_Z, _, _⟩ := hdb.exists_slice hc
    exact ⟨bt, _, ht_in, hs_t, hinter_Y, hinter_Z⟩

/-- "Furthermore" uniqueness clause of `lem-dualbridge` (`L4533–4538`) for nonempty `β`: if
`(α, β, γ)` is a dual bridge from `Y` to `Z` with counterpart `(γ₀, β₀, α₀)` and `β ≠ []`, then
EVERY `t ∈ {p, q}` inside `Y'_C ++ mflp β ++ Z'_C` intersecting both `Y'_C` and `Z'_C` satisfies
`t = flp p q γ₀ ++ mflp p q γ₀ β₀ α₀ ++ flp p q α₀`, `Y'_C ∩ t = flp p q γ₀`, and
`t ∩ Z'_C = flp p q α₀`. -/
theorem IsDualBridgeWith.eq_of_slice {p q : List A} (hc : IsCompatible p q)
    {Y Z : List (List A)} {α β γ γ₀ β₀ α₀ t : List A} {bt : ℕ}
    (hdb : IsDualBridgeWith p q Y Z α β γ γ₀ β₀ α₀) (hbn : β ≠ []) (ht : InPair p q t)
    (hs_t : IsSliceAt ((flipSufSeq p q Y).flatten ++ mflp p q α β γ ++ (flipPreSeq p q Z).flatten)
      t bt (bt + t.length))
    (hinter_Y : SliceIntersect 0 (flipSufSeq p q Y).flatten.length bt (bt + t.length))
    (hinter_Z : SliceIntersect ((flipSufSeq p q Y).flatten.length + (mflp p q α β γ).length)
      ((flipSufSeq p q Y).flatten ++ mflp p q α β γ ++ (flipPreSeq p q Z).flatten).length
      bt (bt + t.length)) :
    let Y' := (flipSufSeq p q Y).flatten; let Z' := (flipPreSeq p q Z).flatten
    let mb := mflp p q α β γ; let W := Y' ++ mb ++ Z'
    t = flp p q γ₀ ++ mflp p q γ₀ β₀ α₀ ++ flp p q α₀ ∧
    spanInter W 0 Y'.length bt (bt + t.length) = flp p q γ₀ ∧
    spanInter W bt (bt + t.length) (Y'.length + mb.length) W.length = flp p q α₀ := by
  dsimp only
  obtain ⟨γ₁, β₁, α₁, hdb₁, ht_eq, hsp_Y, hsp_Z⟩ :=
    dual_bridge_of_slice hc hdb.1 hbn ht hs_t hinter_Y hinter_Z
  obtain ⟨rfl, rfl, rfl⟩ := hdb.2.1.eq_of_beta_ne_nil hc hbn hdb₁.2.1
  exact ⟨ht_eq, hsp_Y, hsp_Z⟩

/-- Concrete counterexample to the literal `lem-dualbridge` (`L4527–4538`) when `β = []`:
for `p = [0, 1, 0]`, `q = [1, 0, 1]`, `Y = [[1, 0, 1], [1]]` (tight), `Z = [[0, 1, 0]]` (tight),
and `(α, β, γ) = ([0], [], [1, 0])`, `(α, [], γ)` is a bridge from `Y` to `Z` and `t = [0, 1, 0]`
inside `Y'_C ++ mflp [] ++ Z'_C = [0, 1, 0, 0, 1, 0, 1]` at `[3, 6)` intersects both `Y'_C` and
`Z'_C`, yet `(α, [], γ)` is NOT a dual bridge from `Y` to `Z`. -/
theorem dualBridge_counterexample_nil_beta :
    let p : List ℕ := [0, 1, 0]; let q : List ℕ := [1, 0, 1]
    let Y : List (List ℕ) := [[1, 0, 1], [1]]; let Z : List (List ℕ) := [[0, 1, 0]]
    let α : List ℕ := [0]; let β : List ℕ := []; let γ : List ℕ := [1, 0]
    let Y' := (flipSufSeq p q Y).flatten; let Z' := (flipPreSeq p q Z).flatten
    let mb := mflp p q α β γ; let W := Y' ++ mb ++ Z'
    IsCompatible p q ∧ IsTightSufSeq p q Y ∧ IsTightPreSeq p q Z ∧ IsBridge p q Y Z α β γ ∧
    (∃ bt : ℕ, ∃ t : List ℕ, InPair p q t ∧ IsSliceAt W t bt (bt + t.length) ∧
      SliceIntersect 0 Y'.length bt (bt + t.length) ∧
      SliceIntersect (Y'.length + mb.length) W.length bt (bt + t.length)) ∧
    ¬ IsDualBridge p q Y Z α β γ := by
  dsimp only
  have hc : IsCompatible [0, 1, 0] [1, 0, 1] := isCompatible_of_range rfl (by decide)
  have hflp0 : (flipSufSeq [0, 1, 0] [1, 0, 1] [[1, 0, 1]]).flatten = [0, 1, 0] := by
    simp [flipSufSeq_def]
  have hY_suf : IsSufSeq [0, 1, 0] [1, 0, 1] [[1, 0, 1], [1]] := by
    have h0 : IsSufSeq [0, 1, 0] [1, 0, 1] [[1, 0, 1]] :=
      isSufSeq_singleton rfl (Or.inr rfl) (by decide)
    exact h0.snoc (by decide) (by decide) (Or.inr ⟨[1, 0], rfl⟩)
      (Or.inr (by rw [hflp0]; exact ⟨[0], rfl⟩))
  have hY_tight : IsTightSufSeq [0, 1, 0] [1, 0, 1] [[1, 0, 1], [1]] := by
    refine ⟨hY_suf, fun j hj hj0 i t ht _ ⟨h1, h2, h3⟩ ↦ ?_⟩
    have hjeq : j = 1 := by simp only [List.length_cons, List.length_nil] at hj; omega
    subst hjeq
    have htl : t.length = 3 := by rcases ht with rfl | rfl <;> rfl
    rw [show [[1, 0, 1], [1]].take 1 = [[1, 0, 1]] from rfl, hflp0] at h1 h2 h3
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.length_append,
      List.length_cons, List.length_nil, htl] at h1 h2 h3; omega
  have hZ_tight : IsTightPreSeq [0, 1, 0] [1, 0, 1] [[0, 1, 0]] :=
    isTightPreSeq_singleton rfl (Or.inl rfl) (by decide)
  have ha_b : IsAnyBorder [0, 1, 0] [1, 0, 1] [0] := Or.inl ⟨⟨[0, 1], rfl⟩, ⟨[1, 0], rfl⟩⟩
  have hg_b : IsAnyBorder [0, 1, 0] [1, 0, 1] [1, 0] := Or.inr (Or.inl ⟨⟨[0], rfl⟩, ⟨[1], rfl⟩⟩)
  have hfa : flp [0, 1, 0] [1, 0, 1] [0] = [1] := by simp [flp_def, pflp_def]
  have hfg : flp [0, 1, 0] [1, 0, 1] [1, 0] = [0, 1] := by simp [flp_def, pflp_def]
  have htri : IsTripartition [0, 1, 0] [1, 0, 1] [0] [] [1, 0] :=
    ⟨Or.inl rfl, hc.isTwoWayBorder ha_b, hc.isTwoWayBorder hg_b,
      by rw [hfa]; decide, by rw [hfg]; decide, Or.inr rfl⟩
  have hbr : IsBridge [0, 1, 0] [1, 0, 1] [[1, 0, 1], [1]] [[0, 1, 0]] [0] [] [1, 0] :=
    ⟨hY_suf, hZ_tight.isPreSeq, htri, by rw [hfa]; exact ⟨[1, 0, 1], rfl⟩,
      by rw [hfg]; exact ⟨[0], rfl⟩⟩
  have hY'_eq : (flipSufSeq [0, 1, 0] [1, 0, 1] [[1, 0, 1], [1]]).flatten = [0, 1, 0, 0] := by
    rw [flipSufSeq_def]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, sflp_def, pflp_def]
    decide
  have hZ'_eq : (flipPreSeq [0, 1, 0] [1, 0, 1] [[0, 1, 0]]).flatten = [1, 0, 1] := by
    simp [flipPreSeq_def]
  refine ⟨hc, hY_tight, hZ_tight, hbr, ?_, ?_⟩
  · refine ⟨3, [0, 1, 0], Or.inl rfl, ?_, ?_, ?_⟩
    · rw [hY'_eq, mflp_nil_mid, hZ'_eq]; exact ⟨by decide, by decide, by decide⟩
    · rw [hY'_eq, sliceIntersect_iff]; decide
    · rw [hY'_eq, mflp_nil_mid, hZ'_eq, sliceIntersect_iff]; decide
  · rintro ⟨γ₀, β₀, α₀, _, hdual, hbr'⟩
    have hsuf := hbr'.2.2.2.1; rw [hY'_eq] at hsuf
    rcases hdual.2.2.1 with rfl | rfl
    · rw [hfg] at hsuf; rcases hsuf with ⟨l, hl⟩; have hr := congrArg List.reverse hl; simp at hr
    · rw [hfg, show flp [0, 1, 0] [1, 0, 1] [0, 1] = [1, 0] by simp [flp_def, pflp_def]] at hsuf
      rcases hsuf with ⟨l, hl⟩; have hr := congrArg List.reverse hl; simp at hr

end DualBridgeLemma

section CoflipAndTunnels

variable {A : Type*}

private lemma compWordPre_props {p q : List A} (hc : IsCompatible p q) {Z : List (List A)}
    (hZ : IsPreSeq p q Z) {k : ℕ} (hk : k + 1 < Z.length) :
    let wk := compWordPre p q Z k
    wk.length = p.length - Z[k].length ∧
    InPair p q (Z[k] ++ wk) ∧
    wk <+: (flipPreSeq p q (Z.drop (k + 1))).flatten ∧
    IsTwoWayBorder p q wk := by
  dsimp only
  have hpq : p.length = q.length := hc.length_eq
  have hk_lt : k < Z.length := by omega
  have hnot_le : ¬ Z.length ≤ k + 1 := by omega
  let sufFlip := (flipPreSeq p q (Z.drop (k + 1))).flatten
  have hwk_eq : compWordPre p q Z k = sufFlip.take (p.length - Z[k].length) := by
    rw [compWordPre_def]
    simp only [hnot_le, ↓reduceIte, List.getElem?_eq_getElem hk_lt, Option.getD_some]; rfl
  have hsuf_ge : p.length ≤ sufFlip.length := by
    dsimp only [sufFlip]
    rw [length_flatten_flipPreSeq hpq]
    have hZdrop := hZ.drop (k := k + 1) hk
    rcases hZdrop.2.1 with ⟨zs, z₀, hdeq, hz₀⟩
    rw [hdeq, List.flatten_append, List.flatten_singleton, List.length_append,
      hz₀.length_eq hpq]
    omega
  have hzk_lt : Z[k].length < p.length := hZ.get_lt_length hk
  have hwk_len : (compWordPre p q Z k).length = p.length - Z[k].length := by
    rw [hwk_eq]; exact List.length_take_of_le (by omega)
  have hwk_pre : compWordPre p q Z k <+: sufFlip := by
    rw [hwk_eq]; exact List.take_prefix _ _
  have hpair : InPair p q (Z[k] ++ compWordPre p q Z k) := by
    have hpre_cat : Z[k] ++ compWordPre p q Z k <+: Z[k] ++ sufFlip := by
      rcases hwk_pre with ⟨r, hr⟩
      exact ⟨r, by rw [← hr, List.append_assoc]⟩
    have hcat_len : (Z[k] ++ compWordPre p q Z k).length = p.length := by
      rw [List.length_append, hwk_len]; omega
    rcases hZ.get_prefix_inPair hk with hp | hq
    · exact Or.inl (eq_of_isPrefix_len hpre_cat hp hcat_len)
    · exact Or.inr (eq_of_isPrefix_len hpre_cat hq (hcat_len.trans hpq))
  have hwk_suf_pq : compWordPre p q Z k <:+ p ∨ compWordPre p q Z k <:+ q := by
    rcases hpair with hp | hq
    · exact Or.inl ⟨Z[k], hp⟩
    · exact Or.inr ⟨Z[k], hq⟩
  have hwk_two : IsTwoWayBorder p q (compWordPre p q Z k) :=
    ((hZ.drop hk).flip hc).isTwoWayBorder_of_isSuffix_prefix hc hwk_suf_pq hwk_pre
  exact ⟨hwk_len, hpair, hwk_pre, hwk_two⟩

private lemma isSliceAt_flp_compWord_ambient {p q Ω : List A} (hc : IsCompatible p q)
    {Y : List (List A)} {bY eY j : ℕ} (hY : IsSufSeqAt p q Ω Y bY eY)
    (hj0 : 1 ≤ j) (hj : j < Y.length) :
    let xj := compWord p q Y j
    flp p q xj <:+ (Y.take j).flatten ∧
    xj.length ≤ affixElemStart bY Y j - bY ∧
    IsSliceAt Ω (flp p q xj) (affixElemStart bY Y j - xj.length) (affixElemStart bY Y j) := by
  dsimp only
  have hpq : p.length = q.length := hc.length_eq
  have hfx_suf : flp p q (compWord p q Y j) <:+ (Y.take j).flatten := by
    have hab := (hY.1.about_compWord hc (isFlipChoice_refl p q Y) hj0 hj).1.2
    have htk : (Y.take j).flatten = (Y.take (j - 1)).flatten ++ Y[j - 1]'(by omega) := by
      have h1 := List.take_add_one (i := j - 1) (l := Y)
      rw [show j - 1 + 1 = j by omega, List.getElem?_eq_getElem (by omega)] at h1
      have hf := congrArg List.flatten h1
      rwa [List.flatten_append, Option.toList_some, List.flatten_singleton] at hf
    rwa [htk]
  have hfx_len : (flp p q (compWord p q Y j)).length = (compWord p q Y j).length :=
    length_flp hpq
  have hle_st : (compWord p q Y j).length ≤ affixElemStart bY Y j - bY := by
    rw [affixElemStart_def, Nat.add_sub_cancel_left, sufSeqElemStart_def, ← hfx_len]
    exact hfx_suf.length_le
  have htake_sl : wordSlice Ω bY (affixElemStart bY Y j) = (Y.take j).flatten := by
    have hsj_le : bY + sufSeqElemStart Y j ≤ eY := by
      rw [hY.2.end_eq]; exact Nat.add_le_add_left (sufSeqElemStart_le_flatten Y j) bY
    have hw := wordSlice_wordSlice (w := Ω) (a := bY) (b := eY) (i := 0)
      (j := sufSeqElemStart Y j) hsj_le
    rw [Nat.add_zero, ← affixElemStart_def, hY.2.2.2, wordSlice_zero_sufSeqElemStart] at hw
    exact hw.symm
  have hsl : IsSliceAt Ω (flp p q (compWord p q Y j))
      (affixElemStart bY Y j - (compWord p q Y j).length) (affixElemStart bY Y j) := by
    refine ⟨Nat.sub_le _ _, (affixElemStart_le_end bY Y j).trans
      ((affixElemEnd_le hY.2 j).trans hY.2.2.1), ?_⟩
    have hsp := wordSlice_append_split Ω (i := bY)
      (k := affixElemStart bY Y j - (compWord p q Y j).length)
      (j := affixElemStart bY Y j) (by have := le_affixElemStart bY Y j; omega) (Nat.sub_le _ _)
    rw [htake_sl] at hsp
    have hlen_l : (wordSlice Ω bY (affixElemStart bY Y j - (compWord p q Y j).length)).length =
        (Y.take j).flatten.length - (flp p q (compWord p q Y j)).length := by
      rw [length_wordSlice_of_le Ω (by
          have := (affixElemEnd_le hY.2 j).trans hY.2.2.1
          have := affixElemStart_le_end bY Y j; omega),
        affixElemStart_def, sufSeqElemStart_def, hfx_len]
      omega
    have hdr := congrArg (List.drop
      ((Y.take j).flatten.length - (flp p q (compWord p q Y j)).length)) hsp
    rw [← hlen_l, List.drop_left, hlen_l, ← List.suffix_iff_eq_drop.mp hfx_suf] at hdr
    exact hdr
  exact ⟨hfx_suf, hle_st, hsl⟩

private lemma coflip_or_tunnel_finish {p q : List A} (hc : IsCompatible p q)
    {Y Z : List (List A)} {j k : ℕ} {α β γ wk : List A} {bx : Bool}
    (hY1 : IsSufSeq p q Y) (hZ1 : IsPreSeq p q Z)
    (hj0 : 1 ≤ j) (hj : j < Y.length) (hk : k + 1 < Z.length)
    (hbn : β ≠ []) (habg_pick : α ++ β ++ γ = pickPair p q (!bx))
    (ha_two : IsTwoWayBorder p q α) (hg_two : IsTwoWayBorder p q γ)
    (ha_eq : α ≠ flp p q α) (hg_eq : γ ≠ flp p q γ)
    (hfa_eq : flp p q α = compWord p q Y j)
    (hyj_eq : Y[j] = mflp p q α β γ ++ flp p q γ)
    (hfg_pre_S : flp p q γ <+: (Z.drop (k + 1)).flatten)
    (hg_pre_S' : γ <+: (flipPreSeq p q (Z.drop (k + 1))).flatten)
    (ha_suf_R' : α <:+ (Y.take j).flatten)
    (hR'_plen : p.length ≤ (Y.take j).flatten.length)
    (hS_plen : p.length ≤ (Z.drop (k + 1)).flatten.length)
    (hzk_lt_p : Z[k].length < p.length) (hb_lt_zk : β.length < Z[k].length)
    (hwk_len : wk.length = p.length - Z[k].length)
    (htZ_in : InPair p q (Z[k] ++ wk))
    (htZ_sl : IsSliceAt
      ((Y.take j).flatten ++ mflp p q α β γ ++ (flipPreSeq p q (Z.drop (k + 1))).flatten)
      (Z[k] ++ wk) ((Y.take j).flatten.length + β.length - Z[k].length)
      (((Y.take j).flatten.length + β.length - Z[k].length) + (Z[k] ++ wk).length))
    (hftZ_sub : wordSlice (flp p q (Z[k] ++ wk)) (Z[k].length - β.length) Z[k].length =
      (pflp p q Z[k]).drop (Z[k].length - β.length)) :
    (pflp p q Z[k]).drop (Z[k].length - β.length) = β ∨ IsTunnel p q Z[k] Y[j] := by
  have hpq : p.length = q.length := hc.length_eq
  have hk_lt : k < Z.length := by omega
  have habg_in : InPair p q (α ++ β ++ γ) := habg_pick ▸ inPair_pickPair p q (!bx)
  have habg_len : α.length + β.length + γ.length = p.length := by
    have := habg_in.length_eq hpq; simp only [List.length_append] at this; exact this
  have hm_len : (mflp p q α β γ).length = β.length := length_mflp hpq
  set R' := Y.take j; set S := Z.drop (k + 1)
  set S' := flipPreSeq p q S; set W₁ := R'.flatten ++ mflp p q α β γ ++ S'.flatten
  set tZ := Z[k] ++ wk; set btZ := R'.flatten.length + β.length - Z[k].length
  have hbtZ_eq : btZ = R'.flatten.length + β.length - Z[k].length := rfl
  have ha_le_R' : α.length ≤ R'.flatten.length := ha_suf_R'.length_le
  have htZ_len : tZ.length = p.length := by
    change (Z[k] ++ wk).length = p.length; rw [List.length_append, hwk_len]; omega
  have hS'_len : S'.flatten.length = S.flatten.length := length_flatten_flipPreSeq hpq S
  have hW₁_len : W₁.length = R'.flatten.length + β.length + S'.flatten.length := by
    change (R'.flatten ++ mflp p q α β γ ++ S'.flatten).length = _
    rw [List.length_append, List.length_append, hm_len]
  by_cases hb_eq : β = mflp p q α β γ
  · left
    set tabg := α ++ β ++ γ
    have htabg_len : tabg.length = p.length := habg_in.length_eq hpq
    have htabg_sl : IsSliceAt W₁ tabg (R'.flatten.length - α.length)
        (R'.flatten.length - α.length + tabg.length) := by
      rcases ha_suf_R' with ⟨lA, hlA⟩
      rcases hg_pre_S' with ⟨rG, hrG⟩
      have hsp : W₁ = lA ++ tabg ++ rG := by
        change R'.flatten ++ mflp p q α β γ ++ S'.flatten = lA ++ (α ++ β ++ γ) ++ rG
        rw [← hb_eq, ← hlA, ← hrG]; simp [List.append_assoc]
      have hsl := isSliceAt_of_eq_append hsp
      have hlA_len : lA.length = R'.flatten.length - α.length := by
        have := congrArg List.length hlA; rw [List.length_append] at this; omega
      rwa [hlA_len] at hsl
    have hco := hc.inPair_coflip (isPre₁ := true) (isPre₂ := true) habg_in htabg_sl htZ_in htZ_sl
    rw [wordsCoflipAt_def] at hco; simp only [↓reduceIte, ← flp_def] at hco
    have hsub := hco.eq_on_subinterval (b := R'.flatten.length)
      (e := R'.flatten.length + β.length) ⟨Nat.sub_le _ _, by omega⟩ (Nat.le_add_right _ _)
      ⟨by omega, by omega⟩
    have hftabg : flp p q tabg = flp p q α ++ mflp p q α β γ ++ flp p q γ := by
      have hfl := pickPair_eq_pflp_mflp_sflp hpq habg_pick
      rw [Bool.not_not, ← flp_def, ← hg_two.flp_eq_sflp] at hfl
      rw [habg_pick, flp_def, pflp_of_isPrefix_pickPair List.prefix_rfl, Bool.not_not,
        length_pickPair hpq, ← length_pickPair hpq bx, List.take_length, ← hfl]
    have hlhs : wordSlice (flp p q tabg)
        (R'.flatten.length - (R'.flatten.length - α.length))
        (R'.flatten.length + β.length - (R'.flatten.length - α.length)) = β := by
      have hfa_len : (flp p q α).length = α.length := length_flp hpq
      rw [hftabg, List.append_assoc,
        show R'.flatten.length - (R'.flatten.length - α.length) = (flp p q α).length + 0 by omega,
        show R'.flatten.length + β.length - (R'.flatten.length - α.length) =
          (flp p q α).length + (mflp p q α β γ).length by omega,
        wordSlice_append_left, wordSlice_append_right _ _ le_rfl, wordSlice_zero_left,
        List.take_length, ← hb_eq]
    rw [hlhs, show R'.flatten.length - btZ = Z[k].length - β.length by omega,
      show R'.flatten.length + β.length - btZ = Z[k].length by omega, hftZ_sub] at hsub
    exact hsub.symm
  · right
    have htri : IsTripartition p q α β γ := ⟨habg_in, ha_two, hg_two, ha_eq, hg_eq, Or.inl hb_eq⟩
    let R := flipSufSeq p q R'
    have hR_suf : IsSufSeq p q R := (hY1.take hj0).flip hc
    have hR'_flip : flipSufSeq p q R = R' := (hY1.take hj0).flipSufSeq_flipSufSeq
    have hxj_suf_R : flp p q α <:+ R.flatten := by
      rw [hfa_eq]; exact hY1.compWord_isSuffix_prefFlip hj
    have hbr_RS : IsBridge p q R S α β γ := ⟨hR_suf, hZ1.drop hk, htri, hxj_suf_R, hfg_pre_S⟩
    have hs_tZ' : IsSliceAt
        ((flipSufSeq p q R).flatten ++ mflp p q α β γ ++ (flipPreSeq p q S).flatten)
        tZ btZ (btZ + tZ.length) := by rwa [hR'_flip]
    have hinter_R : SliceIntersect 0 (flipSufSeq p q R).flatten.length btZ (btZ + tZ.length) := by
      rw [hR'_flip, sliceIntersect_iff]; have := List.length_pos_of_ne_nil hbn; omega
    have hinter_S : SliceIntersect
        ((flipSufSeq p q R).flatten.length + (mflp p q α β γ).length)
        ((flipSufSeq p q R).flatten ++ mflp p q α β γ ++ (flipPreSeq p q S).flatten).length
        btZ (btZ + tZ.length) := by
      rw [hR'_flip, sliceIntersect_iff, hm_len]
      change max (R'.flatten.length + β.length) btZ < min W₁.length (btZ + tZ.length)
      omega
    obtain ⟨γ₀, β₀, α₀, hdb, htZ_eq, hsp_R, _⟩ :=
      dual_bridge_of_slice hc hbr_RS hbn htZ_in hs_tZ' hinter_R hinter_S
    rw [hR'_flip] at hsp_R
    have hsp_R_len : (spanInter W₁ 0 R'.flatten.length btZ (btZ + tZ.length)).length =
        Z[k].length - β.length := by
      rw [spanInter_def, Nat.max_eq_right (Nat.zero_le _), Nat.min_eq_left (by omega),
        length_wordSlice_of_le W₁ (by omega)]
      omega
    have hfg₀_len : (flp p q γ₀).length = Z[k].length - β.length := hsp_R ▸ hsp_R_len
    have hm₀_len : (mflp p q γ₀ β₀ α₀).length = β.length :=
      (congrArg List.length hdb.2.1.2.2.2.2.1).trans hm_len
    have hzk_eq : Z[k] = flp p q γ₀ ++ mflp p q γ₀ β₀ α₀ :=
      eq_of_isPrefix_len (c := tZ) ⟨wk, rfl⟩ ⟨flp p q α₀, htZ_eq.symm⟩
        (by rw [List.length_append, hfg₀_len, hm₀_len, Nat.sub_add_cancel hb_lt_zk.le])
    exact ⟨α, β, γ, γ₀, β₀, α₀, hY1.get_isSuffix hj, hZ1.get_isPrefix hk_lt,
      hdb.2.1, hzk_eq, hyj_eq⟩

/-- The Coflip-or-Tunnel Lemma (`lem-coflipORtunnel`, lines 4942–5141): if `{p, q}` is compatible,
`Y` is a `{p, q}`-suffix sequence at `[bY, eY)` inside `Ω`, `Z` is a `{p, q}`-prefix sequence at
`[bZ, eZ)` inside `Ω`, `1 ≤ j < Y.length`, `k + 1 < Z.length`, and `Z[k]` overlaps `Y[j]`, then
either `Z[k]` and `Y[j]` coflip inside `Ω` or there is a tunnel from `Z[k]` to `Y[j]`. -/
theorem coflip_or_tunnel {p q Ω : List A} {Y Z : List (List A)}
    {bY eY bZ eZ j k : ℕ} (hc : IsCompatible p q)
    (hY : IsSufSeqAt p q Ω Y bY eY) (hZ : IsPreSeqAt p q Ω Z bZ eZ)
    (hj0 : 1 ≤ j) (hj : j < Y.length) (hk : k + 1 < Z.length)
    (hov : SliceOverlap (affixElemStart bZ Z k) (affixElemEnd bZ Z k)
      (affixElemStart bY Y j) (affixElemEnd bY Y j)) :
    WordsCoflipAt p q true Z[k] (affixElemStart bZ Z k) (affixElemEnd bZ Z k)
      false Y[j] (affixElemStart bY Y j) (affixElemEnd bY Y j) ∨
    IsTunnel p q Z[k] Y[j] := by
  have hpq : p.length = q.length := hc.length_eq
  have hk_lt : k < Z.length := by omega
  set bYj := affixElemStart bY Y j; set eYj := affixElemEnd bY Y j
  set bZk := affixElemStart bZ Z k; set eZk := affixElemEnd bZ Z k
  rw [sliceOverlap_iff] at hov; rcases hov with ⟨hb_le, hbY_lt_eZ, he_le⟩
  rcases Nat.eq_or_lt_of_le he_le with he_eq | he_lt
  · exact Or.inl ((coflip_of_elem_inside_prefix hc hY hj (hZ.1.get_isPrefix hk_lt)
      (isSliceAt_affixElem hZ.2 hk_lt) ⟨hb_le, he_eq.symm.le⟩).symm)
  rcases Nat.eq_or_lt_of_le hb_le with hb_eq | hb_lt
  · exact Or.inl (coflip_of_elem_inside_suffix hc hZ hk_lt (hY.1.get_isSuffix hj)
      (isSliceAt_affixElem hY.2 hj) ⟨hb_eq.symm.le, he_lt.le⟩)
  have heYj_eq : eYj = bYj + Y[j].length := affixElemEnd_eq_add hj
  have heZk_eq : eZk = bZk + Z[k].length := affixElemEnd_eq_add hk_lt
  have hyj_lt_p : Y[j].length < p.length := hY.1.get_lt_length hj0 hj
  have hzk_lt_p : Z[k].length < p.length := hZ.1.get_lt_length hk
  set xj := compWord p q Y j; set α := flp p q xj
  set β := (sflp p q Y[j]).take (eZk - bYj); set γ := (sflp p q Y[j]).drop (eZk - bYj)
  have hxj_len : xj.length = p.length - Y[j].length := hY.1.length_compWord hj
  have ha_len : α.length = xj.length := length_flp hpq
  have hsyj_len : (sflp p q Y[j]).length = Y[j].length := length_sflp hpq
  have hb_len : β.length = eZk - bYj := List.length_take_of_le (by omega)
  have hg_len : γ.length = eYj - eZk := by
    change ((sflp p q Y[j]).drop _).length = _; rw [List.length_drop]; omega
  have hbn : β ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hbg_eq : β ++ γ = sflp p q Y[j] := List.take_append_drop _ _
  have hxy_in : InPair p q (xj ++ Y[j]) := hY.1.compWord_append_inPair hj
  obtain ⟨bx, hbx⟩ := inPair_iff_exists_pickPair.mp hxy_in
  have habg_pick : α ++ β ++ γ = pickPair p q (!bx) := by
    rw [List.append_assoc, hbg_eq]
    simpa [α, flp_def] using pickPair_flip_nil_mid hpq hbx
  have habg_in : InPair p q (α ++ β ++ γ) := habg_pick ▸ inPair_pickPair p q (!bx)
  have habg_len : α.length + β.length + γ.length = p.length := by
    have := habg_in.length_eq hpq; simp only [List.length_append] at this; exact this
  have hx_two : IsTwoWayBorder p q xj := hc.isTwoWayBorder (hY.1.compWord_isAnyBorder hc hj0 hj)
  have ha_two : IsTwoWayBorder p q α := hx_two.flp_isTwoWayBorder hpq
  have hfa_eq : flp p q α = xj := hx_two.flp_flp hpq
  have hyj_split : Y[j] = mflp p q α β γ ++ sflp p q γ := by
    have hfl := pickPair_eq_pflp_mflp_sflp hpq habg_pick
    have hbb : (!(!bx)) = bx := by cases bx <;> rfl
    rw [hbb, ← hbx, ← flp_def, hfa_eq, List.append_assoc] at hfl
    exact List.append_cancel_left hfl
  have hm_len : (mflp p q α β γ).length = β.length := length_mflp hpq
  have hyj_sl : IsSliceAt Ω Y[j] bYj eYj := isSliceAt_affixElem hY.2 hj
  have hmb_sl : wordSlice Ω bYj eZk = mflp p q α β γ := by
    have hw := wordSlice_of_isSliceAt hyj_sl (i := 0) (j := β.length) (by omega)
    rw [Nat.add_zero, show bYj + β.length = eZk by omega] at hw
    rw [hw, hyj_split, wordSlice_zero_left, ← hm_len, List.take_left]
  have hsγ_sl : wordSlice Ω eZk eYj = sflp p q γ := by
    have hw := wordSlice_of_isSliceAt hyj_sl (i := β.length) (j := Y[j].length) le_rfl
    rw [show bYj + β.length = eZk by omega, ← heYj_eq] at hw
    rw [hw, wordSlice_length_right, hyj_split, ← hm_len, List.drop_left]
  set S := Z.drop (k + 1)
  have hS_pre : IsPreSeq p q S := hZ.1.drop hk
  have hS_sl : wordSlice Ω eZk eZ = S.flatten := by
    have hsp : (Z.take (k + 1)).flatten ++ S.flatten = Z.flatten := by
      change (Z.take (k + 1)).flatten ++ (Z.drop (k + 1)).flatten = _
      rw [← List.flatten_append, List.take_append_drop]
    have htk_len : (Z.take (k + 1)).flatten.length = eZk - bZ := by
      rw [← sufSeqElemEnd_def]; dsimp only [eZk]; rw [affixElemEnd_def]; omega
    have hw := wordSlice_of_isSliceAt hZ.2 (i := eZk - bZ) (j := Z.flatten.length) le_rfl
    have heZ_eq : eZ = bZ + Z.flatten.length := hZ.2.end_eq
    have hbZ_le : bZ ≤ eZk := le_affixElemStart bZ Z (k + 1)
    rw [show bZ + (eZk - bZ) = eZk by omega, ← heZ_eq, wordSlice_length_right, ← hsp,
      ← htk_len, List.drop_left] at hw
    exact hw
  have hS_plen : p.length ≤ S.flatten.length := by
    rcases hS_pre.2.1 with ⟨zs, z₀, hdeq, hz₀⟩
    rw [hdeq, List.flatten_append, List.flatten_singleton, List.length_append,
      hz₀.length_eq hpq]; omega
  have heZ_ge : eYj ≤ eZ := by
    have hlen_S : S.flatten.length = eZ - eZk := by
      rw [← hS_sl, length_wordSlice_of_le Ω hZ.2.2.1]
    omega
  have hsγ_pre_S : sflp p q γ <+: S.flatten := by
    rw [← hS_sl, ← hsγ_sl]
    exact ⟨wordSlice Ω eYj eZ, wordSlice_append_split Ω he_lt.le heZ_ge⟩
  have hsγ_suf_pq : sflp p q γ <:+ p ∨ sflp p q γ <:+ q := by
    have hs1 : sflp p q γ <:+ Y[j] := ⟨mflp p q α β γ, hyj_split.symm⟩
    rcases hY.1.get_isSuffix hj with hp | hq
    · exact Or.inl (hs1.trans hp)
    · exact Or.inr (hs1.trans hq)
  have hsγ_two : IsTwoWayBorder p q (sflp p q γ) :=
    hS_pre.isTwoWayBorder_of_isSuffix_prefix hc hsγ_suf_pq hsγ_pre_S
  have hγ_suf_pq : γ <:+ p ∨ γ <:+ q := by
    have hs1 : γ <:+ sflp p q Y[j] := List.drop_suffix _ _
    rcases hY.1.get_isSuffix hj with hp | hq
    · exact Or.inr (hs1.trans (isSuffix_sflp_of_isSuffix_pickPair (b := false) hp))
    · exact Or.inl (hs1.trans (isSuffix_sflp_of_isSuffix_pickPair (b := true) hq))
  have hsflp_sγ : flp p q (sflp p q γ) = γ := by
    rw [hsγ_two.flp_eq_sflp, sflp_sflp hpq hγ_suf_pq]
  have hg_two : IsTwoWayBorder p q γ := by
    rw [← hsflp_sγ]; exact hsγ_two.flp_isTwoWayBorder hpq
  have hfg_eq : flp p q γ = sflp p q γ := by
    have h1 := congrArg (flp p q) hsflp_sγ; rw [hsγ_two.flp_flp hpq] at h1; exact h1.symm
  have hyj_eq : Y[j] = mflp p q α β γ ++ flp p q γ := by rwa [hfg_eq]
  have hfg_pre_S : flp p q γ <+: S.flatten := by rwa [hfg_eq]
  have hg_pre_S' : γ <+: (flipPreSeq p q S).flatten :=
    (hS_pre.flp_prefix_iff hc hg_two).mpr hfg_pre_S
  obtain ⟨ha_suf_R', hxj_le_R', hfx_sl⟩ := isSliceAt_flp_compWord_ambient hc hY hj0 hj
  set R' := Y.take j; set S' := flipPreSeq p q S
  set W₁ := R'.flatten ++ mflp p q α β γ ++ S'.flatten
  have ha_suf_R'2 : α <:+ R'.flatten := ha_suf_R'
  have ha_le_R' : α.length ≤ R'.flatten.length := ha_suf_R'2.length_le
  have hS'_len : S'.flatten.length = S.flatten.length := length_flatten_flipPreSeq hpq S
  have hR'_len : R'.flatten.length = bYj - bY := by
    change (Y.take j).flatten.length = _; dsimp only [bYj]
    rw [affixElemStart_def, sufSeqElemStart_def]; omega
  have hR'_plen : p.length ≤ R'.flatten.length := by
    rcases hY.1.2.1 with ⟨y₀, ys, hYeq, hy₀⟩
    have htk : Y.take j = y₀ :: ys.take (j - 1) := by
      rw [hYeq]; cases j with | zero => omega | succ m => rfl
    change p.length ≤ (Y.take j).flatten.length
    rw [htk, List.flatten_cons, List.length_append, hy₀.length_eq hpq]; omega
  have hbY_lt_bZk : bY < bZk := by omega
  have hR'_sl : wordSlice Ω bY bYj = R'.flatten := by
    have hsj_le : bY + sufSeqElemStart Y j ≤ eY := by
      rw [hY.2.end_eq]; exact Nat.add_le_add_left (sufSeqElemStart_le_flatten Y j) bY
    have hw := wordSlice_wordSlice (w := Ω) (a := bY) (b := eY) (i := 0)
      (j := sufSeqElemStart Y j) hsj_le
    dsimp only [bYj]
    rw [Nat.add_zero, ← affixElemStart_def, hY.2.2.2, wordSlice_zero_sufSeqElemStart] at hw
    exact hw.symm
  have hzk_suf_W₁ : Z[k] <:+ R'.flatten ++ mflp p q α β γ := by
    have hbZk_le : bZk ≤ eZk := affixElemStart_le_end bZ Z k
    have hcat : wordSlice Ω bY eZk = R'.flatten ++ mflp p q α β γ := by
      rw [← hR'_sl, ← hmb_sl]
      exact (wordSlice_append_split Ω (le_affixElemStart bY Y j) hbY_lt_eZ.le).symm
    have hzk_sl := (isSliceAt_affixElem hZ.2 hk_lt).2.2
    have hsp := wordSlice_append_split Ω (i := bY) (k := bZk) (j := eZk) hbY_lt_bZk.le hbZk_le
    rw [hcat, hzk_sl] at hsp; exact ⟨_, hsp⟩
  obtain ⟨hwk_len, htZ_in, hwk_pre_S', _⟩ := compWordPre_props hc hZ.1 hk
  set wk := compWordPre p q Z k
  set tZ := Z[k] ++ wk
  have htZ_len : tZ.length = p.length := by
    change (Z[k] ++ wk).length = p.length; rw [List.length_append, hwk_len]; omega
  set btZ := R'.flatten.length + β.length - Z[k].length
  have hbtZ_eq : btZ = R'.flatten.length + β.length - Z[k].length := rfl
  have hW₁_len : W₁.length = R'.flatten.length + β.length + S'.flatten.length := by
    change (R'.flatten ++ mflp p q α β γ ++ S'.flatten).length = _
    rw [List.length_append, List.length_append, hm_len]
  have htZ_sl : IsSliceAt W₁ tZ btZ (btZ + tZ.length) := by
    rcases hzk_suf_W₁ with ⟨lW, hlW⟩
    rcases hwk_pre_S' with ⟨rW, hrW⟩
    have hsp : W₁ = lW ++ tZ ++ rW := by
      change R'.flatten ++ mflp p q α β γ ++ S'.flatten = lW ++ (Z[k] ++ wk) ++ rW
      rw [← hlW, ← hrW]; simp [List.append_assoc]
    have hsl := isSliceAt_of_eq_append hsp
    have hlW_len : lW.length = btZ := by
      have := congrArg List.length hlW
      rw [List.length_append, List.length_append, hm_len] at this; omega
    rwa [hlW_len] at hsl
  have hcoflip_iff : WordsCoflipAt p q true Z[k] bZk eZk false Y[j] bYj eYj ↔
      (pflp p q Z[k]).drop (Z[k].length - β.length) = β := by
    rw [wordsCoflipAt_def, slicesCoflip_iff]
    simp only [↓reduceIte, Bool.false_eq_true, Nat.max_eq_right hb_lt.le,
      Nat.min_eq_left he_lt.le, Nat.sub_self, wordSlice_zero_left]
    have hpzk_len : (pflp p q Z[k]).length = Z[k].length := length_pflp hpq
    rw [show eZk - bZk = (pflp p q Z[k]).length by omega, wordSlice_length_right,
      show bYj - bZk = Z[k].length - β.length by omega]
  have hftZ_sub : wordSlice (flp p q tZ) (Z[k].length - β.length) Z[k].length =
      (pflp p q Z[k]).drop (Z[k].length - β.length) := by
    obtain ⟨bt_z, hbt_z⟩ := inPair_iff_exists_pickPair.mp htZ_in
    have hfl := pickPair_flip_nil_mid hpq hbt_z
    have hftZ : flp p q tZ = pflp p q Z[k] ++ sflp p q wk := by
      rw [hbt_z, flp_def, pflp_of_isPrefix_pickPair List.prefix_rfl, length_pickPair hpq,
        ← length_pickPair hpq (!bt_z), List.take_length, ← hfl]
    have hpzk_len : (pflp p q Z[k]).length = Z[k].length := length_pflp hpq
    rw [hftZ, wordSlice_append_right _ _ (by rw [hpzk_len]), ← hpzk_len, wordSlice_length_right,
      hpzk_len]
  by_cases hg_eq : γ = flp p q γ
  · left; rw [hcoflip_iff]
    have hyj_pre : Y[j] <+: mflp p q α β γ ++ S'.flatten := by
      rw [hyj_eq, ← hg_eq]
      rcases hg_pre_S' with ⟨r, hr⟩
      exact ⟨r, by rw [← hr, List.append_assoc]⟩
    have htk_j1 : (Y.take (j + 1)).flatten = R'.flatten ++ Y[j] := by
      have h1 := List.take_add_one (i := j) (l := Y)
      rw [List.getElem?_eq_getElem hj] at h1
      have hf := congrArg List.flatten h1
      rwa [List.flatten_append, Option.toList_some, List.flatten_singleton] at hf
    have hYj1_sl : IsSliceAt W₁ (Y.take (j + 1)).flatten 0
        (R'.flatten.length + Y[j].length) := by
      rcases hyj_pre with ⟨r, hr⟩
      have hsp : W₁ = [] ++ (Y.take (j + 1)).flatten ++ r := by
        change R'.flatten ++ mflp p q α β γ ++ S'.flatten = _
        rw [List.append_assoc, ← hr, htk_j1]; simp [List.append_assoc]
      simpa [htk_j1, List.length_append] using isSliceAt_of_eq_append hsp
    have hYj1_at : IsSufSeqAt p q W₁ (Y.take (j + 1)) 0 (R'.flatten.length + Y[j].length) :=
      ⟨hY.1.take (Nat.succ_pos j), hYj1_sl⟩
    have htZ_at : IsSufSeqAt p q W₁ [tZ] btZ (btZ + tZ.length) :=
      ⟨isSufSeq_singleton hpq htZ_in (List.ne_nil_of_length_pos (by rw [htZ_len]; omega)),
        by simpa using htZ_sl⟩
    have hco := (sufSeqs_coflip hc hYj1_at htZ_at).1.elems_coflip hYj1_at htZ_at
      (i := j) (j := 0) (by rw [List.length_take, Nat.min_eq_left (by omega)]; omega) (by simp)
    have hst_j : affixElemStart 0 (Y.take (j + 1)) j = R'.flatten.length := by
      rw [affixElemStart_def, Nat.zero_add, sufSeqElemStart_def, List.take_take,
        Nat.min_eq_left (Nat.le_succ j)]
    have hend_j : affixElemEnd 0 (Y.take (j + 1)) j = R'.flatten.length + Y[j].length := by
      rw [affixElemEnd_eq_add (by rw [List.length_take]; omega), hst_j, List.getElem_take]
    rw [wordsCoflipAt_def, hst_j, hend_j, affixElemStart_zero,
      affixElemEnd_eq_add (by simp), affixElemStart_zero] at hco
    simp only [Bool.false_eq_true, ↓reduceIte, List.getElem_take, List.getElem_cons_zero] at hco
    have hsub := hco.eq_on_subinterval (b := R'.flatten.length)
      (e := R'.flatten.length + β.length) ⟨le_rfl, by omega⟩ (Nat.le_add_right _ _)
      ⟨by omega, by omega⟩
    have hsflp_tZ : sflp p q tZ = flp p q tZ :=
      (hc.isTwoWayBorder (inPair_isAnyBorder htZ_in)).flp_eq_sflp.symm
    rw [Nat.sub_self, wordSlice_zero_left, Nat.add_sub_cancel_left, hsflp_tZ,
      show R'.flatten.length - btZ = Z[k].length - β.length by omega,
      show R'.flatten.length + β.length - btZ = Z[k].length by omega, hftZ_sub] at hsub
    exact hsub.symm.trans (by rw [hb_len])
  by_cases ha_eq : α = flp p q α
  · left; rw [hcoflip_iff]
    set tY := xj ++ Y[j]
    have htY_len : tY.length = p.length := hxy_in.length_eq hpq
    have htY_sl : IsSliceAt Ω tY (bYj - xj.length) (bYj - xj.length + tY.length) := by
      have hx_sl : wordSlice Ω (bYj - xj.length) bYj = xj :=
        hfx_sl.2.2.trans (ha_eq.trans hfa_eq)
      have hsp := wordSlice_append_split Ω (i := bYj - xj.length) (k := bYj) (j := eYj)
        (Nat.sub_le _ _) (affixElemStart_le_end bY Y j)
      rw [hx_sl, hyj_sl.2.2] at hsp
      have hend_eq : bYj - xj.length + tY.length = eYj := by omega
      exact ⟨Nat.le_add_right _ _, hend_eq ▸ hyj_sl.2.1, hend_eq ▸ hsp.symm⟩
    have htY_at : IsPreSeqAt p q Ω [tY] (bYj - xj.length) (bYj - xj.length + tY.length) :=
      ⟨isPreSeq_singleton hpq hxy_in (List.ne_nil_of_length_pos (by rw [htY_len]; omega)),
        by simpa using htY_sl⟩
    have hco := (preSeqs_coflip hc hZ htY_at).1.elems_coflip hZ htY_at (i := k) (j := 0)
      hk_lt (by simp)
    rw [wordsCoflipAt_def, affixElemStart_zero, affixElemEnd_eq_add (S := [tY]) (by simp),
      affixElemStart_zero] at hco
    simp only [↓reduceIte, List.getElem_cons_zero] at hco
    have hsub := hco.eq_on_subinterval (b := bYj) (e := eZk)
      ⟨hb_lt.le, Nat.sub_le _ _⟩ hbY_lt_eZ.le ⟨le_rfl, by omega⟩
    have hpzk_len : (pflp p q Z[k]).length = Z[k].length := length_pflp hpq
    have hlhs : wordSlice (pflp p q Z[k]) (bYj - bZk) (eZk - bZk) =
        (pflp p q Z[k]).drop (Z[k].length - β.length) := by
      rw [show eZk - bZk = (pflp p q Z[k]).length by omega, wordSlice_length_right,
        show bYj - bZk = Z[k].length - β.length by omega]
    have hrhs : wordSlice (pflp p q tY) (bYj - (bYj - xj.length)) (eZk - (bYj - xj.length)) =
        β := by
      have hpftY : pflp p q tY = α ++ β ++ γ := by
        rw [← flp_def, show tY = pickPair p q bx from hbx, habg_pick]
        rw [flp_def, pflp_of_isPrefix_pickPair List.prefix_rfl, length_pickPair hpq,
          ← length_pickPair hpq (!bx), List.take_length]
      rw [hpftY, List.append_assoc,
        show bYj - (bYj - xj.length) = α.length + 0 by omega,
        show eZk - (bYj - xj.length) = α.length + β.length by omega,
        wordSlice_append_left, wordSlice_append_right _ _ le_rfl, wordSlice_zero_left,
        List.take_length]
    rwa [hlhs, hrhs] at hsub
  rcases coflip_or_tunnel_finish hc hY.1 hZ.1 hj0 hj hk hbn habg_pick ha_two hg_two ha_eq hg_eq
      hfa_eq hyj_eq hfg_pre_S hg_pre_S' ha_suf_R'2 hR'_plen hS_plen hzk_lt_p (by omega)
      hwk_len htZ_in htZ_sl hftZ_sub with hdrop | htun
  · exact Or.inl (hcoflip_iff.mpr hdrop)
  · exact Or.inr htun

private lemma coflip_of_suf_overlap_pre {p q Ω y z : List A} {bY eY bZ eZ : ℕ}
    (hc : IsCompatible p q) (hy_suf : y <:+ p ∨ y <:+ q) (hz_pre : z <+: p ∨ z <+: q)
    (hy_sl : IsSliceAt Ω y bY eY) (hz_sl : IsSliceAt Ω z bZ eZ)
    (hov : SliceOverlap bY eY bZ eZ) :
    WordsCoflipAt p q false y bY eY true z bZ eZ := by
  have hpq : p.length = q.length := hc.length_eq
  rw [sliceOverlap_iff] at hov
  rcases hov with ⟨hb_le, hbZ_lt_eY, he_le⟩
  let u := wordSlice Ω bZ eY
  have hy_len : y.length = eY - bY := hy_sl.length_eq
  have hz_len : z.length = eZ - bZ := hz_sl.length_eq
  have hu_len : u.length = eY - bZ := length_wordSlice_of_le Ω hy_sl.2.1
  have hu_suf_y : u <:+ y := by
    have hsp := wordSlice_append_split Ω hb_le hbZ_lt_eY.le
    rw [hy_sl.2.2] at hsp; exact ⟨_, hsp⟩
  have hu_pre_z : u <+: z := by
    have hsp := wordSlice_append_split Ω hbZ_lt_eY.le he_le
    rw [hz_sl.2.2] at hsp; exact ⟨_, hsp⟩
  have hu_b : IsAnyBorder p q u := by
    refine isAnyBorder_iff_suffix_and_prefix.mpr ⟨?_, ?_⟩
    · rcases hy_suf with hp | hq <;> [exact Or.inl (hu_suf_y.trans hp);
        exact Or.inr (hu_suf_y.trans hq)]
    · rcases hz_pre with hp | hq <;> [exact Or.inl (hu_pre_z.trans hp);
        exact Or.inr (hu_pre_z.trans hq)]
  have hu_two : IsTwoWayBorder p q u := hc.isTwoWayBorder hu_b
  rw [wordsCoflipAt_def, slicesCoflip_iff]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.max_eq_right hb_le, Nat.min_eq_left he_le,
    Nat.sub_self, wordSlice_zero_left]
  have hsy_len : (sflp p q y).length = y.length := length_sflp hpq
  have hlhs : wordSlice (sflp p q y) (bZ - bY) (eY - bY) = sflp p q u := by
    obtain ⟨by_, hby⟩ : ∃ b : Bool, y <:+ pickPair p q b := by
      rcases hy_suf with hp | hq <;> [exact ⟨false, hp⟩; exact ⟨true, hq⟩]
    have hy_le_p : y.length ≤ p.length := by
      have := hby.length_le; rwa [length_pickPair hpq] at this
    rw [show eY - bY = (sflp p q y).length by omega, wordSlice_length_right,
      sflp_of_isSuffix_pickPair hby, sflp_of_isSuffix_pickPair (hu_suf_y.trans hby),
      List.drop_drop]
    congr 1; rw [length_pickPair hpq, hu_len]; omega
  have hrhs : (pflp p q z).take (eY - bZ) = pflp p q u := by
    obtain ⟨bz, hbz⟩ : ∃ b : Bool, z <+: pickPair p q b := by
      rcases hz_pre with hp | hq <;> [exact ⟨false, hp⟩; exact ⟨true, hq⟩]
    rw [pflp_of_isPrefix_pickPair hbz, pflp_of_isPrefix_pickPair (hu_pre_z.trans hbz),
      List.take_take, Nat.min_eq_left (by omega), hu_len]
  rw [hlhs, hrhs, hu_two.2]

private lemma sufSeq_preSeq_coflip_of_no_dual {p q Ω : List A} {Y Z : List (List A)}
    {bY eY bZ eZ : ℕ} (hc : IsCompatible p q) (hno : ¬ HasDualTripartition p q)
    (hY : IsSufSeqAt p q Ω Y bY eY) (hZ : IsPreSeqAt p q Ω Z bZ eZ) :
    AffixSeqsCoflip p q false Y bY eY true Z bZ eZ := by
  have hpq : p.length = q.length := hc.length_eq
  refine affixSeqsCoflip_of_elems_coflip ⟨(isAffixSeq_false p q Y).mpr hY.1, hY.2⟩
    ⟨(isAffixSeq_true p q Z).mpr hZ.1, hZ.2⟩ fun j k hj hk ↦ ?_
  set bYj := affixElemStart bY Y j; set eYj := affixElemEnd bY Y j
  set bZk := affixElemStart bZ Z k; set eZk := affixElemEnd bZ Z k
  by_cases hinter : SliceIntersect bYj eYj bZk eZk
  · by_cases hj0 : j = 0
    · subst hj0
      have hy0_in : InPair p q Y[0] := hY.1.head_inPair hj
      have hy0_sl : IsSliceAt Ω [Y[0]].flatten bYj eYj := by
        rw [List.flatten_cons, List.flatten_nil, List.append_nil]
        exact isSliceAt_affixElem hY.2 hj
      have hy0_pre : IsPreSeqAt p q Ω [Y[0]] bYj eYj :=
        ⟨isPreSeq_singleton hpq hy0_in (hY.1.get_ne_nil hj), hy0_sl⟩
      have hco := (preSeqs_coflip hc hy0_pre hZ).1.elems_coflip hy0_pre hZ (i := 0) (j := k)
        (by simp) hk
      rw [affixElemStart_zero, affixElemEnd_eq_add (S := [Y[0]]) (by simp),
        affixElemStart_zero] at hco
      simp only [List.getElem_cons_zero] at hco
      have heYj_eq : bYj + Y[0].length = eYj := (affixElemEnd_eq_add hj).symm
      rw [heYj_eq, wordsCoflipAt_def] at hco
      rw [wordsCoflipAt_def]
      have htwo := hc.isTwoWayBorder (inPair_isAnyBorder hy0_in)
      simpa [htwo.2] using hco
    by_cases hk_last : k + 1 < Z.length
    · rw [sliceIntersect_iff] at hinter
      by_cases h1 : bZk ≤ bYj ∧ eYj ≤ eZk
      · exact coflip_of_elem_inside_prefix hc hY hj (hZ.1.get_isPrefix hk)
          (isSliceAt_affixElem hZ.2 hk) h1
      by_cases h2 : bYj ≤ bZk ∧ eZk ≤ eYj
      · exact (coflip_of_elem_inside_suffix hc hZ hk (hY.1.get_isSuffix hj)
          (isSliceAt_affixElem hY.2 hj) h2).symm
      by_cases h3 : bYj ≤ bZk
      · have hov : SliceOverlap bYj eYj bZk eZk := ⟨h3, by omega, by omega⟩
        exact coflip_of_suf_overlap_pre hc (hY.1.get_isSuffix hj) (hZ.1.get_isPrefix hk)
          (isSliceAt_affixElem hY.2 hj) (isSliceAt_affixElem hZ.2 hk) hov
      · have hov : SliceOverlap bZk eZk bYj eYj := ⟨by omega, by omega, by omega⟩
        rcases coflip_or_tunnel hc hY hZ (by omega) hj hk_last hov with hco | htun
        · exact hco.symm
        · rcases htun with ⟨α, β, γ, γ₀, β₀, α₀, _, _, hdual, _, _⟩
          exact (hno ⟨α, β, γ, γ₀, β₀, α₀, hdual⟩).elim
    · have hkeq : k = Z.length - 1 := by omega
      subst hkeq
      have hzk_in : InPair p q Z[Z.length - 1] := hZ.1.last_inPair hZ.1.pos_length
      have hzk_sl : IsSliceAt Ω [Z[Z.length - 1]].flatten bZk eZk := by
        rw [List.flatten_cons, List.flatten_nil, List.append_nil]
        exact isSliceAt_affixElem hZ.2 hk
      have hzk_suf : IsSufSeqAt p q Ω [Z[Z.length - 1]] bZk eZk :=
        ⟨isSufSeq_singleton hpq hzk_in (hZ.1.get_ne_nil hk), hzk_sl⟩
      have hco := (sufSeqs_coflip hc hY hzk_suf).1.elems_coflip hY hzk_suf (i := j) (j := 0)
        hj (by simp)
      rw [affixElemStart_zero, affixElemEnd_eq_add (S := [Z[Z.length - 1]]) (by simp),
        affixElemStart_zero] at hco
      simp only [List.getElem_cons_zero] at hco
      have heZk_eq : bZk + Z[Z.length - 1].length = eZk := (affixElemEnd_eq_add hk).symm
      rw [heZk_eq, wordsCoflipAt_def] at hco
      rw [wordsCoflipAt_def]
      have htwo := hc.isTwoWayBorder (inPair_isAnyBorder hzk_in)
      simpa [htwo.2] using hco
  · rw [wordsCoflipAt_def]; exact slicesCoflip_of_not_intersect _ _ hinter

/-- Lemma `lem-coflipIfNoTripartition` (`L5209–5227`): if `{p, q}` is compatible and has no dual
tripartition, then every word `Ω` allows coflips (`AllowsCoflips p q Ω`). -/
theorem allowsCoflips_of_not_hasDualTripartition {p q : List A}
    (hc : IsCompatible p q) (hno : ¬ HasDualTripartition p q) (Ω : List A) :
    AllowsCoflips p q Ω := by
  intro isPre₁ S₁ b₁ e₁ isPre₂ S₂ b₂ e₂ h₁ h₂
  cases isPre₁ <;> cases isPre₂
  · exact (sufSeqs_coflip hc ⟨(isAffixSeq_false p q S₁).mp h₁.1, h₁.2⟩
      ⟨(isAffixSeq_false p q S₂).mp h₂.1, h₂.2⟩).1
  · exact sufSeq_preSeq_coflip_of_no_dual hc hno
      ⟨(isAffixSeq_false p q S₁).mp h₁.1, h₁.2⟩
      ⟨(isAffixSeq_true p q S₂).mp h₂.1, h₂.2⟩
  · exact (sufSeq_preSeq_coflip_of_no_dual hc hno
      ⟨(isAffixSeq_false p q S₂).mp h₂.1, h₂.2⟩
      ⟨(isAffixSeq_true p q S₁).mp h₁.1, h₁.2⟩).symm
  · exact (preSeqs_coflip hc ⟨(isAffixSeq_true p q S₁).mp h₁.1, h₁.2⟩
      ⟨(isAffixSeq_true p q S₂).mp h₂.1, h₂.2⟩).1

end CoflipAndTunnels

end Papers.arxiv_2610_31967
