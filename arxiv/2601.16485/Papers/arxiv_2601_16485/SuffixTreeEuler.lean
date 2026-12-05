module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Mitsuru Funakoshi, Takuya
   Mieno, Masakazu Ishihata, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, Masayuki Takeda,
   "Online Computation of Palindromes and Suffix Trees on Tries", arXiv:2601.16485,
   https://arxiv.org/abs/2601.16485. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16485.SuffixTreeUpdates

/-!
# Backward-Trie Suffix Tree Euler-Tour Theory (Section 4.2)

This module formalizes the Euler-tour representation `STEulerRep` of `ST(T)`, proves the
Euler-tour insertion-point theorem (`stEuler_pred_succ_insertion_point`, `main.tex:1214-1220`),
and proves Euler-tour invariant preservation across initialization, leaf insertion, edge splitting,
leaf deletion, and node contraction.
-/

public section

namespace Papers.arxiv_2601_16485

section STEulerTheory

variable {α : Type} [DecidableEq α]

/-- Well-nested Euler-tour representation of the backward-trie suffix tree `ST(T)`
(`Section 4.2`, `main.tex:1213-1228`). -/
structure STEulerRep (T : Trie α) (L : List (EulerTok (List (Option α)))) : Prop where
  /-- Tokens are distinct. -/
  nodup : L.Nodup
  /-- Exactly the entry `(v, false)` and exit `(v, true)` tokens of nodes `v ∈ T.stNodes`. -/
  mem_iff : ∀ t, t ∈ L ↔ t.1 ∈ T.stNodes
  /-- Entry precedes exit for every node. -/
  enter_before_exit : ∀ v ∈ T.stNodes, BeforeIn L (v, false) (v, true)
  /-- Strict ancestor intervals strictly enclose descendant intervals. -/
  nested : ∀ u ∈ T.stNodes, ∀ v ∈ T.stNodes, u <+: v → u ≠ v →
    BeforeIn L (u, false) (v, false) ∧ BeforeIn L (v, true) (u, true)
  /-- Prefix-incomparable nodes occupy disjoint Euler-tour intervals. -/
  disjoint : ∀ u ∈ T.stNodes, ∀ v ∈ T.stNodes, ¬ u <+: v → ¬ v <+: u →
    BeforeIn L (u, true) (v, false) ∨ BeforeIn L (v, true) (u, false)

/-- Any token strictly inside `(u, false) .. (u, true)` belongs to a descendant of `u`. -/
theorem STEulerRep.prefix_of_between {T : Trie α} {L : List (EulerTok (List (Option α)))}
    (hE : STEulerRep T L) {u : List (Option α)} (hu : u ∈ T.stNodes)
    {t : EulerTok (List (Option α))} (ht : t ∈ L)
    (h1 : BeforeIn L (u, false) t) (h2 : BeforeIn L t (u, true)) : u <+: t.1 := by
  have hv : t.1 ∈ T.stNodes := (hE.mem_iff t).mp ht
  by_contra hnu
  by_cases hvu : t.1 <+: u
  · have hne : t.1 ≠ u := fun h ↦ hnu (h ▸ List.prefix_rfl)
    obtain ⟨ha, hb⟩ := hE.nested t.1 hv u hu hvu hne
    rcases t with ⟨v, b⟩; cases b
    · exact BeforeIn.asymm hE.nodup h1 ha
    · exact BeforeIn.asymm hE.nodup h2 hb
  · rcases hE.disjoint u hu t.1 hv hnu hvu with hdis | hdis
    · rcases t with ⟨v, b⟩; cases b
      · exact BeforeIn.asymm hE.nodup h2 hdis
      · exact BeforeIn.asymm hE.nodup h2 (hdis.trans hE.nodup (hE.enter_before_exit v hv))
    · rcases t with ⟨v, b⟩; cases b
      · exact BeforeIn.asymm hE.nodup h1 ((hE.enter_before_exit v hv).trans hE.nodup hdis)
      · exact BeforeIn.asymm hE.nodup h1 hdis

/-- **Euler-tour insertion-point theorem** (`main.tex:1214-1220`, adapting Kucherov–Nekrich
Lemma 5 to backward tries via Lemma 7):
Given `STEulerRep T L` with each token `(v, _)` colored by `{ c | T.stIsMarked v c }`, let
`t₁ = listPred L colors (X, false) c` and `t₂ = listSucc L colors (X, false) c`. Then:
1. `t₁ = none ∧ t₂ = none` iff no node in `T.stNodes` is marked by `c`;
2. Whenever at least one of `t₁, t₂` is `some _`, picking the deeper of `lcp X t₁.1` and
   `lcp X t₂.1` yields the exact insertion parent preimage `x'`, AND when `¬ T.stIsMarked x' c`,
   the winning token's node equals the unique shallowest `c`-marked descendant `z_top` of `x'`! -/
theorem stEuler_pred_succ_insertion_point {T : Trie α} {L : List (EulerTok (List (Option α)))}
    (hE : STEulerRep T L) {colors : EulerTok (List (Option α)) → Finset α}
    (hcol : ∀ t ∈ L, ∀ c, c ∈ colors t ↔ T.stIsMarked t.1 c)
    {u : List α} {c : α} (hu : u ∈ T.nodes) (hfresh : u ++ [c] ∉ T.nodes) :
    let X := backwardStr u
    let op₁ := listPred L colors (X, false) c
    let op₂ := listSucc L colors (X, false) c
    (op₁ = none ∧ op₂ = none ↔ ∀ z ∈ T.stNodes, ¬ T.stIsMarked z c) ∧
    (∀ x' ∈ T.stNodes, x' <+: X → x' ≠ X →
      (∃ z ∈ T.stNodes, T.stIsMarked z c ∧ lcp X z = x') →
      (∀ z ∈ T.stNodes, T.stIsMarked z c → lcp X z <+: x') →
      (match op₁, op₂ with
       | none, none => False
       | some t₁, none =>
           lcp X t₁.1 = x' ∧
           (∀ z_top ∈ T.stNodes, x' <+: z_top → T.stIsMarked z_top c →
             (∀ z ∈ T.stNodes, x' <+: z → T.stIsMarked z c → z_top <+: z) →
             ¬ T.stIsMarked x' c → t₁.1 = z_top)
       | none, some t₂ =>
           lcp X t₂.1 = x' ∧
           (∀ z_top ∈ T.stNodes, x' <+: z_top → T.stIsMarked z_top c →
             (∀ z ∈ T.stNodes, x' <+: z → T.stIsMarked z c → z_top <+: z) →
             ¬ T.stIsMarked x' c → t₂.1 = z_top)
       | some t₁, some t₂ =>
           let a₁ := lcp X t₁.1
           let a₂ := lcp X t₂.1
           (if a₂.length ≤ a₁.length then a₁ else a₂) = x' ∧
           (∀ z_top ∈ T.stNodes, x' <+: z_top → T.stIsMarked z_top c →
             (∀ z ∈ T.stNodes, x' <+: z → T.stIsMarked z c → z_top <+: z) →
             ¬ T.stIsMarked x' c →
             (if a₂.length ≤ a₁.length then t₁.1 else t₂.1) = z_top))) := by
  intro X op₁ op₂
  have hX_leaf : X ∈ T.stLeaves := Finset.mem_image.mpr ⟨u, hu, rfl⟩
  have hX_mem : X ∈ T.stNodes := T.stLeaves_subset_stNodes hX_leaf
  have hX_in : (X, false) ∈ L := (hE.mem_iff _).mpr hX_mem
  have hX_unmk : ¬ T.stIsMarked X c := fun hm ↦ by
    have hY : backwardStr (u ++ [c]) ∈ T.stNodes := by
      rw [backwardStr_append_singleton]; exact hm.2
    obtain ⟨yL, hyL, hYL⟩ := T.exists_leaf_prefix_of_mem_stNodes hY
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hyL
    exact hfresh ((backwardStr_prefix_iff.mp hYL) ▸ hw)
  have hno_iff : op₁ = none ∧ op₂ = none ↔ ∀ z ∈ T.stNodes, ¬ T.stIsMarked z c := by
    rw [listPred_eq_none_iff_beforeIn hE.nodup hX_in, listSucc_eq_none_iff_beforeIn hE.nodup hX_in]
    constructor
    · rintro ⟨h1, h2⟩ z hz hzm
      have hzf : (z, false) ∈ L := (hE.mem_iff _).mpr hz
      have hcolz : c ∈ colors (z, false) := (hcol _ hzf c).mpr hzm
      rcases beforeIn_trichotomy hzf hX_in with hb | heq | ha
      · exact h1 _ hzf hb hcolz
      · exact hX_unmk ((Prod.mk.inj heq).1 ▸ hzm)
      · exact h2 _ hzf ha hcolz
    · intro hno
      exact ⟨fun t ht _ hc ↦ hno t.1 ((hE.mem_iff t).mp ht) ((hcol t ht c).mp hc),
        fun t ht _ hc ↦ hno t.1 ((hE.mem_iff t).mp ht) ((hcol t ht c).mp hc)⟩
  refine ⟨hno_iff, fun x' hx'_mem hx'_pref hx'_ne ⟨z0, hz0_mem, hz0_mk, hz0_lcp⟩ hx'_max ↦ ?_⟩
  have hX_in_x' := hE.nested x' hx'_mem X hX_mem hx'_pref hx'_ne
  have h1_char : ∀ t₁, op₁ = some t₁ →
      t₁ ∈ L ∧ BeforeIn L t₁ (X, false) ∧ T.stIsMarked t₁.1 c ∧
      ∀ t ∈ L, BeforeIn L t (X, false) → T.stIsMarked t.1 c → t = t₁ ∨ BeforeIn L t t₁ := by
    intro t₁ h1
    obtain ⟨ht₁, hb, hc, hmax⟩ := (listPred_eq_some_iff_beforeIn hE.nodup hX_in colors c t₁).mp h1
    exact ⟨ht₁, hb, (hcol t₁ ht₁ c).mp hc,
      fun t ht hbt hct ↦ hmax t ht hbt ((hcol t ht c).mpr hct)⟩
  have h2_char : ∀ t₂, op₂ = some t₂ →
      t₂ ∈ L ∧ BeforeIn L (X, false) t₂ ∧ T.stIsMarked t₂.1 c ∧
      ∀ t ∈ L, BeforeIn L (X, false) t → T.stIsMarked t.1 c → t = t₂ ∨ BeforeIn L t₂ t := by
    intro t₂ h2
    obtain ⟨ht₂, hb, hc, hmin⟩ := (listSucc_eq_some_iff_beforeIn hE.nodup hX_in colors c t₂).mp h2
    exact ⟨ht₂, hb, (hcol t₂ ht₂ c).mp hc,
      fun t ht hbt hct ↦ hmin t ht hbt ((hcol t ht c).mpr hct)⟩
  -- Helper: either some c-marked token lies in [enter(x'), enter(X)) or in (enter(X), exit(x')].
  have hex_side :
      (∃ t ∈ L, T.stIsMarked t.1 c ∧ BeforeIn L t (X, false) ∧
        (t = (x', false) ∨ BeforeIn L (x', false) t)) ∨
      (∃ t ∈ L, T.stIsMarked t.1 c ∧ BeforeIn L (X, false) t ∧
        (t = (x', true) ∨ BeforeIn L t (x', true))) := by
    by_cases hzx' : z0 = x'
    · subst hzx'
      exact Or.inl ⟨(z0, false), (hE.mem_iff _).mpr hz0_mem, hz0_mk, hX_in_x'.1, Or.inl rfl⟩
    · have hx'z0 : x' <+: z0 := hz0_lcp ▸ lcp_prefix_right X z0
      have hz0_in_x' := hE.nested x' hx'_mem z0 hz0_mem hx'z0 (Ne.symm hzx')
      have hinc1 : ¬ z0 <+: X := fun h ↦ by
        have h1 : lcp X z0 = z0 := lcp_eq_right_of_prefix h
        exact hzx' (h1.symm.trans hz0_lcp)
      have hinc2 : ¬ X <+: z0 := fun h ↦ hx'_ne (hz0_lcp.symm.trans (lcp_eq_left_of_prefix h))
      rcases hE.disjoint z0 hz0_mem X hX_mem hinc1 hinc2 with hl | hr
      · exact Or.inl ⟨(z0, true), (hE.mem_iff _).mpr hz0_mem, hz0_mk, hl,
          Or.inr (hz0_in_x'.1.trans hE.nodup (hE.enter_before_exit z0 hz0_mem))⟩
      · exact Or.inr ⟨(z0, false), (hE.mem_iff _).mpr hz0_mem, hz0_mk,
          (hE.enter_before_exit X hX_mem).trans hE.nodup hr,
          Or.inr ((hE.enter_before_exit z0 hz0_mem).trans hE.nodup hz0_in_x'.2)⟩
  -- Helper: if `op₁ = some t₁` and a marked token is in `[enter(x'), enter(X))`, then `lcp X t₁.1 =
  -- x'`.
  have hleft_lcp : ∀ t₁, op₁ = some t₁ →
      (∃ t ∈ L, T.stIsMarked t.1 c ∧ BeforeIn L t (X, false) ∧
        (t = (x', false) ∨ BeforeIn L (x', false) t)) → lcp X t₁.1 = x' := by
    intro t₁ h1 ⟨t, ht, htm, hbt, hge⟩
    obtain ⟨ht₁, hbt₁, hmt₁, hmax₁⟩ := h1_char t₁ h1
    have ht₁_in : x' <+: t₁.1 := by
      have hlt_exit : BeforeIn L t₁ (x', true) := hbt₁.trans hE.nodup
        ((hE.enter_before_exit X hX_mem).trans hE.nodup hX_in_x'.2)
      rcases hmax₁ t ht hbt htm with rfl | htb
      · rcases hge with rfl | hgt
        · exact List.prefix_rfl
        · exact hE.prefix_of_between hx'_mem ht₁ hgt hlt_exit
      · have hgt : BeforeIn L (x', false) t₁ := by
          rcases hge with rfl | hgt'
          · exact htb
          · exact hgt'.trans hE.nodup htb
        exact hE.prefix_of_between hx'_mem ht₁ hgt hlt_exit
    have hge' : x' <+: lcp X t₁.1 := prefix_lcp_iff.mpr ⟨hx'_pref, ht₁_in⟩
    have hle' := hx'_max t₁.1 ((hE.mem_iff t₁).mp ht₁) hmt₁
    exact hle'.eq_of_length (le_antisymm hle'.length_le hge'.length_le)
  -- Symmetric helper for `op₂`.
  have hright_lcp : ∀ t₂, op₂ = some t₂ →
      (∃ t ∈ L, T.stIsMarked t.1 c ∧ BeforeIn L (X, false) t ∧
        (t = (x', true) ∨ BeforeIn L t (x', true))) → lcp X t₂.1 = x' := by
    intro t₂ h2 ⟨t, ht, htm, hbt, hle⟩
    obtain ⟨ht₂, hbt₂, hmt₂, hmin₂⟩ := h2_char t₂ h2
    have ht₂_in : x' <+: t₂.1 := by
      have hgt_enter : BeforeIn L (x', false) t₂ := hX_in_x'.1.trans hE.nodup hbt₂
      rcases hmin₂ t ht hbt htm with rfl | hbt'
      · rcases hle with rfl | hlt
        · exact List.prefix_rfl
        · exact hE.prefix_of_between hx'_mem ht₂ hgt_enter hlt
      · have hlt : BeforeIn L t₂ (x', true) := by
          rcases hle with rfl | hlt'
          · exact hbt'
          · exact hbt'.trans hE.nodup hlt'
        exact hE.prefix_of_between hx'_mem ht₂ hgt_enter hlt
    have hge' : x' <+: lcp X t₂.1 := prefix_lcp_iff.mpr ⟨hx'_pref, ht₂_in⟩
    have hle' := hx'_max t₂.1 ((hE.mem_iff t₂).mp ht₂) hmt₂
    exact hle'.eq_of_length (le_antisymm hle'.length_le hge'.length_le)
  -- Helper: when `¬ stIsMarked x' c`, `z_top` is disjoint from `X` and lies strictly on one side,
  -- forcing the winning token on that side to be `(z_top, true)` (left) or `(z_top, false)`
  -- (right)!
  have hztop_side : ∀ z_top ∈ T.stNodes, x' <+: z_top → T.stIsMarked z_top c →
      (∀ z ∈ T.stNodes, x' <+: z → T.stIsMarked z c → z_top <+: z) → ¬ T.stIsMarked x' c →
      (BeforeIn L (z_top, true) (X, false) ∧
        (∀ t₁, op₁ = some t₁ → t₁ = (z_top, true)) ∧
        (∀ t₂, op₂ = some t₂ → (lcp X t₂.1).length < x'.length)) ∨
      (BeforeIn L (X, true) (z_top, false) ∧
        (∀ t₂, op₂ = some t₂ → t₂ = (z_top, false)) ∧
        (∀ t₁, op₁ = some t₁ → (lcp X t₁.1).length < x'.length)) := by
    intro z_top hzt hxz hzt_mk hzt_min hnotmk
    have hzt_ne_x' : x' ≠ z_top := fun h ↦ hnotmk (h ▸ hzt_mk)
    have hzt_in_x' := hE.nested x' hx'_mem z_top hzt hxz hzt_ne_x'
    have hinc1 : ¬ z_top <+: X := fun h ↦ by
      have h1 : z_top <+: x' := (lcp_eq_right_of_prefix h) ▸ hx'_max z_top hzt hzt_mk
      exact hzt_ne_x' (hxz.eq_of_length (le_antisymm hxz.length_le h1.length_le))
    have hinc2 : ¬ X <+: z_top := fun h ↦ by
      have h1 : X <+: x' := (lcp_eq_left_of_prefix h) ▸ hx'_max z_top hzt hzt_mk
      exact hx'_ne (hx'_pref.eq_of_length (le_antisymm hx'_pref.length_le h1.length_le))
    rcases hE.disjoint z_top hzt X hX_mem hinc1 hinc2 with hleft | hright
    · left
      refine ⟨hleft, fun t₁ h1 ↦ ?_, fun t₂ h2 ↦ ?_⟩
      · obtain ⟨ht₁, hbt₁, hmt₁, hmax₁⟩ := h1_char t₁ h1
        have hzt_in : (z_top, true) ∈ L := (hE.mem_iff _).mpr hzt
        rcases hmax₁ (z_top, true) hzt_in hleft hzt_mk with hEq | hlt
        · exact hEq.symm
        · exfalso
          have h1' : BeforeIn L (x', false) t₁ :=
            (hzt_in_x'.1.trans hE.nodup (hE.enter_before_exit z_top hzt)).trans hE.nodup hlt
          have h2' : BeforeIn L t₁ (x', true) :=
            hbt₁.trans hE.nodup ((hE.enter_before_exit X hX_mem).trans hE.nodup hX_in_x'.2)
          have ht₁_x' := hE.prefix_of_between hx'_mem ht₁ h1' h2'
          have ht₁_zt := hzt_min t₁.1 ((hE.mem_iff t₁).mp ht₁) ht₁_x' hmt₁
          by_cases heq : t₁.1 = z_top
          · rcases t₁ with ⟨v, b⟩; dsimp only at heq; subst heq; cases b
            · exact BeforeIn.asymm hE.nodup (hE.enter_before_exit v hzt) hlt
            · exact BeforeIn.irrefl hE.nodup hlt
          · have hnest := hE.nested z_top hzt t₁.1 ((hE.mem_iff t₁).mp ht₁) ht₁_zt (Ne.symm heq)
            rcases t₁ with ⟨v, b⟩; cases b
            · exact BeforeIn.asymm hE.nodup hlt
                ((hE.enter_before_exit v ((hE.mem_iff _).mp ht₁)).trans hE.nodup hnest.2)
            · exact BeforeIn.asymm hE.nodup hlt hnest.2
      · obtain ⟨ht₂, hbt₂, hmt₂, _⟩ := h2_char t₂ h2
        have hle := hx'_max t₂.1 ((hE.mem_iff t₂).mp ht₂) hmt₂
        refine lt_of_le_of_ne hle.length_le (fun heq ↦ ?_)
        have hx'_t₂ : x' <+: t₂.1 := (hle.eq_of_length heq) ▸ lcp_prefix_right X t₂.1
        have hzt_t₂ := hzt_min t₂.1 ((hE.mem_iff t₂).mp ht₂) hx'_t₂ hmt₂
        have ht₂_le_zt : t₂ = (z_top, true) ∨ BeforeIn L t₂ (z_top, true) := by
          by_cases heq' : t₂.1 = z_top
          · rcases t₂ with ⟨v, b⟩; dsimp only at heq'; subst heq'; cases b
            · exact Or.inr (hE.enter_before_exit v hzt)
            · exact Or.inl rfl
          · have hnest := hE.nested z_top hzt t₂.1 ((hE.mem_iff t₂).mp ht₂) hzt_t₂ (Ne.symm heq')
            rcases t₂ with ⟨v, b⟩; cases b
            · exact Or.inr ((hE.enter_before_exit v ((hE.mem_iff _).mp ht₂)).trans hE.nodup hnest.2)
            · exact Or.inr hnest.2
        rcases ht₂_le_zt with rfl | hlt
        · exact BeforeIn.asymm hE.nodup hleft hbt₂
        · exact BeforeIn.asymm hE.nodup (hlt.trans hE.nodup hleft) hbt₂
    · right
      have hX_before_zt : BeforeIn L (X, false) (z_top, false) :=
        (hE.enter_before_exit X hX_mem).trans hE.nodup hright
      refine ⟨hright, fun t₂ h2 ↦ ?_, fun t₁ h1 ↦ ?_⟩
      · obtain ⟨ht₂, hbt₂, hmt₂, hmin₂⟩ := h2_char t₂ h2
        have hzt_in : (z_top, false) ∈ L := (hE.mem_iff _).mpr hzt
        rcases hmin₂ (z_top, false) hzt_in hX_before_zt hzt_mk with hEq | hlt
        · exact hEq.symm
        · exfalso
          have h1' : BeforeIn L (x', false) t₂ := hX_in_x'.1.trans hE.nodup hbt₂
          have h2' : BeforeIn L t₂ (x', true) :=
            hlt.trans hE.nodup ((hE.enter_before_exit z_top hzt).trans hE.nodup hzt_in_x'.2)
          have ht₂_x' := hE.prefix_of_between hx'_mem ht₂ h1' h2'
          have ht₂_zt := hzt_min t₂.1 ((hE.mem_iff t₂).mp ht₂) ht₂_x' hmt₂
          by_cases heq : t₂.1 = z_top
          · rcases t₂ with ⟨v, b⟩; dsimp only at heq; subst heq; cases b
            · exact BeforeIn.irrefl hE.nodup hlt
            · exact BeforeIn.asymm hE.nodup (hE.enter_before_exit v hzt) hlt
          · have hnest := hE.nested z_top hzt t₂.1 ((hE.mem_iff t₂).mp ht₂) ht₂_zt (Ne.symm heq)
            rcases t₂ with ⟨v, b⟩; cases b
            · exact BeforeIn.asymm hE.nodup hlt hnest.1
            · exact BeforeIn.asymm hE.nodup hlt
                (hnest.1.trans hE.nodup (hE.enter_before_exit v ((hE.mem_iff _).mp ht₂)))
      · obtain ⟨ht₁, hbt₁, hmt₁, _⟩ := h1_char t₁ h1
        have hle := hx'_max t₁.1 ((hE.mem_iff t₁).mp ht₁) hmt₁
        refine lt_of_le_of_ne hle.length_le (fun heq ↦ ?_)
        have hx'_t₁ : x' <+: t₁.1 := (hle.eq_of_length heq) ▸ lcp_prefix_right X t₁.1
        have hzt_t₁ := hzt_min t₁.1 ((hE.mem_iff t₁).mp ht₁) hx'_t₁ hmt₁
        have hzt_le_t₁ : t₁ = (z_top, false) ∨ BeforeIn L (z_top, false) t₁ := by
          by_cases heq' : t₁.1 = z_top
          · rcases t₁ with ⟨v, b⟩; dsimp only at heq'; subst heq'; cases b
            · exact Or.inl rfl
            · exact Or.inr (hE.enter_before_exit v hzt)
          · have hnest := hE.nested z_top hzt t₁.1 ((hE.mem_iff t₁).mp ht₁) hzt_t₁ (Ne.symm heq')
            rcases t₁ with ⟨v, b⟩; cases b
            · exact Or.inr hnest.1
            · exact Or.inr (hnest.1.trans hE.nodup (hE.enter_before_exit v ((hE.mem_iff _).mp ht₁)))
        rcases hzt_le_t₁ with rfl | hgt
        · exact BeforeIn.asymm hE.nodup hX_before_zt hbt₁
        · exact BeforeIn.asymm hE.nodup (hX_before_zt.trans hE.nodup hgt) hbt₁
  cases h1 : op₁ with
  | none =>
    cases h2 : op₂ with
    | none => exact hno_iff.mp ⟨h1, h2⟩ z0 hz0_mem hz0_mk
    | some t₂ =>
      have hside2 : ∃ t ∈ L, T.stIsMarked t.1 c ∧ BeforeIn L (X, false) t ∧
          (t = (x', true) ∨ BeforeIn L t (x', true)) := by
        rcases hex_side with ⟨t, ht, htm, hbt, _⟩ | hright
        · exfalso
          exact (listPred_eq_none_iff_beforeIn hE.nodup hX_in colors c).mp h1 t ht hbt
            ((hcol t ht c).mpr htm)
        · exact hright
      refine ⟨hright_lcp t₂ h2 hside2, fun z_top hzt hxz hzt_mk hzt_min hnotmk ↦ ?_⟩
      rcases hztop_side z_top hzt hxz hzt_mk hzt_min hnotmk with ⟨hleft, _, _⟩ | ⟨_, h2eq, _⟩
      · exfalso
        exact (listPred_eq_none_iff_beforeIn hE.nodup hX_in colors c).mp h1 (z_top, true)
          ((hE.mem_iff _).mpr hzt) hleft ((hcol _ ((hE.mem_iff _).mpr hzt) c).mpr hzt_mk)
      · exact congrArg Prod.fst (h2eq t₂ h2)
  | some t₁ =>
    cases h2 : op₂ with
    | none =>
      have hside1 : ∃ t ∈ L, T.stIsMarked t.1 c ∧ BeforeIn L t (X, false) ∧
          (t = (x', false) ∨ BeforeIn L (x', false) t) := by
        rcases hex_side with hleft | ⟨t, ht, htm, hbt, _⟩
        · exact hleft
        · exfalso
          exact (listSucc_eq_none_iff_beforeIn hE.nodup hX_in colors c).mp h2 t ht hbt
            ((hcol t ht c).mpr htm)
      refine ⟨hleft_lcp t₁ h1 hside1, fun z_top hzt hxz hzt_mk hzt_min hnotmk ↦ ?_⟩
      rcases hztop_side z_top hzt hxz hzt_mk hzt_min hnotmk with ⟨_, h1eq, _⟩ | ⟨hright, _, _⟩
      · exact congrArg Prod.fst (h1eq t₁ h1)
      · exfalso
        exact (listSucc_eq_none_iff_beforeIn hE.nodup hX_in colors c).mp h2 (z_top, false)
          ((hE.mem_iff _).mpr hzt) ((hE.enter_before_exit X hX_mem).trans hE.nodup hright)
          ((hcol _ ((hE.mem_iff _).mpr hzt) c).mpr hzt_mk)
    | some t₂ =>
      obtain ⟨ht₁, _, hmt₁, _⟩ := h1_char t₁ h1
      obtain ⟨ht₂, _, hmt₂, _⟩ := h2_char t₂ h2
      have hle₁ := (hx'_max t₁.1 ((hE.mem_iff t₁).mp ht₁) hmt₁).length_le
      have hle₂ := (hx'_max t₂.1 ((hE.mem_iff t₂).mp ht₂) hmt₂).length_le
      refine ⟨?_, fun z_top hzt hxz hzt_mk hzt_min hnotmk ↦ ?_⟩
      · rcases hex_side with hs1 | hs2
        · have heq1 := hleft_lcp t₁ h1 hs1
          have hge : (lcp X t₂.1).length ≤ (lcp X t₁.1).length := by rw [heq1]; exact hle₂
          rw [ite_eq_left hge, heq1]
        · have heq2 := hright_lcp t₂ h2 hs2
          by_cases hge : (lcp X t₂.1).length ≤ (lcp X t₁.1).length
          · rw [ite_eq_left hge]
            have h1' := hx'_max t₁.1 ((hE.mem_iff t₁).mp ht₁) hmt₁
            exact h1'.eq_of_length (le_antisymm h1'.length_le (by rw [heq2] at hge; exact hge))
          · rw [ite_eq_right hge, heq2]
      · rcases hztop_side z_top hzt hxz hzt_mk hzt_min hnotmk with
          ⟨hleft, h1eq, h2lt⟩ | ⟨hright, h2eq, h1lt⟩
        · have ht1_eq := h1eq t₁ h1
          have hl1 : lcp X t₁.1 = x' := by
            apply hleft_lcp t₁ h1
            refine ⟨(z_top, true), (hE.mem_iff _).mpr hzt, hzt_mk, hleft, ?_⟩
            have hzt_in_x' := hE.nested x' hx'_mem z_top hzt hxz (fun h ↦ hnotmk (h ▸ hzt_mk))
            exact Or.inr (hzt_in_x'.1.trans hE.nodup (hE.enter_before_exit z_top hzt))
          have hlt2 := h2lt t₂ h2
          rw [ite_eq_left (by rw [hl1]; omega), ht1_eq]
        · have ht2_eq := h2eq t₂ h2
          have hl2 : lcp X t₂.1 = x' := by
            apply hright_lcp t₂ h2
            refine ⟨(z_top, false), (hE.mem_iff _).mpr hzt, hzt_mk,
              (hE.enter_before_exit X hX_mem).trans hE.nodup hright, ?_⟩
            have hzt_in_x' := hE.nested x' hx'_mem z_top hzt hxz (fun h ↦ hnotmk (h ▸ hzt_mk))
            exact Or.inr ((hE.enter_before_exit z_top hzt).trans hE.nodup hzt_in_x'.2)
          have hlt1 := h1lt t₁ h1
          rw [ite_eq_right (by rw [hl2]; omega), ht2_eq]

end STEulerTheory

section STEulerPreservation

variable {α : Type} [DecidableEq α]

/-- Initial Euler tour of the single-node root trie `Trie.rootOnly` (`stNodes = {[], [none]}`). -/
@[expose] def stEulerInit : List (EulerTok (List (Option α))) :=
  [([], false), ([none], false), ([none], true), ([], true)]

omit [DecidableEq α] in
/-- The initial Euler tour has no duplicate tokens. -/
theorem stEulerInit_nodup : (stEulerInit (α := α)).Nodup := by
  simp [stEulerInit]

omit [DecidableEq α] in
/-- The initial Euler tour has length `4`. -/
@[simp] theorem stEulerInit_length : (stEulerInit (α := α)).length = 4 := rfl

/-- `Trie.rootOnly.stNodes = {[], [none]}`. -/
theorem root_stNodes : (Trie.rootOnly (α := α)).stNodes = {[], [none]} := by
  ext q
  simp only [Trie.stNodes_eq_insert_union, Trie.stLeaves_eq_image, Trie.rootOnly_nodes,
    Finset.image_singleton, backwardStr_nil, Finset.mem_insert, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro (rfl | rfl | ⟨⟨x, y⟩, ⟨rfl, rfl⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [lcp_self]; exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

/-- `stEulerInit` is a valid `STEulerRep` for `Trie.rootOnly`. -/
theorem stEulerRep_init : STEulerRep (Trie.rootOnly (α := α)) stEulerInit := by
  refine
    { nodup := by simp [stEulerInit]
      mem_iff := fun ⟨v, b⟩ ↦ by
        rw [root_stNodes]
        cases b <;> simp [stEulerInit, or_comm]
      enter_before_exit := fun v hv ↦ by
        rw [root_stNodes, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact ⟨0, 3, by simp [stEulerInit], by simp [stEulerInit], by omega, rfl, rfl⟩
        · exact ⟨1, 2, by simp [stEulerInit], by simp [stEulerInit], by omega, rfl, rfl⟩
      nested := fun u hu v hv huv hne ↦ by
        rw [root_stNodes, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl hne
        · exact ⟨⟨0, 1, by simp [stEulerInit], by simp [stEulerInit], by omega, rfl, rfl⟩,
            ⟨2, 3, by simp [stEulerInit], by simp [stEulerInit], by omega, rfl, rfl⟩⟩
        · simp at huv
        · exact absurd rfl hne
      disjoint := fun u hu v hv huv hvu ↦ by
        rw [root_stNodes, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd List.prefix_rfl huv
        · exact absurd List.nil_prefix huv
        · exact absurd List.nil_prefix hvu
        · exact absurd List.prefix_rfl huv }

/-- Inserting a fresh leaf `Y` immediately after `(p, false)` (where
`T'.stNodes = insert Y T.stNodes` and `p` is the parent of `Y` in `T'`) preserves `STEulerRep`. -/
theorem stEulerRep_insertLeaf {T T' : Trie α} {L : List (EulerTok (List (Option α)))}
    (hE : STEulerRep T L) {p Y : List (Option α)} (hp : p ∈ T.stNodes) (hY_not : Y ∉ T.stNodes)
    (hnodes' : T'.stNodes = insert Y T.stNodes) (hpY : p <+: Y)
    (hmax : ∀ q ∈ T.stNodes, q <+: Y → q <+: p) (hY_leaf : ∀ q ∈ T.stNodes, ¬ Y <+: q) :
    STEulerRep T' (insertAfterList (some (Y, false)) (Y, true)
      (insertAfterList (some (p, false)) (Y, false) L)) := by
  set L₁ := insertAfterList (some (p, false)) (Y, false) L
  set L₂ := insertAfterList (some (Y, false)) (Y, true) L₁
  have hp_in : (p, false) ∈ L := (hE.mem_iff _).mpr hp
  have hYf_not : (Y, false) ∉ L := fun h ↦ hY_not ((hE.mem_iff _).mp h)
  have hnd₁ : L₁.Nodup := nodup_insertAfterList hE.nodup hYf_not
  have hYf_in₁ : (Y, false) ∈ L₁ :=
    (mem_insertAfterList_iff (fun _ h ↦ Option.some.inj h ▸ hp_in)).mpr (Or.inl rfl)
  have hYt_not₁ : (Y, true) ∉ L₁ := by
    rw [mem_insertAfterList_iff (fun _ h ↦ Option.some.inj h ▸ hp_in)]
    rintro (h | h)
    · simp at h
    · exact hY_not ((hE.mem_iff _).mp h)
  have hnd₂ : L₂.Nodup := nodup_insertAfterList hnd₁ hYt_not₁
  have hsub1 : L.Sublist L₁ := sublist_insertAfterList _ _ L
  have hsub2 : L₁.Sublist L₂ := sublist_insertAfterList _ _ L₁
  have hsub : L.Sublist L₂ := hsub1.trans hsub2
  have hmem₂ : ∀ t, t ∈ L₂ ↔ t.1 ∈ T'.stNodes := fun t ↦ by
    rw [hnodes', Finset.mem_insert, mem_insertAfterList_iff (fun _ h ↦ Option.some.inj h ▸ hYf_in₁),
      mem_insertAfterList_iff (fun _ h ↦ Option.some.inj h ▸ hp_in), hE.mem_iff]
    rcases t with ⟨v, b⟩; cases b <;> simp
  have hbef_old : ∀ a b, a ∈ L → b ∈ L → (BeforeIn L₂ a b ↔ BeforeIn L a b) :=
    fun _ _ ha hb ↦ (beforeIn_iff_of_sublist hsub hnd₂ ha hb).symm
  have hbef_x_Yf : ∀ x ∈ L, BeforeIn L₂ x (Y, false) ↔ x = (p, false) ∨ BeforeIn L x (p, false) :=
    fun x hx ↦ by
      rw [← beforeIn_iff_of_sublist hsub2 hnd₂ (hsub1.subset hx) hYf_in₁,
        beforeIn_insertAfterList_left hE.nodup hp_in hYf_not hx]
  have hbef_Yf_x : ∀ x ∈ L, BeforeIn L₂ (Y, false) x ↔ BeforeIn L (p, false) x :=
    fun x hx ↦ by
      rw [← beforeIn_iff_of_sublist hsub2 hnd₂ hYf_in₁ (hsub1.subset hx),
        beforeIn_insertAfterList_right hE.nodup hp_in hYf_not hx]
  have hbef_x_Yt : ∀ x ∈ L, BeforeIn L₂ x (Y, true) ↔ x = (p, false) ∨ BeforeIn L x (p, false) :=
    fun x hx ↦ by
      rw [beforeIn_insertAfterList_left hnd₁ hYf_in₁ hYt_not₁ (hsub1.subset hx),
        beforeIn_insertAfterList_left hE.nodup hp_in hYf_not hx]
      have hne : x ≠ (Y, false) := fun h ↦ hYf_not (h ▸ hx)
      simp [hne]
  have hbef_Yt_x : ∀ x ∈ L, BeforeIn L₂ (Y, true) x ↔ BeforeIn L (p, false) x :=
    fun x hx ↦ by
      rw [beforeIn_insertAfterList_right hnd₁ hYf_in₁ hYt_not₁ (hsub1.subset hx),
        beforeIn_insertAfterList_right hE.nodup hp_in hYf_not hx]
  refine ⟨hnd₂, hmem₂, ?_, ?_, ?_⟩
  · intro v hv
    rw [hnodes', Finset.mem_insert] at hv
    rcases hv with rfl | hvT
    · exact (beforeIn_insertAfterList_left hnd₁ hYf_in₁ hYt_not₁ hYf_in₁).mpr (Or.inl rfl)
    · exact (hbef_old _ _ ((hE.mem_iff _).mpr hvT) ((hE.mem_iff _).mpr hvT)).mpr
        (hE.enter_before_exit v hvT)
  · intro u hu v hv huv hne
    rw [hnodes', Finset.mem_insert] at hu hv
    rcases hu with rfl | huT <;> rcases hv with rfl | hvT
    · exact absurd rfl hne
    · exact absurd huv (hY_leaf v hvT)
    · have hup : u <+: p := hmax u huT huv
      have huf : (u, false) ∈ L := (hE.mem_iff _).mpr huT
      have hut : (u, true) ∈ L := (hE.mem_iff _).mpr huT
      rw [hbef_x_Yf _ huf, hbef_Yt_x _ hut]
      by_cases hup_eq : u = p
      · subst hup_eq; exact ⟨Or.inl rfl, hE.enter_before_exit u hp⟩
      · have hn := hE.nested u huT p hp hup hup_eq
        exact ⟨Or.inr hn.1, (hE.enter_before_exit p hp).trans hE.nodup hn.2⟩
    · exact ⟨(hbef_old _ _ ((hE.mem_iff _).mpr huT) ((hE.mem_iff _).mpr hvT)).mpr
          (hE.nested u huT v hvT huv hne).1,
        (hbef_old _ _ ((hE.mem_iff _).mpr hvT) ((hE.mem_iff _).mpr huT)).mpr
          (hE.nested u huT v hvT huv hne).2⟩
  · intro u hu v hv huv hvu
    rw [hnodes', Finset.mem_insert] at hu hv
    rcases hu with rfl | huT <;> rcases hv with rfl | hvT
    · exact absurd List.prefix_rfl huv
    · have hvf : (v, false) ∈ L := (hE.mem_iff _).mpr hvT
      have hvt : (v, true) ∈ L := (hE.mem_iff _).mpr hvT
      rw [hbef_Yt_x _ hvf, hbef_x_Yf _ hvt]
      by_cases hvp : v <+: p
      · exact absurd (hvp.trans hpY) hvu
      · by_cases hpv : p <+: v
        · have hpne : p ≠ v := fun h ↦ hvp (h ▸ List.prefix_rfl)
          exact Or.inl (hE.nested p hp v hvT hpv hpne).1
        · rcases hE.disjoint p hp v hvT hpv hvp with h1 | h2
          · exact Or.inl ((hE.enter_before_exit p hp).trans hE.nodup h1)
          · exact Or.inr (Or.inr h2)
    · have huf : (u, false) ∈ L := (hE.mem_iff _).mpr huT
      have hut : (u, true) ∈ L := (hE.mem_iff _).mpr huT
      rw [hbef_x_Yf _ hut, hbef_Yt_x _ huf]
      by_cases hup : u <+: p
      · exact absurd (hup.trans hpY) huv
      · by_cases hpu : p <+: u
        · have hpne : p ≠ u := fun h ↦ hup (h ▸ List.prefix_rfl)
          exact Or.inr (hE.nested p hp u huT hpu hpne).1
        · rcases hE.disjoint p hp u huT hpu hup with h1 | h2
          · exact Or.inr ((hE.enter_before_exit p hp).trans hE.nodup h1)
          · exact Or.inl (Or.inr h2)
    · rcases hE.disjoint u huT v hvT huv hvu with h1 | h2
      · exact Or.inl ((hbef_old _ _ ((hE.mem_iff _).mpr huT) ((hE.mem_iff _).mpr hvT)).mpr h1)
      · exact Or.inr ((hbef_old _ _ ((hE.mem_iff _).mpr hvT) ((hE.mem_iff _).mpr huT)).mpr h2)

/-- Inserting a new internal node `y'` wrapping `[enter(w_top), exit(w_top)]` (inserting
`(y', false)` immediately after `prev`, the immediate predecessor of `(w_top, false)`, and
`(y', true)` immediately after `(w_top, true)`) produces a valid `STEulerRep` for
`insert y' T.stNodes`. -/
theorem stEulerRep_insertInternal {T : Trie α} {L : List (EulerTok (List (Option α)))}
    (hE : STEulerRep T L) {w_top y' : List (Option α)} {prev : EulerTok (List (Option α))}
    (hw : w_top ∈ T.stNodes) (hy'_not : y' ∉ T.stNodes) (hy'_w : y' <+: w_top)
    (hprev_in : prev ∈ L) (hprev_bef : BeforeIn L prev (w_top, false))
    (hprev_adj : ∀ t ∈ L, ¬ (BeforeIn L prev t ∧ BeforeIn L t (w_top, false)))
    (hno_between : ∀ q ∈ T.stNodes, (q <+: y' ↔ q <+: w_top ∧ q ≠ w_top) ∧
      (y' <+: q ↔ w_top <+: q)) :
    let L₁ := insertAfterList (some prev) (y', false) L
    let L₂ := insertAfterList (some (w_top, true)) (y', true) L₁
    L₂.Nodup ∧
    (∀ t, t ∈ L₂ ↔ t.1 ∈ insert y' T.stNodes) ∧
    (∀ v ∈ insert y' T.stNodes, BeforeIn L₂ (v, false) (v, true)) ∧
    (∀ u ∈ insert y' T.stNodes, ∀ v ∈ insert y' T.stNodes, u <+: v → u ≠ v →
      BeforeIn L₂ (u, false) (v, false) ∧ BeforeIn L₂ (v, true) (u, true)) ∧
    (∀ u ∈ insert y' T.stNodes, ∀ v ∈ insert y' T.stNodes, ¬ u <+: v → ¬ v <+: u →
      BeforeIn L₂ (u, true) (v, false) ∨ BeforeIn L₂ (v, true) (u, false)) := by
  intro L₁ L₂
  have hwf_in : (w_top, false) ∈ L := (hE.mem_iff _).mpr hw
  have hwt_in : (w_top, true) ∈ L := (hE.mem_iff _).mpr hw
  have hyf_not : (y', false) ∉ L := fun h ↦ hy'_not ((hE.mem_iff _).mp h)
  have hnd₁ : L₁.Nodup := nodup_insertAfterList hE.nodup hyf_not
  have hwt_in₁ : (w_top, true) ∈ L₁ := (sublist_insertAfterList _ _ L).subset hwt_in
  have hyt_not₁ : (y', true) ∉ L₁ := by
    rw [mem_insertAfterList_iff (fun _ h ↦ Option.some.inj h ▸ hprev_in)]
    rintro (h | h)
    · simp at h
    · exact hy'_not ((hE.mem_iff _).mp h)
  have hnd₂ : L₂.Nodup := nodup_insertAfterList hnd₁ hyt_not₁
  have hsub1 : L.Sublist L₁ := sublist_insertAfterList _ _ L
  have hsub2 : L₁.Sublist L₂ := sublist_insertAfterList _ _ L₁
  have hsub : L.Sublist L₂ := hsub1.trans hsub2
  have hyf_in₁ : (y', false) ∈ L₁ :=
    (mem_insertAfterList_iff (fun _ h ↦ Option.some.inj h ▸ hprev_in)).mpr (Or.inl rfl)
  have hmem₂ : ∀ t, t ∈ L₂ ↔ t.1 ∈ insert y' T.stNodes := fun t ↦ by
    rw [Finset.mem_insert, mem_insertAfterList_iff (fun _ h ↦ Option.some.inj h ▸ hwt_in₁),
      mem_insertAfterList_iff (fun _ h ↦ Option.some.inj h ▸ hprev_in), hE.mem_iff]
    rcases t with ⟨v, b⟩; cases b <;> simp
  have hbef_old : ∀ a b, a ∈ L → b ∈ L → (BeforeIn L₂ a b ↔ BeforeIn L a b) :=
    fun _ _ ha hb ↦ (beforeIn_iff_of_sublist hsub hnd₂ ha hb).symm
  -- Because `prev` is immediately before `(w_top, false)`, `BeforeIn L₂ x (y', false) ↔ BeforeIn L
  -- x (w_top, false)`!
  have hbef_x_yf : ∀ x ∈ L, BeforeIn L₂ x (y', false) ↔ BeforeIn L x (w_top, false) := fun x hx ↦ by
    rw [← beforeIn_iff_of_sublist hsub2 hnd₂ (hsub1.subset hx) hyf_in₁,
      beforeIn_insertAfterList_left hE.nodup hprev_in hyf_not hx]
    constructor
    · rintro (rfl | h)
      · exact hprev_bef
      · exact h.trans hE.nodup hprev_bef
    · intro h
      rcases beforeIn_trichotomy hx hprev_in with h1 | rfl | h2
      · exact Or.inr h1
      · exact Or.inl rfl
      · exact absurd ⟨h2, h⟩ (hprev_adj x hx)
  have hbef_yf_x : ∀ x ∈ L, BeforeIn L₂ (y', false) x ↔
    x = (w_top, false) ∨ BeforeIn L (w_top, false) x :=
    fun x hx ↦ by
      rw [← beforeIn_iff_of_sublist hsub2 hnd₂ hyf_in₁ (hsub1.subset hx),
        beforeIn_insertAfterList_right hE.nodup hprev_in hyf_not hx]
      constructor
      · intro h
        rcases beforeIn_trichotomy hwf_in hx with h1 | rfl | h2
        · exact Or.inr h1
        · exact Or.inl rfl
        · exact absurd ⟨h, h2⟩ (hprev_adj x hx)
      · rintro (rfl | h)
        · exact hprev_bef
        · exact hprev_bef.trans hE.nodup h
  have hbef_x_yt : ∀ x ∈ L, BeforeIn L₂ x (y', true) ↔
    x = (w_top, true) ∨ BeforeIn L x (w_top, true) :=
    fun x hx ↦ by
      rw [beforeIn_insertAfterList_left hnd₁ hwt_in₁ hyt_not₁ (hsub1.subset hx),
        beforeIn_iff_of_sublist hsub1 hnd₁ hx hwt_in]
  have hbef_yt_x : ∀ x ∈ L, BeforeIn L₂ (y', true) x ↔ BeforeIn L (w_top, true) x := fun x hx ↦ by
    rw [beforeIn_insertAfterList_right hnd₁ hwt_in₁ hyt_not₁ (hsub1.subset hx),
      beforeIn_iff_of_sublist hsub1 hnd₁ hwt_in hx]
  have hbef_yf_yt : BeforeIn L₂ (y', false) (y', true) := by
    rw [beforeIn_insertAfterList_left hnd₁ hwt_in₁ hyt_not₁ hyf_in₁]
    refine Or.inr ((beforeIn_insertAfterList_right hE.nodup hprev_in hyf_not hwt_in).mpr ?_)
    exact hprev_bef.trans hE.nodup (hE.enter_before_exit w_top hw)
  refine ⟨hnd₂, hmem₂, ?_, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hvT
    · exact hbef_yf_yt
    · exact (hbef_old _ _ ((hE.mem_iff _).mpr hvT) ((hE.mem_iff _).mpr hvT)).mpr
        (hE.enter_before_exit v hvT)
  · intro u hu v hv huv hne
    rcases Finset.mem_insert.mp hu with rfl | huT <;> rcases Finset.mem_insert.mp hv with rfl | hvT
    · exact absurd rfl hne
    · have hwp : w_top <+: v := (hno_between v hvT).2.mp huv
      have hvf : (v, false) ∈ L := (hE.mem_iff _).mpr hvT
      have hvt : (v, true) ∈ L := (hE.mem_iff _).mpr hvT
      rw [hbef_yf_x _ hvf, hbef_x_yt _ hvt]
      by_cases hvw : w_top = v
      · subst hvw; exact ⟨Or.inl rfl, Or.inl rfl⟩
      · have hn := hE.nested w_top hw v hvT hwp hvw
        exact ⟨Or.inr hn.1, Or.inr hn.2⟩
    · have huw := (hno_between u huT).1.mp huv
      have hn := hE.nested u huT w_top hw huw.1 huw.2
      exact ⟨(hbef_x_yf _ ((hE.mem_iff _).mpr huT)).mpr hn.1,
        (hbef_yt_x _ ((hE.mem_iff _).mpr huT)).mpr hn.2⟩
    · exact ⟨(hbef_old _ _ ((hE.mem_iff _).mpr huT) ((hE.mem_iff _).mpr hvT)).mpr
          (hE.nested u huT v hvT huv hne).1,
        (hbef_old _ _ ((hE.mem_iff _).mpr hvT) ((hE.mem_iff _).mpr huT)).mpr
          (hE.nested u huT v hvT huv hne).2⟩
  · intro u hu v hv huv hvu
    rcases Finset.mem_insert.mp hu with rfl | huT <;> rcases Finset.mem_insert.mp hv with rfl | hvT
    · exact absurd List.prefix_rfl huv
    · have hwv : ¬ w_top <+: v := fun h ↦ huv ((hno_between v hvT).2.mpr h)
      have hvw : ¬ v <+: w_top := fun h ↦ by
        by_cases heq : v = w_top
        · subst heq; exact huv hy'_w
        · exact hvu ((hno_between v hvT).1.mpr ⟨h, heq⟩)
      rcases hE.disjoint w_top hw v hvT hwv hvw with h1 | h2
      · exact Or.inl ((hbef_yt_x _ ((hE.mem_iff _).mpr hvT)).mpr h1)
      · exact Or.inr ((hbef_x_yf _ ((hE.mem_iff _).mpr hvT)).mpr h2)
    · have hwu : ¬ w_top <+: u := fun h ↦ hvu ((hno_between u huT).2.mpr h)
      have huw : ¬ u <+: w_top := fun h ↦ by
        by_cases heq : u = w_top
        · subst heq; exact hvu hy'_w
        · exact huv ((hno_between u huT).1.mpr ⟨h, heq⟩)
      rcases hE.disjoint w_top hw u huT hwu huw with h1 | h2
      · exact Or.inr ((hbef_yt_x _ ((hE.mem_iff _).mpr huT)).mpr h1)
      · exact Or.inl ((hbef_x_yf _ ((hE.mem_iff _).mpr huT)).mpr h2)
    · rcases hE.disjoint u huT v hvT huv hvu with h1 | h2
      · exact Or.inl ((hbef_old _ _ ((hE.mem_iff _).mpr huT) ((hE.mem_iff _).mpr hvT)).mpr h1)
      · exact Or.inr ((hbef_old _ _ ((hE.mem_iff _).mpr hvT) ((hE.mem_iff _).mpr huT)).mpr h2)

/-- Erasing both tokens `(v, false)` and `(v, true)` of a deleted or contracted node `v` preserves
`STEulerRep` whenever `T'.stNodes = T.stNodes.erase v` (or any subset formed by erasing nodes). -/
theorem stEulerRep_erase_node {T T' : Trie α} {L : List (EulerTok (List (Option α)))}
    (hE : STEulerRep T L) {v : List (Option α)} (hnodes' : T'.stNodes = T.stNodes.erase v) :
    STEulerRep T' ((L.erase (v, false)).erase (v, true)) := by
  set L' := (L.erase (v, false)).erase (v, true)
  have hsub : L'.Sublist L := (List.erase_sublist).trans (List.erase_sublist)
  have hnd' : L'.Nodup := (hE.nodup.erase _).erase _
  have hmem' : ∀ t, t ∈ L' ↔ t.1 ∈ T'.stNodes := fun t ↦ by
    rw [hnodes', Finset.mem_erase, List.Nodup.mem_erase_iff (hE.nodup.erase _),
      List.Nodup.mem_erase_iff hE.nodup, hE.mem_iff]
    rcases t with ⟨u, b⟩; cases b <;> simp
  have hbef : ∀ a b, a ∈ L' → b ∈ L' → (BeforeIn L' a b ↔ BeforeIn L a b) :=
    fun _ _ ha hb ↦ beforeIn_iff_of_sublist hsub hE.nodup ha hb
  refine ⟨hnd', hmem', fun u hu ↦ ?_, fun u hu w hw huw hne ↦ ?_, fun u hu w hw huw hwu ↦ ?_⟩
  · have huT := (Finset.mem_erase.mp (hnodes' ▸ hu)).2
    exact (hbef _ _ ((hmem' _).mpr hu) ((hmem' _).mpr hu)).mpr (hE.enter_before_exit u huT)
  · have huT := (Finset.mem_erase.mp (hnodes' ▸ hu)).2
    have hwT := (Finset.mem_erase.mp (hnodes' ▸ hw)).2
    exact ⟨(hbef _ _ ((hmem' _).mpr hu) ((hmem' _).mpr hw)).mpr (hE.nested u huT w hwT huw hne).1,
      (hbef _ _ ((hmem' _).mpr hw) ((hmem' _).mpr hu)).mpr (hE.nested u huT w hwT huw hne).2⟩
  · have huT := (Finset.mem_erase.mp (hnodes' ▸ hu)).2
    have hwT := (Finset.mem_erase.mp (hnodes' ▸ hw)).2
    rcases hE.disjoint u huT w hwT huw hwu with h1 | h2
    · exact Or.inl ((hbef _ _ ((hmem' _).mpr hu) ((hmem' _).mpr hw)).mpr h1)
    · exact Or.inr ((hbef _ _ ((hmem' _).mpr hw) ((hmem' _).mpr hu)).mpr h2)

/-- Combined `STEulerRep` preservation for Case B2 (`splitEdge` + `insertLeaf`). -/
theorem stEulerRep_splitAndInsert {T T' : Trie α} {L : List (EulerTok (List (Option α)))}
    (hE : STEulerRep T L) {w_top y' Y : List (Option α)} {prev : EulerTok (List (Option α))}
    (hw : w_top ∈ T.stNodes) (hy'_not : y' ∉ T.stNodes) (hY_not : Y ∉ T.stNodes)
    (hY_ne_y' : Y ≠ y') (hy'_w : y' <+: w_top) (hy'_Y : y' <+: Y)
    (hnodes' : T'.stNodes = insert Y (insert y' T.stNodes))
    (hprev_in : prev ∈ L) (hprev_bef : BeforeIn L prev (w_top, false))
    (hprev_adj : ∀ t ∈ L, ¬ (BeforeIn L prev t ∧ BeforeIn L t (w_top, false)))
    (hno_between : ∀ q ∈ T.stNodes, (q <+: y' ↔ q <+: w_top ∧ q ≠ w_top) ∧
      (y' <+: q ↔ w_top <+: q))
    (hmax_Y : ∀ q ∈ T.stNodes, q <+: Y → q <+: y')
    (hY_leaf : ∀ q ∈ T.stNodes, ¬ Y <+: q) :
    let L₁ := insertAfterList (some prev) (y', false) L
    let L₂ := insertAfterList (some (w_top, true)) (y', true) L₁
    let L₃ := insertAfterList (some (y', false)) (Y, false) L₂
    let L₄ := insertAfterList (some (Y, false)) (Y, true) L₃
    STEulerRep T' L₄ := by
  intro L₁ L₂ L₃ L₄
  obtain ⟨hnd₂, hmem₂, hent₂, hnest₂, hdisj₂⟩ :=
    stEulerRep_insertInternal hE hw hy'_not hy'_w hprev_in hprev_bef hprev_adj hno_between
  have hyf_in₂ : (y', false) ∈ L₂ := (hmem₂ _).mpr (Finset.mem_insert_self _ _)
  have hYf_not₂ : (Y, false) ∉ L₂ := fun h ↦ by
    rcases Finset.mem_insert.mp ((hmem₂ _).mp h) with h1 | h2
    · exact hY_ne_y' h1
    · exact hY_not h2
  have hnd₃ : L₃.Nodup := nodup_insertAfterList hnd₂ hYf_not₂
  have hYf_in₃ : (Y, false) ∈ L₃ :=
    (mem_insertAfterList_iff (fun _ h ↦ Option.some.inj h ▸ hyf_in₂)).mpr (Or.inl rfl)
  have hYt_not₃ : (Y, true) ∉ L₃ := by
    rw [mem_insertAfterList_iff (fun _ h ↦ Option.some.inj h ▸ hyf_in₂)]
    rintro (h | h)
    · simp at h
    · rcases Finset.mem_insert.mp ((hmem₂ _).mp h) with h1 | h2
      · exact hY_ne_y' h1
      · exact hY_not h2
  have hnd₄ : L₄.Nodup := nodup_insertAfterList hnd₃ hYt_not₃
  have hsub3 : L₂.Sublist L₃ := sublist_insertAfterList _ _ L₂
  have hsub4 : L₃.Sublist L₄ := sublist_insertAfterList _ _ L₃
  have hsub : L₂.Sublist L₄ := hsub3.trans hsub4
  have hmem₄ : ∀ t, t ∈ L₄ ↔ t.1 ∈ T'.stNodes := fun t ↦ by
    rw [hnodes', Finset.mem_insert,
      mem_insertAfterList_iff (fun _ h ↦ Option.some.inj h ▸ hYf_in₃),
      mem_insertAfterList_iff (fun _ h ↦ Option.some.inj h ▸ hyf_in₂), hmem₂]
    rcases t with ⟨v, b⟩; cases b <;> simp
  have hbef_old : ∀ a b, a ∈ L₂ → b ∈ L₂ → (BeforeIn L₄ a b ↔ BeforeIn L₂ a b) :=
    fun _ _ ha hb ↦ (beforeIn_iff_of_sublist hsub hnd₄ ha hb).symm
  have hbef_x_Yf : ∀ x ∈ L₂, BeforeIn L₄ x (Y, false) ↔
    x = (y', false) ∨ BeforeIn L₂ x (y', false) :=
    fun x hx ↦ by
      rw [← beforeIn_iff_of_sublist hsub4 hnd₄ (hsub3.subset hx) hYf_in₃,
        beforeIn_insertAfterList_left hnd₂ hyf_in₂ hYf_not₂ hx]
  have hbef_Yf_x : ∀ x ∈ L₂, BeforeIn L₄ (Y, false) x ↔ BeforeIn L₂ (y', false) x :=
    fun x hx ↦ by
      rw [← beforeIn_iff_of_sublist hsub4 hnd₄ hYf_in₃ (hsub3.subset hx),
        beforeIn_insertAfterList_right hnd₂ hyf_in₂ hYf_not₂ hx]
  have hbef_Yt_x : ∀ x ∈ L₂, BeforeIn L₄ (Y, true) x ↔ BeforeIn L₂ (y', false) x :=
    fun x hx ↦ by
      rw [beforeIn_insertAfterList_right hnd₃ hYf_in₃ hYt_not₃ (hsub3.subset hx),
        beforeIn_insertAfterList_right hnd₂ hyf_in₂ hYf_not₂ hx]
  have hY_not_y' : ¬ Y <+: y' := fun h ↦
    hY_ne_y' (h.eq_of_length (le_antisymm h.length_le hy'_Y.length_le))
  refine ⟨hnd₄, hmem₄, ?_, ?_, ?_⟩
  · intro v hv
    rw [hnodes', Finset.mem_insert] at hv
    rcases hv with rfl | hv₂
    · exact (beforeIn_insertAfterList_left hnd₃ hYf_in₃ hYt_not₃ hYf_in₃).mpr (Or.inl rfl)
    · exact (hbef_old _ _ ((hmem₂ _).mpr hv₂) ((hmem₂ _).mpr hv₂)).mpr (hent₂ v hv₂)
  · intro u hu v hv huv hne
    rw [hnodes', Finset.mem_insert] at hu hv
    rcases hu with rfl | hu₂ <;> rcases hv with rfl | hv₂
    · exact absurd rfl hne
    · rcases Finset.mem_insert.mp hv₂ with rfl | hvT
      · exact absurd huv hY_not_y'
      · exact absurd huv (hY_leaf v hvT)
    · have huy' : u <+: y' := by
        rcases Finset.mem_insert.mp hu₂ with rfl | huT
        · exact List.prefix_rfl
        · exact hmax_Y u huT huv
      rw [hbef_x_Yf _ ((hmem₂ _).mpr hu₂), hbef_Yt_x _ ((hmem₂ _).mpr hu₂)]
      by_cases hEq : u = y'
      · subst hEq; exact ⟨Or.inl rfl, hent₂ u (Finset.mem_insert_self _ _)⟩
      · have hn := hnest₂ u hu₂ y' (Finset.mem_insert_self _ _) huy' hEq
        exact ⟨Or.inr hn.1, (hent₂ y' (Finset.mem_insert_self _ _)).trans hnd₂ hn.2⟩
    · exact ⟨(hbef_old _ _ ((hmem₂ _).mpr hu₂) ((hmem₂ _).mpr hv₂)).mpr
          (hnest₂ u hu₂ v hv₂ huv hne).1,
        (hbef_old _ _ ((hmem₂ _).mpr hv₂) ((hmem₂ _).mpr hu₂)).mpr
          (hnest₂ u hu₂ v hv₂ huv hne).2⟩
  · intro u hu v hv huv hvu
    rw [hnodes', Finset.mem_insert] at hu hv
    rcases hu with rfl | hu₂ <;> rcases hv with rfl | hv₂
    · exact absurd List.prefix_rfl huv
    · rw [hbef_Yt_x _ ((hmem₂ _).mpr hv₂), hbef_x_Yf _ ((hmem₂ _).mpr hv₂)]
      by_cases hvy' : v <+: y'
      · exact absurd (hvy'.trans hy'_Y) hvu
      · by_cases hy'v : y' <+: v
        · have hne' : y' ≠ v := fun h ↦ hvy' (h ▸ List.prefix_rfl)
          exact Or.inl (hnest₂ y' (Finset.mem_insert_self _ _) v hv₂ hy'v hne').1
        · rcases hdisj₂ y' (Finset.mem_insert_self _ _) v hv₂ hy'v hvy' with h1 | h2
          · exact Or.inl ((hent₂ y' (Finset.mem_insert_self _ _)).trans hnd₂ h1)
          · exact Or.inr (Or.inr h2)
    · rw [hbef_x_Yf _ ((hmem₂ _).mpr hu₂), hbef_Yt_x _ ((hmem₂ _).mpr hu₂)]
      by_cases huy' : u <+: y'
      · exact absurd (huy'.trans hy'_Y) huv
      · by_cases hy'u : y' <+: u
        · have hne' : y' ≠ u := fun h ↦ huy' (h ▸ List.prefix_rfl)
          exact Or.inr (hnest₂ y' (Finset.mem_insert_self _ _) u hu₂ hy'u hne').1
        · rcases hdisj₂ y' (Finset.mem_insert_self _ _) u hu₂ hy'u huy' with h1 | h2
          · exact Or.inr ((hent₂ y' (Finset.mem_insert_self _ _)).trans hnd₂ h1)
          · exact Or.inl (Or.inr h2)
    · rcases hdisj₂ u hu₂ v hv₂ huv hvu with h1 | h2
      · exact Or.inl ((hbef_old _ _ ((hmem₂ _).mpr hu₂) ((hmem₂ _).mpr hv₂)).mpr h1)
      · exact Or.inr ((hbef_old _ _ ((hmem₂ _).mpr hv₂) ((hmem₂ _).mpr hu₂)).mpr h2)

/-- Combined `STEulerRep` preservation when deleting leaf `Y` and contracting its parent `y'`. -/
theorem stEulerRep_deleteAndContract {T T' : Trie α} {L : List (EulerTok (List (Option α)))}
    (hE : STEulerRep T L) {Y y' : List (Option α)}
    (hnodes' : T'.stNodes = (T.stNodes.erase Y).erase y') :
    STEulerRep T' ((((L.erase (Y, false)).erase (Y, true)).erase (y', false)).erase (y',
      true)) := by
  set L' := (((L.erase (Y, false)).erase (Y, true)).erase (y', false)).erase (y', true)
  have hsub : L'.Sublist L :=
    (((List.erase_sublist).trans List.erase_sublist).trans List.erase_sublist).trans
      List.erase_sublist
  have hnd' : L'.Nodup := (((hE.nodup.erase _).erase _).erase _).erase _
  have hmem' : ∀ t, t ∈ L' ↔ t.1 ∈ T'.stNodes := fun t ↦ by
    rw [hnodes', Finset.mem_erase, Finset.mem_erase,
      List.Nodup.mem_erase_iff (((hE.nodup.erase _).erase _).erase _),
      List.Nodup.mem_erase_iff ((hE.nodup.erase _).erase _),
      List.Nodup.mem_erase_iff (hE.nodup.erase _),
      List.Nodup.mem_erase_iff hE.nodup, hE.mem_iff]
    rcases t with ⟨u, b⟩; cases b <;> simp
  have hbef : ∀ a b, a ∈ L' → b ∈ L' → (BeforeIn L' a b ↔ BeforeIn L a b) :=
    fun _ _ ha hb ↦ beforeIn_iff_of_sublist hsub hE.nodup ha hb
  refine ⟨hnd', hmem', fun u hu ↦ ?_, fun u hu w hw huw hne ↦ ?_, fun u hu w hw huw hwu ↦ ?_⟩
  · have huT := (Finset.mem_erase.mp (Finset.mem_erase.mp (hnodes' ▸ hu)).2).2
    exact (hbef _ _ ((hmem' _).mpr hu) ((hmem' _).mpr hu)).mpr (hE.enter_before_exit u huT)
  · have huT := (Finset.mem_erase.mp (Finset.mem_erase.mp (hnodes' ▸ hu)).2).2
    have hwT := (Finset.mem_erase.mp (Finset.mem_erase.mp (hnodes' ▸ hw)).2).2
    exact ⟨(hbef _ _ ((hmem' _).mpr hu) ((hmem' _).mpr hw)).mpr (hE.nested u huT w hwT huw hne).1,
      (hbef _ _ ((hmem' _).mpr hw) ((hmem' _).mpr hu)).mpr (hE.nested u huT w hwT huw hne).2⟩
  · have huT := (Finset.mem_erase.mp (Finset.mem_erase.mp (hnodes' ▸ hu)).2).2
    have hwT := (Finset.mem_erase.mp (Finset.mem_erase.mp (hnodes' ▸ hw)).2).2
    rcases hE.disjoint u huT w hwT huw hwu with h1 | h2
    · exact Or.inl ((hbef _ _ ((hmem' _).mpr hu) ((hmem' _).mpr hw)).mpr h1)
    · exact Or.inr ((hbef _ _ ((hmem' _).mpr hw) ((hmem' _).mpr hu)).mpr h2)

end STEulerPreservation

end Papers.arxiv_2601_16485
