module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiharu Minematsu, Shunsuke Inenaga,
   "Efficient LCE Queries and Lexicographic Minimizers on Sliding Suffix Trees",
   arXiv:2607.00389, https://arxiv.org/abs/2607.00389. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00389.TokenLifecycle

/-!
# Phase 1 Leaf-Event Invariant Preservation (Algorithm 3)

Step-by-step mid-shift invariant preservation (`MidInv`) and handle-potential accounting across
`applyLeafEvents` (Algorithm 3 `alg:token-leaf-events`, `UpdateBPLinkedTree`) from Minematsu and
Inenaga, *Efficient LCE Queries and Lexicographic Minimizers on Sliding Suffix Trees*
(`arXiv:2607.00389`).

## Main definitions

* `MidInv`: intermediate invariant maintained across individual `LeafEvent`s during a shift.

## Main results

* `midInv_of_tokenInv`: steady-state `TokenInv` implies `MidInv` at the start of a shift.
* `applyLeafEvents_midInv`: every valid `LeafEvent` sequence preserves `MidInv`, leaves `occToken`
  unchanged, appends at most `events.length` entries to `repairList`, and pays at most
  `4 * events.length` amortized work under `totalHandles`.
-/

public section

namespace Papers.arxiv_2607_00389

/-- Intermediate invariant maintained across Phase 1 (`UpdateBPLinkedTree`), optionally exempting
a single handle `exempt` between `detachHandle` and `processHandle`. -/
structure MidInv {α : Type} [DecidableEq α] (d k : ℕ) (T : List α) (c : α)
    (exempt : Option ℕ) (st : TokenState α) : Prop where
  /-- All active token IDs are strictly below `st.nextTokenId`. -/
  tok_fresh : ∀ τ rec, st.tokenOf τ = some rec → τ < st.nextTokenId
  /-- `nodeToken` is a bijection between active frontier strings and active token IDs. -/
  nodeToken_iff : ∀ w τ, st.nodeToken w = some τ ↔
    ∃ rec, st.tokenOf τ = some rec ∧ rec.frontierKmer = w
  /-- Every live handle position lies in `[winStart d T, (T ++ [c]).length)`. -/
  handle_pos_bounds : ∀ h hr, st.handleOf h = some hr →
    winStart d T ≤ hr.pos ∧ hr.pos < (T ++ [c]).length
  /-- Distinct live handles sit at distinct stream positions. -/
  handle_pos_inj : ∀ h₁ h₂ hr₁ hr₂,
    st.handleOf h₁ = some hr₁ → st.handleOf h₂ = some hr₂ → hr₁.pos = hr₂.pos → h₁ = h₂
  /-- Attached handles belong to their token's `H(τ)` and match its frontier `k`-mer. -/
  handle_tok_sound : ∀ h hr τ, st.handleOf h = some hr → hr.token = some τ →
    ∃ rec, st.tokenOf τ = some rec ∧ h ∈ rec.handles ∧
      0 < k ∧ winStart d T ≤ hr.pos ∧ hr.pos + k ≤ (T ++ [c]).length ∧
      kmer (T ++ [c]) k hr.pos = rec.frontierKmer
  /-- Non-exempt live handles at surviving active positions remain attached to a token. -/
  surviving_attached : ∀ h hr, some h ≠ exempt → st.handleOf h = some hr →
    IsActiveKmerPos d k (T ++ [c]) hr.pos → hr.pos ≠ (T ++ [c]).length - k → hr.token.isSome
  /-- Token handle-set invariants during Phase 1 (`repHandle = none → τ ∈ repairList`). -/
  tok_handles_valid : ∀ τ rec, st.tokenOf τ = some rec →
    rec.handles.Nodup ∧
      (∀ h ∈ rec.handles, ∃ hr, st.handleOf h = some hr ∧ hr.token = some τ) ∧
      (∀ h, rec.repHandle = some h → h ∈ rec.handles) ∧
      (rec.repHandle = none → τ ∈ st.repairList)
  /-- Pre-shift active `k`-mer positions remain recorded in `occToken` and `occQueue`. -/
  occ_of_old : ∀ p, IsActiveKmerPos d k T p →
    ∃ τ rec, st.occToken p = some τ ∧ st.tokenOf τ = some rec ∧
      p ∈ rec.occQueue ∧ rec.frontierKmer = kmer T k p
  /-- `occToken` is `none` outside pre-shift active `k`-mer positions. -/
  occToken_none_of_old_inactive : ∀ p, ¬ IsActiveKmerPos d k T p → st.occToken p = none
  /-- Any active token created with empty `occQueue` in Phase 1 targets the newly valid position. -/
  tok_occ_valid : ∀ τ rec, st.tokenOf τ = some rec →
    rec.occQueue.Nodup ∧
      (∀ p ∈ rec.occQueue, IsActiveKmerPos d k T p ∧ st.occToken p = some τ ∧
        kmer T k p = rec.frontierKmer) ∧
      (rec.occQueue = [] →
        IsActiveKmerPos d k (T ++ [c]) ((T ++ [c]).length - k) ∧
          rec.frontierKmer = kmer (T ++ [c]) k ((T ++ [c]).length - k))

/-- Appending one character does not change any already-active `k`-mer. -/
theorem kmer_append_singleton_of_active {α : Type} {d k p : ℕ} {T : List α} {c : α}
    (hp : IsActiveKmerPos d k T p) : kmer (T ++ [c]) k p = kmer T k p := by
  have hp_le : p ≤ T.length := by have := hp.2.2; omega
  have hlen : k ≤ (T.drop p).length := by simp only [List.length_drop]; have := hp.2.2; omega
  rw [kmer_eq_take_drop, kmer_eq_take_drop, List.drop_append_of_le_length hp_le,
    List.take_append_of_le_length hlen]

/-- `winStart d T` is monotone under appending a character. -/
theorem winStart_le_append_singleton {α : Type} (d : ℕ) (T : List α) (c : α) :
    winStart d T ≤ winStart d (T ++ [c]) := by
  simp only [winStart_eq_sub, List.length_append, List.length_singleton]; omega

/-- Any active `k`-mer position in `T ++ [c]` other than the newly valid last position was already
active in `T`. -/
theorem active_old_of_active_new_ne {α : Type} {d k p : ℕ} {T : List α} {c : α}
    (hp : IsActiveKmerPos d k (T ++ [c]) p) (hne : p ≠ (T ++ [c]).length - k) :
    IsActiveKmerPos d k T p := by
  refine ⟨hp.1, le_trans (winStart_le_append_singleton d T c) hp.2.1, ?_⟩
  have hlen := hp.2.2
  simp only [List.length_append, List.length_singleton] at hlen hne
  omega

/-- If any active `k`-mer position exists in `T'`, then the rightmost position `T'.length - k` is
active. -/
theorem active_last_of_active {α : Type} {d k p : ℕ} {T' : List α}
    (hp : IsActiveKmerPos d k T' p) : IsActiveKmerPos d k T' (T'.length - k) := by
  refine ⟨hp.1, ?_, ?_⟩
  · have := hp.2.1; have := hp.2.2; omega
  · have := hp.2.2; omega

/-- Steady-state `TokenInv d k T st` establishes `MidInv d k T c none st` at the start of a
shift. -/
theorem midInv_of_tokenInv {α : Type} [DecidableEq α] {d k : ℕ} {T : List α} {c : α}
    {st : TokenState α} (hinv : TokenInv d k T st) : MidInv d k T c none st where
  tok_fresh := hinv.tok_fresh
  nodeToken_iff := hinv.nodeToken_iff
  handle_pos_bounds h hr hfh := by
    obtain ⟨hwin, hleaf⟩ := hinv.handle_is_leaf h hr hfh
    have hlt := hleaf.1
    simp only [length_currentWindow, winStart_eq_sub] at hlt hwin
    refine ⟨hwin, ?_⟩
    simp only [List.length_append, List.length_singleton]; omega
  handle_pos_inj := hinv.handle_pos_inj
  handle_tok_sound h hr τ hfh hhtok := by
    obtain ⟨rec, hτ, hh, hact, hkmer⟩ := hinv.handle_tok_sound h hr τ hfh hhtok
    refine ⟨rec, hτ, hh, hact.1, hact.2.1, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]; have := hact.2.2; omega
    · rw [kmer_append_singleton_of_active hact, hkmer]
  surviving_attached h hr _ hfh hact hne :=
    hinv.handle_attached_of_active h hr hfh (active_old_of_active_new_ne hact hne)
  tok_handles_valid τ rec hτ := by
    obtain ⟨hnod, hmem, h, hrep, hh⟩ := hinv.tok_handles_valid τ rec hτ
    exact ⟨hnod, hmem, fun h' h'eq => by rw [hrep] at h'eq; cases Option.some.inj h'eq; exact hh,
      fun hnone => by rw [hrep] at hnone; cases hnone⟩
  occ_of_old := hinv.occ_of_active
  occToken_none_of_old_inactive := hinv.occToken_none_of_inactive
  tok_occ_valid τ rec hτ := by
    obtain ⟨hnod, hne, hmem⟩ := hinv.tok_occ_valid τ rec hτ
    exact ⟨hnod, hmem, fun he => (hne he).elim⟩

private theorem detachHandle_midInv {α : Type} [DecidableEq α] {d k : ℕ} {T : List α} {c : α}
    {h : ℕ} {st : TokenState α} (hm : MidInv d k T c none st) :
    let r := detachHandle h st
    MidInv d k T c (some h) r.1 ∧
      (∀ hr, st.handleOf h = some hr → r.1.handleOf h = some { hr with token := none }) ∧
      (∀ x, x ≠ h → r.1.handleOf x = st.handleOf x) ∧
      r.1.occToken = st.occToken := by
  dsimp only
  cases hfh : st.handleOf h with
  | none =>
    rw [detachHandle_of_handleOf_none hfh]
    dsimp only
    refine ⟨?_, (fun _ h' => by cases h'), fun _ _ => rfl, rfl⟩
    exact { hm with surviving_attached := fun h' hr' _ => hm.surviving_attached h' hr' (by simp) }
  | some hr =>
    cases htok : hr.token with
    | none =>
      rw [detachHandle_of_token_none hfh htok]
      dsimp only
      refine ⟨?_, (fun hr' h' => by
        cases Option.some.inj h'; rw [hfh]; congr 1; ext <;> simp [htok]),
        fun _ _ => rfl, rfl⟩
      exact { hm with surviving_attached := fun h' hr' _ => hm.surviving_attached h' hr' (by simp) }
    | some τ =>
      obtain ⟨rec, hft, hh_mem, _, _, _, _⟩ := hm.handle_tok_sound h hr τ hfh htok
      rw [detachHandle_of_attached hfh htok hft]
      dsimp only
      obtain ⟨hnod, hmem, hrep_mem, hrep_none⟩ := hm.tok_handles_valid τ rec hft
      have hupdate_inv : ∀ (rep' : Option ℕ) (rl' : List ℕ),
          (∀ x, rep' = some x → x ∈ rec.handles.erase h) →
          (rep' = none → τ ∈ rl') →
          (∀ t, t ∈ st.repairList → t ∈ rl') →
          let st' : TokenState α :=
            { st with
              handleOf := Function.update st.handleOf h (some { hr with token := none })
              tokenOf := Function.update st.tokenOf τ
                (some { rec with handles := rec.handles.erase h, repHandle := rep' })
              repairList := rl' }
          MidInv d k T c (some h) st' ∧
            (∀ hr', some hr = some hr' → st'.handleOf h = some { hr' with token := none }) ∧
            (∀ x, x ≠ h → st'.handleOf x = st.handleOf x) ∧
            st'.occToken = st.occToken := by
        intro rep' rl' hrep'_mem hrep'_none hrl_sub
        dsimp only
        refine ⟨?_, fun hr' h' => by cases Option.some.inj h'; exact Function.update_self _ _ _,
          fun x hx => Function.update_of_ne hx _ _, rfl⟩
        refine
          { tok_fresh := fun t r ht => by
              dsimp only at ht
              by_cases htt : t = τ
              · subst t; exact hm.tok_fresh τ rec hft
              · rw [Function.update_of_ne htt] at ht; exact hm.tok_fresh t r ht
            nodeToken_iff := fun w t => by
              dsimp only; rw [hm.nodeToken_iff w t]
              by_cases htt : t = τ
              · subst t
                simp only [Function.update_self, hft, Option.some.injEq, exists_eq_left']
              · rw [Function.update_of_ne htt]
            handle_pos_bounds := fun x hrx hfx => by
              dsimp only at hfx
              by_cases hxh : x = h
              · subst x; rw [Function.update_self] at hfx; cases Option.some.inj hfx
                exact hm.handle_pos_bounds h hr hfh
              · rw [Function.update_of_ne hxh] at hfx; exact hm.handle_pos_bounds x hrx hfx
            handle_pos_inj := fun x₁ x₂ hr₁ hr₂ hf1 hf2 hpos => by
              dsimp only at hf1 hf2
              have getPos : ∀ x hrx,
                  Function.update st.handleOf h (some { hr with token := none }) x = some hrx →
                  ∃ hro, st.handleOf x = some hro ∧ hro.pos = hrx.pos := by
                intro x hrx hfx
                by_cases hxh : x = h
                · subst x; rw [Function.update_self] at hfx; cases Option.some.inj hfx
                  exact ⟨hr, hfh, rfl⟩
                · rw [Function.update_of_ne hxh] at hfx; exact ⟨hrx, hfx, rfl⟩
              obtain ⟨ho₁, hfo1, hp1⟩ := getPos x₁ hr₁ hf1
              obtain ⟨ho₂, hfo2, hp2⟩ := getPos x₂ hr₂ hf2
              exact hm.handle_pos_inj x₁ x₂ ho₁ ho₂ hfo1 hfo2 (hp1.trans (hpos.trans hp2.symm))
            handle_tok_sound := fun x hrx t hfx hxt => by
              dsimp only at hfx ⊢
              have hxh : x ≠ h := by
                intro heq; subst x; rw [Function.update_self] at hfx
                cases Option.some.inj hfx; simp at hxt
              rw [Function.update_of_ne hxh] at hfx
              obtain ⟨r, htr, hxr, hk, hw, hle, hkm⟩ := hm.handle_tok_sound x hrx t hfx hxt
              by_cases htt : t = τ
              · subst t
                rw [hft] at htr; cases Option.some.inj htr
                refine ⟨_, Function.update_self _ _ _,
                  (List.mem_erase_of_ne hxh).mpr hxr, hk, hw, hle, hkm⟩
              · exact ⟨r, by rw [Function.update_of_ne htt]; exact htr, hxr, hk, hw, hle, hkm⟩
            surviving_attached := fun x hrx hne hfx hact hne_last => by
              dsimp only at hfx
              have hxh : x ≠ h := fun heq => hne (congrArg some heq)
              rw [Function.update_of_ne hxh] at hfx
              exact hm.surviving_attached x hrx (by simp) hfx hact hne_last
            tok_handles_valid := fun t r ht => by
              dsimp only at ht ⊢
              by_cases htt : t = τ
              · subst t
                rw [Function.update_self] at ht; cases Option.some.inj ht
                refine ⟨hnod.erase h, ?_, hrep'_mem, hrep'_none⟩
                intro x hx
                have hxh : x ≠ h := fun heq => by
                  subst x; exact List.Nodup.not_mem_erase hnod hx
                obtain ⟨hrx, hfx, hxt⟩ := hmem x (List.mem_of_mem_erase hx)
                exact ⟨hrx, by rw [Function.update_of_ne hxh]; exact hfx, hxt⟩
              · rw [Function.update_of_ne htt] at ht
                obtain ⟨hn, hme, hrm, hrn⟩ := hm.tok_handles_valid t r ht
                refine ⟨hn, ?_, hrm, fun hnone => hrl_sub t (hrn hnone)⟩
                intro x hx
                obtain ⟨hrx, hfx, hxt⟩ := hme x hx
                have hxh : x ≠ h := fun heq => by
                  subst x; rw [hfh] at hfx; cases Option.some.inj hfx
                  rw [htok] at hxt; exact htt (Option.some.inj hxt.symm)
                exact ⟨hrx, by rw [Function.update_of_ne hxh]; exact hfx, hxt⟩
            occ_of_old := fun p hp => by
              dsimp only
              obtain ⟨t, r, ho, ht, hpq, hkm⟩ := hm.occ_of_old p hp
              by_cases htt : t = τ
              · subst t; rw [hft] at ht; cases Option.some.inj ht
                exact ⟨τ, _, ho, Function.update_self _ _ _, hpq, hkm⟩
              · exact ⟨t, r, ho, by rw [Function.update_of_ne htt]; exact ht, hpq, hkm⟩
            occToken_none_of_old_inactive := hm.occToken_none_of_old_inactive
            tok_occ_valid := fun t r ht => by
              dsimp only at ht
              by_cases htt : t = τ
              · subst t; rw [Function.update_self] at ht; cases Option.some.inj ht
                exact hm.tok_occ_valid τ rec hft
              · rw [Function.update_of_ne htt] at ht; exact hm.tok_occ_valid t r ht }
      split_ifs with hrep
      · cases hhs : rec.handles.erase h with
        | nil =>
          have hu := hupdate_inv none (τ :: st.repairList)
            (fun _ h' => by cases h') (fun _ => List.mem_cons_self)
            (fun _ ht => List.mem_cons_of_mem _ ht)
          dsimp only at hu ⊢
          rwa [hhs] at hu
        | cons h' hs' =>
          have hu := hupdate_inv (some h') st.repairList
            (fun x hx => by cases Option.some.inj hx; rw [hhs]; exact List.mem_cons_self)
            (fun h' => by cases h') (fun _ ht => ht)
          dsimp only at hu ⊢
          rwa [hhs] at hu
      · exact hupdate_inv rec.repHandle st.repairList
          (fun x hx => (List.mem_erase_of_ne (fun heq => hrep (by rw [← heq]; exact hx))).mpr
            (hrep_mem x hx))
          hrep_none (fun _ ht => ht)

private theorem locateFrontierNode_eq {α : Type} [DecidableEq α] {d k : ℕ} {T : List α} {c : α}
    {h pos : ℕ} {anchor : Option ℕ} {st : TokenState α}
    (hm : MidInv d k T c (some h) st)
    (hanc : ∀ h₀, anchor = some h₀ → h₀ ≠ h ∧ ∃ hr₀, st.handleOf h₀ = some hr₀ ∧
      IsActiveKmerPos d k (T ++ [c]) hr₀.pos ∧ IsActiveKmerPos d k (T ++ [c]) pos ∧
      kmer (T ++ [c]) k hr₀.pos = kmer (T ++ [c]) k pos ∧
      hr₀.pos ≠ (T ++ [c]).length - k) :
    locateFrontierNode (T ++ [c]) k pos anchor st = kmer (T ++ [c]) k pos := by
  cases anchor with
  | none => exact locateFrontierNode_none (T ++ [c]) k pos st
  | some h₀ =>
    obtain ⟨hne, hr₀, hfh₀, hact₀, _, hkeq, hnel⟩ := hanc h₀ rfl
    have his : hr₀.token.isSome :=
      hm.surviving_attached h₀ hr₀ (fun heq => hne (Option.some.inj heq)) hfh₀ hact₀ hnel
    cases htok : hr₀.token with
    | none => simp [htok] at his
    | some τ₀ =>
      obtain ⟨rec₀, hft₀, _, _, _, _, hkm₀⟩ := hm.handle_tok_sound h₀ hr₀ τ₀ hfh₀ htok
      rw [locateFrontierNode_some_attached hfh₀ htok hft₀, ← hkm₀, hkeq]

private theorem processHandle_midInv {α : Type} [DecidableEq α] {d k : ℕ} {T : List α} {c : α}
    {h : ℕ} {hr : HandleRec} {anchor : Option ℕ} {st : TokenState α}
    (hm : MidInv d k T c (some h) st)
    (hfh : st.handleOf h = some hr) (hnone : hr.token = none)
    (hanc : ∀ h₀, anchor = some h₀ → h₀ ≠ h ∧ ∃ hr₀, st.handleOf h₀ = some hr₀ ∧
      IsActiveKmerPos d k (T ++ [c]) hr₀.pos ∧ IsActiveKmerPos d k (T ++ [c]) hr.pos ∧
      kmer (T ++ [c]) k hr₀.pos = kmer (T ++ [c]) k hr.pos ∧
      hr₀.pos ≠ (T ++ [c]).length - k) :
    let r := processHandle d k (T ++ [c]) h anchor st
    MidInv d k T c none r.1 ∧ r.1.occToken = st.occToken ∧
      (IsActiveKmerPos d k (T ++ [c]) hr.pos →
        ∃ τ, r.2.1 = some τ ∧ r.1.handleOf h = some { hr with token := some τ }) := by
  dsimp only
  by_cases hact : IsActiveKmerPos d k (T ++ [c]) hr.pos
  · have hloc : locateFrontierNode (T ++ [c]) k hr.pos anchor st = kmer (T ++ [c]) k hr.pos :=
      locateFrontierNode_eq hm hanc
    cases hnt : st.nodeToken (kmer (T ++ [c]) k hr.pos) with
    | some τ =>
      obtain ⟨rec, hft, hkrec⟩ := (hm.nodeToken_iff _ _).mp hnt
      rw [processHandle_of_active_some hfh hact (by rwa [hloc]) hft]
      dsimp only
      obtain ⟨hnod, hmem, hrep_mem, hrep_none⟩ := hm.tok_handles_valid τ rec hft
      have hnotmem : h ∉ rec.handles := by
        intro hmem'
        obtain ⟨hr', hfh', htok'⟩ := hmem h hmem'
        rw [hfh] at hfh'; cases Option.some.inj hfh'
        rw [hnone] at htok'; cases htok'
      simp only [hnotmem, ↓reduceIte]
      refine ⟨?_, trivial, fun _ => ⟨τ, rfl, Function.update_self _ _ _⟩⟩
      refine
        { tok_fresh := fun t r ht => by
            dsimp only at ht
            by_cases htt : t = τ
            · subst t; exact hm.tok_fresh τ rec hft
            · rw [Function.update_of_ne htt] at ht; exact hm.tok_fresh t r ht
          nodeToken_iff := fun w t => by
            dsimp only; rw [hm.nodeToken_iff w t]
            by_cases htt : t = τ
            · subst t; simp only [Function.update_self, hft, Option.some.injEq, exists_eq_left']
            · rw [Function.update_of_ne htt]
          handle_pos_bounds := fun x hrx hfx => by
            dsimp only at hfx
            by_cases hxh : x = h
            · subst x; rw [Function.update_self] at hfx; cases Option.some.inj hfx
              exact hm.handle_pos_bounds h hr hfh
            · rw [Function.update_of_ne hxh] at hfx; exact hm.handle_pos_bounds x hrx hfx
          handle_pos_inj := fun x₁ x₂ hr₁ hr₂ hf1 hf2 hpos => by
            dsimp only at hf1 hf2
            have getPos : ∀ x hrx,
                Function.update st.handleOf h (some { hr with token := some τ }) x = some hrx →
                ∃ hro, st.handleOf x = some hro ∧ hro.pos = hrx.pos := by
              intro x hrx hfx
              by_cases hxh : x = h
              · subst x; rw [Function.update_self] at hfx; cases Option.some.inj hfx
                exact ⟨hr, hfh, rfl⟩
              · rw [Function.update_of_ne hxh] at hfx; exact ⟨hrx, hfx, rfl⟩
            obtain ⟨ho₁, hfo1, hp1⟩ := getPos x₁ hr₁ hf1
            obtain ⟨ho₂, hfo2, hp2⟩ := getPos x₂ hr₂ hf2
            exact hm.handle_pos_inj x₁ x₂ ho₁ ho₂ hfo1 hfo2 (hp1.trans (hpos.trans hp2.symm))
          handle_tok_sound := fun x hrx t hfx hxt => by
            dsimp only at hfx ⊢
            by_cases hxh : x = h
            · subst x; rw [Function.update_self] at hfx; cases Option.some.inj hfx
              cases Option.some.inj hxt
              exact ⟨_, Function.update_self _ _ _, List.mem_cons_self,
                hact.1, le_trans (winStart_le_append_singleton d T c) hact.2.1, hact.2.2,
                hkrec.symm⟩
            · rw [Function.update_of_ne hxh] at hfx
              obtain ⟨r, htr, hxr, hk, hw, hle, hkm⟩ := hm.handle_tok_sound x hrx t hfx hxt
              by_cases htt : t = τ
              · subst t; rw [hft] at htr; cases Option.some.inj htr
                exact ⟨_, Function.update_self _ _ _, List.mem_cons_of_mem _ hxr, hk, hw, hle, hkm⟩
              · exact ⟨r, by rw [Function.update_of_ne htt]; exact htr, hxr, hk, hw, hle, hkm⟩
          surviving_attached := fun x hrx _ hfx hactx hnel => by
            dsimp only at hfx
            by_cases hxh : x = h
            · subst x; rw [Function.update_self] at hfx; cases Option.some.inj hfx; rfl
            · rw [Function.update_of_ne hxh] at hfx
              exact hm.surviving_attached x hrx
                (fun heq => hxh (Option.some.inj heq)) hfx hactx hnel
          tok_handles_valid := fun t r ht => by
            dsimp only at ht ⊢
            by_cases htt : t = τ
            · subst t; rw [Function.update_self] at ht; cases Option.some.inj ht
              refine ⟨List.nodup_cons.mpr ⟨hnotmem, hnod⟩, ?_, ?_, ?_⟩
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hxt
                · exact ⟨_, Function.update_self _ _ _, rfl⟩
                · obtain ⟨hrx, hfx, htokx⟩ := hmem x hxt
                  have hxh : x ≠ h := fun heq => hnotmem (heq ▸ hxt)
                  exact ⟨hrx, by rw [Function.update_of_ne hxh]; exact hfx, htokx⟩
              · intro x hx
                cases hrep : rec.repHandle with
                | none => rw [hrep] at hx; cases Option.some.inj hx; exact List.mem_cons_self
                | some r₀ =>
                  rw [hrep] at hx; cases Option.some.inj hx
                  exact List.mem_cons_of_mem _ (hrep_mem x hrep)
              · intro hne_rep
                cases hrep : rec.repHandle <;> simp [hrep] at hne_rep
            · rw [Function.update_of_ne htt] at ht
              obtain ⟨hn, hme, hrm, hrn⟩ := hm.tok_handles_valid t r ht
              refine ⟨hn, ?_, hrm, hrn⟩
              intro x hx
              obtain ⟨hrx, hfx, hxt⟩ := hme x hx
              have hxh : x ≠ h := fun heq => by
                subst x; rw [hfh] at hfx; cases Option.some.inj hfx
                rw [hnone] at hxt; cases hxt
              exact ⟨hrx, by rw [Function.update_of_ne hxh]; exact hfx, hxt⟩
          occ_of_old := fun p hp => by
            dsimp only
            obtain ⟨t, r, ho, ht, hpq, hkm⟩ := hm.occ_of_old p hp
            by_cases htt : t = τ
            · subst t; rw [hft] at ht; cases Option.some.inj ht
              exact ⟨τ, _, ho, Function.update_self _ _ _, hpq, hkm⟩
            · exact ⟨t, r, ho, by rw [Function.update_of_ne htt]; exact ht, hpq, hkm⟩
          occToken_none_of_old_inactive := hm.occToken_none_of_old_inactive
          tok_occ_valid := fun t r ht => by
            dsimp only at ht
            by_cases htt : t = τ
            · subst t; rw [Function.update_self] at ht; cases Option.some.inj ht
              exact hm.tok_occ_valid τ rec hft
            · rw [Function.update_of_ne htt] at ht; exact hm.tok_occ_valid t r ht }
    | none =>
      rw [processHandle_of_active_none hfh hact (by rwa [hloc]), hloc]
      dsimp only
      have hpos_last : hr.pos = (T ++ [c]).length - k := by
        by_contra hne
        have hold := active_old_of_active_new_ne hact hne
        obtain ⟨τ₀, rec₀, _, hft₀, _, hkm₀⟩ := hm.occ_of_old hr.pos hold
        have hkm_eq : rec₀.frontierKmer = kmer (T ++ [c]) k hr.pos := by
          rw [hkm₀, kmer_append_singleton_of_active hold]
        have hsome := (hm.nodeToken_iff _ _).mpr ⟨rec₀, hft₀, hkm_eq⟩
        rw [hnt] at hsome; cases hsome
      have hfresh_none : st.tokenOf st.nextTokenId = none := by
        cases hft : st.tokenOf st.nextTokenId with
        | none => rfl
        | some r => exact absurd (hm.tok_fresh _ r hft) (lt_irrefl _)
      refine ⟨?_, rfl, fun _ => ⟨st.nextTokenId, rfl, Function.update_self _ _ _⟩⟩
      refine
        { tok_fresh := fun t r ht => by
            dsimp only at ht ⊢
            by_cases htt : t = st.nextTokenId
            · subst t; exact Nat.lt_succ_self _
            · rw [Function.update_of_ne htt] at ht
              exact Nat.lt_succ_of_lt (hm.tok_fresh t r ht)
          nodeToken_iff := fun w t => by
            dsimp only
            by_cases hw : w = kmer (T ++ [c]) k hr.pos
            · subst hw
              rw [Function.update_self]
              constructor
              · intro heq; cases Option.some.inj heq
                exact ⟨_, Function.update_self _ _ _, rfl⟩
              · rintro ⟨r, ht, hkr⟩
                by_cases htt : t = st.nextTokenId
                · subst t; rfl
                · rw [Function.update_of_ne htt] at ht
                  have hsome := (hm.nodeToken_iff _ _).mpr ⟨r, ht, hkr⟩
                  rw [hnt] at hsome; cases hsome
            · rw [Function.update_of_ne hw, hm.nodeToken_iff w t]
              constructor
              · rintro ⟨r, ht, hkr⟩
                have htt : t ≠ st.nextTokenId := fun heq => by
                  subst t; rw [hfresh_none] at ht; cases ht
                exact ⟨r, by rw [Function.update_of_ne htt]; exact ht, hkr⟩
              · rintro ⟨r, ht, hkr⟩
                by_cases htt : t = st.nextTokenId
                · subst t; rw [Function.update_self] at ht; cases Option.some.inj ht
                  exact (hw hkr.symm).elim
                · rw [Function.update_of_ne htt] at ht; exact ⟨r, ht, hkr⟩
          handle_pos_bounds := fun x hrx hfx => by
            dsimp only at hfx
            by_cases hxh : x = h
            · subst x; rw [Function.update_self] at hfx; cases Option.some.inj hfx
              exact hm.handle_pos_bounds h hr hfh
            · rw [Function.update_of_ne hxh] at hfx; exact hm.handle_pos_bounds x hrx hfx
          handle_pos_inj := fun x₁ x₂ hr₁ hr₂ hf1 hf2 hpos => by
            dsimp only at hf1 hf2
            have getPos : ∀ x hrx,
                Function.update st.handleOf h (some { hr with token := some st.nextTokenId }) x =
                  some hrx → ∃ hro, st.handleOf x = some hro ∧ hro.pos = hrx.pos := by
              intro x hrx hfx
              by_cases hxh : x = h
              · subst x; rw [Function.update_self] at hfx; cases Option.some.inj hfx
                exact ⟨hr, hfh, rfl⟩
              · rw [Function.update_of_ne hxh] at hfx; exact ⟨hrx, hfx, rfl⟩
            obtain ⟨ho₁, hfo1, hp1⟩ := getPos x₁ hr₁ hf1
            obtain ⟨ho₂, hfo2, hp2⟩ := getPos x₂ hr₂ hf2
            exact hm.handle_pos_inj x₁ x₂ ho₁ ho₂ hfo1 hfo2 (hp1.trans (hpos.trans hp2.symm))
          handle_tok_sound := fun x hrx t hfx hxt => by
            dsimp only at hfx ⊢
            by_cases hxh : x = h
            · subst x; rw [Function.update_self] at hfx; cases Option.some.inj hfx
              cases Option.some.inj hxt
              exact ⟨_, Function.update_self _ _ _, List.mem_singleton.mpr rfl,
                hact.1, le_trans (winStart_le_append_singleton d T c) hact.2.1, hact.2.2, rfl⟩
            · rw [Function.update_of_ne hxh] at hfx
              obtain ⟨r, htr, hxr, hk, hw, hle, hkm⟩ := hm.handle_tok_sound x hrx t hfx hxt
              have htt : t ≠ st.nextTokenId := fun heq => by
                subst t; rw [hfresh_none] at htr; cases htr
              exact ⟨r, by rw [Function.update_of_ne htt]; exact htr, hxr, hk, hw, hle, hkm⟩
          surviving_attached := fun x hrx _ hfx hactx hnel => by
            dsimp only at hfx
            by_cases hxh : x = h
            · subst x; rw [Function.update_self] at hfx; cases Option.some.inj hfx; rfl
            · rw [Function.update_of_ne hxh] at hfx
              exact hm.surviving_attached x hrx
                (fun heq => hxh (Option.some.inj heq)) hfx hactx hnel
          tok_handles_valid := fun t r ht => by
            dsimp only at ht ⊢
            by_cases htt : t = st.nextTokenId
            · subst t; rw [Function.update_self] at ht; cases Option.some.inj ht
              refine ⟨List.nodup_singleton h, ?_, ?_, fun h' => by cases h'⟩
              · intro x hx; rw [List.mem_singleton] at hx; subst x
                exact ⟨_, Function.update_self _ _ _, rfl⟩
              · intro x hx; cases Option.some.inj hx; exact List.mem_singleton.mpr rfl
            · rw [Function.update_of_ne htt] at ht
              obtain ⟨hn, hme, hrm, hrn⟩ := hm.tok_handles_valid t r ht
              refine ⟨hn, ?_, hrm, hrn⟩
              intro x hx
              obtain ⟨hrx, hfx, hxt⟩ := hme x hx
              have hxh : x ≠ h := fun heq => by
                subst x; rw [hfh] at hfx; cases Option.some.inj hfx
                rw [hnone] at hxt; cases hxt
              exact ⟨hrx, by rw [Function.update_of_ne hxh]; exact hfx, hxt⟩
          occ_of_old := fun p hp => by
            dsimp only
            obtain ⟨t, r, ho, ht, hpq, hkm⟩ := hm.occ_of_old p hp
            have htt : t ≠ st.nextTokenId := fun heq => by
              subst t; rw [hfresh_none] at ht; cases ht
            exact ⟨t, r, ho, by rw [Function.update_of_ne htt]; exact ht, hpq, hkm⟩
          occToken_none_of_old_inactive := hm.occToken_none_of_old_inactive
          tok_occ_valid := fun t r ht => by
            dsimp only at ht
            by_cases htt : t = st.nextTokenId
            · subst t; rw [Function.update_self] at ht; cases Option.some.inj ht
              exact ⟨List.nodup_nil, fun _ hp => by simp at hp,
                fun _ => ⟨hpos_last ▸ hact, by rw [hpos_last]⟩⟩
            · rw [Function.update_of_ne htt] at ht; exact hm.tok_occ_valid t r ht }
  · rw [processHandle_of_not_active hfh hact]
    refine ⟨?_, rfl, fun h' => (hact h').elim⟩
    have hupd_eq :
        Function.update st.handleOf h (some { hr with token := none }) = st.handleOf := by
      funext x
      by_cases hxh : x = h
      · subst x; rw [Function.update_self, hfh]; congr 1; ext <;> simp [hnone]
      · exact Function.update_of_ne hxh _ _
    dsimp only; rw [hupd_eq]
    exact { hm with
      surviving_attached := fun x hrx _ hfx hactx hnel => by
        by_cases hxh : x = h
        · subst x; rw [hfh] at hfx; cases Option.some.inj hfx; exact (hact hactx).elim
        · exact hm.surviving_attached x hrx (fun heq => hxh (Option.some.inj heq)) hfx hactx hnel }

private theorem applyLeafEvent_midInv {α : Type} [DecidableEq α] {d k : ℕ} {T : List α} {c : α}
    {st : TokenState α} {ev : LeafEvent}
    (hm : MidInv d k T c none st) (hev : ValidLeafEvent d k T c st ev) :
    let r := applyLeafEvent d k (T ++ [c]) ev st
    MidInv d k T c none r.1 ∧
      r.2 + totalHandles r.1 ≤ totalHandles st + 4 ∧
      r.1.repairList.length ≤ st.repairList.length + 1 ∧
      r.1.occToken = st.occToken := by
  cases ev with
  | delete h =>
    dsimp only
    rw [applyLeafEvent_delete]
    dsimp only
    have hdw := detachHandle_work h st hm.tok_fresh (fun hr τ rec hfh htok hft => by
      obtain ⟨r, hr_eq, hmem, _⟩ := hm.handle_tok_sound h hr τ hfh htok
      rw [hft] at hr_eq; cases Option.some.inj hr_eq; exact hmem)
    obtain ⟨hm1, h1h, h1ne, h1occ⟩ := detachHandle_midInv (h := h) hm
    set st₁ := (detachHandle h st).1
    have hnone_tok : ∀ τ rec, st₁.tokenOf τ = some rec → h ∉ rec.handles := by
      intro τ rec hft hmem
      obtain ⟨hr', hfh', htok'⟩ := (hm1.tok_handles_valid τ rec hft).2.1 h hmem
      obtain ⟨hr0, hfh0⟩ := hev
      rw [h1h hr0 hfh0] at hfh'; cases Option.some.inj hfh'; simp at htok'
    refine ⟨?_, ?_, hdw.2.1, h1occ⟩
    · exact
        { tok_fresh := hm1.tok_fresh
          nodeToken_iff := hm1.nodeToken_iff
          handle_pos_bounds := fun x hrx hfx => by
            dsimp only at hfx
            have hxh : x ≠ h := fun heq => by subst heq; simp at hfx
            rw [Function.update_of_ne hxh] at hfx; exact hm1.handle_pos_bounds x hrx hfx
          handle_pos_inj := fun x₁ x₂ hr₁ hr₂ hf1 hf2 hpos => by
            dsimp only at hf1 hf2
            have hx1 : x₁ ≠ h := fun heq => by subst heq; simp at hf1
            have hx2 : x₂ ≠ h := fun heq => by subst heq; simp at hf2
            rw [Function.update_of_ne hx1] at hf1; rw [Function.update_of_ne hx2] at hf2
            exact hm1.handle_pos_inj x₁ x₂ hr₁ hr₂ hf1 hf2 hpos
          handle_tok_sound := fun x hrx t hfx hxt => by
            dsimp only at hfx
            have hxh : x ≠ h := fun heq => by subst heq; simp at hfx
            rw [Function.update_of_ne hxh] at hfx; exact hm1.handle_tok_sound x hrx t hfx hxt
          surviving_attached := fun x hrx _ hfx hact hnel => by
            dsimp only at hfx
            have hxh : x ≠ h := fun heq => by subst heq; simp at hfx
            rw [Function.update_of_ne hxh] at hfx
            exact hm1.surviving_attached x hrx (fun heq => hxh (Option.some.inj heq)) hfx hact hnel
          tok_handles_valid := fun t r ht => by
            obtain ⟨hn, hme, hrm, hrn⟩ := hm1.tok_handles_valid t r ht
            refine ⟨hn, ?_, hrm, hrn⟩
            intro x hx
            have hxh : x ≠ h := fun heq => hnone_tok t r ht (heq ▸ hx)
            obtain ⟨hrx, hfx, hxt⟩ := hme x hx
            exact ⟨hrx, by dsimp only; rw [Function.update_of_ne hxh]; exact hfx, hxt⟩
          occ_of_old := hm1.occ_of_old
          occToken_none_of_old_inactive := hm1.occToken_none_of_old_inactive
          tok_occ_valid := hm1.tok_occ_valid }
    · have htot : totalHandles { st₁ with handleOf := Function.update st₁.handleOf h none } =
          totalHandles st₁ := rfl
      have hdw1 := hdw.1
      dsimp only [st₁] at htot ⊢
      omega
  | insert h pos anchor =>
    dsimp only
    rw [applyLeafEvent_insert]
    dsimp only
    obtain ⟨hnone_h, hwin_p, hleaf_p, hfresh_p, hanc⟩ := hev
    set st₁ : TokenState α :=
      { st with handleOf := Function.update st.handleOf h (some ⟨pos, none⟩) }
    have hpos_lt : pos < (T ++ [c]).length := by
      have hlt := hleaf_p.1
      simp only [length_currentWindow, winStart_eq_sub, List.length_append, List.length_singleton]
        at hlt hwin_p ⊢
      omega
    have hm1 : MidInv d k T c (some h) st₁ :=
      { tok_fresh := hm.tok_fresh
        nodeToken_iff := hm.nodeToken_iff
        handle_pos_bounds := fun x hrx hfx => by
          dsimp only [st₁] at hfx
          by_cases hxh : x = h
          · subst hxh; rw [Function.update_self] at hfx; cases Option.some.inj hfx
            exact ⟨le_trans (winStart_le_append_singleton d T c) hwin_p, hpos_lt⟩
          · rw [Function.update_of_ne hxh] at hfx; exact hm.handle_pos_bounds x hrx hfx
        handle_pos_inj := fun x₁ x₂ hr₁ hr₂ hf1 hf2 hpos => by
          dsimp only [st₁] at hf1 hf2
          by_cases hx1 : x₁ = h
          · subst x₁; rw [Function.update_self] at hf1; cases Option.some.inj hf1
            by_cases hx2 : x₂ = h
            · exact hx2.symm
            · rw [Function.update_of_ne hx2] at hf2
              exact (hfresh_p x₂ hr₂ hf2 hpos.symm).elim
          · by_cases hx2 : x₂ = h
            · subst x₂; rw [Function.update_self] at hf2; cases Option.some.inj hf2
              rw [Function.update_of_ne hx1] at hf1
              exact (hfresh_p x₁ hr₁ hf1 hpos).elim
            · rw [Function.update_of_ne hx1] at hf1; rw [Function.update_of_ne hx2] at hf2
              exact hm.handle_pos_inj x₁ x₂ hr₁ hr₂ hf1 hf2 hpos
        handle_tok_sound := fun x hrx t hfx hxt => by
          dsimp only [st₁] at hfx
          have hxh : x ≠ h := fun heq => by
            subst heq; rw [Function.update_self] at hfx; cases Option.some.inj hfx; simp at hxt
          rw [Function.update_of_ne hxh] at hfx; exact hm.handle_tok_sound x hrx t hfx hxt
        surviving_attached := fun x hrx hne hfx hact hnel => by
          dsimp only [st₁] at hfx
          have hxh : x ≠ h := fun heq => hne (congrArg some heq)
          rw [Function.update_of_ne hxh] at hfx
          exact hm.surviving_attached x hrx (by simp) hfx hact hnel
        tok_handles_valid := fun t r ht => by
          obtain ⟨hn, hme, hrm, hrn⟩ := hm.tok_handles_valid t r ht
          refine ⟨hn, ?_, hrm, hrn⟩
          intro x hx
          obtain ⟨hrx, hfx, hxt⟩ := hme x hx
          have hxh : x ≠ h := fun heq => by subst heq; rw [hnone_h] at hfx; cases hfx
          exact ⟨hrx, by dsimp only [st₁]; rw [Function.update_of_ne hxh]; exact hfx, hxt⟩
        occ_of_old := hm.occ_of_old
        occToken_none_of_old_inactive := hm.occToken_none_of_old_inactive
        tok_occ_valid := hm.tok_occ_valid }
    have hanc₁ : ∀ h₀, anchor = some h₀ → h₀ ≠ h ∧ ∃ hr₀, st₁.handleOf h₀ = some hr₀ ∧
        IsActiveKmerPos d k (T ++ [c]) hr₀.pos ∧ IsActiveKmerPos d k (T ++ [c]) pos ∧
        kmer (T ++ [c]) k hr₀.pos = kmer (T ++ [c]) k pos ∧ hr₀.pos ≠ (T ++ [c]).length - k := by
      intro h₀ ha
      obtain ⟨hr₀, hfh₀, rest⟩ := hanc h₀ ha
      have hne : h₀ ≠ h := fun heq => by subst heq; rw [hnone_h] at hfh₀; cases hfh₀
      exact ⟨hne, hr₀, by dsimp only [st₁]; rw [Function.update_of_ne hne]; exact hfh₀, rest⟩
    have hpw := processHandle_work d k (T ++ [c]) h anchor st₁ hm1.tok_fresh
    obtain ⟨hm2, h2occ, _⟩ := processHandle_midInv hm1 (hr := ⟨pos, none⟩)
      (Function.update_self _ _ _) rfl hanc₁
    refine ⟨hm2, ?_, ?_, h2occ⟩
    · have htot : totalHandles st₁ = totalHandles st := rfl
      have hpw1 := hpw.1
      change (processHandle d k (T ++ [c]) h anchor st₁).2.2 + 1 +
          totalHandles (processHandle d k (T ++ [c]) h anchor st₁).1 ≤ totalHandles st + 4
      omega
    · rw [hpw.2.1]; exact Nat.le_succ _
  | retarget h newPos anchor =>
    dsimp only
    rw [applyLeafEvent_retarget]
    dsimp only
    obtain ⟨⟨hr0, hfh0⟩, hwin_p, hleaf_p, hfresh_p, hanc⟩ := hev
    have hdw := detachHandle_work h st hm.tok_fresh (fun hr τ rec hfh htok hft => by
      obtain ⟨r, hr_eq, hmem, _⟩ := hm.handle_tok_sound h hr τ hfh htok
      rw [hft] at hr_eq; cases Option.some.inj hr_eq; exact hmem)
    obtain ⟨hm1, h1h, h1ne, h1occ⟩ := detachHandle_midInv (h := h) hm
    set st₁ := (detachHandle h st).1
    set st₂ : TokenState α :=
      { st₁ with handleOf := Function.update st₁.handleOf h (some ⟨newPos, none⟩) }
    have hpos_lt : newPos < (T ++ [c]).length := by
      have hlt := hleaf_p.1
      simp only [length_currentWindow, winStart_eq_sub, List.length_append, List.length_singleton]
        at hlt hwin_p ⊢
      omega
    have hnone_tok : ∀ τ rec, st₁.tokenOf τ = some rec → h ∉ rec.handles := by
      intro τ rec hft hmem
      obtain ⟨hr', hfh', htok'⟩ := (hm1.tok_handles_valid τ rec hft).2.1 h hmem
      rw [h1h hr0 hfh0] at hfh'; cases Option.some.inj hfh'; simp at htok'
    have hm2 : MidInv d k T c (some h) st₂ :=
      { tok_fresh := hm1.tok_fresh
        nodeToken_iff := hm1.nodeToken_iff
        handle_pos_bounds := fun x hrx hfx => by
          dsimp only [st₂] at hfx
          by_cases hxh : x = h
          · subst hxh; rw [Function.update_self] at hfx; cases Option.some.inj hfx
            exact ⟨le_trans (winStart_le_append_singleton d T c) hwin_p, hpos_lt⟩
          · rw [Function.update_of_ne hxh] at hfx; exact hm1.handle_pos_bounds x hrx hfx
        handle_pos_inj := fun x₁ x₂ hr₁ hr₂ hf1 hf2 hpos => by
          dsimp only [st₂] at hf1 hf2
          by_cases hx1 : x₁ = h
          · subst x₁; rw [Function.update_self] at hf1; cases Option.some.inj hf1
            by_cases hx2 : x₂ = h
            · exact hx2.symm
            · rw [Function.update_of_ne hx2] at hf2
              rw [h1ne x₂ hx2] at hf2
              exact (hfresh_p x₂ hr₂ hx2 hf2 hpos.symm).elim
          · by_cases hx2 : x₂ = h
            · subst x₂; rw [Function.update_self] at hf2; cases Option.some.inj hf2
              rw [Function.update_of_ne hx1] at hf1
              rw [h1ne x₁ hx1] at hf1
              exact (hfresh_p x₁ hr₁ hx1 hf1 hpos).elim
            · rw [Function.update_of_ne hx1] at hf1; rw [Function.update_of_ne hx2] at hf2
              exact hm1.handle_pos_inj x₁ x₂ hr₁ hr₂ hf1 hf2 hpos
        handle_tok_sound := fun x hrx t hfx hxt => by
          dsimp only [st₂] at hfx
          have hxh : x ≠ h := fun heq => by
            subst heq; rw [Function.update_self] at hfx; cases Option.some.inj hfx; simp at hxt
          rw [Function.update_of_ne hxh] at hfx; exact hm1.handle_tok_sound x hrx t hfx hxt
        surviving_attached := fun x hrx hne hfx hact hnel => by
          dsimp only [st₂] at hfx
          have hxh : x ≠ h := fun heq => hne (congrArg some heq)
          rw [Function.update_of_ne hxh] at hfx
          exact hm1.surviving_attached x hrx (fun heq => hxh (Option.some.inj heq)) hfx hact hnel
        tok_handles_valid := fun t r ht => by
          obtain ⟨hn, hme, hrm, hrn⟩ := hm1.tok_handles_valid t r ht
          refine ⟨hn, ?_, hrm, hrn⟩
          intro x hx
          have hxh : x ≠ h := fun heq => hnone_tok t r ht (heq ▸ hx)
          obtain ⟨hrx, hfx, hxt⟩ := hme x hx
          exact ⟨hrx, by dsimp only [st₂]; rw [Function.update_of_ne hxh]; exact hfx, hxt⟩
        occ_of_old := hm1.occ_of_old
        occToken_none_of_old_inactive := hm1.occToken_none_of_old_inactive
        tok_occ_valid := hm1.tok_occ_valid }
    have hanc₂ : ∀ h₀, anchor = some h₀ → h₀ ≠ h ∧ ∃ hr₀, st₂.handleOf h₀ = some hr₀ ∧
        IsActiveKmerPos d k (T ++ [c]) hr₀.pos ∧ IsActiveKmerPos d k (T ++ [c]) newPos ∧
        kmer (T ++ [c]) k hr₀.pos = kmer (T ++ [c]) k newPos ∧ hr₀.pos ≠ (T ++ [c]).length - k := by
      intro h₀ ha
      obtain ⟨hne, hr₀, hfh₀, rest⟩ := hanc h₀ ha
      exact ⟨hne, hr₀, by
        dsimp only [st₂]; rw [Function.update_of_ne hne, h1ne h₀ hne]; exact hfh₀, rest⟩
    have hpw := processHandle_work d k (T ++ [c]) h anchor st₂ hm2.tok_fresh
    obtain ⟨hm3, h3occ, _⟩ := processHandle_midInv hm2 (hr := ⟨newPos, none⟩)
      (Function.update_self _ _ _) rfl hanc₂
    refine ⟨hm3, ?_, ?_, h3occ.trans h1occ⟩
    · have htot : totalHandles st₂ = totalHandles (detachHandle h st).1 := rfl
      have hdw1 := hdw.1; have hpw1 := hpw.1
      change (detachHandle h st).2 + (processHandle d k (T ++ [c]) h anchor st₂).2.2 + 1 +
          totalHandles (processHandle d k (T ++ [c]) h anchor st₂).1 ≤ totalHandles st + 4
      omega
    · rw [hpw.2.1]; exact hdw.2.1

/-- **Phase 1 batch preservation (`UpdateBPLinkedTree` / Algorithm 3)**:
every valid `LeafEvent` sequence preserves `MidInv`, leaves `occToken` unchanged, adds at most
`events.length` entries to `repairList`, and pays at most `4 * events.length` amortized work under
`totalHandles`. -/
theorem applyLeafEvents_midInv {α : Type} [DecidableEq α] {d k : ℕ} {T : List α} {c : α} :
    ∀ (events : List LeafEvent) {st : TokenState α},
      MidInv d k T c none st → ValidLeafEventSeq d k T c st events →
      let r := applyLeafEvents d k (T ++ [c]) events st
      MidInv d k T c none r.1 ∧
        r.2 + totalHandles r.1 ≤ totalHandles st + 4 * events.length ∧
        r.1.repairList.length ≤ st.repairList.length + events.length ∧
        r.1.occToken = st.occToken
  | [], st, hm, _ => ⟨hm, by simp [applyLeafEvents_nil], by simp [applyLeafEvents_nil], rfl⟩
  | ev :: rest, st, hm, ⟨hev, hrest⟩ => by
    dsimp only
    rw [applyLeafEvents_cons]
    dsimp only
    obtain ⟨hm1, hw1, hrl1, hocc1⟩ := applyLeafEvent_midInv hm hev
    obtain ⟨hm2, hw2, hrl2, hocc2⟩ := applyLeafEvents_midInv rest hm1 hrest
    exact ⟨hm2, by simp only [List.length_cons]; omega,
      by simp only [List.length_cons]; omega, hocc2.trans hocc1⟩


end Papers.arxiv_2607_00389
