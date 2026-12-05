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
public import Papers.arxiv_2607_00389.TokenLifecyclePhase1

/-!
# Full Shift Preservation and Amortized Work for the Token Lifecycle

Phases 2–4 (`DeleteOccurrence`, `RepairRepresentatives`, `GetToken`, `InsertOccurrence`) and full
shift-preservation / amortized-work certification (`tokenShiftStep_inv`) for Algorithms 2–5 and
Lemma 7 (`lem:token-lifecycle`) from Minematsu and Inenaga, *Efficient LCE Queries and
Lexicographic Minimizers on Sliding Suffix Trees* (`arXiv:2607.00389`).

## Main results

* `tokenShiftStep_inv`: `tokenShiftStep` preserves `TokenInv` across every `ValidShiftBatch`,
  maintains strict key persistence (`st'.occToken p = st.occToken p`) for surviving active
  `k`-mer positions, and pays amortized work `w + totalHandles st' ≤ totalHandles st + 6 + 6 *
  events.length`.
-/

public section

namespace Papers.arxiv_2607_00389

/-! ## Post-deletion invariant (Phases 2 & 3: `DeleteOccurrence` and `RepairRepresentatives`) -/

/-- Invariant holding after `DeleteOccurrence` (Phase 2) and throughout `RepairRepresentatives`
(Phase 3): live handles match active leaves of `T'`, and `occToken`/`occQueue` match the surviving
active `k`-mer positions (`IsActiveKmerPos d k T' x ∧ x ≠ T'.length - k`). The optional
`exemptEmpty` token allows a single dying token to have `occQueue = []` immediately before
`deleteToken` removes it. -/
private structure PostDelInv {α : Type} [DecidableEq α] (d k : ℕ) (T : List α) (c : α)
    (pending : List ℕ) (exemptEmpty : Option ℕ) (st : TokenState α) : Prop where
  tok_fresh : ∀ τ rec, st.tokenOf τ = some rec → τ < st.nextTokenId
  nodeToken_iff : ∀ w τ, st.nodeToken w = some τ ↔
    ∃ rec, st.tokenOf τ = some rec ∧ rec.frontierKmer = w
  handle_is_leaf : ∀ h hr, st.handleOf h = some hr →
    winStart d (T ++ [c]) ≤ hr.pos ∧
    IsLeafRepresented (currentWindow d (T ++ [c])) (hr.pos - winStart d (T ++ [c]))
  leaf_has_handle : ∀ p, winStart d (T ++ [c]) ≤ p →
    IsLeafRepresented (currentWindow d (T ++ [c])) (p - winStart d (T ++ [c])) →
    ∃ h hr, st.handleOf h = some hr ∧ hr.pos = p
  handle_pos_inj : ∀ h₁ h₂ hr₁ hr₂,
    st.handleOf h₁ = some hr₁ → st.handleOf h₂ = some hr₂ → hr₁.pos = hr₂.pos → h₁ = h₂
  handle_tok_sound : ∀ h hr τ, st.handleOf h = some hr → hr.token = some τ →
    ∃ rec, st.tokenOf τ = some rec ∧ h ∈ rec.handles ∧
      IsActiveKmerPos d k (T ++ [c]) hr.pos ∧ kmer (T ++ [c]) k hr.pos = rec.frontierKmer
  surviving_attached : ∀ h hr, st.handleOf h = some hr →
    IsActiveKmerPos d k (T ++ [c]) hr.pos → hr.pos ≠ (T ++ [c]).length - k → hr.token.isSome
  tok_handles_valid : ∀ τ rec, st.tokenOf τ = some rec →
    rec.handles.Nodup ∧
      (∀ h ∈ rec.handles, ∃ hr, st.handleOf h = some hr ∧ hr.token = some τ) ∧
      (∀ h, rec.repHandle = some h → h ∈ rec.handles) ∧
      (rec.repHandle = none → τ ∈ pending)
  occ_of_surviving : ∀ p, IsActiveKmerPos d k (T ++ [c]) p → p ≠ (T ++ [c]).length - k →
    ∃ τ rec, st.occToken p = some τ ∧ st.tokenOf τ = some rec ∧
      p ∈ rec.occQueue ∧ rec.frontierKmer = kmer (T ++ [c]) k p
  occToken_none_of_not_surviving : ∀ p,
    ¬ (IsActiveKmerPos d k (T ++ [c]) p ∧ p ≠ (T ++ [c]).length - k) → st.occToken p = none
  tok_occ_valid : ∀ τ rec, st.tokenOf τ = some rec →
    rec.occQueue.Nodup ∧
      (∀ p ∈ rec.occQueue, IsActiveKmerPos d k (T ++ [c]) p ∧ p ≠ (T ++ [c]).length - k ∧
        st.occToken p = some τ ∧ kmer (T ++ [c]) k p = rec.frontierKmer) ∧
      (rec.occQueue = [] → some τ = exemptEmpty ∨
        (IsActiveKmerPos d k (T ++ [c]) ((T ++ [c]).length - k) ∧
          rec.frontierKmer = kmer (T ++ [c]) k ((T ++ [c]).length - k)))

private theorem deleteToken_postDelInv {α : Type} [DecidableEq α] {d k : ℕ} {T : List α} {c : α}
    {pending : List ℕ} {ex : Option ℕ} {τ : ℕ} {rec : TokenRec α} {st : TokenState α}
    (hp : PostDelInv d k T c pending ex st)
    (hex : ex = none ∨ ex = some τ)
    (hft : st.tokenOf τ = some rec) (hempty : rec.occQueue = []) :
    let r := deleteToken τ st
    PostDelInv d k T c pending none r.1 ∧
      (∀ x, (r.1.handleOf x).map HandleRec.pos = (st.handleOf x).map HandleRec.pos) ∧
      r.1.occToken = st.occToken := by
  dsimp only
  rw [deleteToken_of_some hft]
  dsimp only
  have hmem_last : ∀ h ∈ rec.handles, ∀ hr, st.handleOf h = some hr →
      hr.pos = (T ++ [c]).length - k := by
    intro h hh hr hfh
    by_contra hne
    obtain ⟨hr', hfh', htok'⟩ := (hp.tok_handles_valid τ rec hft).2.1 h hh
    rw [hfh] at hfh'; cases Option.some.inj hfh'
    obtain ⟨rec', hτ', _, hact, hkm⟩ := hp.handle_tok_sound h hr τ hfh htok'
    rw [hft] at hτ'; cases Option.some.inj hτ'
    obtain ⟨τ₀, rec₀, _, hft₀, hq₀, hkm₀⟩ := hp.occ_of_surviving hr.pos hact hne
    have hτeq : τ₀ = τ := by
      have hn1 := (hp.nodeToken_iff _ _).mpr ⟨rec₀, hft₀, hkm₀⟩
      have hn2 := (hp.nodeToken_iff _ _).mpr ⟨rec, hft, hkm.symm⟩
      exact Option.some.inj (hn1.symm.trans hn2)
    subst hτeq; rw [hft] at hft₀; cases Option.some.inj hft₀
    rw [hempty] at hq₀; simp at hq₀
  have hpos_eq : ∀ x,
      (clearHandleTokens rec.handles st.handleOf x).map HandleRec.pos =
        (st.handleOf x).map HandleRec.pos :=
    clearHandleTokens_pos rec.handles st.handleOf
  refine ⟨?_, hpos_eq, rfl⟩
  refine
    { tok_fresh := fun t r ht => by
        dsimp only at ht
        by_cases htt : t = τ
        · subst t; simp at ht
        · rw [Function.update_of_ne htt] at ht; exact hp.tok_fresh t r ht
      nodeToken_iff := fun w t => by
        dsimp only
        by_cases hw : w = rec.frontierKmer
        · subst hw; rw [Function.update_self]
          refine ⟨(fun h' => by cases h'), ?_⟩
          rintro ⟨r, ht, hkr⟩
          by_cases htt : t = τ
          · subst t; simp at ht
          · rw [Function.update_of_ne htt] at ht
            have h1 := (hp.nodeToken_iff _ _).mpr ⟨r, ht, hkr⟩
            have h2 := (hp.nodeToken_iff _ _).mpr ⟨rec, hft, rfl⟩
            exact absurd (Option.some.inj (h1.symm.trans h2)) htt
        · rw [Function.update_of_ne hw, hp.nodeToken_iff w t]
          constructor
          · rintro ⟨r, ht, hkr⟩
            have htt : t ≠ τ := fun heq => by
              subst t; rw [hft] at ht; cases Option.some.inj ht; exact hw hkr.symm
            exact ⟨r, by rw [Function.update_of_ne htt]; exact ht, hkr⟩
          · rintro ⟨r, ht, hkr⟩
            by_cases htt : t = τ
            · subst t; simp at ht
            · rw [Function.update_of_ne htt] at ht; exact ⟨r, ht, hkr⟩
      handle_is_leaf := fun h hr hfh => by
        dsimp only at hfh
        have hm := hpos_eq h
        rw [hfh] at hm
        cases hfo : st.handleOf h with
        | none => rw [hfo] at hm; simp at hm
        | some hro =>
          rw [hfo] at hm; simp only [Option.map_some, Option.some.injEq] at hm
          rw [hm]; exact hp.handle_is_leaf h hro hfo
      leaf_has_handle := fun p hwin hleaf => by
        dsimp only
        obtain ⟨h, hro, hfo, hpo⟩ := hp.leaf_has_handle p hwin hleaf
        have hm := hpos_eq h; rw [hfo] at hm
        cases hfn : clearHandleTokens rec.handles st.handleOf h with
        | none => rw [hfn] at hm; simp at hm
        | some hrn =>
          rw [hfn] at hm; simp only [Option.map_some, Option.some.injEq] at hm
          exact ⟨h, hrn, hfn, hm.trans hpo⟩
      handle_pos_inj := fun h₁ h₂ hr₁ hr₂ hf1 hf2 hpeq => by
        dsimp only at hf1 hf2
        have getO : ∀ h hr, clearHandleTokens rec.handles st.handleOf h = some hr →
            ∃ hro, st.handleOf h = some hro ∧ hro.pos = hr.pos := by
          intro h hr hfn
          have hm := hpos_eq h; rw [hfn] at hm
          cases hfo : st.handleOf h with
          | none => rw [hfo] at hm; simp at hm
          | some hro =>
            rw [hfo] at hm; simp only [Option.map_some, Option.some.injEq] at hm
            exact ⟨hro, rfl, hm.symm⟩
        obtain ⟨ho1, hfo1, hp1⟩ := getO h₁ hr₁ hf1
        obtain ⟨ho2, hfo2, hp2⟩ := getO h₂ hr₂ hf2
        exact hp.handle_pos_inj h₁ h₂ ho1 ho2 hfo1 hfo2 (hp1.trans (hpeq.trans hp2.symm))
      handle_tok_sound := fun h hr t hfh htok => by
        dsimp only at hfh ⊢
        have hnotmem : h ∉ rec.handles := by
          intro hh
          cases hfo : st.handleOf h with
          | none => rw [clearHandleTokens_none _ _ _ hfo] at hfh; cases hfh
          | some hro =>
            rw [clearHandleTokens_mem _ _ _ hro hfo hh] at hfh
            cases Option.some.inj hfh; simp at htok
        rw [clearHandleTokens_not_mem _ _ _ hnotmem] at hfh
        obtain ⟨r, htr, hhr, hact, hkm⟩ := hp.handle_tok_sound h hr t hfh htok
        have htt : t ≠ τ := fun heq => by
          subst t; rw [hft] at htr; cases Option.some.inj htr; exact hnotmem hhr
        exact ⟨r, by rw [Function.update_of_ne htt]; exact htr, hhr, hact, hkm⟩
      surviving_attached := fun h hr hfh hact hnel => by
        dsimp only at hfh
        cases hfo : st.handleOf h with
        | none => rw [clearHandleTokens_none _ _ _ hfo] at hfh; cases hfh
        | some hro =>
          by_cases hh : h ∈ rec.handles
          · rw [clearHandleTokens_mem _ _ _ hro hfo hh] at hfh
            cases Option.some.inj hfh
            exact (hnel (hmem_last h hh hro hfo)).elim
          · rw [clearHandleTokens_not_mem _ _ _ hh, hfo] at hfh
            cases Option.some.inj hfh
            exact hp.surviving_attached h hr hfo hact hnel
      tok_handles_valid := fun t r ht => by
        dsimp only at ht ⊢
        by_cases htt : t = τ
        · subst t; simp at ht
        · rw [Function.update_of_ne htt] at ht
          obtain ⟨hn, hme, hrm, hrn⟩ := hp.tok_handles_valid t r ht
          refine ⟨hn, ?_, hrm, hrn⟩
          intro h hh
          obtain ⟨hr, hfo, htok⟩ := hme h hh
          have hnotmem : h ∉ rec.handles := fun hmem => by
            obtain ⟨hr', hfo', htok'⟩ := (hp.tok_handles_valid τ rec hft).2.1 h hmem
            rw [hfo] at hfo'; cases Option.some.inj hfo'
            rw [htok] at htok'; exact htt (Option.some.inj htok')
          exact ⟨hr, by rw [clearHandleTokens_not_mem _ _ _ hnotmem]; exact hfo, htok⟩
      occ_of_surviving := fun p hact hnel => by
        dsimp only
        obtain ⟨t, r, ho, ht, hpq, hkm⟩ := hp.occ_of_surviving p hact hnel
        have htt : t ≠ τ := fun heq => by
          subst t; rw [hft] at ht; cases Option.some.inj ht; rw [hempty] at hpq; simp at hpq
        exact ⟨t, r, ho, by rw [Function.update_of_ne htt]; exact ht, hpq, hkm⟩
      occToken_none_of_not_surviving := hp.occToken_none_of_not_surviving
      tok_occ_valid := fun t r ht => by
        dsimp only at ht
        by_cases htt : t = τ
        · subst t; simp at ht
        · rw [Function.update_of_ne htt] at ht
          obtain ⟨hn, hme, hne⟩ := hp.tok_occ_valid t r ht
          refine ⟨hn, hme, fun he => ?_⟩
          rcases hne he with heq | hlast
          · rcases hex with rfl | rfl
            · cases heq
            · exact absurd (Option.some.inj heq) htt
          · exact Or.inr hlast }

private theorem deleteOccurrence_phase2 {α : Type} [DecidableEq α] {d k : ℕ} {T : List α} {c : α}
    {st₁ : TokenState α} (hm : MidInv d k T c none st₁)
    (hleaf_all : ∀ h hr, st₁.handleOf h = some hr →
      winStart d (T ++ [c]) ≤ hr.pos ∧
      IsLeafRepresented (currentWindow d (T ++ [c])) (hr.pos - winStart d (T ++ [c])))
    (hhas_all : ∀ p, winStart d (T ++ [c]) ≤ p →
      IsLeafRepresented (currentWindow d (T ++ [c])) (p - winStart d (T ++ [c])) →
      ∃ h hr, st₁.handleOf h = some hr ∧ hr.pos = p) :
    let st₂w :=
      if winStart d T < winStart d (T ++ [c]) ∧ IsActiveKmerPos d k T (winStart d T) then
        deleteOccurrence (winStart d T) st₁
      else (st₁, 0)
    PostDelInv d k T c st₂w.1.repairList none st₂w.1 ∧
      st₂w.2 + totalHandles st₂w.1 ≤ totalHandles st₁ + 2 ∧
      st₂w.1.repairList = st₁.repairList ∧
      (∀ x, (st₂w.1.handleOf x).map HandleRec.pos = (st₁.handleOf x).map HandleRec.pos) ∧
      (∀ p, IsActiveKmerPos d k T p → IsActiveKmerPos d k (T ++ [c]) p →
        st₂w.1.occToken p = st₁.occToken p) := by
  dsimp only
  have hsurv_iff : ∀ p, (IsActiveKmerPos d k (T ++ [c]) p ∧ p ≠ (T ++ [c]).length - k) ↔
      (IsActiveKmerPos d k T p ∧ winStart d (T ++ [c]) ≤ p) := by
    intro p
    constructor
    · rintro ⟨hact, hne⟩; exact ⟨active_old_of_active_new_ne hact hne, hact.2.1⟩
    · rintro ⟨hold, hwin⟩
      refine ⟨⟨hold.1, hwin, ?_⟩, ?_⟩
      · simp only [List.length_append, List.length_singleton]; have := hold.2.2; omega
      · simp only [List.length_append, List.length_singleton]
        have := hold.1; have := hold.2.2; omega
  have hwin_step : winStart d (T ++ [c]) ≤ winStart d T + 1 := by
    simp only [winStart_eq_sub, List.length_append, List.length_singleton]; omega
  split_ifs with hexp
  · set q := winStart d T
    obtain ⟨τ, rec, hoq, hft, hq_mem, hq_km⟩ := hm.occ_of_old q hexp.2
    have hq_not_surv : ∀ p, IsActiveKmerPos d k (T ++ [c]) p → p ≠ q := by
      intro p hp heq; subst heq; have := hp.2.1; omega
    have hsurv_ne_q : ∀ p, (IsActiveKmerPos d k (T ++ [c]) p ∧ p ≠ (T ++ [c]).length - k) ↔
        (IsActiveKmerPos d k T p ∧ p ≠ q) := by
      intro p
      rw [hsurv_iff p]
      constructor
      · rintro ⟨hold, hwin⟩; exact ⟨hold, by omega⟩
      · rintro ⟨hold, hne⟩; have := hold.2.1; exact ⟨hold, by omega⟩
    rw [deleteOccurrence_of_some hoq hft]
    dsimp only
    set st_o : TokenState α := { st₁ with occToken := Function.update st₁.occToken q none }
    set q' := rec.occQueue.erase q
    set st_u : TokenState α :=
      { st_o with tokenOf := Function.update st_o.tokenOf τ (some { rec with occQueue := q' }) }
    obtain ⟨hnod_q, hmem_q, _⟩ := hm.tok_occ_valid τ rec hft
    have hpost_u : PostDelInv d k T c st₁.repairList (some τ) st_u :=
      { tok_fresh := fun t r ht => by
          by_cases htt : t = τ
          · subst t; exact hm.tok_fresh τ rec hft
          · dsimp only [st_u, st_o] at ht; rw [Function.update_of_ne htt] at ht
            exact hm.tok_fresh t r ht
        nodeToken_iff := fun w t => by
          dsimp only [st_u, st_o]; rw [hm.nodeToken_iff w t]
          by_cases htt : t = τ
          · subst t; simp only [Function.update_self, hft, Option.some.injEq, exists_eq_left']
          · rw [Function.update_of_ne htt]
        handle_is_leaf := hleaf_all
        leaf_has_handle := hhas_all
        handle_pos_inj := hm.handle_pos_inj
        handle_tok_sound := fun h hr t hfh htok => by
          obtain ⟨r, htr, hhr, hk, _, hle, hkm⟩ := hm.handle_tok_sound h hr t hfh htok
          obtain ⟨hwin, _⟩ := hleaf_all h hr hfh
          by_cases htt : t = τ
          · subst t; rw [hft] at htr; cases Option.some.inj htr
            exact ⟨_, Function.update_self _ _ _, hhr, ⟨hk, hwin, hle⟩, hkm⟩
          · exact ⟨r, by dsimp only [st_u, st_o]; rw [Function.update_of_ne htt]; exact htr,
              hhr, ⟨hk, hwin, hle⟩, hkm⟩
        surviving_attached := fun h hr => hm.surviving_attached h hr (by simp)
        tok_handles_valid := fun t r ht => by
          by_cases htt : t = τ
          · subst t; dsimp only [st_u] at ht; rw [Function.update_self] at ht
            cases Option.some.inj ht; exact hm.tok_handles_valid τ rec hft
          · dsimp only [st_u, st_o] at ht; rw [Function.update_of_ne htt] at ht
            exact hm.tok_handles_valid t r ht
        occ_of_surviving := fun p hact hnel => by
          obtain ⟨hold, hpne⟩ := (hsurv_ne_q p).mp ⟨hact, hnel⟩
          obtain ⟨t, r, ho, ht, hpq, hkm⟩ := hm.occ_of_old p hold
          have hkm' : r.frontierKmer = kmer (T ++ [c]) k p := by
            rw [hkm, kmer_append_singleton_of_active hold]
          by_cases htt : t = τ
          · subst t; rw [hft] at ht; cases Option.some.inj ht
            exact ⟨τ, _, by dsimp only [st_u, st_o]; rw [Function.update_of_ne hpne]; exact ho,
              Function.update_self _ _ _, (List.mem_erase_of_ne hpne).mpr hpq, hkm'⟩
          · exact ⟨t, r, by dsimp only [st_u, st_o]; rw [Function.update_of_ne hpne]; exact ho,
              by dsimp only [st_u, st_o]; rw [Function.update_of_ne htt]; exact ht, hpq, hkm'⟩
        occToken_none_of_not_surviving := fun p hns => by
          by_cases hpq : p = q
          · subst hpq; exact Function.update_self _ _ _
          · dsimp only [st_u, st_o]; rw [Function.update_of_ne hpq]
            have hnot_old : ¬ IsActiveKmerPos d k T p := fun hold =>
              hns ((hsurv_ne_q p).mpr ⟨hold, hpq⟩)
            exact hm.occToken_none_of_old_inactive p hnot_old
        tok_occ_valid := fun t r ht => by
          by_cases htt : t = τ
          · subst t; dsimp only [st_u] at ht; rw [Function.update_self] at ht
            cases Option.some.inj ht
            refine ⟨hnod_q.erase q, ?_, fun _ => Or.inl rfl⟩
            intro p hp
            have hpne : p ≠ q := fun heq => by
              subst heq; exact List.Nodup.not_mem_erase hnod_q hp
            obtain ⟨hold, ho, hkm⟩ := hmem_q p (List.mem_of_mem_erase hp)
            obtain ⟨hact, hnel⟩ := (hsurv_ne_q p).mpr ⟨hold, hpne⟩
            exact ⟨hact, hnel,
              by dsimp only [st_u, st_o]; rw [Function.update_of_ne hpne]; exact ho,
              by rw [kmer_append_singleton_of_active hold]; exact hkm⟩
          · dsimp only [st_u, st_o] at ht; rw [Function.update_of_ne htt] at ht
            obtain ⟨hn, hme, hne_e⟩ := hm.tok_occ_valid t r ht
            refine ⟨hn, ?_, fun he => Or.inr (hne_e he)⟩
            intro p hp
            obtain ⟨hold, ho, hkm⟩ := hme p hp
            have hpne : p ≠ q := fun heq => by
              subst heq; rw [hoq] at ho; exact htt (Option.some.inj ho.symm)
            obtain ⟨hact, hnel⟩ := (hsurv_ne_q p).mpr ⟨hold, hpne⟩
            exact ⟨hact, hnel,
              by dsimp only [st_u, st_o]; rw [Function.update_of_ne hpne]; exact ho,
              by rw [kmer_append_singleton_of_active hold]; exact hkm⟩ }
    split_ifs with hqnil
    · -- `q' = []`: `deleteToken τ st_o = deleteToken τ st_u`
      have hdel_eq : deleteToken τ st_o = deleteToken τ st_u := by
        rw [deleteToken_of_some (show st_o.tokenOf τ = some rec from hft),
          deleteToken_of_some (show st_u.tokenOf τ = some { rec with occQueue := q' } from
            Function.update_self _ _ _)]
        have hupd : Function.update (Function.update st₁.tokenOf τ
            (some { rec with occQueue := q' })) τ none =
            Function.update st₁.tokenOf τ none := by
          funext t; by_cases ht : t = τ
          · subst t; simp
          · simp [Function.update_of_ne ht]
        dsimp only [st_u, st_o]
        rw [hupd]
      rw [hdel_eq]
      have hdw := deleteToken_work τ st_u hpost_u.tok_fresh
      obtain ⟨hpd, hpos, hocc⟩ := deleteToken_postDelInv hpost_u (Or.inr rfl)
        (show st_u.tokenOf τ = some { rec with occQueue := q' } from Function.update_self _ _ _)
        hqnil
      have htot_u : totalHandles st_u = totalHandles st₁ := by
        have hu := totalHandles_update_token (st := st₁) (st' := st_u)
          hft (hm.tok_fresh τ rec hft) rfl rfl
        simp only [Option.map_some, Option.getD_some] at hu; omega
      refine ⟨by rw [hdw.2.1]; exact hpd, ?_, hdw.2.1, hpos, fun p _ hp' => ?_⟩
      · have hdw1 := hdw.1
        change (deleteToken τ st_u).2 + 1 + totalHandles (deleteToken τ st_u).1 ≤
          totalHandles st₁ + 2
        omega
      · rw [hocc]; exact Function.update_of_ne (hq_not_surv p hp') _ _
    · -- `q' ≠ []`
      have htot_u : totalHandles st_u = totalHandles st₁ := by
        have hu := totalHandles_update_token (st := st₁) (st' := st_u)
          hft (hm.tok_fresh τ rec hft) rfl rfl
        simp only [Option.map_some, Option.getD_some] at hu; omega
      refine ⟨?_, ?_, rfl, fun _ => rfl, fun p _ hp' =>
        Function.update_of_ne (hq_not_surv p hp') _ _⟩
      · exact { hpost_u with
          tok_occ_valid := fun t r ht => by
            obtain ⟨hn, hme, hne⟩ := hpost_u.tok_occ_valid t r ht
            refine ⟨hn, hme, fun he => ?_⟩
            rcases hne he with heq | hlast
            · cases Option.some.inj heq
              dsimp only [st_u] at ht; rw [Function.update_self] at ht
              cases Option.some.inj ht; exact (hqnil he).elim
            · exact Or.inr hlast }
      · change 1 + totalHandles st_u ≤ totalHandles st₁ + 2; omega
  · -- No position expired
    have hsurv_eq : ∀ p, (IsActiveKmerPos d k (T ++ [c]) p ∧ p ≠ (T ++ [c]).length - k) ↔
        IsActiveKmerPos d k T p := by
      intro p
      rw [hsurv_iff p]
      refine ⟨And.left, fun hold => ⟨hold, ?_⟩⟩
      by_cases hlt : winStart d T < winStart d (T ++ [c])
      · have hact_q : IsActiveKmerPos d k T (winStart d T) :=
          ⟨hold.1, le_rfl, by have := hold.2.1; have := hold.2.2; omega⟩
        exact (hexp ⟨hlt, hact_q⟩).elim
      · have := hold.2.1; omega
    refine ⟨?_, by dsimp only; omega, rfl, fun _ => rfl, fun _ _ _ => rfl⟩
    exact
      { tok_fresh := hm.tok_fresh
        nodeToken_iff := hm.nodeToken_iff
        handle_is_leaf := hleaf_all
        leaf_has_handle := hhas_all
        handle_pos_inj := hm.handle_pos_inj
        handle_tok_sound := fun h hr t hfh htok => by
          obtain ⟨r, htr, hhr, hk, _, hle, hkm⟩ := hm.handle_tok_sound h hr t hfh htok
          obtain ⟨hwin, _⟩ := hleaf_all h hr hfh
          exact ⟨r, htr, hhr, ⟨hk, hwin, hle⟩, hkm⟩
        surviving_attached := fun h hr => hm.surviving_attached h hr (by simp)
        tok_handles_valid := hm.tok_handles_valid
        occ_of_surviving := fun p hact hnel => by
          have hold := (hsurv_eq p).mp ⟨hact, hnel⟩
          obtain ⟨t, r, ho, ht, hpq, hkm⟩ := hm.occ_of_old p hold
          exact ⟨t, r, ho, ht, hpq, by rw [hkm, kmer_append_singleton_of_active hold]⟩
        occToken_none_of_not_surviving := fun p hns =>
          hm.occToken_none_of_old_inactive p fun hold => hns ((hsurv_eq p).mpr hold)
        tok_occ_valid := fun t r ht => by
          obtain ⟨hn, hme, hne⟩ := hm.tok_occ_valid t r ht
          refine ⟨hn, ?_, fun he => Or.inr (hne he)⟩
          intro p hp
          obtain ⟨hold, ho, hkm⟩ := hme p hp
          obtain ⟨hact, hnel⟩ := (hsurv_eq p).mpr hold
          exact ⟨hact, hnel, ho, by rw [kmer_append_singleton_of_active hold]; exact hkm⟩ }

/-! ## Phase 3 (`RepairRepresentatives`, Algorithm 4) -/

private theorem repairListLoop_phase3 {α : Type} [DecidableEq α] {d k : ℕ} {T : List α} {c : α}
    {frontierLeafPtr : List α → ℕ} :
    ∀ (pend : List ℕ) {st : TokenState α},
      PostDelInv d k T c pend none st →
      (∀ w, (∃ p, IsActiveKmerPos d k (T ++ [c]) p ∧ kmer (T ++ [c]) k p = w) →
        ∃ hr, st.handleOf (frontierLeafPtr w) = some hr ∧
          IsActiveKmerPos d k (T ++ [c]) hr.pos ∧ kmer (T ++ [c]) k hr.pos = w) →
      let r := repairListLoop frontierLeafPtr pend st
      PostDelInv d k T c [] none r.1 ∧
        r.2 + totalHandles r.1 ≤ totalHandles st + 2 * pend.length ∧
        (∀ x, (r.1.handleOf x).map HandleRec.pos = (st.handleOf x).map HandleRec.pos) ∧
        r.1.occToken = st.occToken
  | [], st, hp, _ => ⟨hp, by simp [repairListLoop_nil], fun _ => rfl, rfl⟩
  | τ :: rest, st, hp, hflp => by
    have hstep : ∃ st₁ w₁,
        (match st.tokenOf τ with
          | some rec =>
            if rec.repHandle = none then
              if rec.occQueue = [] then deleteToken τ st
              else
                match rec.handles with
                | h :: _ =>
                  ({ st with
                      tokenOf := Function.update st.tokenOf τ
                        (some { rec with repHandle := some h }) }, 1)
                | [] =>
                  let h := frontierLeafPtr rec.frontierKmer
                  match st.handleOf h with
                  | some hr =>
                    ({ st with
                        handleOf := Function.update st.handleOf h (some { hr with token := some τ })
                        tokenOf := Function.update st.tokenOf τ
                          (some { rec with handles := [h], repHandle := some h }) }, 1)
                  | none => (st, 1)
            else (st, 1)
          | none => (st, 1)) = (st₁, w₁) ∧
        PostDelInv d k T c rest none st₁ ∧
        w₁ + totalHandles st₁ ≤ totalHandles st + 2 ∧
        (∀ x, (st₁.handleOf x).map HandleRec.pos = (st.handleOf x).map HandleRec.pos) ∧
        st₁.occToken = st.occToken := by
      cases hft : st.tokenOf τ with
      | none =>
        refine ⟨st, 1, rfl, ?_, by omega, fun _ => rfl, rfl⟩
        exact { hp with
          tok_handles_valid := fun t r ht => by
            obtain ⟨hn, hme, hrm, hrn⟩ := hp.tok_handles_valid t r ht
            refine ⟨hn, hme, hrm, fun hnone => ?_⟩
            rcases List.mem_cons.mp (hrn hnone) with rfl | hrest
            · rw [hft] at ht; cases ht
            · exact hrest }
      | some rec =>
        dsimp only
        split_ifs with hrep_none hocc_nil
        · -- `rec.repHandle = none` and `rec.occQueue = []`: `deleteToken τ st`
          have hdw := deleteToken_work τ st hp.tok_fresh
          obtain ⟨hp1, hpos1, hocc1⟩ := deleteToken_postDelInv hp (Or.inl rfl) hft hocc_nil
          refine ⟨(deleteToken τ st).1, (deleteToken τ st).2, rfl, ?_, by omega, hpos1, hocc1⟩
          exact { hp1 with
            tok_handles_valid := fun t r ht => by
              obtain ⟨hn, hme, hrm, hrn⟩ := hp1.tok_handles_valid t r ht
              refine ⟨hn, hme, hrm, fun hnone => ?_⟩
              rcases List.mem_cons.mp (hrn hnone) with rfl | hrest
              · rw [deleteToken_tokenOf_self] at ht; cases ht
              · exact hrest }
        · -- `rec.repHandle = none`, `rec.occQueue ≠ []`
          cases hhs : rec.handles with
          | cons h hs =>
            set rec' : TokenRec α := { rec with repHandle := some h }
            set st₁ : TokenState α :=
              { st with tokenOf := Function.update st.tokenOf τ (some rec') }
            have htot1 : totalHandles st₁ = totalHandles st := by
              have hu := totalHandles_update_token (st := st) (st' := st₁)
                hft (hp.tok_fresh τ rec hft) rfl rfl
              simp only [Option.map_some, Option.getD_some, rec'] at hu; omega
            refine ⟨st₁, 1, by simp only [st₁, rec', hhs], ?_, by omega, fun _ => rfl, rfl⟩
            exact
              { tok_fresh := fun t r ht => by
                  by_cases htt : t = τ
                  · subst t; exact hp.tok_fresh τ rec hft
                  · dsimp only [st₁] at ht; rw [Function.update_of_ne htt] at ht
                    exact hp.tok_fresh t r ht
                nodeToken_iff := fun w t => by
                  dsimp only [st₁]; rw [hp.nodeToken_iff w t]
                  by_cases htt : t = τ
                  · subst t; simp only [Function.update_self, hft, Option.some.injEq,
                      exists_eq_left', rec']
                  · rw [Function.update_of_ne htt]
                handle_is_leaf := hp.handle_is_leaf
                leaf_has_handle := hp.leaf_has_handle
                handle_pos_inj := hp.handle_pos_inj
                handle_tok_sound := fun x hrx t hfx hxt => by
                  obtain ⟨r, htr, hxr, hact, hkm⟩ := hp.handle_tok_sound x hrx t hfx hxt
                  by_cases htt : t = τ
                  · subst t; rw [hft] at htr; cases Option.some.inj htr
                    exact ⟨rec', Function.update_self _ _ _, hxr, hact, hkm⟩
                  · exact ⟨r, by dsimp only [st₁]; rw [Function.update_of_ne htt]; exact htr,
                      hxr, hact, hkm⟩
                surviving_attached := hp.surviving_attached
                tok_handles_valid := fun t r ht => by
                  by_cases htt : t = τ
                  · subst t; dsimp only [st₁] at ht; rw [Function.update_self] at ht
                    cases Option.some.inj ht
                    obtain ⟨hn, hme, _, _⟩ := hp.tok_handles_valid τ rec hft
                    exact ⟨hn, hme, fun x hx => by
                        cases Option.some.inj hx; rw [hhs]; exact List.mem_cons_self,
                      fun hnone => by cases hnone⟩
                  · dsimp only [st₁] at ht; rw [Function.update_of_ne htt] at ht
                    obtain ⟨hn, hme, hrm, hrn⟩ := hp.tok_handles_valid t r ht
                    refine ⟨hn, hme, hrm, fun hnone => ?_⟩
                    rcases List.mem_cons.mp (hrn hnone) with rfl | hrest
                    · exact (htt rfl).elim
                    · exact hrest
                occ_of_surviving := fun p hact hnel => by
                  obtain ⟨t, r, ho, ht, hpq, hkm⟩ := hp.occ_of_surviving p hact hnel
                  by_cases htt : t = τ
                  · subst t; rw [hft] at ht; cases Option.some.inj ht
                    exact ⟨τ, rec', ho, Function.update_self _ _ _, hpq, hkm⟩
                  · exact ⟨t, r, ho, by dsimp only [st₁]; rw [Function.update_of_ne htt]; exact ht,
                      hpq, hkm⟩
                occToken_none_of_not_surviving := hp.occToken_none_of_not_surviving
                tok_occ_valid := fun t r ht => by
                  by_cases htt : t = τ
                  · subst t; dsimp only [st₁] at ht; rw [Function.update_self] at ht
                    cases Option.some.inj ht; exact hp.tok_occ_valid τ rec hft
                  · dsimp only [st₁] at ht; rw [Function.update_of_ne htt] at ht
                    exact hp.tok_occ_valid t r ht }
          | nil =>
            -- `rec.occQueue ≠ []`, `rec.handles = []`: restore via `frontierLeafPtr`!
            obtain ⟨q₀, hq₀_mem⟩ := List.exists_mem_of_ne_nil rec.occQueue hocc_nil
            obtain ⟨hq₀_act, _, _, hq₀_km⟩ := (hp.tok_occ_valid τ rec hft).2.1 q₀ hq₀_mem
            set h := frontierLeafPtr rec.frontierKmer
            obtain ⟨hr, hfh, hact_h, hkm_h⟩ := hflp rec.frontierKmer ⟨q₀, hq₀_act, hq₀_km⟩
            have htok_none : hr.token = none := by
              cases ht : hr.token with
              | none => rfl
              | some τ' =>
                obtain ⟨rec', hft', hh', _, hkm'⟩ := hp.handle_tok_sound h hr τ' hfh ht
                have hτeq : τ' = τ := by
                  have h1 := (hp.nodeToken_iff _ _).mpr ⟨rec', hft', hkm'.symm.trans hkm_h⟩
                  have h2 := (hp.nodeToken_iff _ _).mpr ⟨rec, hft, rfl⟩
                  exact Option.some.inj (h1.symm.trans h2)
                subst τ'; rw [hft] at hft'; cases Option.some.inj hft'
                rw [hhs] at hh'; simp at hh'
            set rec' : TokenRec α := { rec with handles := [h], repHandle := some h }
            set st₁ : TokenState α :=
              { st with
                handleOf := Function.update st.handleOf h (some { hr with token := some τ })
                tokenOf := Function.update st.tokenOf τ (some rec') }
            have htot1 : totalHandles st₁ = totalHandles st + 1 := by
              have hu := totalHandles_update_token (st := st) (st' := st₁)
                hft (hp.tok_fresh τ rec hft) rfl rfl
              simp only [Option.map_some, Option.getD_some, rec', hhs,
                List.length_nil, List.length_cons, Nat.add_zero] at hu
              exact hu
            have hpos1 : ∀ x, (st₁.handleOf x).map HandleRec.pos =
                (st.handleOf x).map HandleRec.pos := by
              intro x; dsimp only [st₁]
              by_cases hxh : x = h
              · subst x; rw [Function.update_self, hfh]; rfl
              · rw [Function.update_of_ne hxh]
            rw [hfh]
            refine ⟨st₁, 1, rfl, ?_, by omega, hpos1, rfl⟩
            exact
              { tok_fresh := fun t r ht => by
                  by_cases htt : t = τ
                  · subst t; exact hp.tok_fresh τ rec hft
                  · dsimp only [st₁] at ht; rw [Function.update_of_ne htt] at ht
                    exact hp.tok_fresh t r ht
                nodeToken_iff := fun w t => by
                  dsimp only [st₁]; rw [hp.nodeToken_iff w t]
                  by_cases htt : t = τ
                  · subst t; simp only [Function.update_self, hft, Option.some.injEq,
                      exists_eq_left', rec']
                  · rw [Function.update_of_ne htt]
                handle_is_leaf := fun x hrx hfx => by
                  by_cases hxh : x = h
                  · subst x; dsimp only [st₁] at hfx; rw [Function.update_self] at hfx
                    cases Option.some.inj hfx; exact hp.handle_is_leaf h hr hfh
                  · dsimp only [st₁] at hfx; rw [Function.update_of_ne hxh] at hfx
                    exact hp.handle_is_leaf x hrx hfx
                leaf_has_handle := fun p hwin hleaf => by
                  obtain ⟨x, hrx, hfx, hpx⟩ := hp.leaf_has_handle p hwin hleaf
                  by_cases hxh : x = h
                  · subst x; rw [hfh] at hfx; cases Option.some.inj hfx
                    exact ⟨h, { hr with token := some τ }, Function.update_self _ _ _, hpx⟩
                  · exact ⟨x, hrx,
                      by dsimp only [st₁]; rw [Function.update_of_ne hxh]; exact hfx, hpx⟩
                handle_pos_inj := fun x₁ x₂ hr₁ hr₂ hf1 hf2 hpeq => by
                  have getO : ∀ x hrx, st₁.handleOf x = some hrx →
                      ∃ hro, st.handleOf x = some hro ∧ hro.pos = hrx.pos := by
                    intro x hrx hfx; dsimp only [st₁] at hfx
                    by_cases hxh : x = h
                    · subst x; rw [Function.update_self] at hfx; cases Option.some.inj hfx
                      exact ⟨hr, hfh, rfl⟩
                    · rw [Function.update_of_ne hxh] at hfx; exact ⟨hrx, hfx, rfl⟩
                  obtain ⟨ho1, hfo1, hp1⟩ := getO x₁ hr₁ hf1
                  obtain ⟨ho2, hfo2, hp2⟩ := getO x₂ hr₂ hf2
                  exact hp.handle_pos_inj x₁ x₂ ho1 ho2 hfo1 hfo2 (hp1.trans (hpeq.trans hp2.symm))
                handle_tok_sound := fun x hrx t hfx hxt => by
                  by_cases hxh : x = h
                  · subst x; dsimp only [st₁] at hfx; rw [Function.update_self] at hfx
                    cases Option.some.inj hfx; cases Option.some.inj hxt
                    exact ⟨rec', Function.update_self _ _ _, List.mem_singleton.mpr rfl,
                      hact_h, hkm_h⟩
                  · dsimp only [st₁] at hfx; rw [Function.update_of_ne hxh] at hfx
                    obtain ⟨r, htr, hxr, hactx, hkmx⟩ := hp.handle_tok_sound x hrx t hfx hxt
                    have htt : t ≠ τ := fun heq => by
                      subst t; rw [hft] at htr; cases Option.some.inj htr
                      rw [hhs] at hxr; simp at hxr
                    exact ⟨r, by dsimp only [st₁]; rw [Function.update_of_ne htt]; exact htr,
                      hxr, hactx, hkmx⟩
                surviving_attached := fun x hrx hfx hactx hnel => by
                  by_cases hxh : x = h
                  · subst x; dsimp only [st₁] at hfx; rw [Function.update_self] at hfx
                    cases Option.some.inj hfx; rfl
                  · dsimp only [st₁] at hfx; rw [Function.update_of_ne hxh] at hfx
                    exact hp.surviving_attached x hrx hfx hactx hnel
                tok_handles_valid := fun t r ht => by
                  by_cases htt : t = τ
                  · subst t; dsimp only [st₁] at ht; rw [Function.update_self] at ht
                    cases Option.some.inj ht
                    refine ⟨List.nodup_singleton h, ?_, ?_, fun hnone => by cases hnone⟩
                    · intro x hx; rw [List.mem_singleton] at hx; subst x
                      exact ⟨_, Function.update_self _ _ _, rfl⟩
                    · intro x hx; cases Option.some.inj hx; exact List.mem_singleton.mpr rfl
                  · dsimp only [st₁] at ht; rw [Function.update_of_ne htt] at ht
                    obtain ⟨hn, hme, hrm, hrn⟩ := hp.tok_handles_valid t r ht
                    refine ⟨hn, ?_, hrm, fun hnone => ?_⟩
                    · intro x hx
                      obtain ⟨hrx, hfx, hxt⟩ := hme x hx
                      have hxh : x ≠ h := fun heq => by
                        subst x; rw [hfh] at hfx; cases Option.some.inj hfx
                        rw [htok_none] at hxt; cases hxt
                      exact ⟨hrx,
                        by dsimp only [st₁]; rw [Function.update_of_ne hxh]; exact hfx, hxt⟩
                    · rcases List.mem_cons.mp (hrn hnone) with rfl | hrest
                      · exact (htt rfl).elim
                      · exact hrest
                occ_of_surviving := fun p hact hnel => by
                  obtain ⟨t, r, ho, ht, hpq, hkm⟩ := hp.occ_of_surviving p hact hnel
                  by_cases htt : t = τ
                  · subst t; rw [hft] at ht; cases Option.some.inj ht
                    exact ⟨τ, rec', ho, Function.update_self _ _ _, hpq, hkm⟩
                  · exact ⟨t, r, ho, by dsimp only [st₁]; rw [Function.update_of_ne htt]; exact ht,
                      hpq, hkm⟩
                occToken_none_of_not_surviving := hp.occToken_none_of_not_surviving
                tok_occ_valid := fun t r ht => by
                  by_cases htt : t = τ
                  · subst t; dsimp only [st₁] at ht; rw [Function.update_self] at ht
                    cases Option.some.inj ht; exact hp.tok_occ_valid τ rec hft
                  · dsimp only [st₁] at ht; rw [Function.update_of_ne htt] at ht
                    exact hp.tok_occ_valid t r ht }
        · -- `rec.repHandle ≠ none`: no-op
          refine ⟨st, 1, rfl, ?_, by omega, fun _ => rfl, rfl⟩
          exact { hp with
            tok_handles_valid := fun t r ht => by
              obtain ⟨hn, hme, hrm, hrn⟩ := hp.tok_handles_valid t r ht
              refine ⟨hn, hme, hrm, fun hnone => ?_⟩
              rcases List.mem_cons.mp (hrn hnone) with rfl | hrest
              · rw [hft] at ht; cases Option.some.inj ht; exact (hrep_none hnone).elim
              · exact hrest }
    obtain ⟨st₁, w₁, hstep_eq, hp1, hw1, hpos1, hocc1⟩ := hstep
    have hloop_eq : repairListLoop frontierLeafPtr (τ :: rest) st =
        let r₂ := repairListLoop frontierLeafPtr rest st₁
        (r₂.1, w₁ + r₂.2) := by
      rw [repairListLoop_cons]
      change (let r₁ := (match st.tokenOf τ with
          | some rec =>
            if rec.repHandle = none then
              if rec.occQueue = [] then deleteToken τ st
              else
                match rec.handles with
                | h :: _ =>
                  ({ st with
                      tokenOf := Function.update st.tokenOf τ
                        (some { rec with repHandle := some h }) }, 1)
                | [] =>
                  let h := frontierLeafPtr rec.frontierKmer
                  match st.handleOf h with
                  | some hr =>
                    ({ st with
                        handleOf := Function.update st.handleOf h (some { hr with token := some τ })
                        tokenOf := Function.update st.tokenOf τ
                          (some { rec with handles := [h], repHandle := some h }) }, 1)
                  | none => (st, 1)
            else (st, 1)
          | none => (st, 1))
        let r₂ := repairListLoop frontierLeafPtr rest r₁.1
        (r₂.1, r₁.2 + r₂.2)) = _
      rw [hstep_eq]
    have hflp1 : ∀ w, (∃ p, IsActiveKmerPos d k (T ++ [c]) p ∧ kmer (T ++ [c]) k p = w) →
        ∃ hr, st₁.handleOf (frontierLeafPtr w) = some hr ∧
          IsActiveKmerPos d k (T ++ [c]) hr.pos ∧ kmer (T ++ [c]) k hr.pos = w := by
      intro w hw
      obtain ⟨hro, hfo, hacto, hkmo⟩ := hflp w hw
      have hm := hpos1 (frontierLeafPtr w); rw [hfo] at hm
      cases hfn : st₁.handleOf (frontierLeafPtr w) with
      | none => rw [hfn] at hm; simp at hm
      | some hrn =>
        rw [hfn] at hm; simp only [Option.map_some, Option.some.injEq] at hm
        exact ⟨hrn, rfl, hm ▸ hacto, hm ▸ hkmo⟩
    obtain ⟨hp2, hw2, hpos2, hocc2⟩ := repairListLoop_phase3 rest hp1 hflp1
    dsimp only
    rw [hloop_eq]
    dsimp only
    exact ⟨hp2, by simp only [List.length_cons]; omega,
      fun x => (hpos2 x).trans (hpos1 x), hocc2.trans hocc1⟩

/-! ## Phase 4 (`GetToken` + `InsertOccurrence`, Algorithm 5) and full shift preservation -/

private theorem postDelInv_processHandle_last {α : Type} [DecidableEq α] {d k : ℕ}
    {T : List α} {c : α} {h : ℕ} {hr : HandleRec} {st : TokenState α}
    (hp : PostDelInv d k T c [] none st) (hfh : st.handleOf h = some hr) (hnone : hr.token = none)
    (hact : IsActiveKmerPos d k (T ++ [c]) hr.pos)
    (hkm_last : kmer (T ++ [c]) k hr.pos = kmer (T ++ [c]) k ((T ++ [c]).length - k)) :
    let r := processHandle d k (T ++ [c]) h none st
    PostDelInv d k T c [] none r.1 ∧
      (∃ τ rec, r.2.1 = some τ ∧ r.1.tokenOf τ = some rec ∧
        rec.frontierKmer = kmer (T ++ [c]) k ((T ++ [c]).length - k) ∧
        r.1.handleOf h = some { hr with token := some τ }) ∧
      (∀ x, x ≠ h → r.1.handleOf x = st.handleOf x) ∧
      r.1.occToken = st.occToken ∧
      r.1.repairList = st.repairList := by
  dsimp only
  cases hnt : st.nodeToken (kmer (T ++ [c]) k hr.pos) with
  | some τ =>
    obtain ⟨rec, hft, hkrec⟩ := (hp.nodeToken_iff _ _).mp hnt
    rw [processHandle_of_active_some hfh hact (by simpa only [locateFrontierNode_none] using hnt)
      hft]
    dsimp only
    obtain ⟨hnod, hmem, hrep_mem, hrep_none⟩ := hp.tok_handles_valid τ rec hft
    have hnotmem : h ∉ rec.handles := fun hmem' => by
      obtain ⟨hr', hfh', htok'⟩ := hmem h hmem'
      rw [hfh] at hfh'; cases Option.some.inj hfh'; rw [hnone] at htok'; cases htok'
    simp only [hnotmem, ↓reduceIte]
    set rep' := match rec.repHandle with | none => some h | some r => some r
    set rec' : TokenRec α := { rec with handles := h :: rec.handles, repHandle := rep' }
    set st' : TokenState α :=
      { st with
        handleOf := Function.update st.handleOf h (some { hr with token := some τ })
        tokenOf := Function.update st.tokenOf τ (some rec') }
    refine ⟨?_, ⟨τ, rec', rfl, Function.update_self _ _ _, hkrec.trans hkm_last,
      Function.update_self _ _ _⟩, fun x hx => Function.update_of_ne hx _ _, trivial, trivial⟩
    exact
      { tok_fresh := fun t r ht => by
          by_cases htt : t = τ
          · subst t; exact hp.tok_fresh τ rec hft
          · dsimp only [st'] at ht; rw [Function.update_of_ne htt] at ht; exact hp.tok_fresh t r ht
        nodeToken_iff := fun w t => by
          dsimp only [st']; rw [hp.nodeToken_iff w t]
          by_cases htt : t = τ
          · subst t; simp only [Function.update_self, hft, Option.some.injEq, exists_eq_left']
          · rw [Function.update_of_ne htt]
        handle_is_leaf := fun x hrx hfx => by
          by_cases hxh : x = h
          · subst x; dsimp only [st'] at hfx; rw [Function.update_self] at hfx
            cases Option.some.inj hfx; exact hp.handle_is_leaf h hr hfh
          · dsimp only [st'] at hfx; rw [Function.update_of_ne hxh] at hfx
            exact hp.handle_is_leaf x hrx hfx
        leaf_has_handle := fun p hwin hleaf => by
          obtain ⟨x, hrx, hfx, hpx⟩ := hp.leaf_has_handle p hwin hleaf
          by_cases hxh : x = h
          · subst x; rw [hfh] at hfx; cases Option.some.inj hfx
            exact ⟨h, { hr with token := some τ }, Function.update_self _ _ _, hpx⟩
          · exact ⟨x, hrx, by dsimp only [st']; rw [Function.update_of_ne hxh]; exact hfx, hpx⟩
        handle_pos_inj := fun x₁ x₂ hr₁ hr₂ hf1 hf2 hpeq => by
          have getO : ∀ x hrx, st'.handleOf x = some hrx →
              ∃ hro, st.handleOf x = some hro ∧ hro.pos = hrx.pos := by
            intro x hrx hfx; dsimp only [st'] at hfx
            by_cases hxh : x = h
            · subst x; rw [Function.update_self] at hfx; cases Option.some.inj hfx
              exact ⟨hr, hfh, rfl⟩
            · rw [Function.update_of_ne hxh] at hfx; exact ⟨hrx, hfx, rfl⟩
          obtain ⟨ho1, hfo1, hp1⟩ := getO x₁ hr₁ hf1
          obtain ⟨ho2, hfo2, hp2⟩ := getO x₂ hr₂ hf2
          exact hp.handle_pos_inj x₁ x₂ ho1 ho2 hfo1 hfo2 (hp1.trans (hpeq.trans hp2.symm))
        handle_tok_sound := fun x hrx t hfx hxt => by
          by_cases hxh : x = h
          · subst x; dsimp only [st'] at hfx; rw [Function.update_self] at hfx
            cases Option.some.inj hfx; cases Option.some.inj hxt
            exact ⟨rec', Function.update_self _ _ _, List.mem_cons_self, hact, hkrec.symm⟩
          · dsimp only [st'] at hfx; rw [Function.update_of_ne hxh] at hfx
            obtain ⟨r, htr, hxr, hactx, hkmx⟩ := hp.handle_tok_sound x hrx t hfx hxt
            by_cases htt : t = τ
            · subst t; rw [hft] at htr; cases Option.some.inj htr
              exact ⟨rec', Function.update_self _ _ _, List.mem_cons_of_mem _ hxr, hactx, hkmx⟩
            · exact ⟨r, by dsimp only [st']; rw [Function.update_of_ne htt]; exact htr,
                hxr, hactx, hkmx⟩
        surviving_attached := fun x hrx hfx hactx hnel => by
          by_cases hxh : x = h
          · subst x; dsimp only [st'] at hfx; rw [Function.update_self] at hfx
            cases Option.some.inj hfx; rfl
          · dsimp only [st'] at hfx; rw [Function.update_of_ne hxh] at hfx
            exact hp.surviving_attached x hrx hfx hactx hnel
        tok_handles_valid := fun t r ht => by
          by_cases htt : t = τ
          · subst t; dsimp only [st'] at ht; rw [Function.update_self] at ht
            cases Option.some.inj ht
            refine ⟨List.nodup_cons.mpr ⟨hnotmem, hnod⟩, ?_, ?_, ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hxt
              · exact ⟨_, Function.update_self _ _ _, rfl⟩
              · obtain ⟨hrx, hfx, hxt'⟩ := hmem x hxt
                have hxh : x ≠ h := fun heq => hnotmem (heq ▸ hxt)
                exact ⟨hrx, by dsimp only [st']; rw [Function.update_of_ne hxh]; exact hfx, hxt'⟩
            · intro x hx
              dsimp only [rec', rep'] at hx
              cases hrep : rec.repHandle with
              | none => rw [hrep] at hx; cases Option.some.inj hx; exact List.mem_cons_self
              | some r₀ =>
                rw [hrep] at hx; cases Option.some.inj hx
                exact List.mem_cons_of_mem _ (hrep_mem x hrep)
            · intro hnone'
              dsimp only [rec', rep'] at hnone'
              cases hrep : rec.repHandle <;> simp [hrep] at hnone'
          · dsimp only [st'] at ht; rw [Function.update_of_ne htt] at ht
            obtain ⟨hn, hme, hrm, hrn⟩ := hp.tok_handles_valid t r ht
            refine ⟨hn, ?_, hrm, hrn⟩
            intro x hx
            obtain ⟨hrx, hfx, hxt⟩ := hme x hx
            have hxh : x ≠ h := fun heq => by
              subst x; rw [hfh] at hfx; cases Option.some.inj hfx; rw [hnone] at hxt; cases hxt
            exact ⟨hrx, by dsimp only [st']; rw [Function.update_of_ne hxh]; exact hfx, hxt⟩
        occ_of_surviving := fun p hactp hnel => by
          obtain ⟨t, r, ho, ht, hpq, hkm⟩ := hp.occ_of_surviving p hactp hnel
          by_cases htt : t = τ
          · subst t; rw [hft] at ht; cases Option.some.inj ht
            exact ⟨τ, rec', ho, Function.update_self _ _ _, hpq, hkm⟩
          · exact ⟨t, r, ho,
              by dsimp only [st']; rw [Function.update_of_ne htt]; exact ht, hpq, hkm⟩
        occToken_none_of_not_surviving := hp.occToken_none_of_not_surviving
        tok_occ_valid := fun t r ht => by
          by_cases htt : t = τ
          · subst t; dsimp only [st'] at ht; rw [Function.update_self] at ht
            cases Option.some.inj ht; exact hp.tok_occ_valid τ rec hft
          · dsimp only [st'] at ht; rw [Function.update_of_ne htt] at ht
            exact hp.tok_occ_valid t r ht }
  | none =>
    rw [processHandle_of_active_none hfh hact (by simpa only [locateFrontierNode_none] using hnt),
      locateFrontierNode_none]
    dsimp only
    have hfresh_none : st.tokenOf st.nextTokenId = none := by
      cases hft : st.tokenOf st.nextTokenId with
      | none => rfl
      | some r => exact absurd (hp.tok_fresh _ r hft) (lt_irrefl _)
    set newRec : TokenRec α :=
      { frontierKmer := kmer (T ++ [c]) k hr.pos
        repHandle := some h
        handles := [h]
        occQueue := [] }
    set st' : TokenState α :=
      { st with
        handleOf := Function.update st.handleOf h (some { hr with token := some st.nextTokenId })
        tokenOf := Function.update st.tokenOf st.nextTokenId (some newRec)
        nodeToken := Function.update st.nodeToken (kmer (T ++ [c]) k hr.pos) (some st.nextTokenId)
        nextTokenId := st.nextTokenId + 1 }
    refine ⟨?_, ⟨st.nextTokenId, newRec, rfl, Function.update_self _ _ _, hkm_last,
      Function.update_self _ _ _⟩, fun x hx => Function.update_of_ne hx _ _, rfl, rfl⟩
    exact
      { tok_fresh := fun t r ht => by
          by_cases htt : t = st.nextTokenId
          · subst htt; exact Nat.lt_succ_self _
          · dsimp only [st'] at ht; rw [Function.update_of_ne htt] at ht
            exact Nat.lt_succ_of_lt (hp.tok_fresh t r ht)
        nodeToken_iff := fun w t => by
          dsimp only [st']
          by_cases hw : w = kmer (T ++ [c]) k hr.pos
          · subst hw; rw [Function.update_self]
            constructor
            · intro heq; cases Option.some.inj heq; exact ⟨newRec, Function.update_self _ _ _, rfl⟩
            · rintro ⟨r, ht, hkr⟩
              by_cases htt : t = st.nextTokenId
              · subst htt; rfl
              · rw [Function.update_of_ne htt] at ht
                have hsome := (hp.nodeToken_iff _ _).mpr ⟨r, ht, hkr⟩
                rw [hnt] at hsome; cases hsome
          · rw [Function.update_of_ne hw, hp.nodeToken_iff w t]
            constructor
            · rintro ⟨r, ht, hkr⟩
              have htt : t ≠ st.nextTokenId := fun heq => by
                subst heq; rw [hfresh_none] at ht; cases ht
              exact ⟨r, by rw [Function.update_of_ne htt]; exact ht, hkr⟩
            · rintro ⟨r, ht, hkr⟩
              by_cases htt : t = st.nextTokenId
              · subst htt; rw [Function.update_self] at ht; cases Option.some.inj ht
                exact (hw hkr.symm).elim
              · rw [Function.update_of_ne htt] at ht; exact ⟨r, ht, hkr⟩
        handle_is_leaf := fun x hrx hfx => by
          by_cases hxh : x = h
          · subst x; dsimp only [st'] at hfx; rw [Function.update_self] at hfx
            cases Option.some.inj hfx; exact hp.handle_is_leaf h hr hfh
          · dsimp only [st'] at hfx; rw [Function.update_of_ne hxh] at hfx
            exact hp.handle_is_leaf x hrx hfx
        leaf_has_handle := fun p hwin hleaf => by
          obtain ⟨x, hrx, hfx, hpx⟩ := hp.leaf_has_handle p hwin hleaf
          by_cases hxh : x = h
          · subst x; rw [hfh] at hfx; cases Option.some.inj hfx
            exact ⟨h, { hr with token := some st.nextTokenId }, Function.update_self _ _ _, hpx⟩
          · exact ⟨x, hrx, by dsimp only [st']; rw [Function.update_of_ne hxh]; exact hfx, hpx⟩
        handle_pos_inj := fun x₁ x₂ hr₁ hr₂ hf1 hf2 hpeq => by
          have getO : ∀ x hrx, st'.handleOf x = some hrx →
              ∃ hro, st.handleOf x = some hro ∧ hro.pos = hrx.pos := by
            intro x hrx hfx; dsimp only [st'] at hfx
            by_cases hxh : x = h
            · subst hxh; rw [Function.update_self] at hfx; cases Option.some.inj hfx
              exact ⟨hr, hfh, rfl⟩
            · rw [Function.update_of_ne hxh] at hfx; exact ⟨hrx, hfx, rfl⟩
          obtain ⟨ho1, hfo1, hp1⟩ := getO x₁ hr₁ hf1
          obtain ⟨ho2, hfo2, hp2⟩ := getO x₂ hr₂ hf2
          exact hp.handle_pos_inj x₁ x₂ ho1 ho2 hfo1 hfo2 (hp1.trans (hpeq.trans hp2.symm))
        handle_tok_sound := fun x hrx t hfx hxt => by
          by_cases hxh : x = h
          · subst hxh; dsimp only [st'] at hfx; rw [Function.update_self] at hfx
            cases Option.some.inj hfx; cases Option.some.inj hxt
            exact ⟨newRec, Function.update_self _ _ _, List.mem_singleton.mpr rfl, hact, rfl⟩
          · dsimp only [st'] at hfx; rw [Function.update_of_ne hxh] at hfx
            obtain ⟨r, htr, hxr, hactx, hkmx⟩ := hp.handle_tok_sound x hrx t hfx hxt
            have htt : t ≠ st.nextTokenId := fun heq => by
              subst heq; rw [hfresh_none] at htr; cases htr
            exact ⟨r, by dsimp only [st']; rw [Function.update_of_ne htt]; exact htr,
              hxr, hactx, hkmx⟩
        surviving_attached := fun x hrx hfx hactx hnel => by
          by_cases hxh : x = h
          · subst hxh; dsimp only [st'] at hfx; rw [Function.update_self] at hfx
            cases Option.some.inj hfx; rfl
          · dsimp only [st'] at hfx; rw [Function.update_of_ne hxh] at hfx
            exact hp.surviving_attached x hrx hfx hactx hnel
        tok_handles_valid := fun t r ht => by
          by_cases htt : t = st.nextTokenId
          · subst htt; dsimp only [st'] at ht; rw [Function.update_self] at ht
            cases Option.some.inj ht
            refine ⟨List.nodup_singleton h, ?_, ?_, fun hnone' => by cases hnone'⟩
            · intro x hx; rw [List.mem_singleton] at hx; subst hx
              exact ⟨_, Function.update_self _ _ _, rfl⟩
            · intro x hx; cases Option.some.inj hx; exact List.mem_singleton.mpr rfl
          · dsimp only [st'] at ht; rw [Function.update_of_ne htt] at ht
            obtain ⟨hn, hme, hrm, hrn⟩ := hp.tok_handles_valid t r ht
            refine ⟨hn, ?_, hrm, hrn⟩
            intro x hx
            obtain ⟨hrx, hfx, hxt⟩ := hme x hx
            have hxh : x ≠ h := fun heq => by
              subst heq; rw [hfh] at hfx; cases Option.some.inj hfx; rw [hnone] at hxt; cases hxt
            exact ⟨hrx, by dsimp only [st']; rw [Function.update_of_ne hxh]; exact hfx, hxt⟩
        occ_of_surviving := fun p hactp hnel => by
          obtain ⟨t, r, ho, ht, hpq, hkm⟩ := hp.occ_of_surviving p hactp hnel
          have htt : t ≠ st.nextTokenId := fun heq => by
            subst heq; rw [hfresh_none] at ht; cases ht
          exact ⟨t, r, ho, by dsimp only [st']; rw [Function.update_of_ne htt]; exact ht, hpq, hkm⟩
        occToken_none_of_not_surviving := hp.occToken_none_of_not_surviving
        tok_occ_valid := fun t r ht => by
          by_cases htt : t = st.nextTokenId
          · subst t; dsimp only [st'] at ht; rw [Function.update_self] at ht
            cases Option.some.inj ht
            exact ⟨List.nodup_nil, (fun _ hp' => by cases hp'),
              fun _ => Or.inr ⟨active_last_of_active hact, hkm_last⟩⟩
          · dsimp only [st'] at ht; rw [Function.update_of_ne htt] at ht
            exact hp.tok_occ_valid t r ht }

/-- **Main shift-preservation & amortized work theorem (`lem:token-lifecycle`, Algorithms 2–5)**:
starting from `TokenInv d k T st`, executing `tokenShiftStep` on any `ValidShiftBatch`:
1. preserves the full steady-state invariant `TokenInv d k (T ++ [c]) st'`,
2. preserves the token keys of all surviving active `k`-mer positions
   (`st'.occToken p = st.occToken p`), and
3. pays amortized step work `w + totalHandles st' ≤ totalHandles st + 6 + 6 * events.length`
   under the handle-set potential `totalHandles`. -/
theorem tokenShiftStep_inv {α : Type} [DecidableEq α] {d k : ℕ} {T : List α} {c : α}
    {st : TokenState α} {events : List LeafEvent} {activeLeafL : ℕ}
    {leafHandleAt : ℕ → ℕ} {frontierLeafPtr : List α → ℕ}
    (hinv : TokenInv d k T st)
    (hbatch : ValidShiftBatch d k T c st events activeLeafL leafHandleAt frontierLeafPtr) :
    let res := tokenShiftStep d k T c events activeLeafL leafHandleAt frontierLeafPtr st
    TokenInv d k (T ++ [c]) res.1 ∧
      (∀ p, IsActiveKmerPos d k T p → IsActiveKmerPos d k (T ++ [c]) p →
        res.1.occToken p = st.occToken p) ∧
      res.2 + totalHandles res.1 ≤ totalHandles st + 6 + 6 * events.length := by
  dsimp only
  rw [tokenShiftStep_decompose]
  dsimp only
  set T' := T ++ [c]
  -- Phase 1: applyLeafEvents
  obtain ⟨hm1, hw1, hrl1, hocc1⟩ :=
    applyLeafEvents_midInv events (midInv_of_tokenInv hinv) hbatch.events_valid
  set st₁ := (applyLeafEvents d k T' events st).1
  set w₁ := (applyLeafEvents d k T' events st).2
  rw [hinv.repairList_empty, List.length_nil, Nat.zero_add] at hrl1
  -- Phase 2: deleteOccurrence
  obtain ⟨hp2, hw2, hrl2, hpos2, hocc2⟩ :=
    deleteOccurrence_phase2 hm1 hbatch.post_handle_is_leaf hbatch.post_leaf_has_handle
  set st₂w :=
    if winStart d T < winStart d T' ∧ IsActiveKmerPos d k T (winStart d T) then
      deleteOccurrence (winStart d T) st₁
    else (st₁, 0)
  set st₂ := st₂w.1
  set w₂ := st₂w.2
  -- Phase 3: repairRepresentatives
  have hflp2 : ∀ w, (∃ p, IsActiveKmerPos d k T' p ∧ kmer T' k p = w) →
      ∃ hr, st₂.handleOf (frontierLeafPtr w) = some hr ∧
        IsActiveKmerPos d k T' hr.pos ∧ kmer T' k hr.pos = w := by
    intro w hw
    obtain ⟨hro, hfo, hacto, hkmo⟩ := hbatch.frontierLeafPtr_spec w hw
    have hm := hpos2 (frontierLeafPtr w); rw [hfo] at hm
    cases hfn : st₂.handleOf (frontierLeafPtr w) with
    | none => rw [hfn] at hm; simp at hm
    | some hrn =>
      rw [hfn] at hm; simp only [Option.map_some, Option.some.injEq] at hm
      exact ⟨hrn, rfl, hm ▸ hacto, hm ▸ hkmo⟩
  obtain ⟨hp3_raw, hw3, hpos3, hocc3⟩ := repairListLoop_phase3 st₂.repairList hp2 hflp2
  set st₃ : TokenState α :=
    { (repairListLoop frontierLeafPtr st₂.repairList st₂).1 with repairList := [] }
  set w₃ := (repairListLoop frontierLeafPtr st₂.repairList st₂).2
  have hp3 : PostDelInv d k T c [] none st₃ := { hp3_raw with }
  have htot3 :
      totalHandles st₃ = totalHandles (repairListLoop frontierLeafPtr st₂.repairList st₂).1 := rfl
  have hpos3' : ∀ x, (st₃.handleOf x).map HandleRec.pos = (st₁.handleOf x).map HandleRec.pos :=
    fun x => (hpos3 x).trans (hpos2 x)
  have hocc3_persist : ∀ p, IsActiveKmerPos d k T p → IsActiveKmerPos d k T' p →
      st₃.occToken p = st.occToken p := fun p hp hp' => by
    change (repairListLoop frontierLeafPtr st₂.repairList st₂).1.occToken p = st.occToken p
    rw [hocc3, hocc2 p hp hp', hocc1]
  -- Phase 4: getToken + insertOccurrence on `p = T'.length - k`
  set p := T'.length - k
  change let st₄w :=
      if IsActiveKmerPos d k T' p then
        let r := getToken d k T' activeLeafL leafHandleAt p st₃
        match r.2.1 with
        | some τ =>
          let r' := insertOccurrence p τ r.1
          (r'.1, r.2.2 + r'.2)
        | none => (r.1, r.2.2)
      else (st₃, 0)
    TokenInv d k T' st₄w.1 ∧
      (∀ q, IsActiveKmerPos d k T q → IsActiveKmerPos d k T' q →
        st₄w.1.occToken q = st.occToken q) ∧
      (w₁ + w₂ + w₃ + st₄w.2) + totalHandles st₄w.1 ≤ totalHandles st + 6 + 6 * events.length
  dsimp only
  split_ifs with hact_p
  · -- Active newly valid position `p = T'.length - k`
    obtain ⟨hwp, hpv⟩ := (isActiveKmerPos_iff_valid d k T').mp hact_p
    set w₀' := winStart d T'
    set S' := currentWindow d T'
    set r := repMap (firstImplicit S') activeLeafL (p - w₀')
    obtain ⟨hr_leaf, hr_val, hr_km⟩ := repMap_kmer_eq hbatch.activeLeafL_spec hpv
    have hw_add : w₀' ≤ w₀' + r := Nat.le_add_right _ _
    have hsub : w₀' + r - w₀' = r := Nat.add_sub_cancel_left _ _
    obtain ⟨hr1, hfh1, hpos1_r⟩ := hbatch.leafHandleAt_spec (w₀' + r) hw_add (hsub.symm ▸ hr_leaf)
    set h := leafHandleAt (w₀' + r)
    have hfh3_exists : ∃ hr3, st₃.handleOf h = some hr3 ∧ hr3.pos = w₀' + r := by
      have hm := hpos3' h; rw [hfh1] at hm
      cases hfn : st₃.handleOf h with
      | none => rw [hfn] at hm; simp at hm
      | some hrn =>
        rw [hfn] at hm; simp only [Option.map_some, Option.some.injEq] at hm
        exact ⟨hrn, rfl, hm.trans hpos1_r⟩
    obtain ⟨hr3, hfh3, hpos3_r⟩ := hfh3_exists
    have hact_h : IsActiveKmerPos d k T' hr3.pos := by
      rw [hpos3_r]
      exact (isActiveKmerPos_iff_valid d k T').mpr ⟨hw_add, hsub.symm ▸ hr_val⟩
    have hkm_h : kmer T' k hr3.pos = kmer T' k p := by
      rw [hpos3_r, ← kmer_currentWindow d k T' hw_add, hsub, hr_km, kmer_currentWindow d k T' hwp]
    -- Show `getToken` yields `(st₃', some τ, w_get)` with `PostDelInv`,
    -- `st₃'.tokenOf τ = some rec`, `rec.frontierKmer = kmer T' k p`,
    -- `st₃'.handleOf h` attached, and `w_get + ΔΦ ≤ 3`.
    have hget : ∃ st₃' τ rec w_get,
        getToken d k T' activeLeafL leafHandleAt p st₃ = (st₃', some τ, w_get) ∧
        PostDelInv d k T c [] none st₃' ∧
        st₃'.tokenOf τ = some rec ∧
        rec.frontierKmer = kmer T' k p ∧
        (st₃'.handleOf h = some { hr3 with token := some τ }) ∧
        (∀ x, x ≠ h → st₃'.handleOf x = st₃.handleOf x) ∧
        st₃'.occToken = st₃.occToken ∧
        st₃'.repairList = [] ∧
        w_get + totalHandles st₃' ≤ totalHandles st₃ + 3 := by
      cases htok3 : hr3.token with
      | some τ =>
        obtain ⟨rec, hft, _, _, hkm⟩ := hp3.handle_tok_sound h hr3 τ hfh3 htok3
        refine ⟨st₃, τ, rec, 1, ?_, hp3, hft, hkm.symm.trans hkm_h, ?_, fun _ _ => rfl, rfl, rfl,
          by omega⟩
        · exact getToken_of_attached hact_p hfh3 htok3
        · rw [hfh3]; congr 1; ext <;> simp [htok3]
      | none =>
        have hpw := processHandle_work d k T' h none st₃ hp3.tok_fresh
        obtain ⟨hp3', ⟨τ, rec, hopt, hft, hkm, hfh'⟩, hne_h, hocc', hrl'⟩ :=
          postDelInv_processHandle_last hp3 hfh3 htok3 hact_h hkm_h
        set r_p := processHandle d k T' h none st₃
        refine ⟨r_p.1, τ, rec, r_p.2.2 + 1, ?_, hp3', hft, hkm, hfh', hne_h, hocc', hrl', by omega⟩
        rw [getToken_of_detached hact_p hfh3 htok3]
        change (r_p.1, r_p.2.1, r_p.2.2 + 1) = (r_p.1, some τ, r_p.2.2 + 1)
        rw [hopt]
    obtain ⟨st₃', τ, rec, w_get, hget_eq, hp3', hft, hkm_rec, hfh_att, hne_h, hocc3', hrl3',
      hw_get⟩ := hget
    rw [hget_eq]
    dsimp only
    rw [insertOccurrence_of_some hft]
    dsimp only
    set rec' : TokenRec α := { rec with occQueue := rec.occQueue ++ [p] }
    set st₄ : TokenState α :=
      { st₃' with
        tokenOf := Function.update st₃'.tokenOf τ (some rec')
        occToken := Function.update st₃'.occToken p (some τ) }
    have hp_not_mem : p ∉ rec.occQueue := fun hmem =>
      ((hp3'.tok_occ_valid τ rec hft).2.1 p hmem).2.1 rfl
    have htot4 : totalHandles st₄ = totalHandles st₃' := by
      have hu := totalHandles_update_token (st := st₃') (st' := st₄)
        hft (hp3'.tok_fresh τ rec hft) rfl rfl
      simp only [Option.map_some, Option.getD_some, rec'] at hu; omega
    have hinv4 : TokenInv d k T' st₄ :=
      { tok_fresh := fun t r ht => by
          by_cases htt : t = τ
          · subst t; exact hp3'.tok_fresh τ rec hft
          · dsimp only [st₄] at ht; rw [Function.update_of_ne htt] at ht
            exact hp3'.tok_fresh t r ht
        nodeToken_iff := fun w t => by
          dsimp only [st₄]; rw [hp3'.nodeToken_iff w t]
          by_cases htt : t = τ
          · subst t; simp only [Function.update_self, hft, Option.some.injEq,
              exists_eq_left', rec']
          · rw [Function.update_of_ne htt]
        handle_is_leaf := hp3'.handle_is_leaf
        leaf_has_handle := hp3'.leaf_has_handle
        handle_pos_inj := hp3'.handle_pos_inj
        handle_tok_sound := fun x hrx t hfx hxt => by
          obtain ⟨r, htr, hxr, hactx, hkmx⟩ := hp3'.handle_tok_sound x hrx t hfx hxt
          by_cases htt : t = τ
          · subst t; rw [hft] at htr; cases Option.some.inj htr
            exact ⟨rec', Function.update_self _ _ _, hxr, hactx, hkmx⟩
          · exact ⟨r, by dsimp only [st₄]; rw [Function.update_of_ne htt]; exact htr,
              hxr, hactx, hkmx⟩
        handle_attached_of_active := fun x hrx hfx hactx => by
          by_cases hxp : hrx.pos = p
          · obtain ⟨_, hleaf_x⟩ := hp3'.handle_is_leaf x hrx hfx
            have hleaf_p : IsLeafRepresented S' (p - w₀') := by rw [← hxp]; exact hleaf_x
            have hlt_a : p - w₀' < firstImplicit S' :=
              (isLeafRepresented_iff_lt_firstImplicit hleaf_p.1).mp hleaf_p
            have hr_eq : r = p - w₀' := repMap_of_lt hlt_a
            have hpos_eq : hr3.pos = p := by rw [hpos3_r, hr_eq, Nat.add_sub_cancel' hwp]
            have hxh : x = h := hp3'.handle_pos_inj x h hrx { hr3 with token := some τ }
              hfx hfh_att (hxp.trans hpos_eq.symm)
            subst x; rw [hfh_att] at hfx; cases Option.some.inj hfx; rfl
          · exact hp3'.surviving_attached x hrx hfx hactx hxp
        tok_handles_valid := fun t r ht => by
          by_cases htt : t = τ
          · subst t; dsimp only [st₄] at ht; rw [Function.update_self] at ht
            cases Option.some.inj ht
            obtain ⟨hn, hme, hrm, hrn⟩ := hp3'.tok_handles_valid τ rec hft
            refine ⟨hn, hme, ?_⟩
            cases hrep : rec.repHandle with
            | none => exact absurd (hrn hrep) (by simp)
            | some hr_id => exact ⟨hr_id, rfl, hrm hr_id hrep⟩
          · dsimp only [st₄] at ht; rw [Function.update_of_ne htt] at ht
            obtain ⟨hn, hme, hrm, hrn⟩ := hp3'.tok_handles_valid t r ht
            refine ⟨hn, hme, ?_⟩
            cases hrep : r.repHandle with
            | none => exact absurd (hrn hrep) (by simp)
            | some hr_id => exact ⟨hr_id, rfl, hrm hr_id hrep⟩
        occ_of_active := fun q hq => by
          by_cases hqp : q = p
          · subst hqp
            exact ⟨τ, rec', Function.update_self _ _ _, Function.update_self _ _ _,
              List.mem_append_right _ (List.mem_singleton.mpr rfl), hkm_rec⟩
          · obtain ⟨t, r, ho, ht, hpq, hkm⟩ := hp3'.occ_of_surviving q hq hqp
            by_cases htt : t = τ
            · subst t; rw [hft] at ht; cases Option.some.inj ht
              exact ⟨τ, rec', by dsimp only [st₄]; rw [Function.update_of_ne hqp]; exact ho,
                Function.update_self _ _ _, List.mem_append_left _ hpq, hkm⟩
            · exact ⟨t, r, by dsimp only [st₄]; rw [Function.update_of_ne hqp]; exact ho,
                by dsimp only [st₄]; rw [Function.update_of_ne htt]; exact ht, hpq, hkm⟩
        occToken_none_of_inactive := fun q hq => by
          have hqp : q ≠ p := fun heq => hq (heq ▸ hact_p)
          dsimp only [st₄]; rw [Function.update_of_ne hqp]
          exact hp3'.occToken_none_of_not_surviving q (fun h' => hq h'.1)
        tok_occ_valid := fun t r ht => by
          by_cases htt : t = τ
          · subst t; dsimp only [st₄] at ht; rw [Function.update_self] at ht
            cases Option.some.inj ht
            obtain ⟨hn, hme, _⟩ := hp3'.tok_occ_valid τ rec hft
            refine ⟨List.nodup_append.mpr ⟨hn, List.nodup_singleton p, fun x hx y hy => by
                rw [List.mem_singleton] at hy; subst hy; exact fun heq => hp_not_mem (heq ▸ hx)⟩,
              by simp [rec'], ?_⟩
            intro q hq
            rcases List.mem_append.mp hq with hq1 | hq2
            · obtain ⟨hactq, hqne, ho, hkm⟩ := hme q hq1
              exact ⟨hactq, by dsimp only [st₄]; rw [Function.update_of_ne hqne]; exact ho, hkm⟩
            · rw [List.mem_singleton] at hq2; subst hq2
              exact ⟨hact_p, Function.update_self _ _ _, hkm_rec.symm⟩
          · dsimp only [st₄] at ht; rw [Function.update_of_ne htt] at ht
            obtain ⟨hn, hme, hne⟩ := hp3'.tok_occ_valid t r ht
            have hne_nil : r.occQueue ≠ [] := fun he => by
              rcases hne he with heq | ⟨_, hkm_r⟩
              · cases heq
              · have h1 := (hp3'.nodeToken_iff _ _).mpr ⟨r, ht, hkm_r⟩
                have h2 := (hp3'.nodeToken_iff _ _).mpr ⟨rec, hft, hkm_rec⟩
                exact htt (Option.some.inj (h1.symm.trans h2))
            refine ⟨hn, hne_nil, ?_⟩
            intro q hq
            obtain ⟨hactq, hqne, ho, hkm⟩ := hme q hq
            exact ⟨hactq, by dsimp only [st₄]; rw [Function.update_of_ne hqne]; exact ho, hkm⟩
        repairList_empty := hrl3' }
    refine ⟨hinv4, fun q hq hq' => ?_, by
      have hrl_eq : st₂.repairList.length = st₁.repairList.length := congrArg List.length hrl2
      omega⟩
    have hqp : q ≠ p := by
      have := hq.1; have := hq.2.2
      simp only [p, T', List.length_append, List.length_singleton]; omega
    rw [Function.update_of_ne hqp, hocc3']
    exact hocc3_persist q hq hq'
  · -- `¬ IsActiveKmerPos d k T' p`: NO position is active in `T'`, hence NO active tokens exist!
    have hno_act : ∀ q, ¬ IsActiveKmerPos d k T' q := fun q hq => hact_p (active_last_of_active hq)
    have hno_tok : ∀ t r, st₃.tokenOf t = some r → False := fun t r ht => by
      obtain ⟨_, hme, hne⟩ := hp3.tok_occ_valid t r ht
      cases hq : r.occQueue with
      | nil =>
        rcases hne hq with heq | ⟨hact, _⟩
        · cases heq
        · exact hact_p hact
      | cons x xs =>
        exact hno_act x (hme x (hq ▸ List.mem_cons_self)).1
    refine ⟨?_, fun q _ hq' => (hno_act q hq').elim, by
      have hrl_eq : st₂.repairList.length = st₁.repairList.length := congrArg List.length hrl2
      change (w₁ + w₂ + w₃ + 0) + totalHandles st₃ ≤ totalHandles st + 6 + 6 * events.length
      omega⟩
    exact
      { tok_fresh := fun t r ht => (hno_tok t r ht).elim
        nodeToken_iff := hp3.nodeToken_iff
        handle_is_leaf := hp3.handle_is_leaf
        leaf_has_handle := hp3.leaf_has_handle
        handle_pos_inj := hp3.handle_pos_inj
        handle_tok_sound := hp3.handle_tok_sound
        handle_attached_of_active := fun _ _ _ hact => (hno_act _ hact).elim
        tok_handles_valid := fun t r ht => (hno_tok t r ht).elim
        occ_of_active := fun q hq => (hno_act q hq).elim
        occToken_none_of_inactive := fun q _ =>
          hp3.occToken_none_of_not_surviving q (fun h => hno_act q h.1)
        tok_occ_valid := fun t r ht => (hno_tok t r ht).elim
        repairList_empty := rfl }

end Papers.arxiv_2607_00389
