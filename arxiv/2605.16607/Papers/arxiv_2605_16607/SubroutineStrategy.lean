module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Dobák, Eion Mulrenin, "Recursive
   upper bounds for the vertex online Ramsey game with applications to hypergraph Ramsey
   numbers", arXiv:2605.16607, https://arxiv.org/abs/2605.16607. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16607.SubroutineDefs

/-!
# Builder's Recursive Subroutine Strategy and Single-Round Invariants

Formalization of Builder's recursive $k$-uniform strategy from a $(k - 1)$-uniform strategy in
the multicolor vertex online Ramsey game (`arXiv:2605.16607`), verified under standard Lean
axioms: `subroutineStrategy`, round non-pass legality, `subroutineFinalState`, and exact
single-round edge/prefix invariants.

## Source correspondence

Corresponds to the recursive $k$-uniform Builder construction in Section 2 of
`paper.tex` (`arXiv:2605.16607`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_16607

/-! ### 1. Recursive Subroutine Strategy and Legality -/

private def translateSubRound {k : ℕ} (hk : 2 ≤ k) {κ : Type*} (r : ℕ)
    (active : List ℕ) (hact_nodup : active.Nodup) (hact_lt : ∀ x ∈ active, x < r)
    (i : ℕ) (hi_lt : i < r) (hi_notin : i ∉ active) {subLen : ℕ} (hlen : subLen = active.length) :
    ∀ {subSeen : Finset (Finset ℕ)},
      Finset.VertexOnlineRound subLen (k - 1) κ subSeen → List (Finset ℕ × κ) →
      (∀ {seen' : Finset (Finset ℕ)}, (∀ b ∈ seen', b ⊆ (active ++ [i]).toFinset) →
        List (Finset ℕ × κ) → Finset.VertexOnlineRound r k κ seen') →
      ∀ {seen : Finset (Finset ℕ)}, (∀ b ∈ seen, b ⊆ (active ++ [i]).toFinset) →
        (∀ b ∈ seen, i ∈ b → ∃ sb ∈ subSeen, ∃ hsb : sb ⊆ Finset.range active.length,
          b = insert i (liftActiveSubset active hact_nodup sb hsb)) →
        Finset.VertexOnlineRound r k κ seen
  | _, .stop, subCur, cont, _, hseen_sub, _ => cont hseen_sub subCur
  | _, .ask subBase hsub_range hsub_card hsub_fresh subNext, subCur, cont, seen,
      hseen_sub, hseen_i =>
    let hsb : subBase ⊆ Finset.range active.length := hlen ▸ hsub_range
    let lifted := liftActiveSubset active hact_nodup subBase hsb; let base := insert i lifted
    have hi_not_lifted : i ∉ lifted := fun hm ↦
      hi_notin (List.mem_toFinset.mp (liftActiveSubset_subset_toFinset _ _ _ _ hm))
    have hbase_range : base ⊆ Finset.range r := Finset.insert_subset_iff.mpr
      ⟨Finset.mem_range.mpr hi_lt, liftActiveSubset_subset_range hact_lt⟩
    have hbase_card : base.card = k - 1 := by
      rw [Finset.card_insert_of_notMem hi_not_lifted, card_liftActiveSubset, hsub_card]; omega
    have hbase_fresh : base ∉ seen := fun hmem ↦ by
      obtain ⟨sb, hsb_mem, hsb_sub, heq⟩ := hseen_i base hmem (Finset.mem_insert_self i lifted)
      have hi_not_sb : i ∉ liftActiveSubset active hact_nodup sb hsb_sub := fun hm ↦
        hi_notin (List.mem_toFinset.mp (liftActiveSubset_subset_toFinset _ _ _ _ hm))
      have hlifted_eq : lifted = liftActiveSubset active hact_nodup sb hsb_sub := by
        have h_er := congrArg (fun s ↦ s.erase i) heq; dsimp only [base] at h_er
        rwa [Finset.erase_insert hi_not_lifted, Finset.erase_insert hi_not_sb] at h_er
      exact hsub_fresh (liftActiveSubset_injective hact_nodup hlifted_eq ▸ hsb_mem)
    .ask base hbase_range hbase_card hbase_fresh fun c ↦
      translateSubRound hk r active hact_nodup hact_lt i hi_lt hi_notin hlen
        (subNext c) (subCur ++ [(subBase, c)]) cont
        (fun b hb ↦ (Finset.mem_insert.mp hb).elim (fun hb_eq x hx ↦ by
          rw [hb_eq] at hx; rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil]
          exact (Finset.mem_insert.mp hx).elim (fun hxi ↦ by simp [hxi]) fun hxl ↦
            Finset.mem_union_left _
              (liftActiveSubset_subset_toFinset active hact_nodup subBase hsb hxl))
          (hseen_sub b))
        (fun b hb hib ↦ (Finset.mem_insert.mp hb).elim
          (fun hb_eq ↦ ⟨subBase, Finset.mem_insert_self _ _, hsb, hb_eq⟩)
          fun hb_old ↦ let ⟨sb, hm, hs, he⟩ := hseen_i b hb_old hib
            ⟨sb, Finset.mem_insert_of_mem hm, hs, he⟩)

private noncomputable def subroutineLoop {k : ℕ} (hk : 2 ≤ k) {κ : Type*}
    (B_sub : Finset.VertexOnlineStrategy (k - 1) κ) (past : List (List (Finset ℕ × κ))) :
    ℕ → ∀ (active : List ℕ), active.Nodup → (∀ x ∈ active, x < past.length) →
      ∀ (subPast : List (List (Finset ℕ × κ))), subPast.length = active.length →
      ∀ {seen : Finset (Finset ℕ)}, (∀ b ∈ seen, b ⊆ active.toFinset) →
      Finset.VertexOnlineRound past.length k κ seen
  | 0, _, _, _, _, _, _, _ => .stop
  | rem + 1, active, hact_nodup, hact_lt, subPast, hlen, _, hseen =>
    match hnext : nextActiveVertex? k past active (subPast.flatten.map Prod.snd) with
    | none => .stop
    | some i =>
      have hsome := nextActiveVertex?_eq_some_iff.mp hnext
      have hi_lt : i < past.length := hsome.1; have hi_notin : i ∉ active := hsome.2.1
      have hact'_nodup : (active ++ [i]).Nodup := List.nodup_append.mpr
        ⟨hact_nodup, List.nodup_singleton i, fun _ hx _ hy hxy ↦
          hi_notin (by rw [List.mem_singleton.mp hy] at hxy; exact hxy ▸ hx)⟩
      have hact'_lt : ∀ x ∈ active ++ [i], x < past.length := fun x hx ↦
        (List.mem_append.mp hx).elim (hact_lt x) fun hx' ↦ (List.mem_singleton.mp hx') ▸ hi_lt
      translateSubRound hk past.length active hact_nodup hact_lt i hi_lt hi_notin hlen
        (B_sub subPast) []
        (fun hseen' subCur_final ↦
          subroutineLoop hk B_sub past rem (active ++ [i]) hact'_nodup hact'_lt
            (subPast ++ [subCur_final]) (by simp [hlen]) hseen')
        (fun b hb ↦ (hseen b hb).trans (by simp))
        (fun b hb hib ↦ absurd (List.mem_toFinset.mp (hseen b hb hib)) hi_notin)

/-- Builder's recursive `k`-uniform vertex online Ramsey strategy constructed from `B_sub`. -/
noncomputable def subroutineStrategy (k : ℕ) {κ : Type*}
    (B_sub : Finset.VertexOnlineStrategy (k - 1) κ) : Finset.VertexOnlineStrategy k κ := fun past ↦
  if hk : 2 ≤ k then
    if _hp : k - 1 ≤ past.length then
      subroutineLoop hk B_sub past past.length [] List.nodup_nil (by simp) [] rfl (by simp)
    else .stop
  else .stop

/-- For `k < 2`, `subroutineStrategy` returns `.stop`. -/
@[simp]
theorem subroutineStrategy_of_lt_two {k : ℕ} {κ : Type*}
    (B_sub : Finset.VertexOnlineStrategy (k - 1) κ) (hk : k < 2)
    (past : List (List (Finset ℕ × κ))) :
    subroutineStrategy k B_sub past = .stop := by simp [subroutineStrategy, Nat.not_le.mpr hk]

/-- For `past.length < k - 1`, `subroutineStrategy` returns `.stop`. -/
@[simp]
theorem subroutineStrategy_of_lt_pred {k : ℕ} {κ : Type*}
    (B_sub : Finset.VertexOnlineStrategy (k - 1) κ) {past : List (List (Finset ℕ × κ))}
    (hp : past.length < k - 1) :
    subroutineStrategy k B_sub past = .stop := by
  unfold subroutineStrategy; split_ifs <;> [omega; rfl; rfl]

/-- Legality of `B_sub` implies legality of `subroutineStrategy k B_sub` for `2 ≤ k`. -/
theorem isLegalVertexOnlineStrategy_subroutineStrategy {k : ℕ} {κ : Type*}
    {B_sub : Finset.VertexOnlineStrategy (k - 1) κ} (hk : 2 ≤ k)
    (hB : Finset.IsLegalVertexOnlineStrategy (k - 1) B_sub) :
    Finset.IsLegalVertexOnlineStrategy k (subroutineStrategy k B_sub) := by
  rw [Finset.isLegalVertexOnlineStrategy_iff]; intro past hp_len
  have hp : k - 1 ≤ past.length := by omega
  unfold subroutineStrategy; simp only [hk, hp, ↓reduceDIte]
  suffices hstep : ∀ (f : ℕ) (_hf : f ≤ k - 2) (rem : ℕ) (_hrem : past.length - f = rem)
      (hact_nodup : (List.range f).Nodup) (hact_lt : ∀ x ∈ List.range f, x < past.length)
      (hlen : (List.replicate f ([] : List (Finset ℕ × κ))).length = (List.range f).length)
      {seen : Finset (Finset ℕ)} (hseen : ∀ b ∈ seen, b ⊆ (List.range f).toFinset),
      subroutineLoop hk B_sub past rem (List.range f) hact_nodup hact_lt
        (List.replicate f []) hlen hseen ≠ .stop by
    simpa using hstep 0 (Nat.zero_le _) past.length (by simp) List.nodup_nil (by simp) rfl (by simp)
  intro f hf; induction hd : (k - 2) - f generalizing f with
  | zero =>
    have hf_eq : f = k - 2 := by omega
    subst f; intro rem hrem hact_nodup hact_lt hlen seen hseen
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨past.length - (k - 1), by omega⟩
    have hnext : nextActiveVertex? k past (List.range (k - 2))
        ((List.replicate (k - 2) ([] : List (Finset ℕ × κ))).flatten.map Prod.snd) =
        some (k - 2) := by simpa using nextActiveVertex?_range_of_lt past (by omega) (by omega)
    unfold subroutineLoop; split
    · rename_i heq; rw [hnext] at heq; simp at heq
    · rename_i j heq; have hj : j = k - 2 := Option.some.inj (heq.symm.trans hnext)
      subst j
      have hne : B_sub (List.replicate (k - 2) []) ≠ .stop := hB _ (by simp; omega)
      cases hB_eq : B_sub (List.replicate (k - 2) []) with
      | stop => exact absurd hB_eq hne
      | ask _ _ _ _ _ => simp [translateSubRound]
  | succ d ih =>
    have hf_lt : f < k - 2 := by omega
    intro rem hrem hact_nodup hact_lt hlen seen hseen
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨past.length - (f + 1), by omega⟩
    have hnext : nextActiveVertex? k past (List.range f)
        ((List.replicate f ([] : List (Finset ℕ × κ))).flatten.map Prod.snd) = some f := by
      simpa using nextActiveVertex?_range_of_lt past (by omega) (by omega)
    have hB_stop : B_sub (List.replicate f []) = .stop :=
      Finset.VertexOnlineRound.eq_stop_of_lt (by simp; omega) _
    unfold subroutineLoop; split
    · rename_i heq; rw [hnext] at heq; simp at heq
    · rename_i j heq; have hj : j = f := Option.some.inj (heq.symm.trans hnext); subst j
      rw [hB_stop]; unfold translateSubRound
      have h_ih := ih (f + 1) (by omega) (by omega) rem' (by omega) List.nodup_range
        (fun x hx ↦ by rw [List.mem_range] at hx; omega) (by simp)
        (seen := seen) fun b hb ↦ (hseen b hb).trans (by simp [List.range_succ])
      simpa [List.range_succ, List.replicate_succ'] using h_ih

/-! ### 2. Subroutine Execution Trace and Single-Round Invariants -/

private lemma playVertexOnlineRound_translateSubRound {k : ℕ} (hk : 2 ≤ k) {κ : Type*}
    (t : κ → ℕ) (P : Finset.OnlinePainter κ) (r : ℕ)
    (active : List ℕ) (hact_nodup : active.Nodup) (hact_lt : ∀ x ∈ active, x < r)
    (i : ℕ) (hi_lt : i < r) (hi_notin : i ∉ active) {subLen : ℕ} (hlen : subLen = active.length)
    {subSeen : Finset (Finset ℕ)} (subRnd : Finset.VertexOnlineRound subLen (k - 1) κ subSeen)
    (edges cur subCur : List (Finset ℕ × κ))
    (cont : ∀ {seen' : Finset (Finset ℕ)}, (∀ b ∈ seen', b ⊆ (active ++ [i]).toFinset) →
      List (Finset ℕ × κ) → Finset.VertexOnlineRound r k κ seen')
    {seen : Finset (Finset ℕ)} (hseen_sub : ∀ b ∈ seen, b ⊆ (active ++ [i]).toFinset)
    (hseen_i : ∀ b ∈ seen, i ∈ b → ∃ sb ∈ subSeen, ∃ hsb : sb ⊆ Finset.range active.length,
      b = insert i (liftActiveSubset active hact_nodup sb hsb)) :
    ∃ (seen' : Finset (Finset ℕ)) (hseen' : ∀ b ∈ seen', b ⊆ (active ++ [i]).toFinset),
      let subRes := evalSubRound k t P r active hact_nodup i hlen subRnd edges cur subCur
      Finset.playVertexOnlineRound k t P r
        (translateSubRound hk r active hact_nodup hact_lt i hi_lt hi_notin hlen subRnd subCur cont
          hseen_sub hseen_i) edges cur =
      if subRes.2.2.2 then (subRes.1, subRes.2.1, true)
      else Finset.playVertexOnlineRound k t P r
        (cont hseen' subRes.2.2.1) subRes.1 subRes.2.1 := by
  induction subRnd generalizing edges cur subCur seen with
  | stop => exact ⟨seen, hseen_sub, by simp [evalSubRound_stop, translateSubRound]⟩
  | ask subBase hsub_range _ _ _ ih =>
    unfold translateSubRound; rw [evalSubRound_ask, Finset.playVertexOnlineRound_ask]; dsimp only
    by_cases hmono : Finset.HasMonoClique k t (r + 1)
        (edges ++ [(insert r (insert i
          (liftActiveSubset active hact_nodup subBase (hlen ▸ hsub_range))),
          P edges (insert r (insert i
            (liftActiveSubset active hact_nodup subBase (hlen ▸ hsub_range)))))])
    · exact ⟨seen, hseen_sub, by simp only [hmono, ↓reduceIte]⟩
    · simp only [hmono, ↓reduceIte]; exact ih _ _ _ _ _ _

private noncomputable def subroutineRunLoop {k : ℕ} (hk : 2 ≤ k) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    (past : List (List (Finset ℕ × κ))) :
    ℕ → ∀ (st : SubroutineTrace κ), st.active.Nodup → st.subPast.length = st.active.length →
      SubroutineTrace κ
  | 0, st, _, _ => st
  | rem + 1, st, hact_nodup, hlen =>
    if st.won then st
    else
      match hnext : nextActiveVertex? k past st.active (st.subPast.flatten.map Prod.snd) with
      | none => st
      | some i =>
        have hi_notin : i ∉ st.active := (nextActiveVertex?_eq_some_iff.mp hnext).2.1
        have hact'_nodup : (st.active ++ [i]).Nodup := List.nodup_append.mpr
          ⟨hact_nodup, List.nodup_singleton i, fun _ hx _ hy hxy ↦
            hi_notin (by rw [List.mem_singleton.mp hy] at hxy; exact hxy ▸ hx)⟩
        let subRes := evalSubRound k t P past.length st.active hact_nodup i hlen
          (B_sub st.subPast) st.edges st.cur []
        let newSubEdges := subRes.2.2.1.map fun p ↦ (insert st.active.length p.1, p.2)
        if subRes.2.2.2 then
          { active := st.active ++ [i], subPast := st.subPast,
            subEdges := st.subEdges ++ newSubEdges, cur := subRes.2.1, edges := subRes.1,
            won := true }
        else
          subroutineRunLoop hk t P B_sub past rem
            { active := st.active ++ [i], subPast := st.subPast ++ [subRes.2.2.1],
              subEdges := st.subEdges ++ newSubEdges, cur := subRes.2.1, edges := subRes.1,
              won := false } hact'_nodup (by simp [hlen])

/-- Terminal subroutine trace of round `past.length` after executing `subroutineStrategy`. -/
noncomputable def subroutineFinalState (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    (past : List (List (Finset ℕ × κ))) (edges₀ : List (Finset ℕ × κ)) : SubroutineTrace κ :=
  let init : SubroutineTrace κ :=
    { active := [], subPast := [], subEdges := [], cur := [], edges := edges₀, won := false }
  if hk : 2 ≤ k then
    if _hp : k - 1 ≤ past.length then
      subroutineRunLoop hk t P B_sub past past.length init List.nodup_nil rfl
    else init
  else init

/-- When `k < 2`, `subroutineFinalState` returns the trivial non-winning trace on `edges₀`. -/
@[simp]
theorem subroutineFinalState_of_lt_two {k : ℕ} {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ) (hk : k < 2)
    (past : List (List (Finset ℕ × κ))) (edges₀ : List (Finset ℕ × κ)) :
    subroutineFinalState k t P B_sub past edges₀ =
      { active := [], subPast := [], subEdges := [], cur := [], edges := edges₀, won := false } :=
  by simp [subroutineFinalState, Nat.not_le.mpr hk]

/-- When `past.length < k - 1`, `subroutineFinalState` returns the trivial non-winning trace on
`edges₀`. -/
@[simp]
theorem subroutineFinalState_of_lt_pred {k : ℕ} {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    {past : List (List (Finset ℕ × κ))} (hp : past.length < k - 1)
    (edges₀ : List (Finset ℕ × κ)) :
    subroutineFinalState k t P B_sub past edges₀ =
      { active := [], subPast := [], subEdges := [], cur := [], edges := edges₀, won := false } :=
  by simp [subroutineFinalState, Nat.not_le.mpr hp]

private lemma prefix_append_cases {α : Type*} {p a b : List α} (h : p <+: a ++ b) :
    p <+: a ∨ ∃ q, q <+: b ∧ p = a ++ q := by
  induction a generalizing p with
  | nil => exact Or.inr ⟨p, by simpa using h, rfl⟩
  | cons x xs ih =>
    rcases p with _ | ⟨y, ys⟩
    · exact Or.inl List.nil_prefix
    · rw [List.cons_append, List.cons_prefix_cons] at h; rcases h with ⟨rfl, hys⟩
      exact (ih hys).elim (fun hl ↦ Or.inl (List.cons_prefix_cons.mpr ⟨rfl, hl⟩))
        fun ⟨q, hq, heq⟩ ↦ Or.inr ⟨q, hq, by simp [heq]⟩

private lemma nodup_map_insert_of_notMem {s : ℕ} {l : List (Finset ℕ)}
    (hl : l.Nodup) (hnot : ∀ b ∈ l, s ∉ b) : (l.map (insert s)).Nodup := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.nodup_cons] at hl; rw [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨fun ⟨b, hb, heq⟩ ↦ hl.1 ?_, ih hl.2 (fun b hb ↦ hnot b (List.mem_cons_of_mem _ hb))⟩
    have her := congrArg (fun x ↦ x.erase s) heq
    rw [Finset.erase_insert (hnot b (List.mem_cons_of_mem _ hb)),
      Finset.erase_insert (hnot hd (List.mem_cons_self ..))] at her
    exact her ▸ hb

private structure RunLoopStateInv {k : ℕ} {κ : Type*} (t : κ → ℕ)
    (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    (past : List (List (Finset ℕ × κ))) (edges₀ : List (Finset ℕ × κ))
    (st : SubroutineTrace κ) : Prop where
  act_nodup : st.active.Nodup
  act_lt : ∀ x ∈ st.active, x < past.length
  act_le : st.active.length ≤ past.length
  of_not_won : st.won = false → st.subPast.length = st.active.length ∧
    nextActiveVertex? k past st.active (st.cur.map Prod.snd) = none ∧
    st.cur.map Prod.snd = st.subPast.flatten.map Prod.snd ∧
    st.subEdges = subPastToSubEdges st.subPast
  of_won : st.won = true → st.active.length = st.subPast.length + 1 ∧
    ∃ added, IsPartialTranscript (B_sub st.subPast) added ∧
      st.subEdges = subPastToSubEdges st.subPast ++
        added.map (fun p ↦ (insert st.subPast.length p.1, p.2))
  next_at : ∀ f (_hf : f < st.active.length),
    nextActiveVertex? k past (st.active.take f)
      ((st.subPast.take f).flatten.map Prod.snd) = some st.active[f]
  sub_tr : ∀ h (_hh : h < st.subPast.length),
    IsSubRoundTranscript (B_sub (st.subPast.take h)) st.subPast[h]
  se_nd : (st.subEdges.map Prod.fst).Nodup
  se_mem : ∀ p ∈ st.subEdges, p.1 ⊆ Finset.range st.active.length ∧ p.1.card = k - 1
  se_take_iff : ∀ f ≤ st.subPast.length, ∀ e_sub ⊆ Finset.range f, ∀ c,
    (e_sub, c) ∈ st.subEdges ↔ (e_sub, c) ∈ subPastToSubEdges (st.subPast.take f)
  cur_len : st.cur.length = st.subEdges.length
  cur_col : st.cur.map Prod.snd = st.subEdges.map Prod.snd
  edges_eq : st.edges = edges₀ ++
    st.subEdges.map (fun p ↦ (insert past.length (liftIndexSubset st.active p.1), p.2))
  no_prefix : ¬ Finset.HasMonoClique k t (past.length + 1) edges₀ →
    ∀ pfx, pfx <+: st.subEdges → (st.won = false ∨ pfx ≠ st.subEdges) →
      ¬ Finset.HasMonoClique k t (past.length + 1)
        (edges₀ ++
          pfx.map (fun p ↦ (insert past.length (liftIndexSubset st.active p.1), p.2)))

private structure RunLoopStepInv {k : ℕ} {κ : Type*} (t : κ → ℕ)
    (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    (past : List (List (Finset ℕ × κ))) (edges₀ : List (Finset ℕ × κ))
    (rem : ℕ) (st : SubroutineTrace κ) : Prop where
  won_false : st.won = false
  rem_eq : st.active.length + rem = past.length
  next_at : ∀ f (_hf : f < st.active.length),
    nextActiveVertex? k past (st.active.take f)
      ((st.subPast.take f).flatten.map Prod.snd) = some st.active[f]
  sub_tr : ∀ h (_hh : h < st.subPast.length),
    IsSubRoundTranscript (B_sub (st.subPast.take h)) st.subPast[h]
  se_eq : st.subEdges = subPastToSubEdges st.subPast
  se_nd : (st.subEdges.map Prod.fst).Nodup
  se_mem : ∀ p ∈ st.subEdges, p.1 ⊆ Finset.range st.active.length ∧ p.1.card = k - 1
  cur_fl : st.cur.map Prod.snd = st.subPast.flatten.map Prod.snd
  cur_len : st.cur.length = st.subEdges.length
  cur_col : st.cur.map Prod.snd = st.subEdges.map Prod.snd
  edges_eq : st.edges = edges₀ ++
    st.subEdges.map (fun p ↦ (insert past.length (liftIndexSubset st.active p.1), p.2))
  no_prefix : ¬ Finset.HasMonoClique k t (past.length + 1) edges₀ →
    ∀ pfx, pfx <+: st.subEdges →
      ¬ Finset.HasMonoClique k t (past.length + 1)
        (edges₀ ++ pfx.map (fun p ↦ (insert past.length (liftIndexSubset st.active p.1), p.2)))

private lemma runLoopStepInv_to_stateInv {k : ℕ} {κ : Type*} {t : κ → ℕ}
    {B_sub : Finset.VertexOnlineStrategy (k - 1) κ} {past : List (List (Finset ℕ × κ))}
    {edges₀ : List (Finset ℕ × κ)} {rem : ℕ} {st : SubroutineTrace κ}
    (hinv : RunLoopStepInv t B_sub past edges₀ rem st) (hact : st.active.Nodup)
    (hlen : st.subPast.length = st.active.length) (hlt : ∀ x ∈ st.active, x < past.length)
    (hnone : nextActiveVertex? k past st.active (st.cur.map Prod.snd) = none) :
    RunLoopStateInv t B_sub past edges₀ st :=
  { act_nodup := hact, act_lt := hlt, act_le := by have := hinv.rem_eq; omega
    of_not_won := fun _ ↦ ⟨hlen, hnone, hinv.cur_fl, hinv.se_eq⟩
    of_won := fun h ↦ by simp [hinv.won_false] at h
    next_at := hinv.next_at, sub_tr := hinv.sub_tr, se_nd := hinv.se_nd, se_mem := hinv.se_mem
    se_take_iff := fun f hf e_sub he c ↦ by
      rw [hinv.se_eq]; exact mem_subPastToSubEdges_take_iff _ hf he c
    cur_len := hinv.cur_len, cur_col := hinv.cur_col, edges_eq := hinv.edges_eq
    no_prefix := fun hinit pfx hpfx _ ↦ hinv.no_prefix hinit pfx hpfx }

private lemma no_prefix_step_lemma {k : ℕ} {κ : Type*} {t : κ → ℕ}
    {B_sub : Finset.VertexOnlineStrategy (k - 1) κ} {past : List (List (Finset ℕ × κ))}
    {edges₀ : List (Finset ℕ × κ)} {rem : ℕ} {st₀ : SubroutineTrace κ}
    (hinv : RunLoopStepInv t B_sub past edges₀ (rem + 1) st₀)
    {i : ℕ} {added q : List (Finset ℕ × κ)}
    (hlub : ∀ p ∈ added, insert i (liftIndexSubset st₀.active p.1) =
      liftIndexSubset (st₀.active ++ [i]) (insert st₀.active.length p.1))
    (hed_old : ∀ pfx : List (Finset ℕ × κ), (∀ p ∈ pfx, p ∈ st₀.subEdges) →
      pfx.map (fun p ↦ (insert past.length (liftIndexSubset st₀.active p.1), p.2)) =
      pfx.map (fun p ↦ (insert past.length (liftIndexSubset (st₀.active ++ [i]) p.1), p.2)))
    (hq_pfx : q <+: added.map fun p ↦ (insert st₀.active.length p.1, p.2))
    (hq_no : ¬ Finset.HasMonoClique k t (past.length + 1) st₀.edges →
      ∀ q₀, q₀ <+: added → q = q₀.map (fun p ↦ (insert st₀.active.length p.1, p.2)) →
        ¬ Finset.HasMonoClique k t (past.length + 1)
          (st₀.edges ++ q₀.map (fun p ↦ (insert past.length
            (insert i (liftIndexSubset st₀.active p.1)), p.2))))
    (hinit : ¬ Finset.HasMonoClique k t (past.length + 1) edges₀) :
    ¬ Finset.HasMonoClique k t (past.length + 1)
      (edges₀ ++ (st₀.subEdges ++ q).map
        (fun p ↦ (insert past.length (liftIndexSubset (st₀.active ++ [i]) p.1), p.2))) := by
  rcases hq_pfx with ⟨_, hrem_q⟩; let q₀ := added.take q.length
  have hq_map : q = q₀.map fun p ↦ (insert st₀.active.length p.1, p.2) := by
    have h1 := congrArg (List.take q.length) hrem_q
    rw [List.take_left, ← List.map_take] at h1; exact h1
  have hq₀_pfx : q₀ <+: added := List.take_prefix _ _
  have hstep := hq_no (by rw [hinv.edges_eq]; exact hinv.no_prefix hinit _ List.prefix_rfl)
    q₀ hq₀_pfx hq_map
  rw [hinv.edges_eq, List.append_assoc] at hstep
  rw [List.map_append, ← List.append_assoc, ← hed_old st₀.subEdges (fun _ h ↦ h),
    List.append_assoc, hq_map, List.map_map]
  have hmap_sub : q₀.map (fun p ↦ (insert past.length (liftIndexSubset
        (st₀.active ++ [i]) (insert st₀.active.length p.1)), p.2)) =
      q₀.map (fun p ↦ (insert past.length (insert i (liftIndexSubset st₀.active p.1)), p.2)) :=
    List.map_congr_left fun p hp ↦ by rw [hlub p (hq₀_pfx.subset hp)]
  change ¬ Finset.HasMonoClique k t (past.length + 1) (edges₀ ++
    (st₀.subEdges.map (fun p ↦ (insert past.length (liftIndexSubset st₀.active p.1), p.2)) ++
      q₀.map fun p ↦ (insert past.length
        (liftIndexSubset (st₀.active ++ [i]) (insert st₀.active.length p.1)), p.2)))
  rw [hmap_sub]; exact hstep

private lemma subroutineRunLoop_step_aux {k : ℕ} (hk : 2 ≤ k) {κ : Type*} (t : κ → ℕ)
    (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    (past : List (List (Finset ℕ × κ))) (edges₀ : List (Finset ℕ × κ))
    (st₀ : SubroutineTrace κ) (hact₀ : st₀.active.Nodup)
    (hlen₀ : st₀.subPast.length = st₀.active.length) (i : ℕ)
    (hnext : nextActiveVertex? k past st₀.active (st₀.subPast.flatten.map Prod.snd) = some i)
    (rem : ℕ) (hinv : RunLoopStepInv t B_sub past edges₀ (rem + 1) st₀)
    {added : List (Finset ℕ × κ)}
    (hadded_mem : ∀ p ∈ added,
      p.1 ⊆ Finset.range st₀.active.length ∧ p.1.card = k - 2 ∧ p.1 ∉ (∅ : Finset _))
    (hadded_nd : (added.map Prod.fst).Nodup)
    (hact'_nodup : (st₀.active ++ [i]).Nodup) :
    let newSubEdges := added.map fun p ↦ (insert st₀.active.length p.1, p.2)
    (∀ p ∈ added, insert i (liftIndexSubset st₀.active p.1) =
        liftIndexSubset (st₀.active ++ [i]) (insert st₀.active.length p.1)) ∧
      (∀ pfx : List (Finset ℕ × κ), (∀ p ∈ pfx, p ∈ st₀.subEdges) →
        pfx.map (fun p ↦ (insert past.length (liftIndexSubset st₀.active p.1), p.2)) =
        pfx.map (fun p ↦ (insert past.length (liftIndexSubset (st₀.active ++ [i]) p.1), p.2))) ∧
      ((st₀.subEdges ++ newSubEdges).map Prod.fst).Nodup ∧
      (∀ p ∈ st₀.subEdges ++ newSubEdges,
        p.1 ⊆ Finset.range (st₀.active ++ [i]).length ∧ p.1.card = k - 1) ∧
      (∀ f (_hf : f < (st₀.active ++ [i]).length),
        nextActiveVertex? k past ((st₀.active ++ [i]).take f)
          ((st₀.subPast.take f).flatten.map Prod.snd) = some (st₀.active ++ [i])[f]) := by
  intro newSubEdges
  have hlub : ∀ p ∈ added, insert i (liftIndexSubset st₀.active p.1) =
      liftIndexSubset (st₀.active ++ [i]) (insert st₀.active.length p.1) := fun p hp ↦ by
    have hsub_p := (hadded_mem p hp).1
    have hsub_ins : insert st₀.active.length p.1 ⊆ Finset.range (st₀.active ++ [i]).length :=
      fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ by simp [h]) fun hxp ↦
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp (hsub_p hxp)) (by simp))
    rw [liftIndexSubset_eq_liftActiveSubset hact'_nodup hsub_ins,
      liftIndexSubset_eq_liftActiveSubset hact₀ hsub_p,
      liftActiveSubset_insert hact'_nodup (by simp) hsub_ins,
      show (st₀.active ++ [i])[st₀.active.length]'(by simp) = i by simp,
      liftActiveSubset_append_of_subset hact₀ hact'_nodup hsub_p]
  refine ⟨hlub, fun pfx hpfx ↦ List.map_congr_left fun p hp ↦
      by rw [liftIndexSubset_append_of_subset (hinv.se_mem p (hpfx p hp)).1], ?_, ?_, ?_⟩
  · rw [List.map_append, List.nodup_append]; refine ⟨hinv.se_nd, ?_, ?_⟩
    · have hm : newSubEdges.map Prod.fst =
          (added.map Prod.fst).map (insert st₀.active.length) := by
        simp [newSubEdges, List.map_map]
      rw [hm]
      exact nodup_map_insert_of_notMem hadded_nd fun b hb hs ↦ by
        rcases List.mem_map.mp hb with ⟨p, hp, rfl⟩
        exact (Nat.lt_irrefl _) (Finset.mem_range.mp ((hadded_mem p hp).1 hs))
    · intro e₁ he₁ e₂ he₂ heq; rcases List.mem_map.mp he₁ with ⟨p₁, hp₁, rfl⟩
      rcases List.mem_map.mp he₂ with ⟨q_p, hq_p, hq_fst⟩
      rcases List.mem_map.mp hq_p with ⟨q, _, rfl⟩
      have hmem : st₀.active.length ∈ p₁.1 := (hq_fst.trans heq.symm) ▸ Finset.mem_insert_self _ _
      exact (Nat.lt_irrefl _) (Finset.mem_range.mp ((hinv.se_mem p₁ hp₁).1 hmem))
  · intro p hp; rcases List.mem_append.mp hp with hp₀ | hp_new
    · exact ⟨(hinv.se_mem p hp₀).1.trans (Finset.range_mono (by simp)), (hinv.se_mem p hp₀).2⟩
    · rcases List.mem_map.mp hp_new with ⟨q, hq, rfl⟩
      obtain ⟨hq_sub, hq_card, _⟩ := hadded_mem q hq
      refine ⟨Finset.insert_subset_iff.mpr ⟨by simp,
        hq_sub.trans (Finset.range_mono (by simp))⟩, ?_⟩
      rw [Finset.card_insert_of_notMem (fun hm ↦ (Nat.lt_irrefl _)
        (Finset.mem_range.mp (hq_sub hm))), hq_card]; omega
  · intro f hf; rw [List.length_append, List.length_singleton] at hf
    rcases Nat.lt_succ_iff_lt_or_eq.mp hf with hf_lt | rfl
    · rw [List.take_append_of_le_length (Nat.le_of_lt hf_lt), List.getElem_append_left hf_lt]
      exact hinv.next_at f hf_lt
    · rw [show (st₀.active ++ [i]).take st₀.active.length = st₀.active by simp,
        show st₀.subPast.take st₀.active.length = st₀.subPast by
          rw [← hlen₀]; exact List.take_of_length_le le_rfl,
        show (st₀.active ++ [i])[st₀.active.length]'(by simp) = i by simp]; exact hnext

private lemma subroutineRunLoop_invariant {k : ℕ} (hk : 2 ≤ k) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    (past : List (List (Finset ℕ × κ))) (edges₀ : List (Finset ℕ × κ)) :
    ∀ (rem : ℕ) (st₀ : SubroutineTrace κ) (hact₀ : st₀.active.Nodup)
      (hlen₀ : st₀.subPast.length = st₀.active.length) (hlt₀ : ∀ x ∈ st₀.active, x < past.length)
      {seen₀ : Finset (Finset ℕ)} (hseen₀ : ∀ b ∈ seen₀, b ⊆ st₀.active.toFinset),
      RunLoopStepInv t B_sub past edges₀ rem st₀ →
      let st := subroutineRunLoop hk t P B_sub past rem st₀ hact₀ hlen₀
      Finset.playVertexOnlineRound k t P past.length
          (subroutineLoop hk B_sub past rem st₀.active hact₀ hlt₀ st₀.subPast hlen₀ hseen₀)
          st₀.edges st₀.cur = (st.edges, st.cur, st.won) ∧
        RunLoopStateInv t B_sub past edges₀ st := by
  intro rem; induction rem with
  | zero =>
    intro st₀ hact₀ hlen₀ hlt₀ seen₀ hseen₀ hinv
    have hnone : nextActiveVertex? k past st₀.active (st₀.cur.map Prod.snd) = none := by
      rw [nextActiveVertex?_eq_none_iff]; intro i hi_lt hi_not
      have hsub : st₀.active.toFinset ⊆ (Finset.range past.length).erase i := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun hxi ↦ hi_not (hxi ▸ List.mem_toFinset.mp hx),
          Finset.mem_range.mpr (hlt₀ x (List.mem_toFinset.mp hx))⟩
      have hle := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hact₀,
        Finset.card_erase_of_mem (Finset.mem_range.mpr hi_lt), Finset.card_range] at hle
      have := hinv.rem_eq; omega
    unfold subroutineRunLoop subroutineLoop; rw [Finset.playVertexOnlineRound_stop]
    exact ⟨by simp [hinv.won_false], runLoopStepInv_to_stateInv hinv hact₀ hlen₀ hlt₀ hnone⟩
  | succ rem ih =>
    intro st₀ hact₀ hlen₀ hlt₀ seen₀ hseen₀ hinv
    unfold subroutineRunLoop subroutineLoop
    simp only [hinv.won_false, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hnext; rw [Finset.playVertexOnlineRound_stop]
      exact ⟨by simp [hinv.won_false],
        runLoopStepInv_to_stateInv hinv hact₀ hlen₀ hlt₀ (by rwa [hinv.cur_fl])⟩
    · rename_i i hnext
      have hsome := nextActiveVertex?_eq_some_iff.mp hnext
      have hi_lt : i < past.length := hsome.1; have hi_notin : i ∉ st₀.active := hsome.2.1
      have hact'_nodup : (st₀.active ++ [i]).Nodup := List.nodup_append.mpr
        ⟨hact₀, List.nodup_singleton i, fun _ hx _ hy hxy ↦
          hi_notin (by rw [List.mem_singleton.mp hy] at hxy; exact hxy ▸ hx)⟩
      have hact'_lt : ∀ x ∈ st₀.active ++ [i], x < past.length := fun x hx ↦
        (List.mem_append.mp hx).elim (hlt₀ x) fun hx' ↦ (List.mem_singleton.mp hx') ▸ hi_lt
      obtain ⟨_, hseen', hplay_tr⟩ := playVertexOnlineRound_translateSubRound hk t P
        past.length st₀.active hact₀ hlt₀ i hi_lt hi_notin hlen₀ (B_sub st₀.subPast)
        st₀.edges st₀.cur []
        (fun hseen_c subCur_final ↦
          subroutineLoop hk B_sub past rem (st₀.active ++ [i]) hact'_nodup hact'_lt
            (st₀.subPast ++ [subCur_final]) (by simp [hlen₀]) hseen_c)
        (fun b hb ↦ (hseen₀ b hb).trans (by simp))
        (fun b hb hib ↦ absurd (List.mem_toFinset.mp (hseen₀ b hb hib)) hi_notin)
      obtain ⟨added, hsc_eq, hadded_mem, hadded_nd, hcur_eq, hed_eq, hfalse_pr, htrue_pr⟩ :=
        evalSubRound_props t P past.length st₀.active hact₀ i hlen₀
          (B_sub st₀.subPast) st₀.edges st₀.cur []
      rw [List.nil_append] at hsc_eq
      set subRes := evalSubRound k t P past.length st₀.active hact₀ i hlen₀
        (B_sub st₀.subPast) st₀.edges st₀.cur []
      set newSubEdges := subRes.2.2.1.map fun p ↦ (insert st₀.active.length p.1, p.2)
      have hnew_eq : newSubEdges = added.map fun p ↦ (insert st₀.active.length p.1, p.2) := by
        rw [← hsc_eq]
      obtain ⟨hlub_new, hed_map_old, hse'_nd, hse'_mem, hnext_new⟩ :=
        subroutineRunLoop_step_aux hk t B_sub past edges₀ st₀ hact₀ hlen₀ i hnext rem hinv
          hadded_mem hadded_nd hact'_nodup
      rw [← hnew_eq] at hse'_nd hse'_mem
      have hcur'_len : subRes.2.1.length = (st₀.subEdges ++ newSubEdges).length := by
        rw [hcur_eq, hnew_eq, List.length_append, List.length_append, List.length_map,
          List.length_map, hinv.cur_len]
      have hcur'_col : subRes.2.1.map Prod.snd =
          (st₀.subEdges ++ newSubEdges).map Prod.snd := by
        rw [hcur_eq, hnew_eq, List.map_append, List.map_append, hinv.cur_col, List.map_map,
          List.map_map]; rfl
      have hed'_eq : subRes.1 = edges₀ ++ (st₀.subEdges ++ newSubEdges).map
          (fun p ↦ (insert past.length (liftIndexSubset (st₀.active ++ [i]) p.1), p.2)) := by
        rw [hed_eq, hinv.edges_eq, List.map_append, List.append_assoc,
          hed_map_old st₀.subEdges (fun _ h ↦ h), hnew_eq, List.map_map]
        congr 2; exact List.map_congr_left fun p hp ↦ by simp [hlub_new p hp]
      by_cases hwon_sub : subRes.2.2.2 = true
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hwon_sub h)]
        have hplay_t := hplay_tr; simp only [hwon_sub, ↓reduceIte] at hplay_t
        obtain ⟨hptr, hno_part⟩ := htrue_pr hwon_sub
        refine ⟨hplay_t,
          { act_nodup := hact'_nodup, act_lt := hact'_lt
            act_le := by have := hinv.rem_eq; simp; omega
            of_not_won := fun h ↦ by simp at h
            of_won := fun _ ↦
              ⟨by simp [hlen₀], added, hptr, by dsimp only; rw [hinv.se_eq, hnew_eq, hlen₀]⟩
            next_at := hnext_new, sub_tr := hinv.sub_tr, se_nd := hse'_nd, se_mem := hse'_mem
            se_take_iff := fun f hf e_sub he_sub c ↦ by
              dsimp only at hf
              rw [List.mem_append, hinv.se_eq, mem_subPastToSubEdges_take_iff _ hf he_sub c]
              refine ⟨fun h ↦ h.elim id fun hnew ↦ ?_, Or.inl⟩
              rw [hnew_eq, List.mem_map] at hnew; rcases hnew with ⟨q, _, hq_eq⟩
              rcases Prod.mk.inj hq_eq with ⟨rfl, _⟩
              have := Finset.mem_range.mp (he_sub (Finset.mem_insert_self _ _)); omega
            cur_len := hcur'_len, cur_col := hcur'_col, edges_eq := hed'_eq
            no_prefix := fun hinit pfx hpfx hcond ↦ by
              have hne : pfx ≠ st₀.subEdges ++ newSubEdges := hcond.resolve_left (by simp)
              rcases prefix_append_cases hpfx with hpfx₀ | ⟨q, hq, rfl⟩
              · rw [← hed_map_old pfx (fun _ hp ↦ hpfx₀.subset hp)]
                exact hinv.no_prefix hinit pfx hpfx₀
              · refine no_prefix_step_lemma hinv hlub_new hed_map_old (hnew_eq ▸ hq)
                  (fun hno_st q₀ hq₀ hqm ↦ hno_part hno_st q₀ hq₀ ?_) hinit
                intro heq; apply hne; rw [hqm, heq, hnew_eq] }⟩
      · have hwon_sub_f : subRes.2.2.2 = false := Bool.eq_false_iff.mpr hwon_sub
        rw [ite_eq_right_iff.mpr (fun h ↦ by rw [hwon_sub_f] at h; contradiction)]
        obtain ⟨htr_add, hno_add⟩ := hfalse_pr hwon_sub_f
        let st₁ : SubroutineTrace κ :=
          { active := st₀.active ++ [i], subPast := st₀.subPast ++ [subRes.2.2.1],
            subEdges := st₀.subEdges ++ newSubEdges, cur := subRes.2.1, edges := subRes.1,
            won := false }
        have hstep_inv : RunLoopStepInv t B_sub past edges₀ rem st₁ :=
          { won_false := rfl, rem_eq := by have := hinv.rem_eq; simp [st₁]; omega
            next_at := fun f hf ↦ by
              simp only [st₁, List.length_append, List.length_singleton] at hf ⊢
              rcases Nat.lt_succ_iff_lt_or_eq.mp hf with hf_lt | rfl
              · rw [List.take_append_of_le_length (Nat.le_of_lt hf_lt),
                  List.take_append_of_le_length (by omega), List.getElem_append_left hf_lt]
                exact hinv.next_at f hf_lt
              · rw [show (st₀.active ++ [i]).take st₀.active.length = st₀.active by simp,
                  show (st₀.subPast ++ [subRes.2.2.1]).take st₀.active.length = st₀.subPast by
                    rw [← hlen₀]; simp,
                  show (st₀.active ++ [i])[st₀.active.length]'(by simp) = i by simp]; exact hnext
            sub_tr := fun h hh ↦ by
              simp only [st₁, List.length_append, List.length_singleton] at hh ⊢
              rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hh_lt | rfl
              · rw [List.take_append_of_le_length (Nat.le_of_lt hh_lt),
                  List.getElem_append_left hh_lt]; exact hinv.sub_tr h hh_lt
              · rw [show (st₀.subPast ++ [subRes.2.2.1]).take st₀.subPast.length = st₀.subPast by
                    simp,
                  show (st₀.subPast ++ [subRes.2.2.1])[st₀.subPast.length]'(by simp) =
                    subRes.2.2.1 by simp, hsc_eq]
                exact htr_add
            se_eq := by
              simp only [st₁, subPastToSubEdges_append_singleton, hinv.se_eq, hlen₀]; rfl
            se_nd := hse'_nd, se_mem := hse'_mem
            cur_fl := by simp [st₁, hcur_eq, hinv.cur_fl, hsc_eq]
            cur_len := hcur'_len, cur_col := hcur'_col, edges_eq := hed'_eq
            no_prefix := fun hinit pfx hpfx ↦ by
              rcases prefix_append_cases hpfx with hpfx₀ | ⟨q, hq, rfl⟩
              · rw [← hed_map_old pfx (fun _ hp ↦ hpfx₀.subset hp)]
                exact hinv.no_prefix hinit pfx hpfx₀
              · exact no_prefix_step_lemma hinv hlub_new hed_map_old (hnew_eq ▸ hq)
                  (fun hno_st q₀ hq₀ _ ↦ hno_add hno_st q₀ hq₀) hinit }
        have hih := ih st₁ hact'_nodup (by simp [st₁, hlen₀]) hact'_lt hseen' hstep_inv
        have hplay_f := hplay_tr
        simp only [hwon_sub_f, Bool.false_eq_true, ↓reduceIte] at hplay_f
        rw [hplay_f]; exact hih

private lemma subroutineFinalState_core {k : ℕ} (hk : 2 ≤ k) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    {past : List (List (Finset ℕ × κ))} (hp : k - 1 ≤ past.length)
    (edges₀ : List (Finset ℕ × κ)) :
    let st := subroutineFinalState k t P B_sub past edges₀
    Finset.playVertexOnlineRound k t P past.length (subroutineStrategy k B_sub past) edges₀ [] =
      (st.edges, st.cur, st.won) ∧ RunLoopStateInv t B_sub past edges₀ st := by
  unfold subroutineFinalState subroutineStrategy; simp only [hk, hp, ↓reduceDIte]
  exact subroutineRunLoop_invariant hk t P B_sub past edges₀ past.length
    { active := [], subPast := [], subEdges := [], cur := [], edges := edges₀, won := false }
    List.nodup_nil rfl (by simp) (seen₀ := ∅) (by simp)
    { won_false := rfl, rem_eq := by simp, next_at := by simp, sub_tr := by simp,
      se_eq := subPastToSubEdges_nil.symm, se_nd := List.nodup_nil, se_mem := by simp,
      cur_fl := rfl, cur_len := rfl, cur_col := rfl, edges_eq := by simp,
      no_prefix := fun hno pfx hpfx ↦ by rw [List.prefix_nil.mp hpfx]; simpa using hno }

/-- Executing `playVertexOnlineRound` with `subroutineStrategy k B_sub` agrees with
`subroutineFinalState`. -/
theorem playVertexOnlineRound_subroutineStrategy (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    (past : List (List (Finset ℕ × κ))) (edges₀ : List (Finset ℕ × κ)) :
    let st := subroutineFinalState k t P B_sub past edges₀
    Finset.playVertexOnlineRound k t P past.length (subroutineStrategy k B_sub past) edges₀ [] =
      (st.edges, st.cur, st.won) := by
  by_cases hk : 2 ≤ k
  · by_cases hp : k - 1 ≤ past.length
    · exact (subroutineFinalState_core hk t P B_sub hp edges₀).1
    · simp [subroutineStrategy_of_lt_pred B_sub (Nat.lt_of_not_le hp),
        subroutineFinalState_of_lt_pred t P B_sub (Nat.lt_of_not_le hp)]
  · simp [subroutineStrategy_of_lt_two B_sub (Nat.lt_of_not_le hk),
      subroutineFinalState_of_lt_two t P B_sub (Nat.lt_of_not_le hk)]

/-- The active vertex list `st.active` has no duplicate vertices. -/
theorem subroutineFinalState_active_nodup (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    (past : List (List (Finset ℕ × κ))) (edges₀ : List (Finset ℕ × κ)) :
    (subroutineFinalState k t P B_sub past edges₀).active.Nodup := by
  by_cases hk : 2 ≤ k
  · by_cases hp : k - 1 ≤ past.length
    · exact (subroutineFinalState_core hk t P B_sub hp edges₀).2.act_nodup
    · simp [Nat.lt_of_not_le hp]
  · simp [Nat.lt_of_not_le hk]

/-- Every vertex in `st.active` was revealed strictly before round `past.length`. -/
theorem subroutineFinalState_active_lt (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    (past : List (List (Finset ℕ × κ))) (edges₀ : List (Finset ℕ × κ)) :
    ∀ x ∈ (subroutineFinalState k t P B_sub past edges₀).active, x < past.length := by
  by_cases hk : 2 ≤ k
  · by_cases hp : k - 1 ≤ past.length
    · exact (subroutineFinalState_core hk t P B_sub hp edges₀).2.act_lt
    · simp [Nat.lt_of_not_le hp]
  · simp [Nat.lt_of_not_le hk]

/-- Characterization of `subroutineFinalState` when round `past.length` completes without winning
(`st.won = false`). -/
theorem subroutineFinalState_of_not_won {k : ℕ} (hk : 2 ≤ k) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    {past : List (List (Finset ℕ × κ))} (hp : k - 1 ≤ past.length)
    (edges₀ : List (Finset ℕ × κ))
    (hnwon : (subroutineFinalState k t P B_sub past edges₀).won = false) :
    let st := subroutineFinalState k t P B_sub past edges₀
    st.subPast.length = st.active.length ∧
      nextActiveVertex? k past st.active (st.cur.map Prod.snd) = none ∧
      st.cur.map Prod.snd = st.subPast.flatten.map Prod.snd ∧
      st.subEdges = subPastToSubEdges st.subPast :=
  (subroutineFinalState_core hk t P B_sub hp edges₀).2.of_not_won hnwon

/-- Characterization of `subroutineFinalState` when round `past.length` terminates early with
`st.won = true`. -/
theorem subroutineFinalState_of_won {k : ℕ} (hk : 2 ≤ k) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    {past : List (List (Finset ℕ × κ))} (hp : k - 1 ≤ past.length)
    (edges₀ : List (Finset ℕ × κ))
    (hwon : (subroutineFinalState k t P B_sub past edges₀).won = true) :
    let st := subroutineFinalState k t P B_sub past edges₀
    st.active.length = st.subPast.length + 1 ∧
      ∃ added, IsPartialTranscript (B_sub st.subPast) added ∧
        st.subEdges = subPastToSubEdges st.subPast ++
          added.map (fun p ↦ (insert st.subPast.length p.1, p.2)) :=
  (subroutineFinalState_core hk t P B_sub hp edges₀).2.of_won hwon

/-- `st.subPast.length ≤ st.active.length`, and `st.active.length = st.subPast.length + 1`
when `st.won = true`. -/
theorem subroutineFinalState_subPast_length_le (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    (past : List (List (Finset ℕ × κ))) (edges₀ : List (Finset ℕ × κ)) :
    let st := subroutineFinalState k t P B_sub past edges₀
    st.subPast.length ≤ st.active.length ∧
      (st.won = true → st.active.length = st.subPast.length + 1) := by
  by_cases hk : 2 ≤ k
  · by_cases hp : k - 1 ≤ past.length
    · have hc := (subroutineFinalState_core hk t P B_sub hp edges₀).2
      set st := subroutineFinalState k t P B_sub past edges₀
      cases hwon : st.won
      · exact ⟨Nat.le_of_eq (hc.of_not_won hwon).1, fun h ↦ by simp [hwon] at h⟩
      · have heq := (hc.of_won hwon).1; exact ⟨by omega, fun _ ↦ heq⟩
    · simp [Nat.lt_of_not_le hp]
  · simp [Nat.lt_of_not_le hk]

/-- Step-`f` minimal vertex selection equation for every `f < st.active.length`. -/
theorem subroutineFinalState_nextActiveVertex_at {k : ℕ} (hk : 2 ≤ k) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    {past : List (List (Finset ℕ × κ))} (hp : k - 1 ≤ past.length)
    (edges₀ : List (Finset ℕ × κ)) {f : ℕ}
    (hf : f < (subroutineFinalState k t P B_sub past edges₀).active.length) :
    let st := subroutineFinalState k t P B_sub past edges₀
    nextActiveVertex? k past (st.active.take f)
      ((st.subPast.take f).flatten.map Prod.snd) = some st.active[f] :=
  (subroutineFinalState_core hk t P B_sub hp edges₀).2.next_at f hf

/-- Every completed sub-round `h < st.subPast.length` is a valid transcript of `B_sub`. -/
theorem subroutineFinalState_subRoundTranscript {k : ℕ} (hk : 2 ≤ k) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    {past : List (List (Finset ℕ × κ))} (hp : k - 1 ≤ past.length)
    (edges₀ : List (Finset ℕ × κ)) {h : ℕ}
    (hh : h < (subroutineFinalState k t P B_sub past edges₀).subPast.length) :
    let st := subroutineFinalState k t P B_sub past edges₀
    IsSubRoundTranscript (B_sub (st.subPast.take h)) st.subPast[h] :=
  (subroutineFinalState_core hk t P B_sub hp edges₀).2.sub_tr h hh

/-- Structural invariants of `st.subEdges` and `st.cur`, plus prefix restriction to
`subPastToSubEdges (st.subPast.take f)`. -/
theorem subroutineFinalState_subEdges_props {k : ℕ} (hk : 2 ≤ k) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    {past : List (List (Finset ℕ × κ))} (hp : k - 1 ≤ past.length)
    (edges₀ : List (Finset ℕ × κ)) :
    let st := subroutineFinalState k t P B_sub past edges₀
    (st.subEdges.map Prod.fst).Nodup ∧
      (∀ p ∈ st.subEdges, p.1 ⊆ Finset.range st.active.length ∧ p.1.card = k - 1) ∧
      (∀ f ≤ st.subPast.length, ∀ e_sub ⊆ Finset.range f, ∀ c,
        (e_sub, c) ∈ st.subEdges ↔ (e_sub, c) ∈ subPastToSubEdges (st.subPast.take f)) ∧
      st.cur.length = st.subEdges.length ∧ st.cur.map Prod.snd = st.subEdges.map Prod.snd := by
  have hc := (subroutineFinalState_core hk t P B_sub hp edges₀).2
  exact ⟨hc.se_nd, hc.se_mem, hc.se_take_iff, hc.cur_len, hc.cur_col⟩

/-- Exact edge-lifting correspondence between `st.subEdges` and the `k`-edges added in round
`past.length`, together with non-winning prefix correspondence. -/
theorem subroutineFinalState_edges_correspondence {k : ℕ} (hk : 2 ≤ k) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    {past : List (List (Finset ℕ × κ))} (hp : k - 1 ≤ past.length)
    (edges₀ : List (Finset ℕ × κ)) :
    let st := subroutineFinalState k t P B_sub past edges₀
    let hact := subroutineFinalState_active_nodup k t P B_sub past edges₀
    (∀ (e_sub : Finset ℕ) (he : e_sub ⊆ Finset.range st.active.length) (c : κ),
      (e_sub, c) ∈ st.subEdges →
        (insert past.length (liftActiveSubset st.active hact e_sub he), c) ∈ st.edges) ∧
    (∀ E c, (E, c) ∈ st.edges → (E, c) ∈ edges₀ ∨
      ∃ (e_sub : Finset ℕ) (he : e_sub ⊆ Finset.range st.active.length),
        (e_sub, c) ∈ st.subEdges ∧
          E = insert past.length (liftActiveSubset st.active hact e_sub he)) ∧
    (¬ Finset.HasMonoClique k t (past.length + 1) edges₀ →
      ∀ pfx, pfx <+: st.subEdges → (st.won = false ∨ pfx ≠ st.subEdges) →
        ∃ edges_q, edges₀ <+: edges_q ∧ edges_q <+: st.edges ∧
          ¬ Finset.HasMonoClique k t (past.length + 1) edges_q ∧
          ∀ (e_sub : Finset ℕ) (he : e_sub ⊆ Finset.range st.active.length) (c : κ),
            (e_sub, c) ∈ pfx →
              (insert past.length (liftActiveSubset st.active hact e_sub he), c) ∈ edges_q) := by
  have hc := (subroutineFinalState_core hk t P B_sub hp edges₀).2
  set st := subroutineFinalState k t P B_sub past edges₀
  have hact := subroutineFinalState_active_nodup k t P B_sub past edges₀
  refine ⟨fun e_sub he c hm ↦ ?_, fun E c hm ↦ ?_, fun hinit pfx hpfx hcond ↦ ?_⟩
  · rw [hc.edges_eq, List.mem_append, List.mem_map, ← liftIndexSubset_eq_liftActiveSubset hact he]
    exact Or.inr ⟨(e_sub, c), hm, rfl⟩
  · rw [hc.edges_eq, List.mem_append, List.mem_map] at hm
    exact hm.elim Or.inl fun ⟨⟨e_sub, c'⟩, hm_se, heq⟩ ↦ by
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have he := (hc.se_mem (e_sub, c') hm_se).1
      exact Or.inr ⟨e_sub, he, hm_se, liftIndexSubset_eq_liftActiveSubset hact he ▸ rfl⟩
  · let edges_q := edges₀ ++
      pfx.map (fun p ↦ (insert past.length (liftIndexSubset st.active p.1), p.2))
    refine ⟨edges_q, List.prefix_append _ _, ?_, hc.no_prefix hinit pfx hpfx hcond,
      fun e_sub he c hm ↦ ?_⟩
    · rw [hc.edges_eq]; rcases hpfx with ⟨rest, hrest⟩; rw [← hrest]
      exact ⟨rest.map fun p ↦ (insert past.length (liftIndexSubset st.active p.1), p.2),
        by simp [edges_q, List.map_append, List.append_assoc]⟩
    · rw [List.mem_append, List.mem_map, ← liftIndexSubset_eq_liftActiveSubset hact he]
      exact Or.inr ⟨(e_sub, c), hm, rfl⟩

end Papers.arxiv_2605_16607
