module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Grätz, "A Denotational Semantics for
   Synchronized Regular Expressions (extended version)", arXiv:2608.18007,
   https://arxiv.org/abs/2608.18007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18007.BackrefDefs

/-!
# Theorem `thm:REGEX`: Translating Backreference Regexes to Synchronized Regular Expressions

This module proves **Theorem `thm:REGEX`** (Section 7.1, `main.tex:876-892`):

* `backrefRegex_to_fullSRegex`: every `BackrefRegex α` can be constructively translated into an
  equivalent `FullSRegex α L` under iteration-reset `∅`-default semantics (`main.tex:880`).
* `backrefRegex_to_pureSRegex`: if `e` satisfies `NoStarCrossingBackref` (no backreference inside
  a Kleene star pointing to a capturing group outside that star, `main.tex:878`), the translation
  produces an equivalent `PureSRegex α L`.

## Main definitions

* `Papers.arxiv_2608_18007.translateFull`: environment-passing translation into `FullSRegex α L`.
* `Papers.arxiv_2608_18007.translatePure`: pure-sregex translation emitting no `.up` operators.

## Main results

* `Papers.arxiv_2608_18007.backrefRegex_to_fullSRegex`: Theorem `thm:REGEX` (full sregex case).
* `Papers.arxiv_2608_18007.backrefRegex_to_pureSRegex`: Theorem `thm:REGEX` (pure sregex case).
-/

public section

namespace Papers.arxiv_2608_18007

universe u v

section Translation

variable {α : Type u} {L : Type v}

/-- Wrap a full sregex in `.up`, keeping `.empty` syntactic so unused slots stay `.empty`. -/
@[expose] def liftUp : FullSRegex α L → FullSRegex α L
  | .empty => .empty
  | s => .up s

private theorem evalFull_liftUp {I : Type*} (C : Concretization I L) (hfull : C.IsFull)
    (s : FullSRegex α L) (i : I) :
    C.evalFull hfull (liftUp s) i = C.evalFull hfull s (C.parent hfull i) := by
  cases s <;> simp [liftUp]

private theorem labelsList_liftUp (s : FullSRegex α L) :
    (liftUp s).labelsList = s.labelsList := by
  cases s <;> rfl

/-- Constructive environment-passing translation of a `BackrefRegex α` into `FullSRegex α L`,
allocating fresh labels from `next` along an embedding `f : ℕ ↪ L`. -/
@[expose] def translateFull (f : ℕ ↪ L) :
    (ℕ → FullSRegex α L) → ℕ → BackrefRegex α → FullSRegex α L × (ℕ → FullSRegex α L) × ℕ
  | env, next, .empty => (.empty, env, next)
  | env, next, .epsilon => (.epsilon, env, next)
  | env, next, .char a => (.char a, env, next)
  | env, next, .ref k => (env k, env, next)
  | env, next, .concat r s =>
      let (sr, env₁, next₁) := translateFull f env next r
      let (ss, env₂, next₂) := translateFull f env₁ next₁ s
      (.concat sr ss, env₂, next₂)
  | env, next, .alt r s =>
      let l := f next
      let (sr, env₁, next₁) := translateFull f env (next + 1) r
      let (ss, env₂, next₂) := translateFull f env next₁ s
      (.alt l sr ss,
       fun k => if k ∈ r.groups ∨ k ∈ s.groups then .alt l (env₁ k) (env₂ k) else env k,
       next₂)
  | env, next, .group k r =>
      let (sr, env₁, next₁) := translateFull f env next r
      (sr, Function.update env₁ k sr, next₁)
  | env, next, .star r =>
      let l_alt := f next
      let l_star := f (next + 1)
      let env_up : ℕ → FullSRegex α L := fun k => if k ∈ r.groups then .empty else liftUp (env k)
      let (s_pre, _, next₁) := translateFull f env_up (next + 2) r
      let env_reset : ℕ → FullSRegex α L := fun k => if k ∈ r.groups then .empty else env k
      let (s_last, env_last, next₂) := translateFull f env_reset next₁ r
      (.alt l_alt .epsilon (.concat (.star l_star s_pre) s_last),
       fun k => if k ∈ r.groups then .alt l_alt (env k) (env_last k) else env k,
       next₂)

/-- Constructive pure-sregex translation (emitting no `.up` operators), agreeing with
`translateFull` whenever `NoStarCrossingBackref` holds. -/
@[expose] def translatePure (f : ℕ ↪ L) :
    (ℕ → PureSRegex α L) → ℕ → BackrefRegex α → PureSRegex α L × (ℕ → PureSRegex α L) × ℕ
  | env, next, .empty => (.empty, env, next)
  | env, next, .epsilon => (.epsilon, env, next)
  | env, next, .char a => (.char a, env, next)
  | env, next, .ref k => (env k, env, next)
  | env, next, .concat r s =>
      let (sr, env₁, next₁) := translatePure f env next r
      let (ss, env₂, next₂) := translatePure f env₁ next₁ s
      (.concat sr ss, env₂, next₂)
  | env, next, .alt r s =>
      let l := f next
      let (sr, env₁, next₁) := translatePure f env (next + 1) r
      let (ss, env₂, next₂) := translatePure f env next₁ s
      (.alt l sr ss,
       fun k => if k ∈ r.groups ∨ k ∈ s.groups then .alt l (env₁ k) (env₂ k) else env k,
       next₂)
  | env, next, .group k r =>
      let (sr, env₁, next₁) := translatePure f env next r
      (sr, Function.update env₁ k sr, next₁)
  | env, next, .star r =>
      let l_alt := f next
      let l_star := f (next + 1)
      let (s_pre, _, next₁) := translatePure f (fun _ => .empty) (next + 2) r
      let env_reset : ℕ → PureSRegex α L := fun k => if k ∈ r.groups then .empty else env k
      let (s_last, env_last, next₂) := translatePure f env_reset next₁ r
      (.alt l_alt .epsilon (.concat (.star l_star s_pre) s_last),
       fun k => if k ∈ r.groups then .alt l_alt (env k) (env_last k) else env k,
       next₂)

private theorem translateFull_next_le (f : ℕ ↪ L) (e : BackrefRegex α)
    (env : ℕ → FullSRegex α L) (next : ℕ) :
    next ≤ (translateFull f env next e).2.2 := by
  induction e generalizing env next with
  | empty | epsilon | char | ref => exact le_rfl
  | concat r s ihr ihs =>
    dsimp only [translateFull]
    exact (ihr env next).trans (ihs _ _)
  | alt r s ihr ihs =>
    dsimp only [translateFull]
    exact le_trans (Nat.le_succ next) ((ihr env (next + 1)).trans (ihs _ _))
  | group k r ihr =>
    dsimp only [translateFull]
    exact ihr env next
  | star r ihr =>
    dsimp only [translateFull]
    have h1 := ihr (fun k => if k ∈ r.groups then .empty else liftUp (env k)) (next + 2)
    have h2 := ihr (fun k => if k ∈ r.groups then .empty else env k)
      (translateFull f (fun k => if k ∈ r.groups then .empty else liftUp (env k)) (next + 2) r).2.2
    exact le_trans (Nat.le_add_right next 2) (h1.trans h2)

private theorem translateFull_sound (f : ℕ ↪ L) {I : Type*} (C : Concretization I L)
    (hfull : C.IsFull) (hinj : C.IsInjective) :
    ∀ (e : BackrefRegex α) (env : ℕ → FullSRegex α L) (next : ℕ)
      (m : ℕ → Option (List α)) (w₀ : I) (word : List α),
      (∀ k, C.evalFull hfull (env k) w₀ = m k) →
      C.evalFull hfull (translateFull f env next e).1 w₀ = some word →
      ∃ m', BackrefEvalReset e m word m' ∧
        ∀ k, C.evalFull hfull ((translateFull f env next e).2.1 k) w₀ = m' k := by
  intro e
  induction e with
  | empty =>
    intro _ _ _ _ _ _ h
    simp [translateFull] at h
  | epsilon =>
    intro env next m w₀ word henv h
    simp only [translateFull, Concretization.evalFull_epsilon, Option.some.injEq] at h
    subst h
    exact ⟨m, .epsilon m, henv⟩
  | char a =>
    intro env next m w₀ word henv h
    simp only [translateFull, Concretization.evalFull_char, Option.some.injEq] at h
    subst h
    exact ⟨m, .char a m, henv⟩
  | ref k =>
    intro env next m w₀ word henv h
    dsimp only [translateFull] at h ⊢
    rw [henv k] at h
    exact ⟨m, .ref h, henv⟩
  | concat r s ihr ihs =>
    intro env next m w₀ word henv h
    dsimp only [translateFull] at h ⊢
    rw [Concretization.evalFull_concat_eq_some] at h
    rcases h with ⟨u, v, hu, hv, rfl⟩
    obtain ⟨m₁, h₁, henv₁⟩ := ihr env next m w₀ u henv hu
    obtain ⟨m₂, h₂, henv₂⟩ := ihs _ _ m₁ w₀ v henv₁ hv
    exact ⟨m₂, .concat h₁ h₂, henv₂⟩
  | alt r s ihr ihs =>
    intro env next m w₀ word henv h
    dsimp only [translateFull] at h ⊢
    rw [Concretization.evalFull_alt_eq] at h
    cases halt : C.alt (f next) w₀ with
    | left =>
      simp only [halt, Choice.apply_left] at h
      obtain ⟨m₁, h₁, henv₁⟩ := ihr env (next + 1) m w₀ word henv h
      refine ⟨m₁, .alt_left h₁, fun k => ?_⟩
      split_ifs with hk
      · rw [Concretization.evalFull_alt_eq, halt]; exact henv₁ k
      · push Not at hk
        rw [henv k, ← h₁.env_eq_of_not_mem_groups hk.1]
    | right =>
      simp only [halt, Choice.apply_right] at h
      obtain ⟨m₂, h₂, henv₂⟩ := ihs env _ m w₀ word henv h
      refine ⟨m₂, .alt_right h₂, fun k => ?_⟩
      split_ifs with hk
      · rw [Concretization.evalFull_alt_eq, halt]; exact henv₂ k
      · push Not at hk
        rw [henv k, ← h₂.env_eq_of_not_mem_groups hk.2]
  | group k r ihr =>
    intro env next m w₀ word henv h
    dsimp only [translateFull] at h ⊢
    obtain ⟨m₁, h₁, henv₁⟩ := ihr env next m w₀ word henv h
    refine ⟨Function.update m₁ k (some word), .group h₁, fun j => ?_⟩
    by_cases hjk : j = k
    · subst hjk; simp [h]
    · simp [Function.update_of_ne hjk, henv₁ j]
  | star r ihr =>
    intro env next m w₀ word henv h
    dsimp only [translateFull] at h ⊢
    rw [Concretization.evalFull_alt_eq] at h
    cases halt : C.alt (f next) w₀ with
    | left =>
      simp only [halt, Choice.apply_left, Concretization.evalFull_epsilon, Option.some.injEq] at h
      subst h
      refine ⟨m, .star_zero, fun k => ?_⟩
      split_ifs
      · rw [Concretization.evalFull_alt_eq, halt]; exact henv k
      · exact henv k
    | right =>
      simp only [halt, Choice.apply_right] at h
      rw [Concretization.evalFull_concat_eq_some] at h
      rcases h with ⟨u, v, hu, hv, rfl⟩
      rw [Concretization.evalFull_star_eq_some] at hu
      rcases hu with ⟨ws, hmapM, rfl⟩
      rw [Concretization.list_mapM_option_eq_some] at hmapM
      rcases hmapM with ⟨hlen, hget⟩
      have hpre_ex : ∀ i : Fin ws.length,
          ∃ m', BackrefEvalReset r (resetEnv r.groups m) ws[i.val] m' := by
        intro i
        have hidx' : i.val < (C.star (f (next + 1)) w₀).length := by omega
        set ci := (C.star (f (next + 1)) w₀)[i.val]'hidx'
        have hpar : C.parent hfull ci = w₀ :=
          C.parent_eq_of_edge hfull hinj (by
            rw [Concretization.edge_iff]; exact ⟨f (next + 1), List.getElem_mem hidx'⟩)
        have henv_ci : ∀ k, C.evalFull hfull
            (if k ∈ r.groups then .empty else liftUp (env k)) ci = resetEnv r.groups m k := by
          intro k
          split_ifs with hk
          · simp [hk]
          · simp [hk, evalFull_liftUp, hpar, henv k]
        obtain ⟨m', hm', _⟩ :=
          ihr _ (next + 2) (resetEnv r.groups m) ci _ henv_ci (hget i.val hidx')
        exact ⟨m', hm'⟩
      choose ms hms using hpre_ex
      have hof : List.ofFn (fun i : Fin ws.length => ws[i.val]) = ws := by
        refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
      have henv_res : ∀ k, C.evalFull hfull
          (if k ∈ r.groups then .empty else env k) w₀ = resetEnv r.groups m k := by
        intro k
        split_ifs with hk
        · simp [hk]
        · simp [hk, henv k]
      obtain ⟨m_last, hlast, henv_last⟩ := ihr _ _ (resetEnv r.groups m) w₀ v henv_res hv
      refine ⟨m_last, ?_, fun k => ?_⟩
      · rw [← hof]
        exact .star_succ hms hlast
      · split_ifs with hk
        · rw [Concretization.evalFull_alt_eq, halt]; exact henv_last k
        · simp only [henv k, hlast.env_eq_of_not_mem_groups hk, resetEnv_apply, hk, ↓reduceIte]

private theorem translateFull_labels_lt (f : ℕ ↪ L) (e : BackrefRegex α) :
    ∀ (env : ℕ → FullSRegex α L) (next : ℕ), 1 ≤ next →
      (∀ k, ∀ l' ∈ (env k).labelsList, ∃ l, f l = l' ∧ 1 ≤ l ∧ l < next) →
      (∀ l' ∈ (translateFull f env next e).1.labelsList,
        ∃ l, f l = l' ∧ 1 ≤ l ∧ l < (translateFull f env next e).2.2) ∧
      (∀ k, ∀ l' ∈ ((translateFull f env next e).2.1 k).labelsList,
        ∃ l, f l = l' ∧ 1 ≤ l ∧ l < (translateFull f env next e).2.2) := by
  induction e with
  | empty | epsilon | char =>
    intro env next _ henv; exact ⟨(fun _ h => by cases h), henv⟩
  | ref k =>
    intro env next _ henv; exact ⟨henv k, henv⟩
  | concat r s ihr ihs =>
    intro env next h1 henv
    dsimp only [translateFull]
    have hle₁ : next ≤ (translateFull f env next r).2.2 := translateFull_next_le f r env next
    obtain ⟨hr1, hr2⟩ := ihr env next h1 henv
    have hle₂ : (translateFull f env next r).2.2 ≤
        (translateFull f (translateFull f env next r).2.1
          (translateFull f env next r).2.2 s).2.2 :=
      translateFull_next_le f s _ _
    obtain ⟨hs1, hs2⟩ := ihs (translateFull f env next r).2.1
      (translateFull f env next r).2.2 (by omega) hr2
    refine ⟨fun l' hl' => ?_, hs2⟩
    simp only [FullSRegex.labelsList_concat, List.mem_append] at hl'
    rcases hl' with h | h
    · obtain ⟨l, hfl, h1l, hlt⟩ := hr1 l' h; exact ⟨l, hfl, h1l, Nat.lt_of_lt_of_le hlt hle₂⟩
    · exact hs1 l' h
  | alt r s ihr ihs =>
    intro env next h1 henv
    dsimp only [translateFull]
    have hle₁ : next + 1 ≤ (translateFull f env (next + 1) r).2.2 :=
      translateFull_next_le f r env (next + 1)
    obtain ⟨hr1, hr2⟩ := ihr env (next + 1) (by omega) fun k l' hl' => by
      obtain ⟨l, hfl, h1l, hlt⟩ := henv k l' hl'; exact ⟨l, hfl, h1l, by omega⟩
    have hle₂ : (translateFull f env (next + 1) r).2.2 ≤
        (translateFull f env (translateFull f env (next + 1) r).2.2 s).2.2 :=
      translateFull_next_le f s env _
    obtain ⟨hs1, hs2⟩ := ihs env (translateFull f env (next + 1) r).2.2 (by omega)
      fun k l' hl' => by
      obtain ⟨l, hfl, h1l, hlt⟩ := henv k l' hl'; exact ⟨l, hfl, h1l, by omega⟩
    have hle_all : next + 1 ≤
        (translateFull f env (translateFull f env (next + 1) r).2.2 s).2.2 :=
      hle₁.trans hle₂
    refine ⟨fun l' hl' => ?_, fun k l' hl' => ?_⟩
    · simp only [FullSRegex.labelsList_alt, List.mem_cons, List.mem_append] at hl'
      rcases hl' with rfl | h | h
      · exact ⟨next, rfl, h1, Nat.lt_of_succ_le hle_all⟩
      · obtain ⟨l, hfl, h1l, hlt⟩ := hr1 l' h; exact ⟨l, hfl, h1l, Nat.lt_of_lt_of_le hlt hle₂⟩
      · exact hs1 l' h
    · split_ifs at hl'
      · simp only [FullSRegex.labelsList_alt, List.mem_cons, List.mem_append] at hl'
        rcases hl' with rfl | h | h
        · exact ⟨next, rfl, h1, Nat.lt_of_succ_le hle_all⟩
        · obtain ⟨l, hfl, h1l, hlt⟩ := hr2 k l' h; exact ⟨l, hfl, h1l, Nat.lt_of_lt_of_le hlt hle₂⟩
        · exact hs2 k l' h
      · obtain ⟨l, hfl, h1l, hlt⟩ := henv k l' hl'
        exact ⟨l, hfl, h1l, Nat.lt_of_lt_of_le hlt (Nat.le_of_succ_le hle_all)⟩
  | group k r ihr =>
    intro env next h1 henv
    dsimp only [translateFull]
    obtain ⟨hr1, hr2⟩ := ihr env next h1 henv
    refine ⟨hr1, fun j l' hl' => ?_⟩
    by_cases hjk : j = k
    · subst hjk; simp only [Function.update_self] at hl'; exact hr1 l' hl'
    · simp only [Function.update_of_ne hjk] at hl'; exact hr2 j l' hl'
  | star r ihr =>
    intro env next h1 henv
    dsimp only [translateFull]
    let env_up : ℕ → FullSRegex α L := fun k => if k ∈ r.groups then .empty else liftUp (env k)
    let env_res : ℕ → FullSRegex α L := fun k => if k ∈ r.groups then .empty else env k
    have hle₁ : next + 2 ≤ (translateFull f env_up (next + 2) r).2.2 :=
      translateFull_next_le f r env_up (next + 2)
    obtain ⟨hpre1, _⟩ := ihr env_up (next + 2) (by omega) fun k l' hl' => by
      simp only [env_up] at hl'
      split_ifs at hl'
      · cases hl'
      · rw [labelsList_liftUp] at hl'
        obtain ⟨l, hfl, h1l, hlt⟩ := henv k l' hl'; exact ⟨l, hfl, h1l, by omega⟩
    have hle₂ : (translateFull f env_up (next + 2) r).2.2 ≤
        (translateFull f env_res (translateFull f env_up (next + 2) r).2.2 r).2.2 :=
      translateFull_next_le f r env_res _
    obtain ⟨hlast1, hlast2⟩ := ihr env_res (translateFull f env_up (next + 2) r).2.2 (by omega)
      fun k l' hl' => by
        simp only [env_res] at hl'
        split_ifs at hl'
        · cases hl'
        · obtain ⟨l, hfl, h1l, hlt⟩ := henv k l' hl'; exact ⟨l, hfl, h1l, by omega⟩
    have hle_all : next + 2 ≤
        (translateFull f env_res (translateFull f env_up (next + 2) r).2.2 r).2.2 :=
      hle₁.trans hle₂
    refine ⟨fun l' hl' => ?_, fun k l' hl' => ?_⟩
    · simp only [FullSRegex.labelsList_alt, FullSRegex.labelsList_epsilon,
        FullSRegex.labelsList_concat, FullSRegex.labelsList_star, List.mem_cons,
        List.mem_append, List.nil_append] at hl'
      rcases hl' with h0 | (h1' | h) | h
      · exact ⟨next, h0.symm, h1, Nat.lt_of_lt_of_le (by omega) hle_all⟩
      · exact ⟨next + 1, h1'.symm, by omega, Nat.lt_of_succ_le hle_all⟩
      · obtain ⟨l, hfl, h1l, hlt⟩ := hpre1 l' h; exact ⟨l, hfl, h1l, Nat.lt_of_lt_of_le hlt hle₂⟩
      · exact hlast1 l' h
    · split_ifs at hl'
      · simp only [FullSRegex.labelsList_alt, List.mem_cons, List.mem_append] at hl'
        rcases hl' with h0 | h | h
        · exact ⟨next, h0.symm, h1, Nat.lt_of_lt_of_le (by omega) hle_all⟩
        · obtain ⟨l, hfl, h1l, hlt⟩ := henv k l' h
          exact ⟨l, hfl, h1l, Nat.lt_of_lt_of_le hlt (Nat.le_trans (by omega) hle_all)⟩
        · exact hlast2 k l' h
      · obtain ⟨l, hfl, h1l, hlt⟩ := henv k l' hl'
        exact ⟨l, hfl, h1l, Nat.lt_of_lt_of_le hlt (Nat.le_trans (by omega) hle_all)⟩

private theorem translateFull_labelsAboveLt (f : ℕ ↪ L) (bound : ℕ) (e : BackrefRegex α) :
    ∀ (d : ℕ) (env : ℕ → FullSRegex α L) (next : ℕ),
      (∀ k, LabelsAboveLt f bound d (env k)) →
      LabelsAboveLt f bound d (translateFull f env next e).1 ∧
      ∀ k, LabelsAboveLt f bound d ((translateFull f env next e).2.1 k) := by
  induction e with
  | empty | epsilon | char => intro _ _ _ henv; exact ⟨trivial, henv⟩
  | ref k => intro _ _ _ henv; exact ⟨henv k, henv⟩
  | concat r s ihr ihs =>
    intro d env next henv
    dsimp only [translateFull]
    obtain ⟨hr1, hr2⟩ := ihr d env next henv
    obtain ⟨hs1, hs2⟩ := ihs d _ _ hr2
    exact ⟨⟨hr1, hs1⟩, hs2⟩
  | alt r s ihr ihs =>
    intro d env next henv
    dsimp only [translateFull]
    obtain ⟨hr1, hr2⟩ := ihr d env (next + 1) henv
    obtain ⟨hs1, hs2⟩ := ihs d env _ henv
    refine ⟨⟨hr1, hs1⟩, fun k => ?_⟩
    split_ifs
    · exact ⟨hr2 k, hs2 k⟩
    · exact henv k
  | group k r ihr =>
    intro d env next henv
    dsimp only [translateFull]
    obtain ⟨hr1, hr2⟩ := ihr d env next henv
    refine ⟨hr1, fun j => ?_⟩
    by_cases hjk : j = k
    · subst hjk; simpa using hr1
    · simpa [Function.update_of_ne hjk] using hr2 j
  | star r ihr =>
    intro d env next henv
    dsimp only [translateFull]
    have hup : ∀ k, LabelsAboveLt f bound (d + 1)
        (if k ∈ r.groups then .empty else liftUp (env k)) := by
      intro k; split_ifs
      · trivial
      · cases h : env k
        · trivial
        all_goals
          have hk := henv k
          rw [h] at hk
          exact hk
    obtain ⟨hpre, _⟩ := ihr (d + 1) _ (next + 2) hup
    have hres : ∀ k, LabelsAboveLt f bound d (if k ∈ r.groups then .empty else env k) := by
      intro k; split_ifs
      · trivial
      · exact henv k
    obtain ⟨hlast1, hlast2⟩ := ihr d _ _ hres
    refine ⟨⟨trivial, hpre, hlast1⟩, fun k => ?_⟩
    split_ifs
    · exact ⟨henv k, hlast2 k⟩
    · exact henv k

private theorem translateFull_complete (f : ℕ ↪ L) {e : BackrefRegex α}
    {m₁ m₂ : ℕ → Option (List α)} {word : List α} (heval : BackrefEvalReset e m₁ word m₂) :
    ∀ (env : ℕ → FullSRegex α L) (next : ℕ), 1 ≤ next →
      (∀ k, ∀ l' ∈ (env k).labelsList, ∃ l, f l = l' ∧ 1 ≤ l ∧ l < next) →
      ∀ (alt₀ : ℕ → List (ℕ × ℕ) → Choice) (deg₀ : ℕ → List (ℕ × ℕ) → ℕ → ℕ)
        (p : List (ℕ × ℕ)) (hp₀ : ValidSpinePath deg₀ 0 p),
        (∀ a ∈ p, a.1 < next) →
        (∀ k, (spineConcr f alt₀ deg₀).evalFull (spineConcr_isFull f alt₀ deg₀) (env k)
          ⟨(0, p), hp₀⟩ = m₁ k) →
        ∃ (alt₁ : ℕ → List (ℕ × ℕ) → Choice) (deg₁ : ℕ → List (ℕ × ℕ) → ℕ → ℕ)
          (hp₁ : ValidSpinePath deg₁ 0 p),
          (∀ l, l < next → (∀ q, alt₁ l q = alt₀ l q) ∧ (∀ k q, deg₁ k q l = deg₀ k q l)) ∧
          (spineConcr f alt₁ deg₁).evalFull (spineConcr_isFull f alt₁ deg₁)
            (translateFull f env next e).1 ⟨(0, p), hp₁⟩ = some word ∧
          ∀ k, (spineConcr f alt₁ deg₁).evalFull (spineConcr_isFull f alt₁ deg₁)
            ((translateFull f env next e).2.1 k) ⟨(0, p), hp₁⟩ = m₂ k := by
  induction heval with
  | epsilon m =>
    intro env next _ _ alt₀ deg₀ p hp₀ _ henv
    exact ⟨alt₀, deg₀, hp₀, fun _ _ => ⟨fun _ => rfl, fun _ _ => rfl⟩,
      Concretization.evalFull_epsilon _ _ _, henv⟩
  | char a m =>
    intro env next _ _ alt₀ deg₀ p hp₀ _ henv
    exact ⟨alt₀, deg₀, hp₀, fun _ _ => ⟨fun _ => rfl, fun _ _ => rfl⟩,
      Concretization.evalFull_char _ _ _ _, henv⟩
  | ref hmk =>
    intro env next _ _ alt₀ deg₀ p hp₀ _ henv
    exact ⟨alt₀, deg₀, hp₀, fun _ _ => ⟨fun _ => rfl, fun _ _ => rfl⟩, (henv _).trans hmk, henv⟩
  | @concat r s m₁ m₂ m₃ u v hr hs ihr ihs =>
    intro env next h1 henv_lab alt₀ deg₀ p hp₀ hp_lt henv
    dsimp only [translateFull]
    set res₁ := translateFull f env next r
    have hle₁ : next ≤ res₁.2.2 := translateFull_next_le f r env next
    obtain ⟨hr_lab, hr_env_lab⟩ := translateFull_labels_lt f r env next h1 henv_lab
    obtain ⟨alt₁, deg₁, hp₁, hag₁, hev₁, henv₁⟩ :=
      ihr env next h1 henv_lab alt₀ deg₀ p hp₀ hp_lt henv
    obtain ⟨alt₂, deg₂, hp₂, hag₂, hev₂, henv₂⟩ :=
      ihs res₁.2.1 res₁.2.2 (by omega) hr_env_lab alt₁ deg₁ p hp₁
        (fun a ha => lt_of_lt_of_le (hp_lt a ha) hle₁) henv₁
    refine ⟨alt₂, deg₂, hp₂, fun l hl => ?_, ?_, henv₂⟩
    · exact ⟨fun q => ((hag₂ l (by omega)).1 q).trans ((hag₁ l hl).1 q),
        fun k q => ((hag₂ l (by omega)).2 k q).trans ((hag₁ l hl).2 k q)⟩
    · have hev₁' : (spineConcr f alt₂ deg₂).evalFull (spineConcr_isFull f alt₂ deg₂)
          res₁.1 ⟨(0, p), hp₂⟩ = some u := by
        rw [← hev₁]
        exact spineConcr_evalFull_congr_global f hag₂ res₁.1 hr_lab 0 p hp₂ hp₁
      rw [Concretization.evalFull_concat_eq_some]
      exact ⟨u, v, hev₁', hev₂, rfl⟩
  | @alt_left r s m₁ m₂ w hr ihr =>
    intro env next h1 henv_lab alt₀ deg₀ p hp₀ hp_lt henv
    dsimp only [translateFull]
    let alt' : ℕ → List (ℕ × ℕ) → Choice := fun l q => if l = next then .left else alt₀ l q
    have hag0 : ∀ l, l < next → (∀ q, alt' l q = alt₀ l q) ∧ (∀ k q, deg₀ k q l = deg₀ k q l) :=
      fun l hl => ⟨fun _ => by simp only [alt', show l ≠ next by omega, ↓reduceIte], fun _ _ => rfl⟩
    have henv' : ∀ k, (spineConcr f alt' deg₀).evalFull (spineConcr_isFull f alt' deg₀)
        (env k) ⟨(0, p), hp₀⟩ = m₁ k := fun k =>
      (spineConcr_evalFull_congr_global f hag0 (env k) (henv_lab k) 0 p hp₀ hp₀).trans (henv k)
    obtain ⟨alt₁, deg₁, hp₁, hag₁, hev₁, henv₁⟩ := ihr env (next + 1) (by omega)
      (fun k l' hl' => by
        obtain ⟨l, hfl, h1l, hlt⟩ := henv_lab k l' hl'; exact ⟨l, hfl, h1l, by omega⟩)
      alt' deg₀ p hp₀ (fun a ha => by have := hp_lt a ha; omega) henv'
    have hnext_eq : alt₁ next p = .left := by
      rw [(hag₁ next (by omega)).1 p]; simp [alt']
    refine ⟨alt₁, deg₁, hp₁, fun l hl => ?_, ?_, fun k => ?_⟩
    · exact ⟨fun q => ((hag₁ l (by omega)).1 q).trans ((hag0 l hl).1 q),
        fun k q => (hag₁ l (by omega)).2 k q⟩
    · rw [Concretization.evalFull_alt_eq, spineConcr_alt_apply, hnext_eq]; exact hev₁
    · split_ifs with hk
      · rw [Concretization.evalFull_alt_eq, spineConcr_alt_apply, hnext_eq]; exact henv₁ k
      · push Not at hk
        rw [hr.env_eq_of_not_mem_groups hk.1, ← henv k]
        exact spineConcr_evalFull_congr_global f
          (fun l hl => ⟨fun q => ((hag₁ l (by omega)).1 q).trans ((hag0 l hl).1 q),
            fun k q => (hag₁ l (by omega)).2 k q⟩)
          (env k) (henv_lab k) 0 p hp₁ hp₀
  | @alt_right r s m₁ m₂ w hs ihs =>
    intro env next h1 henv_lab alt₀ deg₀ p hp₀ hp_lt henv
    dsimp only [translateFull]
    set res₁ := translateFull f env (next + 1) r
    have hle₁ : next + 1 ≤ res₁.2.2 := translateFull_next_le f r env (next + 1)
    let alt' : ℕ → List (ℕ × ℕ) → Choice := fun l q => if l = next then .right else alt₀ l q
    have hag0 : ∀ l, l < next → (∀ q, alt' l q = alt₀ l q) ∧ (∀ k q, deg₀ k q l = deg₀ k q l) :=
      fun l hl => ⟨fun _ => by simp only [alt', show l ≠ next by omega, ↓reduceIte], fun _ _ => rfl⟩
    have henv' : ∀ k, (spineConcr f alt' deg₀).evalFull (spineConcr_isFull f alt' deg₀)
        (env k) ⟨(0, p), hp₀⟩ = m₁ k := fun k =>
      (spineConcr_evalFull_congr_global f hag0 (env k) (henv_lab k) 0 p hp₀ hp₀).trans (henv k)
    obtain ⟨alt₂, deg₂, hp₂, hag₂, hev₂, henv₂⟩ := ihs env res₁.2.2 (by omega)
      (fun k l' hl' => by
        obtain ⟨l, hfl, h1l, hlt⟩ := henv_lab k l' hl'; exact ⟨l, hfl, h1l, by omega⟩)
      alt' deg₀ p hp₀ (fun a ha => by have := hp_lt a ha; omega) henv'
    have hnext_eq : alt₂ next p = .right := by
      rw [(hag₂ next (by omega)).1 p]; simp [alt']
    refine ⟨alt₂, deg₂, hp₂, fun l hl => ?_, ?_, fun k => ?_⟩
    · exact ⟨fun q => ((hag₂ l (by omega)).1 q).trans ((hag0 l hl).1 q),
        fun k q => (hag₂ l (by omega)).2 k q⟩
    · rw [Concretization.evalFull_alt_eq, spineConcr_alt_apply, hnext_eq]; exact hev₂
    · split_ifs with hk
      · rw [Concretization.evalFull_alt_eq, spineConcr_alt_apply, hnext_eq]; exact henv₂ k
      · push Not at hk
        rw [hs.env_eq_of_not_mem_groups hk.2, ← henv k]
        exact spineConcr_evalFull_congr_global f
          (fun l hl => ⟨fun q => ((hag₂ l (by omega)).1 q).trans ((hag0 l hl).1 q),
            fun k q => (hag₂ l (by omega)).2 k q⟩)
          (env k) (henv_lab k) 0 p hp₂ hp₀
  | @group k r m₁ m₂ w hr ihr =>
    intro env next h1 henv_lab alt₀ deg₀ p hp₀ hp_lt henv
    dsimp only [translateFull]
    obtain ⟨alt₁, deg₁, hp₁, hag₁, hev₁, henv₁⟩ :=
      ihr env next h1 henv_lab alt₀ deg₀ p hp₀ hp_lt henv
    refine ⟨alt₁, deg₁, hp₁, hag₁, hev₁, fun j => ?_⟩
    by_cases hjk : j = k
    · subst hjk; simp [hev₁]
    · simp [Function.update_of_ne hjk, henv₁ j]
  | @star_zero r m =>
    intro env next h1 henv_lab alt₀ deg₀ p hp₀ _ henv
    dsimp only [translateFull]
    let alt₁ : ℕ → List (ℕ × ℕ) → Choice := fun l q => if l = next then .left else alt₀ l q
    have hag : ∀ l, l < next → (∀ q, alt₁ l q = alt₀ l q) ∧ (∀ k q, deg₀ k q l = deg₀ k q l) :=
      fun l hl => ⟨fun _ => by simp only [alt₁, show l ≠ next by omega, ↓reduceIte], fun _ _ => rfl⟩
    have henv₁ : ∀ k, (spineConcr f alt₁ deg₀).evalFull (spineConcr_isFull f alt₁ deg₀)
        (env k) ⟨(0, p), hp₀⟩ = m k := fun k =>
      (spineConcr_evalFull_congr_global f hag (env k) (henv_lab k) 0 p hp₀ hp₀).trans (henv k)
    refine ⟨alt₁, deg₀, hp₀, hag, ?_, fun k => ?_⟩
    · rw [Concretization.evalFull_alt_eq, spineConcr_alt_apply]
      simp [alt₁]
    · split_ifs
      · rw [Concretization.evalFull_alt_eq, spineConcr_alt_apply]
        simpa [alt₁] using henv₁ k
      · exact henv₁ k
  | @star_succ r m m_last n us ms w_last hus hlast ih_us ih_last =>
    intro env next h1 henv_lab alt₀ deg₀ p hp₀ hp_lt henv
    dsimp only [translateFull]
    set env_up : ℕ → FullSRegex α L := fun k => if k ∈ r.groups then .empty else liftUp (env k)
    set res₁ := translateFull f env_up (next + 2) r
    have hle₁ : next + 2 ≤ res₁.2.2 := translateFull_next_le f r env_up (next + 2)
    have henv_up_lab : ∀ k, ∀ l' ∈ (env_up k).labelsList, ∃ l, f l = l' ∧ 1 ≤ l ∧ l < next + 2 :=
      fun k l' hl' => by
        simp only [env_up] at hl'
        split_ifs at hl'
        · cases hl'
        · rw [labelsList_liftUp] at hl'
          obtain ⟨l, hfl, h1l, hlt⟩ := henv_lab k l' hl'; exact ⟨l, hfl, h1l, by omega⟩
    obtain ⟨hpre_lab, _⟩ := translateFull_labels_lt f r env_up (next + 2) (by omega) henv_up_lab
    have hpre_above : LabelsAboveLt f (next + 2) 0 res₁.1 :=
      (translateFull_labelsAboveLt f (next + 2) r 0 env_up (next + 2) fun k => by
        simp only [env_up]; split_ifs
        · trivial
        · cases h : env k
          · trivial
          all_goals
            intro l' hl'
            rw [← h] at hl'
            obtain ⟨l, hfl, h1l, hlt⟩ := henv_lab k l' hl'
            exact ⟨l, hfl, h1l, by omega⟩).1
    let altB : ℕ → List (ℕ × ℕ) → Choice := fun l q => if l = next then .right else alt₀ l q
    let degB : ℕ → List (ℕ × ℕ) → ℕ → ℕ :=
      fun k q l => if k = 0 ∧ q = p ∧ l = next + 1 then n else deg₀ k q l
    have hagB : ∀ l, l < next → (∀ q, altB l q = alt₀ l q) ∧ (∀ k q, degB k q l = deg₀ k q l) :=
      fun l hl =>
        ⟨fun _ => by simp only [altB, show l ≠ next by omega, ↓reduceIte],
         fun _ _ => by simp only [degB, show l ≠ next + 1 by omega, and_false, ↓reduceIte]⟩
    have hpB : ValidSpinePath degB 0 p :=
      validSpinePath_congr hp₀ fun q l _ hl => by
        rw [List.mem_map] at hl
        rcases hl with ⟨a, ha, rfl⟩
        have := hp_lt a ha
        dsimp only [degB]
        split_ifs
        · omega
        · rfl
    have henvB : ∀ k, (spineConcr f altB degB).evalFull (spineConcr_isFull f altB degB)
        (env k) ⟨(0, p), hpB⟩ = m k := fun k =>
      (spineConcr_evalFull_congr_global f hagB (env k) (henv_lab k) 0 p hpB hp₀).trans (henv k)
    have hchild : ∀ i : Fin n,
        ∃ (altC : ℕ → List (ℕ × ℕ) → Choice) (degC : ℕ → List (ℕ × ℕ) → ℕ → ℕ)
          (hc : ValidSpinePath degC 0 ((next + 1, i.val) :: p)),
          (∀ l, l < next + 2 → (∀ q, altC l q = altB l q) ∧ (∀ k q, degC k q l = degB k q l)) ∧
          (spineConcr f altC degC).evalFull (spineConcr_isFull f altC degC) res₁.1
            ⟨(0, (next + 1, i.val) :: p), hc⟩ = some (us i) := by
      intro i
      have hciB : ValidSpinePath degB 0 ((next + 1, i.val) :: p) := by
        refine ⟨by omega, ?_, hpB⟩
        simp [degB]
      have henv_ci : ∀ k, (spineConcr f altB degB).evalFull (spineConcr_isFull f altB degB)
          (env_up k) ⟨(0, (next + 1, i.val) :: p), hciB⟩ = resetEnv r.groups m k := by
        intro k
        simp only [env_up, resetEnv_apply]
        split_ifs
        · simp
        · rw [evalFull_liftUp, spineConcr_parent_cons f altB degB (by omega) (by simp [degB]) hpB,
            henvB k]
      have hci_lt : ∀ a ∈ (next + 1, i.val) :: p, a.1 < next + 2 := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | hmem
        · omega
        · have := hp_lt a hmem; omega
      obtain ⟨altC, degC, hc, hagC, hevC, _⟩ :=
        ih_us i env_up (next + 2) (by omega) henv_up_lab
          altB degB ((next + 1, i.val) :: p) hciB hci_lt henv_ci
      exact ⟨altC, degC, hc, hagC, hevC⟩
    choose altC degC hcC hagC hevC using hchild
    let findChild (q : List (ℕ × ℕ)) : Option (Fin n) :=
      if hlen : p.length < q.length then
        match q.drop (q.length - p.length - 1) with
        | (l, idx) :: rest =>
          if hmatch : l = next + 1 ∧ rest = p then
            if hidx : idx < n then some ⟨idx, hidx⟩ else none
          else none
        | [] => none
      else none
    have hfind_suffix : ∀ (i : Fin n) (q : List (ℕ × ℕ)),
        ((next + 1, i.val) :: p) <:+ q → findChild q = some i := by
      intro i q hsuf
      rcases hsuf with ⟨pref, rfl⟩
      have hlen : p.length < (pref ++ (next + 1, i.val) :: p).length := by simp; omega
      have hsub : (pref ++ (next + 1, i.val) :: p).length - p.length - 1 = pref.length := by
        simp; omega
      simp only [findChild, hlen, ↓reduceDIte, hsub, List.drop_left, true_and, i.isLt]
    let altM : ℕ → List (ℕ × ℕ) → Choice := fun l q =>
      if next + 2 ≤ l then
        match findChild q with
        | some i => altC i l q
        | none => altB l q
      else altB l q
    let degM : ℕ → List (ℕ × ℕ) → ℕ → ℕ := fun k q l =>
      if next + 2 ≤ l then
        if k = 0 then
          match findChild q with
          | some i => degC i 0 q l
          | none => degB 0 q l
        else degB k q l
      else degB k q l
    have hagM_glob : ∀ l, l < next + 2 →
        (∀ q, altM l q = altB l q) ∧ (∀ k q, degM k q l = degB k q l) := fun l hl =>
      ⟨fun _ => by simp only [altM, show ¬ next + 2 ≤ l by omega, ↓reduceIte],
       fun _ _ => by simp only [degM, show ¬ next + 2 ≤ l by omega, ↓reduceIte]⟩
    have hagM_child : ∀ (i : Fin n) (l : ℕ), next + 2 ≤ l → ∀ q,
        ((next + 1, i.val) :: p) <:+ q →
        altM l q = altC i l q ∧ degM 0 q l = degC i 0 q l := by
      intro i l hl q hsuf
      simp [altM, degM, hl, hfind_suffix i q hsuf]
    have hpM : ValidSpinePath degM 0 p :=
      validSpinePath_congr hpB fun q l _ hl => by
        rw [List.mem_map] at hl
        rcases hl with ⟨a, ha, rfl⟩
        have := hp_lt a ha
        exact ((hagM_glob a.1 (by omega)).2 0 q).symm
    have hpre_evalM : (spineConcr f altM degM).evalFull (spineConcr_isFull f altM degM)
        (.star (f (next + 1)) res₁.1) ⟨(0, p), hpM⟩ = some (List.ofFn us).flatten := by
      rw [Concretization.evalFull_star_eq_some]
      refine ⟨List.ofFn us, ?_, rfl⟩
      rw [Concretization.list_mapM_option_eq_some]
      have hdegM_star : degM 0 p (next + 1) = n := by
        rw [(hagM_glob (next + 1) (by omega)).2 0 p]; simp [degB]
      rw [spineConcr_star_pos f altM degM (by omega)]
      refine ⟨by simp [hdegM_star], fun idx hidx => ?_⟩
      simp only [List.length_map, List.length_finRange, hdegM_star] at hidx
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Fin.cast_mk]
      have heq_ci := spineConcr_evalFull_congr_below f (bound := next + 2)
        (alt₁ := altM) (alt₂ := altC ⟨idx, hidx⟩) (deg₁ := degM) (deg₂ := degC ⟨idx, hidx⟩)
        ((next + 1, idx) :: p)
        (fun l hl => ⟨fun q => ((hagM_glob l hl).1 q).trans ((hagC ⟨idx, hidx⟩ l hl).1 q).symm,
          fun k q => ((hagM_glob l hl).2 k q).trans ((hagC ⟨idx, hidx⟩ l hl).2 k q).symm⟩)
        (hagM_child ⟨idx, hidx⟩)
        res₁.1 (fun l' hl' => by
          obtain ⟨l, hfl, h1l, _⟩ := hpre_lab l' hl'; exact ⟨l, hfl, h1l⟩)
        0 hpre_above [] le_rfl
        ⟨by omega, by rw [hdegM_star]; exact hidx, hpM⟩ (hcC ⟨idx, hidx⟩)
      exact heq_ci.trans (hevC ⟨idx, hidx⟩)
    set env_res : ℕ → FullSRegex α L := fun k => if k ∈ r.groups then .empty else env k
    have henv_res_lab : ∀ k, ∀ l' ∈ (env_res k).labelsList,
        ∃ l, f l = l' ∧ 1 ≤ l ∧ l < res₁.2.2 := fun k l' hl' => by
      simp only [env_res] at hl'; split_ifs at hl'
      · cases hl'
      · obtain ⟨l, hfl, h1l, hlt⟩ := henv_lab k l' hl'; exact ⟨l, hfl, h1l, by omega⟩
    have henv_resM : ∀ k, (spineConcr f altM degM).evalFull (spineConcr_isFull f altM degM)
        (env_res k) ⟨(0, p), hpM⟩ = resetEnv r.groups m k := by
      intro k
      simp only [env_res, resetEnv_apply]
      split_ifs
      · simp
      · exact (spineConcr_evalFull_congr_global f (fun l hl => hagM_glob l (by omega))
          (env k) (henv_lab k) 0 p hpM hpB).trans (henvB k)
    obtain ⟨altF, degF, hpF, hagF, hevF, henvF⟩ :=
      ih_last env_res res₁.2.2 (by omega) henv_res_lab altM degM p hpM
        (fun a ha => by have := hp_lt a ha; omega) henv_resM
    have hstar_lab : ∀ l' ∈ (FullSRegex.star (f (next + 1)) res₁.1).labelsList,
        ∃ l, f l = l' ∧ 1 ≤ l ∧ l < res₁.2.2 := by
      intro l' hl'
      simp only [FullSRegex.labelsList_star, List.mem_cons] at hl'
      rcases hl' with h0 | h
      · exact ⟨next + 1, h0.symm, by omega, by omega⟩
      · exact hpre_lab l' h
    have hpre_evalF : (spineConcr f altF degF).evalFull (spineConcr_isFull f altF degF)
        (.star (f (next + 1)) res₁.1) ⟨(0, p), hpF⟩ = some (List.ofFn us).flatten :=
      (spineConcr_evalFull_congr_global f hagF _ hstar_lab 0 p hpF hpM).trans hpre_evalM
    have hnextF : altF next p = .right := by
      rw [(hagF next (by omega)).1 p, (hagM_glob next (by omega)).1 p]; simp [altB]
    have hag_all : ∀ l, l < next →
        (∀ q, altF l q = alt₀ l q) ∧ (∀ k q, degF k q l = deg₀ k q l) := fun l hl =>
      ⟨fun q => ((hagF l (by omega)).1 q).trans (((hagM_glob l (by omega)).1 q).trans
          ((hagB l hl).1 q)),
       fun k q => ((hagF l (by omega)).2 k q).trans (((hagM_glob l (by omega)).2 k q).trans
          ((hagB l hl).2 k q))⟩
    refine ⟨altF, degF, hpF, hag_all, ?_, fun k => ?_⟩
    · rw [Concretization.evalFull_alt_eq, spineConcr_alt_apply, hnextF]
      rw [Choice.apply_right]
      rw [Concretization.evalFull_concat_eq_some]
      exact ⟨(List.ofFn us).flatten, w_last, hpre_evalF, hevF, rfl⟩
    · split_ifs with hk
      · rw [Concretization.evalFull_alt_eq, spineConcr_alt_apply, hnextF]
        exact henvF k
      · simp only [hlast.env_eq_of_not_mem_groups hk, resetEnv_apply, hk, ↓reduceIte, ← henv k]
        exact spineConcr_evalFull_congr_global f hag_all (env k) (henv_lab k) 0 p hpF hp₀

private theorem translatePure_eq_translateFull (f : ℕ ↪ L) (e : BackrefRegex α) :
    ∀ (avail blocked : List ℕ) (envP : ℕ → PureSRegex α L) (envF : ℕ → FullSRegex α L) (next : ℕ),
      e.NoStarCrossingAux avail blocked →
      (∀ k, k ∉ avail → k ∉ blocked → envP k = .empty ∧ envF k = .empty) →
      (∀ k, k ∉ blocked → FullSRegex.ofPure (envP k) = envF k) →
      FullSRegex.ofPure (translatePure f envP next e).1 = (translateFull f envF next e).1 ∧
      (translatePure f envP next e).2.2 = (translateFull f envF next e).2.2 ∧
      (∀ k, k ∉ avail ++ e.groups → k ∉ blocked →
        (translatePure f envP next e).2.1 k = .empty ∧
        (translateFull f envF next e).2.1 k = .empty) ∧
      (∀ k, k ∉ blocked →
        FullSRegex.ofPure ((translatePure f envP next e).2.1 k) =
          (translateFull f envF next e).2.1 k) := by
  induction e with
  | empty =>
    intro avail blocked envP envF next _ hnil hag
    exact ⟨rfl, rfl, fun k h1 h2 => hnil k (by simpa using h1) h2, hag⟩
  | epsilon =>
    intro avail blocked envP envF next _ hnil hag
    exact ⟨rfl, rfl, fun k h1 h2 => hnil k (by simpa using h1) h2, hag⟩
  | char a =>
    intro avail blocked envP envF next _ hnil hag
    exact ⟨rfl, rfl, fun k h1 h2 => hnil k (by simpa using h1) h2, hag⟩
  | ref k =>
    intro avail blocked envP envF next hnsc hnil hag
    exact ⟨hag k hnsc, rfl,
      fun j h1 h2 => hnil j (by simpa using h1) h2, hag⟩
  | concat r s ihr ihs =>
    intro avail blocked envP envF next hnsc hnil hag
    dsimp only [translatePure, translateFull]
    obtain ⟨hr1, hr_next, hr_nil, hr_ag⟩ := ihr avail blocked envP envF next hnsc.1 hnil hag
    rw [hr_next]
    obtain ⟨hs1, hs_next, hs_nil, hs_ag⟩ :=
      ihs (avail ++ r.groups) blocked _ _ _ hnsc.2 hr_nil hr_ag
    refine ⟨by simp [hr1, hs1], hs_next, fun k h1 h2 => ?_, hs_ag⟩
    simp only [BackrefRegex.groups_concat, ← List.append_assoc] at h1
    exact hs_nil k h1 h2
  | alt r s ihr ihs =>
    intro avail blocked envP envF next hnsc hnil hag
    dsimp only [translatePure, translateFull]
    obtain ⟨hr1, hr_next, hr_nil, hr_ag⟩ := ihr avail blocked envP envF (next + 1) hnsc.1 hnil hag
    rw [hr_next]
    obtain ⟨hs1, hs_next, hs_nil, hs_ag⟩ := ihs avail blocked envP envF _ hnsc.2 hnil hag
    refine ⟨by simp [hr1, hs1], hs_next, fun k h1 h2 => ?_, fun k hk => ?_⟩
    · simp only [BackrefRegex.groups_alt, List.mem_append, not_or] at h1
      simp only [h1.2.1, h1.2.2, or_self, ↓reduceIte]
      exact hnil k h1.1 h2
    · split_ifs
      · simp [hr_ag k hk, hs_ag k hk]
      · exact hag k hk
  | group k r ihr =>
    intro avail blocked envP envF next hnsc hnil hag
    dsimp only [translatePure, translateFull]
    obtain ⟨hr1, hr_next, hr_nil, hr_ag⟩ := ihr avail blocked envP envF next hnsc hnil hag
    refine ⟨hr1, hr_next, fun j h1 h2 => ?_, fun j hj => ?_⟩
    · simp only [BackrefRegex.groups_group, List.mem_append, List.mem_cons, not_or] at h1
      rw [Function.update_of_ne h1.2.1, Function.update_of_ne h1.2.1]
      exact hr_nil j (by simp [h1.1, h1.2.2]) h2
    · by_cases hjk : j = k
      · subst hjk; simp [hr1]
      · simp [Function.update_of_ne hjk, hr_ag j hj]
  | star r ihr =>
    intro avail blocked envP envF next hnsc hnil hag
    dsimp only [translatePure, translateFull]
    set blocked' := blocked ++ avail.filter (fun k => decide (k ∉ r.groups))
    have hpre_nil : ∀ k, k ∉ ([] : List ℕ) → k ∉ blocked' →
        (PureSRegex.empty : PureSRegex α L) = .empty ∧
        (if k ∈ r.groups then (FullSRegex.empty : FullSRegex α L) else liftUp (envF k)) =
          .empty := by
      intro k _ hnb
      refine ⟨rfl, ?_⟩
      split_ifs with hrg
      · rfl
      · simp only [blocked', List.mem_append, List.mem_filter, decide_eq_true_eq, not_or,
          not_and] at hnb
        have hav : k ∉ avail := fun h => hnb.2 h hrg
        rw [(hnil k hav hnb.1).2]; rfl
    have hpre_ag : ∀ k, k ∉ blocked' →
        FullSRegex.ofPure (PureSRegex.empty : PureSRegex α L) =
        (if k ∈ r.groups then FullSRegex.empty else liftUp (envF k)) := fun k hnb =>
      (hpre_nil k (by simp) hnb).2.symm
    obtain ⟨hpre1, hpre_next, _, _⟩ := ihr [] blocked' (fun _ => .empty)
      (fun k => if k ∈ r.groups then .empty else liftUp (envF k)) (next + 2) hnsc hpre_nil hpre_ag
    rw [hpre_next]
    have hnsc_mono : ∀ (e' : BackrefRegex α) (a₁ b₁ a₂ b₂ : List ℕ),
        (∀ x ∈ b₂, x ∈ b₁) → (∀ x ∈ a₂, x ∈ a₁ ∨ x ∈ b₁) →
        e'.NoStarCrossingAux a₁ b₁ → e'.NoStarCrossingAux a₂ b₂ := by
      intro e'
      induction e' with
      | empty | epsilon | char => intro _ _ _ _ _ _ _; trivial
      | ref k => intro _ _ _ _ hb _ h hk; exact h (hb k hk)
      | group _ r' ihr' => intro a₁ b₁ a₂ b₂ hb ha h; exact ihr' a₁ b₁ a₂ b₂ hb ha h
      | alt r' s' ihr' ihs' =>
        intro a₁ b₁ a₂ b₂ hb ha h
        exact ⟨ihr' a₁ b₁ a₂ b₂ hb ha h.1, ihs' a₁ b₁ a₂ b₂ hb ha h.2⟩
      | concat r' s' ihr' ihs' =>
        intro a₁ b₁ a₂ b₂ hb ha h
        refine ⟨ihr' a₁ b₁ a₂ b₂ hb ha h.1,
          ihs' (a₁ ++ r'.groups) b₁ (a₂ ++ r'.groups) b₂ hb (fun x hx => ?_) h.2⟩
        rcases List.mem_append.mp hx with h1 | h2
        · rcases ha x h1 with h3 | h4
          · exact Or.inl (List.mem_append_left _ h3)
          · exact Or.inr h4
        · exact Or.inl (List.mem_append_right _ h2)
      | star r' ihr' =>
        intro a₁ b₁ a₂ b₂ hb ha h
        refine ihr' [] (b₁ ++ a₁.filter (fun k => decide (k ∉ r'.groups)))
          [] (b₂ ++ a₂.filter (fun k => decide (k ∉ r'.groups))) (fun x hx => ?_)
          (fun _ h => by cases h) h
        rcases List.mem_append.mp hx with h1 | h2
        · exact List.mem_append_left _ (hb x h1)
        · simp only [List.mem_filter, decide_eq_true_eq] at h2
          rcases ha x h2.1 with h3 | h4
          · exact List.mem_append_right _ (List.mem_filter.mpr ⟨h3, decide_eq_true h2.2⟩)
          · exact List.mem_append_left _ h4
    have hnsc_last : r.NoStarCrossingAux (avail.filter (fun k => decide (k ∉ r.groups))) blocked :=
      hnsc_mono r [] blocked' _ blocked
        (fun x hx => List.mem_append_left _ hx)
        (fun x hx => Or.inr (List.mem_append_right _ hx)) hnsc
    have hres_nil : ∀ k, k ∉ avail.filter (fun k => decide (k ∉ r.groups)) → k ∉ blocked →
        (if k ∈ r.groups then (PureSRegex.empty : PureSRegex α L) else envP k) = .empty ∧
        (if k ∈ r.groups then (FullSRegex.empty : FullSRegex α L) else envF k) = .empty := by
      intro k ha hb
      split_ifs with hrg
      · exact ⟨rfl, rfl⟩
      · have hav : k ∉ avail := fun h => ha (List.mem_filter.mpr ⟨h, decide_eq_true hrg⟩)
        exact hnil k hav hb
    have hres_ag : ∀ k, k ∉ blocked →
        FullSRegex.ofPure (if k ∈ r.groups then PureSRegex.empty else envP k) =
        (if k ∈ r.groups then FullSRegex.empty else envF k) := by
      intro k hk; split_ifs
      · rfl
      · exact hag k hk
    obtain ⟨hlast1, hlast_next, hlast_nil, hlast_ag⟩ :=
      ihr _ blocked _ _ _ hnsc_last hres_nil hres_ag
    refine ⟨by simp [hpre1, hlast1], hlast_next,
      fun k h1 h2 => ?_, fun k hk => ?_⟩
    · simp only [BackrefRegex.groups_star, List.mem_append, not_or] at h1
      simp only [h1.2, ↓reduceIte]
      exact hnil k h1.1 h2
    · split_ifs
      · simp [hag k hk, hlast_ag k hk]
      · exact hag k hk

end Translation

/-! ### Theorem `thm:REGEX` (`main.tex:876-892`) -/

/-- **Theorem `thm:REGEX` (full sregex case, `main.tex:876-892`)**: under iteration-reset
`∅`-default semantics (`main.tex:880`), every regular expression with backreferences `e` can be
transformed into an equivalent full synchronized regular expression. -/
theorem backrefRegex_to_fullSRegex {α : Type u} {L : Type v} [Infinite L] (e : BackrefRegex α) :
    IsFullSynchronized L e.langReset := by
  rw [isFullSynchronized_iff]
  let f : ℕ ↪ L := Infinite.natEmbedding L
  refine ⟨(translateFull f (fun _ => .empty) 1 e).1, ?_⟩
  ext w
  rw [FullSRegex.mem_lang_iff, BackrefRegex.mem_langReset_iff]
  constructor
  · rintro ⟨I, C, hfull, hinj, hev⟩
    obtain ⟨m', hm', _⟩ := translateFull_sound f C hfull hinj e (fun _ => .empty) 1
      (fun _ => none) C.init w (fun _ => Concretization.evalFull_empty _ _ _) hev
    exact ⟨m', hm'⟩
  · rintro ⟨m', hm'⟩
    obtain ⟨alt₁, deg₁, hp₁, _, hev₁, _⟩ :=
      translateFull_complete f hm' (fun _ => .empty) 1 le_rfl (fun _ _ h => by cases h)
        (fun _ _ => .left) (fun _ _ _ => 0) [] trivial (fun _ h => by cases h)
        (fun _ => Concretization.evalFull_empty _ _ _)
    exact ⟨SpinePathWorld deg₁, spineConcr f alt₁ deg₁, spineConcr_isFull f alt₁ deg₁,
      spineConcr_isInjective f alt₁ deg₁, by rw [spineConcr_init]; exact hev₁⟩

/-- **Theorem `thm:REGEX` (pure sregex case, `main.tex:876-892`)**: if `e` has no backreferences
inside Kleene stars pointing to capturing groups outside those stars (`NoStarCrossingBackref`),
the translation yields an equivalent pure synchronized regular expression. -/
theorem backrefRegex_to_pureSRegex {α : Type u} {L : Type v} [Infinite L] (e : BackrefRegex α)
    (hnsc : e.NoStarCrossingBackref) :
    IsPureSynchronized L e.langReset := by
  rw [isPureSynchronized_iff]
  let f : ℕ ↪ L := Infinite.natEmbedding L
  refine ⟨(translatePure f (fun _ => .empty) 1 e).1, ?_⟩
  rw [← PureSRegex.lang_eq_ofPure_lang]
  have heq := (translatePure_eq_translateFull f e [] [] (fun _ => .empty) (fun _ => .empty) 1
    hnsc (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl)).1
  rw [heq]
  ext w
  rw [FullSRegex.mem_lang_iff, BackrefRegex.mem_langReset_iff]
  constructor
  · rintro ⟨I, C, hfull, hinj, hev⟩
    obtain ⟨m', hm', _⟩ := translateFull_sound f C hfull hinj e (fun _ => .empty) 1
      (fun _ => none) C.init w (fun _ => Concretization.evalFull_empty _ _ _) hev
    exact ⟨m', hm'⟩
  · rintro ⟨m', hm'⟩
    obtain ⟨alt₁, deg₁, hp₁, _, hev₁, _⟩ :=
      translateFull_complete f hm' (fun _ => .empty) 1 le_rfl (fun _ _ h => by cases h)
        (fun _ _ => .left) (fun _ _ _ => 0) [] trivial (fun _ h => by cases h)
        (fun _ => Concretization.evalFull_empty _ _ _)
    exact ⟨SpinePathWorld deg₁, spineConcr f alt₁ deg₁, spineConcr_isFull f alt₁ deg₁,
      spineConcr_isInjective f alt₁ deg₁, by rw [spineConcr_init]; exact hev₁⟩

end Papers.arxiv_2608_18007

end
