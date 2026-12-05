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

public import Papers.arxiv_2608_18007.Concretizations

/-!
# Backreference Regex Syntax, Semantics, and Spine-Path Concretizations

This module defines the syntax and semantics of regular expressions with backreferences for
Section 7.1 (`sec:backreferences`, `main.tex:856-892`), along with the spine-path tree
concretization infrastructure used in the completeness proof of Theorem `thm:REGEX`
(`Backreferences.lean`) and the worked examples (`BackrefExamples.lean`).

## Main definitions

* `Papers.arxiv_2608_18007.BackrefRegex`: regular expressions with numbered capturing groups
  and backreferences.
* `Papers.arxiv_2608_18007.BackrefEvalReset`, `Papers.arxiv_2608_18007.BackrefRegex.langReset`:
  `∅`-default iteration-reset backreference semantics (`main.tex:880`).
* `Papers.arxiv_2608_18007.BackrefEvalPersist`,
  `Papers.arxiv_2608_18007.BackrefRegex.langPersist`: `∅`-default persistent-memory
  (Perl/Python/Java) semantics (`main.tex:871`).
* `Papers.arxiv_2608_18007.BackrefRegex.NoStarCrossingBackref`: absence of backreferences inside
  Kleene stars pointing to capturing groups outside those stars (`main.tex:878`).
* `Papers.arxiv_2608_18007.ValidSpinePath`, `Papers.arxiv_2608_18007.SpinePathWorld`,
  `Papers.arxiv_2608_18007.spineConcr`: full injective tree concretizations indexed by
  spine-paths.

## Main results

* `Papers.arxiv_2608_18007.BackrefRegex.langReset_eq_langPersist_of_noGroupInStar`: equivalence
  of iteration-reset and persistent-memory semantics when no capturing group lies inside a star.
* `Papers.arxiv_2608_18007.spineConcr_evalFull_congr_global`,
  `Papers.arxiv_2608_18007.spineConcr_evalFull_congr_below`: label-agreement congruence lemmas
  for `spineConcr`.
-/

public section

namespace Papers.arxiv_2608_18007

universe u v

/-! ### Syntax and Semantics of Regular Expressions with Backreferences -/

section BackrefSyntax

/-- Regular expressions with numbered capturing groups `⟨r⟩_k` and backreferences `\k`
(Section 7.1, `main.tex:856-875`). -/
inductive BackrefRegex (α : Type u) : Type u where
  /-- Empty language `∅`. -/
  | empty : BackrefRegex α
  /-- Empty word `ε`. -/
  | epsilon : BackrefRegex α
  /-- Single character `a ∈ Σ`. -/
  | char (a : α) : BackrefRegex α
  /-- Concatenation `r s`. -/
  | concat (r s : BackrefRegex α) : BackrefRegex α
  /-- Alternation `r | s`. -/
  | alt (r s : BackrefRegex α) : BackrefRegex α
  /-- Kleene star `r^*`. -/
  | star (r : BackrefRegex α) : BackrefRegex α
  /-- Capturing group `⟨r⟩_k` with group identifier `k`. -/
  | group (k : ℕ) (r : BackrefRegex α) : BackrefRegex α
  /-- Backreference `\k` to capturing group `k`. -/
  | ref (k : ℕ) : BackrefRegex α
deriving DecidableEq, Repr

namespace BackrefRegex

variable {α : Type u}

/-- List of all capturing group identifiers declared inside `e`. -/
@[expose] def groups : BackrefRegex α → List ℕ
  | .empty | .epsilon | .char _ | .ref _ => []
  | .concat r s | .alt r s => r.groups ++ s.groups
  | .star r => r.groups
  | .group k r => k :: r.groups

@[simp] theorem groups_empty : (.empty : BackrefRegex α).groups = [] := rfl
@[simp] theorem groups_epsilon : (.epsilon : BackrefRegex α).groups = [] := rfl
@[simp] theorem groups_char (a : α) : (.char a : BackrefRegex α).groups = [] := rfl
@[simp] theorem groups_ref (k : ℕ) : (.ref k : BackrefRegex α).groups = [] := rfl
@[simp] theorem groups_concat (r s : BackrefRegex α) :
    (r.concat s).groups = r.groups ++ s.groups := rfl
@[simp] theorem groups_alt (r s : BackrefRegex α) :
    (r.alt s).groups = r.groups ++ s.groups := rfl
@[simp] theorem groups_star (r : BackrefRegex α) : r.star.groups = r.groups := rfl
@[simp] theorem groups_group (k : ℕ) (r : BackrefRegex α) :
    (BackrefRegex.group k r).groups = k :: r.groups := rfl

/-- Every capturing group identifier occurs at most once (`main.tex:862`). -/
@[expose] def DistinctGroups (e : BackrefRegex α) : Prop :=
  e.groups.Nodup

/-- Characterization of `DistinctGroups` in terms of `groups.Nodup`. -/
theorem distinctGroups_iff (e : BackrefRegex α) : e.DistinctGroups ↔ e.groups.Nodup := Iff.rfl

/-- Predicate that no capturing group occurs inside any Kleene star. -/
@[expose] def NoGroupInStar : BackrefRegex α → Prop
  | .empty | .epsilon | .char _ | .ref _ => True
  | .concat r s | .alt r s => r.NoGroupInStar ∧ s.NoGroupInStar
  | .group _ r => r.NoGroupInStar
  | .star r => r.groups = []

@[simp] theorem noGroupInStar_empty : (.empty : BackrefRegex α).NoGroupInStar := trivial
@[simp] theorem noGroupInStar_epsilon : (.epsilon : BackrefRegex α).NoGroupInStar := trivial
@[simp] theorem noGroupInStar_char (a : α) : (.char a : BackrefRegex α).NoGroupInStar := trivial
@[simp] theorem noGroupInStar_ref (k : ℕ) : (.ref k : BackrefRegex α).NoGroupInStar := trivial

/-- `NoGroupInStar` on concatenation. -/
theorem noGroupInStar_concat (r s : BackrefRegex α) :
    (r.concat s).NoGroupInStar ↔ r.NoGroupInStar ∧ s.NoGroupInStar := Iff.rfl

/-- `NoGroupInStar` on alternation. -/
theorem noGroupInStar_alt (r s : BackrefRegex α) :
    (r.alt s).NoGroupInStar ↔ r.NoGroupInStar ∧ s.NoGroupInStar := Iff.rfl

/-- `NoGroupInStar` on capturing group. -/
theorem noGroupInStar_group (k : ℕ) (r : BackrefRegex α) :
    (BackrefRegex.group k r).NoGroupInStar ↔ r.NoGroupInStar := Iff.rfl

/-- `NoGroupInStar` on Kleene star. -/
theorem noGroupInStar_star (r : BackrefRegex α) :
    r.star.NoGroupInStar ↔ r.groups = [] := Iff.rfl

/-- Helper for `NoStarCrossingBackref`: `avail` tracks capturing groups defined earlier in the
current star scope, while `blocked` tracks capturing groups defined outside an enclosing star. -/
@[expose] def NoStarCrossingAux (avail blocked : List ℕ) : BackrefRegex α → Prop
  | .empty | .epsilon | .char _ => True
  | .ref k => k ∉ blocked
  | .concat r s =>
      r.NoStarCrossingAux avail blocked ∧
      s.NoStarCrossingAux (avail ++ r.groups) blocked
  | .alt r s =>
      r.NoStarCrossingAux avail blocked ∧
      s.NoStarCrossingAux avail blocked
  | .group _ r => r.NoStarCrossingAux avail blocked
  | .star r =>
      r.NoStarCrossingAux [] (blocked ++ avail.filter (fun k => decide (k ∉ r.groups)))

@[simp] theorem noStarCrossingAux_empty (avail blocked : List ℕ) :
    (.empty : BackrefRegex α).NoStarCrossingAux avail blocked := trivial
@[simp] theorem noStarCrossingAux_epsilon (avail blocked : List ℕ) :
    (.epsilon : BackrefRegex α).NoStarCrossingAux avail blocked := trivial
@[simp] theorem noStarCrossingAux_char (avail blocked : List ℕ) (a : α) :
    (.char a : BackrefRegex α).NoStarCrossingAux avail blocked := trivial

/-- `NoStarCrossingAux` on backreference. -/
theorem noStarCrossingAux_ref (avail blocked : List ℕ) (k : ℕ) :
    (.ref k : BackrefRegex α).NoStarCrossingAux avail blocked ↔ k ∉ blocked := Iff.rfl

/-- `NoStarCrossingAux` on concatenation. -/
theorem noStarCrossingAux_concat (avail blocked : List ℕ) (r s : BackrefRegex α) :
    (r.concat s).NoStarCrossingAux avail blocked ↔
      r.NoStarCrossingAux avail blocked ∧
      s.NoStarCrossingAux (avail ++ r.groups) blocked := Iff.rfl

/-- `NoStarCrossingAux` on alternation. -/
theorem noStarCrossingAux_alt (avail blocked : List ℕ) (r s : BackrefRegex α) :
    (r.alt s).NoStarCrossingAux avail blocked ↔
      r.NoStarCrossingAux avail blocked ∧ s.NoStarCrossingAux avail blocked := Iff.rfl

/-- `NoStarCrossingAux` on capturing group. -/
theorem noStarCrossingAux_group (avail blocked : List ℕ) (k : ℕ) (r : BackrefRegex α) :
    (BackrefRegex.group k r).NoStarCrossingAux avail blocked ↔
      r.NoStarCrossingAux avail blocked := Iff.rfl

/-- `NoStarCrossingAux` on Kleene star. -/
theorem noStarCrossingAux_star (avail blocked : List ℕ) (r : BackrefRegex α) :
    r.star.NoStarCrossingAux avail blocked ↔
      r.NoStarCrossingAux [] (blocked ++ avail.filter (fun k => decide (k ∉ r.groups))) := Iff.rfl

/-- Predicate that no backreference inside a Kleene star refers to a capturing group defined
outside that star (`main.tex:878`). -/
@[expose] def NoStarCrossingBackref (e : BackrefRegex α) : Prop :=
  e.NoStarCrossingAux [] []

/-- Characterization of `NoStarCrossingBackref`. -/
theorem noStarCrossingBackref_iff (e : BackrefRegex α) :
    e.NoStarCrossingBackref ↔ e.NoStarCrossingAux [] [] := Iff.rfl

end BackrefRegex

/-- Reset all capturing group identifiers in `G` to `none`, leaving all other groups unchanged. -/
@[expose] def resetEnv {α : Type u} (G : List ℕ) (m : ℕ → Option (List α)) :
    ℕ → Option (List α) :=
  fun k => if k ∈ G then none else m k

/-- Application equation for `resetEnv`. -/
theorem resetEnv_apply {α : Type u} (G : List ℕ) (m : ℕ → Option (List α)) (k : ℕ) :
    resetEnv G m k = if k ∈ G then none else m k := rfl

@[simp] theorem resetEnv_nil {α : Type u} (m : ℕ → Option (List α)) :
    resetEnv [] m = m := by
  funext k; simp [resetEnv]

@[simp] theorem resetEnv_apply_of_mem {α : Type u} {G : List ℕ} {m : ℕ → Option (List α)}
    {k : ℕ} (hk : k ∈ G) : resetEnv G m k = none := by
  simp [resetEnv, hk]

@[simp] theorem resetEnv_apply_of_not_mem {α : Type u} {G : List ℕ} {m : ℕ → Option (List α)}
    {k : ℕ} (hk : k ∉ G) : resetEnv G m k = m k := by
  simp [resetEnv, hk]

/-- Iteration-reset `∅`-default semantics of `BackrefRegex α` (`main.tex:871, 880`): each iteration
of `r^*` clears capturing groups declared inside `r` (preserving outer captures), and after
`n + 1` iterations the final iteration's captures survive. -/
inductive BackrefEvalReset {α : Type u} :
    BackrefRegex α → (ℕ → Option (List α)) → List α → (ℕ → Option (List α)) → Prop where
  | epsilon (m) : BackrefEvalReset .epsilon m [] m
  | char (a m) : BackrefEvalReset (.char a) m [a] m
  | concat {r s m₁ m₂ m₃ u v} :
      BackrefEvalReset r m₁ u m₂ → BackrefEvalReset s m₂ v m₃ →
      BackrefEvalReset (.concat r s) m₁ (u ++ v) m₃
  | alt_left {r s m₁ m₂ w} :
      BackrefEvalReset r m₁ w m₂ → BackrefEvalReset (.alt r s) m₁ w m₂
  | alt_right {r s m₁ m₂ w} :
      BackrefEvalReset s m₁ w m₂ → BackrefEvalReset (.alt r s) m₁ w m₂
  | star_zero {r m} : BackrefEvalReset (.star r) m [] m
  | star_succ {r m m_last} {n : ℕ} {us : Fin n → List α}
      {ms : Fin n → (ℕ → Option (List α))} {w_last : List α} :
      (∀ i : Fin n, BackrefEvalReset r (resetEnv r.groups m) (us i) (ms i)) →
      BackrefEvalReset r (resetEnv r.groups m) w_last m_last →
      BackrefEvalReset (.star r) m ((List.ofFn us).flatten ++ w_last) m_last
  | group {k r m₁ m₂ w} :
      BackrefEvalReset r m₁ w m₂ →
      BackrefEvalReset (.group k r) m₁ w (Function.update m₂ k (some w))
  | ref {k m w} : m k = some w → BackrefEvalReset (.ref k) m w m

/-- Persistent-memory `∅`-default semantics of `BackrefRegex α` (Perl/Python/Java style,
`main.tex:871`): capture memory is threaded across consecutive Kleene star iterations. -/
inductive BackrefEvalPersist {α : Type u} :
    BackrefRegex α → (ℕ → Option (List α)) → List α → (ℕ → Option (List α)) → Prop where
  | epsilon (m) : BackrefEvalPersist .epsilon m [] m
  | char (a m) : BackrefEvalPersist (.char a) m [a] m
  | concat {r s m₁ m₂ m₃ u v} :
      BackrefEvalPersist r m₁ u m₂ → BackrefEvalPersist s m₂ v m₃ →
      BackrefEvalPersist (.concat r s) m₁ (u ++ v) m₃
  | alt_left {r s m₁ m₂ w} :
      BackrefEvalPersist r m₁ w m₂ → BackrefEvalPersist (.alt r s) m₁ w m₂
  | alt_right {r s m₁ m₂ w} :
      BackrefEvalPersist s m₁ w m₂ → BackrefEvalPersist (.alt r s) m₁ w m₂
  | star_zero {r m} : BackrefEvalPersist (.star r) m [] m
  | star_cons {r m₁ m₂ m₃ u v} :
      BackrefEvalPersist r m₁ u m₂ → BackrefEvalPersist (.star r) m₂ v m₃ →
      BackrefEvalPersist (.star r) m₁ (u ++ v) m₃
  | group {k r m₁ m₂ w} :
      BackrefEvalPersist r m₁ w m₂ →
      BackrefEvalPersist (.group k r) m₁ w (Function.update m₂ k (some w))
  | ref {k m w} : m k = some w → BackrefEvalPersist (.ref k) m w m

/-- Language of a backreference regex under iteration-reset `∅`-default semantics. -/
def BackrefRegex.langReset {α : Type u} (e : BackrefRegex α) : Language α :=
  { w | ∃ m, BackrefEvalReset e (fun _ => none) w m }

/-- Membership characterization for `BackrefRegex.langReset`. -/
theorem BackrefRegex.mem_langReset_iff {α : Type u} (e : BackrefRegex α) (w : List α) :
    w ∈ e.langReset ↔ ∃ m, BackrefEvalReset e (fun _ => none) w m := Iff.rfl

/-- Language of a backreference regex under persistent-memory `∅`-default semantics. -/
def BackrefRegex.langPersist {α : Type u} (e : BackrefRegex α) : Language α :=
  { w | ∃ m, BackrefEvalPersist e (fun _ => none) w m }

/-- Membership characterization for `BackrefRegex.langPersist`. -/
theorem BackrefRegex.mem_langPersist_iff {α : Type u} (e : BackrefRegex α) (w : List α) :
    w ∈ e.langPersist ↔ ∃ m, BackrefEvalPersist e (fun _ => none) w m := Iff.rfl

/-- Evaluating `e` under `BackrefEvalReset` never modifies groups outside `e.groups`. -/
theorem BackrefEvalReset.env_eq_of_not_mem_groups {α : Type u} {e : BackrefRegex α}
    {m₁ m₂ : ℕ → Option (List α)} {w : List α} (h : BackrefEvalReset e m₁ w m₂)
    {k : ℕ} (hk : k ∉ e.groups) : m₂ k = m₁ k := by
  induction h with
  | epsilon | char | star_zero | ref => rfl
  | concat _ _ ih₁ ih₂ =>
    simp only [BackrefRegex.groups, List.mem_append, not_or] at hk
    exact (ih₂ hk.2).trans (ih₁ hk.1)
  | alt_left _ ih =>
    simp only [BackrefRegex.groups, List.mem_append, not_or] at hk
    exact ih hk.1
  | alt_right _ ih =>
    simp only [BackrefRegex.groups, List.mem_append, not_or] at hk
    exact ih hk.2
  | star_succ _ _ _ ih_last =>
    simp only [BackrefRegex.groups] at hk
    simp only [ih_last hk, resetEnv, hk, ↓reduceIte]
  | group _ ih =>
    simp only [BackrefRegex.groups, List.mem_cons, not_or] at hk
    rw [Function.update_of_ne hk.1, ih hk.2]

/-- Evaluating `e` under `BackrefEvalPersist` never modifies groups outside `e.groups`. -/
theorem BackrefEvalPersist.env_eq_of_not_mem_groups {α : Type u} {e : BackrefRegex α}
    {m₁ m₂ : ℕ → Option (List α)} {w : List α} (h : BackrefEvalPersist e m₁ w m₂)
    {k : ℕ} (hk : k ∉ e.groups) : m₂ k = m₁ k := by
  induction h with
  | epsilon | char | star_zero | ref => rfl
  | concat _ _ ih₁ ih₂ =>
    simp only [BackrefRegex.groups, List.mem_append, not_or] at hk
    exact (ih₂ hk.2).trans (ih₁ hk.1)
  | alt_left _ ih =>
    simp only [BackrefRegex.groups, List.mem_append, not_or] at hk
    exact ih hk.1
  | alt_right _ ih =>
    simp only [BackrefRegex.groups, List.mem_append, not_or] at hk
    exact ih hk.2
  | star_cons _ _ ih₁ ih₂ =>
    simp only [BackrefRegex.groups] at hk
    exact (ih₂ hk).trans (ih₁ hk)
  | group _ ih =>
    simp only [BackrefRegex.groups, List.mem_cons, not_or] at hk
    rw [Function.update_of_ne hk.1, ih hk.2]

private theorem backrefEval_iff_of_groups_nil {α : Type u} {e : BackrefRegex α}
    (hg : e.groups = []) {m₁ m₂ : ℕ → Option (List α)} {w : List α} :
    BackrefEvalReset e m₁ w m₂ ↔ BackrefEvalPersist e m₁ w m₂ := by
  induction e generalizing m₁ m₂ w with
  | empty => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | epsilon =>
    exact ⟨(fun h => by cases h; exact .epsilon _), (fun h => by cases h; exact .epsilon _)⟩
  | char a =>
    exact ⟨(fun h => by cases h; exact .char _ _), (fun h => by cases h; exact .char _ _)⟩
  | ref k =>
    exact ⟨(fun h => by cases h with | ref hk => exact .ref hk),
      (fun h => by cases h with | ref hk => exact .ref hk)⟩
  | group k r => simp [BackrefRegex.groups] at hg
  | concat r s ihr ihs =>
    simp only [BackrefRegex.groups, List.append_eq_nil_iff] at hg
    constructor
    · intro h; cases h with
      | concat h₁ h₂ => exact .concat ((ihr hg.1).mp h₁) ((ihs hg.2).mp h₂)
    · intro h; cases h with
      | concat h₁ h₂ => exact .concat ((ihr hg.1).mpr h₁) ((ihs hg.2).mpr h₂)
  | alt r s ihr ihs =>
    simp only [BackrefRegex.groups, List.append_eq_nil_iff] at hg
    constructor
    · intro h; cases h with
      | alt_left h₁ => exact .alt_left ((ihr hg.1).mp h₁)
      | alt_right h₂ => exact .alt_right ((ihs hg.2).mp h₂)
    · intro h; cases h with
      | alt_left h₁ => exact .alt_left ((ihr hg.1).mpr h₁)
      | alt_right h₂ => exact .alt_right ((ihs hg.2).mpr h₂)
  | star r ihr =>
    simp only [BackrefRegex.groups] at hg
    have hreset : ∀ m : ℕ → Option (List α), resetEnv r.groups m = m := fun m => by
      funext k; simp [resetEnv, hg]
    constructor
    · intro h
      cases h with
      | star_zero => exact .star_zero
      | star_succ hus hlast =>
        rename_i n us ms w_last
        rw [hreset] at hus hlast
        have hml : m₂ = m₁ := funext fun k => hlast.env_eq_of_not_mem_groups (by simp [hg])
        rw [hml] at hlast ⊢
        have hpre : ∀ (k : ℕ) (f : Fin k → List α) (g : Fin k → (ℕ → Option (List α))),
            (∀ i : Fin k, BackrefEvalReset r m₁ (f i) (g i)) →
            BackrefEvalPersist (.star r) m₁ ((List.ofFn f).flatten ++ w_last) m₁ := by
          intro k
          induction k with
          | zero =>
            intro _ _ _
            simpa using BackrefEvalPersist.star_cons ((ihr hg).mp hlast) .star_zero
          | succ k ihk =>
            intro f g hfg
            have h0 := hfg 0
            have hm0 : g 0 = m₁ := funext fun j => h0.env_eq_of_not_mem_groups (by simp [hg])
            rw [hm0] at h0
            have hrest := ihk (fun i => f i.succ) (fun i => g i.succ) (fun i => hfg i.succ)
            simpa [List.ofFn_succ, List.flatten_cons, List.append_assoc] using
              BackrefEvalPersist.star_cons ((ihr hg).mp h0) hrest
        exact hpre n us ms hus
    · intro h
      have hlist : ∀ (m m' : ℕ → Option (List α)) (v : List α),
          BackrefEvalPersist (.star r) m v m' →
          m' = m ∧ ∃ us : List (List α), v = us.flatten ∧
            ∀ u ∈ us, BackrefEvalReset r m u m := by
        intro m m' v hv
        generalize hs_eq : BackrefRegex.star r = s at hv
        induction hv with
        | epsilon | char | concat | alt_left | alt_right | group | ref => cases hs_eq
        | star_zero => exact ⟨rfl, [], rfl, fun _ h => by cases h⟩
        | @star_cons _ m₁' m₂' m₃' u' v' h₁ _ _ ih₂ =>
          cases hs_eq
          have hm₂ : m₂' = m₁' := funext fun k => h₁.env_eq_of_not_mem_groups (by simp [hg])
          subst hm₂
          obtain ⟨hm₃, us, hflat, hus⟩ := ih₂ rfl
          refine ⟨hm₃, u' :: us, by simp [hflat], fun u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | hmem
          · exact (ihr hg).mpr h₁
          · exact hus u hmem
      obtain ⟨hm₂, us, rfl, hus⟩ := hlist m₁ m₂ w h
      rw [hm₂]
      cases us using List.reverseRecOn with
      | nil => simpa using BackrefEvalReset.star_zero
      | append_singleton us u_last =>
        simp only [List.flatten_append, List.flatten_singleton]
        have hof : List.ofFn (fun i : Fin us.length => us[i.val]) = us := by
          refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
        rw [← hof]
        refine BackrefEvalReset.star_succ (ms := fun _ => m₁) (fun i => ?_) ?_
        · rw [hreset]; exact hus _ (List.mem_append_left _ (List.getElem_mem i.isLt))
        · rw [hreset]; exact hus u_last (List.mem_append_right _ List.mem_cons_self)

/-- When `e` has no capturing group inside any Kleene star, iteration-reset and persistent-memory
semantics coincide. -/
theorem BackrefRegex.langReset_eq_langPersist_of_noGroupInStar {α : Type u} {e : BackrefRegex α}
    (h : e.NoGroupInStar) : e.langReset = e.langPersist := by
  have heq : ∀ (e : BackrefRegex α), e.NoGroupInStar →
      ∀ m₁ w m₂, BackrefEvalReset e m₁ w m₂ ↔ BackrefEvalPersist e m₁ w m₂ := by
    intro e he
    induction e with
    | empty => intro _ _ _; exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    | epsilon =>
      intro _ _ _
      exact ⟨(fun h => by cases h; exact .epsilon _), (fun h => by cases h; exact .epsilon _)⟩
    | char a =>
      intro _ _ _
      exact ⟨(fun h => by cases h; exact .char _ _), (fun h => by cases h; exact .char _ _)⟩
    | ref k =>
      intro _ _ _
      exact ⟨(fun h => by cases h with | ref hk => exact .ref hk),
        (fun h => by cases h with | ref hk => exact .ref hk)⟩
    | group k r ihr =>
      intro m₁ w m₂
      constructor
      · intro h; cases h with | group hr => exact .group ((ihr he _ _ _).mp hr)
      · intro h; cases h with | group hr => exact .group ((ihr he _ _ _).mpr hr)
    | concat r s ihr ihs =>
      intro m₁ w m₂
      constructor
      · intro h; cases h with
        | concat h₁ h₂ => exact .concat ((ihr he.1 _ _ _).mp h₁) ((ihs he.2 _ _ _).mp h₂)
      · intro h; cases h with
        | concat h₁ h₂ => exact .concat ((ihr he.1 _ _ _).mpr h₁) ((ihs he.2 _ _ _).mpr h₂)
    | alt r s ihr ihs =>
      intro m₁ w m₂
      constructor
      · intro h; cases h with
        | alt_left h₁ => exact .alt_left ((ihr he.1 _ _ _).mp h₁)
        | alt_right h₂ => exact .alt_right ((ihs he.2 _ _ _).mp h₂)
      · intro h; cases h with
        | alt_left h₁ => exact .alt_left ((ihr he.1 _ _ _).mpr h₁)
        | alt_right h₂ => exact .alt_right ((ihs he.2 _ _ _).mpr h₂)
    | star r =>
      intro m₁ w m₂
      exact backrefEval_iff_of_groups_nil (e := .star r) he
  ext w
  rw [BackrefRegex.mem_langReset_iff, BackrefRegex.mem_langPersist_iff]
  exact exists_congr fun m => heq e h _ w m

end BackrefSyntax

/-! ### Spine-Path Tree Concretizations -/

section SpinePath

variable {α : Type u} {L : Type v}

/-- Congruence of `evalFull` on `.concat`. -/
theorem evalFull_concat_congr {I₁ I₂ : Type*}
    (C₁ : Concretization I₁ L) (hfull₁ : C₁.IsFull)
    (C₂ : Concretization I₂ L) (hfull₂ : C₂.IsFull)
    (r t : FullSRegex α L) (i₁ : I₁) (i₂ : I₂)
    (hr : C₁.evalFull hfull₁ r i₁ = C₂.evalFull hfull₂ r i₂)
    (ht : C₁.evalFull hfull₁ t i₁ = C₂.evalFull hfull₂ t i₂) :
    C₁.evalFull hfull₁ (.concat r t) i₁ = C₂.evalFull hfull₂ (.concat r t) i₂ := by
  refine Option.ext fun w => ?_
  rw [Concretization.evalFull_concat_eq_some, Concretization.evalFull_concat_eq_some, hr, ht]

/-- Congruence of `evalFull` on `.star`. -/
theorem evalFull_star_congr {I₁ I₂ : Type*}
    (C₁ : Concretization I₁ L) (hfull₁ : C₁.IsFull)
    (C₂ : Concretization I₂ L) (hfull₂ : C₂.IsFull)
    (l : L) (r : FullSRegex α L) (i₁ : I₁) (i₂ : I₂)
    (hmap : (C₁.star l i₁).mapM (C₁.evalFull hfull₁ r) =
      (C₂.star l i₂).mapM (C₂.evalFull hfull₂ r)) :
    C₁.evalFull hfull₁ (.star l r) i₁ = C₂.evalFull hfull₂ (.star l r) i₂ := by
  refine Option.ext fun w => ?_
  rw [Concretization.evalFull_star_eq_some, Concretization.evalFull_star_eq_some, hmap]

/-- Label-bound invariant tracking net star depth `d` relative to a base path `p₀`: any
subexpression evaluated strictly above `p₀` (reached via `.up` at depth `0`) has all labels in
`f '' [1, bound)`. -/
@[expose] def LabelsAboveLt (f : ℕ ↪ L) (bound : ℕ) : ℕ → FullSRegex α L → Prop
  | _, .empty | _, .epsilon | _, .char _ => True
  | d, .concat r s => LabelsAboveLt f bound d r ∧ LabelsAboveLt f bound d s
  | d, .alt _ r s => LabelsAboveLt f bound d r ∧ LabelsAboveLt f bound d s
  | d, .star _ r => LabelsAboveLt f bound (d + 1) r
  | 0, .up r => ∀ l' ∈ r.labelsList, ∃ l, f l = l' ∧ 1 ≤ l ∧ l < bound
  | d + 1, .up r => LabelsAboveLt f bound d r

/-- Validity of a spine-path `(k, p)` under a degree map `deg`: `k` counts steps up along the
infinite spine (label `0`), while `p` records star transitions `(l, i)` with `1 ≤ l` and
`i < deg k tail l`. -/
@[expose] def ValidSpinePath (deg : ℕ → List (ℕ × ℕ) → ℕ → ℕ) (k : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (l, i) :: p => 1 ≤ l ∧ i < deg k p l ∧ ValidSpinePath deg k p

/-- World carrier for `spineConcr`. -/
abbrev SpinePathWorld (deg : ℕ → List (ℕ × ℕ) → ℕ → ℕ) : Type :=
  { x : ℕ × List (ℕ × ℕ) // ValidSpinePath deg x.1 x.2 }

/-- Full, injective tree concretization over `SpinePathWorld deg` with spine edges on `f 0` and
branching star edges on `f l` (`l ≥ 1`). -/
noncomputable def spineConcr (f : ℕ ↪ L)
    (alt : ℕ → List (ℕ × ℕ) → Choice) (deg : ℕ → List (ℕ × ℕ) → ℕ → ℕ) :
    Concretization (SpinePathWorld deg) L where
  init := ⟨(0, []), trivial⟩
  alt l' w := by
    classical exact if h : ∃ l, f l = l' then alt h.choose w.1.2 else .left
  star l' w := by
    classical
    exact if h : ∃ l, f l = l' then
      if hl : h.choose = 0 then
        match w.1 with
        | (k + 1, []) => [⟨(k, []), trivial⟩]
        | _ => []
      else
        (List.finRange (deg w.1.1 w.1.2 h.choose)).map fun i =>
          ⟨(w.1.1, (h.choose, i.val) :: w.1.2), Nat.one_le_iff_ne_zero.mpr hl, i.isLt, w.2⟩
    else []

/-- Initial world of `spineConcr` is `(0, [])`. -/
theorem spineConcr_init (f : ℕ ↪ L) (alt : ℕ → List (ℕ × ℕ) → Choice)
    (deg : ℕ → List (ℕ × ℕ) → ℕ → ℕ) :
    (spineConcr f alt deg).init = ⟨(0, []), trivial⟩ := by rfl

/-- Evaluation of `spineConcr.alt` on labels in the range of `f`. -/
theorem spineConcr_alt_apply (f : ℕ ↪ L) (alt : ℕ → List (ℕ × ℕ) → Choice)
    (deg : ℕ → List (ℕ × ℕ) → ℕ → ℕ) (l : ℕ) (w : SpinePathWorld deg) :
    (spineConcr f alt deg).alt (f l) w = alt l w.1.2 := by
  classical
  have hex : ∃ n, f n = f l := ⟨l, rfl⟩
  simp only [spineConcr, hex, ↓reduceDIte]
  rw [f.injective hex.choose_spec]

private theorem spineConcr_star_zero (f : ℕ ↪ L) (alt : ℕ → List (ℕ × ℕ) → Choice)
    (deg : ℕ → List (ℕ × ℕ) → ℕ → ℕ) (k : ℕ) :
    (spineConcr f alt deg).star (f 0) ⟨(k + 1, []), trivial⟩ = [⟨(k, []), trivial⟩] := by
  classical
  have hex : ∃ n, f n = f 0 := ⟨0, rfl⟩
  have hch : hex.choose = 0 := f.injective hex.choose_spec
  simp only [spineConcr, hex, ↓reduceDIte, hch]

/-- Evaluation of `spineConcr.star` on positive labels `f l` (`1 ≤ l`). -/
theorem spineConcr_star_pos (f : ℕ ↪ L) (alt : ℕ → List (ℕ × ℕ) → Choice)
    (deg : ℕ → List (ℕ × ℕ) → ℕ → ℕ) {l : ℕ} (hl : 1 ≤ l) (w : SpinePathWorld deg) :
    (spineConcr f alt deg).star (f l) w =
      (List.finRange (deg w.1.1 w.1.2 l)).map fun i =>
        ⟨(w.1.1, (l, i.val) :: w.1.2), hl, i.isLt, w.2⟩ := by
  classical
  have hex : ∃ n, f n = f l := ⟨l, rfl⟩
  have hch : hex.choose = l := f.injective hex.choose_spec
  have hne : hex.choose ≠ 0 := by omega
  simp only [spineConcr, hex, ↓reduceDIte, hne]
  refine List.ext_getElem (by simp only [List.length_map, List.length_finRange, hch])
    fun idx h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, Subtype.mk.injEq,
    Prod.mk.injEq, List.cons.injEq, true_and, and_true]
  exact hch

/-- `spineConcr` is always full. -/
theorem spineConcr_isFull (f : ℕ ↪ L) (alt : ℕ → List (ℕ × ℕ) → Choice)
    (deg : ℕ → List (ℕ × ℕ) → ℕ → ℕ) :
    (spineConcr f alt deg).IsFull := by
  rw [Concretization.isFull_iff]
  rintro ⟨⟨k, p⟩, hp⟩
  cases p with
  | nil =>
    refine ⟨⟨(k + 1, []), trivial⟩, ?_⟩
    rw [Concretization.edge_iff]
    exact ⟨f 0, by rw [spineConcr_star_zero]; exact List.mem_cons_self⟩
  | cons hd tl =>
    rcases hd with ⟨l, i⟩
    rcases hp with ⟨hl, hi, htl⟩
    refine ⟨⟨(k, tl), htl⟩, ?_⟩
    rw [Concretization.edge_iff]
    refine ⟨f l, ?_⟩
    rw [spineConcr_star_pos f alt deg hl]
    exact List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩

/-- `spineConcr` is always injective. -/
theorem spineConcr_isInjective (f : ℕ ↪ L) (alt : ℕ → List (ℕ × ℕ) → Choice)
    (deg : ℕ → List (ℕ × ℕ) → ℕ → ℕ) :
    (spineConcr f alt deg).IsInjective := by
  classical
  have hpred : ∀ (u w : SpinePathWorld deg), (spineConcr f alt deg).Edge u w →
      match w.1 with
      | (k, []) => u.1 = (k + 1, [])
      | (k, (_, _) :: tl) => u.1 = (k, tl) := by
    rintro u ⟨⟨k, p⟩, hp⟩ hedge
    rw [Concretization.edge_iff] at hedge
    rcases hedge with ⟨l', hmem⟩
    simp only [spineConcr] at hmem
    split_ifs at hmem with hex h0
    · cases hu : u.1 with
      | mk ku pu =>
        rw [hu] at hmem
        cases ku with
        | zero => simp at hmem
        | succ ku' =>
          cases pu with
          | nil =>
            simp only [List.mem_singleton] at hmem
            cases hmem
            rfl
          | cons => simp at hmem
    · rcases List.mem_map.mp hmem with ⟨i, _, hi⟩
      cases hi
      rfl
    · cases hmem
  rw [Concretization.isInjective_iff]
  intro u₁ u₂ w h₁ h₂
  have p₁ := hpred u₁ w h₁
  have p₂ := hpred u₂ w h₂
  cases hw : w.1 with
  | mk k p =>
    rw [hw] at p₁ p₂
    cases p with
    | nil => exact Subtype.ext (p₁.trans p₂.symm)
    | cons hd tl => exact Subtype.ext (p₁.trans p₂.symm)

/-- Parent of a spine root `(k, [])` in `spineConcr` is `(k + 1, [])`. -/
theorem spineConcr_parent_nil (f : ℕ ↪ L) (alt : ℕ → List (ℕ × ℕ) → Choice)
    (deg : ℕ → List (ℕ × ℕ) → ℕ → ℕ) (k : ℕ) :
    (spineConcr f alt deg).parent (spineConcr_isFull f alt deg) ⟨(k, []), trivial⟩ =
      ⟨(k + 1, []), trivial⟩ := by
  refine (spineConcr f alt deg).parent_eq_of_edge (spineConcr_isFull f alt deg)
    (spineConcr_isInjective f alt deg) ?_
  rw [Concretization.edge_iff]
  exact ⟨f 0, by rw [spineConcr_star_zero]; exact List.mem_cons_self⟩

/-- Parent of a child world `(k, (l, i) :: p)` in `spineConcr` is `(k, p)`. -/
theorem spineConcr_parent_cons (f : ℕ ↪ L) (alt : ℕ → List (ℕ × ℕ) → Choice)
    (deg : ℕ → List (ℕ × ℕ) → ℕ → ℕ) {k l i : ℕ} {p : List (ℕ × ℕ)}
    (hl : 1 ≤ l) (hi : i < deg k p l) (hp : ValidSpinePath deg k p) :
    (spineConcr f alt deg).parent (spineConcr_isFull f alt deg)
      ⟨(k, (l, i) :: p), hl, hi, hp⟩ = ⟨(k, p), hp⟩ := by
  refine (spineConcr f alt deg).parent_eq_of_edge (spineConcr_isFull f alt deg)
    (spineConcr_isInjective f alt deg) ?_
  rw [Concretization.edge_iff]
  refine ⟨f l, ?_⟩
  rw [spineConcr_star_pos f alt deg hl]
  exact List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩

/-- Validity of a spine-path transfers across degree maps agreeing on the path's prefixes. -/
theorem validSpinePath_congr {deg₁ deg₂ : ℕ → List (ℕ × ℕ) → ℕ → ℕ} {k : ℕ}
    {p : List (ℕ × ℕ)} (h : ValidSpinePath deg₁ k p)
    (hag : ∀ q l, (∀ a ∈ q, a ∈ p) → (l ∈ p.map Prod.fst) → deg₁ k q l = deg₂ k q l) :
    ValidSpinePath deg₂ k p := by
  induction p with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨l, i⟩
    rcases h with ⟨hl1, hi, htl⟩
    refine ⟨hl1, ?_, ih htl fun q l' hq hl' => hag q l'
      (fun a ha => List.mem_cons_of_mem _ (hq a ha)) (by simp [hl'])⟩
    rw [← hag tl l (fun a ha => List.mem_cons_of_mem _ ha) (by simp)]
    exact hi

/-- Global label-agreement congruence for `spineConcr`. -/
theorem spineConcr_evalFull_congr_global (f : ℕ ↪ L)
    {alt₁ alt₂ : ℕ → List (ℕ × ℕ) → Choice} {deg₁ deg₂ : ℕ → List (ℕ × ℕ) → ℕ → ℕ}
    {P : ℕ → Prop}
    (hagree : ∀ l, P l → (∀ q, alt₁ l q = alt₂ l q) ∧ (∀ k q, deg₁ k q l = deg₂ k q l))
    (s : FullSRegex α L) (hs : ∀ l' ∈ s.labelsList, ∃ l, f l = l' ∧ 1 ≤ l ∧ P l) :
    ∀ (k : ℕ) (p : List (ℕ × ℕ)) (hx₁ : ValidSpinePath deg₁ k p) (hx₂ : ValidSpinePath deg₂ k p),
      (spineConcr f alt₁ deg₁).evalFull (spineConcr_isFull f alt₁ deg₁) s ⟨(k, p), hx₁⟩ =
      (spineConcr f alt₂ deg₂).evalFull (spineConcr_isFull f alt₂ deg₂) s ⟨(k, p), hx₂⟩ := by
  induction s with
  | empty => intro _ _ _ _; simp
  | epsilon => intro _ _ _ _; simp
  | char a => intro _ _ _ _; simp
  | concat r t ihr iht =>
    intro k p hx₁ hx₂
    exact evalFull_concat_congr _ _ _ _ r t _ _
      (ihr (fun l' h => hs l' (by simp [h])) k p hx₁ hx₂)
      (iht (fun l' h => hs l' (by simp [h])) k p hx₁ hx₂)
  | alt l' r t ihr iht =>
    intro k p hx₁ hx₂
    obtain ⟨l, rfl, _, hPl⟩ := hs l' (by simp)
    have ha : (spineConcr f alt₁ deg₁).alt (f l) ⟨(k, p), hx₁⟩ =
        (spineConcr f alt₂ deg₂).alt (f l) ⟨(k, p), hx₂⟩ := by
      rw [spineConcr_alt_apply, spineConcr_alt_apply, (hagree l hPl).1]
    rw [Concretization.evalFull_alt_eq, Concretization.evalFull_alt_eq, ha,
      ihr (fun y h => hs y (by simp [h])) k p hx₁ hx₂,
      iht (fun y h => hs y (by simp [h])) k p hx₁ hx₂]
  | star l' r ihr =>
    intro k p hx₁ hx₂
    obtain ⟨l, rfl, hl1, hPl⟩ := hs l' (by simp)
    have hdeg : deg₁ k p l = deg₂ k p l := (hagree l hPl).2 k p
    have hr := ihr (fun y h => hs y (by simp [h]))
    refine evalFull_star_congr _ _ _ _ (f l) r _ _ ?_
    rw [spineConcr_star_pos f alt₁ deg₁ hl1, spineConcr_star_pos f alt₂ deg₂ hl1]
    refine Option.ext fun ws => ?_
    rw [Concretization.list_mapM_option_eq_some, Concretization.list_mapM_option_eq_some]
    constructor
    · rintro ⟨hlen, hget⟩
      refine ⟨by simpa [hdeg] using hlen, fun idx hidx => ?_⟩
      simp only [List.length_map, List.length_finRange] at hidx
      have hidx₁ : idx < deg₁ k p l := hdeg ▸ hidx
      have hg := hget idx (by simpa using hidx₁)
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk] at hg ⊢
      exact (hr k ((l, idx) :: p) ⟨hl1, hidx₁, hx₁⟩ ⟨hl1, hidx, hx₂⟩).symm.trans hg
    · rintro ⟨hlen, hget⟩
      refine ⟨by simpa [hdeg] using hlen, fun idx hidx => ?_⟩
      simp only [List.length_map, List.length_finRange] at hidx
      have hidx₂ : idx < deg₂ k p l := hdeg ▸ hidx
      have hg := hget idx (by simpa using hidx₂)
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk] at hg ⊢
      exact (hr k ((l, idx) :: p) ⟨hl1, hidx, hx₁⟩ ⟨hl1, hidx₂, hx₂⟩).trans hg
  | up r ihr =>
    intro k p hx₁ hx₂
    have hr := ihr (fun y h => hs y (by simpa using h))
    cases p with
    | nil =>
      rw [Concretization.evalFull_up, Concretization.evalFull_up,
        spineConcr_parent_nil, spineConcr_parent_nil]
      exact hr (k + 1) [] trivial trivial
    | cons hd tl =>
      rcases hd with ⟨l, i⟩
      rcases hx₁ with ⟨hl1, hi1, htl1⟩
      rcases hx₂ with ⟨_, hi2, htl2⟩
      rw [Concretization.evalFull_up, Concretization.evalFull_up,
        spineConcr_parent_cons f alt₁ deg₁ hl1 hi1 htl1,
        spineConcr_parent_cons f alt₂ deg₂ hl1 hi2 htl2]
      exact hr k tl htl1 htl2

/-- Subtree label-agreement congruence for `spineConcr`. -/
theorem spineConcr_evalFull_congr_below (f : ℕ ↪ L) {bound : ℕ}
    {alt₁ alt₂ : ℕ → List (ℕ × ℕ) → Choice} {deg₁ deg₂ : ℕ → List (ℕ × ℕ) → ℕ → ℕ}
    (p₀ : List (ℕ × ℕ))
    (hglob : ∀ l, l < bound → (∀ q, alt₁ l q = alt₂ l q) ∧ (∀ k q, deg₁ k q l = deg₂ k q l))
    (hloc : ∀ l, bound ≤ l → ∀ q, p₀ <:+ q → alt₁ l q = alt₂ l q ∧ deg₁ 0 q l = deg₂ 0 q l)
    (s : FullSRegex α L) (hs : ∀ l' ∈ s.labelsList, ∃ l, f l = l' ∧ 1 ≤ l) :
    ∀ (d : ℕ), LabelsAboveLt f bound d s →
      ∀ (pref : List (ℕ × ℕ)), d ≤ pref.length →
        ∀ (h₁ : ValidSpinePath deg₁ 0 (pref ++ p₀)) (h₂ : ValidSpinePath deg₂ 0 (pref ++ p₀)),
          (spineConcr f alt₁ deg₁).evalFull (spineConcr_isFull f alt₁ deg₁) s
            ⟨(0, pref ++ p₀), h₁⟩ =
          (spineConcr f alt₂ deg₂).evalFull (spineConcr_isFull f alt₂ deg₂) s
            ⟨(0, pref ++ p₀), h₂⟩ := by
  induction s with
  | empty => intro _ _ _ _ _ _; simp
  | epsilon => intro _ _ _ _ _ _; simp
  | char a => intro _ _ _ _ _ _; simp
  | concat r t ihr iht =>
    intro d hd pref hlen h₁ h₂
    exact evalFull_concat_congr _ _ _ _ r t _ _
      (ihr (fun y h => hs y (by simp [h])) d hd.1 pref hlen h₁ h₂)
      (iht (fun y h => hs y (by simp [h])) d hd.2 pref hlen h₁ h₂)
  | alt l' r t ihr iht =>
    intro d hd pref hlen h₁ h₂
    obtain ⟨l, rfl, _⟩ := hs l' (by simp)
    have ha : (spineConcr f alt₁ deg₁).alt (f l) ⟨(0, pref ++ p₀), h₁⟩ =
        (spineConcr f alt₂ deg₂).alt (f l) ⟨(0, pref ++ p₀), h₂⟩ := by
      rw [spineConcr_alt_apply, spineConcr_alt_apply]
      by_cases hlt : l < bound
      · exact (hglob l hlt).1 _
      · exact (hloc l (by omega) _ (List.suffix_append _ _)).1
    rw [Concretization.evalFull_alt_eq, Concretization.evalFull_alt_eq, ha,
      ihr (fun y h => hs y (by simp [h])) d hd.1 pref hlen h₁ h₂,
      iht (fun y h => hs y (by simp [h])) d hd.2 pref hlen h₁ h₂]
  | star l' r ihr =>
    intro d hd pref hlen h₁ h₂
    obtain ⟨l, rfl, hl1⟩ := hs l' (by simp)
    have hdeg : deg₁ 0 (pref ++ p₀) l = deg₂ 0 (pref ++ p₀) l := by
      by_cases hlt : l < bound
      · exact (hglob l hlt).2 0 _
      · exact (hloc l (by omega) _ (List.suffix_append _ _)).2
    have hr := ihr (fun y h => hs y (by simp [h])) (d + 1) hd
    refine evalFull_star_congr _ _ _ _ (f l) r _ _ ?_
    rw [spineConcr_star_pos f alt₁ deg₁ hl1, spineConcr_star_pos f alt₂ deg₂ hl1]
    refine Option.ext fun ws => ?_
    rw [Concretization.list_mapM_option_eq_some, Concretization.list_mapM_option_eq_some]
    constructor
    · rintro ⟨hlen_m, hget⟩
      refine ⟨by simpa [hdeg] using hlen_m, fun idx hidx => ?_⟩
      simp only [List.length_map, List.length_finRange] at hidx
      have hidx₁ : idx < deg₁ 0 (pref ++ p₀) l := hdeg ▸ hidx
      have hg := hget idx (by simpa using hidx₁)
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk] at hg ⊢
      exact (hr ((l, idx) :: pref) (by simp; omega) ⟨hl1, hidx₁, h₁⟩ ⟨hl1, hidx, h₂⟩).symm.trans hg
    · rintro ⟨hlen_m, hget⟩
      refine ⟨by simpa [hdeg] using hlen_m, fun idx hidx => ?_⟩
      simp only [List.length_map, List.length_finRange] at hidx
      have hidx₂ : idx < deg₂ 0 (pref ++ p₀) l := hdeg ▸ hidx
      have hg := hget idx (by simpa using hidx₂)
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk] at hg ⊢
      exact (hr ((l, idx) :: pref) (by simp; omega) ⟨hl1, hidx, h₁⟩ ⟨hl1, hidx₂, h₂⟩).trans hg
  | up r ihr =>
    intro d hd pref hlen h₁ h₂
    cases d with
    | zero =>
      generalize hq : pref ++ p₀ = q at h₁ h₂ ⊢
      cases q with
      | nil =>
        rw [Concretization.evalFull_up, Concretization.evalFull_up,
          spineConcr_parent_nil, spineConcr_parent_nil]
        exact spineConcr_evalFull_congr_global f hglob r hd 1 [] trivial trivial
      | cons hd' tl' =>
        rcases hd' with ⟨l, i⟩
        rcases h₁ with ⟨hl1, hi1, htl1⟩
        rcases h₂ with ⟨_, hi2, htl2⟩
        rw [Concretization.evalFull_up, Concretization.evalFull_up,
          spineConcr_parent_cons f alt₁ deg₁ hl1 hi1 htl1,
          spineConcr_parent_cons f alt₂ deg₂ hl1 hi2 htl2]
        exact spineConcr_evalFull_congr_global f hglob r hd 0 tl' htl1 htl2
    | succ d' =>
      cases pref with
      | nil => simp at hlen
      | cons hd' pref' =>
        rcases hd' with ⟨l, i⟩
        simp only [List.cons_append] at h₁ h₂ ⊢
        rcases h₁ with ⟨hl1, hi1, htl1⟩
        rcases h₂ with ⟨_, hi2, htl2⟩
        rw [Concretization.evalFull_up, Concretization.evalFull_up,
          spineConcr_parent_cons f alt₁ deg₁ hl1 hi1 htl1,
          spineConcr_parent_cons f alt₂ deg₂ hl1 hi2 htl2]
        exact ihr (fun y h => hs y (by simpa using h))
          d' hd pref' (by simpa using hlen) htl1 htl2

end SpinePath

end Papers.arxiv_2608_18007

end
