module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kutrib, Andreas Malcher, Matthias
   Wendlandt, "On some Open Problems for Finite Automata with Translucent Input Letters",
   arXiv:2606.26683, https://arxiv.org/abs/2606.26683, DOI: https://doi.org/10.4204/EPTCS.446.5.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.LanguageHom
public import Mathlib.Computability.DFA
public import Mathlib.Computability.Language
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Basic

/-!
# Finite Automata with Translucent Input Letters: Core Definitions

This module defines returning and non-returning deterministic and nondeterministic finite automata
with translucent input letters (`DFAwtl`, `NFAwtl`, `nrDFAwtl`, `nrNFAwtl`), their configuration
step relations, sweep bounds, accepted languages, and language families, following Section 2
(`sec:prelim`) of Kutrib, Malcher, and Wendlandt (`arXiv:2606.26683`).

## Main definitions

* `Papers.arxiv_2606_26683.EndTransition`: transition outcome on the right endmarker `◁`.
* `Papers.arxiv_2606_26683.TranslucentNFA`: finite automaton with translucency mapping `τ`.
* `Papers.arxiv_2606_26683.TranslucentNFA.IsDeterministic`: determinism predicate.
* `Papers.arxiv_2606_26683.NRConfig`, `NRStep`, `nrLanguage`: non-returning semantics.
* `Papers.arxiv_2606_26683.NRReachReturns`, `nrLanguageBounded`, `MakesAtMostSweeps`:
  sweep-bounded non-returning computations.
* `Papers.arxiv_2606_26683.RetConfig`, `RetStep`, `retLanguage`: returning semantics.
* `IsNRNFAwtlLanguage`, `IsNRDFAwtlLanguage`, `IsNFAwtlLanguage`, `IsDFAwtlLanguage`:
  the four language families.
* `IsNonErasing`: non-erasing condition on `Language.Hom`.

## Main results

* Inclusions `REG ⊆ ℒ(DFAwtl) ⊆ ℒ(nrDFAwtl) ⊆ ℒ(nrNFAwtl)` and
  `ℒ(DFAwtl) ⊆ ℒ(NFAwtl) ⊆ ℒ(nrNFAwtl)`.
* Union closure of `ℒ(nrNFAwtl)` (`isNRNFAwtlLanguage_add`).
* Reindexing invariance of `nrLanguage` and `retLanguage`.
-/

namespace Papers.arxiv_2606_26683

public section

universe u v w

private theorem transGen_cases_head {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.TransGen r a b) :
    r a b ∨ ∃ c, r a c ∧ Relation.TransGen r c b := by
  induction h using Relation.TransGen.head_induction_on with
  | single hab => exact Or.inl hab
  | head hac hcb _ => exact Or.inr ⟨_, hac, hcb⟩

/-- Transition outcome of a finite automaton with translucent letters upon seeing the right
endmarker `◁`: either returning to a set of states `targets` (possibly empty, meaning undefined /
reject) or halting and accepting. -/
inductive EndTransition (Q : Type u) : Type u where
  /-- Return the input head to the left end of the remaining tape in a state from `targets`. -/
  | returnTo (targets : Set Q)
  /-- Halt and accept the input word. -/
  | accept

/-- A finite automaton with translucent input letters `M = ⟨Q, Σ, q₀, ◁, τ, δ⟩`, used with both
non-returning (`nrNFAwtl`/`nrDFAwtl`) and returning (`NFAwtl`/`DFAwtl`) semantics. -/
@[ext]
structure TranslucentNFA (Q : Type u) (α : Type v) where
  /-- Initial state `q₀ ∈ Q`. -/
  start : Q
  /-- Translucency mapping `τ : Q → 2^Σ`; symbols in `translucent q` are skipped in state `q`. -/
  translucent : Q → Set α
  /-- Letter transitions `δ(q, a) ⊆ Q` for visible symbols `a ∈ Σ \ τ(q)`. -/
  step : Q → α → Set Q
  /-- Endmarker transition `δ(q, ◁) ∈ 2^Q ∪ {accept}`. -/
  endStep : Q → EndTransition Q

namespace TranslucentNFA

variable {Q : Type u} {α : Type v}

/-- An automaton with translucent letters is deterministic (`nrDFAwtl` / `DFAwtl`) when
`|δ(q, a)| ≤ 1` for every state `q` and symbol `a ∈ Σ ∪ {◁}`. -/
def IsDeterministic (M : TranslucentNFA Q α) : Prop :=
  (∀ q a, (M.step q a).Subsingleton) ∧
    ∀ q, match M.endStep q with
      | .returnTo targets => targets.Subsingleton
      | .accept => True

/-- Characterization of `IsDeterministic`. -/
theorem isDeterministic_iff {M : TranslucentNFA Q α} :
    M.IsDeterministic ↔
      (∀ q a, (M.step q a).Subsingleton) ∧
      ∀ q, match M.endStep q with
        | .returnTo targets => targets.Subsingleton
        | .accept => True :=
  Iff.rfl

/-- Reindex the state space of a `TranslucentNFA` along an equivalence `e : Q ≃ Q'`. -/
def reindex {Q' : Type w} (e : Q ≃ Q') (M : TranslucentNFA Q α) : TranslucentNFA Q' α where
  start := e M.start
  translucent q' := M.translucent (e.symm q')
  step q' a := e '' M.step (e.symm q') a
  endStep q' := match M.endStep (e.symm q') with
    | .returnTo targets => .returnTo (e '' targets)
    | .accept => .accept

/-- Determinism is preserved under state reindexing. -/
theorem isDeterministic_reindex {Q' : Type w} (e : Q ≃ Q') {M : TranslucentNFA Q α}
    (hdet : M.IsDeterministic) : (M.reindex e).IsDeterministic := by
  refine ⟨fun q' a => (hdet.1 (e.symm q') a).image e, fun q' => ?_⟩
  dsimp [reindex]
  cases h : M.endStep (e.symm q') with
  | returnTo targets =>
    have hsub := hdet.2 (e.symm q')
    rw [h] at hsub
    exact hsub.image e
  | accept => trivial

end TranslucentNFA

/-! ### Non-returning semantics (`nrNFAwtl` / `nrDFAwtl`) -/

/-- A configuration of a non-returning finite automaton with translucent letters: either
`(u, q, v)` representing `(u q v ◁)` or the halting accepting configuration `accept`. -/
inductive NRConfig (Q : Type u) (α : Type v) : Type (max u v) where
  /-- Active configuration `(u q v ◁)` with `left = u`, `state = q`, and `right = v`. -/
  | running (left : List α) (state : Q) (right : List α)
  /-- Halting accepting configuration `accept`. -/
  | accept
  deriving DecidableEq

/-- One-step transition relation `⊢` of a non-returning automaton `M`:
1. `(u q x a y ◁) ⊢ (u x p y ◁)` if `x ∈ τ(q)*`, `a ∉ τ(q)`, and `p ∈ δ(q, a)`;
2. `(u q v ◁) ⊢ (p u v ◁)` if `v ∈ τ(q)*` and `p ∈ δ(q, ◁)`;
3. `(u q v ◁) ⊢ accept` if `v ∈ τ(q)*` and `δ(q, ◁) = accept`. -/
inductive NRStep {Q : Type u} {α : Type v} (M : TranslucentNFA Q α) :
    NRConfig Q α → NRConfig Q α → Prop where
  /-- Read the first visible symbol `a` after a translucent prefix `x ∈ τ(q)*`. -/
  | consume (u : List α) (q p : Q) (x : List α) (a : α) (y : List α)
      (hx : ∀ c ∈ x, c ∈ M.translucent q)
      (ha : a ∉ M.translucent q)
      (hp : p ∈ M.step q a) :
      NRStep M (.running u q (x ++ a :: y)) (.running (u ++ x) p y)
  /-- Skip translucent suffix `v ∈ τ(q)*` to the endmarker `◁` and return to state `p`. -/
  | returnEnd (u : List α) (q p : Q) (v : List α) (targets : Set Q)
      (hv : ∀ c ∈ v, c ∈ M.translucent q)
      (hend : M.endStep q = .returnTo targets)
      (hp : p ∈ targets) :
      NRStep M (.running u q v) (.running [] p (u ++ v))
  /-- Skip translucent suffix `v ∈ τ(q)*` to the endmarker `◁` and halt accepting. -/
  | acceptEnd (u : List α) (q : Q) (v : List α)
      (hv : ∀ c ∈ v, c ∈ M.translucent q)
      (hend : M.endStep q = .accept) :
      NRStep M (.running u q v) .accept

/-- Reflexive-transitive closure `⊢*` of `NRStep`. -/
abbrev NRSteps {Q : Type u} {α : Type v} (M : TranslucentNFA Q α) :
    NRConfig Q α → NRConfig Q α → Prop :=
  Relation.ReflTransGen (NRStep M)

/-- Transitive closure `⊢+` of `NRStep`. -/
abbrev NRStepsPlus {Q : Type u} {α : Type v} (M : TranslucentNFA Q α) :
    NRConfig Q α → NRConfig Q α → Prop :=
  Relation.TransGen (NRStep M)

namespace TranslucentNFA

variable {Q : Type u} {α : Type v}

/-- The language accepted by `M` in non-returning mode:
`L(M) = { w ∈ Σ* | (q₀ w ◁) ⊢+ accept }`. -/
def nrLanguage (M : TranslucentNFA Q α) : Language α :=
  { w | NRStepsPlus M (.running [] M.start w) .accept }

/-- Membership characterization of `nrLanguage`. -/
theorem mem_nrLanguage_iff {M : TranslucentNFA Q α} {w : List α} :
    w ∈ M.nrLanguage ↔ NRStepsPlus M (.running [] M.start w) .accept :=
  Iff.rfl

/-- An active configuration never equals `accept`, so `⊢* accept` is equivalent to `⊢+ accept`. -/
theorem nrSteps_accept_iff_plus {M : TranslucentNFA Q α} {u v : List α} {q : Q} :
    NRSteps M (.running u q v) .accept ↔ NRStepsPlus M (.running u q v) .accept := by
  constructor
  · intro h
    cases h with
    | tail h' hstep => exact Relation.TransGen.tail' h' hstep
  · exact Relation.TransGen.to_reflTransGen

/-- No transition leaves the `accept` configuration. -/
theorem not_nrStep_accept {M : TranslucentNFA Q α} {c : NRConfig Q α} :
    ¬ NRStep M .accept c := by
  intro h
  cases h

/-- Inversion lemma for a non-returning step out of a running configuration. -/
theorem nrStep_running_cases {M : TranslucentNFA Q α} {u v : List α} {q : Q} {c : NRConfig Q α}
    (h : NRStep M (.running u q v) c) :
    (∃ p x a y, v = x ++ a :: y ∧ c = .running (u ++ x) p y ∧
      (∀ z ∈ x, z ∈ M.translucent q) ∧ a ∉ M.translucent q ∧ p ∈ M.step q a) ∨
    (∃ p targets, c = .running [] p (u ++ v) ∧
      (∀ z ∈ v, z ∈ M.translucent q) ∧ M.endStep q = .returnTo targets ∧ p ∈ targets) ∨
    (c = .accept ∧ (∀ z ∈ v, z ∈ M.translucent q) ∧ M.endStep q = .accept) := by
  generalize hc₁ : NRConfig.running u q v = c₁ at h
  cases h with
  | consume u' q' p x a y hx ha hp =>
    cases hc₁
    exact Or.inl ⟨p, x, a, y, rfl, rfl, hx, ha, hp⟩
  | returnEnd u' q' p v' targets hv hend hp =>
    cases hc₁
    exact Or.inr (Or.inl ⟨p, targets, rfl, hv, hend, hp⟩)
  | acceptEnd u' q' v' hv hend =>
    cases hc₁
    exact Or.inr (Or.inr ⟨rfl, hv, hend⟩)

/-- Every `NRStepsPlus` derivation decomposes at its first step. -/
theorem nrStepsPlus_cases_head {M : TranslucentNFA Q α} {c₁ c₂ : NRConfig Q α}
    (h : NRStepsPlus M c₁ c₂) :
    NRStep M c₁ c₂ ∨ ∃ c, NRStep M c₁ c ∧ NRStepsPlus M c c₂ :=
  transGen_cases_head h

/-- Unique decomposition of a word `v` at its first visible letter (not in `S`). -/
theorem list_split_first_visible {S : Set α} {x₁ x₂ y₁ y₂ : List α} {a₁ a₂ : α}
    (hx₁ : ∀ c ∈ x₁, c ∈ S) (ha₁ : a₁ ∉ S)
    (hx₂ : ∀ c ∈ x₂, c ∈ S) (ha₂ : a₂ ∉ S)
    (heq : x₁ ++ a₁ :: y₁ = x₂ ++ a₂ :: y₂) :
    x₁ = x₂ ∧ a₁ = a₂ ∧ y₁ = y₂ := by
  induction x₁ generalizing x₂ with
  | nil =>
    cases x₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      exact ⟨rfl, heq.1, heq.2⟩
    | cons b x₂' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.1 ▸ hx₂ b List.mem_cons_self) ha₁
  | cons b x₁' ih =>
    cases x₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.1.symm ▸ hx₁ b List.mem_cons_self) ha₂
    | cons b' x₂' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, hrest⟩ := heq
      obtain ⟨rfl, rfl, rfl⟩ := ih
        (fun c hc => hx₁ c (List.mem_cons_of_mem _ hc))
        (fun c hc => hx₂ c (List.mem_cons_of_mem _ hc))
        hrest
      exact ⟨rfl, rfl, rfl⟩

/-- If `M` is deterministic, then `NRStep M` is a functional relation. -/
theorem nrStep_deterministic {M : TranslucentNFA Q α} (hdet : M.IsDeterministic)
    {c c₁ c₂ : NRConfig Q α} (h₁ : NRStep M c c₁) (h₂ : NRStep M c c₂) :
    c₁ = c₂ := by
  cases h₁ with
  | consume u q p₁ x₁ a₁ y₁ hx₁ ha₁ hp₁ =>
    generalize hv : x₁ ++ a₁ :: y₁ = v at h₂
    cases h₂ with
    | consume _ _ p₂ x₂ a₂ y₂ hx₂ ha₂ hp₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := list_split_first_visible hx₁ ha₁ hx₂ ha₂ hv
      have hp : p₁ = p₂ := hdet.1 q a₁ hp₁ hp₂
      subst hp
      rfl
    | returnEnd _ _ _ _ _ hvt _ _ =>
      exact absurd (hvt a₁ (hv ▸ by simp)) ha₁
    | acceptEnd _ _ _ hvt _ =>
      exact absurd (hvt a₁ (hv ▸ by simp)) ha₁
  | returnEnd u q p₁ v targets₁ hv₁ hend₁ hp₁ =>
    cases h₂ with
    | consume _ _ _ x₂ a₂ y₂ _ ha₂ _ =>
      exact absurd (hv₁ a₂ (by simp)) ha₂
    | returnEnd _ _ p₂ _ targets₂ _ hend₂ hp₂ =>
      rw [hend₁] at hend₂
      cases hend₂
      have hsub := hdet.2 q
      rw [hend₁] at hsub
      have hp : p₁ = p₂ := hsub hp₁ hp₂
      subst hp
      rfl
    | acceptEnd _ _ _ _ hend₂ =>
      rw [hend₁] at hend₂
      cases hend₂
  | acceptEnd u q v hv₁ hend₁ =>
    cases h₂ with
    | consume _ _ _ x₂ a₂ y₂ _ ha₂ _ =>
      exact absurd (hv₁ a₂ (by simp)) ha₂
    | returnEnd _ _ _ _ _ _ hend₂ _ =>
      rw [hend₁] at hend₂
      cases hend₂
    | acceptEnd => rfl

end TranslucentNFA

/-- Head inversion of `NRStepsPlus` for a deterministic automaton. -/
theorem NRStepsPlus.of_det_step {Q : Type u} {α : Type v} {M : TranslucentNFA Q α}
    (hdet : M.IsDeterministic) {c c₁ c₂ : NRConfig Q α}
    (hstep : NRStep M c c₁) (hplus : NRStepsPlus M c c₂) :
    NRSteps M c₁ c₂ := by
  rcases transGen_cases_head hplus with h1 | ⟨c', hc', hrest⟩
  · rw [M.nrStep_deterministic hdet hstep h1]
  · rw [M.nrStep_deterministic hdet hstep hc']
    exact hrest.to_reflTransGen

/-- Clean deterministic step inversion for acceptance. -/
theorem TranslucentNFA.nrStepsPlus_accept_iff {Q : Type u} {α : Type v} {M : TranslucentNFA Q α}
    (hdet : M.IsDeterministic) {c c₁ : NRConfig Q α} (hstep : NRStep M c c₁) :
    NRStepsPlus M c .accept ↔ NRSteps M c₁ .accept :=
  ⟨NRStepsPlus.of_det_step hdet hstep, fun h => Relation.TransGen.head' hstep h⟩

private def mapNRConfig {Q : Type u} {Q' : Type w} {α : Type v} (e : Q ≃ Q') :
    NRConfig Q α → NRConfig Q' α
  | .running u q v => .running u (e q) v
  | .accept => .accept

private theorem nrStep_reindex_iff {Q : Type u} {Q' : Type w} {α : Type v}
    (e : Q ≃ Q') (M : TranslucentNFA Q α) (c₁ c₂ : NRConfig Q α) :
    NRStep (M.reindex e) (mapNRConfig e c₁) (mapNRConfig e c₂) ↔ NRStep M c₁ c₂ := by
  constructor
  · intro h
    cases c₁ with
    | accept => exact False.elim (TranslucentNFA.not_nrStep_accept h)
    | running u q v =>
      cases c₂ with
      | running u₂ p v₂ =>
        cases h with
        | consume _ _ _ x a y hx ha hp =>
          simp only [TranslucentNFA.reindex, Equiv.symm_apply_apply, Set.mem_image] at hx ha hp
          obtain ⟨p₀, hp₀, hpe⟩ := hp
          have hp_eq : p₀ = p := e.injective hpe
          subst hp_eq
          exact NRStep.consume u q p₀ x a v₂ hx ha hp₀
        | returnEnd _ _ _ _ targets hv hend hp =>
          simp only [TranslucentNFA.reindex, Equiv.symm_apply_apply] at hv hend
          cases hM : M.endStep q with
          | accept => rw [hM] at hend; cases hend
          | returnTo t =>
            rw [hM] at hend
            cases hend
            obtain ⟨p₀, hp₀, hpe⟩ := hp
            have hp_eq : p₀ = p := e.injective hpe
            subst hp_eq
            exact NRStep.returnEnd u q p₀ v t hv hM hp₀
      | accept =>
        cases h with
        | acceptEnd _ _ _ hv hend =>
          simp only [TranslucentNFA.reindex, Equiv.symm_apply_apply] at hv hend
          cases hM : M.endStep q with
          | returnTo t => rw [hM] at hend; cases hend
          | accept => exact NRStep.acceptEnd u q v hv hM
  · intro h
    cases h with
    | consume u q p x a y hx ha hp =>
      exact NRStep.consume (M := M.reindex e) u (e q) (e p) x a y
        (by simpa [TranslucentNFA.reindex] using hx)
        (by simpa [TranslucentNFA.reindex] using ha)
        (by simp [TranslucentNFA.reindex, hp])
    | returnEnd u q p v targets hv hend hp =>
      exact NRStep.returnEnd (M := M.reindex e) u (e q) (e p) v (e '' targets)
        (by simpa [TranslucentNFA.reindex] using hv)
        (by simp [TranslucentNFA.reindex, hend])
        ⟨p, hp, rfl⟩
    | acceptEnd u q v hv hend =>
      exact NRStep.acceptEnd (M := M.reindex e) u (e q) v
        (by simpa [TranslucentNFA.reindex] using hv)
        (by simp [TranslucentNFA.reindex, hend])

private theorem mapNRConfig_inv {Q : Type u} {Q' : Type w} {α : Type v} (e : Q ≃ Q') :
    ∀ c : NRConfig Q' α, mapNRConfig e (mapNRConfig e.symm c) = c
  | .running u q v => by simp [mapNRConfig]
  | .accept => rfl

/-- Reindexing states does not change the non-returning language accepted by `M`. -/
theorem TranslucentNFA.nrLanguage_reindex {Q : Type u} {Q' : Type w} {α : Type v}
    (e : Q ≃ Q') (M : TranslucentNFA Q α) :
    (M.reindex e).nrLanguage = M.nrLanguage := by
  ext w
  simp only [TranslucentNFA.mem_nrLanguage_iff, TranslucentNFA.reindex]
  constructor
  · intro h
    have h' : NRStepsPlus (M.reindex e) (mapNRConfig e (.running [] M.start w))
        (mapNRConfig e .accept) := h
    generalize hc₁ : mapNRConfig e (.running [] M.start w) = c₁ at h'
    generalize hc₂ : mapNRConfig e .accept = c₂ at h'
    have himp : ∀ c₁ c₂, NRStepsPlus (M.reindex e) c₁ c₂ →
        NRStepsPlus M (mapNRConfig e.symm c₁) (mapNRConfig e.symm c₂) := by
      intro a b hab
      induction hab with
      | single hstep =>
        apply Relation.TransGen.single
        rw [← nrStep_reindex_iff e M, mapNRConfig_inv, mapNRConfig_inv]
        exact hstep
      | tail _ hstep ih =>
        apply Relation.TransGen.tail ih
        rw [← nrStep_reindex_iff e M, mapNRConfig_inv, mapNRConfig_inv]
        exact hstep
    have := himp _ _ h'
    rw [← hc₁, ← hc₂] at this
    simpa [mapNRConfig] using this
  · intro h
    have himp : ∀ c₁ c₂, NRStepsPlus M c₁ c₂ →
        NRStepsPlus (M.reindex e) (mapNRConfig e c₁) (mapNRConfig e c₂) := by
      intro a b hab
      induction hab with
      | single hstep =>
        exact Relation.TransGen.single ((nrStep_reindex_iff e M _ _).2 hstep)
      | tail _ hstep ih =>
        exact Relation.TransGen.tail ih ((nrStep_reindex_iff e M _ _).2 hstep)
    exact himp _ _ h

/-! ### Sweep counting for non-returning automata -/

/-- Reachability in `M` with an exact count `r` of return moves (`NRStep.returnEnd`).
A computation making `r` return moves executes `r + 1` sweeps. -/
inductive NRReachReturns {Q : Type u} {α : Type v} (M : TranslucentNFA Q α) :
    ℕ → NRConfig Q α → NRConfig Q α → Prop where
  /-- Zero steps, zero return moves. -/
  | refl (c : NRConfig Q α) : NRReachReturns M 0 c c
  /-- Prepend a letter-consumption step (does not increment the return count). -/
  | consume {r : ℕ} {u x y : List α} {q p : Q} {a : α} {c₂ : NRConfig Q α}
      (hx : ∀ c ∈ x, c ∈ M.translucent q)
      (ha : a ∉ M.translucent q)
      (hp : p ∈ M.step q a)
      (hrest : NRReachReturns M r (.running (u ++ x) p y) c₂) :
      NRReachReturns M r (.running u q (x ++ a :: y)) c₂
  /-- Prepend a return step on the endmarker (increments the return count by `1`). -/
  | returnEnd {r : ℕ} {u v : List α} {q p : Q} {targets : Set Q} {c₂ : NRConfig Q α}
      (hv : ∀ c ∈ v, c ∈ M.translucent q)
      (hend : M.endStep q = .returnTo targets)
      (hp : p ∈ targets)
      (hrest : NRReachReturns M r (.running [] p (u ++ v)) c₂) :
      NRReachReturns M (r + 1) (.running u q v) c₂
  /-- Prepend an accepting step on the endmarker (does not increment the return count). -/
  | acceptEnd {r : ℕ} {u v : List α} {q : Q} {c₂ : NRConfig Q α}
      (hv : ∀ c ∈ v, c ∈ M.translucent q)
      (hend : M.endStep q = .accept)
      (hrest : NRReachReturns M r .accept c₂) :
      NRReachReturns M r (.running u q v) c₂

namespace TranslucentNFA

variable {Q : Type u} {α : Type v}

/-- `NRReachReturns` implies `NRSteps`. -/
theorem nrReachReturns_to_steps {M : TranslucentNFA Q α} {r : ℕ} {c₁ c₂ : NRConfig Q α}
    (h : NRReachReturns M r c₁ c₂) : NRSteps M c₁ c₂ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | consume hx ha hp _ ih =>
    exact Relation.ReflTransGen.head (NRStep.consume _ _ _ _ _ _ hx ha hp) ih
  | returnEnd hv hend hp _ ih =>
    exact Relation.ReflTransGen.head (NRStep.returnEnd _ _ _ _ _ hv hend hp) ih
  | acceptEnd hv hend _ ih =>
    exact Relation.ReflTransGen.head (NRStep.acceptEnd _ _ _ hv hend) ih

/-- Transitivity of `NRReachReturns`, adding return counts. -/
theorem nrReachReturns_trans {M : TranslucentNFA Q α} {r₁ r₂ : ℕ} {c₁ c₂ c₃ : NRConfig Q α}
    (h₁ : NRReachReturns M r₁ c₁ c₂) (h₂ : NRReachReturns M r₂ c₂ c₃) :
    NRReachReturns M (r₁ + r₂) c₁ c₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | consume hx ha hp _ ih => exact NRReachReturns.consume hx ha hp (ih h₂)
  | returnEnd hv hend hp _ ih =>
    rw [Nat.add_right_comm]
    exact NRReachReturns.returnEnd hv hend hp (ih h₂)
  | acceptEnd hv hend _ ih => exact NRReachReturns.acceptEnd hv hend (ih h₂)

/-- Every `NRSteps` derivation has some exact number `r` of return moves. -/
theorem exists_nrReachReturns_of_steps {M : TranslucentNFA Q α} {c₁ c₂ : NRConfig Q α}
    (h : NRSteps M c₁ c₂) : ∃ r, NRReachReturns M r c₁ c₂ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, NRReachReturns.refl _⟩
  | head hstep _ ih =>
    obtain ⟨r, hr⟩ := ih
    cases hstep with
    | consume u q p x a y hx ha hp => exact ⟨r, NRReachReturns.consume hx ha hp hr⟩
    | returnEnd u q p v targets hv hend hp =>
      exact ⟨r + 1, NRReachReturns.returnEnd hv hend hp hr⟩
    | acceptEnd u q v hv hend => exact ⟨r, NRReachReturns.acceptEnd hv hend hr⟩

/-- Words accepted by `M` in at most `k` sweeps (i.e., using strictly fewer than `k` return moves).
When `k = 0`, no words can be accepted. -/
def nrLanguageBounded (M : TranslucentNFA Q α) (k : ℕ) : Language α :=
  { w | ∃ r < k, NRReachReturns M r (.running [] M.start w) .accept }

/-- Membership characterization of `nrLanguageBounded`. -/
theorem mem_nrLanguageBounded_iff {M : TranslucentNFA Q α} {k : ℕ} {w : List α} :
    w ∈ M.nrLanguageBounded k ↔ ∃ r < k, NRReachReturns M r (.running [] M.start w) .accept :=
  Iff.rfl

/-- `nrLanguageBounded k` is always a subset of `nrLanguage`. -/
theorem nrLanguageBounded_le_nrLanguage (M : TranslucentNFA Q α) (k : ℕ) :
    M.nrLanguageBounded k ≤ M.nrLanguage := by
  intro w ⟨r, _, hr⟩
  exact (nrSteps_accept_iff_plus).1 (nrReachReturns_to_steps hr)

/-- `M` makes at most `k` sweeps if every computation from any initial configuration performs
strictly fewer than `k` return moves (i.e., at most `k - 1` return moves). -/
def MakesAtMostSweeps (M : TranslucentNFA Q α) (k : ℕ) : Prop :=
  ∀ (w : List α) (r : ℕ) (c : NRConfig Q α),
    NRReachReturns M r (.running [] M.start w) c → r < k

/-- Characterization of `MakesAtMostSweeps`. -/
theorem makesAtMostSweeps_iff {M : TranslucentNFA Q α} {k : ℕ} :
    M.MakesAtMostSweeps k ↔
      ∀ (w : List α) (r : ℕ) (c : NRConfig Q α),
        NRReachReturns M r (.running [] M.start w) c → r < k :=
  Iff.rfl

/-- If `M` makes at most `k` sweeps, its accepted language equals `M.nrLanguageBounded k`. -/
theorem nrLanguageBounded_eq_nrLanguage {M : TranslucentNFA Q α} {k : ℕ}
    (hbound : M.MakesAtMostSweeps k) :
    M.nrLanguageBounded k = M.nrLanguage := by
  apply le_antisymm (M.nrLanguageBounded_le_nrLanguage k)
  intro w hw
  obtain ⟨r, hr⟩ := exists_nrReachReturns_of_steps ((nrSteps_accept_iff_plus).2 hw)
  exact ⟨r, hbound w r .accept hr, hr⟩

end TranslucentNFA

/-! ### Returning semantics (`NFAwtl` / `DFAwtl`) -/

/-- A configuration of a returning finite automaton with translucent letters: since the input head
always returns to the left end after every step, an active configuration is `(q, w)`. -/
inductive RetConfig (Q : Type u) (α : Type v) : Type (max u v) where
  /-- Active configuration `(q w ◁)` with head at the left end of remaining tape `w`. -/
  | running (state : Q) (tape : List α)
  /-- Halting accepting configuration `accept`. -/
  | accept
  deriving DecidableEq

/-- One-step transition relation `⊢` of a returning automaton `M`:
1. `(q x a y ◁) ⊢ (p x y ◁)` if `x ∈ τ(q)*`, `a ∉ τ(q)`, and `p ∈ δ(q, a)`;
2. `(q v ◁) ⊢ (p v ◁)` if `v ∈ τ(q)*` and `p ∈ δ(q, ◁)`;
3. `(q v ◁) ⊢ accept` if `v ∈ τ(q)*` and `δ(q, ◁) = accept`. -/
inductive RetStep {Q : Type u} {α : Type v} (M : TranslucentNFA Q α) :
    RetConfig Q α → RetConfig Q α → Prop where
  /-- Read the first visible symbol `a` after a translucent prefix `x ∈ τ(q)*` and return left. -/
  | consume (q p : Q) (x : List α) (a : α) (y : List α)
      (hx : ∀ c ∈ x, c ∈ M.translucent q)
      (ha : a ∉ M.translucent q)
      (hp : p ∈ M.step q a) :
      RetStep M (.running q (x ++ a :: y)) (.running p (x ++ y))
  /-- Skip translucent tape `v ∈ τ(q)*` to the endmarker `◁` and continue in state `p`. -/
  | returnEnd (q p : Q) (v : List α) (targets : Set Q)
      (hv : ∀ c ∈ v, c ∈ M.translucent q)
      (hend : M.endStep q = .returnTo targets)
      (hp : p ∈ targets) :
      RetStep M (.running q v) (.running p v)
  /-- Skip translucent tape `v ∈ τ(q)*` to the endmarker `◁` and halt accepting. -/
  | acceptEnd (q : Q) (v : List α)
      (hv : ∀ c ∈ v, c ∈ M.translucent q)
      (hend : M.endStep q = .accept) :
      RetStep M (.running q v) .accept

/-- Reflexive-transitive closure `⊢*` of `RetStep`. -/
abbrev RetSteps {Q : Type u} {α : Type v} (M : TranslucentNFA Q α) :
    RetConfig Q α → RetConfig Q α → Prop :=
  Relation.ReflTransGen (RetStep M)

/-- Transitive closure `⊢+` of `RetStep`. -/
abbrev RetStepsPlus {Q : Type u} {α : Type v} (M : TranslucentNFA Q α) :
    RetConfig Q α → RetConfig Q α → Prop :=
  Relation.TransGen (RetStep M)

namespace TranslucentNFA

variable {Q : Type u} {α : Type v}

/-- The language accepted by `M` in returning mode:
`L(M) = { w ∈ Σ* | (q₀ w ◁) ⊢+ accept }`. -/
def retLanguage (M : TranslucentNFA Q α) : Language α :=
  { w | RetStepsPlus M (.running M.start w) .accept }

/-- Membership characterization of `retLanguage`. -/
theorem mem_retLanguage_iff {M : TranslucentNFA Q α} {w : List α} :
    w ∈ M.retLanguage ↔ RetStepsPlus M (.running M.start w) .accept :=
  Iff.rfl

/-- An active returning configuration never equals `accept`. -/
theorem retSteps_accept_iff_plus {M : TranslucentNFA Q α} {q : Q} {w : List α} :
    RetSteps M (.running q w) .accept ↔ RetStepsPlus M (.running q w) .accept := by
  constructor
  · intro h
    cases h with
    | tail h' hstep => exact Relation.TransGen.tail' h' hstep
  · exact Relation.TransGen.to_reflTransGen

/-- No returning transition leaves `accept`. -/
theorem not_retStep_accept {M : TranslucentNFA Q α} {c : RetConfig Q α} :
    ¬ RetStep M .accept c := by
  intro h; cases h

/-- Inversion lemma for a returning step out of a running configuration. -/
theorem retStep_running_cases {M : TranslucentNFA Q α} {q : Q} {w : List α} {c : RetConfig Q α}
    (h : RetStep M (.running q w) c) :
    (∃ p x a y, w = x ++ a :: y ∧ c = .running p (x ++ y) ∧
      (∀ z ∈ x, z ∈ M.translucent q) ∧ a ∉ M.translucent q ∧ p ∈ M.step q a) ∨
    (∃ p targets, c = .running p w ∧
      (∀ z ∈ w, z ∈ M.translucent q) ∧ M.endStep q = .returnTo targets ∧ p ∈ targets) ∨
    (c = .accept ∧ (∀ z ∈ w, z ∈ M.translucent q) ∧ M.endStep q = .accept) := by
  generalize hc₁ : RetConfig.running q w = c₁ at h
  cases h with
  | consume q' p x a y hx ha hp =>
    cases hc₁
    exact Or.inl ⟨p, x, a, y, rfl, rfl, hx, ha, hp⟩
  | returnEnd q' p v targets hv hend hp =>
    cases hc₁
    exact Or.inr (Or.inl ⟨p, targets, rfl, hv, hend, hp⟩)
  | acceptEnd q' v hv hend =>
    cases hc₁
    exact Or.inr (Or.inr ⟨rfl, hv, hend⟩)

/-- Every `RetStepsPlus` derivation decomposes at its first step. -/
theorem retStepsPlus_cases_head {M : TranslucentNFA Q α} {c₁ c₂ : RetConfig Q α}
    (h : RetStepsPlus M c₁ c₂) :
    RetStep M c₁ c₂ ∨ ∃ c, RetStep M c₁ c ∧ RetStepsPlus M c c₂ :=
  transGen_cases_head h

/-- If `M` is deterministic, `RetStep M` is functional. -/
theorem retStep_deterministic {M : TranslucentNFA Q α} (hdet : M.IsDeterministic)
    {c c₁ c₂ : RetConfig Q α} (h₁ : RetStep M c c₁) (h₂ : RetStep M c c₂) :
    c₁ = c₂ := by
  cases h₁ with
  | consume q p₁ x₁ a₁ y₁ hx₁ ha₁ hp₁ =>
    generalize hv : x₁ ++ a₁ :: y₁ = v at h₂
    cases h₂ with
    | consume _ p₂ x₂ a₂ y₂ hx₂ ha₂ hp₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := list_split_first_visible hx₁ ha₁ hx₂ ha₂ hv
      have hp : p₁ = p₂ := hdet.1 q a₁ hp₁ hp₂
      subst hp; rfl
    | returnEnd _ _ _ _ hvt _ _ => exact absurd (hvt a₁ (hv ▸ by simp)) ha₁
    | acceptEnd _ _ hvt _ => exact absurd (hvt a₁ (hv ▸ by simp)) ha₁
  | returnEnd q p₁ v targets₁ hv₁ hend₁ hp₁ =>
    cases h₂ with
    | consume _ _ x₂ a₂ y₂ _ ha₂ _ => exact absurd (hv₁ a₂ (by simp)) ha₂
    | returnEnd _ p₂ _ targets₂ _ hend₂ hp₂ =>
      rw [hend₁] at hend₂
      cases hend₂
      have hsub := hdet.2 q
      rw [hend₁] at hsub
      have hp : p₁ = p₂ := hsub hp₁ hp₂
      subst hp; rfl
    | acceptEnd _ _ _ hend₂ => rw [hend₁] at hend₂; cases hend₂
  | acceptEnd q v hv₁ hend₁ =>
    cases h₂ with
    | consume _ _ x₂ a₂ y₂ _ ha₂ _ => exact absurd (hv₁ a₂ (by simp)) ha₂
    | returnEnd _ _ _ _ _ hend₂ _ => rw [hend₁] at hend₂; cases hend₂
    | acceptEnd => rfl

/-- Deterministic returning step inversion for acceptance. -/
theorem retStepsPlus_accept_iff {M : TranslucentNFA Q α} (hdet : M.IsDeterministic)
    {c c₁ : RetConfig Q α} (hstep : RetStep M c c₁) :
    RetStepsPlus M c .accept ↔ RetSteps M c₁ .accept := by
  constructor
  · intro hplus
    rcases transGen_cases_head hplus with h1 | ⟨c', hc', hrest⟩
    · rw [M.retStep_deterministic hdet hstep h1]
    · rw [M.retStep_deterministic hdet hstep hc']
      exact hrest.to_reflTransGen
  · intro h
    exact Relation.TransGen.head' hstep h

private def mapRetConfig {Q' : Type w} (e : Q ≃ Q') : RetConfig Q α → RetConfig Q' α
  | .running q w => .running (e q) w
  | .accept => .accept

private theorem mapRetConfig_inv {Q' : Type w} (e : Q ≃ Q') :
    ∀ c : RetConfig Q' α, mapRetConfig e (mapRetConfig e.symm c) = c
  | .running q w => by simp [mapRetConfig]
  | .accept => rfl

private theorem retStep_reindex_iff {Q' : Type w} (e : Q ≃ Q') (M : TranslucentNFA Q α)
    (c₁ c₂ : RetConfig Q α) :
    RetStep (M.reindex e) (mapRetConfig e c₁) (mapRetConfig e c₂) ↔ RetStep M c₁ c₂ := by
  constructor
  · intro h
    cases c₁ with
    | accept => exact False.elim (not_retStep_accept h)
    | running q v =>
      cases c₂ with
      | running p v₂ =>
        cases h with
        | consume _ _ x a y hx ha hp =>
          simp only [reindex, Equiv.symm_apply_apply, Set.mem_image] at hx ha hp
          obtain ⟨p₀, hp₀, hpe⟩ := hp
          have hp_eq : p₀ = p := e.injective hpe
          subst hp_eq
          exact RetStep.consume q p₀ x a y hx ha hp₀
        | returnEnd _ _ _ targets hv hend hp =>
          simp only [reindex, Equiv.symm_apply_apply] at hv hend
          cases hM : M.endStep q with
          | accept => rw [hM] at hend; cases hend
          | returnTo t =>
            rw [hM] at hend; cases hend
            obtain ⟨p₀, hp₀, hpe⟩ := hp
            have hp_eq : p₀ = p := e.injective hpe
            subst hp_eq
            exact RetStep.returnEnd q p₀ v t hv hM hp₀
      | accept =>
        cases h with
        | acceptEnd _ _ hv hend =>
          simp only [reindex, Equiv.symm_apply_apply] at hv hend
          cases hM : M.endStep q with
          | returnTo t => rw [hM] at hend; cases hend
          | accept => exact RetStep.acceptEnd q v hv hM
  · intro h
    cases h with
    | consume q p x a y hx ha hp =>
      exact RetStep.consume (M := M.reindex e) (e q) (e p) x a y
        (by simpa [reindex] using hx)
        (by simpa [reindex] using ha)
        (by simp [reindex, hp])
    | returnEnd q p v targets hv hend hp =>
      exact RetStep.returnEnd (M := M.reindex e) (e q) (e p) v (e '' targets)
        (by simpa [reindex] using hv)
        (by simp [reindex, hend])
        ⟨p, hp, rfl⟩
    | acceptEnd q v hv hend =>
      exact RetStep.acceptEnd (M := M.reindex e) (e q) v
        (by simpa [reindex] using hv)
        (by simp [reindex, hend])

/-- Reindexing states preserves the returning language accepted by `M`. -/
theorem retLanguage_reindex {Q' : Type w} (e : Q ≃ Q') (M : TranslucentNFA Q α) :
    (M.reindex e).retLanguage = M.retLanguage := by
  ext w
  simp only [mem_retLanguage_iff, reindex]
  constructor
  · intro h
    have himp : ∀ c₁ c₂, RetStepsPlus (M.reindex e) c₁ c₂ →
        RetStepsPlus M (mapRetConfig e.symm c₁) (mapRetConfig e.symm c₂) := by
      intro a b hab
      induction hab with
      | single hstep =>
        apply Relation.TransGen.single
        rw [← retStep_reindex_iff e M, mapRetConfig_inv, mapRetConfig_inv]
        exact hstep
      | tail _ hstep ih =>
        apply Relation.TransGen.tail ih
        rw [← retStep_reindex_iff e M, mapRetConfig_inv, mapRetConfig_inv]
        exact hstep
    simpa [mapRetConfig] using himp _ _ h
  · intro h
    have himp : ∀ c₁ c₂, RetStepsPlus M c₁ c₂ →
        RetStepsPlus (M.reindex e) (mapRetConfig e c₁) (mapRetConfig e c₂) := by
      intro a b hab
      induction hab with
      | single hstep => exact Relation.TransGen.single ((retStep_reindex_iff e M _ _).2 hstep)
      | tail _ hstep ih => exact Relation.TransGen.tail ih ((retStep_reindex_iff e M _ _).2 hstep)
    exact himp _ _ h

end TranslucentNFA

/-! ### Language families and basic inclusions -/

/-- A language `L : Language α` belongs to `ℒ(nrNFAwtl)` if it is accepted by some non-returning
nondeterministic finite automaton with translucent letters. -/
def IsNRNFAwtlLanguage {α : Type u} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : TranslucentNFA Q α), M.nrLanguage = L

/-- A language `L : Language α` belongs to `ℒ(nrDFAwtl)` if it is accepted by some non-returning
deterministic finite automaton with translucent letters. -/
def IsNRDFAwtlLanguage {α : Type u} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : TranslucentNFA Q α), M.IsDeterministic ∧ M.nrLanguage = L

/-- A language `L : Language α` belongs to `ℒ(NFAwtl)` if it is accepted by some returning
nondeterministic finite automaton with translucent letters. -/
def IsNFAwtlLanguage {α : Type u} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : TranslucentNFA Q α), M.retLanguage = L

/-- A language `L : Language α` belongs to `ℒ(DFAwtl)` if it is accepted by some returning
deterministic finite automaton with translucent letters. -/
def IsDFAwtlLanguage {α : Type u} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : TranslucentNFA Q α), M.IsDeterministic ∧ M.retLanguage = L

/-- A language homomorphism `h : Language.Hom α β` is non-erasing (`h_λ`) if every symbol maps
to a nonempty word. -/
def IsNonErasing {α : Type u} {β : Type v} (h : Language.Hom α β) : Prop :=
  ∀ a : α, h [a] ≠ []

/-- Characterization of `IsNRNFAwtlLanguage`. -/
theorem isNRNFAwtlLanguage_iff {α : Type u} {L : Language α} :
    IsNRNFAwtlLanguage L ↔
      ∃ (Q : Type) (_ : Fintype Q) (M : TranslucentNFA Q α), M.nrLanguage = L :=
  Iff.rfl

/-- Characterization of `IsNRDFAwtlLanguage`. -/
theorem isNRDFAwtlLanguage_iff {α : Type u} {L : Language α} :
    IsNRDFAwtlLanguage L ↔
      ∃ (Q : Type) (_ : Fintype Q) (M : TranslucentNFA Q α),
        M.IsDeterministic ∧ M.nrLanguage = L :=
  Iff.rfl

/-- Characterization of `IsNFAwtlLanguage`. -/
theorem isNFAwtlLanguage_iff {α : Type u} {L : Language α} :
    IsNFAwtlLanguage L ↔
      ∃ (Q : Type) (_ : Fintype Q) (M : TranslucentNFA Q α), M.retLanguage = L :=
  Iff.rfl

/-- Characterization of `IsDFAwtlLanguage`. -/
theorem isDFAwtlLanguage_iff {α : Type u} {L : Language α} :
    IsDFAwtlLanguage L ↔
      ∃ (Q : Type) (_ : Fintype Q) (M : TranslucentNFA Q α),
        M.IsDeterministic ∧ M.retLanguage = L :=
  Iff.rfl

/-- Characterization of `IsNonErasing`. -/
theorem isNonErasing_iff {α : Type u} {β : Type v} {h : Language.Hom α β} :
    IsNonErasing h ↔ ∀ a : α, h [a] ≠ [] :=
  Iff.rfl

/-- Every `nrDFAwtl` language is an `nrNFAwtl` language. -/
theorem isNRNFAwtlLanguage_of_isNRDFAwtlLanguage {α : Type u} {L : Language α}
    (h : IsNRDFAwtlLanguage L) : IsNRNFAwtlLanguage L := by
  obtain ⟨Q, hfin, M, _, hL⟩ := h
  exact ⟨Q, hfin, M, hL⟩

/-- Every `DFAwtl` language is an `NFAwtl` language. -/
theorem isNFAwtlLanguage_of_isDFAwtlLanguage {α : Type u} {L : Language α}
    (h : IsDFAwtlLanguage L) : IsNFAwtlLanguage L := by
  obtain ⟨Q, hfin, M, _, hL⟩ := h
  exact ⟨Q, hfin, M, hL⟩

/-- Simulating a returning automaton `M` by a non-returning automaton: after every letter move to
state `p`, enter a fresh return state `Sum.inr p` with all symbols translucent and return to
`Sum.inl p` on `◁`. -/
def TranslucentNFA.toNonReturning {Q : Type u} {α : Type v} (M : TranslucentNFA Q α) :
    TranslucentNFA (Q ⊕ Q) α where
  start := .inl M.start
  translucent
    | .inl q => M.translucent q
    | .inr _ => Set.univ
  step
    | .inl q, a => Sum.inr '' M.step q a
    | .inr _, _ => ∅
  endStep
    | .inl q => match M.endStep q with
      | .returnTo targets => .returnTo (Sum.inl '' targets)
      | .accept => .accept
    | .inr q => .returnTo {.inl q}

/-- `toNonReturning` preserves determinism. -/
theorem TranslucentNFA.isDeterministic_toNonReturning {Q : Type u} {α : Type v}
    {M : TranslucentNFA Q α} (hdet : M.IsDeterministic) :
    M.toNonReturning.IsDeterministic := by
  constructor
  · intro s a
    cases s with
    | inl q => exact (hdet.1 q a).image Sum.inr
    | inr q => exact Set.subsingleton_empty
  · intro s
    cases s with
    | inl q =>
      dsimp [toNonReturning]
      cases h : M.endStep q with
      | returnTo targets =>
        have hsub := hdet.2 q
        rw [h] at hsub
        exact hsub.image Sum.inl
      | accept => trivial
    | inr q =>
      exact Set.subsingleton_singleton

/-- `toNonReturning` accepts the exact same language in non-returning mode as `M` in returning
mode. -/
theorem TranslucentNFA.nrLanguage_toNonReturning {Q : Type u} {α : Type v}
    (M : TranslucentNFA Q α) :
    M.toNonReturning.nrLanguage = M.retLanguage := by
  ext w
  simp only [mem_nrLanguage_iff, mem_retLanguage_iff]
  constructor
  · intro h
    suffices ∀ c, NRSteps M.toNonReturning c .accept →
        (∀ q v, c = .running [] (.inl q) v → RetStepsPlus M (.running q v) .accept) ∧
        (∀ u q v, c = .running u (.inr q) v → RetStepsPlus M (.running q (u ++ v)) .accept) by
      exact (this _ h.to_reflTransGen).1 M.start w rfl
    intro c hc
    induction hc using Relation.ReflTransGen.head_induction_on with
    | refl =>
      exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
    | head hstep hrest ih =>
      constructor
      · intro q v heq
        subst heq
        cases hstep with
        | consume _ _ p x a y hx ha hp =>
          obtain ⟨p₀, hp₀, rfl⟩ := hp
          have htail := ih.2 ([] ++ x) p₀ y rfl
          simp only [List.nil_append] at htail
          exact Relation.TransGen.head (RetStep.consume q p₀ x a y hx ha hp₀) htail
        | returnEnd _ _ p _ targets hv hend hp =>
          dsimp [toNonReturning] at hend
          cases hM : M.endStep q with
          | accept => rw [hM] at hend; cases hend
          | returnTo t =>
            rw [hM] at hend; cases hend
            obtain ⟨p₀, hp₀, rfl⟩ := hp
            have htail := ih.1 p₀ ([] ++ v) rfl
            simp only [List.nil_append] at htail
            exact Relation.TransGen.head (RetStep.returnEnd q p₀ v t hv hM hp₀) htail
        | acceptEnd _ _ _ hv hend =>
          dsimp [toNonReturning] at hend
          cases hM : M.endStep q with
          | returnTo t => rw [hM] at hend; cases hend
          | accept => exact Relation.TransGen.single (RetStep.acceptEnd q v hv hM)
      · intro u q v heq
        subst heq
        cases hstep with
        | consume _ _ _ _ a _ _ ha _ =>
          exact absurd (Set.mem_univ a) ha
        | returnEnd _ _ p _ targets _ hend hp =>
          dsimp [toNonReturning] at hend
          cases hend
          have hp_eq : p = .inl q := hp
          subst hp_eq
          exact ih.1 q (u ++ v) rfl
        | acceptEnd _ _ _ _ hend =>
          dsimp [toNonReturning] at hend
          cases hend
  · intro h
    have himp : ∀ c₁ c₂, RetStepsPlus M c₁ c₂ →
        (∀ q v, c₁ = .running q v → c₂ = .accept →
          NRStepsPlus M.toNonReturning (.running [] (.inl q) v) .accept) ∧
        (∀ q v p v', c₁ = .running q v → c₂ = .running p v' →
          NRStepsPlus M.toNonReturning (.running [] (.inl q) v) (.running [] (.inl p) v')) := by
      intro c₁ c₂ hrel
      induction hrel with
      | single hstep =>
        constructor
        · intro q v h1 h2
          subst h1; subst h2
          cases hstep with
          | acceptEnd _ _ hv hend =>
            exact Relation.TransGen.single
              (NRStep.acceptEnd (M := M.toNonReturning) [] (Sum.inl q) v hv
                (by simp [toNonReturning, hend]))
        · intro q v p v' h1 h2
          subst h1; subst h2
          cases hstep with
          | consume _ _ x a y hx ha hp =>
            have s1 : NRStep M.toNonReturning (.running [] (Sum.inl q) (x ++ a :: y))
                (.running ([] ++ x) (Sum.inr p) y) :=
              NRStep.consume (M := M.toNonReturning) [] (Sum.inl q) (Sum.inr p) x a y hx ha
                ⟨p, hp, rfl⟩
            have s2 : NRStep M.toNonReturning (.running ([] ++ x) (Sum.inr p) y)
                (.running [] (Sum.inl p) (([] ++ x) ++ y)) :=
              NRStep.returnEnd (M := M.toNonReturning) ([] ++ x) (Sum.inr p) (Sum.inl p) y
                {Sum.inl p} (fun _ _ => Set.mem_univ _) rfl rfl
            simpa using Relation.TransGen.tail (Relation.TransGen.single s1) s2
          | returnEnd _ _ _ targets hv hend hp =>
            have s1 : NRStep M.toNonReturning (.running [] (Sum.inl q) v)
                (.running [] (Sum.inl p) ([] ++ v)) :=
              NRStep.returnEnd (M := M.toNonReturning) [] (Sum.inl q) (Sum.inl p) v
                (Sum.inl '' targets) hv (by simp [toNonReturning, hend]) ⟨p, hp, rfl⟩
            simpa using Relation.TransGen.single s1
      | tail hprev hstep ih =>
        constructor
        · intro q v h1 h2
          subst h1; subst h2
          cases hstep with
          | acceptEnd p' v' hv hend =>
            have hmid := ih.2 q v p' v' rfl rfl
            exact Relation.TransGen.tail hmid
              (NRStep.acceptEnd (M := M.toNonReturning) [] (Sum.inl p') v' hv
                (by simp [toNonReturning, hend]))
        · intro q v p v' h1 h2
          subst h1; subst h2
          cases hstep with
          | consume q' _ x a y hx ha hp =>
            have hmid := ih.2 q v q' (x ++ a :: y) rfl rfl
            have s1 : NRStep M.toNonReturning (.running [] (Sum.inl q') (x ++ a :: y))
                (.running x (Sum.inr p) y) := by
              simpa using NRStep.consume (M := M.toNonReturning) [] (Sum.inl q') (Sum.inr p)
                x a y hx ha ⟨p, hp, rfl⟩
            have s2 : NRStep M.toNonReturning (.running x (Sum.inr p) y)
                (.running [] (Sum.inl p) (x ++ y)) :=
              NRStep.returnEnd (M := M.toNonReturning) x (Sum.inr p) (Sum.inl p) y
                {Sum.inl p} (fun _ _ => Set.mem_univ _) rfl rfl
            exact Relation.TransGen.tail (Relation.TransGen.tail hmid s1) s2
          | returnEnd q' _ _ targets hv hend hp =>
            have hmid := ih.2 q v q' v' rfl rfl
            have s1 : NRStep M.toNonReturning (.running [] (Sum.inl q') v')
                (.running [] (Sum.inl p) v') := by
              simpa using NRStep.returnEnd (M := M.toNonReturning) [] (Sum.inl q') (Sum.inl p) v'
                (Sum.inl '' targets) hv (by simp [toNonReturning, hend]) ⟨p, hp, rfl⟩
            exact Relation.TransGen.tail hmid s1
    exact (himp _ _ h).1 M.start w rfl rfl

/-- Every `DFAwtl` language is an `nrDFAwtl` language (`ℒ(DFAwtl) ⊆ ℒ(nrDFAwtl)`). -/
theorem isNRDFAwtlLanguage_of_isDFAwtlLanguage {α : Type u} {L : Language α}
    (h : IsDFAwtlLanguage L) : IsNRDFAwtlLanguage L := by
  obtain ⟨Q, hfin, M, hdet, hL⟩ := h
  exact ⟨Q ⊕ Q, inferInstance, M.toNonReturning, M.isDeterministic_toNonReturning hdet,
    M.nrLanguage_toNonReturning.trans hL⟩

/-- Every `NFAwtl` language is an `nrNFAwtl` language (`ℒ(NFAwtl) ⊆ ℒ(nrNFAwtl)`). -/
theorem isNRNFAwtlLanguage_of_isNFAwtlLanguage {α : Type u} {L : Language α}
    (h : IsNFAwtlLanguage L) : IsNRNFAwtlLanguage L := by
  obtain ⟨Q, hfin, M, hL⟩ := h
  exact ⟨Q ⊕ Q, inferInstance, M.toNonReturning, M.nrLanguage_toNonReturning.trans hL⟩

/-- Convert a classical `DFA` into a `TranslucentNFA` with empty translucency set in every state. -/
noncomputable def ofDFA {Q : Type u} {α : Type v} (D : DFA α Q) : TranslucentNFA Q α where
  start := D.start
  translucent _ := ∅
  step q a := {D.step q a}
  endStep q := by
    classical
    exact if q ∈ D.accept then .accept else .returnTo ∅

/-- `ofDFA D` is deterministic. -/
theorem isDeterministic_ofDFA {Q : Type u} {α : Type v} (D : DFA α Q) :
    (ofDFA D).IsDeterministic := by
  refine ⟨fun q a => Set.subsingleton_singleton, fun q => ?_⟩
  dsimp [ofDFA]
  split_ifs
  · trivial
  · exact Set.subsingleton_empty

/-- `ofDFA D` accepts `D.accepts` in returning mode. -/
theorem retLanguage_ofDFA {Q : Type u} {α : Type v} (D : DFA α Q) :
    (ofDFA D).retLanguage = D.accepts := by
  have hdet := isDeterministic_ofDFA D
  have hfrom : ∀ (w : List α) (q : Q),
      RetStepsPlus (ofDFA D) (.running q w) .accept ↔ D.evalFrom q w ∈ D.accept := by
    intro w
    induction w with
    | nil =>
      intro q
      simp only [DFA.evalFrom_nil]
      constructor
      · intro h
        rcases transGen_cases_head h with h1 | ⟨c', hc', _⟩
        · generalize hw : ([] : List α) = w₀ at h1
          cases h1 with
          | acceptEnd _ _ _ hend =>
            dsimp [ofDFA] at hend
            by_contra hna
            simp [hna] at hend
        · generalize hw : ([] : List α) = w₀ at hc'
          cases hc' with
          | consume _ _ x a y _ _ _ =>
            have : x ++ a :: y ≠ [] := by simp
            exact False.elim (this hw.symm)
          | returnEnd _ _ _ _ _ hend hp =>
            dsimp [ofDFA] at hend
            split_ifs at hend
            cases hend; exact hp.elim
          | acceptEnd _ _ _ hend =>
            dsimp [ofDFA] at hend
            by_contra hna
            simp [hna] at hend
      · intro hacc
        exact Relation.TransGen.single
          (RetStep.acceptEnd q [] (fun _ h => by cases h) (by simp [ofDFA, hacc]))
    | cons a ws ih =>
      intro q
      simp only [DFA.evalFrom_cons]
      have hstep : RetStep (ofDFA D) (.running q (a :: ws)) (.running (D.step q a) ws) := by
        simpa using RetStep.consume (M := ofDFA D) q (D.step q a) [] a ws
          (fun _ h => by cases h) (fun h => h) rfl
      rw [(ofDFA D).retStepsPlus_accept_iff hdet hstep,
        TranslucentNFA.retSteps_accept_iff_plus, ih]
  ext w
  exact hfrom w D.start

/-- Every regular language is in `ℒ(DFAwtl)` (`REG ⊆ ℒ(DFAwtl)`). -/
theorem isDFAwtlLanguage_of_isRegular {α : Type u} {L : Language α} (h : L.IsRegular) :
    IsDFAwtlLanguage L := by
  obtain ⟨Q, hfin, D, hD⟩ := h
  exact ⟨Q, hfin, ofDFA D, isDeterministic_ofDFA D, (retLanguage_ofDFA D).trans hD⟩

/-- Every regular language is in `ℒ(nrDFAwtl)` (`REG ⊆ ℒ(nrDFAwtl)`). -/
theorem isNRDFAwtlLanguage_of_isRegular {α : Type u} {L : Language α} (h : L.IsRegular) :
    IsNRDFAwtlLanguage L :=
  isNRDFAwtlLanguage_of_isDFAwtlLanguage (isDFAwtlLanguage_of_isRegular h)

/-- Every regular language is in `ℒ(nrNFAwtl)` (`REG ⊆ ℒ(nrNFAwtl)`). -/
theorem isNRNFAwtlLanguage_of_isRegular {α : Type u} {L : Language α} (h : L.IsRegular) :
    IsNRNFAwtlLanguage L :=
  isNRNFAwtlLanguage_of_isNRDFAwtlLanguage (isNRDFAwtlLanguage_of_isRegular h)

/-! ### Union closure of `ℒ(nrNFAwtl)` -/

/-- Disjoint-union construction of two `nrNFAwtl`s: a fresh initial state `none` treats every
symbol as translucent and nondeterministically returns on `◁` to either `M₁.start` or `M₂.start`.
-/
def TranslucentNFA.union {Q₁ : Type u} {Q₂ : Type w} {α : Type v}
    (M₁ : TranslucentNFA Q₁ α) (M₂ : TranslucentNFA Q₂ α) :
    TranslucentNFA (Option (Q₁ ⊕ Q₂)) α where
  start := none
  translucent
    | none => Set.univ
    | some (.inl q) => M₁.translucent q
    | some (.inr q) => M₂.translucent q
  step
    | none, _ => ∅
    | some (.inl q), a => (fun p => some (.inl p)) '' M₁.step q a
    | some (.inr q), a => (fun p => some (.inr p)) '' M₂.step q a
  endStep
    | none => .returnTo {some (.inl M₁.start), some (.inr M₂.start)}
    | some (.inl q) => match M₁.endStep q with
      | .returnTo t => .returnTo ((fun p => some (.inl p)) '' t)
      | .accept => .accept
    | some (.inr q) => match M₂.endStep q with
      | .returnTo t => .returnTo ((fun p => some (.inr p)) '' t)
      | .accept => .accept

private def embedLeft {Q₁ Q₂ α : Type*} : NRConfig Q₁ α → NRConfig (Option (Q₁ ⊕ Q₂)) α
  | .running u q v => .running u (some (.inl q)) v
  | .accept => .accept

private def embedRight {Q₁ Q₂ α : Type*} : NRConfig Q₂ α → NRConfig (Option (Q₁ ⊕ Q₂)) α
  | .running u q v => .running u (some (.inr q)) v
  | .accept => .accept

private theorem nrStepsPlus_union_left {Q₁ Q₂ α : Type*}
    (M₁ : TranslucentNFA Q₁ α) (M₂ : TranslucentNFA Q₂ α)
    {u v : List α} {q : Q₁} :
    NRStepsPlus (M₁.union M₂) (.running u (some (.inl q)) v) .accept ↔
      NRStepsPlus M₁ (.running u q v) .accept := by
  constructor
  · intro h
    suffices ∀ c, NRSteps (M₁.union M₂) c .accept →
        ∀ u q v, c = .running u (some (.inl q)) v → NRStepsPlus M₁ (.running u q v) .accept by
      exact this _ h.to_reflTransGen u q v rfl
    intro c hc
    induction hc using Relation.ReflTransGen.head_induction_on with
    | refl => intro _ _ _ h; cases h
    | head hstep _ ih =>
      intro u q v heq; subst heq
      cases hstep with
      | consume _ _ p x a y hx ha hp =>
        obtain ⟨p₀, hp₀, rfl⟩ := hp
        exact Relation.TransGen.head (NRStep.consume u q p₀ x a y hx ha hp₀) (ih _ _ _ rfl)
      | returnEnd _ _ p _ targets hv hend hp =>
        dsimp [TranslucentNFA.union] at hend
        cases hM : M₁.endStep q with
        | accept => rw [hM] at hend; cases hend
        | returnTo t =>
          rw [hM] at hend; cases hend
          obtain ⟨p₀, hp₀, rfl⟩ := hp
          exact Relation.TransGen.head (NRStep.returnEnd u q p₀ v t hv hM hp₀) (ih _ _ _ rfl)
      | acceptEnd _ _ _ hv hend =>
        dsimp [TranslucentNFA.union] at hend
        cases hM : M₁.endStep q with
        | returnTo t => rw [hM] at hend; cases hend
        | accept => exact Relation.TransGen.single (NRStep.acceptEnd u q v hv hM)
  · intro h
    have himp : ∀ c₁ c₂, NRStepsPlus M₁ c₁ c₂ →
        NRStepsPlus (M₁.union M₂) (embedLeft c₁) (embedLeft c₂) := by
      intro c₁ c₂ hrel
      induction hrel with
      | single hstep =>
        apply Relation.TransGen.single
        cases hstep with
        | consume u q p x a y hx ha hp =>
          exact NRStep.consume (M := M₁.union M₂) u (some (Sum.inl q)) (some (Sum.inl p))
            x a y hx ha ⟨p, hp, rfl⟩
        | returnEnd u q p v t hv hend hp =>
          exact NRStep.returnEnd (M := M₁.union M₂) u (some (Sum.inl q)) (some (Sum.inl p)) v
            ((fun s => some (Sum.inl s)) '' t) hv
            (by simp [TranslucentNFA.union, hend]) ⟨p, hp, rfl⟩
        | acceptEnd u q v hv hend =>
          exact NRStep.acceptEnd (M := M₁.union M₂) u (some (Sum.inl q)) v hv
            (by simp [TranslucentNFA.union, hend])
      | tail _ hstep ih =>
        apply Relation.TransGen.tail ih
        cases hstep with
        | consume u q p x a y hx ha hp =>
          exact NRStep.consume (M := M₁.union M₂) u (some (Sum.inl q)) (some (Sum.inl p))
            x a y hx ha ⟨p, hp, rfl⟩
        | returnEnd u q p v t hv hend hp =>
          exact NRStep.returnEnd (M := M₁.union M₂) u (some (Sum.inl q)) (some (Sum.inl p)) v
            ((fun s => some (Sum.inl s)) '' t) hv
            (by simp [TranslucentNFA.union, hend]) ⟨p, hp, rfl⟩
        | acceptEnd u q v hv hend =>
          exact NRStep.acceptEnd (M := M₁.union M₂) u (some (Sum.inl q)) v hv
            (by simp [TranslucentNFA.union, hend])
    exact himp _ _ h

private theorem nrStepsPlus_union_right {Q₁ Q₂ α : Type*}
    (M₁ : TranslucentNFA Q₁ α) (M₂ : TranslucentNFA Q₂ α)
    {u v : List α} {q : Q₂} :
    NRStepsPlus (M₁.union M₂) (.running u (some (.inr q)) v) .accept ↔
      NRStepsPlus M₂ (.running u q v) .accept := by
  constructor
  · intro h
    suffices ∀ c, NRSteps (M₁.union M₂) c .accept →
        ∀ u q v, c = .running u (some (.inr q)) v → NRStepsPlus M₂ (.running u q v) .accept by
      exact this _ h.to_reflTransGen u q v rfl
    intro c hc
    induction hc using Relation.ReflTransGen.head_induction_on with
    | refl => intro _ _ _ h; cases h
    | head hstep _ ih =>
      intro u q v heq; subst heq
      cases hstep with
      | consume _ _ p x a y hx ha hp =>
        obtain ⟨p₀, hp₀, rfl⟩ := hp
        exact Relation.TransGen.head (NRStep.consume u q p₀ x a y hx ha hp₀) (ih _ _ _ rfl)
      | returnEnd _ _ p _ targets hv hend hp =>
        dsimp [TranslucentNFA.union] at hend
        cases hM : M₂.endStep q with
        | accept => rw [hM] at hend; cases hend
        | returnTo t =>
          rw [hM] at hend; cases hend
          obtain ⟨p₀, hp₀, rfl⟩ := hp
          exact Relation.TransGen.head (NRStep.returnEnd u q p₀ v t hv hM hp₀) (ih _ _ _ rfl)
      | acceptEnd _ _ _ hv hend =>
        dsimp [TranslucentNFA.union] at hend
        cases hM : M₂.endStep q with
        | returnTo t => rw [hM] at hend; cases hend
        | accept => exact Relation.TransGen.single (NRStep.acceptEnd u q v hv hM)
  · intro h
    have himp : ∀ c₁ c₂, NRStepsPlus M₂ c₁ c₂ →
        NRStepsPlus (M₁.union M₂) (embedRight c₁) (embedRight c₂) := by
      intro c₁ c₂ hrel
      induction hrel with
      | single hstep =>
        apply Relation.TransGen.single
        cases hstep with
        | consume u q p x a y hx ha hp =>
          exact NRStep.consume (M := M₁.union M₂) u (some (Sum.inr q)) (some (Sum.inr p))
            x a y hx ha ⟨p, hp, rfl⟩
        | returnEnd u q p v t hv hend hp =>
          exact NRStep.returnEnd (M := M₁.union M₂) u (some (Sum.inr q)) (some (Sum.inr p)) v
            ((fun s => some (Sum.inr s)) '' t) hv
            (by simp [TranslucentNFA.union, hend]) ⟨p, hp, rfl⟩
        | acceptEnd u q v hv hend =>
          exact NRStep.acceptEnd (M := M₁.union M₂) u (some (Sum.inr q)) v hv
            (by simp [TranslucentNFA.union, hend])
      | tail _ hstep ih =>
        apply Relation.TransGen.tail ih
        cases hstep with
        | consume u q p x a y hx ha hp =>
          exact NRStep.consume (M := M₁.union M₂) u (some (Sum.inr q)) (some (Sum.inr p))
            x a y hx ha ⟨p, hp, rfl⟩
        | returnEnd u q p v t hv hend hp =>
          exact NRStep.returnEnd (M := M₁.union M₂) u (some (Sum.inr q)) (some (Sum.inr p)) v
            ((fun s => some (Sum.inr s)) '' t) hv
            (by simp [TranslucentNFA.union, hend]) ⟨p, hp, rfl⟩
        | acceptEnd u q v hv hend =>
          exact NRStep.acceptEnd (M := M₁.union M₂) u (some (Sum.inr q)) v hv
            (by simp [TranslucentNFA.union, hend])
    exact himp _ _ h

/-- The union automaton accepts `M₁.nrLanguage + M₂.nrLanguage`. -/
theorem TranslucentNFA.nrLanguage_union {Q₁ : Type u} {Q₂ : Type w} {α : Type v}
    (M₁ : TranslucentNFA Q₁ α) (M₂ : TranslucentNFA Q₂ α) :
    (M₁.union M₂).nrLanguage = M₁.nrLanguage + M₂.nrLanguage := by
  ext w
  simp only [mem_nrLanguage_iff, Language.mem_add]
  change NRStepsPlus (M₁.union M₂) (.running [] none w) .accept ↔ _
  constructor
  · intro h
    rcases transGen_cases_head h with h1 | ⟨c', hc', hrest⟩
    · cases h1 with
      | acceptEnd _ _ _ _ hend => cases hend
    · cases hc' with
      | consume _ _ _ _ a _ _ ha _ => exact absurd (Set.mem_univ a) ha
      | returnEnd _ _ p _ targets _ hend hp =>
        cases hend
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl
        · left
          exact (nrStepsPlus_union_left M₁ M₂).1 (by simpa using hrest)
        · right
          exact (nrStepsPlus_union_right M₁ M₂).1 (by simpa using hrest)
      | acceptEnd _ _ _ _ hend => cases hend
  · rintro (h₁ | h₂)
    · have s1 : NRStep (M₁.union M₂) (.running [] none w)
          (.running [] (some (Sum.inl M₁.start)) w) := by
        simpa using NRStep.returnEnd (M := M₁.union M₂) [] none (some (Sum.inl M₁.start)) w
          {some (Sum.inl M₁.start), some (Sum.inr M₂.start)}
          (fun _ _ => Set.mem_univ _) rfl (Set.mem_insert _ _)
      exact Relation.TransGen.head s1 ((nrStepsPlus_union_left M₁ M₂).2 h₁)
    · have s1 : NRStep (M₁.union M₂) (.running [] none w)
          (.running [] (some (Sum.inr M₂.start)) w) := by
        simpa using NRStep.returnEnd (M := M₁.union M₂) [] none (some (Sum.inr M₂.start)) w
          {some (Sum.inl M₁.start), some (Sum.inr M₂.start)}
          (fun _ _ => Set.mem_univ _) rfl (Set.mem_insert_of_mem _ rfl)
      exact Relation.TransGen.head s1 ((nrStepsPlus_union_right M₁ M₂).2 h₂)

/-- `ℒ(nrNFAwtl)` is closed under union (Mráz & Otto 2023). -/
theorem isNRNFAwtlLanguage_add {α : Type u} {L₁ L₂ : Language α}
    (h₁ : IsNRNFAwtlLanguage L₁) (h₂ : IsNRNFAwtlLanguage L₂) :
    IsNRNFAwtlLanguage (L₁ + L₂) := by
  obtain ⟨Q₁, _, M₁, rfl⟩ := h₁
  obtain ⟨Q₂, _, M₂, rfl⟩ := h₂
  exact ⟨Option (Q₁ ⊕ Q₂), inferInstance, M₁.union M₂, M₁.nrLanguage_union M₂⟩

end

end Papers.arxiv_2606_26683
