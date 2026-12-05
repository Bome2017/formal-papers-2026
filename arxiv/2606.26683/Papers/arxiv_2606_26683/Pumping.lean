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

public import Papers.arxiv_2606_26683.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith

/-!
# Block-Pumping Toolkit for Non-Returning Translucent Automata

This module provides reusable step-indexed reachability (`NRStepN`), contiguous single-letter
consumption chains (`PureLetterChain`), and left-end consumption-with-returns chains
(`LeftBlockChain`) together with their pigeonhole pumping and replayability lemmas for
`TranslucentNFA`. These underpin the non-acceptance arguments in `Complementation.lean`,
`ConcatStarReversal.lean`, and `InverseHom.lean`.

## Main definitions

* `Papers.arxiv_2606_26683.NRStepN`: exact `n`-step non-returning reachability.
* `Papers.arxiv_2606_26683.PureLetterChain`: chain of `k` consecutive reads of a letter `a`
  without skipping any translucent symbols.
* `Papers.arxiv_2606_26683.LeftBlockChain`: chain of `k` reads of a leading letter `a` at the
  left end of the tape, interleaved with return-on-endmarker steps.

## Main results

* `PureLetterChain.pump` and `LeftBlockChain.pump`: if `k ≥ Fintype.card Q`, the consumption
  count can be shortened by `1 ≤ d ≤ Fintype.card Q` while preserving endpoints.
* `extract_pureLetterChain` and `extract_leftBlockChain`: decompose an accepting run on
  `a^m ++ suffix` at the first jump past `a^m` or acceptance.
-/

namespace Papers.arxiv_2606_26683

public section

universe u v

/-- Exact `n`-step non-returning reachability relation in `M`. -/
inductive NRStepN {Q : Type u} {α : Type v} (M : TranslucentNFA Q α) :
    ℕ → NRConfig Q α → NRConfig Q α → Prop where
  /-- Zero steps. -/
  | refl (c : NRConfig Q α) : NRStepN M 0 c c
  /-- Prepend one step to an `n`-step derivation. -/
  | step {n : ℕ} {c₁ c₂ c₃ : NRConfig Q α} (h : NRStep M c₁ c₂) (hrest : NRStepN M n c₂ c₃) :
      NRStepN M (n + 1) c₁ c₃

/-- `NRStepN` implies `NRSteps`. -/
theorem NRStepN.to_nrSteps {Q : Type u} {α : Type v} {M : TranslucentNFA Q α}
    {n : ℕ} {c₁ c₂ : NRConfig Q α} (h : NRStepN M n c₁ c₂) : NRSteps M c₁ c₂ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | step hstep _ ih => exact Relation.ReflTransGen.head hstep ih

/-- Every `NRSteps` derivation has an exact finite step count. -/
theorem exists_nrStepN_of_nrSteps {Q : Type u} {α : Type v} {M : TranslucentNFA Q α}
    {c₁ c₂ : NRConfig Q α} (h : NRSteps M c₁ c₂) : ∃ n, NRStepN M n c₁ c₂ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, NRStepN.refl _⟩
  | head hstep _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, NRStepN.step hstep hn⟩

/-- Every `NRStepsPlus` derivation has an exact positive step count. -/
theorem exists_nrStepN_of_nrStepsPlus {Q : Type u} {α : Type v} {M : TranslucentNFA Q α}
    {c₁ c₂ : NRConfig Q α} (h : NRStepsPlus M c₁ c₂) : ∃ n, 0 < n ∧ NRStepN M n c₁ c₂ := by
  induction h using Relation.TransGen.head_induction_on with
  | single hstep => exact ⟨1, Nat.one_pos, NRStepN.step hstep (NRStepN.refl _)⟩
  | head hstep _ ih =>
    obtain ⟨n, _, hn⟩ := ih
    exact ⟨n + 1, Nat.succ_pos n, NRStepN.step hstep hn⟩

/-- Splitting a list of the form `List.replicate m a ++ suffix` at its first symbol not in `S`
when `a ∈ S`: all `m` copies of `a` belong to the translucent prefix `x`. -/
theorem replicate_prefix_of_first_visible {α : Type v} {S : Set α} {a b : α} {m : ℕ}
    {suffix x y : List α}
    (ha : a ∈ S) (hx : ∀ c ∈ x, c ∈ S) (hb : b ∉ S)
    (heq : List.replicate m a ++ suffix = x ++ b :: y) :
    ∃ x', x = List.replicate m a ++ x' ∧ suffix = x' ++ b :: y := by
  induction m generalizing x with
  | zero => exact ⟨x, by simp, by simpa using heq⟩
  | succ m ih =>
    cases x with
    | nil =>
      simp only [List.replicate_succ, List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact absurd (heq.1 ▸ ha) hb
    | cons c x' =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, hrest⟩ := heq
      obtain ⟨x'', hx'', hsuf⟩ := ih (fun z hz => hx z (List.mem_cons_of_mem _ hz)) hrest
      exact ⟨x'', by rw [List.replicate_succ, List.cons_append, hx''], hsuf⟩

/-! ### Contiguous single-letter consumption chains (`PureLetterChain`) -/

/-- A sequence of `k` consecutive reads of symbol `a` starting in state `q` and ending in state `p`
without skipping any translucent letter. -/
inductive PureLetterChain {Q : Type u} {α : Type v} (M : TranslucentNFA Q α) (a : α) :
    Q → Q → ℕ → Prop where
  /-- Zero reads. -/
  | refl (q : Q) : PureLetterChain M a q q 0
  /-- Read one visible `a` from `q` to `q'`, then continue with `k` reads to `p`. -/
  | step {q q' p : Q} {k : ℕ}
      (ha : a ∉ M.translucent q)
      (hstep : q' ∈ M.step q a)
      (hrest : PureLetterChain M a q' p k) :
      PureLetterChain M a q p (k + 1)

namespace PureLetterChain

variable {Q : Type u} {α : Type v} {M : TranslucentNFA Q α} {a : α}

/-- Transitivity of `PureLetterChain`. -/
theorem trans {q₁ q₂ q₃ : Q} {k₁ k₂ : ℕ}
    (h₁ : PureLetterChain M a q₁ q₂ k₁) (h₂ : PureLetterChain M a q₂ q₃ k₂) :
    PureLetterChain M a q₁ q₃ (k₁ + k₂) := by
  induction h₁ with
  | refl => simpa using h₂
  | step ha hs _ ih =>
    rw [Nat.add_right_comm]
    exact PureLetterChain.step ha hs (ih h₂)

/-- Split a `PureLetterChain` of length `k` at any intermediate position `i ≤ k`. -/
theorem split {q p : Q} {k : ℕ} (h : PureLetterChain M a q p k) :
    ∀ i ≤ k, ∃ r, PureLetterChain M a q r i ∧ PureLetterChain M a r p (k - i) := by
  induction h with
  | refl q =>
    intro i hi
    have hi0 : i = 0 := Nat.le_zero.1 hi
    subst hi0
    exact ⟨q, PureLetterChain.refl q, PureLetterChain.refl q⟩
  | step ha hs hrest ih =>
    intro i hi
    cases i with
    | zero => exact ⟨_, PureLetterChain.refl _, PureLetterChain.step ha hs hrest⟩
    | succ i' =>
      obtain ⟨r, h₁, h₂⟩ := ih i' (Nat.le_of_succ_le_succ hi)
      exact ⟨r, PureLetterChain.step ha hs h₁, by simpa using h₂⟩

/-- Replay a `PureLetterChain` of length `k` on any block `a^m ++ suffix` with `k ≤ m`, keeping
the left-of-head word `u` unchanged. -/
theorem to_nrSteps {q p : Q} {k m : ℕ} (h : PureLetterChain M a q p k)
    (hm : k ≤ m) (u suffix : List α) :
    NRSteps M (.running u q (List.replicate m a ++ suffix))
      (.running u p (List.replicate (m - k) a ++ suffix)) := by
  induction h generalizing m with
  | refl q => simp [Relation.ReflTransGen.refl]
  | @step q₀ q₁ _ _ ha hs hrest ih =>
    cases m with
    | zero => omega
    | succ m' =>
      have h1 : NRStep M (.running u q₀ (List.replicate (m' + 1) a ++ suffix))
          (.running u q₁ (List.replicate m' a ++ suffix)) := by
        simpa [List.replicate_succ] using
          NRStep.consume (M := M) u q₀ q₁ [] a (List.replicate m' a ++ suffix)
            (fun _ h => by cases h) ha hs
      have h2 := ih (Nat.le_of_succ_le_succ hm)
      rw [Nat.succ_sub_succ]
      exact Relation.ReflTransGen.head h1 h2

/-- Pigeonhole pumping for `PureLetterChain`: if `k ≥ Fintype.card Q`, there exists a shorter
chain between the same endpoints with `1 ≤ k - k' ≤ Fintype.card Q`. -/
theorem pump [Fintype Q] {q p : Q} {k : ℕ} (h : PureLetterChain M a q p k)
    (hk : Fintype.card Q ≤ k) :
    ∃ k', k' < k ∧ k - k' ≤ Fintype.card Q ∧ PureLetterChain M a q p k' := by
  classical
  let s : Fin (Fintype.card Q + 1) → Q := fun i =>
    (h.split i.val (Nat.le_trans (Nat.le_of_lt_succ i.isLt) hk)).choose
  have hspec : ∀ i : Fin (Fintype.card Q + 1),
      PureLetterChain M a q (s i) i.val ∧ PureLetterChain M a (s i) p (k - i.val) :=
    fun i => (h.split i.val (Nat.le_trans (Nat.le_of_lt_succ i.isLt) hk)).choose_spec
  have hcard : Fintype.card Q < Fintype.card (Fin (Fintype.card Q + 1)) := by simp
  obtain ⟨i, j, hij, hsij⟩ := Fintype.exists_ne_map_eq_of_card_lt s hcard
  have hord : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (fun heq => hij (Fin.ext heq))
  rcases hord with hlt | hlt
  · refine ⟨i.val + (k - j.val), by omega, by omega, ?_⟩
    exact (hspec i).1.trans (hsij ▸ (hspec j).2)
  · refine ⟨j.val + (k - i.val), by omega, by omega, ?_⟩
    exact (hspec j).1.trans (hsij.symm ▸ (hspec i).2)

end PureLetterChain

/-- Extract the maximal initial `PureLetterChain` from an accepting run starting at
`(u, q, a^m ++ suffix)`: either all `m` copies of `a` are read, or the chain stops at a state `p`
in which `a` is translucent. -/
theorem extract_pureLetterChain {Q : Type u} {α : Type v} {M : TranslucentNFA Q α}
    {a : α} {u suffix : List α} {q : Q} {m : ℕ}
    (hacc : NRStepsPlus M (.running u q (List.replicate m a ++ suffix)) .accept) :
    ∃ k ≤ m, ∃ p : Q,
      PureLetterChain M a q p k ∧
      NRStepsPlus M (.running u p (List.replicate (m - k) a ++ suffix)) .accept ∧
      (k = m ∨ a ∈ M.translucent p) := by
  induction m generalizing q with
  | zero => exact ⟨0, le_rfl, q, PureLetterChain.refl q, hacc, Or.inl rfl⟩
  | succ m ih =>
    by_cases ha : a ∈ M.translucent q
    · exact ⟨0, Nat.zero_le _, q, PureLetterChain.refl q, by simpa using hacc, Or.inr ha⟩
    · obtain ⟨n, hn, hrun⟩ := exists_nrStepN_of_nrStepsPlus hacc
      cases hrun with
      | step hstep hrest =>
        generalize hw : List.replicate (m + 1) a ++ suffix = w at hstep
        cases hstep with
        | consume _ _ q' x b y hx hb hq' =>
          cases x with
          | nil =>
            simp only [List.replicate_succ, List.cons_append, List.nil_append,
              List.cons.injEq] at hw
            obtain ⟨rfl, rfl⟩ := hw
            have hrest' : NRStepsPlus M (.running u q' (List.replicate m a ++ suffix)) .accept :=
              TranslucentNFA.nrSteps_accept_iff_plus.1 (by simpa using hrest.to_nrSteps)
            obtain ⟨k, hkm, p, hchain, hpacc, hterm⟩ := ih hrest'
            refine ⟨k + 1, Nat.succ_le_succ hkm, p, PureLetterChain.step ha hq' hchain, ?_, ?_⟩
            · simpa [Nat.succ_sub_succ] using hpacc
            · rcases hterm with rfl | hta
              · exact Or.inl rfl
              · exact Or.inr hta
          | cons c x' =>
            simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hw
            exact absurd (hw.1 ▸ hx c List.mem_cons_self) ha
        | returnEnd _ _ _ _ _ hv _ _ =>
          exact absurd (hv a (hw ▸ by simp [List.replicate_succ])) ha
        | acceptEnd _ _ _ hv _ =>
          exact absurd (hv a (hw ▸ by simp [List.replicate_succ])) ha

/-! ### Left-end consumption-with-returns chains (`LeftBlockChain`) -/

/-- A sequence of steps starting at the left end `u = []` on `a^m ++ suffix` (where every letter of
`suffix` lies in `S`), performing `k` reads of the leading `a` interleaved with return-on-endmarker
steps (which require `a ∈ τ(q)` and `S ⊆ τ(q)`). -/
inductive LeftBlockChain {Q : Type u} {α : Type v} (M : TranslucentNFA Q α) (a : α) (S : Set α) :
    Q → Q → ℕ → Prop where
  /-- Zero steps. -/
  | refl (q : Q) : LeftBlockChain M a S q q 0
  /-- Read one visible `a` from the left end. -/
  | consume {q q' p : Q} {k : ℕ}
      (ha : a ∉ M.translucent q)
      (hstep : q' ∈ M.step q a)
      (hrest : LeftBlockChain M a S q' p k) :
      LeftBlockChain M a S q p (k + 1)
  /-- Skip the whole tape (`{a} ∪ S ⊆ τ(q)`) to `◁` and return to the left end in `q'`. -/
  | returnEnd {q q' p : Q} {k : ℕ} {targets : Set Q}
      (ha : a ∈ M.translucent q)
      (hS : S ⊆ M.translucent q)
      (hend : M.endStep q = .returnTo targets)
      (hq' : q' ∈ targets)
      (hrest : LeftBlockChain M a S q' p k) :
      LeftBlockChain M a S q p k

namespace LeftBlockChain

variable {Q : Type u} {α : Type v} {M : TranslucentNFA Q α} {a : α} {S : Set α}

/-- Transitivity of `LeftBlockChain`. -/
theorem trans {q₁ q₂ q₃ : Q} {k₁ k₂ : ℕ}
    (h₁ : LeftBlockChain M a S q₁ q₂ k₁) (h₂ : LeftBlockChain M a S q₂ q₃ k₂) :
    LeftBlockChain M a S q₁ q₃ (k₁ + k₂) := by
  induction h₁ with
  | refl => simpa using h₂
  | consume ha hs _ ih =>
    rw [Nat.add_right_comm]
    exact LeftBlockChain.consume ha hs (ih h₂)
  | returnEnd ha hS hend hq' _ ih =>
    exact LeftBlockChain.returnEnd ha hS hend hq' (ih h₂)

/-- Split a `LeftBlockChain` of consumption count `k` at any intermediate count `i ≤ k`. -/
theorem split {q p : Q} {k : ℕ} (h : LeftBlockChain M a S q p k) :
    ∀ i ≤ k, ∃ r, LeftBlockChain M a S q r i ∧ LeftBlockChain M a S r p (k - i) := by
  induction h with
  | refl q =>
    intro i hi
    have hi0 : i = 0 := Nat.le_zero.1 hi
    subst hi0
    exact ⟨q, LeftBlockChain.refl q, LeftBlockChain.refl q⟩
  | consume ha hs hrest ih =>
    intro i hi
    cases i with
    | zero => exact ⟨_, LeftBlockChain.refl _, LeftBlockChain.consume ha hs hrest⟩
    | succ i' =>
      obtain ⟨r, h₁, h₂⟩ := ih i' (Nat.le_of_succ_le_succ hi)
      exact ⟨r, LeftBlockChain.consume ha hs h₁, by simpa using h₂⟩
  | returnEnd ha hS hend hq' hrest ih =>
    intro i hi
    obtain ⟨r, h₁, h₂⟩ := ih i hi
    exact ⟨r, LeftBlockChain.returnEnd ha hS hend hq' h₁, h₂⟩

/-- Replay a `LeftBlockChain` of consumption count `k` on any word `a^m ++ suffix` with `k ≤ m`
and every letter of `suffix` in `S`. -/
theorem to_nrSteps {q p : Q} {k m : ℕ} (h : LeftBlockChain M a S q p k)
    (hm : k ≤ m) {suffix : List α} (hsuf : ∀ c ∈ suffix, c ∈ S) :
    NRSteps M (.running [] q (List.replicate m a ++ suffix))
      (.running [] p (List.replicate (m - k) a ++ suffix)) := by
  induction h generalizing m with
  | refl q => simp [Relation.ReflTransGen.refl]
  | @consume q₀ q₁ _ _ ha hs hrest ih =>
    cases m with
    | zero => omega
    | succ m' =>
      have h1 : NRStep M (.running [] q₀ (List.replicate (m' + 1) a ++ suffix))
          (.running [] q₁ (List.replicate m' a ++ suffix)) := by
        simpa [List.replicate_succ] using
          NRStep.consume (M := M) [] q₀ q₁ [] a (List.replicate m' a ++ suffix)
            (fun _ h => by cases h) ha hs
      rw [Nat.succ_sub_succ]
      exact Relation.ReflTransGen.head h1 (ih (Nat.le_of_succ_le_succ hm))
  | @returnEnd q₀ q₁ _ _ targets ha hS hend hq' hrest ih =>
    have hv : ∀ c ∈ List.replicate m a ++ suffix, c ∈ M.translucent q₀ := by
      intro c hc
      simp only [List.mem_append, List.mem_replicate] at hc
      rcases hc with ⟨_, rfl⟩ | hc
      · exact ha
      · exact hS (hsuf c hc)
    have h1 : NRStep M (.running [] q₀ (List.replicate m a ++ suffix))
        (.running [] q₁ (List.replicate m a ++ suffix)) := by
      simpa using NRStep.returnEnd (M := M) [] q₀ q₁ (List.replicate m a ++ suffix) targets
        hv hend hq'
    exact Relation.ReflTransGen.head h1 (ih hm)

/-- Pigeonhole pumping for `LeftBlockChain`: if `k ≥ Fintype.card Q`, there exists a shorter
chain between the same endpoints with `1 ≤ k - k' ≤ Fintype.card Q`. -/
theorem pump [Fintype Q] {q p : Q} {k : ℕ} (h : LeftBlockChain M a S q p k)
    (hk : Fintype.card Q ≤ k) :
    ∃ k', k' < k ∧ k - k' ≤ Fintype.card Q ∧ LeftBlockChain M a S q p k' := by
  classical
  let s : Fin (Fintype.card Q + 1) → Q := fun i =>
    (h.split i.val (Nat.le_trans (Nat.le_of_lt_succ i.isLt) hk)).choose
  have hspec : ∀ i : Fin (Fintype.card Q + 1),
      LeftBlockChain M a S q (s i) i.val ∧ LeftBlockChain M a S (s i) p (k - i.val) :=
    fun i => (h.split i.val (Nat.le_trans (Nat.le_of_lt_succ i.isLt) hk)).choose_spec
  have hcard : Fintype.card Q < Fintype.card (Fin (Fintype.card Q + 1)) := by simp
  obtain ⟨i, j, hij, hsij⟩ := Fintype.exists_ne_map_eq_of_card_lt s hcard
  have hord : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (fun heq => hij (Fin.ext heq))
  rcases hord with hlt | hlt
  · refine ⟨i.val + (k - j.val), by omega, by omega, ?_⟩
    exact (hspec i).1.trans (hsij ▸ (hspec j).2)
  · refine ⟨j.val + (k - i.val), by omega, by omega, ?_⟩
    exact (hspec j).1.trans (hsij.symm ▸ (hspec i).2)

end LeftBlockChain

/-- Extract the maximal `LeftBlockChain` from an accepting run starting at
`([], q, a^m ++ suffix)`, where `S` is the exact set of letters appearing in `suffix`.
The extraction stops when either:
1. all `m` copies of `a` are consumed (`k = m`),
2. the next step accepts on `◁` (so `a ∈ τ(p)` and `S ⊆ τ(p)`), or
3. the next step jumps over `a^(m - k)` into `suffix` (so `a ∈ τ(p)` and some letter `b ∈ suffix`
   is consumed after skipping `a^(m - k) ++ x'`). -/
theorem extract_leftBlockChain {Q : Type u} {α : Type v} {M : TranslucentNFA Q α}
    {a : α} {S : Set α} {suffix : List α} {q : Q} {m : ℕ}
    (hS_eq : ∀ c, c ∈ S ↔ c ∈ suffix)
    (hacc : NRStepsPlus M (.running [] q (List.replicate m a ++ suffix)) .accept) :
    ∃ k ≤ m, ∃ p : Q,
      LeftBlockChain M a S q p k ∧
      (k = m ∧ NRStepsPlus M (.running [] p suffix) .accept ∨
       (k < m ∧ a ∈ M.translucent p ∧ S ⊆ M.translucent p ∧ M.endStep p = .accept) ∨
       (k < m ∧ a ∈ M.translucent p ∧ ∃ (p' : Q) (x' y : List α) (b : α),
         suffix = x' ++ b :: y ∧
         (∀ c ∈ x', c ∈ M.translucent p) ∧
         b ∉ M.translucent p ∧
         p' ∈ M.step p b ∧
         NRStepsPlus M (.running (List.replicate (m - k) a ++ x') p' y) .accept)) := by
  obtain ⟨n, hn, hrun⟩ := exists_nrStepN_of_nrStepsPlus hacc
  clear hacc
  induction n generalizing q m with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero =>
      exact ⟨0, le_rfl, q, LeftBlockChain.refl q,
        Or.inl ⟨rfl, TranslucentNFA.nrSteps_accept_iff_plus.1 (by simpa using hrun.to_nrSteps)⟩⟩
    | succ m' =>
      cases hrun with
      | step hstep hrest =>
        generalize hw : List.replicate (m' + 1) a ++ suffix = w at hstep
        cases hstep with
        | consume _ _ q' x b y hx hb hq' =>
          by_cases ha : a ∈ M.translucent q
          · obtain ⟨x', rfl, hsuf⟩ := replicate_prefix_of_first_visible ha hx hb hw
            refine ⟨0, Nat.zero_le _, q, LeftBlockChain.refl q,
              Or.inr (Or.inr ⟨Nat.succ_pos m', ha, q', x', y, b, hsuf,
                fun c hc => hx c (by simp [hc]), hb, hq', ?_⟩)⟩
            have hrest' : NRSteps M (.running (List.replicate (m' + 1) a ++ x') q' y) .accept := by
              simpa using hrest.to_nrSteps
            exact TranslucentNFA.nrSteps_accept_iff_plus.1 hrest'
          · cases x with
            | nil =>
              simp only [List.replicate_succ, List.cons_append, List.nil_append,
                List.cons.injEq] at hw
              obtain ⟨rfl, rfl⟩ := hw
              have hrest' : NRStepN M n (.running [] q' (List.replicate m' a ++ suffix)) .accept :=
                by simpa using hrest
              have hpos : 0 < n := by
                cases hrest' with
                | step _ _ => exact Nat.succ_pos _
              obtain ⟨k, hkm, p, hchain, hcase⟩ := ih hpos hrest'
              refine ⟨k + 1, Nat.succ_le_succ hkm, p, LeftBlockChain.consume ha hq' hchain, ?_⟩
              rcases hcase with ⟨rfl, hpacc⟩ | ⟨hkl, hta, hS, hend⟩ |
                ⟨hkl, hta, p', x', y', b', hsuf, hx', hb', hp', hpacc⟩
              · exact Or.inl ⟨rfl, hpacc⟩
              · exact Or.inr (Or.inl ⟨Nat.succ_lt_succ hkl, hta, hS, hend⟩)
              · exact Or.inr (Or.inr ⟨Nat.succ_lt_succ hkl, hta, p', x', y', b', hsuf, hx', hb',
                  hp', by simpa [Nat.succ_sub_succ] using hpacc⟩)
            | cons c x' =>
              simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hw
              exact absurd (hw.1 ▸ hx c List.mem_cons_self) ha
        | returnEnd _ _ q' _ targets hv hend hq' =>
          have ha : a ∈ M.translucent q := hv a (hw ▸ by simp [List.replicate_succ])
          have hS : S ⊆ M.translucent q := fun c hc =>
            hv c (hw ▸ List.mem_append_right _ ((hS_eq c).1 hc))
          have hrest' :
              NRStepN M n (.running [] q' (List.replicate (m' + 1) a ++ suffix)) .accept :=
            by simpa [hw] using hrest
          have hpos : 0 < n := by
            cases hrest' with
            | step _ _ => exact Nat.succ_pos _
          obtain ⟨k, hkm, p, hchain, hcase⟩ := ih hpos hrest'
          exact ⟨k, hkm, p, LeftBlockChain.returnEnd ha hS hend hq' hchain, hcase⟩
        | acceptEnd _ _ _ hv hend =>
          have ha : a ∈ M.translucent q := hv a (hw ▸ by simp [List.replicate_succ])
          have hS : S ⊆ M.translucent q := fun c hc =>
            hv c (hw ▸ List.mem_append_right _ ((hS_eq c).1 hc))
          exact ⟨0, Nat.zero_le _, q, LeftBlockChain.refl q,
            Or.inr (Or.inl ⟨Nat.succ_pos m', ha, hS, hend⟩)⟩

end

end Papers.arxiv_2606_26683
