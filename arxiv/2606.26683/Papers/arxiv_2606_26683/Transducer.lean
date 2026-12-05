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

public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Option
public import Papers.arxiv_2606_26683.Defs

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith

/-!
# Iterated Uniform Finite-State Transducers and Sweep-Bounded Simulation

This module formalizes nondeterministic iterated uniform finite-state transducers (`NIUFST`),
Proposition 11 (`prop:it-trans`) simulating a `k`-sweep `nrNFAwtl` (or `nrDFAwtl`) by a
`k`-sweep `NIUFST` (or `DIUFST`), and the unconditional proof of the regularity theorem of
Kutrib, Malcher, Mereghetti, and Palano (2022): every `k`-sweep `NIUFST` (and hence every
`k`-sweep `nrNFAwtl`) accepts a regular language, constructively realized by an explicit finite
`NFA`.

## Main definitions

* `Papers.arxiv_2606_26683.NIUFST`: nondeterministic iterated uniform finite-state transducer.
* `Papers.arxiv_2606_26683.NIUFST.IsDeterministic`: determinism (`DIUFST`).
* `Papers.arxiv_2606_26683.NIUFST.AcceptsInSweeps`, `NIUFST.language`,
  `NIUFST.MakesAtMostSweeps`: multi-sweep transducer semantics.
* `Papers.arxiv_2606_26683.TransOut`: output alphabet `Σ ∪ {◁, ␣}` for the simulation.
* `Papers.arxiv_2606_26683.TranslucentNFA.toNIUFST`: the `k`-sweep transducer construction
  from Proposition 11 (`prop:it-trans`).
* `Papers.arxiv_2606_26683.NIUFST.toExactSweepsNFA`: explicit finite `NFA` recognizing the
  words accepted by `T` in exactly `m + 1` sweeps.

## Main results

* `exists_niufst_of_nrnfawtl_bounded_sweeps`: **Proposition 11** (`prop:it-trans`).
* `exists_diufst_of_nrdfawtl_bounded_sweeps`: deterministic companion of Proposition 11.
* `NIUFST.toExactSweepsNFA_accepts`: exact NFA simulation of `(m + 1)`-sweep `NIUFST` runs.
* `niufst_bounded_sweeps_isRegular`: every `k`-sweep `NIUFST` accepts a regular language.
* `nrnfawtl_bounded_sweeps_isRegular`: every `k`-sweep `nrNFAwtl` accepts a regular language.
-/

namespace Papers.arxiv_2606_26683

public section

universe u v w

/-- A nondeterministic iterated uniform finite-state transducer (`NIUFST`)
`T = ⟨Q, Σ, Δ, q₀, ◁, δ, F⟩`: sweep 1 scans input symbols from `α` via `stepIn` followed by the
endmarker `endmarker : Δ` via `stepOut`, and each subsequent sweep scans the previous sweep's
output word in `Δ*` via `stepOut`. -/
@[ext]
structure NIUFST (Q : Type u) (α : Type v) (Δ : Type w) where
  /-- Initial state `q₀ ∈ Q`. -/
  start : Q
  /-- Endmarker symbol `◁ ∈ Δ`. -/
  endmarker : Δ
  /-- Accepting state set `F ⊆ Q`. -/
  accept : Set Q
  /-- Transition relation on input symbols `α` (used on sweep 1). -/
  stepIn : Q → α → Set (Q × Δ)
  /-- Transition relation on output/endmarker symbols `Δ`. -/
  stepOut : Q → Δ → Set (Q × Δ)

namespace NIUFST

variable {Q : Type u} {α : Type v} {Δ : Type w}

/-- An `NIUFST` is deterministic (`DIUFST`) when every transition set has at most `1` element. -/
def IsDeterministic (T : NIUFST Q α Δ) : Prop :=
  (∀ q a, (T.stepIn q a).Subsingleton) ∧ (∀ q d, (T.stepOut q d).Subsingleton)

/-- Characterization of `NIUFST.IsDeterministic`. -/
theorem isDeterministic_iff {T : NIUFST Q α Δ} :
    T.IsDeterministic ↔
      (∀ q a, (T.stepIn q a).Subsingleton) ∧ (∀ q d, (T.stepOut q d).Subsingleton) :=
  Iff.rfl

/-- One-pass transduction on an input word `w : List α` using `stepIn`. -/
inductive SweepIn (T : NIUFST Q α Δ) : Q → List α → Q → List Δ → Prop where
  /-- Empty word. -/
  | nil (q : Q) : SweepIn T q [] q []
  /-- Read one input symbol `a`, emit `d`, and continue. -/
  | cons {q q' p : Q} {a : α} {d : Δ} {w : List α} {out : List Δ}
      (h : (q', d) ∈ T.stepIn q a) (hrest : SweepIn T q' w p out) :
      SweepIn T q (a :: w) p (d :: out)

/-- One-pass transduction on a tape word `u : List Δ` using `stepOut`. -/
inductive SweepOut (T : NIUFST Q α Δ) : Q → List Δ → Q → List Δ → Prop where
  /-- Empty word. -/
  | nil (q : Q) : SweepOut T q [] q []
  /-- Read one symbol `d`, emit `d'`, and continue. -/
  | cons {q q' p : Q} {d d' : Δ} {u out : List Δ}
      (h : (q', d') ∈ T.stepOut q d) (hrest : SweepOut T q' u p out) :
      SweepOut T q (d :: u) p (d' :: out)

/-- A complete first sweep of `T` on `w ◁`, starting in `q`, ending in `p`, and emitting `out`. -/
def FirstSweep (T : NIUFST Q α Δ) (q : Q) (w : List α) (p : Q) (out : List Δ) : Prop :=
  ∃ q_mid out_w d_end,
    T.SweepIn q w q_mid out_w ∧ (p, d_end) ∈ T.stepOut q_mid T.endmarker ∧
      out = out_w ++ [d_end]

/-- `r` consecutive subsequent sweeps of `T` on words in `Δ*`, halting early if an accepting state
is entered at the end of a sweep. -/
inductive IterSweep (T : NIUFST Q α Δ) : ℕ → Q → List Δ → Q → List Δ → Prop where
  /-- Zero additional sweeps. -/
  | zero (q : Q) (u : List Δ) : IterSweep T 0 q u q u
  /-- If `q ∉ F`, perform one complete sweep and continue for `r` more sweeps. -/
  | succ {r : ℕ} {q q' p : Q} {u u' v : List Δ}
      (hna : q ∉ T.accept)
      (hs : T.SweepOut q u q' u')
      (hrest : IterSweep T r q' u' p v) :
      IterSweep T (r + 1) q u p v

/-- `T` accepts `w` in `r + 1` sweeps (1 first sweep plus `r` subsequent sweeps) if the final
sweep ends in `T.accept` and no earlier sweep ended in `T.accept`. -/
def AcceptsInSweeps (T : NIUFST Q α Δ) (r : ℕ) (w : List α) : Prop :=
  ∃ q₁ out₁ q_f out_f,
    T.FirstSweep T.start w q₁ out₁ ∧ T.IterSweep r q₁ out₁ q_f out_f ∧ q_f ∈ T.accept

/-- Characterization of `NIUFST.AcceptsInSweeps`. -/
theorem acceptsInSweeps_iff {T : NIUFST Q α Δ} {r : ℕ} {w : List α} :
    T.AcceptsInSweeps r w ↔
      ∃ q₁ out₁ q_f out_f,
        T.FirstSweep T.start w q₁ out₁ ∧ T.IterSweep r q₁ out₁ q_f out_f ∧ q_f ∈ T.accept :=
  Iff.rfl

/-- The language accepted by an `NIUFST` `T`. -/
def language (T : NIUFST Q α Δ) : Language α :=
  { w | ∃ r : ℕ, T.AcceptsInSweeps r w }

/-- Membership characterization of `NIUFST.language`. -/
theorem mem_language_iff {T : NIUFST Q α Δ} {w : List α} :
    w ∈ T.language ↔ ∃ r : ℕ, T.AcceptsInSweeps r w :=
  Iff.rfl

/-- `T` makes at most `k` sweeps if every computation from `w ◁` performs at most `k - 1`
subsequent sweeps (i.e., `r < k` additional sweeps after the first sweep). -/
def MakesAtMostSweeps (T : NIUFST Q α Δ) (k : ℕ) : Prop :=
  ∀ (w : List α) (r : ℕ) (q₁ q₂ : Q) (out₁ out₂ : List Δ),
    T.FirstSweep T.start w q₁ out₁ → T.IterSweep r q₁ out₁ q₂ out₂ → r < k

/-- Characterization of `NIUFST.MakesAtMostSweeps`. -/
theorem makesAtMostSweeps_iff {T : NIUFST Q α Δ} {k : ℕ} :
    T.MakesAtMostSweeps k ↔
      ∀ (w : List α) (r : ℕ) (q₁ q₂ : Q) (out₁ out₂ : List Δ),
        T.FirstSweep T.start w q₁ out₁ → T.IterSweep r q₁ out₁ q₂ out₂ → r < k :=
  Iff.rfl

/-- `SweepOut` appends across concatenated tape words. -/
theorem SweepOut.append {T : NIUFST Q α Δ} {q₁ q₂ q₃ : Q} {u₁ u₂ v₁ v₂ : List Δ}
    (h₁ : T.SweepOut q₁ u₁ q₂ v₁) (h₂ : T.SweepOut q₂ u₂ q₃ v₂) :
    T.SweepOut q₁ (u₁ ++ u₂) q₃ (v₁ ++ v₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hs _ ih => exact SweepOut.cons hs (ih h₂)

/-- `SweepOut` splits across concatenated tape words. -/
theorem SweepOut.split_append {T : NIUFST Q α Δ} {q p : Q} {u₁ u₂ v : List Δ}
    (h : T.SweepOut q (u₁ ++ u₂) p v) :
    ∃ q_mid v₁ v₂, v = v₁ ++ v₂ ∧ T.SweepOut q u₁ q_mid v₁ ∧ T.SweepOut q_mid u₂ p v₂ := by
  induction u₁ generalizing q v with
  | nil => exact ⟨q, [], v, rfl, SweepOut.nil q, h⟩
  | cons d ds ih =>
    cases h with
    | cons hs hrest =>
      obtain ⟨q_mid, v₁, v₂, rfl, h1, h2⟩ := ih hrest
      exact ⟨q_mid, _ :: v₁, v₂, rfl, SweepOut.cons hs h1, h2⟩

/-- `SweepOut` is length-preserving. -/
theorem SweepOut.length_eq {T : NIUFST Q α Δ} {q p : Q} {u v : List Δ}
    (h : T.SweepOut q u p v) : v.length = u.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- `SweepIn` is length-preserving. -/
theorem SweepIn.length_eq {T : NIUFST Q α Δ} {q p : Q} {w : List α} {v : List Δ}
    (h : T.SweepIn q w p v) : v.length = w.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

end NIUFST

/-! ### Proposition 11 (`prop:it-trans`): Simulating a `k`-sweep `nrNFAwtl` by an `NIUFST` -/

/-- Output alphabet `Δ = α ∪ {◁, ␣}` for the transducer simulation in Proposition 11. -/
inductive TransOut (α : Type v) : Type v where
  /-- An original input symbol `a ∈ α`. -/
  | letter (a : α)
  /-- Blank symbol `␣` replacing a previously consumed input letter. -/
  | blank
  /-- Right endmarker `◁`. -/
  | endmarker
  deriving DecidableEq

/-- `Fintype` instance for `TransOut α` whenever `α` is finite. -/
instance instFintypeTransOut {α : Type v} [Fintype α] : Fintype (TransOut α) :=
  Fintype.ofEquiv (Option (Option α))
    { toFun := fun
        | none => .endmarker
        | some none => .blank
        | some (some a) => .letter a
      invFun := fun
        | .endmarker => none
        | .blank => some none
        | .letter a => some (some a)
      left_inv := fun x => by cases x with | none => rfl | some y => cases y <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Erase all blanks (and endmarkers) from a `TransOut α` word to recover the active tape of `M`. -/
def eraseBlanks {α : Type v} : List (TransOut α) → List α
  | [] => []
  | .letter a :: xs => a :: eraseBlanks xs
  | .blank :: xs => eraseBlanks xs
  | .endmarker :: xs => eraseBlanks xs

/-- `eraseBlanks` distributes over list append. -/
theorem eraseBlanks_append {α : Type v} (u v : List (TransOut α)) :
    eraseBlanks (u ++ v) = eraseBlanks u ++ eraseBlanks v := by
  induction u with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [eraseBlanks, ih]

/-- `eraseBlanks` is left-inverse to `List.map TransOut.letter`. -/
theorem eraseBlanks_map_letter {α : Type v} (w : List α) :
    eraseBlanks (w.map TransOut.letter) = w := by
  induction w with
  | nil => rfl
  | cons a ws ih => simp [eraseBlanks, ih]

namespace TranslucentNFA

variable {Q : Type u} {α : Type v}

/-- The `k`-sweep `NIUFST` simulating an `nrNFAwtl` `M` for at most `k` sweeps (`hk : 1 ≤ k`),
as constructed in Proposition 11 (`prop:it-trans`) of `arXiv:2606.26683`.
States are `(Q × Fin k) ⊕ Unit`, where `Sum.inl (q, i)` represents `q_{i+1}` during sweep `i + 1`
and `Sum.inr ()` is the accepting state `s_+`. -/
def toNIUFST (M : TranslucentNFA Q α) (k : ℕ) (hk : 1 ≤ k) :
    NIUFST ((Q × Fin k) ⊕ Unit) α (TransOut α) where
  start := Sum.inl (M.start, ⟨0, hk⟩)
  endmarker := .endmarker
  accept := {Sum.inr ()}
  stepOut s d :=
    match s, d with
    | Sum.inr (), _ => ∅
    | Sum.inl (q, i), .blank => {(Sum.inl (q, i), .blank)}
    | Sum.inl (q, i), .letter x =>
      { p | (x ∈ M.translucent q ∧ p = (Sum.inl (q, i), .letter x)) ∨
            (x ∉ M.translucent q ∧ ∃ q' ∈ M.step q x, p = (Sum.inl (q', i), .blank)) }
    | Sum.inl (q, i), .endmarker =>
      { p | (∃ (targets : Set Q) (q' : Q) (hi : i.val + 1 < k),
              M.endStep q = .returnTo targets ∧ q' ∈ targets ∧
              p = (Sum.inl (q', ⟨i.val + 1, hi⟩), .endmarker)) ∨
            (M.endStep q = .accept ∧ p = (Sum.inr (), .endmarker)) }
  stepIn s a :=
    match s with
    | Sum.inr () => ∅
    | Sum.inl (q, i) =>
      { p | (a ∈ M.translucent q ∧ p = (Sum.inl (q, i), .letter a)) ∨
            (a ∉ M.translucent q ∧ ∃ q' ∈ M.step q a, p = (Sum.inl (q', i), .blank)) }

/-- Accepting-state membership for `M.toNIUFST`. -/
theorem mem_toNIUFST_accept_iff (M : TranslucentNFA Q α) (k : ℕ) (hk : 1 ≤ k)
    {s : (Q × Fin k) ⊕ Unit} :
    s ∈ (M.toNIUFST k hk).accept ↔ s = Sum.inr () :=
  Iff.rfl

/-- Input transition membership of `M.toNIUFST` from the accepting state `Sum.inr ()`. -/
theorem mem_toNIUFST_stepIn_inr_iff (M : TranslucentNFA Q α) (k : ℕ) (hk : 1 ≤ k) (a : α)
    (p : ((Q × Fin k) ⊕ Unit) × TransOut α) :
    p ∈ (M.toNIUFST k hk).stepIn (Sum.inr ()) a ↔ False :=
  Iff.rfl

/-- Input transition membership of `M.toNIUFST` from a running state `Sum.inl (q, i)`. -/
theorem mem_toNIUFST_stepIn_inl_iff (M : TranslucentNFA Q α) (k : ℕ) (hk : 1 ≤ k)
    (q : Q) (i : Fin k) (a : α) (p : ((Q × Fin k) ⊕ Unit) × TransOut α) :
    p ∈ (M.toNIUFST k hk).stepIn (Sum.inl (q, i)) a ↔
      (a ∈ M.translucent q ∧ p = (Sum.inl (q, i), .letter a)) ∨
      (a ∉ M.translucent q ∧ ∃ q' ∈ M.step q a, p = (Sum.inl (q', i), .blank)) :=
  Iff.rfl

/-- Tape transition membership of `M.toNIUFST` from the accepting state `Sum.inr ()`. -/
theorem mem_toNIUFST_stepOut_inr_iff (M : TranslucentNFA Q α) (k : ℕ) (hk : 1 ≤ k)
    (d : TransOut α) (p : ((Q × Fin k) ⊕ Unit) × TransOut α) :
    p ∈ (M.toNIUFST k hk).stepOut (Sum.inr ()) d ↔ False :=
  Iff.rfl

/-- Tape transition membership of `M.toNIUFST` on `.blank`. -/
theorem mem_toNIUFST_stepOut_blank_iff (M : TranslucentNFA Q α) (k : ℕ) (hk : 1 ≤ k)
    (q : Q) (i : Fin k) (p : ((Q × Fin k) ⊕ Unit) × TransOut α) :
    p ∈ (M.toNIUFST k hk).stepOut (Sum.inl (q, i)) .blank ↔ p = (Sum.inl (q, i), .blank) :=
  Iff.rfl

/-- Tape transition membership of `M.toNIUFST` on `.letter x`. -/
theorem mem_toNIUFST_stepOut_letter_iff (M : TranslucentNFA Q α) (k : ℕ) (hk : 1 ≤ k)
    (q : Q) (i : Fin k) (x : α) (p : ((Q × Fin k) ⊕ Unit) × TransOut α) :
    p ∈ (M.toNIUFST k hk).stepOut (Sum.inl (q, i)) (.letter x) ↔
      (x ∈ M.translucent q ∧ p = (Sum.inl (q, i), .letter x)) ∨
      (x ∉ M.translucent q ∧ ∃ q' ∈ M.step q x, p = (Sum.inl (q', i), .blank)) :=
  Iff.rfl

/-- Tape transition membership of `M.toNIUFST` on `.endmarker`. -/
theorem mem_toNIUFST_stepOut_endmarker_iff (M : TranslucentNFA Q α) (k : ℕ) (hk : 1 ≤ k)
    (q : Q) (i : Fin k) (p : ((Q × Fin k) ⊕ Unit) × TransOut α) :
    p ∈ (M.toNIUFST k hk).stepOut (Sum.inl (q, i)) .endmarker ↔
      (∃ (targets : Set Q) (q' : Q) (hi : i.val + 1 < k),
        M.endStep q = .returnTo targets ∧ q' ∈ targets ∧
        p = (Sum.inl (q', ⟨i.val + 1, hi⟩), .endmarker)) ∨
      (M.endStep q = .accept ∧ p = (Sum.inr (), .endmarker)) :=
  Iff.rfl

/-- `toNIUFST` preserves determinism: if `M` is an `nrDFAwtl`, `M.toNIUFST k hk` is a `DIUFST`. -/
theorem isDeterministic_toNIUFST {M : TranslucentNFA Q α} (hdet : M.IsDeterministic)
    (k : ℕ) (hk : 1 ≤ k) : (M.toNIUFST k hk).IsDeterministic := by
  rw [TranslucentNFA.isDeterministic_iff] at hdet
  rw [NIUFST.isDeterministic_iff]
  have hletter : ∀ (q : Q) (i : Fin k) (x : α),
      ({ p : ((Q × Fin k) ⊕ Unit) × TransOut α |
          (x ∈ M.translucent q ∧ p = (Sum.inl (q, i), .letter x)) ∨
          (x ∉ M.translucent q ∧
            ∃ q' ∈ M.step q x, p = (Sum.inl (q', i), .blank)) }).Subsingleton := by
    intro q i x p₁ hp₁ p₂ hp₂
    rcases hp₁ with ⟨ht₁, rfl⟩ | ⟨hn₁, q₁, hq₁, rfl⟩
    · rcases hp₂ with ⟨_, rfl⟩ | ⟨hn₂, _⟩
      · rfl
      · exact absurd ht₁ hn₂
    · rcases hp₂ with ⟨ht₂, _⟩ | ⟨_, q₂, hq₂, rfl⟩
      · exact absurd ht₂ hn₁
      · have heq : q₁ = q₂ := hdet.1 q x hq₁ hq₂
        subst heq; rfl
  constructor
  · intro s a
    cases s with
    | inr u => exact Set.subsingleton_empty
    | inl qi => exact hletter qi.1 qi.2 a
  · intro s d
    cases s with
    | inr u => exact Set.subsingleton_empty
    | inl qi =>
      rcases qi with ⟨q, i⟩
      cases d with
      | blank => exact Set.subsingleton_singleton
      | letter x => exact hletter q i x
      | endmarker =>
        intro p₁ hp₁ p₂ hp₂
        rcases hp₁ with ⟨t₁, q₁, hi₁, hend₁, hq₁, rfl⟩ | ⟨hend₁, rfl⟩
        · rcases hp₂ with ⟨t₂, q₂, hi₂, hend₂, hq₂, rfl⟩ | ⟨hend₂, rfl⟩
          · rw [hend₁] at hend₂; cases hend₂
            have hsub := hdet.2 q
            rw [hend₁] at hsub
            have heq : q₁ = q₂ := hsub hq₁ hq₂
            subst heq; rfl
          · rw [hend₁] at hend₂; cases hend₂
        · rcases hp₂ with ⟨_, _, _, hend₂, _, _⟩ | ⟨_, rfl⟩
          · rw [hend₁] at hend₂; cases hend₂
          · rfl

private theorem sweepIn_eq_sweepOut_map {M : TranslucentNFA Q α} {k : ℕ} {hk : 1 ≤ k}
    {s p : (Q × Fin k) ⊕ Unit} {w : List α} {out : List (TransOut α)} :
    (M.toNIUFST k hk).SweepIn s w p out ↔
      (M.toNIUFST k hk).SweepOut s (w.map TransOut.letter) p out := by
  have hstep_eq : ∀ (x : (Q × Fin k) ⊕ Unit) (a : α),
      (M.toNIUFST k hk).stepIn x a = (M.toNIUFST k hk).stepOut x (.letter a) := by
    intro x a; cases x with | inl qi => rfl | inr u => rfl
  constructor
  · intro h
    induction h with
    | nil q => exact NIUFST.SweepOut.nil q
    | cons hs _ ih => exact NIUFST.SweepOut.cons (hstep_eq _ _ ▸ hs) ih
  · intro h
    induction w generalizing s out with
    | nil =>
      cases h with
      | nil => exact NIUFST.SweepIn.nil _
    | cons a ws ih =>
      cases h with
      | cons hs hrest => exact NIUFST.SweepIn.cons ((hstep_eq _ _).symm ▸ hs) (ih hrest)

/-- Scanning a body without endmarkers in `M.toNIUFST` keeps the sweep index `i` constant,
emits no endmarkers, and corresponds to a zero-return segment of `M`. -/
private theorem toNIUFST_sweepOut_body_forward {M : TranslucentNFA Q α} {k : ℕ} {hk : 1 ≤ k}
    {q : Q} {i : Fin k} {p : (Q × Fin k) ⊕ Unit} {w w' : List (TransOut α)}
    (hno : ∀ c ∈ w, c ≠ .endmarker)
    (hs : (M.toNIUFST k hk).SweepOut (Sum.inl (q, i)) w p w') :
    ∀ (u x : List α), (∀ c ∈ x, c ∈ M.translucent q) →
      ∃ (q_f : Q) (v₁ v₂ : List α),
        p = Sum.inl (q_f, i) ∧
        (∀ c ∈ w', c ≠ .endmarker) ∧
        x ++ eraseBlanks w' = v₁ ++ v₂ ∧
        (∀ c ∈ v₂, c ∈ M.translucent q_f) ∧
        NRReachReturns M 0 (.running u q (x ++ eraseBlanks w)) (.running (u ++ v₁) q_f v₂) := by
  induction w generalizing q w' with
  | nil =>
    cases hs with
    | nil =>
      intro u x hx
      refine ⟨q, [], x, rfl, (fun _ h => by cases h), by simp [eraseBlanks], hx, ?_⟩
      simpa [eraseBlanks] using NRReachReturns.refl (M := M) (.running u q x)
  | cons d ds ih =>
    intro u x hx
    have hd_ne : d ≠ .endmarker := hno d List.mem_cons_self
    have hds_ne : ∀ c ∈ ds, c ≠ .endmarker := fun c hc => hno c (List.mem_cons_of_mem _ hc)
    cases hs with
    | cons hstep hrest =>
      cases d with
      | endmarker => exact absurd rfl hd_ne
      | blank =>
        simp only [toNIUFST, Set.mem_singleton_iff, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        obtain ⟨q_f, v₁, v₂, hp, hno', heq, hv₂, hreach⟩ := ih hds_ne hrest u x hx
        refine ⟨q_f, v₁, v₂, hp, ?_, heq, hv₂, hreach⟩
        intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · rintro ⟨⟩
        · exact hno' c hc
      | letter a =>
        simp only [toNIUFST, Set.mem_ofPred_eq] at hstep
        rcases hstep with ⟨hta, hpair⟩ | ⟨hna, q', hq', hpair⟩
        · cases hpair
          have hx' : ∀ c ∈ x ++ [a], c ∈ M.translucent q := by
            intro c hc
            rcases List.mem_append.1 hc with hc | hc
            · exact hx c hc
            · simp only [List.mem_singleton] at hc; subst hc; exact hta
          obtain ⟨q_f, v₁, v₂, hp, hno', heq, hv₂, hreach⟩ := ih hds_ne hrest u (x ++ [a]) hx'
          refine ⟨q_f, v₁, v₂, hp, ?_, ?_, hv₂, ?_⟩
          · intro c hc
            rcases List.mem_cons.1 hc with rfl | hc
            · rintro ⟨⟩
            · exact hno' c hc
          · simpa [eraseBlanks, List.append_assoc] using heq
          · simpa [eraseBlanks, List.append_assoc] using hreach
        · cases hpair
          obtain ⟨q_f, v₁', v₂, hp, hno', heq, hv₂, hreach⟩ :=
            ih hds_ne hrest (u ++ x) [] (fun _ h => by cases h)
          refine ⟨q_f, x ++ v₁', v₂, hp, ?_, ?_, hv₂, ?_⟩
          · intro c hc
            rcases List.mem_cons.1 hc with rfl | hc
            · rintro ⟨⟩
            · exact hno' c hc
          · simpa [eraseBlanks, List.append_assoc] using congrArg (x ++ ·) heq
          · have hstep0 : NRReachReturns M 0 (.running u q (x ++ a :: eraseBlanks ds))
                (.running (u ++ x ++ v₁') q_f v₂) :=
              NRReachReturns.consume hx hna hq' (by simpa [List.append_assoc] using hreach)
            simpa [eraseBlanks, List.append_assoc] using hstep0

/-- Complete single-sweep forward simulation on `w ++ [.endmarker]`. -/
private theorem toNIUFST_sweepOut_full_forward {M : TranslucentNFA Q α} {k : ℕ} {hk : 1 ≤ k}
    {q : Q} {i : Fin k} {p : (Q × Fin k) ⊕ Unit} {w out : List (TransOut α)}
    (hno : ∀ c ∈ w, c ≠ .endmarker)
    (hs : (M.toNIUFST k hk).SweepOut (Sum.inl (q, i)) (w ++ [.endmarker]) p out) :
    ∃ (w' : List (TransOut α)),
      out = w' ++ [.endmarker] ∧ (∀ c ∈ w', c ≠ .endmarker) ∧
      ((∃ (q' : Q) (hi : i.val + 1 < k),
          p = Sum.inl (q', ⟨i.val + 1, hi⟩) ∧
          NRReachReturns M 1 (.running [] q (eraseBlanks w)) (.running [] q' (eraseBlanks w'))) ∨
       (p = Sum.inr () ∧ NRReachReturns M 0 (.running [] q (eraseBlanks w)) .accept)) := by
  obtain ⟨q_mid, w', out_end, rfl, hs_body, hs_end⟩ := hs.split_append
  obtain ⟨q_f, v₁, v₂, rfl, hno', heq, hv₂, hreach⟩ :=
    toNIUFST_sweepOut_body_forward hno hs_body [] [] (fun _ h => by cases h)
  simp only [List.nil_append] at heq hreach
  cases hs_end with
  | cons hend hnil =>
    cases hnil with
    | nil =>
      simp only [toNIUFST, Set.mem_ofPred_eq] at hend
      rcases hend with ⟨targets, q', hi, hMend, hq', hpair⟩ | ⟨hMend, hpair⟩
      · cases hpair
        refine ⟨w', rfl, hno', Or.inl ⟨q', hi, rfl, ?_⟩⟩
        have hret : NRReachReturns M 1 (.running v₁ q_f v₂) (.running [] q' (eraseBlanks w')) := by
          rw [heq]
          exact NRReachReturns.returnEnd hv₂ hMend hq' (NRReachReturns.refl _)
        simpa using M.nrReachReturns_trans hreach hret
      · cases hpair
        refine ⟨w', rfl, hno', Or.inr ⟨rfl, ?_⟩⟩
        have hacc : NRReachReturns M 0 (.running v₁ q_f v₂) .accept :=
          NRReachReturns.acceptEnd hv₂ hMend (NRReachReturns.refl _)
        exact M.nrReachReturns_trans hreach hacc

/-- `toNIUFST` makes at most `k` sweeps on every computation. -/
theorem toNIUFST_makesAtMostSweeps (M : TranslucentNFA Q α) (k : ℕ) (hk : 1 ≤ k) :
    (M.toNIUFST k hk).MakesAtMostSweeps k := by
  rw [NIUFST.makesAtMostSweeps_iff]
  intro w r q₁ q₂ out₁ out₂ hfirst hiter
  have hfirst_out : (M.toNIUFST k hk).SweepOut (Sum.inl (M.start, ⟨0, hk⟩))
      (w.map TransOut.letter ++ [.endmarker]) q₁ out₁ := by
    obtain ⟨q_mid, out_w, d_end, hsw, hend, rfl⟩ := hfirst
    exact (sweepIn_eq_sweepOut_map.1 hsw).append (NIUFST.SweepOut.cons hend (NIUFST.SweepOut.nil _))
  have hno_w : ∀ c ∈ w.map TransOut.letter, c ≠ .endmarker := by
    intro c hc
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hc
    rintro ⟨⟩
  obtain ⟨w₁, rfl, hno₁, hcase₁⟩ := toNIUFST_sweepOut_full_forward hno_w hfirst_out
  have hbound : ∀ (r : ℕ) (s p : (Q × Fin k) ⊕ Unit) (u v : List (TransOut α)),
      (∀ c ∈ u, c ≠ .endmarker) →
      (M.toNIUFST k hk).IterSweep r s (u ++ [.endmarker]) p v →
      (s = Sum.inr () → r = 0) ∧
      (∀ (q : Q) (i : Fin k), s = Sum.inl (q, i) → i.val + r ≤ k) := by
    intro r
    induction r with
    | zero =>
      intro s p u v _ _
      exact ⟨fun _ => rfl, fun q i hs => by cases hs; exact Nat.le_of_lt i.isLt⟩
    | succ r' ih =>
      intro s p u v hno hit
      cases hit with
      | succ hna hsw hrest =>
        constructor
        · intro hs; subst hs; exact absurd rfl hna
        · intro q i hs; subst hs
          obtain ⟨u', rfl, hno', hcase⟩ := toNIUFST_sweepOut_full_forward hno hsw
          rcases hcase with ⟨q', hi, rfl, _⟩ | ⟨rfl, _⟩
          · have hsub := (ih _ _ u' v hno' hrest).2 q' ⟨i.val + 1, hi⟩ rfl
            dsimp at hsub
            omega
          · have hr0 := (ih _ _ u' v hno' hrest).1 rfl
            have hi := i.isLt
            omega
  rcases hcase₁ with ⟨q', hi, rfl, _⟩ | ⟨rfl, _⟩
  · have hle := (hbound r _ q₂ w₁ out₂ hno₁ hiter).2 q' ⟨1, hi⟩ rfl
    dsimp at hle
    omega
  · have := (hbound r _ q₂ w₁ out₂ hno₁ hiter).1 rfl
    omega

/-- Backward helper: if all letters in `eraseBlanks w` are translucent in `q`, `toNIUFST` copies
`w` unchanged while staying in `(q, i)`. -/
private theorem toNIUFST_sweepOut_copy {M : TranslucentNFA Q α} {k : ℕ} {hk : 1 ≤ k}
    {q : Q} {i : Fin k} {w : List (TransOut α)}
    (hno : ∀ c ∈ w, c ≠ .endmarker)
    (htr : ∀ a ∈ eraseBlanks w, a ∈ M.translucent q) :
    (M.toNIUFST k hk).SweepOut (Sum.inl (q, i)) w (Sum.inl (q, i)) w := by
  induction w with
  | nil => exact NIUFST.SweepOut.nil _
  | cons d ds ih =>
    have hd_ne := hno d List.mem_cons_self
    have hds_ne : ∀ c ∈ ds, c ≠ .endmarker := fun c hc => hno c (List.mem_cons_of_mem _ hc)
    cases d with
    | endmarker => exact absurd rfl hd_ne
    | blank =>
      exact NIUFST.SweepOut.cons (by simp [toNIUFST]) (ih hds_ne htr)
    | letter a =>
      have ha : a ∈ M.translucent q := htr a (by simp [eraseBlanks])
      have hds_tr : ∀ b ∈ eraseBlanks ds, b ∈ M.translucent q :=
        fun b hb => htr b (by simp [eraseBlanks, hb])
      exact NIUFST.SweepOut.cons (Or.inl ⟨ha, rfl⟩) (ih hds_ne hds_tr)

/-- Split a `TransOut α` word `w` at the position matching `eraseBlanks w = x ++ a :: y`. -/
private theorem split_transOut_of_eraseBlanks {α : Type v} {w : List (TransOut α)}
    {x y : List α} {a : α} (hno : ∀ c ∈ w, c ≠ .endmarker)
    (heq : eraseBlanks w = x ++ a :: y) :
    ∃ w₁ w₂, w = w₁ ++ .letter a :: w₂ ∧
      eraseBlanks w₁ = x ∧ eraseBlanks w₂ = y ∧
      (∀ c ∈ w₁, c ≠ .endmarker) ∧ (∀ c ∈ w₂, c ≠ .endmarker) := by
  induction w generalizing x with
  | nil =>
    simp [eraseBlanks] at heq
  | cons d ds ih =>
    have hd_ne := hno d List.mem_cons_self
    have hds_ne : ∀ c ∈ ds, c ≠ .endmarker := fun c hc => hno c (List.mem_cons_of_mem _ hc)
    cases d with
    | endmarker => exact absurd rfl hd_ne
    | blank =>
      obtain ⟨w₁, w₂, rfl, h1, h2, hn1, hn2⟩ := ih hds_ne heq
      refine ⟨.blank :: w₁, w₂, rfl, h1, h2, ?_, hn2⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · rintro ⟨⟩
      · exact hn1 c hc
    | letter b =>
      cases x with
      | nil =>
        simp only [eraseBlanks, List.nil_append, List.cons.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨[], ds, rfl, rfl, rfl, (fun _ h => by cases h), hds_ne⟩
      | cons c xs =>
        simp only [eraseBlanks, List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, hrest⟩ := heq
        obtain ⟨w₁, w₂, rfl, h1, h2, hn1, hn2⟩ := ih hds_ne hrest
        refine ⟨.letter b :: w₁, w₂, rfl, by simp [eraseBlanks, h1], h2, ?_, hn2⟩
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · rintro ⟨⟩
        · exact hn1 z hz

/-- Backward simulation: any `NRReachReturns M r (.running u q v) .accept` with `i + r < k`
is simulated by `toNIUFST` starting from `u_w ++ v_w ++ [.endmarker]` where `eraseBlanks u_w = u`
and `eraseBlanks v_w = v`. -/
private theorem toNIUFST_backward {M : TranslucentNFA Q α} {k : ℕ} {hk : 1 ≤ k} :
    ∀ {r : ℕ} {c₁ c₂ : NRConfig Q α},
      NRReachReturns M r c₁ c₂ → c₂ = .accept →
      ∀ {u v : List α} {q : Q} {i : Fin k} {u_w v_w : List (TransOut α)},
        c₁ = .running u q v →
        i.val + r < k →
        (∀ c ∈ u_w, c ≠ .endmarker) → (∀ c ∈ v_w, c ≠ .endmarker) →
        eraseBlanks u_w = u → eraseBlanks v_w = v →
        ∃ (v_w' : List (TransOut α)) (p_end : (Q × Fin k) ⊕ Unit) (r' : ℕ)
            (out_f : List (TransOut α)),
          (M.toNIUFST k hk).SweepOut (Sum.inl (q, i)) (v_w ++ [.endmarker])
            p_end (v_w' ++ [.endmarker]) ∧
          (M.toNIUFST k hk).IterSweep r' p_end
            (u_w ++ v_w' ++ [.endmarker]) (Sum.inr ()) out_f := by
  intro r c₁ c₂ hreach
  induction hreach with
  | refl c => intro h1 _ _ _ _ _ _ h2; subst h1; cases h2
  | @consume r₀ u₀ x y q₀ p₀ a c₂ hx ha hp hrest ih =>
    intro hc₂ u v q i u_w v_w hc₁ hir hno_u hno_v hu hv
    cases hc₁
    obtain ⟨w₁, w₂, rfl, hw₁, hw₂, hno₁, hno₂⟩ := split_transOut_of_eraseBlanks hno_v hv
    have hno_u' : ∀ c ∈ u_w ++ w₁ ++ [.blank], c ≠ .endmarker := by
      intro c hc
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with (hc | hc) | rfl
      · exact hno_u c hc
      · exact hno₁ c hc
      · rintro ⟨⟩
    have hu' : eraseBlanks (u_w ++ w₁ ++ [.blank]) = u₀ ++ x := by
      simp [eraseBlanks_append, eraseBlanks, hu, hw₁]
    obtain ⟨v_w', p_end, r', out_f, hsw_rest, hiter⟩ :=
      ih hc₂ rfl hir hno_u' hno₂ hu' hw₂
    have hsw₁ := toNIUFST_sweepOut_copy (M := M) (k := k) (hk := hk) (q := q₀) (i := i) hno₁
      (hw₁.symm ▸ hx)
    have hstep_a : (Sum.inl (p₀, i), TransOut.blank) ∈
        (M.toNIUFST k hk).stepOut (Sum.inl (q₀, i)) (.letter a) :=
      Or.inr ⟨ha, p₀, hp, rfl⟩
    have hsw_tot : (M.toNIUFST k hk).SweepOut (Sum.inl (q₀, i))
        ((w₁ ++ .letter a :: w₂) ++ [.endmarker]) p_end
        ((w₁ ++ .blank :: v_w') ++ [.endmarker]) := by
      have h1 : (w₁ ++ .letter a :: w₂) ++ [.endmarker] =
          w₁ ++ .letter a :: (w₂ ++ [.endmarker]) := by simp [List.append_assoc]
      have h2 : (w₁ ++ .blank :: v_w') ++ [.endmarker] =
          w₁ ++ .blank :: (v_w' ++ [.endmarker]) := by simp [List.append_assoc]
      rw [h1, h2]
      exact hsw₁.append (NIUFST.SweepOut.cons hstep_a hsw_rest)
    have htape_eq : u_w ++ (w₁ ++ .blank :: v_w') ++ [.endmarker] =
        u_w ++ w₁ ++ [.blank] ++ v_w' ++ [.endmarker] := by
      simp [List.append_assoc]
    exact ⟨w₁ ++ .blank :: v_w', p_end, r', out_f, hsw_tot, htape_eq ▸ hiter⟩
  | @returnEnd r₀ u₀ v₀ q₀ p₀ targets c₂ hv_tr hend hp hrest ih =>
    intro hc₂ u v q i u_w v_w hc₁ hir hno_u hno_v hu hv
    cases hc₁
    have hi1 : i.val + 1 < k := by omega
    have hno_uv : ∀ c ∈ u_w ++ v_w, c ≠ .endmarker := by
      intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact hno_u c hc
      · exact hno_v c hc
    have huv : eraseBlanks (u_w ++ v_w) = u₀ ++ v₀ := by
      rw [eraseBlanks_append, hu, hv]
    obtain ⟨v_w', p_end, r', out_f, hsw_next, hiter_next⟩ :=
      ih hc₂ (i := ⟨i.val + 1, hi1⟩) (u_w := []) (v_w := u_w ++ v_w) rfl (by dsimp; omega)
        (fun _ h => by cases h) hno_uv rfl huv
    have hsw_v := toNIUFST_sweepOut_copy (M := M) (k := k) (hk := hk) (q := q₀) (i := i) hno_v
      (hv.symm ▸ hv_tr)
    have hstep_end : (Sum.inl (p₀, ⟨i.val + 1, hi1⟩), TransOut.endmarker) ∈
        (M.toNIUFST k hk).stepOut (Sum.inl (q₀, i)) .endmarker :=
      Or.inl ⟨targets, p₀, hi1, hend, hp, rfl⟩
    have hsw_cur : (M.toNIUFST k hk).SweepOut (Sum.inl (q₀, i)) (v_w ++ [.endmarker])
        (Sum.inl (p₀, ⟨i.val + 1, hi1⟩)) (v_w ++ [.endmarker]) :=
      hsw_v.append (NIUFST.SweepOut.cons hstep_end (NIUFST.SweepOut.nil _))
    have hna : Sum.inl (p₀, ⟨i.val + 1, hi1⟩) ∉ (M.toNIUFST k hk).accept := by
      simp [toNIUFST]
    have hiter_tot : (M.toNIUFST k hk).IterSweep (r' + 1) (Sum.inl (p₀, ⟨i.val + 1, hi1⟩))
        (u_w ++ v_w ++ [.endmarker]) (Sum.inr ()) out_f :=
      NIUFST.IterSweep.succ hna hsw_next (by simpa using hiter_next)
    exact ⟨v_w, Sum.inl (p₀, ⟨i.val + 1, hi1⟩), r' + 1, out_f, hsw_cur, hiter_tot⟩
  | @acceptEnd r₀ u₀ v₀ q₀ c₂ hv_tr hend hrest _ =>
    intro hc₂ u v q i u_w v_w hc₁ _ _ hno_v _ hv
    cases hc₁
    have hsw_v := toNIUFST_sweepOut_copy (M := M) (k := k) (hk := hk) (q := q₀) (i := i) hno_v
      (hv.symm ▸ hv_tr)
    have hstep_end : (Sum.inr (), TransOut.endmarker) ∈
        (M.toNIUFST k hk).stepOut (Sum.inl (q₀, i)) .endmarker :=
      Or.inr ⟨hend, rfl⟩
    have hsw_cur : (M.toNIUFST k hk).SweepOut (Sum.inl (q₀, i)) (v_w ++ [.endmarker])
        (Sum.inr ()) (v_w ++ [.endmarker]) :=
      hsw_v.append (NIUFST.SweepOut.cons hstep_end (NIUFST.SweepOut.nil _))
    exact ⟨v_w, Sum.inr (), 0, u_w ++ v_w ++ [.endmarker], hsw_cur, NIUFST.IterSweep.zero _ _⟩

/-- The `k`-sweep transducer `M.toNIUFST k hk` accepts exactly the words accepted by `M` in at
most `k` sweeps (`M.nrLanguageBounded k`). -/
theorem toNIUFST_language_eq_bounded (M : TranslucentNFA Q α) (k : ℕ) (hk : 1 ≤ k) :
    (M.toNIUFST k hk).language = M.nrLanguageBounded k := by
  ext w
  rw [NIUFST.mem_language_iff, mem_nrLanguageBounded_iff]
  constructor
  · rintro ⟨r, q₁, out₁, q_f, out_f, hfirst, hiter, hacc⟩
    have hqf : q_f = Sum.inr () := hacc
    subst hqf
    have hfirst_out : (M.toNIUFST k hk).SweepOut (Sum.inl (M.start, ⟨0, hk⟩))
        (w.map TransOut.letter ++ [.endmarker]) q₁ out₁ := by
      obtain ⟨q_mid, out_w, d_end, hsw, hend, rfl⟩ := hfirst
      exact (sweepIn_eq_sweepOut_map.1 hsw).append
        (NIUFST.SweepOut.cons hend (NIUFST.SweepOut.nil _))
    have hno_w : ∀ c ∈ w.map TransOut.letter, c ≠ .endmarker := by
      intro c hc; obtain ⟨a, _, rfl⟩ := List.mem_map.1 hc; rintro ⟨⟩
    obtain ⟨w₁, rfl, hno₁, hcase₁⟩ := toNIUFST_sweepOut_full_forward hno_w hfirst_out
    have hiter_fwd : ∀ (r : ℕ) (s : (Q × Fin k) ⊕ Unit) (u out_f : List (TransOut α)),
        (∀ c ∈ u, c ≠ .endmarker) →
        (M.toNIUFST k hk).IterSweep r s (u ++ [.endmarker]) (Sum.inr ()) out_f →
        ∀ (q : Q) (i : Fin k), s = Sum.inl (q, i) →
          1 ≤ r ∧ i.val + r ≤ k ∧
            NRReachReturns M (r - 1) (.running [] q (eraseBlanks u)) .accept := by
      intro r
      induction r with
      | zero =>
        intro s u out_f _ hit q i hs
        cases hit; cases hs
      | succ r' ih =>
        intro s u out_f hno hit q i hs
        subst hs
        cases hit with
        | succ _ hsw hrest =>
          obtain ⟨u', rfl, hno', hcase⟩ := toNIUFST_sweepOut_full_forward hno hsw
          rcases hcase with ⟨q', hi, rfl, hreach₁⟩ | ⟨rfl, hreach₀⟩
          · obtain ⟨hr1, hle, hreach₂⟩ := ih _ u' out_f hno' hrest q' ⟨i.val + 1, hi⟩ rfl
            dsimp at hle
            have htot := M.nrReachReturns_trans hreach₁ hreach₂
            have hadd : 1 + (r' - 1) = r' := by omega
            rw [hadd] at htot
            exact ⟨Nat.succ_pos _, by omega, htot⟩
          · cases hrest with
            | zero => exact ⟨Nat.succ_pos _, by have := i.isLt; omega, hreach₀⟩
            | succ hna _ _ => exact absurd rfl hna
    rcases hcase₁ with ⟨q', hi, rfl, hreach₁⟩ | ⟨rfl, hreach₀⟩
    · obtain ⟨hr1, hle, hreach₂⟩ := hiter_fwd r _ w₁ out_f hno₁ hiter q' ⟨1, hi⟩ rfl
      dsimp at hle
      refine ⟨r, by omega, ?_⟩
      have htot := M.nrReachReturns_trans hreach₁ hreach₂
      rw [eraseBlanks_map_letter] at htot
      have hadd : 1 + (r - 1) = r := by omega
      rwa [hadd] at htot
    · cases hiter with
      | zero =>
        rw [eraseBlanks_map_letter] at hreach₀
        exact ⟨0, hk, hreach₀⟩
      | succ hna _ _ => exact absurd rfl hna
  · rintro ⟨r, hrk, hreach⟩
    have hno_w : ∀ c ∈ w.map TransOut.letter, c ≠ .endmarker := by
      intro c hc; obtain ⟨a, _, rfl⟩ := List.mem_map.1 hc; rintro ⟨⟩
    obtain ⟨v_w', p_end, r', out_f, hsw, hiter⟩ :=
      toNIUFST_backward (M := M) (k := k) (hk := hk) hreach rfl
        (i := ⟨0, hk⟩) (u_w := []) (v_w := w.map TransOut.letter) rfl (by dsimp; omega)
        (fun _ h => by cases h) hno_w rfl (eraseBlanks_map_letter w)
    obtain ⟨q_mid, out_w, out_end, heq_out, hsw_w, hsw_end⟩ := hsw.split_append
    cases hsw_end with
    | cons hend hnil =>
      cases hnil with
      | nil =>
        have hfirst : (M.toNIUFST k hk).FirstSweep (M.toNIUFST k hk).start w p_end
            (v_w' ++ [.endmarker]) :=
          ⟨q_mid, out_w, _, sweepIn_eq_sweepOut_map.2 hsw_w, hend, heq_out⟩
        exact ⟨r', p_end, v_w' ++ [.endmarker], Sum.inr (), out_f, hfirst,
          by simpa using hiter, rfl⟩

/-- **Proposition 11** (`prop:it-trans`): Given an `nrNFAwtl` `M` that makes at most `k ≥ 1`
sweeps, there exists an `NIUFST` `T` making at most `k` sweeps with `L(T) = L(M)`. -/
theorem exists_niufst_of_nrnfawtl_bounded_sweeps {Q : Type u} {α : Type v}
    (M : TranslucentNFA Q α) (k : ℕ) (hk : 1 ≤ k) (hbound : M.MakesAtMostSweeps k) :
    ∃ (T : NIUFST ((Q × Fin k) ⊕ Unit) α (TransOut α)),
      T.MakesAtMostSweeps k ∧ T.language = M.nrLanguage :=
  ⟨M.toNIUFST k hk, M.toNIUFST_makesAtMostSweeps k hk,
    (M.toNIUFST_language_eq_bounded k hk).trans (M.nrLanguageBounded_eq_nrLanguage hbound)⟩

/-- Deterministic companion of Proposition 11 (`prop:it-trans`): if `M` is an `nrDFAwtl` making at
most `k ≥ 1` sweeps, the simulating transducer is a deterministic `DIUFST`. -/
theorem exists_diufst_of_nrdfawtl_bounded_sweeps {Q : Type u} {α : Type v}
    (M : TranslucentNFA Q α) (hdet : M.IsDeterministic) (k : ℕ) (hk : 1 ≤ k)
    (hbound : M.MakesAtMostSweeps k) :
    ∃ (T : NIUFST ((Q × Fin k) ⊕ Unit) α (TransOut α)),
      T.IsDeterministic ∧ T.MakesAtMostSweeps k ∧ T.language = M.nrLanguage :=
  ⟨M.toNIUFST k hk, M.isDeterministic_toNIUFST hdet k hk,
    M.toNIUFST_makesAtMostSweeps k hk,
    (M.toNIUFST_language_eq_bounded k hk).trans (M.nrLanguageBounded_eq_nrLanguage hbound)⟩

end TranslucentNFA

/-! ### Regularity of `k`-sweep `NIUFST` (Kutrib–Malcher–Mereghetti–Palano 2022) -/

namespace NIUFST

variable {Q : Type u} {α : Type v} {Δ : Type w}

/-- Parallel single-column transition across `m + 1` sweeps on an input symbol `a : α`: sweep `0`
reads `a` via `stepIn`, and sweep `j + 1` reads sweep `j`'s output symbol via `stepOut`. -/
def MultiStepIn (T : NIUFST Q α Δ) (m : ℕ) (c c' : Fin (m + 1) → Q) (a : α) : Prop :=
  ∃ y : Fin (m + 1) → Δ,
    (c' 0, y 0) ∈ T.stepIn (c 0) a ∧
    ∀ j : Fin m, (c' j.succ, y j.succ) ∈ T.stepOut (c j.succ) (y j.castSucc)

/-- Parallel single-column transition across `m + 1` sweeps on a symbol `d₀ : Δ` (in particular
the endmarker `T.endmarker`). -/
def MultiStepOut (T : NIUFST Q α Δ) (m : ℕ) (c c' : Fin (m + 1) → Q) (d₀ : Δ) : Prop :=
  ∃ y : Fin (m + 1) → Δ,
    (c' 0, y 0) ∈ T.stepOut (c 0) d₀ ∧
    ∀ j : Fin m, (c' j.succ, y j.succ) ∈ T.stepOut (c j.succ) (y j.castSucc)

/-- Characterization of `MultiStepIn`. -/
theorem multiStepIn_iff {T : NIUFST Q α Δ} {m : ℕ} {c c' : Fin (m + 1) → Q} {a : α} :
    T.MultiStepIn m c c' a ↔
      ∃ y : Fin (m + 1) → Δ,
        (c' 0, y 0) ∈ T.stepIn (c 0) a ∧
        ∀ j : Fin m, (c' j.succ, y j.succ) ∈ T.stepOut (c j.succ) (y j.castSucc) :=
  Iff.rfl

/-- Characterization of `MultiStepOut`. -/
theorem multiStepOut_iff {T : NIUFST Q α Δ} {m : ℕ} {c c' : Fin (m + 1) → Q} {d₀ : Δ} :
    T.MultiStepOut m c c' d₀ ↔
      ∃ y : Fin (m + 1) → Δ,
        (c' 0, y 0) ∈ T.stepOut (c 0) d₀ ∧
        ∀ j : Fin m, (c' j.succ, y j.succ) ∈ T.stepOut (c j.succ) (y j.castSucc) :=
  Iff.rfl

/-- Explicit finite-state `NFA` recognizing the words accepted by `T` in exactly `m + 1` sweeps.
A state `(s, c)` records the guessed starting states `s : Fin (m + 1) → Q` of all `m + 1` sweeps
together with their current states `c : Fin (m + 1) → Q`. -/
def toExactSweepsNFA (T : NIUFST Q α Δ) (m : ℕ) :
    NFA α ((Fin (m + 1) → Q) × (Fin (m + 1) → Q)) where
  start := { p | p.2 = p.1 ∧ p.1 0 = T.start }
  step p a := { p' | p'.1 = p.1 ∧ T.MultiStepIn m p.2 p'.2 a }
  accept := { p | ∃ e : Fin (m + 1) → Q,
    T.MultiStepOut m p.2 e T.endmarker ∧
    (∀ j : Fin m, e j.castSucc = p.1 j.succ ∧ e j.castSucc ∉ T.accept) ∧
    e (Fin.last m) ∈ T.accept }

/-- Start-state membership for `T.toExactSweepsNFA`. -/
theorem mem_toExactSweepsNFA_start_iff (T : NIUFST Q α Δ) (m : ℕ)
    (p : (Fin (m + 1) → Q) × (Fin (m + 1) → Q)) :
    p ∈ (T.toExactSweepsNFA m).start ↔ p.2 = p.1 ∧ p.1 0 = T.start :=
  Iff.rfl

/-- Transition membership for `T.toExactSweepsNFA`. -/
theorem mem_toExactSweepsNFA_step_iff (T : NIUFST Q α Δ) (m : ℕ)
    (p : (Fin (m + 1) → Q) × (Fin (m + 1) → Q)) (a : α)
    (p' : (Fin (m + 1) → Q) × (Fin (m + 1) → Q)) :
    p' ∈ (T.toExactSweepsNFA m).step p a ↔ p'.1 = p.1 ∧ T.MultiStepIn m p.2 p'.2 a :=
  Iff.rfl

/-- Accepting-state membership for `T.toExactSweepsNFA`. -/
theorem mem_toExactSweepsNFA_accept_iff (T : NIUFST Q α Δ) (m : ℕ)
    (p : (Fin (m + 1) → Q) × (Fin (m + 1) → Q)) :
    p ∈ (T.toExactSweepsNFA m).accept ↔
      ∃ e : Fin (m + 1) → Q,
        T.MultiStepOut m p.2 e T.endmarker ∧
        (∀ j : Fin m, e j.castSucc = p.1 j.succ ∧ e j.castSucc ∉ T.accept) ∧
        e (Fin.last m) ∈ T.accept :=
  Iff.rfl

private theorem sweepIn_nil_eq {T : NIUFST Q α Δ} {q p : Q} {out : List Δ}
    (h : T.SweepIn q [] p out) : q = p ∧ out = [] := by
  cases h; exact ⟨rfl, rfl⟩

private theorem sweepOut_nil_eq {T : NIUFST Q α Δ} {q p : Q} {out : List Δ}
    (h : T.SweepOut q [] p out) : q = p ∧ out = [] := by
  cases h; exact ⟨rfl, rfl⟩

private theorem sweepIn_cons_inv {T : NIUFST Q α Δ} {q p : Q} {a : α} {ws : List α}
    {out : List Δ} (h : T.SweepIn q (a :: ws) p out) :
    ∃ q₁ y₀ out₀, out = y₀ :: out₀ ∧ (q₁, y₀) ∈ T.stepIn q a ∧ T.SweepIn q₁ ws p out₀ := by
  cases h with
  | cons hs hrest => exact ⟨_, _, _, rfl, hs, hrest⟩

private theorem sweepOut_cons_inv {T : NIUFST Q α Δ} {q p : Q} {d : Δ} {ds : List Δ}
    {out : List Δ} (h : T.SweepOut q (d :: ds) p out) :
    ∃ q₁ y₀ out₀, out = y₀ :: out₀ ∧ (q₁, y₀) ∈ T.stepOut q d ∧ T.SweepOut q₁ ds p out₀ := by
  cases h with
  | cons hs hrest => exact ⟨_, _, _, rfl, hs, hrest⟩

private theorem evalFrom_toExactSweepsNFA_iff (T : NIUFST Q α Δ) (m : ℕ)
    (s c c' : Fin (m + 1) → Q) (w : List α) :
    (s, c') ∈ (T.toExactSweepsNFA m).evalFrom {(s, c)} w ↔
      ∃ outs : Fin (m + 1) → List Δ,
        T.SweepIn (c 0) w (c' 0) (outs 0) ∧
        ∀ j : Fin m, T.SweepOut (c j.succ) (outs j.castSucc) (c' j.succ) (outs j.succ) := by
  induction w generalizing c with
  | nil =>
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff, Prod.mk.injEq, true_and]
    constructor
    · rintro rfl
      exact ⟨fun _ => [], SweepIn.nil _, fun j => SweepOut.nil _⟩
    · rintro ⟨outs, h0, hj⟩
      funext k
      refine Fin.cases ?_ (fun j => ?_) k
      · exact (sweepIn_nil_eq h0).1.symm
      · have hlen0 : (outs 0).length = 0 := by simpa using h0.length_eq
        have hlen : ∀ i : Fin (m + 1), (outs i).length = 0 := by
          intro i
          induction i using Fin.induction with
          | zero => exact hlen0
          | succ i' ihi =>
            have := (hj i').length_eq
            omega
        have hnil : outs j.castSucc = [] := List.eq_nil_of_length_eq_zero (hlen j.castSucc)
        have hjj := hj j
        rw [hnil] at hjj
        exact (sweepOut_nil_eq hjj).1.symm
  | cons a ws ih =>
    simp only [NFA.evalFrom_cons]
    constructor
    · intro hmem
      rw [NFA.mem_evalFrom_iff_exists] at hmem
      obtain ⟨p₁, hp₁, hrest⟩ := hmem
      simp only [NFA.stepSet_singleton, toExactSweepsNFA, Set.mem_ofPred_eq] at hp₁
      rcases p₁ with ⟨s₁, c₁⟩
      obtain ⟨hs₁, y, hy0, hyj⟩ := hp₁
      dsimp at hs₁
      subst s₁
      have hrest' : (s, c') ∈ (T.toExactSweepsNFA m).evalFrom {(s, c₁)} ws := by
        rw [NFA.mem_evalFrom_iff_exists]
        exact ⟨(s, c₁), rfl, hrest⟩
      obtain ⟨outs, h0, hj⟩ := (ih c₁).1 hrest'
      refine ⟨fun k => y k :: outs k, SweepIn.cons hy0 h0, fun j => SweepOut.cons (hyj j) (hj j)⟩
    · rintro ⟨outs, h0, hj⟩
      obtain ⟨q₁, y₀, out₀, hout0, hy0, h0'⟩ := sweepIn_cons_inv h0
      have hcons_all : ∀ i : Fin (m + 1), ∃ d ds, outs i = d :: ds := by
        intro i
        have hlen : (outs i).length = ws.length + 1 := by
          induction i using Fin.induction with
          | zero => rw [hout0]; simp [h0'.length_eq]
          | succ i' ihi => rw [(hj i').length_eq, ihi]
        cases h : outs i with
        | nil => rw [h] at hlen; simp at hlen
        | cons d ds => exact ⟨d, ds, rfl⟩
      have hstep_all : ∀ j : Fin m,
          ∃ q₁' y' outs', outs j.succ = y' :: outs' ∧
            (q₁', y') ∈ T.stepOut (c j.succ) ((hcons_all j.castSucc).choose) ∧
            T.SweepOut q₁' ((hcons_all j.castSucc).choose_spec.choose) (c' j.succ) outs' := by
        intro j
        have hjj := hj j
        rw [(hcons_all j.castSucc).choose_spec.choose_spec] at hjj
        exact sweepOut_cons_inv hjj
      let c₁ : Fin (m + 1) → Q := Fin.cases q₁ (fun j => (hstep_all j).choose)
      let y : Fin (m + 1) → Δ := Fin.cases y₀ (fun j => (hstep_all j).choose_spec.choose)
      let outs' : Fin (m + 1) → List Δ :=
        Fin.cases out₀ (fun j => (hstep_all j).choose_spec.choose_spec.choose)
      have houts_eq : ∀ i : Fin (m + 1), outs i = y i :: outs' i := by
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact hout0
        · exact (hstep_all j).choose_spec.choose_spec.choose_spec.1
      have hmulti : T.MultiStepIn m c c₁ a := by
        refine ⟨y, hy0, fun j => ?_⟩
        have h1 : (c₁ j.succ, y j.succ) ∈ T.stepOut (c j.succ) ((hcons_all j.castSucc).choose) :=
          (hstep_all j).choose_spec.choose_spec.choose_spec.2.1
        have hhead : (hcons_all j.castSucc).choose = y j.castSucc := by
          have ha := (hcons_all j.castSucc).choose_spec.choose_spec
          have hb := houts_eq j.castSucc
          rw [ha] at hb
          exact (List.cons.inj hb).1
        rw [hhead] at h1
        exact h1
      have hrest_in : (s, c') ∈ (T.toExactSweepsNFA m).evalFrom {(s, c₁)} ws := by
        refine (ih c₁).2 ⟨outs', h0', fun j => ?_⟩
        have h2 : T.SweepOut (c₁ j.succ) ((hcons_all j.castSucc).choose_spec.choose)
            (c' j.succ) (outs' j.succ) :=
          (hstep_all j).choose_spec.choose_spec.choose_spec.2.2
        have htail : (hcons_all j.castSucc).choose_spec.choose = outs' j.castSucc := by
          have ha := (hcons_all j.castSucc).choose_spec.choose_spec
          have hb := houts_eq j.castSucc
          rw [ha] at hb
          exact (List.cons.inj hb).2
        rw [htail] at h2
        exact h2
      rw [NFA.mem_evalFrom_iff_exists]
      refine ⟨(s, c₁), ?_, ?_⟩
      · simp [NFA.stepSet_singleton, toExactSweepsNFA, hmulti]
      · rw [NFA.mem_evalFrom_iff_exists] at hrest_in
        obtain ⟨_, rfl, h⟩ := hrest_in
        exact h

private theorem iterSweep_iff_fin_chain {T : NIUFST Q α Δ} {m : ℕ}
    {q₁ q_f : Q} {out₁ out_f : List Δ} :
    T.IterSweep m q₁ out₁ q_f out_f ↔
      ∃ (st : Fin (m + 1) → Q) (ws : Fin (m + 1) → List Δ),
        st 0 = q₁ ∧ ws 0 = out₁ ∧
        st (Fin.last m) = q_f ∧ ws (Fin.last m) = out_f ∧
        ∀ j : Fin m, st j.castSucc ∉ T.accept ∧
          T.SweepOut (st j.castSucc) (ws j.castSucc) (st j.succ) (ws j.succ) := by
  induction m generalizing q₁ out₁ with
  | zero =>
    constructor
    · intro h
      cases h
      exact ⟨fun _ => q_f, fun _ => out_f, rfl, rfl, rfl, rfl, fun j => Fin.elim0 j⟩
    · rintro ⟨st, ws, h0, hw0, hl, hwl, _⟩
      have h1 : q₁ = q_f := h0.symm.trans hl
      have h2 : out₁ = out_f := hw0.symm.trans hwl
      subst h1; subst h2
      exact IterSweep.zero _ _
  | succ m' ih =>
    constructor
    · intro h
      cases h with
      | @succ _ _ q₂ _ _ out₂ _ hna hsw hrest =>
        obtain ⟨st, ws, h0, hw0, hl, hwl, hstep⟩ := ih.1 hrest
        refine ⟨Fin.cons q₁ st, Fin.cons out₁ ws, rfl, rfl, hl, hwl, fun j => ?_⟩
        refine Fin.cases ?_ (fun j' => ?_) j
        · exact ⟨hna, by simpa [h0, hw0] using hsw⟩
        · exact hstep j'
    · rintro ⟨st, ws, h0, hw0, hl, hwl, hstep⟩
      have hfirst := hstep 0
      rw [Fin.castSucc_zero, h0, hw0] at hfirst
      have hrest : T.IterSweep m' (st (Fin.succ 0)) (ws (Fin.succ 0)) q_f out_f :=
        ih.2 ⟨fun i => st i.succ, fun i => ws i.succ, rfl, rfl, hl, hwl, fun j => hstep j.succ⟩
      exact IterSweep.succ hfirst.1 hfirst.2 hrest

/-- The finite-state `NFA` `T.toExactSweepsNFA m` accepts exactly the words accepted by `T` in
`m + 1` sweeps. -/
theorem toExactSweepsNFA_accepts (T : NIUFST Q α Δ) (m : ℕ) :
    (T.toExactSweepsNFA m).accepts = { w | T.AcceptsInSweeps m w } := by
  ext w
  rw [NFA.mem_accepts]
  change (∃ p ∈ (T.toExactSweepsNFA m).accept, p ∈ (T.toExactSweepsNFA m).eval w) ↔
    T.AcceptsInSweeps m w
  constructor
  · rintro ⟨⟨s, c'⟩, ⟨e, ⟨y, hy0, hyj⟩, hmatch, hacc⟩, heval⟩
    rw [NFA.eval, NFA.mem_evalFrom_iff_exists] at heval
    obtain ⟨⟨s₀, c₀⟩, ⟨hc₀, hs0⟩, hfrom⟩ := heval
    dsimp at hc₀ hs0
    subst c₀
    have hs_eq : s = s₀ := by
      have hpres : ∀ u p₁ p₂, p₂ ∈ (T.toExactSweepsNFA m).evalFrom {p₁} u → p₂.1 = p₁.1 := by
        intro u
        induction u with
        | nil => intro p₁ p₂ h; simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at h; rw [h]
        | cons a us ihu =>
          intro p₁ p₂ h
          rw [NFA.evalFrom_cons, NFA.mem_evalFrom_iff_exists] at h
          obtain ⟨pm, hpm, hr⟩ := h
          simp only [NFA.stepSet_singleton, toExactSweepsNFA, Set.mem_ofPred_eq] at hpm
          have hhr : p₂ ∈ (T.toExactSweepsNFA m).evalFrom {pm} us := by
            rw [NFA.mem_evalFrom_iff_exists]; exact ⟨pm, rfl, hr⟩
          exact (ihu pm p₂ hhr).trans hpm.1
      exact hpres w (s₀, s₀) (s, c')
        (by rw [NFA.mem_evalFrom_iff_exists]; exact ⟨(s₀, s₀), rfl, hfrom⟩)
    subst s
    have hfrom' : (s₀, c') ∈ (T.toExactSweepsNFA m).evalFrom {(s₀, s₀)} w := by
      rw [NFA.mem_evalFrom_iff_exists]
      exact ⟨(s₀, s₀), rfl, hfrom⟩
    obtain ⟨outs, h0, hj⟩ := (evalFrom_toExactSweepsNFA_iff T m s₀ s₀ c' w).1 hfrom'
    have hfirst : T.FirstSweep T.start w (e 0) (outs 0 ++ [y 0]) :=
      ⟨c' 0, outs 0, y 0, hs0 ▸ h0, hy0, rfl⟩
    have hiter : T.IterSweep m (e 0) (outs 0 ++ [y 0])
        (e (Fin.last m)) (outs (Fin.last m) ++ [y (Fin.last m)]) := by
      refine iterSweep_iff_fin_chain.2 ⟨e, fun i => outs i ++ [y i], rfl, rfl, rfl, rfl, ?_⟩
      intro j
      refine ⟨(hmatch j).2, ?_⟩
      rw [(hmatch j).1]
      exact (hj j).append (SweepOut.cons (hyj j) (SweepOut.nil _))
    exact ⟨e 0, outs 0 ++ [y 0], e (Fin.last m), outs (Fin.last m) ++ [y (Fin.last m)],
      hfirst, hiter, hacc⟩
  · rintro ⟨q₁, out₁, q_f, out_f, ⟨q_mid, out_w, d_end, hsw0, hend0, rfl⟩, hiter, hacc⟩
    obtain ⟨e, ws, he0, hws0, hel, _, hstep⟩ := iterSweep_iff_fin_chain.1 hiter
    let s : Fin (m + 1) → Q := Fin.cases T.start (fun j => e j.castSucc)
    have hsplit : ∀ i : Fin (m + 1),
        ∃ (pre : List Δ) (d : Δ), ws i = pre ++ [d] ∧ pre.length = w.length := by
      intro i
      induction i using Fin.induction with
      | zero => exact ⟨out_w, d_end, hws0, hsw0.length_eq⟩
      | succ j ihj =>
        obtain ⟨pre, d, hwsj, hlen⟩ := ihj
        have hsw := (hstep j).2
        rw [hwsj] at hsw
        obtain ⟨_, pre', suf', hEq, h1, h2⟩ := hsw.split_append
        cases h2 with
        | cons _ hnil =>
          cases hnil with
          | nil => exact ⟨pre', _, hEq, h1.length_eq.trans hlen⟩
    have hchain : ∀ j : Fin m,
        ∃ (c_mid : Q),
          T.SweepOut (e j.castSucc) (hsplit j.castSucc).choose c_mid (hsplit j.succ).choose ∧
          (e j.succ, (hsplit j.succ).choose_spec.choose) ∈
            T.stepOut c_mid (hsplit j.castSucc).choose_spec.choose := by
      intro j
      have hsw := (hstep j).2
      rw [(hsplit j.castSucc).choose_spec.choose_spec.1] at hsw
      obtain ⟨cm, pre', suf', hEq, h1, h2⟩ := hsw.split_append
      cases h2 with
      | @cons _ _ _ _ d_out _ _ hs hnil =>
        cases hnil with
        | nil =>
          let pre_s := (hsplit j.succ).choose
          let d_s := (hsplit j.succ).choose_spec.choose
          have h2eq : ws j.succ = pre_s ++ [d_s] := (hsplit j.succ).choose_spec.choose_spec.1
          rw [h2eq] at hEq
          have hlen_eq : pre_s.length = pre'.length := by
            rw [(hsplit j.succ).choose_spec.choose_spec.2, h1.length_eq,
              (hsplit j.castSucc).choose_spec.choose_spec.2]
          have hpre_eq : pre_s = pre' := List.append_inj_left hEq hlen_eq
          have hd_eq : d_s = d_out := by
            rw [hpre_eq] at hEq
            exact (List.cons.inj (List.append_cancel_left hEq)).1
          rw [← hpre_eq] at h1
          rw [← hd_eq] at hs
          exact ⟨cm, h1, hs⟩
    let c' : Fin (m + 1) → Q := Fin.cases q_mid (fun j => (hchain j).choose)
    let outs : Fin (m + 1) → List Δ := fun i => (hsplit i).choose
    let y : Fin (m + 1) → Δ := fun i => (hsplit i).choose_spec.choose
    have h0_split : outs 0 = out_w ∧ y 0 = d_end := by
      have h1 : ws 0 = outs 0 ++ [y 0] := (hsplit 0).choose_spec.choose_spec.1
      rw [hws0] at h1
      have hlen : (outs 0).length = out_w.length := by
        rw [(hsplit 0).choose_spec.choose_spec.2, hsw0.length_eq]
      have hpre := List.append_inj_left h1.symm hlen
      rw [hpre] at h1
      exact ⟨hpre, (List.cons.inj (List.append_cancel_left h1.symm)).1⟩
    have hfrom : (s, c') ∈ (T.toExactSweepsNFA m).evalFrom {(s, s)} w := by
      refine (evalFrom_toExactSweepsNFA_iff T m s s c' w).2 ⟨outs, ?_, fun j => ?_⟩
      · simpa [s, c', h0_split.1] using hsw0
      · exact (hchain j).choose_spec.1
    refine ⟨(s, c'), ⟨e, ⟨y, ?_, fun j => (hchain j).choose_spec.2⟩, ?_, hel ▸ hacc⟩, ?_⟩
    · simpa [c', he0, h0_split.2] using hend0
    · intro j
      exact ⟨rfl, (hstep j).1⟩
    · rw [NFA.eval, NFA.mem_evalFrom_iff_exists]
      rw [NFA.mem_evalFrom_iff_exists] at hfrom
      obtain ⟨_, rfl, h⟩ := hfrom
      exact ⟨(s, s), ⟨rfl, rfl⟩, h⟩

/-- Every `NIUFST` making at most `k` sweeps accepts a regular language
(Kutrib, Malcher, Mereghetti, & Palano 2022). -/
theorem niufst_bounded_sweeps_isRegular {Q : Type u} {α : Type v} {Δ : Type w}
    [Finite Q] (T : NIUFST Q α Δ) (k : ℕ) (hbound : T.MakesAtMostSweeps k) :
    T.language.IsRegular := by
  have : Fintype Q := Fintype.ofFinite Q
  have hlang : T.language = ⨆ idx : Fin k, (T.toExactSweepsNFA idx.val).accepts := by
    ext w
    rw [mem_language_iff, Language.mem_iSup]
    constructor
    · rintro ⟨r, q₁, out₁, q_f, out_f, hfirst, hiter, hacc⟩
      have hrk : r < k := hbound w r q₁ q_f out₁ out_f hfirst hiter
      refine ⟨⟨r, hrk⟩, ?_⟩
      rw [toExactSweepsNFA_accepts]
      exact ⟨q₁, out₁, q_f, out_f, hfirst, hiter, hacc⟩
    · rintro ⟨idx, hmem⟩
      rw [toExactSweepsNFA_accepts] at hmem
      exact ⟨idx.val, hmem⟩
  rw [hlang]
  suffices ∀ (n : ℕ) (f : Fin n → Language α),
      (∀ i, (f i).IsRegular) → (⨆ i : Fin n, f i).IsRegular by
    refine this k (fun idx => (T.toExactSweepsNFA idx.val).accepts) (fun idx => ?_)
    rw [Language.isRegular_iff]
    let N := T.toExactSweepsNFA idx.val
    exact ⟨Set ((Fin (idx.val + 1) → Q) × (Fin (idx.val + 1) → Q)), inferInstance,
      N.toDFA, N.toDFA_correct⟩
  intro n
  induction n with
  | zero =>
    intro f _
    have hbot : (⨆ i : Fin 0, f i) = 0 := iSup_of_empty f
    rw [hbot, Language.isRegular_iff]
    refine ⟨Unit, inferInstance, ⟨fun _ _ => (), (), ∅⟩, ?_⟩
    ext w
    simp [DFA.mem_accepts]
  | succ n ih =>
    intro f hf
    have hsplit : (⨆ i : Fin (n + 1), f i) = f 0 + ⨆ j : Fin n, f j.succ := by
      ext w
      simp only [Language.mem_iSup, Language.mem_add]
      constructor
      · rintro ⟨i, hi⟩
        exact Fin.cases (fun h => Or.inl h) (fun j h => Or.inr ⟨j, h⟩) i hi
      · rintro (h0 | ⟨j, hj⟩)
        · exact ⟨0, h0⟩
        · exact ⟨j.succ, hj⟩
    rw [hsplit]
    exact (hf 0).add (ih (fun j => f j.succ) (fun j => hf j.succ))

end NIUFST

/-- Every `nrNFAwtl` (or `nrDFAwtl`) making at most `k ≥ 1` sweeps accepts a regular language. -/
theorem nrnfawtl_bounded_sweeps_isRegular {Q : Type u} {α : Type v} [Finite Q]
    (M : TranslucentNFA Q α) (k : ℕ) (hk : 1 ≤ k) (hbound : M.MakesAtMostSweeps k) :
    M.nrLanguage.IsRegular := by
  have : Fintype Q := Fintype.ofFinite Q
  obtain ⟨T, hTbound, hTlang⟩ := M.exists_niufst_of_nrnfawtl_bounded_sweeps k hk hbound
  rw [← hTlang]
  exact T.niufst_bounded_sweeps_isRegular k hTbound

end

end Papers.arxiv_2606_26683
