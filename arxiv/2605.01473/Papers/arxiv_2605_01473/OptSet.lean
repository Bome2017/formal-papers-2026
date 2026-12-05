module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoru Iwata, Haruto Konno, "A Unified
   Approach to Minimizing Symmetric Submodular Functions", arXiv:2605.01473,
   https://arxiv.org/abs/2605.01473. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import Cslib.Foundations.Control.Monad.IsMonadHom
public import CslibFrontier.Algorithms.Lean.Query.Submodular.ValueQuery
public import Papers.arxiv_2605_01473.Orderings

import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Algorithm `OptSet` and Correctness

This module formalizes **Algorithm 1 (`\OptSet(V, f)`)** and the correctness
half of **Theorem 3** from Satoru Iwata and Haruto
Konno, *A Unified Approach to Minimizing Symmetric Submodular Functions* (`arXiv:2605.01473`),
Section 3 & Section 5:

- `optSetWithFinderM`, `optSetM`, `optSet`, `optSetQuery`, `optSetMCQuery`: monadic, pure, and
  `ValueQuery` implementations of `OptSet`.
- `eval_optSetQuery`, `eval_optSetQuery_oracleOf`: naturality bridges from `FreeM (ValueQuery V ℝ)`
  to pure `optSet`.
- `optSetWithFinder_spec`, `optSet_spec`: for every symmetric submodular function
  `f : Finset V → ℝ` on `|V| ≥ 2` and every `α ∈ [-1, 1]`, `OptSet` returns a nontrivial minimizer
  of `f`.

See `Papers.arxiv_2605_01473.OptSetQuery` for the exact `O(n^3)` value-oracle query complexity
bounds and combined Theorem 3 statement.
-/

public section

open Finset
open Cslib (IsMonadHom)
open Cslib.Query (ValueQuery)
open Cslib.WeightedCut (IsNonTrivialCut)

namespace Papers.arxiv_2605_01473

/-! ### Algorithm 1 (`\OptSet(V, f)`) Definitions -/

section OptSetAlgorithm

/-- Output of `OptSet`: a vertex subset `cut` together with its evaluated value `val = f cut`. -/
@[ext]
structure OptSetResult (V : Type) where
  /-- Selected vertex subset. -/
  cut : Finset V
  /-- Objective value `f cut`. -/
  val : ℝ

/-- Output of one contractible-pair search phase: the last two active blocks `(fst, snd)` together
with their evaluated values `fstVal = f fst` and `sndVal = f snd`. -/
@[ext]
structure PairSearchResult (V : Type) where
  /-- First block of the returned pair (`u`). -/
  fst : Finset V
  /-- Second block of the returned pair (`v`). -/
  snd : Finset V
  /-- Value `f fst`. -/
  fstVal : ℝ
  /-- Value `f snd`. -/
  sndVal : ℝ

/-- Remove the first entry whose block equals `p`. -/
@[expose] def eraseFirstBlock {V : Type} [DecidableEq V] (p : Finset V) :
    List (Finset V × ℝ) → List (Finset V × ℝ)
  | [] => []
  | (b, sb) :: cs => if b = p then cs else (b, sb) :: eraseFirstBlock p cs

/-- Precompute `ask b` for every active block `b ∈ bs`. -/
@[expose] def evalSingletonsM {m : Type → Type*} [Monad m] {V : Type}
    (ask : Finset V → m ℝ) : List (Finset V) → m (List (Finset V × ℝ))
  | [] => pure []
  | b :: bs => do
    let v ← ask b
    let rest ← evalSingletonsM ask bs
    pure ((b, v) :: rest)

/-- Contract two active blocks `s` and `t` into `s ∪ t` in the active partition list. -/
@[expose] def mergeBlockPair {V : Type} [DecidableEq V]
    (s t : Finset V) (blocks : List (Finset V)) : List (Finset V) :=
  (s ∪ t) :: ((blocks.erase s).erase t)

/-- Scan remaining candidate blocks `cs` left-to-right, minimizing `f (A ∪ b) + α * f b`. -/
@[expose] noncomputable def alphaScanM {m : Type → Type*} [Monad m] {V : Type} [DecidableEq V]
    (α : ℝ) (ask : Finset V → m ℝ) (A best : Finset V) (bestVal bestKey : ℝ) :
    List (Finset V × ℝ) → m (Finset V × ℝ)
  | [] => pure (best, bestVal)
  | (b, sb) :: cs => do
    let vb ← ask (A ∪ b)
    let key := vb + α * sb
    if key < bestKey then
      alphaScanM α ask A b sb key cs
    else
      alphaScanM α ask A best bestVal bestKey cs

/-- Perform `k` greedy `α`-ordering selection steps on `c₀ :: cs`, returning the last two blocks
together with their cached singleton values. -/
@[expose] noncomputable def alphaSearchStepsM {m : Type → Type*} [Monad m] {V : Type}
    [DecidableEq V] (α : ℝ) (ask : Finset V → m ℝ) :
    ℕ → Finset V → Finset V → ℝ → Finset V × ℝ → List (Finset V × ℝ) → m (PairSearchResult V)
  | 0, _, prev, prevVal, (t, st), _ => pure ⟨prev, t, prevVal, st⟩
  | _ + 1, _, prev, prevVal, (t, st), [] => pure ⟨prev, t, prevVal, st⟩
  | k + 1, A, prev, prevVal, c₀, c₁ :: cs => do
    let v₀ ← ask (A ∪ c₀.1)
    let best ← alphaScanM α ask A c₀.1 c₀.2 (v₀ + α * c₀.2) (c₁ :: cs)
    match eraseFirstBlock best.1 (c₀ :: c₁ :: cs) with
    | [] => pure ⟨prev, c₀.1, prevVal, c₀.2⟩
    | d₀ :: ds => alphaSearchStepsM α ask k (A ∪ best.1) best.1 best.2 d₀ ds

/-- Compute the last two active blocks `(u, v)` of an `α`-ordering of `b₀ :: b₁ :: bs`, together
with `f u` and `f v`. -/
@[expose] noncomputable def alphaSearchM {m : Type → Type*} [Monad m] {V : Type} [DecidableEq V]
    (α : ℝ) (ask : Finset V → m ℝ) (b₀ b₁ : Finset V) (bs : List (Finset V)) :
    m (PairSearchResult V) := do
  let cands ← evalSingletonsM ask (b₀ :: b₁ :: bs)
  match cands with
  | c₀ :: c₁ :: cs => alphaSearchStepsM α ask (bs.length + 1) ∅ b₀ 0 c₀ (c₁ :: cs)
  | _ => do
    let v₀ ← ask b₀
    let v₁ ← ask b₁
    pure ⟨b₀, b₁, v₀, v₁⟩

/-- Recursive contraction loop of **Algorithm 1 (`\OptSet(V, f)`)**,
parameterized by an arbitrary pair-finding subroutine `findPair`. -/
@[expose] noncomputable def optSetWithFinderRecM {m : Type → Type*} [Monad m] {V : Type}
    [DecidableEq V]
    (findPair : Finset V → Finset V → List (Finset V) → m (PairSearchResult V))
    (ask : Finset V → m ℝ) : ℕ → List (Finset V) → m (OptSetResult V)
  | 0, b₀ :: _ :: _ => do
    let v₀ ← ask b₀
    pure ⟨b₀, v₀⟩
  | steps + 1, b₀ :: b₁ :: bs => do
    let pair ← findPair b₀ b₁ bs
    let recRes ← optSetWithFinderRecM findPair ask steps
      (mergeBlockPair pair.fst pair.snd (b₀ :: b₁ :: bs))
    let total := (b₀ :: b₁ :: bs).foldr (· ∪ ·) ∅
    let yCut := if pair.fst ∪ pair.snd ⊆ recRes.cut then total \ recRes.cut else recRes.cut
    let r₁ : OptSetResult V :=
      if pair.fstVal < recRes.val then ⟨pair.fst, pair.fstVal⟩ else ⟨yCut, recRes.val⟩
    let r₂ : OptSetResult V :=
      if pair.sndVal < r₁.val then ⟨pair.snd, pair.sndVal⟩ else r₁
    pure r₂
  | _, _ => do
    let v ← ask ∅
    pure ⟨∅, v⟩

/-- Monadic **Algorithm 1 (`\OptSet(V, f)`)** parameterized by a pair-finding subroutine `findPair`
on ground list `vs`. -/
@[expose] noncomputable def optSetWithFinderM {m : Type → Type*} [Monad m] {V : Type}
    [DecidableEq V]
    (findPair : Finset V → Finset V → List (Finset V) → m (PairSearchResult V))
    (ask : Finset V → m ℝ) (vs : List V) : m (OptSetResult V) :=
  let u := vs.eraseDups
  optSetWithFinderRecM findPair ask (u.length - 2) (u.map ({·}))

/-- Monadic **Algorithm 1 (`\OptSet(V, f)`)** instantiated with `α`-ordering pair search. -/
@[expose] noncomputable def optSetM {m : Type → Type*} [Monad m] {V : Type} [DecidableEq V]
    (α : ℝ) (ask : Finset V → m ℝ) (vs : List V) : m (OptSetResult V) :=
  optSetWithFinderM (alphaSearchM α ask) ask vs

/-- Pure **Algorithm 1 (`\OptSet(V, f)`)** instantiated with `α`-ordering pair search. -/
@[expose] noncomputable def optSet {V : Type} [DecidableEq V] (α : ℝ) (f : Finset V → ℝ)
    (vs : List V) : OptSetResult V :=
  Id.run (optSetM (m := Id) α (fun S ↦ pure (f S)) vs)

/-- Value-oracle query tree for **Algorithm 1 (`\OptSet(V, f)`)** using `α`-ordering pair search
in `FreeM (ValueQuery V ℝ)`. -/
@[expose] noncomputable def optSetQuery {V : Type} [DecidableEq V] (α : ℝ) (vs : List V) :
    Cslib.FreeM (ValueQuery V ℝ) (OptSetResult V) :=
  optSetM α ValueQuery.ask vs

/-- Value-oracle query tree for **Algorithm 1 (`\OptSet(V, f)`)** using MC-ordering (`α = 0`). -/
@[expose] noncomputable def optSetMCQuery {V : Type} [DecidableEq V] (vs : List V) :
    Cslib.FreeM (ValueQuery V ℝ) (OptSetResult V) :=
  optSetQuery 0 vs

/-- Value-oracle query tree for **Algorithm 1 (`\OptSet(V, f)`)** with an arbitrary value-oracle
pair finder `findPair`. -/
@[expose] noncomputable def optSetWithFinderQuery {V : Type} [DecidableEq V]
    (findPair : Finset V → Finset V → List (Finset V) →
      Cslib.FreeM (ValueQuery V ℝ) (PairSearchResult V))
    (vs : List V) : Cslib.FreeM (ValueQuery V ℝ) (OptSetResult V) :=
  optSetWithFinderM findPair ValueQuery.ask vs

/-- Equation lemma for `evalSingletonsM` on the empty list. -/
theorem evalSingletonsM_nil {m : Type → Type*} [Monad m] {V : Type} (ask : Finset V → m ℝ) :
    evalSingletonsM ask [] = pure [] := rfl

/-- Equation lemma for `evalSingletonsM` on a cons list. -/
theorem evalSingletonsM_cons {m : Type → Type*} [Monad m] {V : Type} (ask : Finset V → m ℝ)
    (b : Finset V) (bs : List (Finset V)) :
    evalSingletonsM ask (b :: bs) = (do
      let v ← ask b
      let rest ← evalSingletonsM ask bs
      pure ((b, v) :: rest)) := rfl

/-- Equation lemma for `alphaScanM` on the empty list. -/
theorem alphaScanM_nil {m : Type → Type*} [Monad m] {V : Type} [DecidableEq V]
    (α : ℝ) (ask : Finset V → m ℝ) (A best : Finset V) (bestVal bestKey : ℝ) :
    alphaScanM α ask A best bestVal bestKey [] = pure (best, bestVal) := rfl

/-- Equation lemma for `alphaScanM` on a cons list. -/
theorem alphaScanM_cons {m : Type → Type*} [Monad m] {V : Type} [DecidableEq V]
    (α : ℝ) (ask : Finset V → m ℝ) (A best : Finset V) (bestVal bestKey : ℝ)
    (b : Finset V) (sb : ℝ) (cs : List (Finset V × ℝ)) :
    alphaScanM α ask A best bestVal bestKey ((b, sb) :: cs) = (do
      let vb ← ask (A ∪ b)
      let key := vb + α * sb
      if key < bestKey then alphaScanM α ask A b sb key cs
      else alphaScanM α ask A best bestVal bestKey cs) := rfl

/-- Equation lemma for `alphaSearchStepsM` at step `0`. -/
theorem alphaSearchStepsM_zero {m : Type → Type*} [Monad m] {V : Type} [DecidableEq V]
    (α : ℝ) (ask : Finset V → m ℝ) (A prev : Finset V) (prevVal : ℝ)
    (t : Finset V) (st : ℝ) (cs : List (Finset V × ℝ)) :
    alphaSearchStepsM α ask 0 A prev prevVal (t, st) cs = pure ⟨prev, t, prevVal, st⟩ := rfl

/-- Equation lemma for `alphaSearchStepsM` at `k + 1` with a non-empty tail `c₁ :: cs`. -/
theorem alphaSearchStepsM_succ_cons {m : Type → Type*} [Monad m] {V : Type} [DecidableEq V]
    (α : ℝ) (ask : Finset V → m ℝ) (k : ℕ) (A prev : Finset V) (prevVal : ℝ)
    (c₀ c₁ : Finset V × ℝ) (cs : List (Finset V × ℝ)) :
    alphaSearchStepsM α ask (k + 1) A prev prevVal c₀ (c₁ :: cs) = (do
      let v₀ ← ask (A ∪ c₀.1)
      let best ← alphaScanM α ask A c₀.1 c₀.2 (v₀ + α * c₀.2) (c₁ :: cs)
      match eraseFirstBlock best.1 (c₀ :: c₁ :: cs) with
      | [] => pure ⟨prev, c₀.1, prevVal, c₀.2⟩
      | d₀ :: ds => alphaSearchStepsM α ask k (A ∪ best.1) best.1 best.2 d₀ ds) := rfl

/-- Expansion of `alphaSearchM` in terms of `evalSingletonsM` and `alphaSearchStepsM`. -/
theorem alphaSearchM_eq {m : Type → Type*} [Monad m] {V : Type} [DecidableEq V]
    (α : ℝ) (ask : Finset V → m ℝ) (b₀ b₁ : Finset V) (bs : List (Finset V)) :
    alphaSearchM α ask b₀ b₁ bs = (do
      let cands ← evalSingletonsM ask (b₀ :: b₁ :: bs)
      match cands with
      | c₀ :: c₁ :: cs => alphaSearchStepsM α ask (bs.length + 1) ∅ b₀ 0 c₀ (c₁ :: cs)
      | _ => do
        let v₀ ← ask b₀
        let v₁ ← ask b₁
        pure ⟨b₀, b₁, v₀, v₁⟩) := rfl

/-- Equation lemma for `optSetWithFinderRecM` at step `0` on `≥ 2` blocks. -/
theorem optSetWithFinderRecM_zero_pair {m : Type → Type*} [Monad m] {V : Type} [DecidableEq V]
    (findPair : Finset V → Finset V → List (Finset V) → m (PairSearchResult V))
    (ask : Finset V → m ℝ) (b₀ b₁ : Finset V) (bs : List (Finset V)) :
    optSetWithFinderRecM findPair ask 0 (b₀ :: b₁ :: bs) = (do
      let v₀ ← ask b₀
      pure ⟨b₀, v₀⟩) := rfl

/-- Equation lemma for `optSetWithFinderRecM` at step `steps + 1` on `≥ 2` blocks. -/
theorem optSetWithFinderRecM_succ_pair {m : Type → Type*} [Monad m] {V : Type} [DecidableEq V]
    (findPair : Finset V → Finset V → List (Finset V) → m (PairSearchResult V))
    (ask : Finset V → m ℝ) (steps : ℕ) (b₀ b₁ : Finset V) (bs : List (Finset V)) :
    optSetWithFinderRecM findPair ask (steps + 1) (b₀ :: b₁ :: bs) = (do
      let pair ← findPair b₀ b₁ bs
      let recRes ← optSetWithFinderRecM findPair ask steps
        (mergeBlockPair pair.fst pair.snd (b₀ :: b₁ :: bs))
      let total := (b₀ :: b₁ :: bs).foldr (· ∪ ·) ∅
      let yCut := if pair.fst ∪ pair.snd ⊆ recRes.cut then total \ recRes.cut else recRes.cut
      let r₁ : OptSetResult V :=
        if pair.fstVal < recRes.val then ⟨pair.fst, pair.fstVal⟩ else ⟨yCut, recRes.val⟩
      let r₂ : OptSetResult V :=
        if pair.sndVal < r₁.val then ⟨pair.snd, pair.sndVal⟩ else r₁
      pure r₂) := rfl

/-- Equation lemma for `optSetWithFinderRecM` on `[]`. -/
theorem optSetWithFinderRecM_nil {m : Type → Type*} [Monad m] {V : Type} [DecidableEq V]
    (findPair : Finset V → Finset V → List (Finset V) → m (PairSearchResult V))
    (ask : Finset V → m ℝ) (steps : ℕ) :
    optSetWithFinderRecM findPair ask steps [] = (do let v ← ask ∅; pure ⟨∅, v⟩) := by
  cases steps <;> rfl

/-- Equation lemma for `optSetWithFinderRecM` on a singleton block list. -/
theorem optSetWithFinderRecM_singleton {m : Type → Type*} [Monad m] {V : Type} [DecidableEq V]
    (findPair : Finset V → Finset V → List (Finset V) → m (PairSearchResult V))
    (ask : Finset V → m ℝ) (steps : ℕ) (b : Finset V) :
    optSetWithFinderRecM findPair ask steps [b] = (do let v ← ask ∅; pure ⟨∅, v⟩) := by
  cases steps <;> rfl

/-- Expansion of `optSetQuery` into `optSetWithFinderRecM`. -/
theorem optSetQuery_eq_rec {V : Type} [DecidableEq V] (α : ℝ) (vs : List V) :
    optSetQuery α vs = optSetWithFinderRecM (alphaSearchM α ValueQuery.ask) ValueQuery.ask
      (vs.eraseDups.length - 2) (vs.eraseDups.map ({·})) := rfl

/-- Expansion of `optSetWithFinderQuery` into `optSetWithFinderRecM`. -/
theorem optSetWithFinderQuery_eq_rec {V : Type} [DecidableEq V]
    (findPair : Finset V → Finset V → List (Finset V) →
      Cslib.FreeM (ValueQuery V ℝ) (PairSearchResult V))
    (vs : List V) :
    optSetWithFinderQuery findPair vs = optSetWithFinderRecM findPair ValueQuery.ask
      (vs.eraseDups.length - 2) (vs.eraseDups.map ({·})) := rfl

end OptSetAlgorithm

/-! ### Monad-Homomorphism Naturality Bridges -/

section MonadBridges

variable {V : Type} {m : Type → Type*} {n : Type → Type*} [Monad m] [Monad n]

private theorem map_evalSingletonsM {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (ask : Finset V → m ℝ) (bs : List (Finset V)) :
    φ (evalSingletonsM ask bs) = evalSingletonsM (fun S ↦ φ (ask S)) bs := by
  induction bs with
  | nil => simp [evalSingletonsM, hφ.map_pure]
  | cons b bs ih =>
    simp only [evalSingletonsM, hφ.map_bind]
    congr 1 with v : 1
    simp only [ih, hφ.map_pure]

private theorem map_alphaScanM [DecidableEq V] {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (α : ℝ) (ask : Finset V → m ℝ) (A best : Finset V) (bestVal bestKey : ℝ)
    (cs : List (Finset V × ℝ)) :
    φ (alphaScanM α ask A best bestVal bestKey cs) =
      alphaScanM α (fun S ↦ φ (ask S)) A best bestVal bestKey cs := by
  induction cs generalizing best bestVal bestKey with
  | nil => simp [alphaScanM, hφ.map_pure]
  | cons c cs ih =>
    rcases c with ⟨b, sb⟩
    simp only [alphaScanM, hφ.map_bind]
    congr 1 with vb : 1
    split_ifs <;> exact ih _ _ _

private theorem map_alphaSearchStepsM [DecidableEq V] {φ : {γ : Type} → m γ → n γ}
    (hφ : IsMonadHom m n φ) (α : ℝ) (ask : Finset V → m ℝ) (k : ℕ)
    (A prev : Finset V) (prevVal : ℝ) (c₀ : Finset V × ℝ) (cs : List (Finset V × ℝ)) :
    φ (alphaSearchStepsM α ask k A prev prevVal c₀ cs) =
      alphaSearchStepsM α (fun S ↦ φ (ask S)) k A prev prevVal c₀ cs := by
  induction k generalizing A prev prevVal c₀ cs with
  | zero =>
    rcases c₀ with ⟨t, st⟩
    simp [alphaSearchStepsM, hφ.map_pure]
  | succ k ih =>
    cases cs with
    | nil =>
      rcases c₀ with ⟨t, st⟩
      simpa only [alphaSearchStepsM] using hφ.map_pure (⟨prev, t, prevVal, st⟩ : PairSearchResult V)
    | cons c₁ cs' =>
      simp only [alphaSearchStepsM, hφ.map_bind]
      congr 1 with v₀ : 1
      simp only [map_alphaScanM hφ]
      congr 1 with best : 1
      cases eraseFirstBlock best.1 (c₀ :: c₁ :: cs') with
      | nil => exact hφ.map_pure _
      | cons d₀ ds => exact ih _ _ _ _ _

private theorem map_alphaSearchM [DecidableEq V] {φ : {γ : Type} → m γ → n γ}
    (hφ : IsMonadHom m n φ) (α : ℝ) (ask : Finset V → m ℝ)
    (b₀ b₁ : Finset V) (bs : List (Finset V)) :
    φ (alphaSearchM α ask b₀ b₁ bs) = alphaSearchM α (fun S ↦ φ (ask S)) b₀ b₁ bs := by
  simp only [alphaSearchM, hφ.map_bind, map_evalSingletonsM hφ]
  congr 1 with cands : 1
  cases cands with
  | nil =>
    simp only [hφ.map_bind]
    congr 1 with v₀ : 1
    congr 1 with v₁ : 1
    exact hφ.map_pure _
  | cons c₀ rest =>
    cases rest with
    | nil =>
      simp only [hφ.map_bind]
      congr 1 with v₀ : 1
      congr 1 with v₁ : 1
      exact hφ.map_pure _
    | cons c₁ cs =>
      exact map_alphaSearchStepsM hφ α ask _ _ _ _ _ _

private theorem map_optSetWithFinderRecM [DecidableEq V] {φ : {γ : Type} → m γ → n γ}
    (hφ : IsMonadHom m n φ)
    (findPair₁ : Finset V → Finset V → List (Finset V) → m (PairSearchResult V))
    (findPair₂ : Finset V → Finset V → List (Finset V) → n (PairSearchResult V))
    (hfp : ∀ b₀ b₁ bs, φ (findPair₁ b₀ b₁ bs) = findPair₂ b₀ b₁ bs)
    (ask : Finset V → m ℝ) (steps : ℕ) (blocks : List (Finset V)) :
    φ (optSetWithFinderRecM findPair₁ ask steps blocks) =
      optSetWithFinderRecM findPair₂ (fun S ↦ φ (ask S)) steps blocks := by
  induction steps generalizing blocks with
  | zero =>
    rcases blocks with _ | ⟨_, _ | ⟨_, _⟩⟩ <;>
      simp only [optSetWithFinderRecM, hφ.map_bind] <;>
      congr 1 with v : 1 <;> exact hφ.map_pure _
  | succ steps ih =>
    rcases blocks with _ | ⟨b₀, _ | ⟨b₁, bs⟩⟩
    · simp only [optSetWithFinderRecM, hφ.map_bind]
      congr 1 with v : 1; exact hφ.map_pure _
    · simp only [optSetWithFinderRecM, hφ.map_bind]
      congr 1 with v : 1; exact hφ.map_pure _
    · simp only [optSetWithFinderRecM, hφ.map_bind, hfp]
      congr 1 with pair : 1
      simp only [ih]
      congr 1 with recRes : 1
      exact hφ.map_pure _

/-- Evaluating `optSetQuery α vs` against any oracle agrees with pure `optSet`. -/
theorem eval_optSetQuery [DecidableEq V] (α : ℝ)
    (oracle : {ι : Type} → ValueQuery V ℝ ι → ι) (vs : List V) :
    (optSetQuery α vs).eval oracle = optSet α (fun S ↦ oracle (.value S)) vs :=
  Id.pure_injective <| by
    have hhom := Cslib.FreeM.isMonadHom_pure_eval oracle
    have hmap := map_optSetWithFinderRecM hhom (alphaSearchM α ValueQuery.ask)
      (alphaSearchM α (fun S ↦ pure (oracle (.value S))))
      (fun b₀ b₁ bs ↦ by
        simpa [ValueQuery.eval_ask] using map_alphaSearchM hhom α ValueQuery.ask b₀ b₁ bs)
      ValueQuery.ask (vs.eraseDups.length - 2) (vs.eraseDups.map ({·}))
    simpa [optSetQuery, optSet, optSetM, optSetWithFinderM, ValueQuery.eval_ask] using hmap

/-- Evaluating `optSetQuery α vs` against `ValueQuery.oracleOf f` yields `optSet α f vs`. -/
theorem eval_optSetQuery_oracleOf [DecidableEq V] (α : ℝ) (f : Finset V → ℝ) (vs : List V) :
    (optSetQuery α vs).eval (ValueQuery.oracleOf f) = optSet α f vs := by
  simpa using eval_optSetQuery α (ValueQuery.oracleOf f) vs

end MonadBridges

/-! ### Active Block Partitions and Semantic API for `eraseFirstBlock` / `mergeBlockPair` -/

section BlockPartitions

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
/-- A list of nonempty pairwise disjoint blocks has no duplicates. -/
theorem nodup_of_pairwise_disjoint_nonempty :
    ∀ {blocks : List (Finset V)},
      (∀ b ∈ blocks, b.Nonempty) → blocks.Pairwise Disjoint → blocks.Nodup
  | [], _, _ => List.nodup_nil
  | b :: bs, hne, hp => by
    obtain ⟨hpair, hrest⟩ := List.pairwise_cons.mp hp
    refine List.nodup_cons.mpr ⟨fun hb ↦ ?_, nodup_of_pairwise_disjoint_nonempty
      (fun c hc ↦ hne c (List.mem_cons_of_mem b hc)) hrest⟩
    obtain ⟨x, hx⟩ := hne b List.mem_cons_self
    exact (Finset.not_disjoint_iff.mpr ⟨x, hx, hx⟩) (hpair b hb)

/-- Erasing an element from a duplicate-free list removes all occurrences of it. -/
theorem notMem_erase_of_nodup {α : Type*} [DecidableEq α] {l : List α} {a : α}
    (h : l.Nodup) : a ∉ l.erase a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    rw [List.erase_cons]
    by_cases hxa : x = a
    · subst hxa; simpa using hx
    · have hbeq : (x == a) = false := beq_eq_false_iff_ne.mpr hxa
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or]
      exact ⟨Ne.symm hxa, ih hxs⟩

omit [DecidableEq V] in
private theorem disjoint_of_pairwise {blocks : List (Finset V)}
    (hdisj : blocks.Pairwise Disjoint) {a b : Finset V}
    (ha : a ∈ blocks) (hb : b ∈ blocks) (hab : a ≠ b) : Disjoint a b := by
  induction blocks with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hdisj
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hab
    · exact hx b hb'
    · exact (hx a ha').symm
    · exact ih hxs ha' hb'

/-- Initial singleton block list `vs.eraseDups.map ({·})` is nonempty, pairwise disjoint, and has
length `vs.toFinset.card`. -/
theorem singletonBlocks_props (vs : List V) (hvs : 2 ≤ vs.toFinset.card) :
    (∀ b ∈ vs.eraseDups.map ({·} : V → Finset V), b.Nonempty) ∧
    (vs.eraseDups.map ({·} : V → Finset V)).Pairwise Disjoint ∧
    (vs.eraseDups.map ({·} : V → Finset V)).length = (vs.eraseDups.length - 2) + 2 ∧
    vs.eraseDups.length = vs.toFinset.card := by
  have hu_len : vs.eraseDups.length = vs.toFinset.card := List.length_eraseDups vs
  refine ⟨List.forall_mem_map.mpr fun v _ ↦ Finset.singleton_nonempty v,
    List.pairwise_map.mpr ((List.nodup_eraseDups vs).imp fun hab ↦
      Finset.disjoint_singleton.mpr hab),
    by rw [List.length_map]; omega, hu_len⟩

private theorem foldr_union_perm {l₁ l₂ : List (Finset V)} (h : l₁.Perm l₂) :
    l₁.foldr (· ∪ ·) ∅ = l₂.foldr (· ∪ ·) ∅ := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.foldr_cons, ih]
  | swap a b l =>
    simp only [List.foldr_cons]
    ext x; simp only [mem_union]; tauto
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem mem_foldr_union_iff {l : List (Finset V)} {x : V} :
    x ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ b ∈ l, x ∈ b := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldr_cons, mem_union, ih, List.mem_cons]
    constructor
    · rintro (hxb | ⟨c, hc, hxc⟩)
      · exact ⟨b, Or.inl rfl, hxb⟩
      · exact ⟨c, Or.inr hc, hxc⟩
    · rintro ⟨c, rfl | hc, hxc⟩
      · exact Or.inl hxc
      · exact Or.inr ⟨c, hc, hxc⟩

omit [DecidableEq V] in
private theorem pairwise_disjoint_perm {l₁ l₂ : List (Finset V)} (h : l₁.Perm l₂)
    (hp : l₁.Pairwise Disjoint) : l₂.Pairwise Disjoint :=
  (h.pairwise_iff (fun {_ _} hd ↦ Disjoint.symm hd)).mp hp

/-- Erasing a present block decreases list length by `1`. -/
theorem length_eraseFirstBlock {p : Finset V} {cs : List (Finset V × ℝ)}
    (h : ∃ s, (p, s) ∈ cs) : (eraseFirstBlock p cs).length + 1 = cs.length := by
  induction cs with
  | nil => rcases h with ⟨_, hm⟩; simp at hm
  | cons c cs ih =>
    rcases c with ⟨b, sb⟩
    simp only [eraseFirstBlock]
    by_cases hbp : b = p
    · simp [hbp]
    · simp only [hbp, ↓reduceIte, List.length_cons]
      have h' : ∃ s, (p, s) ∈ cs := by
        rcases h with ⟨s, hs⟩
        rcases List.mem_cons.mp hs with heq | hmem
        · exact absurd (congrArg Prod.fst heq).symm hbp
        · exact ⟨s, hmem⟩
      have := ih h'
      omega

/-- The block projections of `eraseFirstBlock p cs` are a permutation of `(cs.map Prod.fst).erase
p`. -/
theorem map_fst_eraseFirstBlock_perm {p : Finset V} {cs : List (Finset V × ℝ)}
    (h : ∃ s, (p, s) ∈ cs) :
    ((eraseFirstBlock p cs).map Prod.fst).Perm ((cs.map Prod.fst).erase p) := by
  induction cs with
  | nil => rcases h with ⟨_, hm⟩; simp at hm
  | cons c cs ih =>
    rcases c with ⟨b, sb⟩
    simp only [eraseFirstBlock, List.map_cons, List.erase_cons]
    by_cases hbp : b = p
    · subst hbp
      simp
    · have hbeq : (b == p) = false := beq_eq_false_iff_ne.mpr hbp
      simp only [hbp, ↓reduceIte, hbeq, List.map_cons]
      have h' : ∃ s, (p, s) ∈ cs := by
        rcases h with ⟨s, hs⟩
        rcases List.mem_cons.mp hs with heq | hmem
        · exact absurd (congrArg Prod.fst heq).symm hbp
        · exact ⟨s, hmem⟩
      exact (ih h').cons b

/-- Every entry remaining after `eraseFirstBlock` belonged to the original list. -/
theorem mem_of_mem_eraseFirstBlock {p : Finset V} {cs : List (Finset V × ℝ)}
    {q : Finset V × ℝ} (hq : q ∈ eraseFirstBlock p cs) : q ∈ cs := by
  induction cs with
  | nil => simp [eraseFirstBlock] at hq
  | cons c cs ih =>
    rcases c with ⟨b, sb⟩
    simp only [eraseFirstBlock] at hq
    split_ifs at hq with hbp
    · exact List.mem_cons_of_mem _ hq
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hq')

/-- `eraseFirstBlock` preserves duplicate-free block projections. -/
theorem nodup_fst_eraseFirstBlock (p : Finset V) {cs : List (Finset V × ℝ)}
    (hnd : (cs.map Prod.fst).Nodup) : ((eraseFirstBlock p cs).map Prod.fst).Nodup := by
  induction cs with
  | nil => simp [eraseFirstBlock]
  | cons c cs ih =>
    rcases c with ⟨b, sb⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [eraseFirstBlock]
    split_ifs with hbp
    · exact hnd.2
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, ih hnd.2⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
      exact hnd.1 (List.mem_map.mpr ⟨q, mem_of_mem_eraseFirstBlock hq, rfl⟩)

/-- Merging two distinct blocks preserves nonemptiness, pairwise disjointness, total union, and
decrements the block count by `1`. -/
theorem mergeBlockPair_props {s t : Finset V} {blocks : List (Finset V)}
    (hne : ∀ b ∈ blocks, b.Nonempty) (hdisj : blocks.Pairwise Disjoint)
    (hs : s ∈ blocks) (ht : t ∈ blocks) (hst : s ≠ t) :
    (∀ b ∈ mergeBlockPair s t blocks, b.Nonempty) ∧
    (mergeBlockPair s t blocks).Pairwise Disjoint ∧
    (mergeBlockPair s t blocks).length + 1 = blocks.length ∧
    (mergeBlockPair s t blocks).foldr (· ∪ ·) ∅ = blocks.foldr (· ∪ ·) ∅ := by
  have hnd : blocks.Nodup := nodup_of_pairwise_disjoint_nonempty hne hdisj
  have ht_er : t ∈ blocks.erase s := (List.mem_erase_of_ne hst.symm).mpr ht
  have hrest_sub : ∀ b ∈ (blocks.erase s).erase t, b ∈ blocks ∧ b ≠ s ∧ b ≠ t := by
    intro b hb
    have hnd1 : (blocks.erase s).Nodup := hnd.erase s
    have hbt : b ≠ t := fun h ↦ by
      subst h
      exact (notMem_erase_of_nodup hnd1) hb
    have hb1 : b ∈ blocks.erase s := List.mem_of_mem_erase hb
    have hbs : b ≠ s := fun h ↦ by
      subst h
      exact (notMem_erase_of_nodup hnd) hb1
    exact ⟨List.mem_of_mem_erase hb1, hbs, hbt⟩
  have hne' : ∀ b ∈ mergeBlockPair s t blocks, b.Nonempty := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact (hne s hs).mono Finset.subset_union_left
    · exact hne b (hrest_sub b hb').1
  have hdisj' : (mergeBlockPair s t blocks).Pairwise Disjoint := by
    rw [mergeBlockPair, List.pairwise_cons]
    refine ⟨fun b hb ↦ ?_, (hdisj.erase s).erase t⟩
    obtain ⟨hbmem, hbs, hbt⟩ := hrest_sub b hb
    exact Finset.disjoint_union_left.mpr
      ⟨disjoint_of_pairwise hdisj hs hbmem hbs.symm,
        disjoint_of_pairwise hdisj ht hbmem hbt.symm⟩
  have hlen' : (mergeBlockPair s t blocks).length + 1 = blocks.length := by
    have h1 : (blocks.erase s).length + 1 = blocks.length := by
      rw [List.length_erase_of_mem hs]
      have hpos : 0 < blocks.length := List.length_pos_of_mem hs
      omega
    have h2 : ((blocks.erase s).erase t).length + 1 = (blocks.erase s).length := by
      rw [List.length_erase_of_mem ht_er]
      have hpos : 0 < (blocks.erase s).length := List.length_pos_of_mem ht_er
      omega
    simp only [mergeBlockPair, List.length_cons]
    omega
  have hfold' : (mergeBlockPair s t blocks).foldr (· ∪ ·) ∅ = blocks.foldr (· ∪ ·) ∅ := by
    ext x
    simp only [mem_foldr_union_iff, mergeBlockPair, List.mem_cons]
    constructor
    · rintro ⟨b, rfl | hb, hxb⟩
      · rcases mem_union.mp hxb with hxs | hxt
        · exact ⟨s, hs, hxs⟩
        · exact ⟨t, ht, hxt⟩
      · exact ⟨b, (hrest_sub b hb).1, hxb⟩
    · rintro ⟨b, hb, hxb⟩
      by_cases hbs : b = s
      · exact ⟨s ∪ t, Or.inl rfl, mem_union_left t (hbs ▸ hxb)⟩
      · by_cases hbt : b = t
        · exact ⟨s ∪ t, Or.inl rfl, mem_union_right s (hbt ▸ hxb)⟩
        · refine ⟨b, Or.inr ?_, hxb⟩
          exact (List.mem_erase_of_ne hbt).mpr ((List.mem_erase_of_ne hbs).mpr hb)
  exact ⟨hne', hdisj', hlen', hfold'⟩

/-- A subset `C` respects an active block partition `blocks` if every block is either contained in
`C` or disjoint from `C`. -/
def RespectsBlocks (blocks : List (Finset V)) (C : Finset V) : Prop :=
  ∀ b ∈ blocks, b ⊆ C ∨ Disjoint b C

/-- Two distinct active blocks `(u, v)` form a **contractible pair on `blocks`** with respect to
`f` if every `blocks`-respecting cut separating `u` and `v` has value at least `min_{b ∈ blocks}
f b`. -/
def IsBlockContractiblePair (f : Finset V → ℝ) (blocks : List (Finset V)) (u v : Finset V) :
    Prop :=
  u ∈ blocks ∧ v ∈ blocks ∧ u ≠ v ∧
    ∀ C : Finset V, RespectsBlocks blocks C → (u ⊆ C ↔ Disjoint v C) →
      ∃ b ∈ blocks, f b ≤ f C

private theorem respectsBlocks_merge {blocks : List (Finset V)} {u v C : Finset V}
    (hu_ne : u.Nonempty) (hv_ne : v.Nonempty)
    (hu : u ∈ blocks) (hv : v ∈ blocks) (hresp : RespectsBlocks blocks C)
    (hnotsep : ¬ (u ⊆ C ↔ Disjoint v C)) :
    RespectsBlocks (mergeBlockPair u v blocks) C := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb'
  · rcases hresp u hu with huC | huD <;> rcases hresp v hv with hvC | hvD
    · exact Or.inl (Finset.union_subset huC hvC)
    · exact absurd ⟨fun _ ↦ hvD, fun _ ↦ huC⟩ hnotsep
    · exfalso
      apply hnotsep
      refine ⟨fun huC ↦ ?_, fun hvD ↦ ?_⟩
      · obtain ⟨x, hx⟩ := hu_ne
        exact absurd (huC hx) (Finset.disjoint_left.mp huD hx)
      · obtain ⟨x, hx⟩ := hv_ne
        exact absurd (hvC hx) (Finset.disjoint_left.mp hvD hx)
    · exact Or.inr (Finset.disjoint_union_left.mpr ⟨huD, hvD⟩)
  · exact hresp b (List.mem_of_mem_erase (List.mem_of_mem_erase hb'))

private theorem respectsBlocks_of_merge {blocks : List (Finset V)} {u v C : Finset V}
    (hresp : RespectsBlocks (mergeBlockPair u v blocks) C) :
    RespectsBlocks blocks C := by
  intro b hb
  by_cases hbu : b = u
  · rw [hbu]
    rcases hresp (u ∪ v) List.mem_cons_self with hsub | hdisj
    · exact Or.inl (Finset.subset_union_left.trans hsub)
    · exact Or.inr (Finset.disjoint_union_left.mp hdisj).1
  · by_cases hbv : b = v
    · rw [hbv]
      rcases hresp (u ∪ v) List.mem_cons_self with hsub | hdisj
      · exact Or.inl (Finset.subset_union_right.trans hsub)
      · exact Or.inr (Finset.disjoint_union_left.mp hdisj).2
    · exact hresp b (List.mem_cons_of_mem _ ((List.mem_erase_of_ne hbv).mpr
        ((List.mem_erase_of_ne hbu).mpr hb)))

omit [DecidableEq V] in
private theorem respectsBlocks_singleton {blocks : List (Finset V)}
    (hdisj : blocks.Pairwise Disjoint) {b : Finset V} (hb : b ∈ blocks) :
    RespectsBlocks blocks b := by
  intro c hc
  by_cases hcb : c = b
  · exact Or.inl (hcb ▸ Finset.Subset.refl b)
  · exact Or.inr (disjoint_of_pairwise hdisj hc hb hcb)

private theorem respectsBlocks_compl [Fintype V] {blocks : List (Finset V)} {C : Finset V}
    (hresp : RespectsBlocks blocks C) : RespectsBlocks blocks Cᶜ := by
  intro b hb
  rcases hresp b hb with hsub | hdisj
  · exact Or.inr (Finset.disjoint_left.mpr fun x hxb hxc ↦ (mem_compl.mp hxc) (hsub hxb))
  · exact Or.inl (Finset.subset_compl_iff_disjoint_right.mpr hdisj)

omit [DecidableEq V] in
private theorem isNonTrivialCut_mem_blocks [Fintype V] {blocks : List (Finset V)}
    (hne : ∀ b ∈ blocks, b.Nonempty) (hdisj : blocks.Pairwise Disjoint)
    (hlen : 2 ≤ blocks.length) {b : Finset V} (hb : b ∈ blocks) :
    IsNonTrivialCut b := by
  refine ⟨hne b hb, fun huniv ↦ ?_⟩
  have hnd := nodup_of_pairwise_disjoint_nonempty hne hdisj
  have hother : ∃ c ∈ blocks, c ≠ b := by
    cases blocks with
    | nil => simp at hlen
    | cons x xs =>
      cases xs with
      | nil => simp at hlen
      | cons y ys =>
        have hxy : x ≠ y := by
          have := List.nodup_cons.mp hnd
          intro h; exact this.1 (h ▸ List.mem_cons_self)
        by_cases hbx : b = x
        · exact ⟨y, List.mem_cons_of_mem _ List.mem_cons_self,
            fun h ↦ hxy (hbx.symm.trans h.symm)⟩
        · exact ⟨x, List.mem_cons_self, Ne.symm hbx⟩
  obtain ⟨c, hc, hcb⟩ := hother
  have hd : Disjoint c b := disjoint_of_pairwise hdisj hc hb hcb
  obtain ⟨x, hx⟩ := hne c hc
  exact Finset.disjoint_left.mp (huniv ▸ hd) hx (mem_univ x)

private theorem optSetWithFinderRec_spec [Fintype V] {f : Finset V → ℝ}
    (hf : TauCeti.IsSymmSubmodular f)
    (findPair : Finset V → Finset V → List (Finset V) → PairSearchResult V)
    (hfinder : ∀ b₀ b₁ bs,
      (∀ b ∈ b₀ :: b₁ :: bs, b.Nonempty) →
      (b₀ :: b₁ :: bs).Pairwise Disjoint →
      (b₀ :: b₁ :: bs).foldr (· ∪ ·) ∅ = Finset.univ →
      let p := findPair b₀ b₁ bs
      IsBlockContractiblePair f (b₀ :: b₁ :: bs) p.fst p.snd ∧
        p.fstVal = f p.fst ∧ p.sndVal = f p.snd) :
    ∀ (steps : ℕ) (blocks : List (Finset V)),
      (∀ b ∈ blocks, b.Nonempty) →
      blocks.Pairwise Disjoint →
      blocks.foldr (· ∪ ·) ∅ = Finset.univ →
      blocks.length = steps + 2 →
      let res := Id.run (optSetWithFinderRecM (m := Id)
        (fun b₀ b₁ bs ↦ pure (findPair b₀ b₁ bs)) (fun S ↦ pure (f S)) steps blocks)
      IsNonTrivialCut res.cut ∧ RespectsBlocks blocks res.cut ∧ res.val = f res.cut ∧
        ∀ C : Finset V, IsNonTrivialCut C → RespectsBlocks blocks C → f res.cut ≤ f C
  | 0, blocks, hne, hdisj, hcov, hlen => by
    rcases blocks with _ | ⟨b₀, _ | ⟨b₁, bs⟩⟩ <;> simp at hlen
    rcases bs with _ | ⟨_, _⟩
    · have hb₀_nt : IsNonTrivialCut b₀ :=
        isNonTrivialCut_mem_blocks hne hdisj (by simp) List.mem_cons_self
      have hb₀_resp : RespectsBlocks [b₀, b₁] b₀ :=
        respectsBlocks_singleton hdisj List.mem_cons_self
      refine ⟨hb₀_nt, hb₀_resp, rfl, fun C hCnt hCresp ↦ ?_⟩
      have hdisj01 : Disjoint b₀ b₁ := (List.pairwise_cons.mp hdisj).1 b₁ List.mem_cons_self
      have hmem01 : ∀ x : V, x ∈ b₀ ∨ x ∈ b₁ := fun x ↦ by
        have hx : x ∈ ([b₀, b₁] : List (Finset V)).foldr (· ∪ ·) ∅ := hcov ▸ mem_univ x
        simpa only [List.foldr_cons, List.foldr_nil, union_empty, mem_union] using hx
      have hb1_eq : b₁ = b₀ᶜ := by
        ext x
        simp only [mem_compl]
        exact ⟨fun hx1 hx0 ↦ Finset.disjoint_left.mp hdisj01 hx0 hx1,
          fun hx0 ↦ (hmem01 x).resolve_left hx0⟩
      rcases hCresp b₀ List.mem_cons_self with h0sub | h0disj <;>
        rcases hCresp b₁ (List.mem_cons_of_mem _ List.mem_cons_self) with h1sub | h1disj
      · exfalso
        apply hCnt.2
        ext x
        simp only [mem_univ, iff_true]
        exact (hmem01 x).elim (fun h ↦ h0sub h) (fun h ↦ h1sub h)
      · have hCeq : C = b₀ := by
          ext x
          exact ⟨fun hxC ↦ (hmem01 x).resolve_right fun hx1 ↦
              Finset.disjoint_left.mp h1disj hx1 hxC,
            fun hx ↦ h0sub hx⟩
        rw [optSetWithFinderRecM_zero_pair]
        simp [hCeq]
      · have hCeq : C = b₁ := by
          ext x
          exact ⟨fun hxC ↦ (hmem01 x).resolve_left fun hx0 ↦
              Finset.disjoint_left.mp h0disj hx0 hxC,
            fun hx ↦ h1sub hx⟩
        rw [optSetWithFinderRecM_zero_pair]
        simp [hCeq, hb1_eq, hf.symm b₀]
      · exfalso
        obtain ⟨x, hxC⟩ := hCnt.1
        exact (hmem01 x).elim (fun h ↦ Finset.disjoint_left.mp h0disj h hxC)
          (fun h ↦ Finset.disjoint_left.mp h1disj h hxC)
    · simp at hlen
  | steps + 1, blocks, hne, hdisj, hcov, hlen => by
    rcases blocks with _ | ⟨b₀, _ | ⟨b₁, bs⟩⟩ <;> simp at hlen
    set bl := b₀ :: b₁ :: bs
    have hfp := hfinder b₀ b₁ bs hne hdisj hcov
    set pair := findPair b₀ b₁ bs
    obtain ⟨⟨hu_mem, hv_mem, huv_ne, hcontract⟩, hfu, hfv⟩ := hfp
    obtain ⟨hne', hdisj', hlen', hcov'⟩ :=
      mergeBlockPair_props hne hdisj hu_mem hv_mem huv_ne
    have hlen_rec : (mergeBlockPair pair.fst pair.snd bl).length = steps + 2 := by
      simp only [bl, List.length_cons] at hlen' ⊢
      omega
    have ih := optSetWithFinderRec_spec hf findPair hfinder steps
      (mergeBlockPair pair.fst pair.snd bl) hne' hdisj' (hcov'.trans hcov) hlen_rec
    set recRes := Id.run (optSetWithFinderRecM (m := Id)
      (fun a b cs ↦ pure (findPair a b cs)) (fun S ↦ pure (f S))
      steps (mergeBlockPair pair.fst pair.snd bl))
    obtain ⟨hrec_nt, hrec_resp, hrec_val, hrec_min⟩ := ih
    set yCut := if pair.fst ∪ pair.snd ⊆ recRes.cut then bl.foldr (· ∪ ·) ∅ \ recRes.cut
      else recRes.cut
    have hyCut_eq : yCut = if pair.fst ∪ pair.snd ⊆ recRes.cut then recRes.cutᶜ
        else recRes.cut := by
      simp only [yCut, hcov, Finset.compl_eq_univ_sdiff]
    have hyCut_nt : IsNonTrivialCut yCut := by
      rw [hyCut_eq]
      split_ifs
      · refine ⟨?_, ?_⟩
        · rw [Finset.nonempty_iff_ne_empty]
          intro h
          exact hrec_nt.2 (by rw [← compl_compl recRes.cut, h, compl_empty])
        · intro h
          exact hrec_nt.1.ne_empty (by rw [← compl_compl recRes.cut, h, compl_univ])
      · exact hrec_nt
    have hyCut_resp : RespectsBlocks bl yCut := by
      rw [hyCut_eq]
      split_ifs
      · exact respectsBlocks_compl (respectsBlocks_of_merge hrec_resp)
      · exact respectsBlocks_of_merge hrec_resp
    have hyCut_val : f yCut = recRes.val := by
      rw [hyCut_eq]
      split_ifs
      · rw [hf.symm, hrec_val]
      · exact hrec_val.symm
    have hbl_len : 2 ≤ bl.length := by simp only [bl, List.length_cons]; omega
    have hu_nt : IsNonTrivialCut pair.fst := isNonTrivialCut_mem_blocks hne hdisj hbl_len hu_mem
    have hv_nt : IsNonTrivialCut pair.snd := isNonTrivialCut_mem_blocks hne hdisj hbl_len hv_mem
    have hu_resp : RespectsBlocks bl pair.fst := respectsBlocks_singleton hdisj hu_mem
    have hv_resp : RespectsBlocks bl pair.snd := respectsBlocks_singleton hdisj hv_mem
    set r₁ : OptSetResult V :=
      if pair.fstVal < recRes.val then ⟨pair.fst, pair.fstVal⟩ else ⟨yCut, recRes.val⟩
    set r₂ : OptSetResult V :=
      if pair.sndVal < r₁.val then ⟨pair.snd, pair.sndVal⟩ else r₁
    have hres_eq : Id.run (optSetWithFinderRecM (m := Id)
        (fun a b cs ↦ pure (findPair a b cs)) (fun S ↦ pure (f S)) (steps + 1) bl) = r₂ := rfl
    rw [hres_eq]
    have hr₁_props : IsNonTrivialCut r₁.cut ∧ RespectsBlocks bl r₁.cut ∧ r₁.val = f r₁.cut ∧
        r₁.val ≤ f pair.fst ∧ r₁.val ≤ recRes.val := by
      simp only [r₁]
      split_ifs with hlt
      · exact ⟨hu_nt, hu_resp, hfu, le_of_eq hfu, le_of_lt hlt⟩
      · exact ⟨hyCut_nt, hyCut_resp, hyCut_val.symm, by linarith, le_rfl⟩
    have hr₂_props : IsNonTrivialCut r₂.cut ∧ RespectsBlocks bl r₂.cut ∧ r₂.val = f r₂.cut ∧
        f r₂.cut ≤ f pair.fst ∧ f r₂.cut ≤ f pair.snd ∧ f r₂.cut ≤ recRes.val := by
      simp only [r₂]
      split_ifs with hlt
      · refine ⟨hv_nt, hv_resp, hfv, ?_, le_rfl, ?_⟩
        · linarith [hr₁_props.2.2.2.1]
        · linarith [hr₁_props.2.2.2.2]
      · refine ⟨hr₁_props.1, hr₁_props.2.1, hr₁_props.2.2.1, ?_, ?_, ?_⟩
        · linarith [hr₁_props.2.2.1, hr₁_props.2.2.2.1]
        · linarith [hr₁_props.2.2.1, hfv]
        · linarith [hr₁_props.2.2.1, hr₁_props.2.2.2.2]
    refine ⟨hr₂_props.1, hr₂_props.2.1, hr₂_props.2.2.1, fun C hCnt hCresp ↦ ?_⟩
    by_cases hsep : pair.fst ⊆ C ↔ Disjoint pair.snd C
    · obtain ⟨b, hb_mem, hb_le⟩ := hcontract C hCresp hsep
      by_cases hbu : b = pair.fst
      · exact hr₂_props.2.2.2.1.trans (hbu ▸ hb_le)
      · by_cases hbv : b = pair.snd
        · exact hr₂_props.2.2.2.2.1.trans (hbv ▸ hb_le)
        · have hb_merged : b ∈ mergeBlockPair pair.fst pair.snd bl :=
            List.mem_cons_of_mem _ ((List.mem_erase_of_ne hbv).mpr
              ((List.mem_erase_of_ne hbu).mpr hb_mem))
          have hb_nt : IsNonTrivialCut b :=
            isNonTrivialCut_mem_blocks hne' hdisj' (by omega) hb_merged
          have hb_resp : RespectsBlocks (mergeBlockPair pair.fst pair.snd bl) b :=
            respectsBlocks_singleton hdisj' hb_merged
          have hle_b : recRes.val ≤ f b := by
            rw [hrec_val]
            exact hrec_min b hb_nt hb_resp
          exact (hr₂_props.2.2.2.2.2.trans hle_b).trans hb_le
    · have hCresp' : RespectsBlocks (mergeBlockPair pair.fst pair.snd bl) C :=
        respectsBlocks_merge (hne pair.fst hu_mem) (hne pair.snd hv_mem) hu_mem hv_mem hCresp hsep
      have hle_C : recRes.val ≤ f C := by
        rw [hrec_val]
        exact hrec_min C hCnt hCresp'
      exact hr₂_props.2.2.2.2.2.trans hle_C

end BlockPartitions

/-! ### Correctness of `alphaSearchM` (`α ∈ [-1, 1]`) and Pure Theorem 3 -/

section AlphaSearchCorrectness

variable {V : Type} [DecidableEq V]

private def IsAlphaOrderingFrom (α : ℝ) (f : Finset V → ℝ) : Finset V → List (Finset V) → Prop
  | _, [] => True
  | A, x :: l =>
      (∀ y ∈ l, f (A ∪ x) + α * f x ≤ f (A ∪ y) + α * f y) ∧
        IsAlphaOrderingFrom α f (A ∪ x) l

private theorem alphaScan_spec (α : ℝ) (f : Finset V → ℝ) (A best : Finset V)
    (bestVal bestKey : ℝ) (hbestVal : bestVal = f best)
    (hbestKey : bestKey = f (A ∪ best) + α * f best)
    (cs : List (Finset V × ℝ)) (hcs : ∀ p ∈ cs, p.2 = f p.1) :
    let res := Id.run (alphaScanM (m := Id) α (fun S ↦ pure (f S)) A best bestVal bestKey cs)
    res ∈ (best, bestVal) :: cs ∧ res.2 = f res.1 ∧
      ∀ p ∈ (best, bestVal) :: cs, f (A ∪ res.1) + α * f res.1 ≤ f (A ∪ p.1) + α * f p.1 := by
  induction cs generalizing best bestVal bestKey with
  | nil =>
    rw [alphaScanM_nil]
    exact ⟨List.mem_cons_self, hbestVal, fun p hp ↦ by
      rw [List.mem_singleton.mp hp]; exact le_rfl⟩
  | cons c cs ih =>
    rcases c with ⟨b, sb⟩
    have hsb : sb = f b := hcs (b, sb) List.mem_cons_self
    have hcs' : ∀ p ∈ cs, p.2 = f p.1 := fun p hp ↦ hcs p (List.mem_cons_of_mem _ hp)
    rw [alphaScanM_cons]
    dsimp only [Id.run_bind, Id.run_pure]
    split_ifs with hlt
    · obtain ⟨hmem, hval, hmin⟩ := ih b sb (f (A ∪ b) + α * sb) hsb (by rw [hsb]) hcs'
      refine ⟨List.mem_cons_of_mem _ hmem, hval, fun p hp ↦ ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · have hle := hmin (b, sb) List.mem_cons_self
        dsimp only at hle ⊢
        rw [hsb, hbestKey] at hlt
        linarith
      · exact hmin p hp'
    · obtain ⟨hmem, hval, hmin⟩ := ih best bestVal bestKey hbestVal hbestKey hcs'
      refine ⟨?_, hval, fun p hp ↦ ?_⟩
      · rcases List.mem_cons.mp hmem with hEq | hm
        · exact hEq ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
      · rcases List.mem_cons.mp hp with rfl | hp'
        · exact hmin (best, bestVal) List.mem_cons_self
        · rcases List.mem_cons.mp hp' with rfl | hp''
          · have hle := hmin (best, bestVal) List.mem_cons_self
            dsimp only at hle ⊢
            rw [hsb, hbestKey] at hlt
            linarith
          · exact hmin p (List.mem_cons_of_mem _ hp'')

private theorem alphaSearchSteps_spec (α : ℝ) (f : Finset V → ℝ) :
    ∀ (k : ℕ) (A prev : Finset V) (prevVal : ℝ) (c₀ : Finset V × ℝ) (cs : List (Finset V × ℝ)),
      cs.length = k →
      (∀ p ∈ c₀ :: cs, p.2 = f p.1) →
      let res := Id.run (alphaSearchStepsM (m := Id) α (fun S ↦ pure (f S)) k A prev prevVal c₀ cs)
      ∃ tail : List (Finset V),
        tail.Perm ((c₀ :: cs).map Prod.fst) ∧
        IsAlphaOrderingFrom α f A tail ∧
        (k = 0 → tail = [c₀.1] ∧ res = ⟨prev, c₀.1, prevVal, c₀.2⟩) ∧
        (1 ≤ k → (∃ p, tail = p ++ [res.fst, res.snd]) ∧
          res.fstVal = f res.fst ∧ res.sndVal = f res.snd)
  | 0, A, prev, prevVal, (t, st), [], _, _ => by
    refine ⟨[t], List.Perm.refl _, ⟨fun _ h ↦ by simp at h, trivial⟩,
      fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ by omega⟩
  | 0, _, _, _, _, _ :: _, hlen, _ => by simp at hlen
  | _ + 1, _, _, _, _, [], hlen, _ => by simp at hlen
  | k + 1, A, prev, prevVal, c₀, c₁ :: cs, hlen, hvals => by
    have hc₀ : c₀.2 = f c₀.1 := hvals c₀ List.mem_cons_self
    have hcs : ∀ p ∈ c₁ :: cs, p.2 = f p.1 := fun p hp ↦ hvals p (List.mem_cons_of_mem _ hp)
    have hscan := alphaScan_spec α f A c₀.1 c₀.2 (f (A ∪ c₀.1) + α * c₀.2) hc₀
      (by rw [hc₀]) (c₁ :: cs) hcs
    set best := Id.run (alphaScanM (m := Id) α (fun S ↦ pure (f S)) A c₀.1 c₀.2
      (f (A ∪ c₀.1) + α * c₀.2) (c₁ :: cs))
    obtain ⟨hbest_mem, hbest_val, hbest_min⟩ := hscan
    have her_len := length_eraseFirstBlock (p := best.1) (cs := c₀ :: c₁ :: cs) ⟨best.2, hbest_mem⟩
    have her_perm :=
      map_fst_eraseFirstBlock_perm (p := best.1) (cs := c₀ :: c₁ :: cs) ⟨best.2, hbest_mem⟩
    cases her : eraseFirstBlock best.1 (c₀ :: c₁ :: cs) with
    | nil => simp [her] at her_len
    | cons d₀ ds =>
      have hds_len : ds.length = k := by
        simp only [her, List.length_cons] at her_len hlen
        omega
      have hd_vals : ∀ p ∈ d₀ :: ds, p.2 = f p.1 := fun p hp ↦
        hvals p (mem_of_mem_eraseFirstBlock (her ▸ hp))
      have ih := alphaSearchSteps_spec α f k (A ∪ best.1) best.1 best.2 d₀ ds hds_len hd_vals
      obtain ⟨tail', htail'_perm, htail'_ord, hk0, hk1⟩ := ih
      have hperm_full : (best.1 :: tail').Perm (((c₀ :: c₁ :: cs).map Prod.fst)) := by
        have h1 : (best.1 :: tail').Perm (best.1 :: ((d₀ :: ds).map Prod.fst)) :=
          htail'_perm.cons best.1
        have h2 : (best.1 :: ((d₀ :: ds).map Prod.fst)).Perm
            (best.1 :: ((c₀ :: c₁ :: cs).map Prod.fst).erase best.1) := by
          rw [← her]
          exact her_perm.cons best.1
        have h3 : (best.1 :: ((c₀ :: c₁ :: cs).map Prod.fst).erase best.1).Perm
            ((c₀ :: c₁ :: cs).map Prod.fst) :=
          (List.perm_cons_erase (List.mem_map.mpr ⟨best, hbest_mem, rfl⟩)).symm
        exact (h1.trans h2).trans h3
      have hord_full : IsAlphaOrderingFrom α f A (best.1 :: tail') := by
        refine ⟨fun y hy ↦ ?_, htail'_ord⟩
        have hy_map : y ∈ (d₀ :: ds).map Prod.fst := htail'_perm.subset hy
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy_map
        exact hbest_min q (mem_of_mem_eraseFirstBlock (her ▸ hq))
      have hres_eq : Id.run (alphaSearchStepsM (m := Id) α (fun S ↦ pure (f S)) (k + 1)
            A prev prevVal c₀ (c₁ :: cs)) =
          Id.run (alphaSearchStepsM (m := Id) α (fun S ↦ pure (f S)) k
            (A ∪ best.1) best.1 best.2 d₀ ds) := by
        simp only [alphaSearchStepsM, Id.run_bind, Id.run_pure, best, her]
      refine ⟨best.1 :: tail', hperm_full, hord_full, fun h ↦ by omega, fun _ ↦ ?_⟩
      rw [hres_eq]
      cases k with
      | zero =>
        obtain ⟨htail'_eq, hres'⟩ := hk0 rfl
        rw [hres', htail'_eq]
        exact ⟨⟨[], rfl⟩, hbest_val, hd_vals d₀ List.mem_cons_self⟩
      | succ k' =>
        obtain ⟨⟨p, hp⟩, hfv1, hfv2⟩ := hk1 (by omega)
        exact ⟨⟨best.1 :: p, by rw [hp]; rfl⟩, hfv1, hfv2⟩

omit [DecidableEq V] in
private theorem evalSingletons_id_eq (f : Finset V → ℝ) (bs : List (Finset V)) :
    Id.run (evalSingletonsM (m := Id) (fun S ↦ pure (f S)) bs) = bs.map (fun b ↦ (b, f b)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simpa [evalSingletonsM] using congrArg (List.cons (b, f b)) ih

private def quotientFun (ord : List (Finset V)) (f : Finset V → ℝ)
    (I : Finset (Fin ord.length)) : ℝ :=
  f (I.biUnion fun i ↦ ord[i])

private theorem biUnion_inter_of_pairwise_disjoint {ord : List (Finset V)}
    (hdisj : ord.Pairwise Disjoint) (I J : Finset (Fin ord.length)) :
    (I ∩ J).biUnion (fun i ↦ ord[i]) =
      I.biUnion (fun i ↦ ord[i]) ∩ J.biUnion (fun i ↦ ord[i]) := by
  ext x
  simp only [mem_biUnion, mem_inter]
  constructor
  · rintro ⟨i, ⟨hiI, hiJ⟩, hxi⟩
    exact ⟨⟨i, hiI, hxi⟩, ⟨i, hiJ, hxi⟩⟩
  · rintro ⟨⟨i, hiI, hxi⟩, ⟨j, hjJ, hxj⟩⟩
    have hij : i = j := by
      by_contra hne
      have hd : Disjoint ord[i] ord[j] := by
        have hlt_or : i.val < j.val ∨ j.val < i.val := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
        rcases hlt_or with hlt | hgt
        · exact (List.pairwise_iff_getElem.mp hdisj) i.val j.val i.isLt j.isLt hlt
        · exact ((List.pairwise_iff_getElem.mp hdisj) j.val i.val j.isLt i.isLt hgt).symm
      exact Finset.disjoint_left.mp hd hxi hxj
    subst hij
    exact ⟨i, ⟨hiI, hjJ⟩, hxi⟩

private theorem biUnion_compl_of_partition [Fintype V] {ord : List (Finset V)}
    (hdisj : ord.Pairwise Disjoint) (hcov : ord.foldr (· ∪ ·) ∅ = Finset.univ)
    (I : Finset (Fin ord.length)) :
    Iᶜ.biUnion (fun i ↦ ord[i]) = (I.biUnion (fun i ↦ ord[i]))ᶜ := by
  ext x
  simp only [mem_biUnion, mem_compl, not_exists, not_and]
  constructor
  · rintro ⟨i, hiI, hxi⟩ j hjI hxj
    have hij : i ≠ j := fun h ↦ hiI (h ▸ hjI)
    have hd : Disjoint ord[i] ord[j] := by
      have hlt_or : i.val < j.val ∨ j.val < i.val := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij)
      rcases hlt_or with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp hdisj) i.val j.val i.isLt j.isLt hlt
      · exact ((List.pairwise_iff_getElem.mp hdisj) j.val i.val j.isLt i.isLt hgt).symm
    exact Finset.disjoint_left.mp hd hxi hxj
  · intro hnot
    have hx : x ∈ ord.foldr (· ∪ ·) ∅ := hcov ▸ mem_univ x
    obtain ⟨b, hb, hxb⟩ := mem_foldr_union_iff.mp hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    exact ⟨⟨i, hi⟩, fun hI ↦ hnot ⟨i, hi⟩ hI hxb, hxb⟩

private theorem isSymmSubmodular_quotientFun [Fintype V] {ord : List (Finset V)}
    (hdisj : ord.Pairwise Disjoint) (hcov : ord.foldr (· ∪ ·) ∅ = Finset.univ)
    {f : Finset V → ℝ} (hf : TauCeti.IsSymmSubmodular f) :
    TauCeti.IsSymmSubmodular (quotientFun ord f) := by
  refine ⟨fun I ↦ ?_, ?_⟩
  · simp only [quotientFun, biUnion_compl_of_partition hdisj hcov, hf.symm]
  · rw [TauCeti.isSubmodular_def]
    intro I J
    simp only [quotientFun, Finset.union_biUnion,
      biUnion_inter_of_pairwise_disjoint hdisj]
    exact hf.submodular.apply _ _

private theorem isAlphaOrderingFrom_to_le {α : ℝ} {f : Finset V → ℝ} :
    ∀ (ord : List (Finset V)) (A : Finset V),
      IsAlphaOrderingFrom α f A ord →
      ∀ (i j : Fin ord.length), i ≤ j →
        f (A ∪ (prefixSet (Equiv.refl (Fin ord.length)) i.val).biUnion (fun k ↦ ord[k]) ∪
            ord[i]) + α * f ord[i] ≤
          f (A ∪ (prefixSet (Equiv.refl (Fin ord.length)) i.val).biUnion (fun k ↦ ord[k]) ∪
            ord[j]) + α * f ord[j]
  | [], _, _, i, _, _ => Fin.elim0 i
  | x :: l, A, ⟨hhead, htail⟩, i, j, hij => by
    cases i using Fin.cases with
    | zero =>
      have hp0 :
          (prefixSet (Equiv.refl (Fin (x :: l).length)) (0 : Fin (x :: l).length).val).biUnion
            (fun k ↦ (x :: l)[k]) = ∅ := by simp
      rw [hp0, union_empty]
      cases j using Fin.cases with
      | zero => exact le_rfl
      | succ j' =>
        simpa only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
          List.getElem_cons_succ] using hhead l[j'.val] (List.getElem_mem j'.isLt)
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (Fin.not_le.mpr (Fin.succ_pos i'))
      | succ j' =>
        have hij' : i' ≤ j' := Fin.succ_le_succ_iff.mp hij
        have hstep := isAlphaOrderingFrom_to_le l (A ∪ x) htail i' j' hij'
        have hpref : A ∪ (prefixSet (Equiv.refl (Fin (x :: l).length)) i'.succ.val).biUnion
              (fun k ↦ (x :: l)[k]) =
            (A ∪ x) ∪ (prefixSet (Equiv.refl (Fin l.length)) i'.val).biUnion (fun k ↦ l[k]) := by
          ext z
          simp only [mem_union, mem_biUnion, mem_prefixSet_iff, Equiv.refl_symm, Equiv.refl_apply]
          constructor
          · rintro (hzA | ⟨k, hk, hzk⟩)
            · exact Or.inl (Or.inl hzA)
            · refine Fin.cases ?_ (fun k' ↦ ?_) k hk hzk
              · intro _ hzx; exact Or.inl (Or.inr hzx)
              · intro hk' hzk'
                exact Or.inr ⟨k', Nat.lt_of_succ_lt_succ hk', hzk'⟩
          · rintro ((hzA | hzx) | ⟨k', hk', hzk'⟩)
            · exact Or.inl hzA
            · exact Or.inr ⟨0, Nat.succ_pos _, hzx⟩
            · exact Or.inr ⟨k'.succ, Nat.succ_lt_succ hk', hzk'⟩
        rw [hpref]
        simpa only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ] using hstep

private theorem alphaSearch_contractible [Fintype V] {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    {f : Finset V → ℝ} (hf : TauCeti.IsSymmSubmodular f)
    (b₀ b₁ : Finset V) (bs : List (Finset V))
    (hne : ∀ b ∈ b₀ :: b₁ :: bs, b.Nonempty)
    (hdisj : (b₀ :: b₁ :: bs).Pairwise Disjoint)
    (hcov : (b₀ :: b₁ :: bs).foldr (· ∪ ·) ∅ = Finset.univ) :
    let p := Id.run (alphaSearchM (m := Id) α (fun S ↦ pure (f S)) b₀ b₁ bs)
    IsBlockContractiblePair f (b₀ :: b₁ :: bs) p.fst p.snd ∧
      p.fstVal = f p.fst ∧ p.sndVal = f p.snd := by
  set bl := b₀ :: b₁ :: bs
  have hev := evalSingletons_id_eq f bl
  have hsteps := alphaSearchSteps_spec α f (bs.length + 1) ∅ b₀ 0 (b₀, f b₀)
    ((b₁ :: bs).map fun b ↦ (b, f b)) (by simp)
    (by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · rfl
      · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hq'; rfl)
  obtain ⟨ord, hord_perm_raw, hord_from, -, hk1⟩ := hsteps
  have hord_perm : ord.Perm bl := by
    have hmap : (((b₀, f b₀) :: (b₁ :: bs).map fun b ↦ (b, f b)).map Prod.fst) = bl := by
      simp [bl, List.map_map, Function.comp_def]
    rwa [hmap] at hord_perm_raw
  obtain ⟨⟨pref, hord_eq⟩, hfv1, hfv2⟩ := hk1 (by omega)
  have hp_eq : Id.run (alphaSearchM (m := Id) α (fun S ↦ pure (f S)) b₀ b₁ bs) =
      Id.run (alphaSearchStepsM (m := Id) α (fun S ↦ pure (f S)) (bs.length + 1) ∅ b₀ 0
        (b₀, f b₀) ((b₁ :: bs).map fun b ↦ (b, f b))) := by
    simp only [alphaSearchM, Id.run_bind, hev, bl, List.map_cons]
  set p := Id.run (alphaSearchM (m := Id) α (fun S ↦ pure (f S)) b₀ b₁ bs)
  rw [← hp_eq] at hord_eq hfv1 hfv2
  have hord_len : 2 ≤ ord.length := by
    rw [hord_perm.length_eq]
    simp [bl]
  have hord_disj : ord.Pairwise Disjoint := pairwise_disjoint_perm hord_perm.symm hdisj
  have hord_cov : ord.foldr (· ∪ ·) ∅ = Finset.univ :=
    (foldr_union_perm hord_perm).trans hcov
  have hord_ne : ∀ b ∈ ord, b.Nonempty := fun b hb ↦ hne b (hord_perm.subset hb)
  have hq_symm : TauCeti.IsSymmSubmodular (quotientFun ord f) :=
    isSymmSubmodular_quotientFun hord_disj hord_cov hf
  have hq_alpha : IsAlphaOrdering α (quotientFun ord f) (Equiv.refl (Fin ord.length)) := by
    rw [isAlphaOrdering_iff]
    intro i j hij
    have h := isAlphaOrderingFrom_to_le ord ∅ hord_from i j hij
    simpa only [quotientFun, Finset.union_biUnion, Finset.singleton_biUnion, empty_union,
      Equiv.refl_apply] using h
  have hq_contract := isContractiblePair_of_isAlphaOrdering hord_len hα hq_symm hq_alpha
  have hfst_idx : ord[ord.length - 2]'(by omega) = p.fst := by
    have hlen_p : ord.length = pref.length + 2 := by rw [hord_eq]; simp
    have hget : ∀ (l : List (Finset V)) (hl : l = pref ++ [p.fst, p.snd])
        (h : l.length - 2 < l.length), l[l.length - 2] = p.fst := by
      rintro _ rfl _
      simp
    exact hget ord hord_eq _
  have hsnd_idx : ord[ord.length - 1]'(by omega) = p.snd := by
    have hget : ∀ (l : List (Finset V)) (hl : l = pref ++ [p.fst, p.snd])
        (h : l.length - 1 < l.length), l[l.length - 1] = p.snd := by
      rintro _ rfl _
      simp
    exact hget ord hord_eq _
  have hp_fst_mem : p.fst ∈ bl := hord_perm.subset (hord_eq ▸ by simp)
  have hp_snd_mem : p.snd ∈ bl := hord_perm.subset (hord_eq ▸ by simp)
  have hp_ne : p.fst ≠ p.snd := by
    have hnd := nodup_of_pairwise_disjoint_nonempty hord_ne hord_disj
    rw [hord_eq, List.nodup_append] at hnd
    have h2 := hnd.2.1
    rw [List.nodup_cons] at h2
    intro heq
    exact h2.1 (heq ▸ List.mem_singleton.mpr rfl)
  refine ⟨⟨hp_fst_mem, hp_snd_mem, hp_ne, fun C hCresp hCsep ↦ ?_⟩, hfv1, hfv2⟩
  let I : Finset (Fin ord.length) := Finset.univ.filter fun i ↦ ord[i] ⊆ C
  have hI_biUnion : I.biUnion (fun i ↦ ord[i]) = C := by
    ext x
    simp only [mem_biUnion, I, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hiC, hxi⟩; exact hiC hxi
    · intro hxC
      have hx : x ∈ ord.foldr (· ∪ ·) ∅ := hord_cov ▸ mem_univ x
      obtain ⟨b, hb, hxb⟩ := mem_foldr_union_iff.mp hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
      refine ⟨⟨k, hk⟩, ?_, hxb⟩
      rcases hCresp ord[k] (hord_perm.subset hb) with hsub | hdisjC
      · exact hsub
      · exact absurd hxb (Finset.disjoint_left.mp hdisjC |>.mt (not_not.mpr hxC))
  let iu : Fin ord.length := ⟨ord.length - 2, by omega⟩
  let iv : Fin ord.length := ⟨ord.length - 1, by omega⟩
  have hiu_iv : iu ≠ iv := by
    intro h; have := congrArg Fin.val h; simp only [iu, iv] at this; omega
  have hI_card : (I ∩ {iu, iv}).card = 1 := by
    rw [card_inter_pair_eq_one_iff hiu_iv]
    simp only [I, mem_filter, mem_univ, true_and, iu, iv, Fin.getElem_fin, hfst_idx, hsnd_idx]
    have hv_ne : p.snd.Nonempty := hne p.snd hp_snd_mem
    have hv_resp := hCresp p.snd hp_snd_mem
    have hv_iff : Disjoint p.snd C ↔ ¬ p.snd ⊆ C := by
      constructor
      · intro hd hsub
        obtain ⟨x, hx⟩ := hv_ne
        exact Finset.disjoint_left.mp hd hx (hsub hx)
      · intro hnsub
        exact hv_resp.resolve_left hnsub
    exact hCsep.trans hv_iff
  have hI_sub : I ⊂ Finset.univ := ssubset_univ_of_card_inter_pair_eq_one hiu_iv hI_card
  have hcle := (isContractiblePair_iff.mp hq_contract).2 I hI_sub hI_card
  obtain ⟨k, -, hkEq⟩ := Finset.exists_mem_eq_inf' ⟨iu, mem_univ iu⟩
    (fun j : Fin ord.length ↦ quotientFun ord f {j})
  rw [hkEq] at hcle
  refine ⟨ord[k], hord_perm.subset (List.getElem_mem _), ?_⟩
  simpa only [quotientFun, Finset.singleton_biUnion, hI_biUnion] using hcle

/-- **Theorem 3 (abstract contractible-pair version, `main.tex`, Section 3)**:
for any symmetric submodular function `f : Finset V → ℝ` on `|V| ≥ 2` and any contractible-pair
finder on active block partitions, `optSetWithFinderM` returns a nontrivial minimizer of `f`. -/
theorem optSetWithFinder_spec [Fintype V] {f : Finset V → ℝ} (hf : TauCeti.IsSymmSubmodular f)
    (hV : 2 ≤ Fintype.card V) {vs : List V} (hcov : ∀ v : V, v ∈ vs)
    (findPair : Finset V → Finset V → List (Finset V) → PairSearchResult V)
    (hfinder : ∀ b₀ b₁ bs,
      (∀ b ∈ b₀ :: b₁ :: bs, b.Nonempty) →
      (b₀ :: b₁ :: bs).Pairwise Disjoint →
      (b₀ :: b₁ :: bs).foldr (· ∪ ·) ∅ = Finset.univ →
      let p := findPair b₀ b₁ bs
      IsBlockContractiblePair f (b₀ :: b₁ :: bs) p.fst p.snd ∧
        p.fstVal = f p.fst ∧ p.sndVal = f p.snd) :
    let res := Id.run (optSetWithFinderM (m := Id)
      (fun b₀ b₁ bs ↦ pure (findPair b₀ b₁ bs)) (fun S ↦ pure (f S)) vs)
    IsNontrivialMinimizer f res.cut ∧ res.val = f res.cut := by
  have hu_mem : ∀ v : V, v ∈ vs.eraseDups := fun v ↦ (List.mem_eraseDups).mpr (hcov v)
  have hu_fin : vs.toFinset = Finset.univ := by
    ext v; simp [hcov v]
  have hvs : 2 ≤ vs.toFinset.card := by rw [hu_fin, Finset.card_univ]; exact hV
  obtain ⟨hne, hdisj, hlen, -⟩ := singletonBlocks_props vs hvs
  have hfold : (vs.eraseDups.map ({·} : V → Finset V)).foldr (· ∪ ·) ∅ = Finset.univ := by
    ext x
    simp only [mem_foldr_union_iff, List.mem_map, mem_univ, iff_true]
    exact ⟨{x}, ⟨x, hu_mem x, rfl⟩, mem_singleton_self x⟩
  obtain ⟨hnt, -, hval, hmin⟩ :=
    optSetWithFinderRec_spec hf findPair hfinder (vs.eraseDups.length - 2) _ hne hdisj hfold hlen
  refine ⟨isNontrivialMinimizer_iff.mpr ⟨hnt, fun C hC ↦ hmin C hC fun b hb ↦ ?_⟩, hval⟩
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hb
  by_cases hx : x ∈ C
  · exact Or.inl (Finset.singleton_subset_iff.mpr hx)
  · exact Or.inr (Finset.disjoint_singleton_left.mpr hx)

/-- **Theorem 3 (pure `α`-ordering instantiation, `main.tex`, Section 3 & Section 5)**:
for every `α ∈ [-1, 1]`, symmetric submodular `f : Finset V → ℝ` on `|V| ≥ 2`, and covering list
`vs`, `optSet α f vs` returns a nontrivial minimizer of `f`. -/
theorem optSet_spec [Fintype V] {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    {f : Finset V → ℝ} (hf : TauCeti.IsSymmSubmodular f)
    (hV : 2 ≤ Fintype.card V) {vs : List V} (hcov : ∀ v : V, v ∈ vs) :
    let res := optSet α f vs
    IsNontrivialMinimizer f res.cut ∧ res.val = f res.cut :=
  optSetWithFinder_spec hf hV hcov
    (fun b₀ b₁ bs ↦ Id.run (alphaSearchM (m := Id) α (fun S ↦ pure (f S)) b₀ b₁ bs))
    (fun b₀ b₁ bs hne hdisj hfold ↦ alphaSearch_contractible hα hf b₀ b₁ bs hne hdisj hfold)

end AlphaSearchCorrectness

end Papers.arxiv_2605_01473
