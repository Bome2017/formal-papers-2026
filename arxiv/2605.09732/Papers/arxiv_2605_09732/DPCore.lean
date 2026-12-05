module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateus de Oliveira Oliveira, Sam Urmian,
   "TreeWidzard: An Engine for Width-Based Dynamic Programming and Automated Theorem Proving",
   arXiv:2605.09732 (v1), https://arxiv.org/abs/2605.09732. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2605_09732.ITDSemantics

/-!
# Dynamic Programming Cores and Property Formula Semantics

This file formalizes the dynamic programming core (DP-core) architecture, bottom-up witness-set
evaluation, root acceptance and numerical invariant extraction, decomposition-independence
(isomorphism invariance), and the property-file formula language and evaluation semantics from
`arXiv:2605.09732v1`.

## Main declarations

* `Papers.«arxiv-2605.09732».CoreType`: classification of a DP-core as a Boolean decision core
  (`bool`), a maximization core (`max`), or a minimization core (`min`).
* `Papers.«arxiv-2605.09732».DPCore`: bottom-up dynamic programming core over $k$-instructive tree
  decompositions with witness type `W`.
* `Papers.«arxiv-2605.09732».evalWitnesses`, `Papers.«arxiv-2605.09732».maxWitnessSetSize`,
  `Papers.«arxiv-2605.09732».finalWitnesses`, `Papers.«arxiv-2605.09732».accepts`,
  `Papers.«arxiv-2605.09732».acceptsBool`, `Papers.«arxiv-2605.09732».evalInv`: bottom-up witness
  evaluation, maximum witness-set size across subtrees, final root witnesses, acceptance, and
  invariant evaluation.
* `Papers.«arxiv-2605.09732».IsIsoInvariant`: decomposition-independence of a DP-core across valid
  ITDs evaluating to isomorphic graphs.
* `Papers.«arxiv-2605.09732».UnaryMathFunc`, `Papers.«arxiv-2605.09732».BinaryMathFunc`,
  `Papers.«arxiv-2605.09732».NumExpr`, `Papers.«arxiv-2605.09732».CmpOp`,
  `Papers.«arxiv-2605.09732».PropFormula`, `Papers.«arxiv-2605.09732».PropFormula.HoldsOnITD`: the
  property-file algebraic and propositional formula language and its evaluation semantics.

## Source correspondence

* Section 2, lines 95–103, Section 3.1–3.3, Section 4.1–4.2, Section 5, Section 6,
  Appendix A.4.1: `CoreType`, `DPCore`, `evalWitnesses`, `maxWitnessSetSize`, `finalWitnesses`,
  `accepts`, `acceptsBool`, `evalInv`, `IsIsoInvariant`.
* Section 3.1, Appendix A.4, Table 1 (`\label{tab:formula_operators}`): `UnaryMathFunc`,
  `BinaryMathFunc`, `NumExpr`, `CmpOp`, `PropFormula`, `PropFormula.Holds`, `PropFormula.eval`,
  `PropFormula.HoldsOnITD`.
-/

@[expose] public section

namespace Papers.arxiv_2605_09732

/-! ### 1. DP-Core Specification, Bottom-Up Kernel Evaluation, and Isomorphism Invariance -/

/-- Classification of a DP-core as a Boolean decision core (`bool`), a maximization
optimization/invariant core (`max`), or a minimization optimization/invariant core (`min`). -/
inductive CoreType : Type
  | bool : CoreType
  | max : CoreType
  | min : CoreType
  deriving DecidableEq, Repr

/-- A dynamic programming core (DP-core) over $k$-instructive tree decompositions with local
witness type `W`. -/
structure DPCore (k : ℕ) (W : Type*) [DecidableEq W] where
  /-- Symbolic identifier of the DP-core. -/
  coreName : String
  /-- Core evaluation mode (`bool`, `max`, or `min`). -/
  coreType : CoreType
  /-- Initial witness set produced at a leaf instruction node. -/
  initializeLeaf : Finset W
  /-- Local witness transition for `introVertex u` given the child's active-label bag. -/
  introV : Fin (k + 1) → Finset (Fin (k + 1)) → W → Finset W
  /-- Local witness transition for `introEdge u v` given the child's active-label bag. -/
  introE : Fin (k + 1) → Fin (k + 1) → Finset (Fin (k + 1)) → W → Finset W
  /-- Local witness transition for `forgetVertex u` given the child's active-label bag. -/
  forgetV : Fin (k + 1) → Finset (Fin (k + 1)) → W → Finset W
  /-- Local witness transition for `join` given the shared active-label bag and a pair of child
  witnesses. -/
  join : Finset (Fin (k + 1)) → W → W → Finset W
  /-- Final witness predicate deciding whether a root witness is valid for the root active bag. -/
  isFinalWitness : Finset (Fin (k + 1)) → W → Bool
  /-- Pruning operator removing dominated or redundant witnesses from a witness set. -/
  clean : Finset W → Finset W
  /-- Numerical invariant value extracted from a root witness. -/
  inv : Finset (Fin (k + 1)) → W → ℤ

/-- Bottom-up evaluation of a DP-core `C` on an instruction tree `τ`, producing the cleaned finite
set of local witnesses at the root of `τ`. -/
def evalWitnesses {k : ℕ} {W : Type*} [DecidableEq W] (C : DPCore k W) :
    ITDTerm k → Finset W
  | .leaf => C.clean C.initializeLeaf
  | .introVertex u t => C.clean ((evalWitnesses C t).biUnion (C.introV u (activeBag t)))
  | .forgetVertex u t => C.clean ((evalWitnesses C t).biUnion (C.forgetV u (activeBag t)))
  | .introEdge u v t => C.clean ((evalWitnesses C t).biUnion (C.introE u v (activeBag t)))
  | .join t₁ t₂ =>
      C.clean ((evalWitnesses C t₁).biUnion (fun w₁ =>
        (evalWitnesses C t₂).biUnion (fun w₂ => C.join (activeBag t₁) w₁ w₂)))

@[simp, grind =]
theorem evalWitnesses_leaf {k : ℕ} {W : Type*} [DecidableEq W] (C : DPCore k W) :
    evalWitnesses C (.leaf : ITDTerm k) = C.clean C.initializeLeaf := rfl

@[simp, grind =]
theorem evalWitnesses_introVertex {k : ℕ} {W : Type*} [DecidableEq W] (C : DPCore k W)
    (u : Fin (k + 1)) (t : ITDTerm k) :
    evalWitnesses C (.introVertex u t) =
      C.clean ((evalWitnesses C t).biUnion (C.introV u (activeBag t))) := rfl

@[simp, grind =]
theorem evalWitnesses_forgetVertex {k : ℕ} {W : Type*} [DecidableEq W] (C : DPCore k W)
    (u : Fin (k + 1)) (t : ITDTerm k) :
    evalWitnesses C (.forgetVertex u t) =
      C.clean ((evalWitnesses C t).biUnion (C.forgetV u (activeBag t))) := rfl

@[simp, grind =]
theorem evalWitnesses_introEdge {k : ℕ} {W : Type*} [DecidableEq W] (C : DPCore k W)
    (u v : Fin (k + 1)) (t : ITDTerm k) :
    evalWitnesses C (.introEdge u v t) =
      C.clean ((evalWitnesses C t).biUnion (C.introE u v (activeBag t))) := rfl

@[simp, grind =]
theorem evalWitnesses_join {k : ℕ} {W : Type*} [DecidableEq W] (C : DPCore k W)
    (t₁ t₂ : ITDTerm k) :
    evalWitnesses C (.join t₁ t₂) =
      C.clean ((evalWitnesses C t₁).biUnion (fun w₁ =>
        (evalWitnesses C t₂).biUnion (fun w₂ => C.join (activeBag t₁) w₁ w₂))) := rfl

/-- Maximum witness-set cardinality `(evalWitnesses C sub).card` across all subtrees `sub` of an
instruction tree `τ`. -/
def maxWitnessSetSize {k : ℕ} {W : Type*} [DecidableEq W] (C : DPCore k W) :
    ITDTerm k → ℕ
  | .leaf => (evalWitnesses C .leaf).card
  | .introVertex u t => max (evalWitnesses C (.introVertex u t)).card (maxWitnessSetSize C t)
  | .forgetVertex u t => max (evalWitnesses C (.forgetVertex u t)).card (maxWitnessSetSize C t)
  | .introEdge u v t => max (evalWitnesses C (.introEdge u v t)).card (maxWitnessSetSize C t)
  | .join t₁ t₂ =>
      max (evalWitnesses C (.join t₁ t₂)).card
        (max (maxWitnessSetSize C t₁) (maxWitnessSetSize C t₂))

@[simp, grind =]
theorem maxWitnessSetSize_leaf {k : ℕ} {W : Type*} [DecidableEq W] (C : DPCore k W) :
    maxWitnessSetSize C (.leaf : ITDTerm k) = (evalWitnesses C .leaf).card := rfl

@[simp, grind =]
theorem maxWitnessSetSize_introVertex {k : ℕ} {W : Type*} [DecidableEq W] (C : DPCore k W)
    (u : Fin (k + 1)) (t : ITDTerm k) :
    maxWitnessSetSize C (.introVertex u t) =
      max (evalWitnesses C (.introVertex u t)).card (maxWitnessSetSize C t) := rfl

@[simp, grind =]
theorem maxWitnessSetSize_forgetVertex {k : ℕ} {W : Type*} [DecidableEq W] (C : DPCore k W)
    (u : Fin (k + 1)) (t : ITDTerm k) :
    maxWitnessSetSize C (.forgetVertex u t) =
      max (evalWitnesses C (.forgetVertex u t)).card (maxWitnessSetSize C t) := rfl

@[simp, grind =]
theorem maxWitnessSetSize_introEdge {k : ℕ} {W : Type*} [DecidableEq W] (C : DPCore k W)
    (u v : Fin (k + 1)) (t : ITDTerm k) :
    maxWitnessSetSize C (.introEdge u v t) =
      max (evalWitnesses C (.introEdge u v t)).card (maxWitnessSetSize C t) := rfl

@[simp, grind =]
theorem maxWitnessSetSize_join {k : ℕ} {W : Type*} [DecidableEq W] (C : DPCore k W)
    (t₁ t₂ : ITDTerm k) :
    maxWitnessSetSize C (.join t₁ t₂) =
      max (evalWitnesses C (.join t₁ t₂)).card
        (max (maxWitnessSetSize C t₁) (maxWitnessSetSize C t₂)) := rfl

/-- The cardinality of the root witness set is bounded above by the maximum witness-set size across
the instruction tree. -/
theorem card_evalWitnesses_le_maxWitnessSetSize {k : ℕ} {W : Type*} [DecidableEq W]
    (C : DPCore k W) (τ : ITDTerm k) :
    (evalWitnesses C τ).card ≤ maxWitnessSetSize C τ := by
  cases τ <;> simp [maxWitnessSetSize]

/-- The set of final witnesses at the root of `τ`, obtained by filtering `evalWitnesses C τ` with
`C.isFinalWitness (activeBag τ)`. -/
def finalWitnesses {k : ℕ} {W : Type*} [DecidableEq W] (C : DPCore k W) (τ : ITDTerm k) :
    Finset W :=
  (evalWitnesses C τ).filter (fun w => C.isFinalWitness (activeBag τ) w = true)

theorem finalWitnesses_def {k : ℕ} {W : Type*} [DecidableEq W] (C : DPCore k W) (τ : ITDTerm k) :
    finalWitnesses C τ =
      (evalWitnesses C τ).filter (fun w => C.isFinalWitness (activeBag τ) w = true) := rfl

@[simp, grind =]
theorem mem_finalWitnesses_iff {k : ℕ} {W : Type*} [DecidableEq W] (C : DPCore k W)
    (τ : ITDTerm k) (w : W) :
    w ∈ finalWitnesses C τ ↔
      w ∈ evalWitnesses C τ ∧ C.isFinalWitness (activeBag τ) w = true :=
  Finset.mem_filter

/-- Filtering by `isFinalWitness` cannot increase the cardinality of the root witness set. -/
theorem card_finalWitnesses_le_card_evalWitnesses {k : ℕ} {W : Type*} [DecidableEq W]
    (C : DPCore k W) (τ : ITDTerm k) :
    (finalWitnesses C τ).card ≤ (evalWitnesses C τ).card :=
  Finset.card_filter_le _ _

/-- The number of final witnesses at the root never exceeds `maxWitnessSetSize C τ`. -/
theorem card_finalWitnesses_le_maxWitnessSetSize {k : ℕ} {W : Type*} [DecidableEq W]
    (C : DPCore k W) (τ : ITDTerm k) :
    (finalWitnesses C τ).card ≤ maxWitnessSetSize C τ :=
  (card_finalWitnesses_le_card_evalWitnesses C τ).trans
    (card_evalWitnesses_le_maxWitnessSetSize C τ)

/-- A DP-core `C` accepts an instruction tree `τ` if and only if at least one final witness remains
at the root of `τ`. -/
def accepts {k : ℕ} {W : Type*} [DecidableEq W] (C : DPCore k W) (τ : ITDTerm k) : Prop :=
  (finalWitnesses C τ).Nonempty

theorem accepts_def {k : ℕ} {W : Type*} [DecidableEq W] (C : DPCore k W) (τ : ITDTerm k) :
    accepts C τ = (finalWitnesses C τ).Nonempty := rfl

@[grind =]
theorem accepts_iff {k : ℕ} {W : Type*} [DecidableEq W] (C : DPCore k W) (τ : ITDTerm k) :
    accepts C τ ↔ (finalWitnesses C τ).Nonempty := Iff.rfl

instance instDecidableAccepts {k : ℕ} {W : Type*} [DecidableEq W] (C : DPCore k W)
    (τ : ITDTerm k) : Decidable (accepts C τ) :=
  inferInstanceAs (Decidable (finalWitnesses C τ).Nonempty)

/-- Computable Boolean acceptance test for a DP-core `C` on an instruction tree `τ`. -/
def acceptsBool {k : ℕ} {W : Type*} [DecidableEq W] (C : DPCore k W) (τ : ITDTerm k) : Bool :=
  decide (finalWitnesses C τ).Nonempty

@[simp, grind =]
theorem acceptsBool_eq_true_iff {k : ℕ} {W : Type*} [DecidableEq W] (C : DPCore k W)
    (τ : ITDTerm k) :
    acceptsBool C τ = true ↔ accepts C τ :=
  decide_eq_true_iff

@[simp, grind =]
theorem acceptsBool_eq_false_iff {k : ℕ} {W : Type*} [DecidableEq W] (C : DPCore k W)
    (τ : ITDTerm k) :
    acceptsBool C τ = false ↔ ¬accepts C τ :=
  decide_eq_false_iff_not

/-- Numerical invariant reported by a DP-core `C` on an instruction tree `τ`:
* For `CoreType.bool`, returns `1` if `C` accepts `τ` and `0` otherwise.
* For `CoreType.max`, returns the maximum of `C.inv (activeBag τ) w` over all
  `w ∈ finalWitnesses C τ` (or `0` if no final witness exists).
* For `CoreType.min`, returns the minimum of `C.inv (activeBag τ) w` over all
  `w ∈ finalWitnesses C τ` (or `0` if no final witness exists). -/
def evalInv {k : ℕ} {W : Type*} [DecidableEq W] (C : DPCore k W) (τ : ITDTerm k) : ℤ :=
  match C.coreType with
  | .bool => if accepts C τ then 1 else 0
  | .max =>
      if h : (finalWitnesses C τ).Nonempty then
        ((finalWitnesses C τ).image (C.inv (activeBag τ))).max' (h.image _)
      else 0
  | .min =>
      if h : (finalWitnesses C τ).Nonempty then
        ((finalWitnesses C τ).image (C.inv (activeBag τ))).min' (h.image _)
      else 0

/-- For a Boolean decision DP-core (`C.coreType = .bool`), `evalInv` equals `1` if `C` accepts `τ`
and `0` otherwise. -/
theorem evalInv_of_bool {k : ℕ} {W : Type*} [DecidableEq W] {C : DPCore k W}
    (h : C.coreType = .bool) (τ : ITDTerm k) :
    evalInv C τ = if accepts C τ then 1 else 0 := by
  unfold evalInv; rw [h]

/-- For a maximization DP-core (`C.coreType = .max`), `evalInv` is at least the invariant value of
every final witness at the root. -/
theorem inv_le_evalInv_of_max {k : ℕ} {W : Type*} [DecidableEq W] {C : DPCore k W}
    (h : C.coreType = .max) {τ : ITDTerm k} {w : W} (hw : w ∈ finalWitnesses C τ) :
    C.inv (activeBag τ) w ≤ evalInv C τ := by
  have hne : (finalWitnesses C τ).Nonempty := ⟨w, hw⟩
  simp only [evalInv, h, hne, ↓reduceDIte]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hw)

/-- For a maximization DP-core (`C.coreType = .max`) with at least one final witness, `evalInv` is
attained by some final witness at the root. -/
theorem exists_mem_finalWitnesses_evalInv_eq_of_max {k : ℕ} {W : Type*} [DecidableEq W]
    {C : DPCore k W} (h : C.coreType = .max) {τ : ITDTerm k}
    (hne : (finalWitnesses C τ).Nonempty) :
    ∃ w ∈ finalWitnesses C τ, evalInv C τ = C.inv (activeBag τ) w := by
  simp only [evalInv, h, hne, ↓reduceDIte]
  rcases Finset.mem_image.mp (Finset.max'_mem
      ((finalWitnesses C τ).image (C.inv (activeBag τ))) (hne.image _)) with ⟨w, hw, hEq⟩
  exact ⟨w, hw, hEq.symm⟩

/-- For a maximization DP-core (`C.coreType = .max`) with an empty final witness set, `evalInv`
defaults to `0`. -/
theorem evalInv_eq_zero_of_max_of_not_accepts {k : ℕ} {W : Type*} [DecidableEq W]
    {C : DPCore k W} (h : C.coreType = .max) {τ : ITDTerm k} (hnot : ¬accepts C τ) :
    evalInv C τ = 0 := by
  change ¬(finalWitnesses C τ).Nonempty at hnot
  simp [evalInv, h, hnot]

/-- For a maximization DP-core (`C.coreType = .max`) with a singleton final witness set `{w}`,
`evalInv` equals `C.inv (activeBag τ) w`. -/
theorem evalInv_singleton_of_max {k : ℕ} {W : Type*} [DecidableEq W] {C : DPCore k W}
    (h : C.coreType = .max) {τ : ITDTerm k} {w : W}
    (hsingle : finalWitnesses C τ = {w}) :
    evalInv C τ = C.inv (activeBag τ) w := by
  have hw : w ∈ finalWitnesses C τ := by simp [hsingle]
  rcases exists_mem_finalWitnesses_evalInv_eq_of_max h ⟨w, hw⟩ with ⟨w', hw', hEq⟩
  rw [hsingle, Finset.mem_singleton] at hw'
  subst hw'; exact hEq

/-- For a minimization DP-core (`C.coreType = .min`), `evalInv` is at most the invariant value of
every final witness at the root. -/
theorem evalInv_le_inv_of_min {k : ℕ} {W : Type*} [DecidableEq W] {C : DPCore k W}
    (h : C.coreType = .min) {τ : ITDTerm k} {w : W} (hw : w ∈ finalWitnesses C τ) :
    evalInv C τ ≤ C.inv (activeBag τ) w := by
  have hne : (finalWitnesses C τ).Nonempty := ⟨w, hw⟩
  simp only [evalInv, h, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hw)

/-- For a minimization DP-core (`C.coreType = .min`) with at least one final witness, `evalInv` is
attained by some final witness at the root. -/
theorem exists_mem_finalWitnesses_evalInv_eq_of_min {k : ℕ} {W : Type*} [DecidableEq W]
    {C : DPCore k W} (h : C.coreType = .min) {τ : ITDTerm k}
    (hne : (finalWitnesses C τ).Nonempty) :
    ∃ w ∈ finalWitnesses C τ, evalInv C τ = C.inv (activeBag τ) w := by
  simp only [evalInv, h, hne, ↓reduceDIte]
  rcases Finset.mem_image.mp (Finset.min'_mem
      ((finalWitnesses C τ).image (C.inv (activeBag τ))) (hne.image _)) with ⟨w, hw, hEq⟩
  exact ⟨w, hw, hEq.symm⟩

/-- For a minimization DP-core (`C.coreType = .min`) with an empty final witness set, `evalInv`
defaults to `0`. -/
theorem evalInv_eq_zero_of_min_of_not_accepts {k : ℕ} {W : Type*} [DecidableEq W]
    {C : DPCore k W} (h : C.coreType = .min) {τ : ITDTerm k} (hnot : ¬accepts C τ) :
    evalInv C τ = 0 := by
  change ¬(finalWitnesses C τ).Nonempty at hnot
  simp [evalInv, h, hnot]

/-- For a minimization DP-core (`C.coreType = .min`) with a singleton final witness set `{w}`,
`evalInv` equals `C.inv (activeBag τ) w`. -/
theorem evalInv_singleton_of_min {k : ℕ} {W : Type*} [DecidableEq W] {C : DPCore k W}
    (h : C.coreType = .min) {τ : ITDTerm k} {w : W}
    (hsingle : finalWitnesses C τ = {w}) :
    evalInv C τ = C.inv (activeBag τ) w := by
  have hw : w ∈ finalWitnesses C τ := by simp [hsingle]
  rcases exists_mem_finalWitnesses_evalInv_eq_of_min h ⟨w, hw⟩ with ⟨w', hw', hEq⟩
  rw [hsingle, Finset.mem_singleton] at hw'
  subst hw'; exact hEq

/-- When a DP-core produces a unique final witness `{w}` at the root of `τ`, both `CoreType.max`
and `CoreType.min` evaluate to `C.inv (activeBag τ) w`. -/
theorem evalInv_singleton_of_ne_bool {k : ℕ} {W : Type*} [DecidableEq W] {C : DPCore k W}
    (h : C.coreType ≠ .bool) {τ : ITDTerm k} {w : W}
    (hsingle : finalWitnesses C τ = {w}) :
    evalInv C τ = C.inv (activeBag τ) w := by
  cases hct : C.coreType with
  | bool => exact False.elim (h hct)
  | max => exact evalInv_singleton_of_max hct hsingle
  | min => exact evalInv_singleton_of_min hct hsingle

/-- Decomposition-independence (graph-isomorphism invariance) of a DP-core `C`: on valid
$k$-instructive tree decompositions $\tau_1, \tau_2$, if the constructed graphs $G(\tau_1)$ and
$G(\tau_2)$ are isomorphic, then `C` produces identical acceptance decisions and invariant values
on $\tau_1$ and $\tau_2$. -/
def IsIsoInvariant {k : ℕ} {W : Type*} [DecidableEq W] (C : DPCore k W) : Prop :=
  ∀ ⦃τ₁ τ₂ : ITDTerm k⦄,
    IsValidITD τ₁ → IsValidITD τ₂ → Nonempty (itdGraph τ₁ ≃g itdGraph τ₂) →
      (accepts C τ₁ ↔ accepts C τ₂) ∧ evalInv C τ₁ = evalInv C τ₂

theorem isIsoInvariant_def {k : ℕ} {W : Type*} [DecidableEq W] (C : DPCore k W) :
    IsIsoInvariant C =
      (∀ ⦃τ₁ τ₂ : ITDTerm k⦄,
        IsValidITD τ₁ → IsValidITD τ₂ → Nonempty (itdGraph τ₁ ≃g itdGraph τ₂) →
          (accepts C τ₁ ↔ accepts C τ₂) ∧ evalInv C τ₁ = evalInv C τ₂) := rfl

/-- An isomorphism-invariant DP-core yields equivalent acceptance on isomorphic valid ITDs. -/
theorem IsIsoInvariant.accepts_iff {k : ℕ} {W : Type*} [DecidableEq W] {C : DPCore k W}
    (hC : IsIsoInvariant C) {τ₁ τ₂ : ITDTerm k}
    (h₁ : IsValidITD τ₁) (h₂ : IsValidITD τ₂)
    (hiso : Nonempty (itdGraph τ₁ ≃g itdGraph τ₂)) :
    accepts C τ₁ ↔ accepts C τ₂ :=
  (hC h₁ h₂ hiso).1

/-- An isomorphism-invariant DP-core yields equal Boolean acceptance on isomorphic valid ITDs. -/
theorem IsIsoInvariant.acceptsBool_eq {k : ℕ} {W : Type*} [DecidableEq W] {C : DPCore k W}
    (hC : IsIsoInvariant C) {τ₁ τ₂ : ITDTerm k}
    (h₁ : IsValidITD τ₁) (h₂ : IsValidITD τ₂)
    (hiso : Nonempty (itdGraph τ₁ ≃g itdGraph τ₂)) :
    acceptsBool C τ₁ = acceptsBool C τ₂ := by
  rw [Bool.eq_iff_iff, acceptsBool_eq_true_iff, acceptsBool_eq_true_iff]
  exact hC.accepts_iff h₁ h₂ hiso

/-- An isomorphism-invariant DP-core yields equal `evalInv` values on isomorphic valid ITDs. -/
theorem IsIsoInvariant.evalInv_eq {k : ℕ} {W : Type*} [DecidableEq W] {C : DPCore k W}
    (hC : IsIsoInvariant C) {τ₁ τ₂ : ITDTerm k}
    (h₁ : IsValidITD τ₁) (h₂ : IsValidITD τ₂)
    (hiso : Nonempty (itdGraph τ₁ ≃g itdGraph τ₂)) :
    evalInv C τ₁ = evalInv C τ₂ :=
  (hC h₁ h₂ hiso).2

/-- Any Boolean decision DP-core (`C.coreType = .bool`) whose acceptance predicate on valid ITDs
depends only on the isomorphism class of $G(\tau)$ is isomorphism-invariant. -/
theorem isIsoInvariant_of_bool {k : ℕ} {W : Type*} [DecidableEq W] {C : DPCore k W}
    (hbool : C.coreType = .bool)
    (hacc : ∀ ⦃τ₁ τ₂ : ITDTerm k⦄,
      IsValidITD τ₁ → IsValidITD τ₂ → Nonempty (itdGraph τ₁ ≃g itdGraph τ₂) →
        (accepts C τ₁ ↔ accepts C τ₂)) :
    IsIsoInvariant C := by
  intro τ₁ τ₂ h₁ h₂ hiso
  have hiff := hacc h₁ h₂ hiso
  refine ⟨hiff, ?_⟩
  rw [evalInv_of_bool hbool τ₁, evalInv_of_bool hbool τ₂]
  by_cases h : accepts C τ₁
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

/-- Any invariant or optimization DP-core that accepts all valid ITDs and whose numerical invariant
`evalInv` depends only on the isomorphism class of $G(\tau)$ is isomorphism-invariant. -/
theorem isIsoInvariant_of_accepts_all {k : ℕ} {W : Type*} [DecidableEq W] {C : DPCore k W}
    (hall : ∀ ⦃τ : ITDTerm k⦄, IsValidITD τ → accepts C τ)
    (hinv : ∀ ⦃τ₁ τ₂ : ITDTerm k⦄,
      IsValidITD τ₁ → IsValidITD τ₂ → Nonempty (itdGraph τ₁ ≃g itdGraph τ₂) →
        evalInv C τ₁ = evalInv C τ₂) :
    IsIsoInvariant C := by
  intro τ₁ τ₂ h₁ h₂ hiso
  exact ⟨⟨fun _ => hall h₂, fun _ => hall h₁⟩, hinv h₁ h₂ hiso⟩

/-! ### 2. Property File Formula Language and Evaluation Semantics -/

/-- Unary mathematical functions supported in property-file numeric expressions. -/
inductive UnaryMathFunc : Type
  | abs | acos | asin | atan | cos | exp | floor | ln | log | sin | sqrt | tan
  deriving DecidableEq, Repr

/-- Real-valued semantics of each unary mathematical function in the property-file language. -/
noncomputable def UnaryMathFunc.eval : UnaryMathFunc → ℝ → ℝ
  | .abs, x => |x|
  | .acos, x => Real.arccos x
  | .asin, x => Real.arcsin x
  | .atan, x => Real.arctan x
  | .cos, x => Real.cos x
  | .exp, x => Real.exp x
  | .floor, x => (⌊x⌋ : ℝ)
  | .ln, x => Real.log x
  | .log, x => Real.logb 10 x
  | .sin, x => Real.sin x
  | .sqrt, x => Real.sqrt x
  | .tan, x => Real.tan x

@[simp, grind =] theorem UnaryMathFunc.eval_abs (x : ℝ) : UnaryMathFunc.abs.eval x = |x| := rfl
@[simp, grind =] theorem UnaryMathFunc.eval_acos (x : ℝ) :
    UnaryMathFunc.acos.eval x = Real.arccos x := rfl
@[simp, grind =] theorem UnaryMathFunc.eval_asin (x : ℝ) :
    UnaryMathFunc.asin.eval x = Real.arcsin x := rfl
@[simp, grind =] theorem UnaryMathFunc.eval_atan (x : ℝ) :
    UnaryMathFunc.atan.eval x = Real.arctan x := rfl
@[simp, grind =] theorem UnaryMathFunc.eval_cos (x : ℝ) :
    UnaryMathFunc.cos.eval x = Real.cos x := rfl
@[simp, grind =] theorem UnaryMathFunc.eval_exp (x : ℝ) :
    UnaryMathFunc.exp.eval x = Real.exp x := rfl
@[simp, grind =] theorem UnaryMathFunc.eval_floor (x : ℝ) :
    UnaryMathFunc.floor.eval x = (⌊x⌋ : ℝ) := rfl
@[simp, grind =] theorem UnaryMathFunc.eval_ln (x : ℝ) :
    UnaryMathFunc.ln.eval x = Real.log x := rfl
@[simp, grind =] theorem UnaryMathFunc.eval_log (x : ℝ) :
    UnaryMathFunc.log.eval x = Real.logb 10 x := rfl
@[simp, grind =] theorem UnaryMathFunc.eval_sin (x : ℝ) :
    UnaryMathFunc.sin.eval x = Real.sin x := rfl
@[simp, grind =] theorem UnaryMathFunc.eval_sqrt (x : ℝ) :
    UnaryMathFunc.sqrt.eval x = Real.sqrt x := rfl
@[simp, grind =] theorem UnaryMathFunc.eval_tan (x : ℝ) :
    UnaryMathFunc.tan.eval x = Real.tan x := rfl

/-- Binary mathematical functions (`max`, `min`, `pow`) supported in property-file numeric
expressions. -/
inductive BinaryMathFunc : Type
  | max | min | pow
  deriving DecidableEq, Repr

/-- Real-valued semantics of each binary mathematical function in the property-file language. -/
noncomputable def BinaryMathFunc.eval : BinaryMathFunc → ℝ → ℝ → ℝ
  | .max, x, y => Max.max x y
  | .min, x, y => Min.min x y
  | .pow, x, y => Real.rpow x y

@[simp, grind =] theorem BinaryMathFunc.eval_max (x y : ℝ) :
    BinaryMathFunc.max.eval x y = Max.max x y := rfl
@[simp, grind =] theorem BinaryMathFunc.eval_min (x y : ℝ) :
    BinaryMathFunc.min.eval x y = Min.min x y := rfl
@[simp, grind =] theorem BinaryMathFunc.eval_pow (x y : ℝ) :
    BinaryMathFunc.pow.eval x y = Real.rpow x y := rfl

/-- Arithmetic and invariant-access expressions over DP-core variables `Var` in a property file. -/
inductive NumExpr (Var : Type*)
  | const (r : ℝ) : NumExpr Var
  | varVal (x : Var) : NumExpr Var
  | inv (x : Var) : NumExpr Var
  | add (e₁ e₂ : NumExpr Var) : NumExpr Var
  | sub (e₁ e₂ : NumExpr Var) : NumExpr Var
  | mul (e₁ e₂ : NumExpr Var) : NumExpr Var
  | div (e₁ e₂ : NumExpr Var) : NumExpr Var
  | unary (f : UnaryMathFunc) (e : NumExpr Var) : NumExpr Var
  | binary (f : BinaryMathFunc) (e₁ e₂ : NumExpr Var) : NumExpr Var

/-- Evaluates a numeric property expression given a Boolean variable-acceptance environment
`acceptEnv : Var → Bool` and a real-valued invariant environment `invEnv : Var → ℝ`. -/
noncomputable def NumExpr.eval {Var : Type*} (acceptEnv : Var → Bool) (invEnv : Var → ℝ) :
    NumExpr Var → ℝ
  | .const r => r
  | .varVal x => if acceptEnv x then 1 else 0
  | .inv x => invEnv x
  | .add e₁ e₂ => e₁.eval acceptEnv invEnv + e₂.eval acceptEnv invEnv
  | .sub e₁ e₂ => e₁.eval acceptEnv invEnv - e₂.eval acceptEnv invEnv
  | .mul e₁ e₂ => e₁.eval acceptEnv invEnv * e₂.eval acceptEnv invEnv
  | .div e₁ e₂ => e₁.eval acceptEnv invEnv / e₂.eval acceptEnv invEnv
  | .unary f e => f.eval (e.eval acceptEnv invEnv)
  | .binary f e₁ e₂ => f.eval (e₁.eval acceptEnv invEnv) (e₂.eval acceptEnv invEnv)

@[simp, grind =] theorem NumExpr.eval_const {Var : Type*} (acceptEnv : Var → Bool)
    (invEnv : Var → ℝ) (r : ℝ) : (NumExpr.const r).eval acceptEnv invEnv = r := rfl
@[simp, grind =] theorem NumExpr.eval_varVal {Var : Type*} (acceptEnv : Var → Bool)
    (invEnv : Var → ℝ) (x : Var) :
    (NumExpr.varVal x).eval acceptEnv invEnv = if acceptEnv x then 1 else 0 := rfl
@[simp, grind =] theorem NumExpr.eval_inv {Var : Type*} (acceptEnv : Var → Bool)
    (invEnv : Var → ℝ) (x : Var) : (NumExpr.inv x).eval acceptEnv invEnv = invEnv x := rfl
@[simp, grind =] theorem NumExpr.eval_add {Var : Type*} (acceptEnv : Var → Bool)
    (invEnv : Var → ℝ) (e₁ e₂ : NumExpr Var) :
    (NumExpr.add e₁ e₂).eval acceptEnv invEnv =
      e₁.eval acceptEnv invEnv + e₂.eval acceptEnv invEnv := rfl
@[simp, grind =] theorem NumExpr.eval_sub {Var : Type*} (acceptEnv : Var → Bool)
    (invEnv : Var → ℝ) (e₁ e₂ : NumExpr Var) :
    (NumExpr.sub e₁ e₂).eval acceptEnv invEnv =
      e₁.eval acceptEnv invEnv - e₂.eval acceptEnv invEnv := rfl
@[simp, grind =] theorem NumExpr.eval_mul {Var : Type*} (acceptEnv : Var → Bool)
    (invEnv : Var → ℝ) (e₁ e₂ : NumExpr Var) :
    (NumExpr.mul e₁ e₂).eval acceptEnv invEnv =
      e₁.eval acceptEnv invEnv * e₂.eval acceptEnv invEnv := rfl
@[simp, grind =] theorem NumExpr.eval_div {Var : Type*} (acceptEnv : Var → Bool)
    (invEnv : Var → ℝ) (e₁ e₂ : NumExpr Var) :
    (NumExpr.div e₁ e₂).eval acceptEnv invEnv =
      e₁.eval acceptEnv invEnv / e₂.eval acceptEnv invEnv := rfl
@[simp, grind =] theorem NumExpr.eval_unary {Var : Type*} (acceptEnv : Var → Bool)
    (invEnv : Var → ℝ) (f : UnaryMathFunc) (e : NumExpr Var) :
    (NumExpr.unary f e).eval acceptEnv invEnv = f.eval (e.eval acceptEnv invEnv) := rfl
@[simp, grind =] theorem NumExpr.eval_binary {Var : Type*} (acceptEnv : Var → Bool)
    (invEnv : Var → ℝ) (f : BinaryMathFunc) (e₁ e₂ : NumExpr Var) :
    (NumExpr.binary f e₁ e₂).eval acceptEnv invEnv =
      f.eval (e₁.eval acceptEnv invEnv) (e₂.eval acceptEnv invEnv) := rfl

/-- Standard real-analytic domain condition for each unary function in `UnaryMathFunc`, ruling out
totalized junk values on out-of-domain inputs (`ln`, `log`, `sqrt`, `acos`, `asin`, `tan`). -/
def UnaryMathFunc.InDomain : UnaryMathFunc → ℝ → Prop
  | .abs, _ | .atan, _ | .cos, _ | .exp, _ | .floor, _ | .sin, _ => True
  | .acos, x | .asin, x => -1 ≤ x ∧ x ≤ 1
  | .ln, x | .log, x => 0 < x
  | .sqrt, x => 0 ≤ x
  | .tan, x => Real.cos x ≠ 0

@[simp, grind =] theorem UnaryMathFunc.inDomain_ln_iff (x : ℝ) :
    UnaryMathFunc.ln.InDomain x ↔ 0 < x := Iff.rfl
@[simp, grind =] theorem UnaryMathFunc.inDomain_log_iff (x : ℝ) :
    UnaryMathFunc.log.InDomain x ↔ 0 < x := Iff.rfl
@[simp, grind =] theorem UnaryMathFunc.inDomain_sqrt_iff (x : ℝ) :
    UnaryMathFunc.sqrt.InDomain x ↔ 0 ≤ x := Iff.rfl
@[simp, grind =] theorem UnaryMathFunc.inDomain_acos_iff (x : ℝ) :
    UnaryMathFunc.acos.InDomain x ↔ -1 ≤ x ∧ x ≤ 1 := Iff.rfl
@[simp, grind =] theorem UnaryMathFunc.inDomain_asin_iff (x : ℝ) :
    UnaryMathFunc.asin.InDomain x ↔ -1 ≤ x ∧ x ≤ 1 := Iff.rfl
@[simp, grind =] theorem UnaryMathFunc.inDomain_tan_iff (x : ℝ) :
    UnaryMathFunc.tan.InDomain x ↔ Real.cos x ≠ 0 := Iff.rfl

/-- Standard real-analytic domain condition for each binary function in `BinaryMathFunc`. -/
def BinaryMathFunc.InDomain : BinaryMathFunc → ℝ → ℝ → Prop
  | .max, _, _ | .min, _, _ => True
  | .pow, x, y => 0 < x ∨ (x = 0 ∧ 0 < y)

@[simp, grind =] theorem BinaryMathFunc.inDomain_pow_iff (x y : ℝ) :
    BinaryMathFunc.pow.InDomain x y ↔ 0 < x ∨ (x = 0 ∧ 0 < y) := Iff.rfl

/-- Domain-validity predicate ensuring that evaluating a `NumExpr` under `(acceptEnv, invEnv)`
never divides by zero or evaluates a unary/binary function outside its real-analytic domain. -/
def NumExpr.WellDefined {Var : Type*} (acceptEnv : Var → Bool) (invEnv : Var → ℝ) :
    NumExpr Var → Prop
  | .const _ | .varVal _ | .inv _ => True
  | .add e₁ e₂ | .sub e₁ e₂ | .mul e₁ e₂ =>
      e₁.WellDefined acceptEnv invEnv ∧ e₂.WellDefined acceptEnv invEnv
  | .div e₁ e₂ =>
      e₁.WellDefined acceptEnv invEnv ∧ e₂.WellDefined acceptEnv invEnv ∧
        e₂.eval acceptEnv invEnv ≠ 0
  | .unary f e =>
      e.WellDefined acceptEnv invEnv ∧ f.InDomain (e.eval acceptEnv invEnv)
  | .binary f e₁ e₂ =>
      e₁.WellDefined acceptEnv invEnv ∧ e₂.WellDefined acceptEnv invEnv ∧
        f.InDomain (e₁.eval acceptEnv invEnv) (e₂.eval acceptEnv invEnv)

@[simp] theorem NumExpr.wellDefined_const {Var : Type*} (acceptEnv : Var → Bool)
    (invEnv : Var → ℝ) (r : ℝ) : (NumExpr.const r).WellDefined acceptEnv invEnv := trivial
@[simp] theorem NumExpr.wellDefined_varVal {Var : Type*} (acceptEnv : Var → Bool)
    (invEnv : Var → ℝ) (x : Var) : (NumExpr.varVal x).WellDefined acceptEnv invEnv := trivial
@[simp] theorem NumExpr.wellDefined_inv {Var : Type*} (acceptEnv : Var → Bool)
    (invEnv : Var → ℝ) (x : Var) : (NumExpr.inv x).WellDefined acceptEnv invEnv := trivial
@[simp, grind =] theorem NumExpr.wellDefined_div_iff {Var : Type*} (acceptEnv : Var → Bool)
    (invEnv : Var → ℝ) (e₁ e₂ : NumExpr Var) :
    (NumExpr.div e₁ e₂).WellDefined acceptEnv invEnv ↔
      e₁.WellDefined acceptEnv invEnv ∧ e₂.WellDefined acceptEnv invEnv ∧
        e₂.eval acceptEnv invEnv ≠ 0 := Iff.rfl

/-- Numeric relational comparison operators (`<`, `>`, `<=`, `>=`, `==`) in property-file
formulas. -/
inductive CmpOp : Type
  | lt | gt | le | ge | eq
  deriving DecidableEq, Repr

/-- Semantics of a comparison operator on real values. -/
def CmpOp.eval : CmpOp → ℝ → ℝ → Prop
  | .lt, x, y => x < y
  | .gt, x, y => x > y
  | .le, x, y => x ≤ y
  | .ge, x, y => x ≥ y
  | .eq, x, y => x = y

@[simp, grind =] theorem CmpOp.eval_lt (x y : ℝ) : CmpOp.lt.eval x y ↔ x < y := Iff.rfl
@[simp, grind =] theorem CmpOp.eval_gt (x y : ℝ) : CmpOp.gt.eval x y ↔ x > y := Iff.rfl
@[simp, grind =] theorem CmpOp.eval_le (x y : ℝ) : CmpOp.le.eval x y ↔ x ≤ y := Iff.rfl
@[simp, grind =] theorem CmpOp.eval_ge (x y : ℝ) : CmpOp.ge.eval x y ↔ x ≥ y := Iff.rfl
@[simp, grind =] theorem CmpOp.eval_eq (x y : ℝ) : CmpOp.eq.eval x y ↔ x = y := Iff.rfl

noncomputable instance instDecidableCmpOpEval (op : CmpOp) (x y : ℝ) :
    Decidable (op.eval x y) :=
  Classical.propDecidable (op.eval x y)

/-- Propositional and relational formulas over DP-core variables `Var` in a property file. -/
inductive PropFormula (Var : Type*)
  | true_ : PropFormula Var
  | false_ : PropFormula Var
  | var (x : Var) : PropFormula Var
  | not_ (φ : PropFormula Var) : PropFormula Var
  | and_ (φ₁ φ₂ : PropFormula Var) : PropFormula Var
  | or_ (φ₁ φ₂ : PropFormula Var) : PropFormula Var
  | implies_ (φ₁ φ₂ : PropFormula Var) : PropFormula Var
  | iff_ (φ₁ φ₂ : PropFormula Var) : PropFormula Var
  | cmp (op : CmpOp) (e₁ e₂ : NumExpr Var) : PropFormula Var

/-- Propositional satisfaction semantics of a property formula `φ` under variable-acceptance
environment `acceptEnv : Var → Bool` and invariant environment `invEnv : Var → ℝ`. -/
def PropFormula.Holds {Var : Type*} (acceptEnv : Var → Bool) (invEnv : Var → ℝ) :
    PropFormula Var → Prop
  | .true_ => True
  | .false_ => False
  | .var x => acceptEnv x = true
  | .not_ φ => ¬φ.Holds acceptEnv invEnv
  | .and_ φ₁ φ₂ => φ₁.Holds acceptEnv invEnv ∧ φ₂.Holds acceptEnv invEnv
  | .or_ φ₁ φ₂ => φ₁.Holds acceptEnv invEnv ∨ φ₂.Holds acceptEnv invEnv
  | .implies_ φ₁ φ₂ => φ₁.Holds acceptEnv invEnv → φ₂.Holds acceptEnv invEnv
  | .iff_ φ₁ φ₂ => (φ₁.Holds acceptEnv invEnv ↔ φ₂.Holds acceptEnv invEnv)
  | .cmp op e₁ e₂ => op.eval (e₁.eval acceptEnv invEnv) (e₂.eval acceptEnv invEnv)

@[simp] theorem PropFormula.holds_true {Var : Type*} (acceptEnv : Var → Bool) (invEnv : Var → ℝ) :
    (PropFormula.true_ : PropFormula Var).Holds acceptEnv invEnv := trivial
@[simp] theorem PropFormula.not_holds_false {Var : Type*} (acceptEnv : Var → Bool)
    (invEnv : Var → ℝ) : ¬(PropFormula.false_ : PropFormula Var).Holds acceptEnv invEnv :=
  not_false
@[simp, grind =] theorem PropFormula.holds_var_iff {Var : Type*} (acceptEnv : Var → Bool)
    (invEnv : Var → ℝ) (x : Var) :
    (PropFormula.var x).Holds acceptEnv invEnv ↔ acceptEnv x = true := Iff.rfl
@[simp, grind =] theorem PropFormula.holds_not_iff {Var : Type*} (acceptEnv : Var → Bool)
    (invEnv : Var → ℝ) (φ : PropFormula Var) :
    (PropFormula.not_ φ).Holds acceptEnv invEnv ↔ ¬φ.Holds acceptEnv invEnv := Iff.rfl
@[simp, grind =] theorem PropFormula.holds_and_iff {Var : Type*} (acceptEnv : Var → Bool)
    (invEnv : Var → ℝ) (φ₁ φ₂ : PropFormula Var) :
    (PropFormula.and_ φ₁ φ₂).Holds acceptEnv invEnv ↔
      φ₁.Holds acceptEnv invEnv ∧ φ₂.Holds acceptEnv invEnv := Iff.rfl
@[simp, grind =] theorem PropFormula.holds_or_iff {Var : Type*} (acceptEnv : Var → Bool)
    (invEnv : Var → ℝ) (φ₁ φ₂ : PropFormula Var) :
    (PropFormula.or_ φ₁ φ₂).Holds acceptEnv invEnv ↔
      φ₁.Holds acceptEnv invEnv ∨ φ₂.Holds acceptEnv invEnv := Iff.rfl
@[simp, grind =] theorem PropFormula.holds_implies_iff {Var : Type*} (acceptEnv : Var → Bool)
    (invEnv : Var → ℝ) (φ₁ φ₂ : PropFormula Var) :
    (PropFormula.implies_ φ₁ φ₂).Holds acceptEnv invEnv ↔
      (φ₁.Holds acceptEnv invEnv → φ₂.Holds acceptEnv invEnv) := Iff.rfl
@[simp, grind =] theorem PropFormula.holds_iff_iff {Var : Type*} (acceptEnv : Var → Bool)
    (invEnv : Var → ℝ) (φ₁ φ₂ : PropFormula Var) :
    (PropFormula.iff_ φ₁ φ₂).Holds acceptEnv invEnv ↔
      (φ₁.Holds acceptEnv invEnv ↔ φ₂.Holds acceptEnv invEnv) := Iff.rfl
@[simp, grind =] theorem PropFormula.holds_cmp_iff {Var : Type*} (acceptEnv : Var → Bool)
    (invEnv : Var → ℝ) (op : CmpOp) (e₁ e₂ : NumExpr Var) :
    (PropFormula.cmp op e₁ e₂).Holds acceptEnv invEnv ↔
      op.eval (e₁.eval acceptEnv invEnv) (e₂.eval acceptEnv invEnv) := Iff.rfl

/-- Boolean evaluation of a property formula `φ` under variable-acceptance environment
`acceptEnv : Var → Bool` and invariant environment `invEnv : Var → ℝ`. -/
noncomputable def PropFormula.eval {Var : Type*} (acceptEnv : Var → Bool) (invEnv : Var → ℝ) :
    PropFormula Var → Bool
  | .true_ => true
  | .false_ => false
  | .var x => acceptEnv x
  | .not_ φ => !(φ.eval acceptEnv invEnv)
  | .and_ φ₁ φ₂ => (φ₁.eval acceptEnv invEnv) && (φ₂.eval acceptEnv invEnv)
  | .or_ φ₁ φ₂ => (φ₁.eval acceptEnv invEnv) || (φ₂.eval acceptEnv invEnv)
  | .implies_ φ₁ φ₂ => !(φ₁.eval acceptEnv invEnv) || (φ₂.eval acceptEnv invEnv)
  | .iff_ φ₁ φ₂ => (φ₁.eval acceptEnv invEnv) == (φ₂.eval acceptEnv invEnv)
  | .cmp op e₁ e₂ => decide (op.eval (e₁.eval acceptEnv invEnv) (e₂.eval acceptEnv invEnv))

@[simp, grind =]
theorem PropFormula.eval_eq_true_iff {Var : Type*} (acceptEnv : Var → Bool) (invEnv : Var → ℝ)
    (φ : PropFormula Var) :
    φ.eval acceptEnv invEnv = true ↔ φ.Holds acceptEnv invEnv := by
  induction φ with
  | true_ => simp [PropFormula.eval]
  | false_ => simp [PropFormula.eval]
  | var x => simp [PropFormula.eval]
  | not_ φ ih => simp [PropFormula.eval, ← ih]
  | and_ φ₁ φ₂ ih₁ ih₂ => simp [PropFormula.eval, ih₁, ih₂]
  | or_ φ₁ φ₂ ih₁ ih₂ => simp [PropFormula.eval, ih₁, ih₂]
  | implies_ φ₁ φ₂ ih₁ ih₂ =>
      simp only [PropFormula.eval, Bool.or_eq_true, Bool.not_eq_true',
        PropFormula.holds_implies_iff, ← ih₁, ← ih₂]
      cases φ₁.eval acceptEnv invEnv <;> simp
  | iff_ φ₁ φ₂ ih₁ ih₂ =>
      simp only [PropFormula.eval, beq_iff_eq, PropFormula.holds_iff_iff, ← ih₁, ← ih₂]
      cases φ₁.eval acceptEnv invEnv <;> cases φ₂.eval acceptEnv invEnv <;> simp
  | cmp op e₁ e₂ => simp [PropFormula.eval]

@[simp, grind =]
theorem PropFormula.eval_eq_false_iff {Var : Type*} (acceptEnv : Var → Bool) (invEnv : Var → ℝ)
    (φ : PropFormula Var) :
    φ.eval acceptEnv invEnv = false ↔ ¬φ.Holds acceptEnv invEnv := by
  rw [← Bool.not_eq_true, PropFormula.eval_eq_true_iff]

/-- If two variable environments agree on all acceptance and invariant values, every numeric
expression evaluates to the same real number under both environments. -/
theorem NumExpr.eval_congr {Var : Type*} {acceptEnv₁ acceptEnv₂ : Var → Bool}
    {invEnv₁ invEnv₂ : Var → ℝ} (hacc : acceptEnv₁ = acceptEnv₂) (hinv : invEnv₁ = invEnv₂)
    (e : NumExpr Var) :
    e.eval acceptEnv₁ invEnv₁ = e.eval acceptEnv₂ invEnv₂ := by
  subst hacc; subst hinv; rfl

/-- If two variable environments agree on all acceptance and invariant values, every property
formula has identical satisfaction and Boolean evaluation under both environments. -/
theorem PropFormula.eval_congr {Var : Type*} {acceptEnv₁ acceptEnv₂ : Var → Bool}
    {invEnv₁ invEnv₂ : Var → ℝ} (hacc : acceptEnv₁ = acceptEnv₂) (hinv : invEnv₁ = invEnv₂)
    (φ : PropFormula Var) :
    (φ.Holds acceptEnv₁ invEnv₁ ↔ φ.Holds acceptEnv₂ invEnv₂) ∧
      φ.eval acceptEnv₁ invEnv₁ = φ.eval acceptEnv₂ invEnv₂ := by
  subst hacc; subst hinv; exact ⟨Iff.rfl, rfl⟩

/-- When a family of isomorphism-invariant DP-cores is evaluated on two valid ITDs $\tau_1, \tau_2$
with $G(\tau_1) \simeq_g G(\tau_2)$, every property formula $\varphi$ produces identical
satisfaction and Boolean evaluation results on $\tau_1$ and $\tau_2$. -/
theorem PropFormula.holds_iff_of_isIsoInvariant {k : ℕ} {Var : Type*}
    {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (C : (x : Var) → DPCore k (W x)) (hC : ∀ x, IsIsoInvariant (C x))
    {τ₁ τ₂ : ITDTerm k} (h₁ : IsValidITD τ₁) (h₂ : IsValidITD τ₂)
    (hiso : Nonempty (itdGraph τ₁ ≃g itdGraph τ₂)) (φ : PropFormula Var) :
    (φ.Holds (fun x => acceptsBool (C x) τ₁) (fun x => (evalInv (C x) τ₁ : ℝ)) ↔
      φ.Holds (fun x => acceptsBool (C x) τ₂) (fun x => (evalInv (C x) τ₂ : ℝ))) ∧
    φ.eval (fun x => acceptsBool (C x) τ₁) (fun x => (evalInv (C x) τ₁ : ℝ)) =
      φ.eval (fun x => acceptsBool (C x) τ₂) (fun x => (evalInv (C x) τ₂ : ℝ)) := by
  apply PropFormula.eval_congr
  · funext x; exact (hC x).acceptsBool_eq h₁ h₂ hiso
  · funext x; exact congrArg Int.cast ((hC x).evalInv_eq h₁ h₂ hiso)

theorem evalInv_def {k : ℕ} {W : Type*} [DecidableEq W] (C : DPCore k W) (τ : ITDTerm k) :
    evalInv C τ =
      match C.coreType with
      | .bool => if accepts C τ then 1 else 0
      | .max =>
          if h : (finalWitnesses C τ).Nonempty then
            ((finalWitnesses C τ).image (C.inv (activeBag τ))).max' (h.image _)
          else 0
      | .min =>
          if h : (finalWitnesses C τ).Nonempty then
            ((finalWitnesses C τ).image (C.inv (activeBag τ))).min' (h.image _)
          else 0 := rfl

/-- Evaluation of a property formula `φ` on an instruction tree `τ` via a family of DP-cores `C`,
binding each variable `x : Var` to its Boolean acceptance and real-cast invariant value. -/
def PropFormula.HoldsOnITD {k : ℕ} {Var : Type*} {W : Var → Type*} [∀ x, DecidableEq (W x)]
    (C : (x : Var) → DPCore k (W x)) (φ : PropFormula Var) (τ : ITDTerm k) : Prop :=
  φ.Holds (fun x => acceptsBool (C x) τ) (fun x => (evalInv (C x) τ : ℝ))

theorem PropFormula.holdsOnITD_def {k : ℕ} {Var : Type*} {W : Var → Type*}
    [∀ x, DecidableEq (W x)] (C : (x : Var) → DPCore k (W x)) (φ : PropFormula Var)
    (τ : ITDTerm k) :
    φ.HoldsOnITD C τ =
      φ.Holds (fun x => acceptsBool (C x) τ) (fun x => (evalInv (C x) τ : ℝ)) := rfl

@[simp, grind =]
theorem PropFormula.holdsOnITD_iff {k : ℕ} {Var : Type*} {W : Var → Type*}
    [∀ x, DecidableEq (W x)] (C : (x : Var) → DPCore k (W x)) (φ : PropFormula Var)
    (τ : ITDTerm k) :
    φ.HoldsOnITD C τ ↔
      φ.Holds (fun x => acceptsBool (C x) τ) (fun x => (evalInv (C x) τ : ℝ)) := Iff.rfl

/-- Acceptance of a property formula on a valid ITD depends only on the root active-label bag and
the root witness sets produced by the bound DP-cores. -/
theorem evalInv_eq_of_activeBag_eq_of_evalWitnesses_eq {k : ℕ} {W : Type*} [DecidableEq W]
    (C : DPCore k W) {τ₁ τ₂ : ITDTerm k}
    (hbag : activeBag τ₁ = activeBag τ₂)
    (hwit : evalWitnesses C τ₁ = evalWitnesses C τ₂) :
    (accepts C τ₁ ↔ accepts C τ₂) ∧ evalInv C τ₁ = evalInv C τ₂ := by
  have hfin : finalWitnesses C τ₁ = finalWitnesses C τ₂ := by
    rw [finalWitnesses_def, finalWitnesses_def, hbag, hwit]
  have hacc : accepts C τ₁ ↔ accepts C τ₂ := by
    rw [accepts_iff, accepts_iff, hfin]
  refine ⟨hacc, ?_⟩
  rw [evalInv_def, evalInv_def]
  cases C.coreType with
  | bool =>
      by_cases h : accepts C τ₁
      · simp [h, hacc.mp h]
      · simp [h, mt hacc.mpr h]
  | max => simp [hfin, hbag]
  | min => simp [hfin, hbag]

end Papers.arxiv_2605_09732

end
