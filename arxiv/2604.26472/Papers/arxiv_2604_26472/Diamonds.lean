module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Pasechnyuk-Vilensky,
   "Order-Sensitive Sequential Interventions on Ideal Lattices", arXiv:2604.26472,
   https://arxiv.org/abs/2604.26472. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26472.StateSpace
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.Logic.Relation

import Mathlib.Tactic.Abel

/-!
# Diamonds and Rewriting of Same-Endpoint Admissible Paths

This module formalizes Section 3 (`\label{sec:diamonds}`) and the remaining parts of Appendix A
(`\label{app:comb}`: `\label{lem:adj-swap-app}`, `\label{prop:swap-diamond-app}`, and the proof
of `\label{thm:diamond-representation-main}`) of Dmitry Pasechnyuk-Vilensky,
*Order-Sensitive Sequential Interventions on Ideal Lattices* (`arXiv:2604.26472`), in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2604.26472».Diamond`: elementary diamond $d = (I; u, v)$ with
  $u, v \in \mathcal{A}(I)$ and $u <_\tau v$, together with its top ideal `Diamond.top`, lower and
  upper boundary paths `Diamond.lowerPath`, `Diamond.upperPath`, and incomparability
  `Diamond.incomp`.
- `Papers.«arxiv-2604.26472».pathChain`, `Papers.«arxiv-2604.26472».Diamond.boundaryChain`: formal
  $1$-chains of admissible paths in `FreeAbelianGroup (AdmissibleEdge S)` and the signed boundary
  chain $\partial d$, with `Diamond.boundaryChain_ne_zero` and bridge
  `Papers.«arxiv-2604.26472».lift_pathChain_eq_pathValuation`.
- `Papers.«arxiv-2604.26472».IsDiamondSwap`, `Papers.«arxiv-2604.26472».DiamondSwapSeq`: single
  elementary diamond swaps and finite diamond-swap sequences with chain-difference identities
  `IsDiamondSwap.pathChain_sub` and `DiamondSwapSeq.pathChain_sub`.
- `Papers.«arxiv-2604.26472».AdmissiblePath.adjacentSwap`,
  `Papers.«arxiv-2604.26472».adjacentSwap_isDiamondSwap`: adjacent swaps of incomparable consecutive
  actions in an admissible path and proof that every adjacent swap is a diamond swap.
- `Papers.«arxiv-2604.26472».adj_swap_connectivity`,
  `Papers.«arxiv-2604.26472».adj_swap_connectivity_linearExt`,
  `Papers.«arxiv-2604.26472».diamondSwapSeqOfPaths`,
  `Papers.«arxiv-2604.26472».diamondSwapSeqOfPaths_length_le`: constructive bubble-last-element
  adjacent-swap connectivity on `AdmissiblePath` (with $\binom{L}{2}$ swap bound) and on linear
  extensions `Equiv.IsLinearExtension`.
- `Papers.«arxiv-2604.26472».diamond_representation`: Theorem
  `\label{thm:diamond-representation-main}` (`\label{eq:diamond-representation}`), expressing any
  same-endpoint path difference as a finite signed sum of diamond boundaries.
- `Papers.«arxiv-2604.26472».boolProdDiamond`,
  `Papers.«arxiv-2604.26472».boolProd_isDiamondSwap`: concrete non-degenerate diamond witness on
  `Bool × Bool`.

## Source correspondence

- `nipsreal.tex`:
  - Section `\label{sec:diamonds}`:
    - Definition (Diamonds): `Diamond`, `Diamond.top`, `Diamond.lowerPath`, `Diamond.upperPath`.
    - Theorem `\label{thm:diamond-representation-main}`, `\label{eq:diamond-representation}`:
      `diamond_representation`, `diamondSwapSeqOfPaths`.
  - Appendix `\label{app:comb}`:
    - Lemma `\label{lem:adj-swap-app}`: `adj_swap_connectivity`, `adj_swap_connectivity_linearExt`,
      `diamondSwapSeqOfPaths_length_le`.
    - Proposition `\label{prop:swap-diamond-app}`: `AdmissiblePath.adjacentSwap`,
      `adjacentSwap_isDiamondSwap`.
    - Proof of `\label{thm:diamond-representation-main}`: `diamond_representation_swapSeq`,
      `diamond_representation_chain`, `diamond_representation`.

-/

@[expose] public section

namespace Papers.arxiv_2604_26472

/-! ### Path Decomposition and Concatenation Helpers -/

section PathHelpers

variable {S : Type*} [PartialOrder S]

@[simp, grind =]
lemma AdmissiblePath.append_assoc {I₁ I₂ I₃ I₄ : LowerSet S}
    (γ₁ : AdmissiblePath I₁ I₂) (γ₂ : AdmissiblePath I₂ I₃) (γ₃ : AdmissiblePath I₃ I₄) :
    (γ₁.append γ₂).append γ₃ = γ₁.append (γ₂.append γ₃) := by
  ext1
  simp [List.append_assoc]

@[simp, grind =]
lemma AdmissiblePath.nil_append {I J : LowerSet S} (γ : AdmissiblePath I J) :
    (AdmissiblePath.nil I).append γ = γ := by
  ext1
  simp

@[simp, grind =]
lemma AdmissiblePath.append_nil {I J : LowerSet S} (γ : AdmissiblePath I J) :
    γ.append (AdmissiblePath.nil J) = γ := by
  ext1
  simp

lemma AdmissiblePath.cons_eq_single_append {I J : LowerSet S} (a : S)
    (ha : a ∈ admissibleAdditions I) (γ : AdmissiblePath (insertAdmissible I a ha) J) :
    AdmissiblePath.cons a ha γ = (AdmissiblePath.single ⟨I, a, ha⟩).append γ := by
  ext1
  have h := AdmissiblePath.append_actions (AdmissiblePath.single ⟨I, a, ha⟩) γ
  rw [AdmissiblePath.cons_actions, h, AdmissiblePath.single_actions, List.singleton_append]

lemma AdmissiblePath.edges_eq_nil_of_actions_eq_nil {I J : LowerSet S}
    (γ : AdmissiblePath I J) (h : γ.actions = []) : γ.edges = [] := by
  apply List.eq_nil_of_length_eq_zero
  rw [γ.edges_length, γ.length_def, h, List.length_nil]

end PathHelpers

/-! ### Elementary Diamonds -/

section Diamond

/-- An elementary diamond $d = (I; u, v)$ above an ideal $I \in J(P)$, consisting of two
admissible additions $u, v \in \mathcal{A}(I)$ with $u <_\tau v$. Incomparability $u \parallel v$
follows automatically from `isAntichain_admissibleAdditions`. -/
@[ext]
structure Diamond {S : Type*} [PartialOrder S] [Fintype S] (τ : LinearExt S) where
  /-- Base ideal `I`. -/
  base : LowerSet S
  /-- First admissible addition `u`, preceding `v` in `τ`. -/
  fst : S
  /-- Second admissible addition `v`, following `u` in `τ`. -/
  snd : S
  /-- Admissibility witness `u ∈ admissibleAdditions base`. -/
  fst_mem : fst ∈ admissibleAdditions base
  /-- Admissibility witness `v ∈ admissibleAdditions base`. -/
  snd_mem : snd ∈ admissibleAdditions base
  /-- Linear extension ordering `u <_\tau v`. -/
  lt_tau : τ.lt fst snd

variable {S : Type*} [PartialOrder S] [Fintype S] {τ : LinearExt S}

instance Diamond.instFinite (τ : LinearExt S) : Finite (Diamond τ) :=
  Finite.of_injective (fun d ↦ (d.base, d.fst, d.snd)) fun _ _ h ↦
    Diamond.ext (congr_arg Prod.fst h)
      (congr_arg (fun p ↦ p.2.1) h) (congr_arg (fun p ↦ p.2.2) h)

noncomputable instance Diamond.instFintype (τ : LinearExt S) : Fintype (Diamond τ) :=
  Fintype.ofFinite _

namespace Diamond

/-- The two corner actions `d.fst` and `d.snd` of a diamond are distinct. -/
lemma ne (d : Diamond τ) : d.fst ≠ d.snd :=
  (τ.lt_iff_le_and_ne.mp d.lt_tau).2

/-- The two corner actions `d.fst` and `d.snd` of a diamond are incomparable in `S`. -/
lemma incomp (d : Diamond τ) : ¬ d.fst ≤ d.snd ∧ ¬ d.snd ≤ d.fst :=
  ⟨fun h ↦ isAntichain_admissibleAdditions d.base d.fst_mem d.snd_mem d.ne h,
   fun h ↦ isAntichain_admissibleAdditions d.base d.snd_mem d.fst_mem d.ne.symm h⟩

/-- Admissibility of `d.snd` after inserting `d.fst` into `d.base`. -/
lemma snd_mem_insert (d : Diamond τ) :
    d.snd ∈ admissibleAdditions (insertAdmissible d.base d.fst d.fst_mem) :=
  mem_admissibleAdditions_insertAdmissible d.fst_mem d.snd_mem d.ne

/-- Admissibility of `d.fst` after inserting `d.snd` into `d.base`. -/
lemma fst_mem_insert (d : Diamond τ) :
    d.fst ∈ admissibleAdditions (insertAdmissible d.base d.snd d.snd_mem) :=
  mem_admissibleAdditions_insertAdmissible d.snd_mem d.fst_mem d.ne.symm

/-- Top ideal `I ∪ {u, v}` of a diamond `d = (I; u, v)`. -/
def top (d : Diamond τ) : LowerSet S :=
  insertAdmissible (insertAdmissible d.base d.fst d.fst_mem) d.snd d.snd_mem_insert

/-- Definitional unfolding of `Diamond.top`. -/
lemma top_def (d : Diamond τ) :
    d.top = insertAdmissible (insertAdmissible d.base d.fst d.fst_mem) d.snd d.snd_mem_insert :=
  rfl

@[simp, grind =]
lemma coe_top (d : Diamond τ) :
    ((d.top : LowerSet S) : Set S) = insert d.snd (insert d.fst (d.base : Set S)) :=
  rfl

@[simp, grind =]
lemma mem_top_iff (d : Diamond τ) (x : S) :
    x ∈ d.top ↔ x = d.snd ∨ x = d.fst ∨ x ∈ d.base :=
  Iff.rfl

/-- Reversing the insertion order yields the same top ideal `I ∪ {v, u} = I ∪ {u, v}`. -/
lemma top_eq_swap (d : Diamond τ) :
    insertAdmissible (insertAdmissible d.base d.snd d.snd_mem) d.fst d.fst_mem_insert = d.top := by
  ext x
  simp only [SetLike.mem_coe, top_def, mem_insertAdmissible_iff]
  tauto

/-- Join expression for `Diamond.top`. -/
lemma top_eq_sup (d : Diamond τ) :
    d.top = d.base ⊔ LowerSet.Iic d.fst ⊔ LowerSet.Iic d.snd := by
  rw [top_def, insertAdmissible_eq_sup_Iic, insertAdmissible_eq_sup_Iic]

lemma base_lt_insert_fst (d : Diamond τ) :
    d.base < insertAdmissible d.base d.fst d.fst_mem :=
  lt_insertAdmissible d.base d.fst d.fst_mem

lemma insert_fst_lt_top (d : Diamond τ) :
    insertAdmissible d.base d.fst d.fst_mem < d.top :=
  lt_insertAdmissible _ d.snd d.snd_mem_insert

lemma base_lt_insert_snd (d : Diamond τ) :
    d.base < insertAdmissible d.base d.snd d.snd_mem :=
  lt_insertAdmissible d.base d.snd d.snd_mem

lemma insert_snd_lt_top (d : Diamond τ) :
    insertAdmissible d.base d.snd d.snd_mem < d.top := by
  rw [← d.top_eq_swap]
  exact lt_insertAdmissible _ d.fst d.fst_mem_insert

lemma base_lt_top (d : Diamond τ) : d.base < d.top :=
  lt_trans d.base_lt_insert_fst d.insert_fst_lt_top

lemma pair_subset_admissibleAdditions (d : Diamond τ) :
    ({d.fst, d.snd} : Set S) ⊆ admissibleAdditions d.base := by
  intro x hx
  rcases hx with rfl | rfl
  · exact d.fst_mem
  · exact d.snd_mem

lemma top_eq_lowerSetUnion (d : Diamond τ) :
    d.top = lowerSetUnion d.base d.pair_subset_admissibleAdditions Set.Subset.rfl := by
  ext x
  simp only [SetLike.mem_coe, mem_top_iff, mem_lowerSetUnion_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  tauto

/-- Lower boundary path $I \to I \cup \{u\} \to I \cup \{u, v\}$ of a diamond $d = (I; u, v)$
with $u <_\tau v$. -/
def lowerPath (d : Diamond τ) : AdmissiblePath d.base d.top :=
  AdmissiblePath.cons d.fst d.fst_mem
    (AdmissiblePath.cons d.snd d.snd_mem_insert ⟨[], trivial, rfl⟩)

/-- Definitional unfolding of `Diamond.lowerPath`. -/
lemma lowerPath_def (d : Diamond τ) :
    d.lowerPath =
      AdmissiblePath.cons d.fst d.fst_mem
        (AdmissiblePath.cons d.snd d.snd_mem_insert ⟨[], trivial, rfl⟩) :=
  rfl

@[simp, grind =]
lemma lowerPath_actions (d : Diamond τ) : d.lowerPath.actions = [d.fst, d.snd] :=
  rfl

@[simp, grind =]
lemma lowerPath_length (d : Diamond τ) : d.lowerPath.length = 2 :=
  rfl

@[simp, grind =]
lemma lowerPath_edges (d : Diamond τ) :
    d.lowerPath.edges =
      [⟨d.base, d.fst, d.fst_mem⟩,
       ⟨insertAdmissible d.base d.fst d.fst_mem, d.snd, d.snd_mem_insert⟩] := by
  dsimp only [lowerPath]
  rw [AdmissiblePath.cons_edges, AdmissiblePath.cons_edges,
    AdmissiblePath.edges_eq_nil_of_actions_eq_nil _ rfl]

/-- Upper boundary path $I \to I \cup \{v\} \to I \cup \{u, v\}$ of a diamond $d = (I; u, v)$
with $u <_\tau v$. -/
def upperPath (d : Diamond τ) : AdmissiblePath d.base d.top :=
  AdmissiblePath.cons d.snd d.snd_mem
    (AdmissiblePath.cons d.fst d.fst_mem_insert ⟨[], trivial, d.top_eq_swap⟩)

/-- Definitional unfolding of `Diamond.upperPath`. -/
lemma upperPath_def (d : Diamond τ) :
    d.upperPath =
      AdmissiblePath.cons d.snd d.snd_mem
        (AdmissiblePath.cons d.fst d.fst_mem_insert ⟨[], trivial, d.top_eq_swap⟩) :=
  rfl

@[simp, grind =]
lemma upperPath_actions (d : Diamond τ) : d.upperPath.actions = [d.snd, d.fst] :=
  rfl

@[simp, grind =]
lemma upperPath_length (d : Diamond τ) : d.upperPath.length = 2 :=
  rfl

@[simp, grind =]
lemma upperPath_edges (d : Diamond τ) :
    d.upperPath.edges =
      [⟨d.base, d.snd, d.snd_mem⟩,
       ⟨insertAdmissible d.base d.snd d.snd_mem, d.fst, d.fst_mem_insert⟩] := by
  dsimp only [upperPath]
  rw [AdmissiblePath.cons_edges, AdmissiblePath.cons_edges,
    AdmissiblePath.edges_eq_nil_of_actions_eq_nil _ rfl]

/-- The lower and upper boundary paths of every diamond are distinct. -/
lemma lowerPath_ne_upperPath (d : Diamond τ) : d.lowerPath ≠ d.upperPath := by
  intro h
  have hact := congr_arg AdmissiblePath.actions h
  simp only [lowerPath_actions, upperPath_actions, List.cons.injEq] at hact
  exact d.ne hact.1

end Diamond

end Diamond

/-! ### Formal 1-Chains and Diamond Boundaries -/

section Chains

section PathChain

variable {S : Type*} [PartialOrder S]

/-- The formal $1$-chain in `FreeAbelianGroup (AdmissibleEdge S)` associated with an admissible
path $\gamma$. -/
def pathChain {I J : LowerSet S} (γ : AdmissiblePath I J) :
    FreeAbelianGroup (AdmissibleEdge S) :=
  (γ.edges.map FreeAbelianGroup.of).sum

/-- Definitional unfolding of `pathChain`. -/
lemma pathChain_def {I J : LowerSet S} (γ : AdmissiblePath I J) :
    pathChain γ = (γ.edges.map FreeAbelianGroup.of).sum :=
  rfl

@[simp, grind =]
lemma pathChain_nil (I : LowerSet S) : pathChain (AdmissiblePath.nil I) = 0 :=
  rfl

@[simp, grind =]
lemma pathChain_single (e : AdmissibleEdge S) :
    pathChain (AdmissiblePath.single e) = FreeAbelianGroup.of e := by
  simp [pathChain]

@[simp, grind =]
lemma pathChain_cons {I J : LowerSet S} (a : S) (ha : a ∈ admissibleAdditions I)
    (γ : AdmissiblePath (insertAdmissible I a ha) J) :
    pathChain (AdmissiblePath.cons a ha γ) =
      FreeAbelianGroup.of ⟨I, a, ha⟩ + pathChain γ := by
  simp [pathChain]

@[simp, grind =]
lemma pathChain_append {I K J : LowerSet S} (γ₁ : AdmissiblePath I K)
    (γ₂ : AdmissiblePath K J) :
    pathChain (γ₁.append γ₂) = pathChain γ₁ + pathChain γ₂ := by
  simp [pathChain, List.map_append, List.sum_append]

lemma pathChain_eq_zero_of_actions_eq_nil {I J : LowerSet S} (γ : AdmissiblePath I J)
    (h : γ.actions = []) : pathChain γ = 0 := by
  rw [pathChain_def, AdmissiblePath.edges_eq_nil_of_actions_eq_nil γ h]
  rfl

/-- Evaluating an edge field on `pathChain γ` via `FreeAbelianGroup.lift` recovers the path
valuation `pathValuation g γ`. -/
lemma lift_pathChain_eq_pathValuation (g : EdgeField S) {I J : LowerSet S}
    (γ : AdmissiblePath I J) :
    FreeAbelianGroup.lift g (pathChain γ) = pathValuation g γ := by
  rw [pathChain_def, pathValuation_def]
  induction γ.edges with
  | nil => simp
  | cons e es ih => simp [ih]

end PathChain

variable {S : Type*} [PartialOrder S] [Fintype S] {τ : LinearExt S}

/-- The formal boundary $1$-chain $\partial d$ of a diamond $d = (I; u, v)$ with $u <_\tau v$,
defined as `pathChain d.upperPath - pathChain d.lowerPath`. -/
def Diamond.boundaryChain (d : Diamond τ) : FreeAbelianGroup (AdmissibleEdge S) :=
  pathChain d.upperPath - pathChain d.lowerPath

/-- Definitional unfolding of `Diamond.boundaryChain`. -/
lemma Diamond.boundaryChain_def (d : Diamond τ) :
    d.boundaryChain = pathChain d.upperPath - pathChain d.lowerPath :=
  rfl

/-- Explicit expansion of `Diamond.boundaryChain` into the four signed diamond edges. -/
lemma Diamond.boundaryChain_eq (d : Diamond τ) :
    d.boundaryChain =
      (FreeAbelianGroup.of ⟨d.base, d.snd, d.snd_mem⟩ +
        FreeAbelianGroup.of
          ⟨insertAdmissible d.base d.snd d.snd_mem, d.fst, d.fst_mem_insert⟩) -
      (FreeAbelianGroup.of ⟨d.base, d.fst, d.fst_mem⟩ +
        FreeAbelianGroup.of
          ⟨insertAdmissible d.base d.fst d.fst_mem, d.snd, d.snd_mem_insert⟩) := by
  simp [Diamond.boundaryChain_def, pathChain_def, add_zero]

/-- Evaluating an edge field `g` on `d.boundaryChain` yields the signed curvature sum
$g(I, v) + g(I \cup \{v\}, u) - g(I, u) - g(I \cup \{u\}, v)$. -/
lemma Diamond.lift_boundaryChain (g : EdgeField S) (d : Diamond τ) :
    FreeAbelianGroup.lift g d.boundaryChain =
      g ⟨d.base, d.snd, d.snd_mem⟩ +
        g ⟨insertAdmissible d.base d.snd d.snd_mem, d.fst, d.fst_mem_insert⟩ -
        g ⟨d.base, d.fst, d.fst_mem⟩ -
        g ⟨insertAdmissible d.base d.fst d.fst_mem, d.snd, d.snd_mem_insert⟩ := by
  rw [Diamond.boundaryChain_eq]
  simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of]
  rw [sub_add_eq_sub_sub]

/-- The boundary $1$-chain of every diamond is nonzero. -/
theorem Diamond.boundaryChain_ne_zero (d : Diamond τ) : d.boundaryChain ≠ 0 := by
  classical
  let eTop : AdmissibleEdge S := ⟨d.base, d.snd, d.snd_mem⟩
  let f : AdmissibleEdge S → ℤ := fun e ↦ if e = eTop then 1 else 0
  have h₁ : (⟨insertAdmissible d.base d.snd d.snd_mem, d.fst, d.fst_mem_insert⟩ :
      AdmissibleEdge S) ≠ eTop := fun h ↦ d.ne (congr_arg AdmissibleEdge.act h)
  have h₂ : (⟨d.base, d.fst, d.fst_mem⟩ : AdmissibleEdge S) ≠ eTop :=
    fun h ↦ d.ne (congr_arg AdmissibleEdge.act h)
  have h₃ : (⟨insertAdmissible d.base d.fst d.fst_mem, d.snd, d.snd_mem_insert⟩ :
      AdmissibleEdge S) ≠ eTop :=
    fun h ↦ d.base_lt_insert_fst.ne' (congr_arg AdmissibleEdge.base h)
  intro hzero
  have heval : FreeAbelianGroup.lift f d.boundaryChain = 0 := by rw [hzero, map_zero]
  rw [Diamond.boundaryChain_eq] at heval
  simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of] at heval
  have hfeTop : f eTop = 1 := ite_eq_left rfl
  have hf₁ : f ⟨insertAdmissible d.base d.snd d.snd_mem, d.fst, d.fst_mem_insert⟩ = 0 :=
    ite_eq_right h₁
  have hf₂ : f ⟨d.base, d.fst, d.fst_mem⟩ = 0 := ite_eq_right h₂
  have hf₃ : f ⟨insertAdmissible d.base d.fst d.fst_mem, d.snd, d.snd_mem_insert⟩ = 0 :=
    ite_eq_right h₃
  rw [show f ⟨d.base, d.snd, d.snd_mem⟩ = f eTop from rfl, hfeTop, hf₁, hf₂, hf₃] at heval
  omega

end Chains

/-! ### Elementary Diamond Swaps and Swap Sequences -/

section DiamondSwaps

/-- Predicate asserting that `γ₂` is obtained from `γ₁` by a single elementary swap across the
diamond `d` with orientation sign `ε ∈ {1, -1}` (`ε = 1` replaces `d.lowerPath` by `d.upperPath`;
`ε = -1` replaces `d.upperPath` by `d.lowerPath`). -/
def IsDiamondSwap {S : Type*} [PartialOrder S] [Fintype S] (τ : LinearExt S) (d : Diamond τ)
    (ε : ℤ) {I J : LowerSet S} (γ₁ γ₂ : AdmissiblePath I J) : Prop :=
  (ε = 1 ∨ ε = -1) ∧
    ∃ (α : AdmissiblePath I d.base) (β : AdmissiblePath d.top J),
      (ε = 1 ∧ γ₁ = (α.append d.lowerPath).append β ∧
        γ₂ = (α.append d.upperPath).append β) ∨
      (ε = -1 ∧ γ₁ = (α.append d.upperPath).append β ∧
        γ₂ = (α.append d.lowerPath).append β)

lemma isDiamondSwap_iff {S : Type*} [PartialOrder S] [Fintype S] (τ : LinearExt S)
    (d : Diamond τ) (ε : ℤ) {I J : LowerSet S} (γ₁ γ₂ : AdmissiblePath I J) :
    IsDiamondSwap τ d ε γ₁ γ₂ ↔
      (ε = 1 ∨ ε = -1) ∧
        ∃ (α : AdmissiblePath I d.base) (β : AdmissiblePath d.top J),
          (ε = 1 ∧ γ₁ = (α.append d.lowerPath).append β ∧
            γ₂ = (α.append d.upperPath).append β) ∨
          (ε = -1 ∧ γ₁ = (α.append d.upperPath).append β ∧
            γ₂ = (α.append d.lowerPath).append β) :=
  Iff.rfl

/-- A finite sequence of elementary diamond swaps transforming an admissible path `γ₁` into
another same-endpoint admissible path `γ₂`. -/
inductive DiamondSwapSeq {S : Type*} [PartialOrder S] [Fintype S] (τ : LinearExt S)
    {I J : LowerSet S} : AdmissiblePath I J → AdmissiblePath I J → Type _
  | nil (γ : AdmissiblePath I J) : DiamondSwapSeq τ γ γ
  | cons {γ₁ γ₂ γ₃ : AdmissiblePath I J} (d : Diamond τ) (ε : ℤ)
      (h : IsDiamondSwap τ d ε γ₁ γ₂) (rest : DiamondSwapSeq τ γ₂ γ₃) :
      DiamondSwapSeq τ γ₁ γ₃

variable {S : Type*} [PartialOrder S] [Fintype S]

namespace IsDiamondSwap

lemma sign_eq_one_or_neg_one {τ : LinearExt S} {d : Diamond τ} {ε : ℤ} {I J : LowerSet S}
    {γ₁ γ₂ : AdmissiblePath I J} (h : IsDiamondSwap τ d ε γ₁ γ₂) : ε = 1 ∨ ε = -1 :=
  h.1

lemma symm {τ : LinearExt S} {d : Diamond τ} {ε : ℤ} {I J : LowerSet S}
    {γ₁ γ₂ : AdmissiblePath I J} (h : IsDiamondSwap τ d ε γ₁ γ₂) :
    IsDiamondSwap τ d (-ε) γ₂ γ₁ := by
  rcases h with ⟨hsign, α, β, hcase | hcase⟩
  · refine ⟨?_, α, β, Or.inr ?_⟩
    · rcases hsign with rfl | rfl <;> simp
    · rcases hcase with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  · refine ⟨?_, α, β, Or.inl ?_⟩
    · rcases hsign with rfl | rfl <;> simp
    · rcases hcase with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩

/-- A single diamond swap changes the path $1$-chain by `ε • d.boundaryChain`. -/
lemma pathChain_sub {τ : LinearExt S} {d : Diamond τ} {ε : ℤ} {I J : LowerSet S}
    {γ₁ γ₂ : AdmissiblePath I J} (h : IsDiamondSwap τ d ε γ₁ γ₂) :
    pathChain γ₂ - pathChain γ₁ = ε • d.boundaryChain := by
  rcases h with ⟨_, α, β, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  · simp only [pathChain_append, Diamond.boundaryChain_def, one_smul]; abel
  · simp only [pathChain_append, Diamond.boundaryChain_def, neg_smul, one_smul]; abel

lemma append_left {τ : LinearExt S} {d : Diamond τ} {ε : ℤ} {I₀ I J : LowerSet S}
    (δ : AdmissiblePath I₀ I) {γ₁ γ₂ : AdmissiblePath I J} (h : IsDiamondSwap τ d ε γ₁ γ₂) :
    IsDiamondSwap τ d ε (δ.append γ₁) (δ.append γ₂) := by
  rcases h with ⟨hsign, α, β, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  · refine ⟨hsign, δ.append α, β, Or.inl ⟨rfl, ?_, ?_⟩⟩ <;> simp [AdmissiblePath.append_assoc]
  · refine ⟨hsign, δ.append α, β, Or.inr ⟨rfl, ?_, ?_⟩⟩ <;> simp [AdmissiblePath.append_assoc]

lemma append_right {τ : LinearExt S} {d : Diamond τ} {ε : ℤ} {I J K : LowerSet S}
    (δ : AdmissiblePath J K) {γ₁ γ₂ : AdmissiblePath I J} (h : IsDiamondSwap τ d ε γ₁ γ₂) :
    IsDiamondSwap τ d ε (γ₁.append δ) (γ₂.append δ) := by
  rcases h with ⟨hsign, α, β, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  · refine ⟨hsign, α, β.append δ, Or.inl ⟨rfl, ?_, ?_⟩⟩ <;> simp [AdmissiblePath.append_assoc]
  · refine ⟨hsign, α, β.append δ, Or.inr ⟨rfl, ?_, ?_⟩⟩ <;> simp [AdmissiblePath.append_assoc]

lemma cons {τ : LinearExt S} {d : Diamond τ} {ε : ℤ} {I J : LowerSet S}
    (a : S) (ha : a ∈ admissibleAdditions I) {γ₁ γ₂ : AdmissiblePath (insertAdmissible I a ha) J}
    (h : IsDiamondSwap τ d ε γ₁ γ₂) :
    IsDiamondSwap τ d ε (AdmissiblePath.cons a ha γ₁) (AdmissiblePath.cons a ha γ₂) := by
  rw [AdmissiblePath.cons_eq_single_append, AdmissiblePath.cons_eq_single_append]
  exact h.append_left (AdmissiblePath.single ⟨I, a, ha⟩)

end IsDiamondSwap

namespace DiamondSwapSeq

/-- Single-step diamond swap sequence. -/
def single {τ : LinearExt S} {I J : LowerSet S} {γ₁ γ₂ : AdmissiblePath I J}
    (d : Diamond τ) (ε : ℤ) (h : IsDiamondSwap τ d ε γ₁ γ₂) : DiamondSwapSeq τ γ₁ γ₂ :=
  cons d ε h (nil γ₂)

/-- Underlying list of signed diamond moves `(d, ε)` along a swap sequence. -/
def swaps {τ : LinearExt S} {I J : LowerSet S} :
    {γ₁ γ₂ : AdmissiblePath I J} → DiamondSwapSeq τ γ₁ γ₂ → List (Diamond τ × ℤ)
  | _, _, nil _ => []
  | _, _, cons d ε _ rest => (d, ε) :: rest.swaps

/-- Number of elementary diamond swaps in a swap sequence. -/
def length {τ : LinearExt S} {I J : LowerSet S} {γ₁ γ₂ : AdmissiblePath I J}
    (s : DiamondSwapSeq τ γ₁ γ₂) : ℕ :=
  s.swaps.length

lemma length_def {τ : LinearExt S} {I J : LowerSet S} {γ₁ γ₂ : AdmissiblePath I J}
    (s : DiamondSwapSeq τ γ₁ γ₂) : s.length = s.swaps.length := rfl

@[simp, grind =]
lemma nil_swaps {τ : LinearExt S} {I J : LowerSet S} (γ : AdmissiblePath I J) :
    (nil γ : DiamondSwapSeq τ γ γ).swaps = [] := rfl

@[simp, grind =]
lemma cons_swaps {τ : LinearExt S} {I J : LowerSet S} {γ₁ γ₂ γ₃ : AdmissiblePath I J}
    (d : Diamond τ) (ε : ℤ) (h : IsDiamondSwap τ d ε γ₁ γ₂)
    (rest : DiamondSwapSeq τ γ₂ γ₃) :
    (cons d ε h rest).swaps = (d, ε) :: rest.swaps := rfl

@[simp, grind =]
lemma single_swaps {τ : LinearExt S} {I J : LowerSet S} {γ₁ γ₂ : AdmissiblePath I J}
    (d : Diamond τ) (ε : ℤ) (h : IsDiamondSwap τ d ε γ₁ γ₂) :
    (single d ε h).swaps = [(d, ε)] := rfl

@[simp, grind =]
lemma nil_length {τ : LinearExt S} {I J : LowerSet S} (γ : AdmissiblePath I J) :
    (nil γ : DiamondSwapSeq τ γ γ).length = 0 := rfl

@[simp, grind =]
lemma cons_length {τ : LinearExt S} {I J : LowerSet S} {γ₁ γ₂ γ₃ : AdmissiblePath I J}
    (d : Diamond τ) (ε : ℤ) (h : IsDiamondSwap τ d ε γ₁ γ₂)
    (rest : DiamondSwapSeq τ γ₂ γ₃) :
    (cons d ε h rest).length = rest.length + 1 := rfl

@[simp, grind =]
lemma single_length {τ : LinearExt S} {I J : LowerSet S} {γ₁ γ₂ : AdmissiblePath I J}
    (d : Diamond τ) (ε : ℤ) (h : IsDiamondSwap τ d ε γ₁ γ₂) :
    (single d ε h).length = 1 := rfl

lemma swaps_mem_sign {τ : LinearExt S} {I J : LowerSet S} {γ₁ γ₂ : AdmissiblePath I J}
    (s : DiamondSwapSeq τ γ₁ γ₂) : ∀ p ∈ s.swaps, p.2 = 1 ∨ p.2 = -1 := by
  induction s with
  | nil _ => intro p hp; cases hp
  | cons d ε h rest ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp_rest
    · exact h.sign_eq_one_or_neg_one
    · exact ih p hp_rest

/-- Concatenation of two diamond-swap sequences. -/
def trans {τ : LinearExt S} {I J : LowerSet S} :
    {γ₁ γ₂ γ₃ : AdmissiblePath I J} →
      DiamondSwapSeq τ γ₁ γ₂ → DiamondSwapSeq τ γ₂ γ₃ → DiamondSwapSeq τ γ₁ γ₃
  | _, _, _, nil _, s₂ => s₂
  | _, _, _, cons d ε h rest, s₂ => cons d ε h (rest.trans s₂)

@[simp, grind =]
lemma trans_swaps {τ : LinearExt S} {I J : LowerSet S} {γ₁ γ₂ γ₃ : AdmissiblePath I J}
    (s₁ : DiamondSwapSeq τ γ₁ γ₂) (s₂ : DiamondSwapSeq τ γ₂ γ₃) :
    (s₁.trans s₂).swaps = s₁.swaps ++ s₂.swaps := by
  induction s₁ with
  | nil _ => rfl
  | cons d ε h rest ih => simp [trans, ih]

@[simp, grind =]
lemma trans_length {τ : LinearExt S} {I J : LowerSet S} {γ₁ γ₂ γ₃ : AdmissiblePath I J}
    (s₁ : DiamondSwapSeq τ γ₁ γ₂) (s₂ : DiamondSwapSeq τ γ₂ γ₃) :
    (s₁.trans s₂).length = s₁.length + s₂.length := by
  simp [length_def]

/-- Reversal of a diamond-swap sequence, negating each orientation sign. -/
def symm {τ : LinearExt S} {I J : LowerSet S} :
    {γ₁ γ₂ : AdmissiblePath I J} → DiamondSwapSeq τ γ₁ γ₂ → DiamondSwapSeq τ γ₂ γ₁
  | _, _, nil γ => nil γ
  | _, _, cons d ε h rest => rest.symm.trans (single d (-ε) h.symm)

@[simp, grind =]
lemma symm_swaps {τ : LinearExt S} {I J : LowerSet S} {γ₁ γ₂ : AdmissiblePath I J}
    (s : DiamondSwapSeq τ γ₁ γ₂) :
    s.symm.swaps = s.swaps.reverse.map (fun p ↦ (p.1, -p.2)) := by
  induction s with
  | nil _ => rfl
  | cons d ε h rest ih => simp [symm, ih, List.reverse_cons]

@[simp, grind =]
lemma symm_length {τ : LinearExt S} {I J : LowerSet S} {γ₁ γ₂ : AdmissiblePath I J}
    (s : DiamondSwapSeq τ γ₁ γ₂) : s.symm.length = s.length := by
  simp [length_def]

/-- Prepending a prefix path `δ` to every path in a diamond-swap sequence. -/
def append_left {τ : LinearExt S} {I₀ I J : LowerSet S} (δ : AdmissiblePath I₀ I) :
    {γ₁ γ₂ : AdmissiblePath I J} →
      DiamondSwapSeq τ γ₁ γ₂ → DiamondSwapSeq τ (δ.append γ₁) (δ.append γ₂)
  | _, _, nil γ => nil (δ.append γ)
  | _, _, cons d ε h rest => cons d ε (h.append_left δ) (rest.append_left δ)

@[simp, grind =]
lemma append_left_swaps {τ : LinearExt S} {I₀ I J : LowerSet S} (δ : AdmissiblePath I₀ I)
    {γ₁ γ₂ : AdmissiblePath I J} (s : DiamondSwapSeq τ γ₁ γ₂) :
    (s.append_left δ).swaps = s.swaps := by
  induction s with
  | nil _ => rfl
  | cons d ε h rest ih => simp [append_left, ih]

@[simp, grind =]
lemma append_left_length {τ : LinearExt S} {I₀ I J : LowerSet S} (δ : AdmissiblePath I₀ I)
    {γ₁ γ₂ : AdmissiblePath I J} (s : DiamondSwapSeq τ γ₁ γ₂) :
    (s.append_left δ).length = s.length := by
  simp [length_def]

/-- Appending a suffix path `δ` to every path in a diamond-swap sequence. -/
def append_right {τ : LinearExt S} {I J K : LowerSet S} (δ : AdmissiblePath J K) :
    {γ₁ γ₂ : AdmissiblePath I J} →
      DiamondSwapSeq τ γ₁ γ₂ → DiamondSwapSeq τ (γ₁.append δ) (γ₂.append δ)
  | _, _, nil γ => nil (γ.append δ)
  | _, _, cons d ε h rest => cons d ε (h.append_right δ) (rest.append_right δ)

@[simp, grind =]
lemma append_right_swaps {τ : LinearExt S} {I J K : LowerSet S} (δ : AdmissiblePath J K)
    {γ₁ γ₂ : AdmissiblePath I J} (s : DiamondSwapSeq τ γ₁ γ₂) :
    (s.append_right δ).swaps = s.swaps := by
  induction s with
  | nil _ => rfl
  | cons d ε h rest ih => simp [append_right, ih]

@[simp, grind =]
lemma append_right_length {τ : LinearExt S} {I J K : LowerSet S} (δ : AdmissiblePath J K)
    {γ₁ γ₂ : AdmissiblePath I J} (s : DiamondSwapSeq τ γ₁ γ₂) :
    (s.append_right δ).length = s.length := by
  simp [length_def]

/-- Prepending a single admissible step `a` to every path in a diamond-swap sequence. -/
def cons_left {τ : LinearExt S} {I J : LowerSet S} (a : S)
    (ha : a ∈ admissibleAdditions I) :
    {γ₁ γ₂ : AdmissiblePath (insertAdmissible I a ha) J} →
      DiamondSwapSeq τ γ₁ γ₂ →
      DiamondSwapSeq τ (AdmissiblePath.cons a ha γ₁) (AdmissiblePath.cons a ha γ₂)
  | _, _, nil γ => nil (AdmissiblePath.cons a ha γ)
  | _, _, cons d ε h rest => cons d ε (h.cons a ha) (rest.cons_left a ha)

@[simp, grind =]
lemma cons_left_swaps {τ : LinearExt S} {I J : LowerSet S} (a : S)
    (ha : a ∈ admissibleAdditions I) {γ₁ γ₂ : AdmissiblePath (insertAdmissible I a ha) J}
    (s : DiamondSwapSeq τ γ₁ γ₂) :
    (s.cons_left a ha).swaps = s.swaps := by
  induction s with
  | nil _ => rfl
  | cons d ε h rest ih => simp [cons_left, ih]

@[simp, grind =]
lemma cons_left_length {τ : LinearExt S} {I J : LowerSet S} (a : S)
    (ha : a ∈ admissibleAdditions I) {γ₁ γ₂ : AdmissiblePath (insertAdmissible I a ha) J}
    (s : DiamondSwapSeq τ γ₁ γ₂) :
    (s.cons_left a ha).length = s.length := by
  simp [length_def]

/-- Telescoping formal $1$-chain identity along a diamond-swap sequence from `γ₁` to `γ₂`. -/
theorem pathChain_sub {τ : LinearExt S} {I J : LowerSet S} {γ₁ γ₂ : AdmissiblePath I J}
    (s : DiamondSwapSeq τ γ₁ γ₂) :
    pathChain γ₂ - pathChain γ₁ = (s.swaps.map fun p ↦ p.2 • p.1.boundaryChain).sum := by
  induction s with
  | nil _ => simp
  | cons d ε h rest ih =>
    simp only [cons_swaps, List.map_cons, List.sum_cons]
    have heq := h.pathChain_sub
    rw [← ih, ← heq]
    abel

/-- Reversed formal $1$-chain identity `pathChain γ₁ - pathChain γ₂ = -(∑ ε_m ∂ d_m)`. -/
theorem pathChain_sub_rev {τ : LinearExt S} {I J : LowerSet S} {γ₁ γ₂ : AdmissiblePath I J}
    (s : DiamondSwapSeq τ γ₁ γ₂) :
    pathChain γ₁ - pathChain γ₂ = -(s.swaps.map fun p ↦ p.2 • p.1.boundaryChain).sum := by
  rw [← neg_sub (pathChain γ₂) (pathChain γ₁), s.pathChain_sub]

end DiamondSwapSeq

end DiamondSwaps

/-! ### Adjacent Swaps on Lists and Admissible Paths -/

section AdjacentSwaps

/-- Swaps the adjacent elements at indices `k` and `k + 1` of a list `l` when `k + 1 < l.length`,
and returns `l` unchanged otherwise. -/
def listSwapAdj {α : Type*} : List α → ℕ → List α
  | a :: b :: xs, 0 => b :: a :: xs
  | a :: xs, k + 1 => a :: listSwapAdj xs k
  | xs, _ => xs

lemma listSwapAdj_length {α : Type*} (l : List α) (k : ℕ) :
    (listSwapAdj l k).length = l.length := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons _ xs => cases xs <;> rfl
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons _ xs => simp [listSwapAdj, ih xs]

lemma listSwapAdj_perm {α : Type*} (l : List α) (k : ℕ) : (listSwapAdj l k).Perm l := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => exact List.Perm.refl []
    | cons a xs =>
      cases xs with
      | nil => exact List.Perm.refl [a]
      | cons b ys => exact List.Perm.swap a b ys
  | succ k ih =>
    cases l with
    | nil => exact List.Perm.refl []
    | cons a xs =>
      simp only [listSwapAdj]
      exact (ih xs).cons a

@[simp, grind =]
lemma mem_listSwapAdj_iff {α : Type*} (l : List α) (k : ℕ) (x : α) :
    x ∈ listSwapAdj l k ↔ x ∈ l :=
  (listSwapAdj_perm l k).mem_iff

lemma list_eq_take_append_cons_cons_drop {α : Type*} :
    ∀ {l : List α} {k : ℕ} (hk : k + 1 < l.length),
      l = l.take k ++ l[k]'(Nat.lt_of_succ_lt hk) :: l[k + 1]'hk :: l.drop (k + 2)
  | [], _, hk => by simp at hk
  | [_], _, hk => by simp at hk
  | _ :: _ :: _, 0, _ => rfl
  | a :: xs, k + 1, hk => by
    have hk' : k + 1 < xs.length := Nat.lt_of_succ_lt_succ hk
    simp only [List.take_succ_cons, List.drop_succ_cons, List.getElem_cons_succ, List.cons_append]
    congr 1
    exact list_eq_take_append_cons_cons_drop hk'

lemma listSwapAdj_eq_take_append_cons_cons_drop {α : Type*} :
    ∀ {l : List α} {k : ℕ} (hk : k + 1 < l.length),
      listSwapAdj l k = l.take k ++ l[k + 1]'hk :: l[k]'(Nat.lt_of_succ_lt hk) :: l.drop (k + 2)
  | [], _, hk => by simp at hk
  | [_], _, hk => by simp at hk
  | _ :: _ :: _, 0, _ => rfl
  | a :: xs, k + 1, hk => by
    have hk' : k + 1 < xs.length := Nat.lt_of_succ_lt_succ hk
    simp only [listSwapAdj, List.take_succ_cons, List.drop_succ_cons,
      List.getElem_cons_succ, List.cons_append]
    congr 1
    exact listSwapAdj_eq_take_append_cons_cons_drop hk'

lemma listSwapAdj_eq_of_append {α : Type*} (pref : List α) (a b : α) (suff : List α) :
    listSwapAdj (pref ++ a :: b :: suff) pref.length = pref ++ b :: a :: suff := by
  induction pref with
  | nil => rfl
  | cons x xs ih => simp [listSwapAdj, ih]

lemma listSwapAdj_getElem_self {α : Type*} :
    ∀ {l : List α} {k : ℕ} (hk : k + 1 < l.length),
      (listSwapAdj l k)[k]'(by rw [listSwapAdj_length]; omega) = l[k + 1]
  | [], _, hk => by simp at hk
  | [_], _, hk => by simp at hk
  | _ :: _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, hk => by
    simpa [listSwapAdj] using listSwapAdj_getElem_self (l := xs) (Nat.lt_of_succ_lt_succ hk)

lemma listSwapAdj_getElem_succ {α : Type*} :
    ∀ {l : List α} {k : ℕ} (hk : k + 1 < l.length),
      (listSwapAdj l k)[k + 1]'(by rw [listSwapAdj_length]; exact hk) = l[k]
  | [], _, hk => by simp at hk
  | [_], _, hk => by simp at hk
  | _ :: _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, hk => by
    simpa [listSwapAdj] using listSwapAdj_getElem_succ (l := xs) (Nat.lt_of_succ_lt_succ hk)

lemma listSwapAdj_getElem_of_ne {α : Type*} :
    ∀ {l : List α} {k j : ℕ} (hj : j < l.length),
      j ≠ k → j ≠ k + 1 →
      (listSwapAdj l k)[j]'(by rw [listSwapAdj_length]; exact hj) = l[j]
  | [], _, _, hj, _, _ => by simp at hj
  | [_], k, j, hj, _, _ => by
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0; cases k <;> rfl
  | _ :: _ :: _, 0, 0, _, h0, _ => (h0 rfl).elim
  | _ :: _ :: _, 0, 1, _, _, h1 => (h1 rfl).elim
  | _ :: _ :: _, 0, _ + 2, _, _, _ => rfl
  | a :: xs, k + 1, 0, _, _, _ => by simp [listSwapAdj]
  | _ :: xs, k + 1, j + 1, hj, hjk, hjk1 => by
    have h1 : j ≠ k := fun h ↦ hjk (congr_arg Nat.succ h)
    have h2 : j ≠ k + 1 := fun h ↦ hjk1 (congr_arg Nat.succ h)
    simpa [listSwapAdj] using listSwapAdj_getElem_of_ne (Nat.lt_of_succ_lt_succ hj) h1 h2

section PosetSwap

variable {S : Type*} [PartialOrder S]

lemma walkIdeal_listSwapAdj (I : LowerSet S) (as : List S) (k : ℕ) :
    walkIdeal I (listSwapAdj as k) = walkIdeal I as := by
  induction k generalizing I as with
  | zero =>
    cases as with
    | nil => rfl
    | cons a xs =>
      cases xs with
      | nil => rfl
      | cons b ys =>
        simp only [listSwapAdj, walkIdeal_cons]
        have hstep : stepIdeal (stepIdeal I b) a = stepIdeal (stepIdeal I a) b := by
          simp only [stepIdeal_def, sup_right_comm]
        rw [hstep]
  | succ k ih =>
    cases as with
    | nil => rfl
    | cons a xs =>
      simp only [listSwapAdj, walkIdeal_cons]
      exact ih (stepIdeal I a) xs

private lemma mem_admissibleAdditions_of_step {I : LowerSet S} {u v : S}
    (hu : u ∈ admissibleAdditions I) (hv_in : v ∈ admissibleAdditions (stepIdeal I u))
    (huv_nle : ¬ u ≤ v) :
    v ∈ admissibleAdditions I := by
  rw [stepIdeal_eq_insertAdmissible I u hu, mem_admissibleAdditions_iff] at hv_in
  refine ⟨fun hvI ↦ hv_in.1 ((mem_insertAdmissible_iff I u hu v).mpr (Or.inr hvI)), fun w hwv ↦ ?_⟩
  rcases (mem_insertAdmissible_iff I u hu w).mp (hv_in.2 w hwv) with rfl | hwI
  · exact (huv_nle hwv.le).elim
  · exact hwI

lemma isAdmissibleFrom_listSwapAdj :
    ∀ {k : ℕ} {I : LowerSet S} {as : List S},
      IsAdmissibleFrom I as →
      (hk : k + 1 < as.length) →
      ¬ as[k] ≤ as[k + 1] →
      IsAdmissibleFrom I (listSwapAdj as k)
  | 0, I, u :: v :: xs, hadm, _, hcomp => by
    rcases hadm with ⟨hu, hv_in, hxs⟩
    have hv : v ∈ admissibleAdditions I := mem_admissibleAdditions_of_step hu hv_in hcomp
    have hne : v ≠ u := fun h ↦ hcomp (h ▸ le_rfl)
    have hu_in : u ∈ admissibleAdditions (stepIdeal I v) := by
      rw [stepIdeal_eq_insertAdmissible I v hv]
      exact mem_admissibleAdditions_insertAdmissible hv hu hne
    have hstep : stepIdeal (stepIdeal I v) u = stepIdeal (stepIdeal I u) v := by
      simp only [stepIdeal_def, sup_right_comm]
    refine ⟨hv, hu_in, ?_⟩
    rw [hstep]
    exact hxs
  | 0, _, [], _, hk, _ => by simp at hk
  | 0, _, [_], _, hk, _ => by simp at hk
  | _ + 1, _, [], _, hk, _ => by simp at hk
  | k + 1, I, a :: xs, hadm, hk, hcomp => by
    rcases hadm with ⟨ha, hxs⟩
    simp only [listSwapAdj, isAdmissibleFrom_cons]
    exact ⟨ha, isAdmissibleFrom_listSwapAdj hxs (Nat.lt_of_succ_lt_succ hk) hcomp⟩

/-- Admissible path obtained by swapping two incomparable adjacent actions at indices `k` and
`k + 1` in `γ.actions`. -/
def AdmissiblePath.adjacentSwap {I J : LowerSet S} (γ : AdmissiblePath I J) (k : ℕ)
    (hk : k + 1 < γ.actions.length) (hcomp : ¬ γ.actions[k] ≤ γ.actions[k + 1]) :
    AdmissiblePath I J where
  actions := listSwapAdj γ.actions k
  admissible := isAdmissibleFrom_listSwapAdj γ.admissible hk hcomp
  end_eq := (walkIdeal_listSwapAdj I γ.actions k).trans γ.end_eq

/-- Definitional unfolding of `AdmissiblePath.adjacentSwap`. -/
lemma AdmissiblePath.adjacentSwap_def {I J : LowerSet S} (γ : AdmissiblePath I J) (k : ℕ)
    (hk : k + 1 < γ.actions.length) (hcomp : ¬ γ.actions[k] ≤ γ.actions[k + 1]) :
    γ.adjacentSwap k hk hcomp =
      ⟨listSwapAdj γ.actions k,
        isAdmissibleFrom_listSwapAdj γ.admissible hk hcomp,
        (walkIdeal_listSwapAdj I γ.actions k).trans γ.end_eq⟩ := rfl

@[simp, grind =]
lemma AdmissiblePath.adjacentSwap_actions {I J : LowerSet S} (γ : AdmissiblePath I J) (k : ℕ)
    (hk : k + 1 < γ.actions.length) (hcomp : ¬ γ.actions[k] ≤ γ.actions[k + 1]) :
    (γ.adjacentSwap k hk hcomp).actions = listSwapAdj γ.actions k := rfl

@[simp, grind =]
lemma AdmissiblePath.adjacentSwap_length {I J : LowerSet S} (γ : AdmissiblePath I J) (k : ℕ)
    (hk : k + 1 < γ.actions.length) (hcomp : ¬ γ.actions[k] ≤ γ.actions[k + 1]) :
    (γ.adjacentSwap k hk hcomp).length = γ.length := by
  simp [AdmissiblePath.length_def, listSwapAdj_length]

end PosetSwap

/-- Adjacent swaps of incomparable elements in an admissible path are elementary diamond swaps. -/
theorem adjacentSwap_isDiamondSwap {S : Type*} [PartialOrder S] [Fintype S]
    (τ : LinearExt S) {I J : LowerSet S} (γ : AdmissiblePath I J) (k : ℕ)
    (hk : k + 1 < γ.actions.length) (hcomp : ¬ γ.actions[k] ≤ γ.actions[k + 1]) :
    ∃ (d : Diamond τ) (ε : ℤ),
      ((ε = 1 ∧ τ.lt γ.actions[k] γ.actions[k + 1]) ∨
       (ε = -1 ∧ τ.lt γ.actions[k + 1] γ.actions[k])) ∧
      IsDiamondSwap τ d ε γ (γ.adjacentSwap k hk hcomp) := by
  let pref : List S := γ.actions.take k
  let u : S := γ.actions[k]
  let v : S := γ.actions[k + 1]
  let suff : List S := γ.actions.drop (k + 2)
  have hact : γ.actions = pref ++ u :: v :: suff := list_eq_take_append_cons_cons_drop hk
  have hadm := γ.admissible
  rw [hact, isAdmissibleFrom_append] at hadm
  rcases hadm with ⟨hpref, hrest⟩
  rw [isAdmissibleFrom_cons, isAdmissibleFrom_cons] at hrest
  rcases hrest with ⟨hu_mem, hv_in, hsuff⟩
  have hend := γ.end_eq
  rw [hact, walkIdeal_append, walkIdeal_cons, walkIdeal_cons] at hend
  let K : LowerSet S := walkIdeal I pref
  have hv_mem : v ∈ admissibleAdditions K := mem_admissibleAdditions_of_step hu_mem hv_in hcomp
  have huv_ne : u ≠ v := fun heq ↦ hcomp (by change u ≤ v; rw [heq])
  let α : AdmissiblePath I K := ⟨pref, hpref, rfl⟩
  have hswap_act :
      (γ.adjacentSwap k hk hcomp).actions = pref ++ v :: u :: suff :=
    listSwapAdj_eq_take_append_cons_cons_drop hk
  rcases lt_trichotomy (τ.toEquiv.symm u) (τ.toEquiv.symm v) with hlt | heq | hgt
  · have hτ : τ.lt u v := hlt
    let d : Diamond τ := ⟨K, u, v, hu_mem, hv_mem, hτ⟩
    have hd_top : stepIdeal (stepIdeal K u) v = d.top := by
      rw [Diamond.top_def]
      simpa only [stepIdeal_eq_insertAdmissible K u hu_mem] using
        stepIdeal_eq_insertAdmissible (insertAdmissible K u hu_mem) v d.snd_mem_insert
    let β : AdmissiblePath d.top J := ⟨suff, hd_top ▸ hsuff, hd_top ▸ hend⟩
    refine ⟨d, 1, Or.inl ⟨rfl, hτ⟩, Or.inl rfl, α, β, Or.inl ⟨rfl, ?_, ?_⟩⟩
    · ext1; simpa [α, β, List.append_assoc] using hact
    · ext1; simpa [α, β, List.append_assoc] using hswap_act
  · exact (huv_ne (τ.toEquiv.symm.injective heq)).elim
  · have hτ : τ.lt v u := hgt
    let d : Diamond τ := ⟨K, v, u, hv_mem, hu_mem, hτ⟩
    have hd_top : stepIdeal (stepIdeal K u) v = d.top := by
      rw [← d.top_eq_swap]
      simpa only [stepIdeal_eq_insertAdmissible K u hu_mem] using
        stepIdeal_eq_insertAdmissible (insertAdmissible K u hu_mem) v d.fst_mem_insert
    let β : AdmissiblePath d.top J := ⟨suff, hd_top ▸ hsuff, hd_top ▸ hend⟩
    refine ⟨d, -1, Or.inr ⟨rfl, hτ⟩, Or.inr rfl, α, β, Or.inr ⟨rfl, ?_, ?_⟩⟩
    · ext1; simpa [α, β, List.append_assoc] using hact
    · ext1; simpa [α, β, List.append_assoc] using hswap_act

end AdjacentSwaps

/-! ### Adjacent-Swap Connectivity and Diamond Representation -/

section Representation

section PathConnectivity

variable {S : Type*} [PartialOrder S] [Fintype S]

/-- Inductive helper moving the element at index `k` rightward via adjacent swaps to the final
position of an admissible path. -/
noncomputable def bubbleToEnd (τ : LinearExt S) {I J : LowerSet S} :
    ∀ (d : ℕ) (γ : AdmissiblePath I J) (k : ℕ) (hk : k < γ.actions.length),
      γ.actions.length - 1 - k = d →
      (∀ x ∈ γ.actions, x ≠ γ.actions[k] → ¬ γ.actions[k] ≤ x) →
      Σ γ' : AdmissiblePath I J,
        { s : DiamondSwapSeq τ γ γ' //
          s.length ≤ d ∧
          γ'.actions.length = γ.actions.length ∧
          ∀ hlast : 0 < γ'.actions.length,
            γ'.actions[γ'.actions.length - 1] = γ.actions[k] }
  | 0, γ, k, hk, hd, _ =>
    ⟨γ, DiamondSwapSeq.nil γ, Nat.zero_le 0, rfl, fun _ ↦ by
      have hk_last : γ.actions.length - 1 = k := by omega
      congr 1⟩
  | d + 1, γ, k, hk, hd, hmax => by
    have hk1 : k + 1 < γ.actions.length := by omega
    have hne : γ.actions[k + 1] ≠ γ.actions[k] :=
      (List.Nodup.getElem_inj_iff γ.actions_nodup).ne.mpr (by omega)
    have hcomp : ¬ γ.actions[k] ≤ γ.actions[k + 1] := hmax _ (List.getElem_mem hk1) hne
    let γ₁ : AdmissiblePath I J := γ.adjacentSwap k hk1 hcomp
    have hswap_ex := adjacentSwap_isDiamondSwap τ γ k hk1 hcomp
    let diag : Diamond τ := Classical.choose hswap_ex
    have hswap_spec := Classical.choose_spec hswap_ex
    let ε : ℤ := Classical.choose hswap_spec
    have hswap : IsDiamondSwap τ diag ε γ γ₁ := (Classical.choose_spec hswap_spec).2
    have hlen₁ : γ₁.actions.length = γ.actions.length := listSwapAdj_length γ.actions k
    have hk₁ : k + 1 < γ₁.actions.length := by omega
    have hget₁ : γ₁.actions[k + 1] = γ.actions[k] := listSwapAdj_getElem_succ hk1
    have hmax₁ : ∀ x ∈ γ₁.actions, x ≠ γ₁.actions[k + 1] → ¬ γ₁.actions[k + 1] ≤ x := by
      intro x hx hxne
      have hx' : x ∈ γ.actions := (mem_listSwapAdj_iff γ.actions k x).mp hx
      rw [hget₁] at hxne ⊢
      exact hmax x hx' hxne
    obtain ⟨γ', s', hs'_len, hlen', hlast'⟩ :=
      bubbleToEnd τ d γ₁ (k + 1) hk₁ (by omega) hmax₁
    refine ⟨γ', DiamondSwapSeq.cons diag ε hswap s', ?_, hlen'.trans hlen₁, fun hpos ↦ ?_⟩
    · simp only [DiamondSwapSeq.cons_length]; omega
    · have hpos' : 0 < γ'.actions.length := hpos
      rw [hlast' hpos', hget₁]

lemma take_append_singleton_of_getElem {α : Type*} {l : List α} {n : ℕ}
    (hlen : l.length = n + 1) :
    l = l.take n ++ [l[n]'(by omega)] := by
  have hdrop : l.drop n = [l[n]'(by omega)] := by
    have hdl : (l.drop n).length = 1 := by simp [hlen]
    rcases List.length_eq_one_iff.mp hdl with ⟨a, ha⟩
    have h0 : (l.drop n)[0]'(by omega) = l[n]'(by omega) := List.getElem_drop
    have ha_eq : a = (l.drop n)[0]'(by omega) := by simp [ha]
    rw [ha, ha_eq, h0]
  rw [← hdrop, List.take_append_drop]

lemma mem_take_iff_mem_and_ne {α : Type*} {l : List α} {n : ℕ}
    (hnd : l.Nodup) (hlen : l.length = n + 1) (x : α) :
    x ∈ l.take n ↔ x ∈ l ∧ x ≠ l[n]'(by omega) := by
  have hsplit : l = l.take n ++ [l[n]'(by omega)] := take_append_singleton_of_getElem hlen
  have hnd' : (l.take n ++ [l[n]'(by omega)]).Nodup := hsplit ▸ hnd
  have hdisj := (List.nodup_append.mp hnd').2.2
  refine ⟨fun hx ↦ ?_, fun ⟨hx, hne⟩ ↦ ?_⟩
  · refine ⟨hsplit ▸ List.mem_append_left _ hx, fun heq ↦ ?_⟩
    exact hdisj x hx _ (List.mem_singleton_self _) heq
  · rw [hsplit] at hx
    rcases List.mem_append.mp hx with hx_take | hx_last
    · exact hx_take
    · exact (hne (List.mem_singleton.mp hx_last)).elim

/-- Empty swap sequence witnessing equality of two admissible paths. -/
def seqOfEq {τ : LinearExt S} {I J : LowerSet S} {γ₁ γ₂ : AdmissiblePath I J}
    (h : γ₁ = γ₂) : DiamondSwapSeq τ γ₁ γ₂ := by
  subst h; exact DiamondSwapSeq.nil _

lemma seqOfEq_length {τ : LinearExt S} {I J : LowerSet S} {γ₁ γ₂ : AdmissiblePath I J}
    (h : γ₁ = γ₂) : (seqOfEq (τ := τ) h).length = 0 := by
  subst h; rfl

/-- Transport a swap sequence after right-concatenation along path equalities. -/
def seqAppendRightEq {τ : LinearExt S} {I K J : LowerSet S}
    {γ₁ γ₂ : AdmissiblePath I J} {p₁ p₂ : AdmissiblePath I K} {δ : AdmissiblePath K J}
    (h₁ : γ₁ = p₁.append δ) (h₂ : γ₂ = p₂.append δ) (s : DiamondSwapSeq τ p₁ p₂) :
    DiamondSwapSeq τ γ₁ γ₂ := by
  subst h₁ h₂; exact s.append_right δ

lemma seqAppendRightEq_length {τ : LinearExt S} {I K J : LowerSet S}
    {γ₁ γ₂ : AdmissiblePath I J} {p₁ p₂ : AdmissiblePath I K} {δ : AdmissiblePath K J}
    (h₁ : γ₁ = p₁.append δ) (h₂ : γ₂ = p₂.append δ) (s : DiamondSwapSeq τ p₁ p₂) :
    (seqAppendRightEq h₁ h₂ s).length = s.length := by
  subst h₁ h₂; exact s.append_right_length δ

/-- Length-indexed recursion constructing a diamond-swap sequence between `γ` and `γ'` with at
most `Nat.choose L 2` swaps. -/
noncomputable def diamondSwapSeqOfPathsAux (τ : LinearExt S) :
    ∀ (L : ℕ) {I J : LowerSet S} (γ γ' : AdmissiblePath I J),
      γ.actions.length = L →
      { s : DiamondSwapSeq τ γ γ' // s.length ≤ Nat.choose L 2 }
  | 0, I, J, γ, γ', hlen => by
    have hlen' : γ'.actions.length = 0 := by
      rw [← AdmissiblePath.length_def, γ'.length_eq_natCard, ← γ.length_eq_natCard,
        AdmissiblePath.length_def, hlen]
    have heq : γ = γ' := by
      ext1; rw [List.length_eq_zero_iff.mp hlen, List.length_eq_zero_iff.mp hlen']
    exact ⟨seqOfEq heq, by rw [seqOfEq_length]; exact Nat.zero_le _⟩
  | n + 1, I, J, γ, γ', hlen => by
    have hlen' : γ'.actions.length = n + 1 := by
      rw [← AdmissiblePath.length_def, γ'.length_eq_natCard, ← γ.length_eq_natCard,
        AdmissiblePath.length_def, hlen]
    let b : S := γ'.actions[n]'(by omega)
    have hb_mem : b ∈ γ.actions := by
      rw [γ.mem_actions_iff]
      exact (γ'.mem_actions_iff b).mp (List.getElem_mem (by omega))
    have hk_ex := List.mem_iff_getElem.mp hb_mem
    let k : ℕ := Classical.choose hk_ex
    have hk : k < γ.actions.length := Classical.choose (Classical.choose_spec hk_ex)
    have hbk : γ.actions[k] = b := Classical.choose_spec (Classical.choose_spec hk_ex)
    have hmax : ∀ x ∈ γ.actions, x ≠ γ.actions[k] → ¬ γ.actions[k] ≤ x := by
      intro x hx hxne
      rw [hbk] at hxne ⊢
      have hx' : x ∈ γ'.actions := by
        rw [γ'.mem_actions_iff]; exact (γ.mem_actions_iff x).mp hx
      obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hx'
      have hj_ne : j ≠ n := fun h ↦ by subst h; exact hxne hjx.symm
      have hjn : j < n := by omega
      simpa [b, hjx] using not_le_getElem_of_isAdmissibleFrom γ'.admissible (by omega) hjn
    obtain ⟨γ₁, s₁, hs₁_len, hlen₁, hlast₁⟩ :=
      bubbleToEnd τ (n - k) γ k hk (by omega) hmax
    have hlen₁' : γ₁.actions.length = n + 1 := hlen₁.trans hlen
    have hlast₁_eq : γ₁.actions[n]'(by omega) = b := by
      simpa [hlen₁', hbk] using hlast₁ (by omega)
    let as₁ : List S := γ₁.actions.take n
    let as' : List S := γ'.actions.take n
    have hsplit₁ : γ₁.actions = as₁ ++ [b] := by
      simpa [as₁, hlast₁_eq] using take_append_singleton_of_getElem hlen₁'
    have hsplit' : γ'.actions = as' ++ [b] := by
      simpa [as', b] using take_append_singleton_of_getElem hlen'
    have hadm₁ : IsAdmissibleFrom I as₁ ∧ IsAdmissibleFrom (walkIdeal I as₁) [b] := by
      have h := γ₁.admissible; rwa [hsplit₁, isAdmissibleFrom_append] at h
    have hadm' : IsAdmissibleFrom I as' ∧ IsAdmissibleFrom (walkIdeal I as') [b] := by
      have h := γ'.admissible; rwa [hsplit', isAdmissibleFrom_append] at h
    have hend' : walkIdeal (walkIdeal I as') [b] = J := by
      have h := γ'.end_eq; rwa [hsplit', walkIdeal_append] at h
    let K : LowerSet S := walkIdeal I as'
    have hwalk_eq : walkIdeal I as₁ = K := by
      ext x
      simp only [SetLike.mem_coe]
      rw [mem_walkIdeal_iff_of_isAdmissibleFrom hadm₁.1,
        mem_walkIdeal_iff_of_isAdmissibleFrom hadm'.1,
        mem_take_iff_mem_and_ne γ₁.actions_nodup hlen₁',
        mem_take_iff_mem_and_ne γ'.actions_nodup hlen',
        γ₁.mem_actions_iff, γ'.mem_actions_iff]
      simp [hlast₁_eq, b]
    let γ₁_pref : AdmissiblePath I K := ⟨as₁, hadm₁.1, hwalk_eq⟩
    let γ'_pref : AdmissiblePath I K := ⟨as', hadm'.1, rfl⟩
    let lastStep : AdmissiblePath K J := ⟨[b], hadm'.2, hend'⟩
    have hγ₁_eq : γ₁ = γ₁_pref.append lastStep := by
      ext1; simpa [γ₁_pref, lastStep] using hsplit₁
    have hγ'_eq : γ' = γ'_pref.append lastStep := by
      ext1; simpa [γ'_pref, lastStep] using hsplit'
    have has₁_len : γ₁_pref.actions.length = n := by simp [γ₁_pref, as₁, hlen₁']
    obtain ⟨s₂, hs₂_len⟩ := diamondSwapSeqOfPathsAux τ n γ₁_pref γ'_pref has₁_len
    refine ⟨s₁.trans (seqAppendRightEq hγ₁_eq hγ'_eq s₂), ?_⟩
    rw [DiamondSwapSeq.trans_length, seqAppendRightEq_length]
    have hchoose : Nat.choose (n + 1) 2 = Nat.choose n 2 + n := by
      cases n with
      | zero => rfl
      | succ m => rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    omega

/-- Constructive diamond-swap sequence between any two same-endpoint admissible paths `γ, γ'`,
satisfying the $\binom{|\gamma|}{2}$ swap bound. -/
noncomputable def diamondSwapSeqOfPaths (τ : LinearExt S) {I J : LowerSet S}
    (γ γ' : AdmissiblePath I J) : DiamondSwapSeq τ γ γ' :=
  (diamondSwapSeqOfPathsAux τ γ.actions.length γ γ' rfl).1

/-- Upper bound `s.length ≤ Nat.choose γ.length 2` on the number of swaps produced by
`diamondSwapSeqOfPaths`. -/
theorem diamondSwapSeqOfPaths_length_le (τ : LinearExt S) {I J : LowerSet S}
    (γ γ' : AdmissiblePath I J) :
    (diamondSwapSeqOfPaths τ γ γ').length ≤ Nat.choose γ.length 2 :=
  (diamondSwapSeqOfPathsAux τ γ.actions.length γ γ' rfl).2

/-- Adjacent-swap connectivity on `AdmissiblePath I J`: any two admissible paths between the same
ideals `I` and `J` are connected by a finite diamond-swap sequence of length at most
$\binom{|\gamma|}{2}$. -/
theorem adj_swap_connectivity (τ : LinearExt S) {I J : LowerSet S}
    (γ γ' : AdmissiblePath I J) :
    ∃ s : DiamondSwapSeq τ γ γ', s.length ≤ Nat.choose γ.length 2 :=
  ⟨diamondSwapSeqOfPaths τ γ γ', diamondSwapSeqOfPaths_length_le τ γ γ'⟩

/-- Diamond representation theorem (existence of a diamond-swap sequence between any two
same-endpoint paths). -/
theorem diamond_representation_swapSeq (τ : LinearExt S) {I J : LowerSet S}
    (γ γ' : AdmissiblePath I J) : Nonempty (DiamondSwapSeq τ γ γ') :=
  ⟨diamondSwapSeqOfPaths τ γ γ'⟩

/-- Diamond representation theorem in formal $1$-chain form:
$\gamma - \gamma' = \sum_{m=1}^M \varepsilon_m \partial d_m$ with $\varepsilon_m \in \{\pm 1\}$. -/
theorem diamond_representation_chain (τ : LinearExt S) {I J : LowerSet S}
    (γ γ' : AdmissiblePath I J) :
    ∃ swaps : List (Diamond τ × ℤ),
      (∀ p ∈ swaps, p.2 = 1 ∨ p.2 = -1) ∧
      pathChain γ - pathChain γ' = (swaps.map fun p ↦ p.2 • p.1.boundaryChain).sum := by
  let s : DiamondSwapSeq τ γ' γ := diamondSwapSeqOfPaths τ γ' γ
  exact ⟨s.swaps, s.swaps_mem_sign, s.pathChain_sub⟩

/-- Combined diamond representation theorem: any two admissible paths with the same endpoints
differ by a finite sequence of diamond swaps and their difference as formal $1$-chains is a
signed sum of diamond boundary chains. -/
theorem diamond_representation (τ : LinearExt S) {I J : LowerSet S}
    (γ γ' : AdmissiblePath I J) :
    Nonempty (DiamondSwapSeq τ γ γ') ∧
      ∃ swaps : List (Diamond τ × ℤ),
        (∀ p ∈ swaps, p.2 = 1 ∨ p.2 = -1) ∧
        pathChain γ - pathChain γ' = (swaps.map fun p ↦ p.2 • p.1.boundaryChain).sum :=
  ⟨diamond_representation_swapSeq τ γ γ', diamond_representation_chain τ γ γ'⟩

end PathConnectivity

section LinearExtensionConnectivity

/-- Adjacent swap relation on linear extensions `e₁, e₂ : Fin n ≃ P`: `e₂` is obtained from `e₁`
by exchanging two consecutive incomparable elements at positions `k` and `k + 1`. -/
def IsLinearExtAdjSwap {P : Type*} [PartialOrder P] {n : ℕ}
    (e₁ e₂ : {e : Fin n ≃ P // e.IsLinearExtension}) : Prop :=
  ∃ (k : ℕ) (hk : k + 1 < n),
    ¬ e₁.1 ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ e₁.1 ⟨k + 1, hk⟩ ∧
    e₂.1 = (Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩).trans e₁.1

lemma isLinearExtAdjSwap_iff {P : Type*} [PartialOrder P] {n : ℕ}
    (e₁ e₂ : {e : Fin n ≃ P // e.IsLinearExtension}) :
    IsLinearExtAdjSwap e₁ e₂ ↔
      ∃ (k : ℕ) (hk : k + 1 < n),
        ¬ e₁.1 ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ e₁.1 ⟨k + 1, hk⟩ ∧
        e₂.1 = (Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩).trans e₁.1 :=
  Iff.rfl

private def equivToBotTopPath {P : Type*} [PartialOrder P] {n : ℕ}
    (e : {e : Fin n ≃ P // e.IsLinearExtension}) :
    AdmissiblePath (⊥ : LowerSet P) ⊤ :=
  let e' : Fin n ≃ {x : P // x ∈ (⊤ : LowerSet P) ∧ x ∉ (⊥ : LowerSet P)} :=
    e.1.trans
      { toFun := fun x ↦ ⟨x, trivial, LowerSet.notMem_bot⟩
        invFun := fun x ↦ x.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have he' : e'.IsLinearExtension := fun _ _ h ↦ e.2 h
  have h := isAdmissibleFrom_and_walkIdeal_of_linearExt (bot_le : (⊥ : LowerSet P) ≤ ⊤) e' he'
  ⟨(List.finRange n).map fun i ↦ (e' i).1, h.1, h.2⟩

private lemma equivToBotTopPath_actions {P : Type*} [PartialOrder P] {n : ℕ}
    (e : {e : Fin n ≃ P // e.IsLinearExtension}) :
    (equivToBotTopPath e).actions = (List.finRange n).map e.1 :=
  rfl

private lemma equivToBotTopPath_length {P : Type*} [PartialOrder P] {n : ℕ}
    (e : {e : Fin n ≃ P // e.IsLinearExtension}) :
    (equivToBotTopPath e).actions.length = n := by
  simp [equivToBotTopPath_actions]

private noncomputable def botTopPathToEquiv {P : Type*} [PartialOrder P] {n : ℕ}
    (γ : AdmissiblePath (⊥ : LowerSet P) ⊤) (hn : γ.actions.length = n) :
    {e : Fin n ≃ P // e.IsLinearExtension} :=
  ⟨Equiv.ofBijective (fun i : Fin n ↦ γ.actions[i.1]'(hn.symm ▸ i.isLt))
    ⟨fun _ _ hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff γ.actions_nodup).mp hij),
     fun x ↦ by
       have hx : x ∈ γ.actions := (γ.mem_actions_iff x).mpr ⟨trivial, LowerSet.notMem_bot⟩
       obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
       exact ⟨⟨i, hn ▸ hi⟩, hix⟩⟩,
   fun i j hij ↦ by
     change (i : ℕ) ≤ (j : ℕ)
     by_contra hlt
     have hji : (j : ℕ) < (i : ℕ) := Nat.lt_of_not_ge hlt
     exact not_le_getElem_of_isAdmissibleFrom γ.admissible (hn.symm ▸ i.isLt) hji hij⟩

private lemma botTopPathToEquiv_apply {P : Type*} [PartialOrder P] {n : ℕ}
    (γ : AdmissiblePath (⊥ : LowerSet P) ⊤) (hn : γ.actions.length = n) (i : Fin n) :
    (botTopPathToEquiv γ hn).1 i = γ.actions[i.1]'(hn.symm ▸ i.isLt) :=
  rfl

private lemma botTopPathToEquiv_equivToBotTopPath {P : Type*} [PartialOrder P] {n : ℕ}
    (e : {e : Fin n ≃ P // e.IsLinearExtension}) :
    botTopPathToEquiv (equivToBotTopPath e) (equivToBotTopPath_length e) = e := by
  refine Subtype.ext (Equiv.ext fun i ↦ ?_)
  simp [botTopPathToEquiv_apply, equivToBotTopPath_actions]

private lemma isLinearExtAdjSwap_of_actions_swap {P : Type*} [PartialOrder P] {n : ℕ}
    {γ₁ γ₂ : AdmissiblePath (⊥ : LowerSet P) ⊤}
    (hn₁ : γ₁.actions.length = n) (hn₂ : γ₂.actions.length = n)
    {pref suff : List P} {a b : P}
    (hact₁ : γ₁.actions = pref ++ a :: b :: suff)
    (hact₂ : γ₂.actions = pref ++ b :: a :: suff)
    (hcomp : ¬ a ≤ b) :
    IsLinearExtAdjSwap (botTopPathToEquiv γ₁ hn₁) (botTopPathToEquiv γ₂ hn₂) := by
  let k : ℕ := pref.length
  have hswap : γ₂.actions = listSwapAdj γ₁.actions k := by
    rw [hact₁, hact₂, listSwapAdj_eq_of_append]
  have hk_len : k + 1 < γ₁.actions.length := by rw [hact₁]; simp [k]
  have hk : k + 1 < n := hn₁ ▸ hk_len
  have hget_k : γ₁.actions[k]'(Nat.lt_of_succ_lt hk_len) = a := by simp [hact₁, k]
  have hget_k1 : γ₁.actions[k + 1]'hk_len = b := by simp [hact₁, k]
  refine ⟨k, hk, ?_, ?_⟩
  · simpa [botTopPathToEquiv_apply, hget_k, hget_k1] using hcomp
  · ext i
    simp only [Equiv.trans_apply, botTopPathToEquiv_apply]
    have hi_len : (i : ℕ) < γ₁.actions.length := hn₁.symm ▸ i.isLt
    by_cases hik : i = ⟨k, Nat.lt_of_succ_lt hk⟩
    · subst hik
      rw [Equiv.swap_apply_left]
      have h1 := listSwapAdj_getElem_self hk_len
      simpa [← hswap] using h1
    · by_cases hik1 : i = ⟨k + 1, hk⟩
      · subst hik1
        rw [Equiv.swap_apply_right]
        have h2 := listSwapAdj_getElem_succ hk_len
        simpa [← hswap] using h2
      · have hne1 : (i : ℕ) ≠ k := fun heq ↦ hik (Fin.ext heq)
        have hne2 : (i : ℕ) ≠ k + 1 := fun heq ↦ hik1 (Fin.ext heq)
        rw [Equiv.swap_apply_of_ne_of_ne hik hik1]
        have h3 := listSwapAdj_getElem_of_ne hi_len hne1 hne2
        simpa [← hswap] using h3

private lemma isLinearExtAdjSwap_of_isDiamondSwap {P : Type*} [PartialOrder P] [Fintype P]
    {τ : LinearExt P} {d : Diamond τ} {ε : ℤ} {n : ℕ}
    {γ₁ γ₂ : AdmissiblePath (⊥ : LowerSet P) ⊤}
    (hn₁ : γ₁.actions.length = n) (hn₂ : γ₂.actions.length = n)
    (h : IsDiamondSwap τ d ε γ₁ γ₂) :
    IsLinearExtAdjSwap (botTopPathToEquiv γ₁ hn₁) (botTopPathToEquiv γ₂ hn₂) := by
  rcases h with ⟨_, α, β, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  · exact isLinearExtAdjSwap_of_actions_swap hn₁ hn₂ (pref := α.actions) (suff := β.actions)
      (by simp) (by simp) d.incomp.1
  · exact isLinearExtAdjSwap_of_actions_swap hn₁ hn₂ (pref := α.actions) (suff := β.actions)
      (by simp) (by simp) d.incomp.2

private lemma reflTransGen_of_diamondSwapSeq {P : Type*} [PartialOrder P] [Fintype P]
    {τ : LinearExt P} {n : ℕ} {γ₁ γ₂ : AdmissiblePath (⊥ : LowerSet P) ⊤}
    (s : DiamondSwapSeq τ γ₁ γ₂)
    (hn₁ : γ₁.actions.length = n) (hn₂ : γ₂.actions.length = n) :
    Relation.ReflTransGen (IsLinearExtAdjSwap (P := P) (n := n))
      (botTopPathToEquiv γ₁ hn₁) (botTopPathToEquiv γ₂ hn₂) := by
  induction s with
  | nil γ => exact Relation.ReflTransGen.refl
  | @cons γ₁ γ₂ γ₃ d ε h rest ih =>
    have hm : γ₂.actions.length = n := by
      rw [← AdmissiblePath.length_def, γ₂.length_eq_natCard, ← γ₁.length_eq_natCard,
        AdmissiblePath.length_def, hn₁]
    exact Relation.ReflTransGen.head (isLinearExtAdjSwap_of_isDiamondSwap hn₁ hm h) (ih hm hn₂)

/-- Adjacent-swap connectivity on linear extensions: any two linear extensions of a finite poset
`P` are connected by finitely many adjacent swaps of consecutive incomparable elements. -/
theorem adj_swap_connectivity_linearExt {P : Type*} [PartialOrder P] {n : ℕ}
    (e₁ e₂ : {e : Fin n ≃ P // e.IsLinearExtension}) :
    Relation.ReflTransGen (IsLinearExtAdjSwap (P := P) (n := n)) e₁ e₂ := by
  let _ : Fintype P := Fintype.ofEquiv (Fin n) e₁.1
  obtain ⟨τ⟩ := exists_linearExt P
  have hconn := reflTransGen_of_diamondSwapSeq
    (diamondSwapSeqOfPaths τ (equivToBotTopPath e₁) (equivToBotTopPath e₂))
    (equivToBotTopPath_length e₁) (equivToBotTopPath_length e₂)
  simpa only [botTopPathToEquiv_equivToBotTopPath] using hconn

end LinearExtensionConnectivity

end Representation

/-! ### Concrete Non-Degenerate Witnesses on `Bool × Bool` -/

section Witnesses

private lemma boolProd_lt_iff {a b : Bool} : a < b ↔ a = false ∧ b = true := by
  revert a b; decide

private lemma boolProd_le_iff {a b : Bool} : a ≤ b ↔ a = false ∨ b = true := by
  revert a b; decide

private lemma boolProd_bot_adm :
    ((false, false) : Bool × Bool) ∈ admissibleAdditions (⊥ : LowerSet (Bool × Bool)) := by
  refine ⟨LowerSet.notMem_bot, fun u hu ↦ ?_⟩
  rcases u with ⟨_ | _, _ | _⟩ <;> simp [Prod.lt_iff, boolProd_lt_iff, boolProd_le_iff] at hu

private lemma boolProd_base_adm (a : Bool × Bool)
    (ha : a = (true, false) ∨ a = (false, true)) :
    a ∈ admissibleAdditions
      (insertAdmissible (⊥ : LowerSet (Bool × Bool)) (false, false) boolProd_bot_adm) := by
  rcases ha with rfl | rfl <;>
    refine ⟨by simp, fun u hu ↦ ?_⟩ <;>
    (rcases u with ⟨_ | _, _ | _⟩ <;>
      simp [Prod.lt_iff, boolProd_lt_iff, boolProd_le_iff] at hu) <;>
    simp

/-- Concrete diamond on `Bool × Bool` at base `{(false, false)}` with `fst = (true, false)` and
`snd = (false, true)` under `boolProdLinearExt`. -/
def boolProdDiamond : Diamond boolProdLinearExt where
  base := insertAdmissible (⊥ : LowerSet (Bool × Bool)) (false, false) (by exact boolProd_bot_adm)
  fst := (true, false)
  snd := (false, true)
  fst_mem := by exact boolProd_base_adm (true, false) (Or.inl rfl)
  snd_mem := by exact boolProd_base_adm (false, true) (Or.inr rfl)
  lt_tau := by decide

lemma boolProdDiamond_base_eq :
    boolProdDiamond.base = LowerSet.Iic ((false, false) : Bool × Bool) := by
  ext ⟨a, b⟩
  rcases a with _ | _ <;> rcases b with _ | _ <;> simp [boolProdDiamond, boolProd_le_iff]

/-- The boundary $1$-chain of `boolProdDiamond` is nonzero. -/
theorem boolProdDiamond_boundaryChain_ne_zero : boolProdDiamond.boundaryChain ≠ 0 :=
  boolProdDiamond.boundaryChain_ne_zero

private lemma boolProd_top_adm :
    ((true, true) : Bool × Bool) ∈ admissibleAdditions boolProdDiamond.top := by
  refine ⟨by simp [boolProdDiamond], fun x hx ↦ ?_⟩
  rcases x with ⟨_ | _, _ | _⟩ <;>
    simp [Prod.lt_iff, boolProd_lt_iff, boolProd_le_iff] at hx <;>
    simp [boolProdDiamond]

private lemma boolProd_top_eq :
    insertAdmissible boolProdDiamond.top (true, true) boolProd_top_adm =
      (⊤ : LowerSet (Bool × Bool)) := by
  ext ⟨a, b⟩
  rcases a with _ | _ <;> rcases b with _ | _ <;> simp [boolProdDiamond]

/-- Prefix path `⊥ → {(false, false)}` for the concrete `Bool × Bool` witness. -/
def boolProdPrefix : AdmissiblePath (⊥ : LowerSet (Bool × Bool)) boolProdDiamond.base :=
  AdmissiblePath.cons (false, false) (by exact boolProd_bot_adm) ⟨[], trivial, rfl⟩

private lemma boolProdPrefix_actions : boolProdPrefix.actions = [(false, false)] :=
  rfl

private lemma boolProdPrefix_edges :
    boolProdPrefix.edges = [⟨⊥, (false, false), boolProd_bot_adm⟩] := by
  dsimp only [boolProdPrefix]
  rw [AdmissiblePath.cons_edges, AdmissiblePath.edges_eq_nil_of_actions_eq_nil _ rfl]

/-- Suffix path `{(false, false), (true, false), (false, true)} → ⊤` for the concrete
`Bool × Bool` witness. -/
def boolProdTopSuffix : AdmissiblePath boolProdDiamond.top (⊤ : LowerSet (Bool × Bool)) :=
  AdmissiblePath.cons (true, true) (by exact boolProd_top_adm)
    ⟨[], trivial, by exact boolProd_top_eq⟩

private lemma boolProdTopSuffix_actions : boolProdTopSuffix.actions = [(true, true)] :=
  rfl

private lemma boolProdTopSuffix_edges :
    boolProdTopSuffix.edges = [⟨boolProdDiamond.top, (true, true), boolProd_top_adm⟩] := by
  dsimp only [boolProdTopSuffix]
  rw [AdmissiblePath.cons_edges, AdmissiblePath.edges_eq_nil_of_actions_eq_nil _ rfl]

/-- First concrete admissible path `(false, false) → (true, false) → (false, true) → (true, true)`
from `⊥` to `⊤` in `Bool × Bool`. -/
def boolProdPath₁ : AdmissiblePath (⊥ : LowerSet (Bool × Bool)) ⊤ :=
  (boolProdPrefix.append boolProdDiamond.lowerPath).append boolProdTopSuffix

/-- Second concrete admissible path `(false, false) → (false, true) → (true, false) → (true, true)`
from `⊥` to `⊤` in `Bool × Bool`. -/
def boolProdPath₂ : AdmissiblePath (⊥ : LowerSet (Bool × Bool)) ⊤ :=
  (boolProdPrefix.append boolProdDiamond.upperPath).append boolProdTopSuffix

lemma boolProdPath₁_actions :
    boolProdPath₁.actions = [(false, false), (true, false), (false, true), (true, true)] := by
  dsimp only [boolProdPath₁]
  rw [AdmissiblePath.append_actions, AdmissiblePath.append_actions, boolProdPrefix_actions,
    Diamond.lowerPath_actions, boolProdTopSuffix_actions]
  rfl

lemma boolProdPath₂_actions :
    boolProdPath₂.actions = [(false, false), (false, true), (true, false), (true, true)] := by
  dsimp only [boolProdPath₂]
  rw [AdmissiblePath.append_actions, AdmissiblePath.append_actions, boolProdPrefix_actions,
    Diamond.upperPath_actions, boolProdTopSuffix_actions]
  rfl

/-- The two concrete paths `boolProdPath₁` and `boolProdPath₂` on `Bool × Bool` differ by a
single positive swap across `boolProdDiamond`, realizing its boundary chain and an explicit unit
curvature difference. -/
theorem boolProd_isDiamondSwap :
    boolProdPath₁ ≠ boolProdPath₂ ∧
    IsDiamondSwap boolProdLinearExt boolProdDiamond 1 boolProdPath₁ boolProdPath₂ ∧
    pathChain boolProdPath₂ - pathChain boolProdPath₁ = boolProdDiamond.boundaryChain ∧
    ∃ g : EdgeField (Bool × Bool),
      pathValuation g boolProdPath₁ = 0 ∧
      pathValuation g boolProdPath₂ = 1 ∧
      FreeAbelianGroup.lift g boolProdDiamond.boundaryChain = 1 := by
  have hswap : IsDiamondSwap boolProdLinearExt boolProdDiamond 1 boolProdPath₁ boolProdPath₂ :=
    ⟨Or.inl rfl, boolProdPrefix, boolProdTopSuffix, Or.inl ⟨rfl, rfl, rfl⟩⟩
  have hne : boolProdPath₁ ≠ boolProdPath₂ := by
    intro h
    have hact := congr_arg AdmissiblePath.actions h
    rw [boolProdPath₁_actions, boolProdPath₂_actions] at hact
    simp at hact
  have hchain : pathChain boolProdPath₂ - pathChain boolProdPath₁ =
      boolProdDiamond.boundaryChain := by
    simpa only [one_smul] using hswap.pathChain_sub
  classical
  let g : EdgeField (Bool × Bool) :=
    fun e ↦ if e.act = (false, true) ∧ (true, false) ∉ e.base then 1 else 0
  have hg₁ : pathValuation g boolProdPath₁ = 0 := by
    dsimp only [boolProdPath₁]
    rw [pathValuation_append, pathValuation_append, pathValuation_def, pathValuation_def,
      pathValuation_def, boolProdPrefix_edges, Diamond.lowerPath_edges, boolProdTopSuffix_edges]
    simp [g, boolProdDiamond]
  have hg₂ : pathValuation g boolProdPath₂ = 1 := by
    dsimp only [boolProdPath₂]
    rw [pathValuation_append, pathValuation_append, pathValuation_def, pathValuation_def,
      pathValuation_def, boolProdPrefix_edges, Diamond.upperPath_edges, boolProdTopSuffix_edges]
    simp [g, boolProdDiamond]
  have hg_bd : FreeAbelianGroup.lift g boolProdDiamond.boundaryChain = 1 := by
    rw [← hchain, map_sub, lift_pathChain_eq_pathValuation, lift_pathChain_eq_pathValuation,
      hg₁, hg₂, sub_zero]
  exact ⟨hne, hswap, hchain, g, hg₁, hg₂, hg_bd⟩

end Witnesses

end Papers.arxiv_2604_26472
