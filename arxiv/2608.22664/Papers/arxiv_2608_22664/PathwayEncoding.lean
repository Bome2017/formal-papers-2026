module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gombojav O Ariunbold, Vaidyanathan
   Sivaraman, "Time-Resolved Edge Flux on the SU(3) Triangle: A Cooperative-Decay Graph
   Framework with Exact Bateman Solutions", arXiv:2608.22664 (v1),
   https://arxiv.org/abs/2608.22664v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.WalkCounting
public import Papers.arxiv_2608_22664.Lattice

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete Directed Decay Pathways and Boolean Step Encoding on the SU(3) Triangle

This module formalizes directed decay pathways on `topologicalDecayDigraph τ N` and their
faithful binary step encoding for cooperative decay of $N$ identical three-level atoms on the
symmetric $\mathrm{SU}(3)$ weight triangle, under standard Lean axioms:

1. **Complete directed pathways (`CompletePath`)**:
   directed pathway type `CompletePath τ N s t` wrapping `TauCeti.ArrowWalk` in
   `topologicalDecayDigraph τ N`, equivalence `completePathEquiv`, and `Fintype` instance
   `instFintypeCompletePath` via fixed walk length `topologyDepth τ N s - topologyDepth τ N t`.
2. **Binary emission-channel encoding (`chanOfBool`, `stepBool`, `walkToBools`, `boolsToWalk`)**:
   binary choice of open emission channel `chanOfBool τ b` for each topology (`(0, 1)/(1, 2)`
   for Ladder, `(0, 1)/(0, 2)` for $\Lambda$, `(0, 2)/(1, 2)` for Vee), step-coordinate
   updates `ladder_stepState_q`, `lambda_stepState_q`, `vee_stepState_q`, deterministic step
   decoding `stepBool`, and bijection-ready walk-to-boolean and boolean-to-walk encoders
   `walkToBools`, `boolsToWalk`, and `castBoolsToWalk`.
3. **Subset-to-pathway bridge (`finsetPathInvList`, `finsetPathEquiv`)**:
   explicit `Fin N` subset-to-boolean encoding `finsetPathInvList` and general equivalence
   `finsetPathEquiv` between `CompletePath τ N s₀ t₀` and `{ s : Finset (Fin N) // s.card = k }`.

## Main declarations

- `CompletePath`, `completePath_def`, `completePathEquiv`, `completePathEquiv_def`,
  `completePathEquiv_apply`, `completePathEquiv_symm_apply`, `instFintypeCompletePath`
- `walkRec`, `walkConsLeft`, `walkConsLeft_cons`, `chanOfBool`, `chanOfBool_def`,
  `chanOfBool_ladder_true`, `chanOfBool_ladder_false`, `chanOfBool_lambda_true`,
  `chanOfBool_lambda_false`, `chanOfBool_vee_true`, `chanOfBool_vee_false`,
  `chanOfBool_mem_channels`, `chanOfBool_ne`, `stepState_chanOfBool_q`, `ladder_stepState_q`,
  `lambda_stepState_q`, `vee_stepState_q`, `stepBool`, `stepBool_def`, `stepBool_ladder`,
  `stepBool_lambda`, `stepBool_vee`, `stepBool_stepState`, `eq_stepState_of_adj`, `walkToBools`,
  `walkToBools_def`, `walkToBools_nil`, `walkToBools_cons`, `walkToBools_arrows`,
  `walkToBools_walkConsLeft`, `walkToBools_inj_aux`, `boolsToWalk`, `boolsToWalk_nil`,
  `boolsToWalk_cons`, `walkToBools_boolsToWalk`, `castBoolsToWalk`, `castBoolsToWalk_def`,
  `walkToBools_castBoolsToWalk`, `castBoolsToWalk_eq`, `sigma_walk_eq`
- `count_true_nil`, `count_false_nil`, `count_true_cons_true`, `count_true_cons_false`,
  `count_false_cons_true`, `count_false_cons_false`, `count_true_add_count_false`,
  `card_filter_fin_list`, `count_true_ofFn_decide`, `count_false_ofFn_decide`,
  `finsetPathInvList`, `finsetPathInvList_def`, `finsetPathInvList_length`,
  `finsetPathInvList_count_true`, `finsetPathInvList_count_false`, `finsetPathInvList_filter`,
  `finsetPathEquiv`, `finsetPathEquiv_apply`, `finsetPathEquiv_symm_apply`

## Source correspondence

- `TREF_SU3_Ariunbold_Vaidy_Arxiv.tex` (`arXiv:2608.22664v1`):
  - Section 3.4 & Table 1:
    pathway definitions and step encodings supporting exact pathway enumeration in
    `Papers.arxiv_2608_22664.DecayPathways`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_22664

open Finset Function

public section

/-- Directed decay pathway from state `s` to state `t` in `topologicalDecayDigraph τ N`. -/
@[expose] def CompletePath (τ : Topology) (N : ℕ) (s t : LatticeState N) : Type :=
  TauCeti.ArrowWalk (topologicalDecayDigraph τ N).AdjHom s t

/-- Definitional unfolding of `CompletePath`. -/
lemma completePath_def (τ : Topology) (N : ℕ) (s t : LatticeState N) :
    CompletePath τ N s t = TauCeti.ArrowWalk (topologicalDecayDigraph τ N).AdjHom s t := rfl

/-- Canonical equivalence between `CompletePath τ N s t` and `TauCeti.ArrowWalk`. -/
def completePathEquiv (τ : Topology) (N : ℕ) (s t : LatticeState N) :
    CompletePath τ N s t ≃ TauCeti.ArrowWalk (topologicalDecayDigraph τ N).AdjHom s t :=
  Equiv.refl _

/-- Definitional unfolding of `completePathEquiv`. -/
lemma completePathEquiv_def (τ : Topology) (N : ℕ) (s t : LatticeState N) :
    completePathEquiv τ N s t = Equiv.refl _ := by rfl

/-- Forward application of `completePathEquiv`. -/
@[simp] theorem completePathEquiv_apply (τ : Topology) (N : ℕ) (s t : LatticeState N)
    (p : CompletePath τ N s t) : completePathEquiv τ N s t p = p := by
  rw [completePathEquiv_def]; rfl

/-- Inverse application of `completePathEquiv`. -/
@[simp] theorem completePathEquiv_symm_apply (τ : Topology) (N : ℕ) (s t : LatticeState N)
    (p : TauCeti.ArrowWalk (topologicalDecayDigraph τ N).AdjHom s t) :
    (completePathEquiv τ N s t).symm p = p := by
  rw [completePathEquiv_def]; rfl

/-- Computably indexed `Fintype` instance on `CompletePath τ N s t` via fixed walk length
`topologyDepth τ N s - topologyDepth τ N t` in the uniformly leveled decay digraph. -/
noncomputable instance instFintypeCompletePath (τ : Topology) (N : ℕ) (s t : LatticeState N) :
    Fintype (CompletePath τ N s t) :=
  Fintype.ofEquiv
    { p : TauCeti.ArrowWalk (topologicalDecayDigraph τ N).AdjHom s t //
        p.length = topologyDepth τ N s - topologyDepth τ N t }
    { toFun := fun p ↦ (completePathEquiv τ N s t).symm p.1
      invFun := fun p ↦ ⟨completePathEquiv τ N s t p, by
        have h := (isUniformlyLeveled_topologicalDecayDigraph τ N).length_arrowWalk
          (completePathEquiv τ N s t p); omega⟩
      left_inv := fun ⟨_, _⟩ ↦ by simp only [Equiv.apply_symm_apply]
      right_inv := fun _ ↦ by simp only [Equiv.symm_apply_apply] }

/-- Induction principle on `TauCeti.ArrowWalk` in `topologicalDecayDigraph τ N` with arbitrary
target endpoint. -/
theorem walkRec {τ : Topology} {N : ℕ}
    {motive : ∀ {s t : LatticeState N},
      TauCeti.ArrowWalk (topologicalDecayDigraph τ N).AdjHom s t → Prop}
    (hnil : ∀ s, motive (@Quiver.Path.nil (LatticeState N)
      ⟨(topologicalDecayDigraph τ N).AdjHom⟩ s))
    (hcons : ∀ {s x y : LatticeState N}
      (p : TauCeti.ArrowWalk (topologicalDecayDigraph τ N).AdjHom s x)
      (e : (topologicalDecayDigraph τ N).AdjHom x y), motive p →
      motive (@Quiver.Path.cons (LatticeState N)
        ⟨(topologicalDecayDigraph τ N).AdjHom⟩ s x y p e))
    {s t : LatticeState N}
    (p : TauCeti.ArrowWalk (topologicalDecayDigraph τ N).AdjHom s t) : motive p :=
  @Quiver.Path.rec (LatticeState N) ⟨(topologicalDecayDigraph τ N).AdjHom⟩ s
    (fun _ q ↦ motive q) (hnil s) (fun _ e ih ↦ hcons _ e ih) t p

/-- Prepend an arrow `e : s ⟶ s'` to the left of a walk `p : s' ⟶* t`. -/
def walkConsLeft {τ : Topology} {N : ℕ} {s s' t : LatticeState N}
    (e : (topologicalDecayDigraph τ N).AdjHom s s')
    (p : TauCeti.ArrowWalk (topologicalDecayDigraph τ N).AdjHom s' t) :
    TauCeti.ArrowWalk (topologicalDecayDigraph τ N).AdjHom s t :=
  @Quiver.Path.rec (LatticeState N) ⟨(topologicalDecayDigraph τ N).AdjHom⟩ s'
    (fun u _ ↦ TauCeti.ArrowWalk (topologicalDecayDigraph τ N).AdjHom s u)
    (@Quiver.Path.cons (LatticeState N) ⟨(topologicalDecayDigraph τ N).AdjHom⟩ s s s'
      (@Quiver.Path.nil (LatticeState N) ⟨(topologicalDecayDigraph τ N).AdjHom⟩ s) e)
    (fun {x y} _ e' ih ↦ @Quiver.Path.cons (LatticeState N)
      ⟨(topologicalDecayDigraph τ N).AdjHom⟩ s x y ih e') t p

/-- Left-consing an arrow onto a right-consed walk commutes with the outer `Quiver.Path.cons`. -/
theorem walkConsLeft_cons {τ : Topology} {N : ℕ} {s s' x y : LatticeState N}
    (e : (topologicalDecayDigraph τ N).AdjHom s s')
    (p : TauCeti.ArrowWalk (topologicalDecayDigraph τ N).AdjHom s' x)
    (e' : (topologicalDecayDigraph τ N).AdjHom x y) :
    walkConsLeft e (@Quiver.Path.cons (LatticeState N)
      ⟨(topologicalDecayDigraph τ N).AdjHom⟩ s' x y p e') =
      @Quiver.Path.cons (LatticeState N) ⟨(topologicalDecayDigraph τ N).AdjHom⟩ s x y
        (walkConsLeft e p) e' := by rfl

/-- Binary encoding of the two open emission channels `(m, n)` of topology `τ`. -/
def chanOfBool : Topology → Bool → Fin 3 × Fin 3
  | .ladder, true => (0, 1) | .ladder, false => (1, 2)
  | .lambda, true => (0, 1) | .lambda, false => (0, 2)
  | .vee, true => (0, 2) | .vee, false => (1, 2)

/-- Definitional unfolding of `chanOfBool`. -/
lemma chanOfBool_def (τ : Topology) (b : Bool) :
    chanOfBool τ b = match τ, b with
      | .ladder, true => (0, 1) | .ladder, false => (1, 2)
      | .lambda, true => (0, 1) | .lambda, false => (0, 2)
      | .vee, true => (0, 2) | .vee, false => (1, 2) := by
  cases τ <;> cases b <;> rfl

/-- Evaluation of `chanOfBool .ladder true`. -/
@[simp] theorem chanOfBool_ladder_true : chanOfBool .ladder true = (0, 1) := by rfl
/-- Evaluation of `chanOfBool .ladder false`. -/
@[simp] theorem chanOfBool_ladder_false : chanOfBool .ladder false = (1, 2) := by rfl
/-- Evaluation of `chanOfBool .lambda true`. -/
@[simp] theorem chanOfBool_lambda_true : chanOfBool .lambda true = (0, 1) := by rfl
/-- Evaluation of `chanOfBool .lambda false`. -/
@[simp] theorem chanOfBool_lambda_false : chanOfBool .lambda false = (0, 2) := by rfl
/-- Evaluation of `chanOfBool .vee true`. -/
@[simp] theorem chanOfBool_vee_true : chanOfBool .vee true = (0, 2) := by rfl
/-- Evaluation of `chanOfBool .vee false`. -/
@[simp] theorem chanOfBool_vee_false : chanOfBool .vee false = (1, 2) := by rfl

/-- Every channel `chanOfBool τ b` belongs to `τ.channels`. -/
theorem chanOfBool_mem_channels (τ : Topology) (b : Bool) :
    chanOfBool τ b ∈ τ.channels := by cases τ <;> cases b <;> decide

/-- The source and target levels of `chanOfBool τ b` are distinct. -/
theorem chanOfBool_ne (τ : Topology) (b : Bool) :
    (chanOfBool τ b).1 ≠ (chanOfBool τ b).2 :=
  τ.ne_of_mem_channels (chanOfBool_mem_channels τ b)

/-- Coordinate update formula for stepping along `chanOfBool τ b`. -/
theorem stepState_chanOfBool_q (τ : Topology) (b : Bool) {N : ℕ} (s : LatticeState N)
    (hm : 1 ≤ s.q (chanOfBool τ b).1) (i : Fin 3) :
    (s.stepState (chanOfBool τ b).1 (chanOfBool τ b).2 (chanOfBool_ne τ b) hm).q i =
      if i = (chanOfBool τ b).1 then s.q i - 1
      else if i = (chanOfBool τ b).2 then s.q i + 1 else s.q i := by
  by_cases h1 : i = (chanOfBool τ b).1
  · subst h1; simp
  · by_cases h2 : i = (chanOfBool τ b).2
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- Occupation updates along `chanOfBool .ladder b`. -/
theorem ladder_stepState_q (b : Bool) {N : ℕ} (s : LatticeState N)
    (hm : 1 ≤ s.q (chanOfBool .ladder b).1) :
    (s.stepState (chanOfBool .ladder b).1 (chanOfBool .ladder b).2
      (chanOfBool_ne .ladder b) hm).q 0 = (if b then s.q 0 - 1 else s.q 0) ∧
    (s.stepState (chanOfBool .ladder b).1 (chanOfBool .ladder b).2
      (chanOfBool_ne .ladder b) hm).q 1 = (if b then s.q 1 + 1 else s.q 1 - 1) ∧
    (s.stepState (chanOfBool .ladder b).1 (chanOfBool .ladder b).2
      (chanOfBool_ne .ladder b) hm).q 2 = (if b then s.q 2 else s.q 2 + 1) := by
  cases b <;> rw [stepState_chanOfBool_q, stepState_chanOfBool_q, stepState_chanOfBool_q] <;>
    simp

/-- Occupation updates along `chanOfBool .lambda b`. -/
theorem lambda_stepState_q (b : Bool) {N : ℕ} (s : LatticeState N)
    (hm : 1 ≤ s.q (chanOfBool .lambda b).1) :
    (s.stepState (chanOfBool .lambda b).1 (chanOfBool .lambda b).2
      (chanOfBool_ne .lambda b) hm).q 0 = s.q 0 - 1 ∧
    (s.stepState (chanOfBool .lambda b).1 (chanOfBool .lambda b).2
      (chanOfBool_ne .lambda b) hm).q 1 = (if b then s.q 1 + 1 else s.q 1) ∧
    (s.stepState (chanOfBool .lambda b).1 (chanOfBool .lambda b).2
      (chanOfBool_ne .lambda b) hm).q 2 = (if b then s.q 2 else s.q 2 + 1) := by
  cases b <;> rw [stepState_chanOfBool_q, stepState_chanOfBool_q, stepState_chanOfBool_q] <;>
    simp

/-- Occupation updates along `chanOfBool .vee b`. -/
theorem vee_stepState_q (b : Bool) {N : ℕ} (s : LatticeState N)
    (hm : 1 ≤ s.q (chanOfBool .vee b).1) :
    (s.stepState (chanOfBool .vee b).1 (chanOfBool .vee b).2
      (chanOfBool_ne .vee b) hm).q 0 = (if b then s.q 0 - 1 else s.q 0) ∧
    (s.stepState (chanOfBool .vee b).1 (chanOfBool .vee b).2
      (chanOfBool_ne .vee b) hm).q 1 = (if b then s.q 1 else s.q 1 - 1) ∧
    (s.stepState (chanOfBool .vee b).1 (chanOfBool .vee b).2
      (chanOfBool_ne .vee b) hm).q 2 = s.q 2 + 1 := by
  cases b <;> rw [stepState_chanOfBool_q, stepState_chanOfBool_q, stepState_chanOfBool_q] <;>
    simp

/-- Boolean tag recovering which channel of topology `τ` transitioned from `x` to `y`. -/
def stepBool (τ : Topology) {N : ℕ} (x y : LatticeState N) : Bool :=
  match τ with
  | .ladder => decide (y.q 0 < x.q 0)
  | .lambda => decide (x.q 1 < y.q 1)
  | .vee => decide (y.q 0 < x.q 0)

/-- Definitional unfolding of `stepBool`. -/
lemma stepBool_def (τ : Topology) {N : ℕ} (x y : LatticeState N) :
    stepBool τ x y = match τ with
      | .ladder => decide (y.q 0 < x.q 0)
      | .lambda => decide (x.q 1 < y.q 1)
      | .vee => decide (y.q 0 < x.q 0) := by rfl

/-- Evaluation of `stepBool .ladder x y`. -/
@[simp] theorem stepBool_ladder {N : ℕ} (x y : LatticeState N) :
    stepBool .ladder x y = decide (y.q 0 < x.q 0) := by rfl
/-- Evaluation of `stepBool .lambda x y`. -/
@[simp] theorem stepBool_lambda {N : ℕ} (x y : LatticeState N) :
    stepBool .lambda x y = decide (x.q 1 < y.q 1) := by rfl
/-- Evaluation of `stepBool .vee x y`. -/
@[simp] theorem stepBool_vee {N : ℕ} (x y : LatticeState N) :
    stepBool .vee x y = decide (y.q 0 < x.q 0) := by rfl

/-- `stepBool` recovers `b` on a step along `chanOfBool τ b`. -/
theorem stepBool_stepState (τ : Topology) (b : Bool) {N : ℕ} (x : LatticeState N)
    (hm : 1 ≤ x.q (chanOfBool τ b).1) :
    stepBool τ x (x.stepState (chanOfBool τ b).1 (chanOfBool τ b).2
      (chanOfBool_ne τ b) hm) = b := by
  cases τ <;> cases b <;>
    simp only [stepBool] <;> rw [stepState_chanOfBool_q] <;> simp only [chanOfBool] at hm ⊢
  all_goals first | (simp; done) | (simp; omega)

private lemma eq_stepState_of_adj_aux (τ : Topology) (b : Bool) {N : ℕ} {x : LatticeState N}
    {m n : Fin 3} (hmn : m ≠ n) (hm : 1 ≤ x.q m)
    (hm_eq : m = (chanOfBool τ b).1) (hn_eq : n = (chanOfBool τ b).2)
    (hsb : stepBool τ x (x.stepState m n hmn hm) = b) :
    ∃ hm' : 1 ≤ x.q (chanOfBool τ (stepBool τ x (x.stepState m n hmn hm))).1,
      x.stepState m n hmn hm =
        x.stepState (chanOfBool τ (stepBool τ x (x.stepState m n hmn hm))).1
          (chanOfBool τ (stepBool τ x (x.stepState m n hmn hm))).2
          (chanOfBool_ne τ (stepBool τ x (x.stepState m n hmn hm))) hm' := by
  rw [hsb]; revert hmn hm hsb; rw [hm_eq, hn_eq]; intro hmn hm _; exact ⟨hm, rfl⟩

/-- Every arc `Adj x y` in `topologicalDecayDigraph τ N` equals stepping along
`chanOfBool τ (stepBool τ x y)`. -/
theorem eq_stepState_of_adj (τ : Topology) {N : ℕ} {x y : LatticeState N}
    (h : (topologicalDecayDigraph τ N).Adj x y) :
    ∃ hm : 1 ≤ x.q (chanOfBool τ (stepBool τ x y)).1,
      y = x.stepState (chanOfBool τ (stepBool τ x y)).1
        (chanOfBool τ (stepBool τ x y)).2 (chanOfBool_ne τ (stepBool τ x y)) hm := by
  rw [topologicalDecayDigraph_adj] at h
  rcases h with ⟨mn, hmem, hmn, hm, rfl⟩; obtain ⟨m, n⟩ := mn; dsimp only at hmn hm ⊢
  cases τ <;>
    simp only [Topology.channels_ladder, Topology.channels_lambda, Topology.channels_vee,
      Finset.mem_insert, Finset.mem_singleton] at hmem <;>
    rcases hmem with hmem | hmem <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmem
  · refine eq_stepState_of_adj_aux .ladder true hmn hm rfl rfl ?_
    simp only [stepBool, LatticeState.stepState_q_self_left, decide_eq_true_eq]; omega
  · refine eq_stepState_of_adj_aux .ladder false hmn hm rfl rfl (by simp [stepBool])
  · refine eq_stepState_of_adj_aux .lambda true hmn hm rfl rfl ?_
    simp only [stepBool, LatticeState.stepState_q_self_right, decide_eq_true_eq]; omega
  · refine eq_stepState_of_adj_aux .lambda false hmn hm rfl rfl (by simp [stepBool])
  · refine eq_stepState_of_adj_aux .vee true hmn hm rfl rfl ?_
    simp only [stepBool, LatticeState.stepState_q_self_left, decide_eq_true_eq]; omega
  · refine eq_stepState_of_adj_aux .vee false hmn hm rfl rfl (by simp [stepBool])

/-- Encode a walk `p : s ⟶* t` in `topologicalDecayDigraph τ N` as its list of step booleans. -/
def walkToBools (τ : Topology) {N : ℕ} {s t : LatticeState N}
    (p : TauCeti.ArrowWalk (topologicalDecayDigraph τ N).AdjHom s t) : List Bool :=
  @Quiver.Path.rec (LatticeState N) ⟨(topologicalDecayDigraph τ N).AdjHom⟩ s
    (fun _ _ ↦ List Bool) [] (fun {x y} _ _ ih ↦ ih ++ [stepBool τ x y]) t p

/-- Definitional unfolding of `walkToBools`. -/
lemma walkToBools_def (τ : Topology) {N : ℕ} {s t : LatticeState N}
    (p : TauCeti.ArrowWalk (topologicalDecayDigraph τ N).AdjHom s t) :
    walkToBools τ p =
      @Quiver.Path.rec (LatticeState N) ⟨(topologicalDecayDigraph τ N).AdjHom⟩ s
        (fun _ _ ↦ List Bool) [] (fun {x y} _ _ ih ↦ ih ++ [stepBool τ x y]) t p := by rfl

/-- `walkToBools` maps the empty walk `Quiver.Path.nil` to `[]`. -/
@[simp] theorem walkToBools_nil (τ : Topology) {N : ℕ} (s : LatticeState N) :
    walkToBools τ (@Quiver.Path.nil (LatticeState N)
      ⟨(topologicalDecayDigraph τ N).AdjHom⟩ s) = [] := by rfl

/-- `walkToBools` appends `stepBool τ x y` on `Quiver.Path.cons`. -/
@[simp] theorem walkToBools_cons (τ : Topology) {N : ℕ} {s x y : LatticeState N}
    (p : TauCeti.ArrowWalk (topologicalDecayDigraph τ N).AdjHom s x)
    (e : (topologicalDecayDigraph τ N).AdjHom x y) :
    walkToBools τ (@Quiver.Path.cons (LatticeState N)
      ⟨(topologicalDecayDigraph τ N).AdjHom⟩ s x y p e) =
      walkToBools τ p ++ [stepBool τ x y] := by rfl

/-- `walkToBools τ p` agrees with mapping `stepBool` over `TauCeti.ArrowWalk.arrows p`. -/
theorem walkToBools_arrows (τ : Topology) {N : ℕ} {s t : LatticeState N}
    (p : TauCeti.ArrowWalk (topologicalDecayDigraph τ N).AdjHom s t) :
    walkToBools τ p = (TauCeti.ArrowWalk.arrows p).map fun a ↦ stepBool τ a.1 a.2.1 := by
  induction p using walkRec with
  | hnil s => simp only [TauCeti.ArrowWalk.arrows_nil, walkToBools_nil, List.map_nil]
  | hcons p e ih =>
    simp only [TauCeti.ArrowWalk.arrows_cons, walkToBools_cons, List.map_append, ih]; rfl

/-- `walkToBools` prepends `stepBool τ s s'` on `walkConsLeft`. -/
theorem walkToBools_walkConsLeft (τ : Topology) {N : ℕ} {s s' t : LatticeState N}
    (e : (topologicalDecayDigraph τ N).AdjHom s s')
    (p : TauCeti.ArrowWalk (topologicalDecayDigraph τ N).AdjHom s' t) :
    walkToBools τ (walkConsLeft e p) = stepBool τ s s' :: walkToBools τ p := by
  induction p using walkRec with
  | hnil _ => simp only [walkToBools_nil]; rfl
  | hcons p e' ih => rw [walkConsLeft_cons, walkToBools_cons, walkToBools_cons, ih]; rfl

/-- Injectivity of `walkToBools τ` as a map into the sigma type of walks starting at `s`. -/
theorem walkToBools_inj_aux (τ : Topology) {N : ℕ} (s : LatticeState N) :
    ∀ {t₁ t₂ : LatticeState N}
      (p₁ : TauCeti.ArrowWalk (topologicalDecayDigraph τ N).AdjHom s t₁)
      (p₂ : TauCeti.ArrowWalk (topologicalDecayDigraph τ N).AdjHom s t₂),
      walkToBools τ p₁ = walkToBools τ p₂ →
        (⟨t₁, p₁⟩ : Σ t, TauCeti.ArrowWalk (topologicalDecayDigraph τ N).AdjHom s t) = ⟨t₂, p₂⟩
  | _, _, @Quiver.Path.nil _ ⟨_⟩ _, @Quiver.Path.nil _ ⟨_⟩ _, _ => rfl
  | _, _, @Quiver.Path.nil _ ⟨_⟩ _, @Quiver.Path.cons _ ⟨_⟩ _ _ _ q _, h => by
    have hlen := congrArg List.length h
    rw [walkToBools_nil, walkToBools_cons, List.length_nil, List.length_append,
      List.length_singleton] at hlen; omega
  | _, _, @Quiver.Path.cons _ ⟨_⟩ _ _ _ q _, @Quiver.Path.nil _ ⟨_⟩ _, h => by
    have hlen := congrArg List.length h
    rw [walkToBools_cons, walkToBools_nil, List.length_nil, List.length_append,
      List.length_singleton] at hlen; omega
  | t₁, t₂, @Quiver.Path.cons _ ⟨_⟩ _ x₁ _ q₁ e₁, @Quiver.Path.cons _ ⟨_⟩ _ x₂ _ q₂ e₂, h => by
    change walkToBools τ (@Quiver.Path.cons (LatticeState N)
      ⟨(topologicalDecayDigraph τ N).AdjHom⟩ s x₁ t₁ q₁ e₁) =
      walkToBools τ (@Quiver.Path.cons (LatticeState N)
        ⟨(topologicalDecayDigraph τ N).AdjHom⟩ s x₂ t₂ q₂ e₂) at h
    rw [walkToBools_cons, walkToBools_cons] at h
    have hlen : (walkToBools τ q₁).length = (walkToBools τ q₂).length := by
      have hl := congrArg List.length h
      simp only [List.length_append, List.length_singleton] at hl; omega
    obtain ⟨hq, hb⟩ := List.append_inj h hlen
    simp only [List.cons.injEq, and_true] at hb
    have hsig := walkToBools_inj_aux τ s q₁ q₂ hq
    obtain ⟨rfl, hq_heq⟩ := Sigma.mk.inj_iff.mp hsig
    obtain rfl : q₁ = q₂ := eq_of_heq hq_heq
    obtain ⟨hm₁, ht₁⟩ := eq_stepState_of_adj τ e₁.down
    obtain ⟨hm₂, ht₂⟩ := eq_stepState_of_adj τ e₂.down
    have ht : t₁ = t₂ := by
      rw [ht₁, ht₂]
      generalize stepBool τ x₁ t₁ = b₁ at hb hm₁ ⊢
      generalize stepBool τ x₁ t₂ = b₂ at hb hm₂ ⊢
      subst hb; rfl
    subst ht; rcases e₁ with ⟨_⟩; rcases e₂ with ⟨_⟩; rfl

/-- Decode a valid step-boolean list `l` satisfying invariant `P s l` into a sigma walk from `s`. -/
def boolsToWalk (τ : Topology) {N : ℕ} (P : LatticeState N → List Bool → Prop)
    (h1 : ∀ s b l, P s (b :: l) → 1 ≤ s.q (chanOfBool τ b).1)
    (h2 : ∀ s b l (hm : 1 ≤ s.q (chanOfBool τ b).1), P s (b :: l) →
      P (s.stepState (chanOfBool τ b).1 (chanOfBool τ b).2 (chanOfBool_ne τ b) hm) l) :
    ∀ (s : LatticeState N) (l : List Bool), P s l →
      Σ t : LatticeState N, TauCeti.ArrowWalk (topologicalDecayDigraph τ N).AdjHom s t
  | s, [], _ => ⟨s, @Quiver.Path.nil (LatticeState N) ⟨(topologicalDecayDigraph τ N).AdjHom⟩ s⟩
  | s, b :: l, hP =>
    let hm := h1 s b l hP
    let s' := s.stepState (chanOfBool τ b).1 (chanOfBool τ b).2 (chanOfBool_ne τ b) hm
    let hadj : (topologicalDecayDigraph τ N).Adj s s' :=
      ⟨chanOfBool τ b, chanOfBool_mem_channels τ b, chanOfBool_ne τ b, hm, rfl⟩
    let res := boolsToWalk τ P h1 h2 s' l (h2 s b l hm hP)
    ⟨res.1, walkConsLeft ⟨hadj⟩ res.2⟩

/-- Evaluation of `boolsToWalk` on the empty boolean list `[]`. -/
theorem boolsToWalk_nil (τ : Topology) {N : ℕ} (P : LatticeState N → List Bool → Prop)
    (h1 : ∀ s b l, P s (b :: l) → 1 ≤ s.q (chanOfBool τ b).1)
    (h2 : ∀ s b l (hm : 1 ≤ s.q (chanOfBool τ b).1), P s (b :: l) →
      P (s.stepState (chanOfBool τ b).1 (chanOfBool τ b).2 (chanOfBool_ne τ b) hm) l)
    (s : LatticeState N) (hP : P s []) :
    boolsToWalk τ P h1 h2 s [] hP =
      ⟨s, @Quiver.Path.nil (LatticeState N) ⟨(topologicalDecayDigraph τ N).AdjHom⟩ s⟩ := by rfl

/-- Evaluation of `boolsToWalk` on a cons boolean list `b :: l`. -/
theorem boolsToWalk_cons (τ : Topology) {N : ℕ} (P : LatticeState N → List Bool → Prop)
    (h1 : ∀ s b l, P s (b :: l) → 1 ≤ s.q (chanOfBool τ b).1)
    (h2 : ∀ s b l (hm : 1 ≤ s.q (chanOfBool τ b).1), P s (b :: l) →
      P (s.stepState (chanOfBool τ b).1 (chanOfBool τ b).2 (chanOfBool_ne τ b) hm) l)
    (s : LatticeState N) (b : Bool) (l : List Bool) (hP : P s (b :: l)) :
    boolsToWalk τ P h1 h2 s (b :: l) hP =
      let hm := h1 s b l hP
      let s' := s.stepState (chanOfBool τ b).1 (chanOfBool τ b).2 (chanOfBool_ne τ b) hm
      let hadj : (topologicalDecayDigraph τ N).Adj s s' :=
        ⟨chanOfBool τ b, chanOfBool_mem_channels τ b, chanOfBool_ne τ b, hm, rfl⟩
      let res := boolsToWalk τ P h1 h2 s' l (h2 s b l hm hP)
      ⟨res.1, walkConsLeft ⟨hadj⟩ res.2⟩ := by rfl

/-- `walkToBools` is a left inverse to `boolsToWalk`. -/
theorem walkToBools_boolsToWalk (τ : Topology) {N : ℕ}
    (P : LatticeState N → List Bool → Prop)
    (h1 : ∀ s b l, P s (b :: l) → 1 ≤ s.q (chanOfBool τ b).1)
    (h2 : ∀ s b l (hm : 1 ≤ s.q (chanOfBool τ b).1), P s (b :: l) →
      P (s.stepState (chanOfBool τ b).1 (chanOfBool τ b).2 (chanOfBool_ne τ b) hm) l)
    (s : LatticeState N) (l : List Bool) (hP : P s l) :
    walkToBools τ (boolsToWalk τ P h1 h2 s l hP).2 = l := by
  induction l generalizing s with
  | nil => rfl
  | cons b tl ih =>
    rw [boolsToWalk_cons]; dsimp only
    rw [walkToBools_walkConsLeft, ih, stepBool_stepState]

/-- Cast the decoded walk of `boolsToWalk` along an endpoint equality `(boolsToWalk ...).1 = t`
into `CompletePath τ N s t`. -/
def castBoolsToWalk (τ : Topology) {N : ℕ}
    (P : LatticeState N → List Bool → Prop)
    (h1 : ∀ s b l, P s (b :: l) → 1 ≤ s.q (chanOfBool τ b).1)
    (h2 : ∀ s b l (hm : 1 ≤ s.q (chanOfBool τ b).1), P s (b :: l) →
      P (s.stepState (chanOfBool τ b).1 (chanOfBool τ b).2 (chanOfBool_ne τ b) hm) l)
    (s t : LatticeState N) (l : List Bool) (hP : P s l)
    (ht : (boolsToWalk τ P h1 h2 s l hP).1 = t) : CompletePath τ N s t :=
  (completePathEquiv τ N s t).symm (ht ▸ (boolsToWalk τ P h1 h2 s l hP).2)

/-- Definitional unfolding of `castBoolsToWalk`. -/
lemma castBoolsToWalk_def (τ : Topology) {N : ℕ}
    (P : LatticeState N → List Bool → Prop)
    (h1 : ∀ s b l, P s (b :: l) → 1 ≤ s.q (chanOfBool τ b).1)
    (h2 : ∀ s b l (hm : 1 ≤ s.q (chanOfBool τ b).1), P s (b :: l) →
      P (s.stepState (chanOfBool τ b).1 (chanOfBool τ b).2 (chanOfBool_ne τ b) hm) l)
    (s t : LatticeState N) (l : List Bool) (hP : P s l)
    (ht : (boolsToWalk τ P h1 h2 s l hP).1 = t) :
    castBoolsToWalk τ P h1 h2 s t l hP ht =
      (completePathEquiv τ N s t).symm (ht ▸ (boolsToWalk τ P h1 h2 s l hP).2) := by rfl

/-- `walkToBools` recovers `l` from `castBoolsToWalk`. -/
theorem walkToBools_castBoolsToWalk (τ : Topology) {N : ℕ}
    (P : LatticeState N → List Bool → Prop)
    (h1 : ∀ s b l, P s (b :: l) → 1 ≤ s.q (chanOfBool τ b).1)
    (h2 : ∀ s b l (hm : 1 ≤ s.q (chanOfBool τ b).1), P s (b :: l) →
      P (s.stepState (chanOfBool τ b).1 (chanOfBool τ b).2 (chanOfBool_ne τ b) hm) l)
    (s t : LatticeState N) (l : List Bool) (hP : P s l)
    (ht : (boolsToWalk τ P h1 h2 s l hP).1 = t) :
    walkToBools τ (completePathEquiv τ N s t (castBoolsToWalk τ P h1 h2 s t l hP ht)) = l := by
  rw [castBoolsToWalk_def]; simp only [Equiv.apply_symm_apply]
  subst ht; exact walkToBools_boolsToWalk τ P h1 h2 s l hP

/-- Any pathway `p` whose boolean encoding equals `l` agrees with `castBoolsToWalk` on `l`. -/
theorem castBoolsToWalk_eq (τ : Topology) {N : ℕ}
    (P : LatticeState N → List Bool → Prop)
    (h1 : ∀ s b l, P s (b :: l) → 1 ≤ s.q (chanOfBool τ b).1)
    (h2 : ∀ s b l (hm : 1 ≤ s.q (chanOfBool τ b).1), P s (b :: l) →
      P (s.stepState (chanOfBool τ b).1 (chanOfBool τ b).2 (chanOfBool_ne τ b) hm) l)
    {s t : LatticeState N} (p : CompletePath τ N s t) (l : List Bool) (hP : P s l)
    (ht : (boolsToWalk τ P h1 h2 s l hP).1 = t)
    (hl : l = walkToBools τ (completePathEquiv τ N s t p)) :
    castBoolsToWalk τ P h1 h2 s t l hP ht = p := by
  have hwb : walkToBools τ (boolsToWalk τ P h1 h2 s l hP).2 =
      walkToBools τ (completePathEquiv τ N s t p) :=
    (walkToBools_boolsToWalk τ P h1 h2 s l hP).trans hl
  have hsig := walkToBools_inj_aux τ s (boolsToWalk τ P h1 h2 s l hP).2
    (completePathEquiv τ N s t p) hwb
  obtain ⟨ht', hpheq⟩ := Sigma.mk.inj_iff.mp hsig
  rcases ht' with rfl
  exact congrArg (completePathEquiv τ N s _).symm (eq_of_heq hpheq)

/-- Lift an equality of sigma walks into the subtype-indexed sigma of `CompletePath`s. -/
theorem sigma_walk_eq {τ : Topology} {N : ℕ} {s : LatticeState N}
    {Q : LatticeState N → Prop} {t₁ t₂ : LatticeState N}
    {ht₁ : Q t₁} {ht₂ : Q t₂}
    {p₁ : TauCeti.ArrowWalk (topologicalDecayDigraph τ N).AdjHom s t₁}
    {p₂ : TauCeti.ArrowWalk (topologicalDecayDigraph τ N).AdjHom s t₂}
    (hsig : (⟨t₁, p₁⟩ :
        Σ t, TauCeti.ArrowWalk (topologicalDecayDigraph τ N).AdjHom s t) = ⟨t₂, p₂⟩) :
    (⟨⟨t₁, ht₁⟩, (completePathEquiv τ N s t₁).symm p₁⟩ :
      Σ t : { q : LatticeState N // Q q }, CompletePath τ N s t.1) =
      ⟨⟨t₂, ht₂⟩, (completePathEquiv τ N s t₂).symm p₂⟩ := by
  obtain ⟨rfl, hp⟩ := Sigma.mk.inj_iff.mp hsig
  obtain rfl : p₁ = p₂ := eq_of_heq hp; rfl

/-- Count of `true` in `[]` is `0`. -/
theorem count_true_nil : ([] : List Bool).count true = 0 := rfl
/-- Count of `false` in `[]` is `0`. -/
theorem count_false_nil : ([] : List Bool).count false = 0 := rfl
/-- Count of `true` in `true :: l` is `l.count true + 1`. -/
theorem count_true_cons_true (l : List Bool) :
    (true :: l).count true = l.count true + 1 := by simp
/-- Count of `true` in `false :: l` is `l.count true`. -/
theorem count_true_cons_false (l : List Bool) :
    (false :: l).count true = l.count true := by simp
/-- Count of `false` in `true :: l` is `l.count false`. -/
theorem count_false_cons_true (l : List Bool) :
    (true :: l).count false = l.count false := by simp
/-- Count of `false` in `false :: l` is `l.count false + 1`. -/
theorem count_false_cons_false (l : List Bool) :
    (false :: l).count false = l.count false + 1 := by simp

/-- The counts of `true` and `false` in any `List Bool` sum to its length. -/
theorem count_true_add_count_false (l : List Bool) :
    l.count true + l.count false = l.length := by
  induction l with
  | nil => simp
  | cons b tl ih =>
    cases b <;>
      simp only [count_true_cons_true, count_true_cons_false, count_false_cons_true,
        count_false_cons_false, List.length_cons] <;> omega

/-- Number of `true` indices `i : Fin n` in a length-`n` `List Bool` equals `l.count true`. -/
theorem card_filter_fin_list (l : List Bool) :
    ∀ (n : ℕ) (hn : l.length = n),
      (Finset.univ.filter fun i : Fin n ↦ l[i.1]'(Nat.lt_of_lt_of_eq i.2 hn.symm) = true).card =
        l.count true := by
  induction l with
  | nil => intro n hn; subst hn; simp
  | cons b tl ih =>
    intro n hn; cases n with
    | zero => simp at hn
    | succ m =>
      have hm : tl.length = m := by simpa using hn
      rw [Finset.card_filter, Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      rw [← Finset.card_filter, ih m hm]
      cases b <;>
        simp only [count_true_cons_true, count_true_cons_false, Bool.false_eq_true, ↓reduceIte] <;>
        omega

/-- Number of `true` entries in `List.ofFn (fun i : Fin N ↦ decide (i ∈ s))` equals `s.card`. -/
theorem count_true_ofFn_decide {N : ℕ} (s : Finset (Fin N)) :
    (List.ofFn fun i : Fin N ↦ decide (i ∈ s)).count true = s.card := by
  have hcard := card_filter_fin_list (List.ofFn fun i : Fin N ↦ decide (i ∈ s)) N List.length_ofFn
  have hfilt :
      (Finset.univ.filter fun i : Fin N ↦
        (List.ofFn fun j : Fin N ↦ decide (j ∈ s))[i.1]'(
          Nat.lt_of_lt_of_eq i.2 List.length_ofFn.symm) = true) = s := by
    ext i; simp
  rw [hfilt] at hcard; exact hcard.symm

/-- Number of `false` entries in `List.ofFn (fun i : Fin N ↦ decide (i ∈ s))` equals
`N - s.card`. -/
theorem count_false_ofFn_decide {N : ℕ} (s : Finset (Fin N)) :
    (List.ofFn fun i : Fin N ↦ decide (i ∈ s)).count false = N - s.card := by
  have hsum := count_true_add_count_false (List.ofFn fun i : Fin N ↦ decide (i ∈ s))
  have hlen : (List.ofFn fun i : Fin N ↦ decide (i ∈ s)).length = N := List.length_ofFn
  rw [count_true_ofFn_decide s, hlen] at hsum; omega

/-- Indicator boolean list of a finite subset `s : Finset (Fin N)`. -/
def finsetPathInvList {N : ℕ} (s : Finset (Fin N)) : List Bool :=
  List.ofFn fun i : Fin N ↦ decide (i ∈ s)

/-- Definitional unfolding of `finsetPathInvList`. -/
lemma finsetPathInvList_def {N : ℕ} (s : Finset (Fin N)) :
    finsetPathInvList s = List.ofFn fun i : Fin N ↦ decide (i ∈ s) := by rfl

/-- Length of `finsetPathInvList s` equals `N`. -/
@[simp] theorem finsetPathInvList_length {N : ℕ} (s : Finset (Fin N)) :
    (finsetPathInvList s).length = N := by
  rw [finsetPathInvList_def, List.length_ofFn]

/-- Number of `true` entries in `finsetPathInvList s` equals `s.card`. -/
@[simp] theorem finsetPathInvList_count_true {N : ℕ} (s : Finset (Fin N)) :
    (finsetPathInvList s).count true = s.card := by
  rw [finsetPathInvList_def]; exact count_true_ofFn_decide s

/-- Number of `false` entries in `finsetPathInvList s` equals `N - s.card`. -/
@[simp] theorem finsetPathInvList_count_false {N : ℕ} (s : Finset (Fin N)) :
    (finsetPathInvList s).count false = N - s.card := by
  rw [finsetPathInvList_def]; exact count_false_ofFn_decide s

/-- Membership indicator recovery: `finsetPathInvList` of the `true`-filtered index set of `l`
reconstructs `l`. -/
theorem finsetPathInvList_filter {N : ℕ} {l : List Bool} (hlen : l.length = N) :
    finsetPathInvList
      (Finset.univ.filter fun j : Fin N ↦ l[j.1]'(Nat.lt_of_lt_of_eq j.2 hlen.symm) = true) =
      l := by
  rw [finsetPathInvList_def]
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, Finset.mem_filter, Finset.mem_univ, true_and]
    cases l[i] <;> rfl

/-- Generic equivalence between `CompletePath τ N s₀ t₀` and `k`-element subsets of `Fin N`,
parameterized by an invariant `P` and length/count hypotheses. -/
def finsetPathEquiv (τ : Topology) {N : ℕ} (P : LatticeState N → List Bool → Prop)
    (h1 : ∀ s b l, P s (b :: l) → 1 ≤ s.q (chanOfBool τ b).1)
    (h2 : ∀ s b l (hm : 1 ≤ s.q (chanOfBool τ b).1), P s (b :: l) →
      P (s.stepState (chanOfBool τ b).1 (chanOfBool τ b).2 (chanOfBool_ne τ b) hm) l)
    (s₀ t₀ : LatticeState N) (k : ℕ)
    (hlen : ∀ p : CompletePath τ N s₀ t₀,
      (walkToBools τ (completePathEquiv τ N s₀ t₀ p)).length = N)
    (hcnt : ∀ p : CompletePath τ N s₀ t₀,
      (walkToBools τ (completePathEquiv τ N s₀ t₀ p)).count true = k)
    (hval : ∀ s : { s : Finset (Fin N) // s.card = k }, P s₀ (finsetPathInvList s.1))
    (htgt : ∀ s : { s : Finset (Fin N) // s.card = k },
      (boolsToWalk τ P h1 h2 s₀ (finsetPathInvList s.1) (hval s)).1 = t₀) :
    CompletePath τ N s₀ t₀ ≃ { s : Finset (Fin N) // s.card = k } where
  toFun p :=
    ⟨Finset.univ.filter fun i : Fin N ↦
        (walkToBools τ (completePathEquiv τ N s₀ t₀ p))[i.1]'(
          Nat.lt_of_lt_of_eq i.2 (hlen p).symm) = true, by
      rw [card_filter_fin_list _ N (hlen p)]; exact hcnt p⟩
  invFun s := castBoolsToWalk τ P h1 h2 s₀ t₀ (finsetPathInvList s.1) (hval s) (htgt s)
  left_inv p :=
    castBoolsToWalk_eq τ P h1 h2 p _ (hval _) (htgt _) (finsetPathInvList_filter (hlen p))
  right_inv s := by
    ext i
    have hw := walkToBools_castBoolsToWalk τ P h1 h2 s₀ t₀ (finsetPathInvList s.1)
      (hval s) (htgt s)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [hw]
    simp only [finsetPathInvList_def, List.getElem_ofFn, decide_eq_true_eq]

/-- Forward application of `finsetPathEquiv`. -/
@[simp] theorem finsetPathEquiv_apply (τ : Topology) {N : ℕ}
    (P : LatticeState N → List Bool → Prop)
    (h1 : ∀ s b l, P s (b :: l) → 1 ≤ s.q (chanOfBool τ b).1)
    (h2 : ∀ s b l (hm : 1 ≤ s.q (chanOfBool τ b).1), P s (b :: l) →
      P (s.stepState (chanOfBool τ b).1 (chanOfBool τ b).2 (chanOfBool_ne τ b) hm) l)
    (s₀ t₀ : LatticeState N) (k : ℕ)
    (hlen : ∀ p : CompletePath τ N s₀ t₀,
      (walkToBools τ (completePathEquiv τ N s₀ t₀ p)).length = N)
    (hcnt : ∀ p : CompletePath τ N s₀ t₀,
      (walkToBools τ (completePathEquiv τ N s₀ t₀ p)).count true = k)
    (hval : ∀ s : { s : Finset (Fin N) // s.card = k }, P s₀ (finsetPathInvList s.1))
    (htgt : ∀ s : { s : Finset (Fin N) // s.card = k },
      (boolsToWalk τ P h1 h2 s₀ (finsetPathInvList s.1) (hval s)).1 = t₀)
    (p : CompletePath τ N s₀ t₀) :
    (finsetPathEquiv τ P h1 h2 s₀ t₀ k hlen hcnt hval htgt p).1 =
      Finset.univ.filter fun i : Fin N ↦
        (walkToBools τ (completePathEquiv τ N s₀ t₀ p))[i.1]'(
          Nat.lt_of_lt_of_eq i.2 (hlen p).symm) = true := by rfl

/-- Inverse application of `finsetPathEquiv`. -/
@[simp] theorem finsetPathEquiv_symm_apply (τ : Topology) {N : ℕ}
    (P : LatticeState N → List Bool → Prop)
    (h1 : ∀ s b l, P s (b :: l) → 1 ≤ s.q (chanOfBool τ b).1)
    (h2 : ∀ s b l (hm : 1 ≤ s.q (chanOfBool τ b).1), P s (b :: l) →
      P (s.stepState (chanOfBool τ b).1 (chanOfBool τ b).2 (chanOfBool_ne τ b) hm) l)
    (s₀ t₀ : LatticeState N) (k : ℕ)
    (hlen : ∀ p : CompletePath τ N s₀ t₀,
      (walkToBools τ (completePathEquiv τ N s₀ t₀ p)).length = N)
    (hcnt : ∀ p : CompletePath τ N s₀ t₀,
      (walkToBools τ (completePathEquiv τ N s₀ t₀ p)).count true = k)
    (hval : ∀ s : { s : Finset (Fin N) // s.card = k }, P s₀ (finsetPathInvList s.1))
    (htgt : ∀ s : { s : Finset (Fin N) // s.card = k },
      (boolsToWalk τ P h1 h2 s₀ (finsetPathInvList s.1) (hval s)).1 = t₀)
    (s : { s : Finset (Fin N) // s.card = k }) :
    (finsetPathEquiv τ P h1 h2 s₀ t₀ k hlen hcnt hval htgt).symm s =
      castBoolsToWalk τ P h1 h2 s₀ t₀ (finsetPathInvList s.1) (hval s) (htgt s) := by rfl

end

end Papers.arxiv_2608_22664
