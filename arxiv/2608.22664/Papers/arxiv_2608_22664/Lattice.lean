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

public import PaperLib.Combinatorics.Digraph.DepthLeveled
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SU(3) Triangular Occupation Lattice, Decay Topologies, and Uniform Depth Leveling

This module formalizes the occupation-state lattice, dipole-allowed three-level emission
topologies, bosonic-enhanced transition rates, uniform depth functions, acyclicity, and
structural fingerprints for cooperative decay of $N$ identical three-level atoms on the
symmetric $\mathrm{SU}(3)$ weight triangle, under standard Lean axioms.

1. **Triangular occupation lattice (`LatticeState`)**:
   occupation triples `q : Fin 3 → ℕ` summing to `N`, computable `Fintype` enumeration via
   `Fin 3 → Fin (N + 1)`, canonical boundary/initial states (`topState`, `groundState`,
   `darkState`, `veeInitialState`), and `card_latticeState` via `triangleEquiv`.
2. **Dipole-allowed topologies and bosonic-enhanced edge rates**:
   `Topology` (`.ladder`, `.lambda`, `.vee`), `Topology.channels`, bosonic-enhanced rates
   `channelRate Γ m n s = Γ n m * s.q m * (s.q n + 1)`, step/predecessor operators
   `stepState` and `predState` with full inverse/injectivity API, directed decay graphs
   `channelDigraph`, `topologicalDecayDigraph`, and `decayDigraph`, and per-channel edge count
   `card_channelEdges` (`N * (N + 1) / 2` edges per open channel, `N * (N + 1)` total).
3. **Linear depth functions and uniform leveling**:
   `linearDepth c`, unit-descent `linearDepth_stepState`, `isUniformlyLeveled_linearDepth_iff`
   for `N ≥ 1`, canonical depth weights `depthWeights` and `topologyDepth`, universal uniform
   leveling `isUniformlyLeveled_topologicalDecayDigraph`, and acyclicity
   (`isAcyclic_topologicalDecayDigraph`, `isAcyclic_decayDigraph`).
4. **Total exit rates, absorbing manifolds, sources, and stationary kernels**:
   `totalExitRate`, explicit formulas and absorbing-state characterizations (`1` for Ladder and
   Vee at `(0, 0, N)`, `N + 1` for Lambda along `q₁ = 0`), source characterizations (`(N, 0, 0)`
   for Ladder and Lambda, `q₃ = 0` for Vee), and generator stationary kernel dimensions.

## Main declarations

- `LatticeState`, `LatticeState.q1`, `LatticeState.q2`, `LatticeState.q3`,
  `LatticeState.topState`, `LatticeState.groundState`, `LatticeState.darkState`,
  `LatticeState.veeInitialState`, `triangleEquiv`, `card_latticeState`
- `Topology`, `Topology.channels`, `channelRate`, `LatticeState.stepState`,
  `LatticeState.predState`, `predState_stepState`, `stepState_predState`,
  `stepState_inj_channel`, `stepState_inj_state`, `channelDigraph`,
  `topologicalDecayDigraph`, `decayDigraph`, `decayDigraph_le_topologicalDecayDigraph`,
  `card_channelActiveStates`, `card_channelEdges`, `arcCount_topologicalDecayDigraph`
- `linearDepth`, `linearDepth_stepState`, `isUniformlyLeveled_linearDepth_iff`,
  `depthWeights`, `topologyDepth`, `topologyDepth_ladder`, `topologyDepth_lambda`,
  `topologyDepth_vee`, `isUniformlyLeveled_topologicalDecayDigraph`,
  `isUniformlyLeveled_decayDigraph`, `isAcyclic_topologicalDecayDigraph`,
  `isAcyclic_decayDigraph`
- `totalExitRate`, `totalExitRate_ladder`, `totalExitRate_lambda`, `totalExitRate_vee`,
  `totalExitRate_ladder_eq_zero_iff`, `totalExitRate_lambda_eq_zero_iff`,
  `totalExitRate_vee_eq_zero_iff`, `card_absorbing_ladder`, `card_absorbing_lambda`,
  `card_absorbing_vee`, `isSource_topologicalDecayDigraph_ladder_iff`,
  `isSource_topologicalDecayDigraph_lambda_iff`, `isSource_topologicalDecayDigraph_vee_iff`

## Source correspondence

- `TREF_SU3_Ariunbold_Vaidy_Arxiv.tex` (`arXiv:2608.22664v1`):
  - Section 2.1: `LatticeState`, `triangleEquiv`,
    `card_latticeState`.
  - Section 2.1: `Topology`,
    `Topology.channels`, `channelRate`, `LatticeState.stepState`, `LatticeState.predState`,
    `topologicalDecayDigraph`, `decayDigraph`, `card_channelActiveStates`, `card_channelEdges`.
  - Section 2.2 & 2.6:
    `linearDepth`, `linearDepth_stepState`, `isUniformlyLeveled_linearDepth_iff`,
    `depthWeights`, `topologyDepth`, `isUniformlyLeveled_topologicalDecayDigraph`,
    `isAcyclic_topologicalDecayDigraph`, `isAcyclic_decayDigraph`.
  - Section 2.7 & Table 1:
    `totalExitRate`, `totalExitRate_ladder_eq_zero_iff`, `totalExitRate_lambda_eq_zero_iff`,
    `totalExitRate_vee_eq_zero_iff`, `card_absorbing_ladder`, `card_absorbing_lambda`,
    `card_absorbing_vee`, `isSource_topologicalDecayDigraph_ladder_iff`,
    `isSource_topologicalDecayDigraph_lambda_iff`, `isSource_topologicalDecayDigraph_vee_iff`,
    and generator stationary kernel dimensions.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2608_22664

/-! ### Section 1: SU(3) Triangular Occupation Lattice -/

section LatticeStates

/-- Occupation-number state `(q₁, q₂, q₃)` of `N` three-level atoms on the symmetric
$\mathrm{SU}(3)$ weight triangle, satisfying `q 0 + q 1 + q 2 = N`. -/
@[ext]
structure LatticeState (N : ℕ) where
  /-- Level occupation numbers indexed by `Fin 3` (levels `1`, `2`, `3`). -/
  q : Fin 3 → ℕ
  /-- Conservation of total atom number `q₁ + q₂ + q₃ = N`. -/
  sum_eq : q 0 + q 1 + q 2 = N
  deriving DecidableEq

/-- Computable `Fintype` instance on `LatticeState N` via `Fin 3 → Fin (N + 1)`. -/
instance (N : ℕ) : Fintype (LatticeState N) :=
  Fintype.ofEquiv { f : Fin 3 → Fin (N + 1) // (f 0).1 + (f 1).1 + (f 2).1 = N }
    { toFun := fun f ↦ ⟨fun i ↦ (f.1 i).1, f.2⟩
      invFun := fun s ↦
        ⟨fun i ↦ ⟨s.q i, by
          have h := s.sum_eq
          rcases i with ⟨_ | _ | _ | _, _⟩ <;>
            [change s.q 0 < N + 1; change s.q 1 < N + 1; change s.q 2 < N + 1; omega] <;>
            omega⟩, s.sum_eq⟩
      left_inv := fun f ↦ by ext i; rfl
      right_inv := fun s ↦ by ext i; rfl }

namespace LatticeState

variable {N : ℕ}

/-- Every level occupation `s.q i` is at most the total atom number `N`. -/
theorem q_le (s : LatticeState N) (i : Fin 3) : s.q i ≤ N := by
  have h := s.sum_eq
  rcases i with ⟨_ | _ | _ | _, _⟩ <;>
    [change s.q 0 ≤ N; change s.q 1 ≤ N; change s.q 2 ≤ N; omega] <;> omega

/-- The sum of occupation numbers over `Fin 3` equals `N`. -/
theorem sum_q (s : LatticeState N) : ∑ i : Fin 3, s.q i = N := by
  rw [Fin.sum_univ_three]; exact s.sum_eq

/-- Occupation number `q₁ = s.q 0` of the highest internal level. -/
def q1 (s : LatticeState N) : ℕ := s.q 0
/-- Definitional unfolding of `LatticeState.q1`. -/
lemma q1_def (s : LatticeState N) : s.q1 = s.q 0 := rfl
/-- Evaluation of `LatticeState.q1` as `s.q 0`. -/
@[simp] theorem q1_apply (s : LatticeState N) : s.q1 = s.q 0 := rfl

/-- Occupation number `q₂ = s.q 1` of the intermediate internal level. -/
def q2 (s : LatticeState N) : ℕ := s.q 1
/-- Definitional unfolding of `LatticeState.q2`. -/
lemma q2_def (s : LatticeState N) : s.q2 = s.q 1 := rfl
/-- Evaluation of `LatticeState.q2` as `s.q 1`. -/
@[simp] theorem q2_apply (s : LatticeState N) : s.q2 = s.q 1 := rfl

/-- Occupation number `q₃ = s.q 2` of the lowest internal level. -/
def q3 (s : LatticeState N) : ℕ := s.q 2
/-- Definitional unfolding of `LatticeState.q3`. -/
lemma q3_def (s : LatticeState N) : s.q3 = s.q 2 := rfl
/-- Evaluation of `LatticeState.q3` as `s.q 2`. -/
@[simp] theorem q3_apply (s : LatticeState N) : s.q3 = s.q 2 := rfl

/-- Fully excited state `(N, 0, 0)` at the apex of the $\mathrm{SU}(3)$ triangle. -/
def topState (N : ℕ) : LatticeState N where
  q := ![N, 0, 0]
  sum_eq := rfl
/-- Definitional unfolding of `LatticeState.topState`. -/
lemma topState_def (N : ℕ) : topState N = ⟨![N, 0, 0], rfl⟩ := rfl
/-- Occupation `q₁` of `topState N` equals `N`. -/
@[simp] theorem topState_q_zero (N : ℕ) : (topState N).q 0 = N := rfl
/-- Occupation `q₂` of `topState N` equals `0`. -/
@[simp] theorem topState_q_one (N : ℕ) : (topState N).q 1 = 0 := rfl
/-- Occupation `q₃` of `topState N` equals `0`. -/
@[simp] theorem topState_q_two (N : ℕ) : (topState N).q 2 = 0 := rfl

/-- A state equals `topState N` if and only if both lower levels are empty (`q₂ = 0` and
`q₃ = 0`). -/
theorem eq_topState_iff (s : LatticeState N) : s = topState N ↔ s.q 1 = 0 ∧ s.q 2 = 0 := by
  refine ⟨fun h ↦ by subst h; simp, fun ⟨h1, h2⟩ ↦ ?_⟩
  ext i; have hsum := s.sum_eq
  rcases i with ⟨_ | _ | _ | _, _⟩ <;>
    [change s.q 0 = N; change s.q 1 = 0; change s.q 2 = 0; omega] <;> omega

/-- Collective ground state `(0, 0, N)` at the bottom-right vertex of the triangle. -/
def groundState (N : ℕ) : LatticeState N where
  q := ![0, 0, N]
  sum_eq := Nat.zero_add N
/-- Definitional unfolding of `LatticeState.groundState`. -/
lemma groundState_def (N : ℕ) : groundState N = ⟨![0, 0, N], Nat.zero_add N⟩ := rfl
/-- Occupation `q₁` of `groundState N` equals `0`. -/
@[simp] theorem groundState_q_zero (N : ℕ) : (groundState N).q 0 = 0 := rfl
/-- Occupation `q₂` of `groundState N` equals `0`. -/
@[simp] theorem groundState_q_one (N : ℕ) : (groundState N).q 1 = 0 := rfl
/-- Occupation `q₃` of `groundState N` equals `N`. -/
@[simp] theorem groundState_q_two (N : ℕ) : (groundState N).q 2 = N := rfl

/-- A state equals `groundState N` if and only if both upper levels are empty (`q₁ = 0` and
`q₂ = 0`). -/
theorem eq_groundState_iff (s : LatticeState N) :
    s = groundState N ↔ s.q 0 = 0 ∧ s.q 1 = 0 := by
  refine ⟨fun h ↦ by subst h; simp, fun ⟨h0, h1⟩ ↦ ?_⟩
  ext i; have hsum := s.sum_eq
  rcases i with ⟨_ | _ | _ | _, _⟩ <;>
    [change s.q 0 = 0; change s.q 1 = 0; change s.q 2 = N; omega] <;> omega

/-- Dark-manifold state `(0, k, N - k)` along the `q₁ = 0` boundary edge for `k ≤ N`. -/
def darkState (N k : ℕ) (hk : k ≤ N) : LatticeState N where
  q := ![0, k, N - k]
  sum_eq := by dsimp; omega
/-- Definitional unfolding of `LatticeState.darkState`. -/
lemma darkState_def (N k : ℕ) (hk : k ≤ N) :
    darkState N k hk = ⟨![0, k, N - k], by dsimp; omega⟩ := rfl
/-- Occupation `q₁` of `darkState N k hk` equals `0`. -/
@[simp] theorem darkState_q_zero (N k : ℕ) (hk : k ≤ N) : (darkState N k hk).q 0 = 0 := rfl
/-- Occupation `q₂` of `darkState N k hk` equals `k`. -/
@[simp] theorem darkState_q_one (N k : ℕ) (hk : k ≤ N) : (darkState N k hk).q 1 = k := rfl
/-- Occupation `q₃` of `darkState N k hk` equals `N - k`. -/
@[simp] theorem darkState_q_two (N k : ℕ) (hk : k ≤ N) : (darkState N k hk).q 2 = N - k := rfl

/-- Initial state `(a, b, 0)` on the upper boundary edge `q₃ = 0` for `a + b = N`. -/
def veeInitialState {N : ℕ} (a b : ℕ) (hab : a + b = N) : LatticeState N where
  q := ![a, b, 0]
  sum_eq := hab
/-- Definitional unfolding of `LatticeState.veeInitialState`. -/
lemma veeInitialState_def {N : ℕ} (a b : ℕ) (hab : a + b = N) :
    veeInitialState a b hab = ⟨![a, b, 0], hab⟩ := rfl
/-- Occupation `q₁` of `veeInitialState a b hab` equals `a`. -/
@[simp] theorem veeInitialState_q_zero {N : ℕ} (a b : ℕ) (hab : a + b = N) :
    (veeInitialState a b hab).q 0 = a := rfl
/-- Occupation `q₂` of `veeInitialState a b hab` equals `b`. -/
@[simp] theorem veeInitialState_q_one {N : ℕ} (a b : ℕ) (hab : a + b = N) :
    (veeInitialState a b hab).q 1 = b := rfl
/-- Occupation `q₃` of `veeInitialState a b hab` equals `0`. -/
@[simp] theorem veeInitialState_q_two {N : ℕ} (a b : ℕ) (hab : a + b = N) :
    (veeInitialState a b hab).q 2 = 0 := rfl

end LatticeState

/-- Explicit bijection between `LatticeState N` and the triangular dependent sigma type
`Σ a : Fin (N + 1), Fin (N - a.1 + 1)` recording `(q₁, q₂)`. -/
def triangleEquiv (N : ℕ) : LatticeState N ≃ Σ a : Fin (N + 1), Fin (N - a.1 + 1) where
  toFun s := ⟨⟨s.q 0, by have := s.sum_eq; omega⟩, ⟨s.q 1, by dsimp; have := s.sum_eq; omega⟩⟩
  invFun p :=
    { q := ![p.1.1, p.2.1, N - p.1.1 - p.2.1]
      sum_eq := by
        have ha : p.1.1 ≤ N := Nat.lt_succ_iff.mp p.1.2
        have hb : p.2.1 ≤ N - p.1.1 := Nat.lt_succ_iff.mp p.2.2
        dsimp; omega }
  left_inv s := by
    ext i; have hsum := s.sum_eq
    rcases i with ⟨_ | _ | _ | _, _⟩ <;> [rfl; rfl; (dsimp; omega); omega]
  right_inv p := by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

/-- Definitional unfolding of `triangleEquiv`. -/
lemma triangleEquiv_def (N : ℕ) :
    triangleEquiv N =
      { toFun := fun s ↦
          ⟨⟨s.q 0, by have := s.sum_eq; omega⟩, ⟨s.q 1, by dsimp; have := s.sum_eq; omega⟩⟩
        invFun := fun p ↦
          { q := ![p.1.1, p.2.1, N - p.1.1 - p.2.1]
            sum_eq := by
              have ha := Nat.lt_succ_iff.mp p.1.2; have hb := Nat.lt_succ_iff.mp p.2.2
              dsimp; omega }
        left_inv := fun s ↦ by
          ext i; have hsum := s.sum_eq
          rcases i with ⟨_ | _ | _ | _, _⟩ <;> [rfl; rfl; (dsimp; omega); omega]
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl } := rfl

/-- First coordinate `(triangleEquiv N s).1` equals `s.q 0`. -/
@[simp] theorem triangleEquiv_apply_fst (N : ℕ) (s : LatticeState N) :
    ((triangleEquiv N s).1 : ℕ) = s.q 0 := rfl
/-- Second coordinate `(triangleEquiv N s).2` equals `s.q 1`. -/
@[simp] theorem triangleEquiv_apply_snd (N : ℕ) (s : LatticeState N) :
    ((triangleEquiv N s).2 : ℕ) = s.q 1 := rfl
/-- First occupation coordinate of `(triangleEquiv N).symm p`. -/
@[simp] theorem triangleEquiv_symm_apply_q_zero (N : ℕ)
    (p : Σ a : Fin (N + 1), Fin (N - a.1 + 1)) : ((triangleEquiv N).symm p).q 0 = p.1.1 := rfl
/-- Second occupation coordinate of `(triangleEquiv N).symm p`. -/
@[simp] theorem triangleEquiv_symm_apply_q_one (N : ℕ)
    (p : Σ a : Fin (N + 1), Fin (N - a.1 + 1)) : ((triangleEquiv N).symm p).q 1 = p.2.1 := rfl
/-- Third occupation coordinate of `(triangleEquiv N).symm p`. -/
@[simp] theorem triangleEquiv_symm_apply_q_two (N : ℕ)
    (p : Σ a : Fin (N + 1), Fin (N - a.1 + 1)) :
    ((triangleEquiv N).symm p).q 2 = N - p.1.1 - p.2.1 := rfl

private theorem two_mul_triangle_div_two (N : ℕ) :
    N * (N + 1) / 2 + N * (N + 1) / 2 = N * (N + 1) := by
  rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h : (k + k) * (k + k + 1) = 2 * (k * (k + k + 1)) := by ring
    rw [h, Nat.mul_div_right _ (by decide)]; ring
  · have h : (2 * k + 1) * (2 * k + 1 + 1) = 2 * ((2 * k + 1) * (k + 1)) := by ring
    rw [h, Nat.mul_div_right _ (by decide)]; ring

/-- The number of occupation states on the `N`-atom $\mathrm{SU}(3)$ triangular lattice equals
`D_N = (N + 1) * (N + 2) / 2`. -/
theorem card_latticeState (N : ℕ) :
    Fintype.card (LatticeState N) = (N + 1) * (N + 2) / 2 := by
  rw [Fintype.card_congr (triangleEquiv N), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun a ↦ N - a + 1) (N + 1)]
  have href := Finset.sum_range_reflect (fun k ↦ k + 1) (N + 1)
  simp only [Nat.add_sub_cancel] at href
  rw [href, Finset.sum_add_distrib, Finset.sum_range_id, Finset.sum_const,
    Finset.card_range, smul_eq_mul, mul_one]
  simp only [Nat.add_sub_cancel]
  have h1 := two_mul_triangle_div_two N
  have h2 := two_mul_triangle_div_two (N + 1)
  have hcomm : (N + 1) * N = N * (N + 1) := mul_comm _ _
  have hmul : N * (N + 1) + 2 * (N + 1) = (N + 1) * (N + 2) := by ring
  omega

end LatticeStates

/-! ### Section 2: Dipole-Allowed Topologies, Rates, and Decay Digraphs -/

section TopologiesAndRates

/-- The three dipole-allowed three-level emission topologies: Ladder (`1 → 2, 2 → 3`),
Lambda (`1 → 2, 1 → 3`), and Vee (`1 → 3, 2 → 3`). -/
inductive Topology
  | ladder
  | lambda
  | vee
  deriving DecidableEq

/-- Computable `Fintype` instance on `Topology` via `Fin 3`. -/
instance : Fintype Topology :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun | 0 => .ladder | 1 => .lambda | 2 => .vee
      invFun := fun | .ladder => 0 | .lambda => 1 | .vee => 2
      left_inv := fun i ↦ by rcases i with ⟨_ | _ | _ | _, _⟩ <;> [rfl; rfl; rfl; omega]
      right_inv := fun t ↦ by cases t <;> rfl }

namespace Topology

/-- Admissible directed emission channel set `(m, n)` (`m → n`) for each three-level topology. -/
def channels : Topology → Finset (Fin 3 × Fin 3)
  | .ladder => {(0, 1), (1, 2)}
  | .lambda => {(0, 1), (0, 2)}
  | .vee => {(0, 2), (1, 2)}

/-- Definitional unfolding of `Topology.channels`. -/
lemma channels_def (τ : Topology) :
    τ.channels = match τ with
      | .ladder => {(0, 1), (1, 2)}
      | .lambda => {(0, 1), (0, 2)}
      | .vee => {(0, 2), (1, 2)} := by cases τ <;> rfl

/-- Channels of the Ladder configuration (`1 → 2` and `2 → 3`). -/
@[simp] theorem channels_ladder : Topology.ladder.channels = {(0, 1), (1, 2)} := rfl
/-- Channels of the Lambda configuration (`1 → 2` and `1 → 3`). -/
@[simp] theorem channels_lambda : Topology.lambda.channels = {(0, 1), (0, 2)} := rfl
/-- Channels of the Vee configuration (`1 → 3` and `2 → 3`). -/
@[simp] theorem channels_vee : Topology.vee.channels = {(0, 2), (1, 2)} := rfl

/-- Every open emission channel `(m, n)` connects distinct levels `m ≠ n`. -/
theorem ne_of_mem_channels {τ : Topology} {m n : Fin 3} (h : (m, n) ∈ τ.channels) : m ≠ n := by
  cases τ <;> simp only [channels_ladder, channels_lambda, channels_vee, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq] at h <;>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Every open emission channel `(m, n)` steps strictly downward in level index (`m < n`). -/
theorem lt_of_mem_channels {τ : Topology} {m n : Fin 3} (h : (m, n) ∈ τ.channels) : m < n := by
  cases τ <;> simp only [channels_ladder, channels_lambda, channels_vee, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq] at h <;>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Each three-level topology has exactly `2` open emission channels. -/
theorem card_channels (τ : Topology) : τ.channels.card = 2 := by cases τ <;> decide

end Topology

/-- Bosonic-enhanced transition rate `w_{nm}(q) = Γ_{nm} q_m (q_n + 1)` along channel `m → n`
at occupation state `s`, automatically `0` when `s.q m = 0`. -/
def channelRate {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ) (m n : Fin 3) (s : LatticeState N) : ℝ :=
  Γ n m * (s.q m : ℝ) * ((s.q n : ℝ) + 1)

/-- Definitional unfolding of `channelRate`. -/
lemma channelRate_def {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ) (m n : Fin 3) (s : LatticeState N) :
    channelRate Γ m n s = Γ n m * (s.q m : ℝ) * ((s.q n : ℝ) + 1) := rfl

/-- Evaluation of `channelRate Γ m n s`. -/
@[simp] theorem channelRate_apply {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ) (m n : Fin 3)
    (s : LatticeState N) : channelRate Γ m n s = Γ n m * (s.q m : ℝ) * ((s.q n : ℝ) + 1) := rfl

/-- When the emitting level `m` is empty (`s.q m = 0`), `channelRate Γ m n s = 0`. -/
theorem channelRate_eq_zero_of_q_eq_zero {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ)
    {m : Fin 3} (n : Fin 3) {s : LatticeState N} (hm : s.q m = 0) :
    channelRate Γ m n s = 0 := by simp [channelRate_apply, hm]

/-- When `0 ≤ Γ n m`, `channelRate Γ m n s` is nonnegative. -/
theorem channelRate_nonneg {N : ℕ} {Γ : Fin 3 → Fin 3 → ℝ} {m n : Fin 3}
    (hΓ : 0 ≤ Γ n m) (s : LatticeState N) : 0 ≤ channelRate Γ m n s := by
  rw [channelRate_apply]; positivity

/-- When `0 < Γ n m`, `channelRate Γ m n s` is positive if and only if `1 ≤ s.q m`. -/
theorem channelRate_pos_iff {N : ℕ} {Γ : Fin 3 → Fin 3 → ℝ} {m n : Fin 3}
    (hΓ : 0 < Γ n m) (s : LatticeState N) : 0 < channelRate Γ m n s ↔ 1 ≤ s.q m := by
  rw [channelRate_apply]
  have hqn : (0 : ℝ) < (s.q n : ℝ) + 1 := by positivity
  refine ⟨fun h ↦ ?_, fun hm ↦ ?_⟩
  · by_contra! hlt
    have hqm0 : s.q m = 0 := Nat.lt_one_iff.mp hlt
    rw [hqm0, Nat.cast_zero, mul_zero, zero_mul] at h; exact lt_irrefl 0 h
  · have hqm : (0 : ℝ) < (s.q m : ℝ) := Nat.cast_pos.mpr hm; positivity

/-- When `Γ n m ≠ 0`, `channelRate Γ m n s = 0` if and only if `s.q m = 0`. -/
theorem channelRate_eq_zero_iff {N : ℕ} {Γ : Fin 3 → Fin 3 → ℝ} {m n : Fin 3}
    (hΓ : Γ n m ≠ 0) (s : LatticeState N) : channelRate Γ m n s = 0 ↔ s.q m = 0 := by
  rw [channelRate_apply]
  have hqn : (s.q n : ℝ) + 1 ≠ 0 := by positivity
  simp [hΓ, hqn]

namespace LatticeState

variable {N : ℕ}

/-- Target occupation state `q - e_m + e_n` reached by emitting one quantum along channel `m → n`
when `m ≠ n` and `1 ≤ s.q m`. -/
def stepState (s : LatticeState N) (m n : Fin 3) (hmn : m ≠ n) (hm : 1 ≤ s.q m) :
    LatticeState N where
  q i := if i = m then s.q m - 1 else if i = n then s.q n + 1 else s.q i
  sum_eq := by
    have hsum := s.sum_eq
    rcases m with ⟨_ | _ | _ | _, _⟩ <;> rcases n with ⟨_ | _ | _ | _, _⟩ <;>
      simp_all <;> omega

/-- Definitional unfolding of `LatticeState.stepState`. -/
lemma stepState_def (s : LatticeState N) (m n : Fin 3) (hmn : m ≠ n) (hm : 1 ≤ s.q m) :
    s.stepState m n hmn hm =
      ⟨fun i ↦ if i = m then s.q m - 1 else if i = n then s.q n + 1 else s.q i, by
        have hsum := s.sum_eq
        rcases m with ⟨_ | _ | _ | _, _⟩ <;> rcases n with ⟨_ | _ | _ | _, _⟩ <;>
          simp_all <;> omega⟩ := rfl

/-- Emitting-level occupation `(s.stepState m n hmn hm).q m` decreases by `1`. -/
@[simp] theorem stepState_q_self_left (s : LatticeState N) (m n : Fin 3) (hmn : m ≠ n)
    (hm : 1 ≤ s.q m) : (s.stepState m n hmn hm).q m = s.q m - 1 := by simp [stepState_def]

/-- Receiving-level occupation `(s.stepState m n hmn hm).q n` increases by `1`. -/
@[simp] theorem stepState_q_self_right (s : LatticeState N) (m n : Fin 3) (hmn : m ≠ n)
    (hm : 1 ≤ s.q m) : (s.stepState m n hmn hm).q n = s.q n + 1 := by
  simp [stepState_def, hmn.symm]

/-- Spectator-level occupation `(s.stepState m n hmn hm).q i` (`i ≠ m`, `i ≠ n`) is unchanged. -/
@[simp] theorem stepState_q_of_ne (s : LatticeState N) {m n i : Fin 3} (hmn : m ≠ n)
    (hm : 1 ≤ s.q m) (him : i ≠ m) (hin : i ≠ n) :
    (s.stepState m n hmn hm).q i = s.q i := by simp [stepState_def, him, hin]

/-- Receiving level `n` has occupation at least `1` in `s.stepState m n hmn hm`. -/
theorem one_le_q_right_stepState (s : LatticeState N) (m n : Fin 3) (hmn : m ≠ n)
    (hm : 1 ≤ s.q m) : 1 ≤ (s.stepState m n hmn hm).q n := by
  rw [stepState_q_self_right]; exact Nat.le_add_left 1 _

/-- Predecessor occupation state `q + e_m - e_n` from which `s` is reached via channel `m → n`
when `m ≠ n` and `1 ≤ s.q n`. -/
def predState (s : LatticeState N) (m n : Fin 3) (hmn : m ≠ n) (hn : 1 ≤ s.q n) :
    LatticeState N where
  q i := if i = m then s.q m + 1 else if i = n then s.q n - 1 else s.q i
  sum_eq := by
    have hsum := s.sum_eq
    rcases m with ⟨_ | _ | _ | _, _⟩ <;> rcases n with ⟨_ | _ | _ | _, _⟩ <;>
      simp_all <;> omega

/-- Definitional unfolding of `LatticeState.predState`. -/
lemma predState_def (s : LatticeState N) (m n : Fin 3) (hmn : m ≠ n) (hn : 1 ≤ s.q n) :
    s.predState m n hmn hn =
      ⟨fun i ↦ if i = m then s.q m + 1 else if i = n then s.q n - 1 else s.q i, by
        have hsum := s.sum_eq
        rcases m with ⟨_ | _ | _ | _, _⟩ <;> rcases n with ⟨_ | _ | _ | _, _⟩ <;>
          simp_all <;> omega⟩ := rfl

/-- Emitting-level occupation `(s.predState m n hmn hn).q m` increases by `1`. -/
@[simp] theorem predState_q_self_left (s : LatticeState N) (m n : Fin 3) (hmn : m ≠ n)
    (hn : 1 ≤ s.q n) : (s.predState m n hmn hn).q m = s.q m + 1 := by simp [predState_def]

/-- Receiving-level occupation `(s.predState m n hmn hn).q n` decreases by `1`. -/
@[simp] theorem predState_q_self_right (s : LatticeState N) (m n : Fin 3) (hmn : m ≠ n)
    (hn : 1 ≤ s.q n) : (s.predState m n hmn hn).q n = s.q n - 1 := by
  simp [predState_def, hmn.symm]

/-- Spectator-level occupation `(s.predState m n hmn hn).q i` (`i ≠ m`, `i ≠ n`) is unchanged. -/
@[simp] theorem predState_q_of_ne (s : LatticeState N) {m n i : Fin 3} (hmn : m ≠ n)
    (hn : 1 ≤ s.q n) (him : i ≠ m) (hin : i ≠ n) :
    (s.predState m n hmn hn).q i = s.q i := by simp [predState_def, him, hin]

/-- Emitting level `m` has occupation at least `1` in `s.predState m n hmn hn`. -/
theorem one_le_q_left_predState (s : LatticeState N) (m n : Fin 3) (hmn : m ≠ n)
    (hn : 1 ≤ s.q n) : 1 ≤ (s.predState m n hmn hn).q m := by
  rw [predState_q_self_left]; exact Nat.le_add_left 1 _

/-- Applying `predState m n` after `stepState m n` recovers `s`. -/
@[simp] theorem predState_stepState (s : LatticeState N) (m n : Fin 3) (hmn : m ≠ n)
    (hm : 1 ≤ s.q m) :
    (s.stepState m n hmn hm).predState m n hmn (s.one_le_q_right_stepState m n hmn hm) = s := by
  ext i
  by_cases him : i = m
  · subst him; simp; omega
  · by_cases hin : i = n <;> [ (subst hin; simp); simp [him, hin] ]

/-- Applying `stepState m n` after `predState m n` recovers `s`. -/
@[simp] theorem stepState_predState (s : LatticeState N) (m n : Fin 3) (hmn : m ≠ n)
    (hn : 1 ≤ s.q n) :
    (s.predState m n hmn hn).stepState m n hmn (s.one_le_q_left_predState m n hmn hn) = s := by
  ext i
  by_cases him : i = m
  · subst him; simp
  · by_cases hin : i = n <;> [ (subst hin; simp; omega); simp [him, hin] ]

/-- Channel injectivity of `stepState`: stepping from the same state `s` along two channels
produces the same target state only if the two channels coincide. -/
theorem stepState_inj_channel {s : LatticeState N} {m₁ n₁ m₂ n₂ : Fin 3}
    (hmn₁ : m₁ ≠ n₁) (hm₁ : 1 ≤ s.q m₁) (hmn₂ : m₂ ≠ n₂) (hm₂ : 1 ≤ s.q m₂)
    (h : s.stepState m₁ n₁ hmn₁ hm₁ = s.stepState m₂ n₂ hmn₂ hm₂) : m₁ = m₂ ∧ n₁ = n₂ := by
  have hm_eq := congrArg (fun x ↦ x.q m₁) h
  have hn_eq := congrArg (fun x ↦ x.q n₁) h
  have hm : m₁ = m₂ := by
    by_contra hm_ne
    by_cases hmn : m₁ = n₂
    · subst hmn; rw [stepState_q_self_left, stepState_q_self_right] at hm_eq; omega
    · rw [stepState_q_self_left, stepState_q_of_ne _ hmn₂ hm₂ hm_ne hmn] at hm_eq; omega
  refine ⟨hm, ?_⟩; subst hm; by_contra hn_ne
  rw [stepState_q_self_right, stepState_q_of_ne _ hmn₂ hm₂ hmn₁.symm hn_ne] at hn_eq; omega

/-- State injectivity of `stepState`: along a fixed channel `(m, n)`, `stepState` is injective
in the source state `s`. -/
theorem stepState_inj_state {m n : Fin 3} (hmn : m ≠ n) {s₁ s₂ : LatticeState N}
    (hm₁ : 1 ≤ s₁.q m) (hm₂ : 1 ≤ s₂.q m)
    (h : s₁.stepState m n hmn hm₁ = s₂.stepState m n hmn hm₂) : s₁ = s₂ := by
  rw [← s₁.predState_stepState m n hmn hm₁, ← s₂.predState_stepState m n hmn hm₂]; congr 1

end LatticeState

export LatticeState (stepState predState predState_stepState stepState_predState
  stepState_inj_channel stepState_inj_state)

/-- Directed transition graph of a single emission channel `m → n` on `LatticeState N`. -/
def channelDigraph (m n : Fin 3) (N : ℕ) : Digraph (LatticeState N) where
  Adj u v := ∃ hmn : m ≠ n, ∃ hm : 1 ≤ u.q m, v = u.stepState m n hmn hm

/-- Definitional unfolding of `channelDigraph`. -/
lemma channelDigraph_def (m n : Fin 3) (N : ℕ) :
    channelDigraph m n N =
      ⟨fun u v ↦ ∃ hmn : m ≠ n, ∃ hm : 1 ≤ u.q m, v = u.stepState m n hmn hm⟩ := rfl

/-- Adjacency characterization for `channelDigraph`. -/
@[simp, grind =] theorem channelDigraph_adj (m n : Fin 3) (N : ℕ) (u v : LatticeState N) :
    (channelDigraph m n N).Adj u v ↔
      ∃ hmn : m ≠ n, ∃ hm : 1 ≤ u.q m, v = u.stepState m n hmn hm := .rfl

/-- Computable decidability of adjacency in `channelDigraph m n N`. -/
instance (m n : Fin 3) (N : ℕ) : DecidableRel (channelDigraph m n N).Adj := fun u v ↦
  if hmn : m ≠ n then
    if hm : 1 ≤ u.q m then
      decidable_of_iff (v = u.stepState m n hmn hm) ⟨fun h ↦ ⟨hmn, hm, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
    else isFalse fun ⟨_, hm', _⟩ ↦ hm hm'
  else isFalse fun ⟨hmn', _⟩ ↦ hmn hmn'

/-- Distinct channels `(m₁, n₁) ≠ (m₂, n₂)` define disjoint arc relations on `LatticeState N`. -/
theorem disjoint_channelDigraph {m₁ n₁ m₂ n₂ : Fin 3} (hne : (m₁, n₁) ≠ (m₂, n₂)) (N : ℕ) :
    Disjoint (channelDigraph m₁ n₁ N) (channelDigraph m₂ n₂ N) := by
  rw [disjoint_iff]; ext u v
  simp only [Digraph.inf_adj, channelDigraph_adj, Digraph.bot_adj, iff_false, not_and]
  rintro ⟨hmn₁, hm₁, rfl⟩ ⟨hmn₂, hm₂, heq⟩
  obtain ⟨rfl, rfl⟩ := stepState_inj_channel hmn₁ hm₁ hmn₂ hm₂ heq; exact hne rfl

/-- Topological cooperative-decay digraph on `LatticeState N`, containing an arc `u → v`
whenever `v` is reached from `u` along an admissible channel in `τ.channels`. -/
def topologicalDecayDigraph (τ : Topology) (N : ℕ) : Digraph (LatticeState N) where
  Adj u v := ∃ mn ∈ τ.channels, (channelDigraph mn.1 mn.2 N).Adj u v

/-- Definitional unfolding of `topologicalDecayDigraph`. -/
lemma topologicalDecayDigraph_def (τ : Topology) (N : ℕ) :
    topologicalDecayDigraph τ N =
      ⟨fun u v ↦ ∃ mn ∈ τ.channels, (channelDigraph mn.1 mn.2 N).Adj u v⟩ := rfl

/-- Adjacency characterization for `topologicalDecayDigraph`. -/
@[simp, grind =] theorem topologicalDecayDigraph_adj (τ : Topology) (N : ℕ)
    (u v : LatticeState N) :
    (topologicalDecayDigraph τ N).Adj u v ↔
      ∃ mn ∈ τ.channels, ∃ hmn : mn.1 ≠ mn.2, ∃ hm : 1 ≤ u.q mn.1,
        v = u.stepState mn.1 mn.2 hmn hm := .rfl

/-- Computable decidability of adjacency in `topologicalDecayDigraph τ N`. -/
instance (τ : Topology) (N : ℕ) : DecidableRel (topologicalDecayDigraph τ N).Adj := fun u v ↦
  match τ with
  | .ladder => decidable_of_iff
      ((channelDigraph 0 1 N).Adj u v ∨ (channelDigraph 1 2 N).Adj u v) (by simp)
  | .lambda => decidable_of_iff
      ((channelDigraph 0 1 N).Adj u v ∨ (channelDigraph 0 2 N).Adj u v) (by simp)
  | .vee => decidable_of_iff
      ((channelDigraph 0 2 N).Adj u v ∨ (channelDigraph 1 2 N).Adj u v) (by simp)

/-- Rate-weighted cooperative-decay digraph on `LatticeState N`, containing an arc `u → v`
whenever an admissible channel `mn ∈ τ.channels` steps `u` to `v` with positive rate
`0 < channelRate Γ mn.1 mn.2 u`. -/
def decayDigraph (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ) :
    Digraph (LatticeState N) where
  Adj u v := ∃ mn ∈ τ.channels,
    (channelDigraph mn.1 mn.2 N).Adj u v ∧ 0 < channelRate Γ mn.1 mn.2 u

/-- Definitional unfolding of `decayDigraph`. -/
lemma decayDigraph_def (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ) :
    decayDigraph τ Γ N =
      ⟨fun u v ↦ ∃ mn ∈ τ.channels,
        (channelDigraph mn.1 mn.2 N).Adj u v ∧ 0 < channelRate Γ mn.1 mn.2 u⟩ := rfl

/-- Adjacency characterization for `decayDigraph`. -/
@[simp, grind =] theorem decayDigraph_adj (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ)
    (u v : LatticeState N) :
    (decayDigraph τ Γ N).Adj u v ↔
      ∃ mn ∈ τ.channels,
        (∃ hmn : mn.1 ≠ mn.2, ∃ hm : 1 ≤ u.q mn.1, v = u.stepState mn.1 mn.2 hmn hm) ∧
          0 < channelRate Γ mn.1 mn.2 u := .rfl

/-- Adjacency in `decayDigraph τ Γ N` via positivity of the single-atom rate `0 < Γ mn.2 mn.1`. -/
theorem decayDigraph_adj_iff_pos_gamma (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ)
    (u v : LatticeState N) :
    (decayDigraph τ Γ N).Adj u v ↔
      ∃ mn ∈ τ.channels,
        (∃ hmn : mn.1 ≠ mn.2, ∃ hm : 1 ≤ u.q mn.1, v = u.stepState mn.1 mn.2 hmn hm) ∧
          0 < Γ mn.2 mn.1 := by
  rw [decayDigraph_adj]
  refine exists_congr fun mn ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨⟨hmn, hm, rfl⟩, hrate⟩
    refine ⟨⟨hmn, hm, rfl⟩, ?_⟩
    rw [channelRate_apply, mul_assoc] at hrate
    have hpos : (0 : ℝ) < (u.q mn.1 : ℝ) * ((u.q mn.2 : ℝ) + 1) := by
      have hqm : (0 : ℝ) < (u.q mn.1 : ℝ) := Nat.cast_pos.mpr hm; positivity
    exact pos_of_mul_pos_left hrate hpos.le
  · rintro ⟨⟨hmn, hm, rfl⟩, hγ⟩
    exact ⟨⟨hmn, hm, rfl⟩, (channelRate_pos_iff hγ u).mpr hm⟩

/-- The rate-weighted decay digraph `decayDigraph τ Γ N` is always a spanning subdigraph of
`topologicalDecayDigraph τ N`. -/
theorem decayDigraph_le_topologicalDecayDigraph (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    (N : ℕ) : decayDigraph τ Γ N ≤ topologicalDecayDigraph τ N :=
  fun _ _ ⟨mn, hmem, hadj, _⟩ ↦ ⟨mn, hmem, hadj⟩

/-- When every open channel has strictly positive single-atom rate, `decayDigraph τ Γ N` equals
`topologicalDecayDigraph τ N`. -/
theorem decayDigraph_eq_topologicalDecayDigraph_of_pos {τ : Topology} {Γ : Fin 3 → Fin 3 → ℝ}
    (hΓ : ∀ mn ∈ τ.channels, 0 < Γ mn.2 mn.1) (N : ℕ) :
    decayDigraph τ Γ N = topologicalDecayDigraph τ N := by
  ext u v; rw [decayDigraph_adj_iff_pos_gamma, topologicalDecayDigraph_adj]
  exact exists_congr fun mn ↦ ⟨fun ⟨hmem, hadj, _⟩ ↦ ⟨hmem, hadj⟩,
    fun ⟨hmem, hadj⟩ ↦ ⟨hmem, hadj, hΓ mn hmem⟩⟩

private def activeStateEquivSucc (k : ℕ) (m : Fin 3) :
    { s : LatticeState (k + 1) // 1 ≤ s.q m } ≃ LatticeState k where
  toFun s :=
    { q := fun i ↦ if i = m then s.1.q m - 1 else s.1.q i
      sum_eq := by
        have hsum := s.1.sum_eq; have hm := s.2
        rcases m with ⟨_ | _ | _ | _, _⟩ <;> simp_all <;> omega }
  invFun t :=
    ⟨{ q := fun i ↦ if i = m then t.q m + 1 else t.q i
       sum_eq := by
         have hsum := t.sum_eq
         rcases m with ⟨_ | _ | _ | _, _⟩ <;> simp_all <;> omega }, by simp⟩
  left_inv s := by
    ext i; have hm := s.2
    by_cases him : i = m <;> [ (subst him; simp; omega); simp [him] ]
  right_inv t := by
    ext i; by_cases him : i = m <;> [ (subst him; simp); simp [him] ]

/-- The number of lattice states in `LatticeState N` with `1 ≤ s.q m` equals
`N * (N + 1) / 2`. -/
theorem card_channelActiveStates (N : ℕ) (m : Fin 3) :
    Fintype.card { s : LatticeState N // 1 ≤ s.q m } = N * (N + 1) / 2 := by
  cases N with
  | zero =>
    have hempty : IsEmpty { s : LatticeState 0 // 1 ≤ s.q m } :=
      ⟨fun ⟨s, hm⟩ ↦ by have := s.q_le m; omega⟩
    simp
  | succ k => rw [Fintype.card_congr (activeStateEquivSucc k m), card_latticeState]

/-- Each open emission channel `m → n` (`m ≠ n`) contributes `N * (N + 1) / 2` directed edges
on `LatticeState N`. -/
theorem card_channelEdges (N : ℕ) {m n : Fin 3} (hmn : m ≠ n) :
    (channelDigraph m n N).arcCount = N * (N + 1) / 2 := by
  rw [Digraph.arcCount_eq_card_filter, ← Fintype.card_subtype]
  let e : { s : LatticeState N // 1 ≤ s.q m } ≃
      { p : LatticeState N × LatticeState N // (channelDigraph m n N).Adj p.1 p.2 } :=
    { toFun := fun ⟨s, hm⟩ ↦ ⟨(s, s.stepState m n hmn hm), ⟨hmn, hm, rfl⟩⟩
      invFun := fun ⟨p, hp⟩ ↦ ⟨p.1, by obtain ⟨_, hm, _⟩ := hp; exact hm⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, hp⟩ ↦ by
        rcases hp with ⟨_, hm, hv⟩; exact Subtype.ext (Prod.ext rfl hv.symm) }
  rw [← Fintype.card_congr e, card_channelActiveStates]

/-- Every admissible channel `mn ∈ τ.channels` contributes `N * (N + 1) / 2` directed edges. -/
theorem card_channelEdges_of_mem {τ : Topology} {mn : Fin 3 × Fin 3} (hmn : mn ∈ τ.channels)
    (N : ℕ) : (channelDigraph mn.1 mn.2 N).arcCount = N * (N + 1) / 2 :=
  card_channelEdges N (τ.ne_of_mem_channels hmn)

private theorem arcCount_topologicalDecayDigraph_pair {τ : Topology} (N : ℕ) {m₁ n₁ m₂ n₂ : Fin 3}
    (hch : τ.channels = {(m₁, n₁), (m₂, n₂)}) (hne : (m₁, n₁) ≠ (m₂, n₂)) :
    (topologicalDecayDigraph τ N).arcCount = N * (N + 1) := by
  rw [Digraph.arcCount_eq_card_filter]
  have hunion :
      (Finset.univ.filter fun p : LatticeState N × LatticeState N ↦
        (topologicalDecayDigraph τ N).Adj p.1 p.2) =
      (Finset.univ.filter fun p : LatticeState N × LatticeState N ↦
        (channelDigraph m₁ n₁ N).Adj p.1 p.2) ∪
      (Finset.univ.filter fun p : LatticeState N × LatticeState N ↦
        (channelDigraph m₂ n₂ N).Adj p.1 p.2) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rw [topologicalDecayDigraph_def]; dsimp only; rw [hch]
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  have hdisj : Disjoint
      (Finset.univ.filter fun p : LatticeState N × LatticeState N ↦
        (channelDigraph m₁ n₁ N).Adj p.1 p.2)
      (Finset.univ.filter fun p : LatticeState N × LatticeState N ↦
        (channelDigraph m₂ n₂ N).Adj p.1 p.2) := by
    rw [Finset.disjoint_left]; intro p hp₁ hp₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    rcases hp₁ with ⟨hmn₁, hm₁, heq₁⟩; rcases hp₂ with ⟨hmn₂, hm₂, heq₂⟩
    obtain ⟨rfl, rfl⟩ := stepState_inj_channel hmn₁ hm₁ hmn₂ hm₂ (heq₁.symm.trans heq₂)
    exact hne rfl
  rw [hunion, Finset.card_union_of_disjoint hdisj, ← Digraph.arcCount_eq_card_filter,
    ← Digraph.arcCount_eq_card_filter,
    card_channelEdges N (τ.ne_of_mem_channels (hch ▸ Finset.mem_insert_self _ _)),
    card_channelEdges N (τ.ne_of_mem_channels
      (hch ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
    two_mul_triangle_div_two]

/-- The total number of directed edges in `topologicalDecayDigraph τ N` equals `N * (N + 1)`
across all three topologies. -/
theorem arcCount_topologicalDecayDigraph (τ : Topology) (N : ℕ) :
    (topologicalDecayDigraph τ N).arcCount = N * (N + 1) := by
  cases τ with
  | ladder => exact arcCount_topologicalDecayDigraph_pair N rfl (by decide)
  | lambda => exact arcCount_topologicalDecayDigraph_pair N rfl (by decide)
  | vee => exact arcCount_topologicalDecayDigraph_pair N rfl (by decide)

end TopologiesAndRates

/-! ### Section 3: Linear Depth Functions and Uniform Leveling -/

section DepthAndLeveling

/-- Linear depth functional `Φ_c(q) = ∑ i, c i * q i` on `LatticeState N` with weights
`c : Fin 3 → ℕ`. -/
def linearDepth {N : ℕ} (c : Fin 3 → ℕ) (s : LatticeState N) : ℕ :=
  ∑ i : Fin 3, c i * s.q i

/-- Definitional unfolding of `linearDepth`. -/
lemma linearDepth_def {N : ℕ} (c : Fin 3 → ℕ) (s : LatticeState N) :
    linearDepth c s = ∑ i : Fin 3, c i * s.q i := rfl

/-- Evaluation of `linearDepth c s`. -/
@[simp] theorem linearDepth_apply {N : ℕ} (c : Fin 3 → ℕ) (s : LatticeState N) :
    linearDepth c s = ∑ i : Fin 3, c i * s.q i := rfl

/-- Explicit three-term expansion of `linearDepth c s`. -/
theorem linearDepth_eq_add {N : ℕ} (c : Fin 3 → ℕ) (s : LatticeState N) :
    linearDepth c s = c 0 * s.q 0 + c 1 * s.q 1 + c 2 * s.q 2 := by
  rw [linearDepth_apply, Fin.sum_univ_three]

private theorem sum_fin3_split (f : Fin 3 → ℕ) {m n : Fin 3} (hmn : m ≠ n) :
    ∑ i : Fin 3, f i = f m + f n + ∑ i ∈ (Finset.univ.erase m).erase n, f i := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ m),
    ← Finset.add_sum_erase (Finset.univ.erase m) f
      (Finset.mem_erase.mpr ⟨hmn.symm, Finset.mem_univ n⟩), add_assoc]

/-- Stepping along channel `m → n` with `c m = c n + 1` decreases `linearDepth c` by `1`. -/
theorem linearDepth_stepState {N : ℕ} (c : Fin 3 → ℕ) (s : LatticeState N)
    {m n : Fin 3} (hmn : m ≠ n) (hm : 1 ≤ s.q m) (hc : c m = c n + 1) :
    linearDepth c (s.stepState m n hmn hm) + 1 = linearDepth c s := by
  let v := s.stepState m n hmn hm
  have htail : (∑ i ∈ (Finset.univ.erase m).erase n, c i * v.q i) =
      ∑ i ∈ (Finset.univ.erase m).erase n, c i * s.q i :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hi
      rw [LatticeState.stepState_q_of_ne s hmn hm hi.2.1 hi.1]
  rw [linearDepth_apply, linearDepth_apply, sum_fin3_split (fun i ↦ c i * v.q i) hmn,
    sum_fin3_split (fun i ↦ c i * s.q i) hmn, htail]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hm
  have hk1 : k + 1 - 1 = k := rfl
  rw [s.stepState_q_self_left m n hmn hm, s.stepState_q_self_right m n hmn hm, hk, hk1, hc]; ring

/-- For `N ≥ 1`, a linear depth functional `linearDepth c` uniformly levels
`topologicalDecayDigraph τ N` if and only if `c m = c n + 1` for every open channel
`(m, n) ∈ τ.channels`. -/
theorem isUniformlyLeveled_linearDepth_iff {N : ℕ} (hN : N ≥ 1) (τ : Topology)
    (c : Fin 3 → ℕ) :
    (topologicalDecayDigraph τ N).IsUniformlyLeveled (linearDepth c) ↔
      ∀ mn ∈ τ.channels, c mn.1 = c mn.2 + 1 := by
  rw [Digraph.isUniformlyLeveled_iff]
  constructor
  · intro hlev ⟨m, n⟩ hmem
    dsimp only; have hmn : m ≠ n := τ.ne_of_mem_channels hmem
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
    let u : LatticeState (k + 1) :=
      { q := fun i ↦ if i = m then k + 1 else 0
        sum_eq := by rcases m with ⟨_ | _ | _ | _, _⟩ <;> [simp; simp; simp; omega] }
    have hm : 1 ≤ u.q m := by simp only [u, ↓reduceIte]; exact Nat.le_add_left 1 k
    let v : LatticeState (k + 1) := u.stepState m n hmn hm
    have heq := hlev (⟨(m, n), hmem, hmn, hm, rfl⟩ : (topologicalDecayDigraph τ (k + 1)).Adj u v)
    have hu_sum : linearDepth c u = c m * (k + 1) := by
      rw [linearDepth_apply, sum_fin3_split (fun i ↦ c i * u.q i) hmn]; simp [u, hmn.symm]
    have hv_sum : linearDepth c v = c m * k + c n := by
      rw [linearDepth_apply, sum_fin3_split (fun i ↦ c i * v.q i) hmn]
      have hvtail : ∑ i ∈ (Finset.univ.erase m).erase n, c i * v.q i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [Finset.mem_erase, Finset.mem_erase] at hi
          rw [LatticeState.stepState_q_of_ne u hmn hm hi.2.1 hi.1]; dsimp only [u]; simp [hi.2.1]
      have hk1 : k + 1 - 1 = k := rfl
      simp [v, u, hmn.symm, hvtail, hk1]
    rw [hu_sum, hv_sum] at heq
    have hmul : c m * (k + 1) = c m * k + c m := by ring
    omega
  · intro hc u v ⟨mn, hmem, hmn, hm, hv⟩
    subst hv; exact (linearDepth_stepState c u hmn hm (hc mn hmem)).symm

/-- Canonical depth weight vector `c : Fin 3 → ℕ` for each topology (`![2, 1, 0]` for Ladder,
`![1, 0, 0]` for Lambda, and `![1, 1, 0]` for Vee). -/
def depthWeights : Topology → Fin 3 → ℕ
  | .ladder => ![2, 1, 0]
  | .lambda => ![1, 0, 0]
  | .vee => ![1, 1, 0]

/-- Definitional unfolding of `depthWeights`. -/
lemma depthWeights_def (τ : Topology) :
    depthWeights τ = match τ with
      | .ladder => ![2, 1, 0]
      | .lambda => ![1, 0, 0]
      | .vee => ![1, 1, 0] := by cases τ <;> rfl

/-- Depth weights `![2, 1, 0]` for the Ladder topology. -/
@[simp] theorem depthWeights_ladder : depthWeights .ladder = ![2, 1, 0] := rfl
/-- Depth weights `![1, 0, 0]` for the Lambda topology. -/
@[simp] theorem depthWeights_lambda : depthWeights .lambda = ![1, 0, 0] := rfl
/-- Depth weights `![1, 1, 0]` for the Vee topology. -/
@[simp] theorem depthWeights_vee : depthWeights .vee = ![1, 1, 0] := rfl

/-- Canonical topology depth function on `LatticeState N`, counting the remaining photons to be
emitted (`2 q₁ + q₂` for Ladder, `q₁` for Lambda, `q₁ + q₂` for Vee). -/
def topologyDepth (τ : Topology) (N : ℕ) (s : LatticeState N) : ℕ :=
  linearDepth (depthWeights τ) s

/-- Definitional unfolding of `topologyDepth`. -/
lemma topologyDepth_def (τ : Topology) (N : ℕ) (s : LatticeState N) :
    topologyDepth τ N s = linearDepth (depthWeights τ) s := rfl

/-- Evaluation of `topologyDepth τ N s` in terms of `linearDepth (depthWeights τ) s`. -/
theorem topologyDepth_apply (τ : Topology) (N : ℕ) (s : LatticeState N) :
    topologyDepth τ N s = linearDepth (depthWeights τ) s := rfl

/-- Explicit Ladder depth formula `2 * s.q 0 + s.q 1`. -/
@[simp] theorem topologyDepth_ladder (N : ℕ) (s : LatticeState N) :
    topologyDepth .ladder N s = 2 * s.q 0 + s.q 1 := by
  rw [topologyDepth_apply, linearDepth_eq_add]
  change 2 * s.q 0 + 1 * s.q 1 + 0 * s.q 2 = 2 * s.q 0 + s.q 1; ring

/-- Explicit Lambda depth formula `s.q 0`. -/
@[simp] theorem topologyDepth_lambda (N : ℕ) (s : LatticeState N) :
    topologyDepth .lambda N s = s.q 0 := by
  rw [topologyDepth_apply, linearDepth_eq_add]
  change 1 * s.q 0 + 0 * s.q 1 + 0 * s.q 2 = s.q 0; ring

/-- Explicit Vee depth formula `s.q 0 + s.q 1`. -/
@[simp] theorem topologyDepth_vee (N : ℕ) (s : LatticeState N) :
    topologyDepth .vee N s = s.q 0 + s.q 1 := by
  rw [topologyDepth_apply, linearDepth_eq_add]
  change 1 * s.q 0 + 1 * s.q 1 + 0 * s.q 2 = s.q 0 + s.q 1; ring

/-- Every topological cooperative-decay digraph `topologicalDecayDigraph τ N` is uniformly
leveled by `topologyDepth τ N`. -/
theorem isUniformlyLeveled_topologicalDecayDigraph (τ : Topology) (N : ℕ) :
    (topologicalDecayDigraph τ N).IsUniformlyLeveled (topologyDepth τ N) := by
  rw [Digraph.isUniformlyLeveled_iff]
  rintro u v ⟨mn, hmem, hmn, hm, rfl⟩
  have hc : depthWeights τ mn.1 = depthWeights τ mn.2 + 1 := by
    cases τ <;>
      simp only [Topology.channels_ladder, Topology.channels_lambda, Topology.channels_vee,
        Finset.mem_insert, Finset.mem_singleton] at hmem <;>
      rcases hmem with rfl | rfl <;> decide
  exact (linearDepth_stepState (depthWeights τ) u hmn hm hc).symm

/-- Every rate-weighted cooperative-decay digraph `decayDigraph τ Γ N` is uniformly leveled by
`topologyDepth τ N`. -/
theorem isUniformlyLeveled_decayDigraph (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ) :
    (decayDigraph τ Γ N).IsUniformlyLeveled (topologyDepth τ N) :=
  (isUniformlyLeveled_topologicalDecayDigraph τ N).anti
    (decayDigraph_le_topologicalDecayDigraph τ Γ N)

/-- Every topological cooperative-decay digraph `topologicalDecayDigraph τ N` is acyclic. -/
theorem isAcyclic_topologicalDecayDigraph (τ : Topology) (N : ℕ) :
    (topologicalDecayDigraph τ N).IsAcyclic :=
  (isUniformlyLeveled_topologicalDecayDigraph τ N).isAcyclic

/-- Every rate-weighted cooperative-decay digraph `decayDigraph τ Γ N` is acyclic. -/
theorem isAcyclic_decayDigraph (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ) :
    (decayDigraph τ Γ N).IsAcyclic :=
  (isUniformlyLeveled_decayDigraph τ Γ N).isAcyclic

end DepthAndLeveling

/-! ### Section 4: Total Exit Rates, Absorbing Manifolds, and Sources -/

section ExitRatesAndFingerprints

/-- Total outgoing transition rate `r(q) = ∑ (m → n) ∈ τ.channels, w_{nm}(q)` from `s`. -/
def totalExitRate {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (s : LatticeState N) : ℝ :=
  ∑ mn ∈ τ.channels, channelRate Γ mn.1 mn.2 s

/-- Definitional unfolding of `totalExitRate`. -/
lemma totalExitRate_def {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (s : LatticeState N) :
    totalExitRate τ Γ s = ∑ mn ∈ τ.channels, channelRate Γ mn.1 mn.2 s := rfl

/-- Evaluation of `totalExitRate τ Γ s` as a sum over `τ.channels`. -/
theorem totalExitRate_apply {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (s : LatticeState N) :
    totalExitRate τ Γ s = ∑ mn ∈ τ.channels, channelRate Γ mn.1 mn.2 s := rfl

/-- Explicit total exit rate for the Ladder topology. -/
@[simp] theorem totalExitRate_ladder {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ) (s : LatticeState N) :
    totalExitRate .ladder Γ s =
      Γ 1 0 * (s.q 0 : ℝ) * ((s.q 1 : ℝ) + 1) +
        Γ 2 1 * (s.q 1 : ℝ) * ((s.q 2 : ℝ) + 1) := by
  rw [totalExitRate_apply, Topology.channels_ladder, Finset.sum_pair (by decide),
    channelRate_apply, channelRate_apply]

/-- Explicit total exit rate for the Lambda topology. -/
@[simp] theorem totalExitRate_lambda {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ) (s : LatticeState N) :
    totalExitRate .lambda Γ s =
      Γ 1 0 * (s.q 0 : ℝ) * ((s.q 1 : ℝ) + 1) +
        Γ 2 0 * (s.q 0 : ℝ) * ((s.q 2 : ℝ) + 1) := by
  rw [totalExitRate_apply, Topology.channels_lambda, Finset.sum_pair (by decide),
    channelRate_apply, channelRate_apply]

/-- Explicit total exit rate for the Vee topology. -/
@[simp] theorem totalExitRate_vee {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ) (s : LatticeState N) :
    totalExitRate .vee Γ s =
      Γ 2 0 * (s.q 0 : ℝ) * ((s.q 2 : ℝ) + 1) +
        Γ 2 1 * (s.q 1 : ℝ) * ((s.q 2 : ℝ) + 1) := by
  rw [totalExitRate_apply, Topology.channels_vee, Finset.sum_pair (by decide),
    channelRate_apply, channelRate_apply]

/-- For the Ladder topology with positive channel rates, `s` is absorbing (`totalExitRate = 0`)
if and only if `s = LatticeState.groundState N`. -/
theorem totalExitRate_ladder_eq_zero_iff {N : ℕ} {Γ : Fin 3 → Fin 3 → ℝ}
    (hΓ : ∀ mn ∈ Topology.ladder.channels, 0 < Γ mn.2 mn.1) (s : LatticeState N) :
    totalExitRate .ladder Γ s = 0 ↔ s = LatticeState.groundState N := by
  have h10 : 0 < Γ 1 0 := hΓ (0, 1) (by simp)
  have h21 : 0 < Γ 2 1 := hΓ (1, 2) (by simp)
  rw [totalExitRate_ladder, LatticeState.eq_groundState_iff,
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity)]
  have hq1 : (s.q 1 : ℝ) + 1 ≠ 0 := by positivity
  have hq2 : (s.q 2 : ℝ) + 1 ≠ 0 := by positivity
  simp [h10.ne', h21.ne', hq1, hq2]

/-- For the Lambda topology with positive channel rates, `s` is absorbing (`totalExitRate = 0`)
if and only if `s.q 0 = 0`. -/
theorem totalExitRate_lambda_eq_zero_iff {N : ℕ} {Γ : Fin 3 → Fin 3 → ℝ}
    (hΓ : ∀ mn ∈ Topology.lambda.channels, 0 < Γ mn.2 mn.1) (s : LatticeState N) :
    totalExitRate .lambda Γ s = 0 ↔ s.q 0 = 0 := by
  have h10 : 0 < Γ 1 0 := hΓ (0, 1) (by simp)
  have h20 : 0 < Γ 2 0 := hΓ (0, 2) (by simp)
  rw [totalExitRate_lambda, add_eq_zero_iff_of_nonneg (by positivity) (by positivity)]
  have hq1 : (s.q 1 : ℝ) + 1 ≠ 0 := by positivity
  have hq2 : (s.q 2 : ℝ) + 1 ≠ 0 := by positivity
  simp [h10.ne', h20.ne', hq1, hq2]

/-- For the Vee topology with positive channel rates, `s` is absorbing (`totalExitRate = 0`)
if and only if `s = LatticeState.groundState N`. -/
theorem totalExitRate_vee_eq_zero_iff {N : ℕ} {Γ : Fin 3 → Fin 3 → ℝ}
    (hΓ : ∀ mn ∈ Topology.vee.channels, 0 < Γ mn.2 mn.1) (s : LatticeState N) :
    totalExitRate .vee Γ s = 0 ↔ s = LatticeState.groundState N := by
  have h20 : 0 < Γ 2 0 := hΓ (0, 2) (by simp)
  have h21 : 0 < Γ 2 1 := hΓ (1, 2) (by simp)
  rw [totalExitRate_vee, LatticeState.eq_groundState_iff,
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity)]
  have hq2 : (s.q 2 : ℝ) + 1 ≠ 0 := by positivity
  simp [h20.ne', h21.ne', hq2]

private theorem card_filter_eq_groundState {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    (h : ∀ s : LatticeState N, totalExitRate τ Γ s = 0 ↔ s = LatticeState.groundState N) :
    (Finset.univ.filter fun s : LatticeState N ↦ totalExitRate τ Γ s = 0).card = 1 := by
  classical
  have hfilt : (Finset.univ.filter fun s : LatticeState N ↦ totalExitRate τ Γ s = 0) =
      {LatticeState.groundState N} := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]; exact h s
  rw [hfilt, Finset.card_singleton]

/-- For the Ladder topology with positive channel rates, the absorbing set has cardinality `1`. -/
theorem card_absorbing_ladder (N : ℕ) {Γ : Fin 3 → Fin 3 → ℝ}
    (hΓ : ∀ mn ∈ Topology.ladder.channels, 0 < Γ mn.2 mn.1) :
    (Finset.univ.filter fun s : LatticeState N ↦ totalExitRate .ladder Γ s = 0).card = 1 :=
  card_filter_eq_groundState .ladder Γ (totalExitRate_ladder_eq_zero_iff hΓ)

private def darkManifoldEquiv (N : ℕ) :
    Fin (N + 1) ≃ { s : LatticeState N // s.q 0 = 0 } where
  toFun k := ⟨LatticeState.darkState N k.1 (Nat.lt_succ_iff.mp k.2), rfl⟩
  invFun s := ⟨s.1.q 1, by have h0 := s.2; have hsum := s.1.sum_eq; omega⟩
  left_inv k := Fin.ext rfl
  right_inv s := by
    rcases s with ⟨s, hs⟩; ext i; have hsum := s.sum_eq
    rcases i with ⟨_ | _ | _ | _, _⟩ <;> [exact hs.symm; rfl; (simp; omega); omega]

/-- For the Lambda topology with positive channel rates, the absorbing dark manifold `q₁ = 0`
has cardinality `N + 1`. -/
theorem card_absorbing_lambda (N : ℕ) {Γ : Fin 3 → Fin 3 → ℝ}
    (hΓ : ∀ mn ∈ Topology.lambda.channels, 0 < Γ mn.2 mn.1) :
    (Finset.univ.filter fun s : LatticeState N ↦ totalExitRate .lambda Γ s = 0).card =
      N + 1 := by
  classical
  have hfilt : (Finset.univ.filter fun s : LatticeState N ↦ totalExitRate .lambda Γ s = 0) =
      Finset.univ.filter (fun s : LatticeState N ↦ s.q 0 = 0) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact totalExitRate_lambda_eq_zero_iff hΓ s
  rw [hfilt, ← Fintype.card_subtype, ← Fintype.card_congr (darkManifoldEquiv N), Fintype.card_fin]

/-- For the Vee topology with positive channel rates, the absorbing set has cardinality `1`. -/
theorem card_absorbing_vee (N : ℕ) {Γ : Fin 3 → Fin 3 → ℝ}
    (hΓ : ∀ mn ∈ Topology.vee.channels, 0 < Γ mn.2 mn.1) :
    (Finset.univ.filter fun s : LatticeState N ↦ totalExitRate .vee Γ s = 0).card = 1 :=
  card_filter_eq_groundState .vee Γ (totalExitRate_vee_eq_zero_iff hΓ)

/-- General characterization of source states in `topologicalDecayDigraph τ N`: `s` is a source
if and only if every open channel's receiving level is empty in `s`. -/
theorem isSource_topologicalDecayDigraph_iff (τ : Topology) (N : ℕ) (s : LatticeState N) :
    (topologicalDecayDigraph τ N).IsSource s ↔ ∀ mn ∈ τ.channels, s.q mn.2 = 0 := by
  rw [Digraph.isSource_iff]
  constructor
  · intro hsrc mn hmem
    by_contra! hne
    have hn : 1 ≤ s.q mn.2 := Nat.one_le_iff_ne_zero.mpr hne
    have hmn : mn.1 ≠ mn.2 := τ.ne_of_mem_channels hmem
    let u : LatticeState N := s.predState mn.1 mn.2 hmn hn
    have hm : 1 ≤ u.q mn.1 := s.one_le_q_left_predState mn.1 mn.2 hmn hn
    exact hsrc u ⟨mn, hmem, hmn, hm, (s.stepState_predState mn.1 mn.2 hmn hn).symm⟩
  · intro hzero u ⟨mn, hmem, hmn, hm, hs⟩
    have hq : s.q mn.2 = u.q mn.2 + 1 := by rw [hs, LatticeState.stepState_q_self_right]
    have hz := hzero mn hmem; omega

/-- In the Ladder topology, `s` is a source of `topologicalDecayDigraph .ladder N` if and only if
`s = LatticeState.topState N`. -/
theorem isSource_topologicalDecayDigraph_ladder_iff (N : ℕ) (s : LatticeState N) :
    (topologicalDecayDigraph .ladder N).IsSource s ↔ s = LatticeState.topState N := by
  rw [isSource_topologicalDecayDigraph_iff, Topology.channels_ladder,
    LatticeState.eq_topState_iff]; simp

/-- In the Lambda topology, `s` is a source of `topologicalDecayDigraph .lambda N` if and only if
`s = LatticeState.topState N`. -/
theorem isSource_topologicalDecayDigraph_lambda_iff (N : ℕ) (s : LatticeState N) :
    (topologicalDecayDigraph .lambda N).IsSource s ↔ s = LatticeState.topState N := by
  rw [isSource_topologicalDecayDigraph_iff, Topology.channels_lambda,
    LatticeState.eq_topState_iff]; simp

/-- In the Vee topology, `s` is a source of `topologicalDecayDigraph .vee N` if and only if
`s.q 2 = 0`. -/
theorem isSource_topologicalDecayDigraph_vee_iff (N : ℕ) (s : LatticeState N) :
    (topologicalDecayDigraph .vee N).IsSource s ↔ s.q 2 = 0 := by
  rw [isSource_topologicalDecayDigraph_iff, Topology.channels_vee]; simp

/-- General characterization of sink states in `topologicalDecayDigraph τ N`: `s` is a sink
if and only if every open channel's emitting level is empty in `s`. -/
theorem isSink_topologicalDecayDigraph_iff (τ : Topology) (N : ℕ) (s : LatticeState N) :
    (topologicalDecayDigraph τ N).IsSink s ↔ ∀ mn ∈ τ.channels, s.q mn.1 = 0 := by
  rw [Digraph.isSink_iff]
  constructor
  · intro hsnk mn hmem
    by_contra! hne
    have hm : 1 ≤ s.q mn.1 := Nat.one_le_iff_ne_zero.mpr hne
    have hmn : mn.1 ≠ mn.2 := τ.ne_of_mem_channels hmem
    exact hsnk (s.stepState mn.1 mn.2 hmn hm) ⟨mn, hmem, hmn, hm, rfl⟩
  · intro hzero v ⟨mn, hmem, _, hm, _⟩
    have hz := hzero mn hmem; omega

/-- In the Ladder topology, `s` is a sink of `topologicalDecayDigraph .ladder N` if and only if
`s = LatticeState.groundState N`. -/
theorem isSink_topologicalDecayDigraph_ladder_iff (N : ℕ) (s : LatticeState N) :
    (topologicalDecayDigraph .ladder N).IsSink s ↔ s = LatticeState.groundState N := by
  rw [isSink_topologicalDecayDigraph_iff, Topology.channels_ladder,
    LatticeState.eq_groundState_iff]; simp

/-- In the Lambda topology, `s` is a sink of `topologicalDecayDigraph .lambda N` if and only if
`s.q 0 = 0`. -/
theorem isSink_topologicalDecayDigraph_lambda_iff (N : ℕ) (s : LatticeState N) :
    (topologicalDecayDigraph .lambda N).IsSink s ↔ s.q 0 = 0 := by
  rw [isSink_topologicalDecayDigraph_iff, Topology.channels_lambda]; simp

/-- In the Vee topology, `s` is a sink of `topologicalDecayDigraph .vee N` if and only if
`s = LatticeState.groundState N`. -/
theorem isSink_topologicalDecayDigraph_vee_iff (N : ℕ) (s : LatticeState N) :
    (topologicalDecayDigraph .vee N).IsSink s ↔ s = LatticeState.groundState N := by
  rw [isSink_topologicalDecayDigraph_iff, Topology.channels_vee,
    LatticeState.eq_groundState_iff]; simp

/-- Transition rate matrix `w(u, v)` induced on `LatticeState N` by topology `τ` and single-atom
rates `Γ`. -/
noncomputable def decayRate {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    (u v : LatticeState N) : ℝ := by
  classical
  exact ∑ mn ∈ τ.channels,
    if (channelDigraph mn.1 mn.2 N).Adj u v then channelRate Γ mn.1 mn.2 u else 0

/-- Definitional unfolding of `decayRate`. -/
lemma decayRate_def {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (u v : LatticeState N) :
    decayRate τ Γ u v =
      ∑ mn ∈ τ.channels,
        if (channelDigraph mn.1 mn.2 N).Adj u v then channelRate Γ mn.1 mn.2 u else 0 := by
  classical
  rfl

/-- Evaluation of `decayRate τ Γ u v` along an admissible channel `mn ∈ τ.channels`. -/
theorem decayRate_stepState {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (u : LatticeState N)
    {mn : Fin 3 × Fin 3} (hmem : mn ∈ τ.channels) (hm : 1 ≤ u.q mn.1) :
    decayRate τ Γ u (u.stepState mn.1 mn.2 (τ.ne_of_mem_channels hmem) hm) =
      channelRate Γ mn.1 mn.2 u := by
  classical
  rw [decayRate_def]; have hmn := τ.ne_of_mem_channels hmem
  rw [Finset.sum_eq_single_of_mem mn hmem]
  · simp [hmn, hm]
  · intro mn' _ hne; rw [ite_eq_right_iff]; rintro ⟨hmn', hm', heq⟩
    obtain ⟨h1, h2⟩ := stepState_inj_channel hmn hm hmn' hm' heq
    exact (hne (Prod.ext h1.symm h2.symm)).elim

/-- Outside `topologicalDecayDigraph τ N`, `decayRate τ Γ u v` vanishes. -/
theorem decayRate_eq_zero_of_not_adj {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    {u v : LatticeState N} (hnadj : ¬ (topologicalDecayDigraph τ N).Adj u v) :
    decayRate τ Γ u v = 0 := by
  classical
  rw [decayRate_def]
  refine Finset.sum_eq_zero fun mn hmem ↦ ?_
  rw [ite_eq_right_iff]; intro hadj; exact (hnadj ⟨mn, hmem, hadj⟩).elim

/-- The digraph exit rate `Digraph.exitRate (decayRate τ Γ) s` equals `totalExitRate τ Γ s`. -/
theorem exitRate_decayRate_eq_totalExitRate {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    (s : LatticeState N) : Digraph.exitRate (decayRate τ Γ) s = totalExitRate τ Γ s := by
  classical
  rw [Digraph.exitRate_apply, totalExitRate_apply]; simp_rw [decayRate_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun mn hmem ↦ ?_
  by_cases hm : 1 ≤ s.q mn.1
  · have hmn := τ.ne_of_mem_channels hmem
    let v₀ : LatticeState N := s.stepState mn.1 mn.2 hmn hm
    rw [Finset.sum_eq_single_of_mem v₀ (Finset.mem_univ v₀)]
    · simp [v₀, hmn, hm]
    · intro v _ hv; rw [ite_eq_right_iff]; rintro ⟨_, _, rfl⟩; exact (hv rfl).elim
  · have hq0 : s.q mn.1 = 0 := Nat.lt_one_iff.mp (not_le.mp hm); simp [hq0]

private theorem decayRate_nonneg {N : ℕ} {τ : Topology} {Γ : Fin 3 → Fin 3 → ℝ}
    (hΓ : ∀ mn ∈ τ.channels, 0 ≤ Γ mn.2 mn.1) (u v : LatticeState N) :
    0 ≤ decayRate τ Γ u v := by
  classical
  rw [decayRate_def]
  refine Finset.sum_nonneg fun mn hmem ↦ ?_
  split_ifs <;> [exact channelRate_nonneg (hΓ mn hmem) u; exact le_rfl]

private theorem decayRate_depth {N : ℕ} {τ : Topology} {Γ : Fin 3 → Fin 3 → ℝ}
    (u v : LatticeState N) (hpos : 0 < decayRate τ Γ u v) :
    topologyDepth τ N v < topologyDepth τ N u := by
  have hadj : (topologicalDecayDigraph τ N).Adj u v := by
    by_contra hnadj; rw [decayRate_eq_zero_of_not_adj τ Γ hnadj] at hpos; exact lt_irrefl 0 hpos
  have heq := (isUniformlyLeveled_topologicalDecayDigraph τ N).eq_add_one_of_adj hadj; omega

private theorem finrank_ker_generatorMatrix_eq_card_absorbing (N : ℕ) (τ : Topology)
    {Γ : Fin 3 → Fin 3 → ℝ} (hΓ : ∀ mn ∈ τ.channels, 0 < Γ mn.2 mn.1) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (Digraph.generatorMatrix
      (decayRate τ Γ (N := N))))) =
      (Finset.univ.filter fun s : LatticeState N ↦ totalExitRate τ Γ s = 0).card := by
  rw [Digraph.finrank_ker_toLin'_generatorMatrix
    (decayRate_nonneg fun mn hmem ↦ (hΓ mn hmem).le) decayRate_depth]
  simp_rw [exitRate_decayRate_eq_totalExitRate]

/-- For the Ladder topology with positive channel rates, the generator stationary kernel
`ker (generatorMatrix (decayRate .ladder Γ)).toLin'` has dimension `1`. -/
theorem finrank_ker_generatorMatrix_ladder (N : ℕ) {Γ : Fin 3 → Fin 3 → ℝ}
    (hΓ : ∀ mn ∈ Topology.ladder.channels, 0 < Γ mn.2 mn.1) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (Digraph.generatorMatrix
      (decayRate .ladder Γ (N := N))))) = 1 :=
  (finrank_ker_generatorMatrix_eq_card_absorbing N .ladder hΓ).trans (card_absorbing_ladder N hΓ)

/-- For the Lambda topology with positive channel rates, the generator stationary kernel
`ker (generatorMatrix (decayRate .lambda Γ)).toLin'` has dimension `N + 1`. -/
theorem finrank_ker_generatorMatrix_lambda (N : ℕ) {Γ : Fin 3 → Fin 3 → ℝ}
    (hΓ : ∀ mn ∈ Topology.lambda.channels, 0 < Γ mn.2 mn.1) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (Digraph.generatorMatrix
      (decayRate .lambda Γ (N := N))))) = N + 1 :=
  (finrank_ker_generatorMatrix_eq_card_absorbing N .lambda hΓ).trans (card_absorbing_lambda N hΓ)

/-- For the Vee topology with positive channel rates, the generator stationary kernel
`ker (generatorMatrix (decayRate .vee Γ)).toLin'` has dimension `1`. -/
theorem finrank_ker_generatorMatrix_vee (N : ℕ) {Γ : Fin 3 → Fin 3 → ℝ}
    (hΓ : ∀ mn ∈ Topology.vee.channels, 0 < Γ mn.2 mn.1) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (Digraph.generatorMatrix
      (decayRate .vee Γ (N := N))))) = 1 :=
  (finrank_ker_generatorMatrix_eq_card_absorbing N .vee hΓ).trans (card_absorbing_vee N hΓ)

end ExitRatesAndFingerprints

end Papers.arxiv_2608_22664
