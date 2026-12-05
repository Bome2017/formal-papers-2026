module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinfeng Zhu, "Paths maximize the expected
   range of graph-indexed random walks", arXiv:2609.19728, https://arxiv.org/abs/2609.19728.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2609_19728.Decimation

import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import TauCeti.Analysis.Fourier.ZMod

/-!
# Edge-Factorized Lazy Weights and the Fourier Boundary Inequality

This module formalizes Section 4.1 of Yinfeng Zhu, "Paths maximize the expected range of
graph-indexed random walks" (`arXiv:2609.19728`):

* **Edge-factorized lazy weights**: `edgeModelStepWeight` and `edgeWeightOnPair`, encoding
  edge weights `w_e(0) = λ_e`, `w_e(±1) = 1`, and `w_e(k) = 0` for `|k| > 1`.
* **Bipartite auxiliary graph factorization**: for a bipartite graph `G` with bipartition
  `(B, W)` whose auxiliary graph `S_B` (`bipartiteAuxGraph G B`) is bipartite, every `w ∈ W`
  has at most two neighbors in `B`, every auxiliary edge `e` has multiplicity
  `commonNeighborCount G B W e ≥ 1` (so `bipartiteAuxEdgeLambda G B W e ≥ 2`), and the
  single-class marginal weight `2 ^ t_B(g)` factors as `2 ^ s * ∏ e, w_e(g u - g v)`.
* **Boundary extension inequality**: for any finite simple graph `H` (possibly disconnected)
  and nonempty boundary `U` meeting every connected component of `H`, with edge parameters
  `λ_e ≥ 2`, the partition function `boundaryPartition H U λ h` of `1`-Lipschitz integer
  extensions matching `h` on `U` is maximized at constant zero boundary values:
  `boundaryPartition H U λ h ≤ boundaryPartition H U λ 0`.

## Main declarations

* `Papers.«arxiv-2609.19728».edgeModelStepWeight`, `Papers.«arxiv-2609.19728».edgeWeightOnPair`:
  symmetric step weight and pair evaluation.
* `Papers.«arxiv-2609.19728».bipartiteAuxGraph`, `Papers.«arxiv-2609.19728».commonNeighborCount`,
  `Papers.«arxiv-2609.19728».bipartiteAuxEdgeLambda`,
  `Papers.«arxiv-2609.19728».singleNeighborCount`,
  `Papers.«arxiv-2609.19728».card_bipartite_neighbors_le_two`,
  `Papers.«arxiv-2609.19728».one_le_commonNeighborCount_of_mem_edgeFinset`,
  `Papers.«arxiv-2609.19728».two_le_bipartiteAuxEdgeLambda_of_mem_edgeFinset`,
  `Papers.«arxiv-2609.19728».two_pow_constNeighborCount_eq`: auxiliary graph edge
  multiplicities, neighborhood counts, and edge factorization of `2 ^ t_B(g)`.
* `Papers.«arxiv-2609.19728».boundaryExtensions`, `Papers.«arxiv-2609.19728».boundaryPartition`,
  `Papers.«arxiv-2609.19728».boundaryPartition_le_zero`: Lipschitz boundary extensions and the
  Fourier boundary inequality `Z_H(h) ≤ Z_H(0)`.

## Source correspondence

* `bhm_proof.tex`, Section 4.1: edge-factorized weight model
  (`\label{eq:edge-model}`), boundary partition inequality (`\label{lem:boundary}`,
  `\label{eq:boundary}`), and cyclic group Fourier expansion (`\label{eq:fourier-boundary}`).

-/

@[expose] public section

namespace Papers.arxiv_2609_19728

open Finset SimpleGraph

/-! ### 1. Edge-Factorized Step and Pair Weights -/

section EdgeModel

variable {V : Type*}

/-- The symmetric step weight `w_e(k)` on `e : Sym2 V`, equal to `lam e` at `k = 0`, `1` when
`|k| = 1`, and `0` when `|k| > 1`. -/
def edgeModelStepWeight (lam : Sym2 V → ℝ) (e : Sym2 V) (k : ℤ) : ℝ :=
  if k = 0 then lam e else if |k| = 1 then 1 else 0

/-- Definitional equation for `edgeModelStepWeight`. -/
theorem edgeModelStepWeight_def (lam : Sym2 V → ℝ) (e : Sym2 V) (k : ℤ) :
    edgeModelStepWeight lam e k = if k = 0 then lam e else if |k| = 1 then 1 else 0 := rfl

/-- At `k = 0`, `edgeModelStepWeight lam e` evaluates to `lam e`. -/
@[simp]
theorem edgeModelStepWeight_zero (lam : Sym2 V → ℝ) (e : Sym2 V) :
    edgeModelStepWeight lam e 0 = lam e := by simp [edgeModelStepWeight_def]

/-- At `k = 1`, `edgeModelStepWeight lam e` evaluates to `1`. -/
@[simp]
theorem edgeModelStepWeight_one (lam : Sym2 V → ℝ) (e : Sym2 V) :
    edgeModelStepWeight lam e 1 = 1 := by simp [edgeModelStepWeight_def]

/-- At `k = -1`, `edgeModelStepWeight lam e` evaluates to `1`. -/
@[simp]
theorem edgeModelStepWeight_neg_one (lam : Sym2 V → ℝ) (e : Sym2 V) :
    edgeModelStepWeight lam e (-1) = 1 := by simp [edgeModelStepWeight_def]

/-- The step weight is symmetric under negation of `k`. -/
theorem edgeModelStepWeight_neg (lam : Sym2 V → ℝ) (e : Sym2 V) (k : ℤ) :
    edgeModelStepWeight lam e (-k) = edgeModelStepWeight lam e k := by
  simp only [edgeModelStepWeight_def, neg_eq_zero, abs_neg]

/-- When `1 < |k|`, `edgeModelStepWeight lam e k` vanishes. -/
theorem edgeModelStepWeight_eq_zero_of_one_lt (lam : Sym2 V → ℝ) (e : Sym2 V) {k : ℤ}
    (hk : 1 < |k|) : edgeModelStepWeight lam e k = 0 := by
  have hk0 : k ≠ 0 := fun h ↦ by simp [h] at hk
  simp [edgeModelStepWeight_def, hk0, ne_of_gt hk]

/-- When `0 ≤ lam e`, `edgeModelStepWeight lam e k` is nonnegative for every `k : ℤ`. -/
theorem edgeModelStepWeight_nonneg {lam : Sym2 V → ℝ} {e : Sym2 V} (hlam : 0 ≤ lam e) (k : ℤ) :
    0 ≤ edgeModelStepWeight lam e k := by
  rw [edgeModelStepWeight_def]
  split_ifs
  · exact hlam
  · exact zero_le_one
  · exact le_rfl

/-- The edge weight `w_e(x u - x v)` evaluated on an unordered pair `e = s(u, v)`. -/
def edgeWeightOnPair (lam : Sym2 V → ℝ) (x : V → ℤ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ edgeModelStepWeight lam s(u, v) (x u - x v), fun u v ↦ by
    simp only [edgeModelStepWeight_def, Sym2.eq_swap (a := u) (b := v), sub_eq_zero, eq_comm,
      abs_sub_comm]⟩

/-- Definitional equation for `edgeWeightOnPair`. -/
theorem edgeWeightOnPair_def (lam : Sym2 V → ℝ) (x : V → ℤ) (e : Sym2 V) :
    edgeWeightOnPair lam x e =
      Sym2.lift ⟨fun u v ↦ edgeModelStepWeight lam s(u, v) (x u - x v), fun u v ↦ by
        simp only [edgeModelStepWeight_def, Sym2.eq_swap (a := u) (b := v), sub_eq_zero, eq_comm,
          abs_sub_comm]⟩ e := rfl

/-- Evaluation of `edgeWeightOnPair` on a pair `s(u, v)`. -/
@[simp]
theorem edgeWeightOnPair_mk (lam : Sym2 V → ℝ) (x : V → ℤ) (u v : V) :
    edgeWeightOnPair lam x s(u, v) = edgeModelStepWeight lam s(u, v) (x u - x v) := rfl

/-- When `0 ≤ lam e`, `edgeWeightOnPair lam x e` is nonnegative. -/
theorem edgeWeightOnPair_nonneg_of_le {lam : Sym2 V → ℝ} (x : V → ℤ) {e : Sym2 V}
    (hlam : 0 ≤ lam e) : 0 ≤ edgeWeightOnPair lam x e := by
  induction e using Sym2.inductionOn with
  | _ u v => exact edgeModelStepWeight_nonneg hlam (x u - x v)

/-- When `∀ e, 0 ≤ lam e`, `edgeWeightOnPair lam x e` is nonnegative for every `e : Sym2 V`. -/
theorem edgeWeightOnPair_nonneg {lam : Sym2 V → ℝ} (hlam : ∀ e, 0 ≤ lam e) (x : V → ℤ)
    (e : Sym2 V) : 0 ≤ edgeWeightOnPair lam x e :=
  edgeWeightOnPair_nonneg_of_le x (hlam e)

/-- When `1 < |x u - x v|`, `edgeWeightOnPair lam x s(u, v)` vanishes. -/
theorem edgeWeightOnPair_eq_zero_of_one_lt (lam : Sym2 V → ℝ) (x : V → ℤ) {u v : V}
    (huv : 1 < |x u - x v|) : edgeWeightOnPair lam x s(u, v) = 0 :=
  edgeModelStepWeight_eq_zero_of_one_lt lam s(u, v) huv

/-- Negating the height assignment `x` leaves `edgeWeightOnPair lam x e` unchanged. -/
theorem edgeWeightOnPair_neg (lam : Sym2 V → ℝ) (x : V → ℤ) (e : Sym2 V) :
    edgeWeightOnPair lam (-x) e = edgeWeightOnPair lam x e := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    simp only [edgeWeightOnPair_mk, Pi.neg_apply, neg_sub_neg]
    rw [← neg_sub (x u) (x v), edgeModelStepWeight_neg]

/-- Shifting `x` by a constant leaves `edgeWeightOnPair lam x e` unchanged. -/
theorem edgeWeightOnPair_sub_const (lam : Sym2 V → ℝ) (x : V → ℤ) (c : ℤ) (e : Sym2 V) :
    edgeWeightOnPair lam (fun v ↦ x v - c) e = edgeWeightOnPair lam x e := by
  induction e using Sym2.inductionOn with
  | _ u v => simp only [edgeWeightOnPair_mk, sub_sub_sub_cancel_right]

/-- On the identically zero function, `edgeWeightOnPair lam 0 e` equals `lam e`. -/
@[simp]
theorem edgeWeightOnPair_zero (lam : Sym2 V → ℝ) (e : Sym2 V) :
    edgeWeightOnPair lam 0 e = lam e := by
  induction e using Sym2.inductionOn with
  | _ u v => simp

end EdgeModel

/-! ### 2. Bipartite Auxiliary Graph Edge Multiplicity and Factorization -/

section BipartiteAuxiliary

/-- The auxiliary graph on bipartition class `B`, joining distinct vertices of `B` that share a
common neighbor outside `B`. -/
def bipartiteAuxGraph {V : Type*} (G : SimpleGraph V) (B : Set V) : SimpleGraph B where
  Adj u v := u ≠ v ∧ ∃ w : V, w ∉ B ∧ G.Adj u.1 w ∧ G.Adj v.1 w
  symm := ⟨fun _ _ ⟨hne, w, hw, hu, hv⟩ ↦ ⟨hne.symm, w, hw, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional equation for `bipartiteAuxGraph`. -/
theorem bipartiteAuxGraph_def {V : Type*} (G : SimpleGraph V) (B : Set V) :
    bipartiteAuxGraph G B =
      { Adj := fun u v ↦ u ≠ v ∧ ∃ w : V, w ∉ B ∧ G.Adj u.1 w ∧ G.Adj v.1 w
        symm := ⟨fun _ _ ⟨hne, w, hw, hu, hv⟩ ↦ ⟨hne.symm, w, hw, hv, hu⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

/-- Adjacency characterization for `bipartiteAuxGraph`. -/
@[simp]
theorem bipartiteAuxGraph_adj {V : Type*} (G : SimpleGraph V) (B : Set V) (u v : B) :
    (bipartiteAuxGraph G B).Adj u v ↔
      u ≠ v ∧ ∃ w : V, w ∉ B ∧ G.Adj u.1 w ∧ G.Adj v.1 w := Iff.rfl

/-- Definitional equality between `bipartiteAuxGraph` and `auxGraph`. -/
theorem bipartiteAuxGraph_eq_auxGraph {V : Type*} (G : SimpleGraph V) (B : Set V) :
    bipartiteAuxGraph G B = auxGraph G B := rfl

/-- The number of vertices `w : W` whose neighborhood in `B` is `{u, v}` for `e = s(u, v)`. -/
noncomputable def commonNeighborCount {V : Type*} (G : SimpleGraph V)
    (B W : Set V) (e : Sym2 B) : ℕ :=
  Sym2.lift ⟨fun u v ↦ Nat.card {w : W // ∀ b : B, G.Adj b.1 w.1 ↔ b = u ∨ b = v},
    fun u v ↦ Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp only [or_comm])⟩ e

/-- Definitional equation for `commonNeighborCount`. -/
theorem commonNeighborCount_def {V : Type*} (G : SimpleGraph V)
    (B W : Set V) (e : Sym2 B) :
    commonNeighborCount G B W e =
      Sym2.lift ⟨fun u v ↦ Nat.card {w : W // ∀ b : B, G.Adj b.1 w.1 ↔ b = u ∨ b = v},
        fun u v ↦ Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp only [or_comm])⟩ e :=
  rfl

/-- Evaluation of `commonNeighborCount` on an unordered pair `s(u, v)`. -/
@[simp]
theorem commonNeighborCount_mk {V : Type*} (G : SimpleGraph V)
    (B W : Set V) (u v : B) :
    commonNeighborCount G B W s(u, v) =
      Nat.card {w : W // ∀ b : B, G.Adj b.1 w.1 ↔ b = u ∨ b = v} := rfl

/-- The zero-step weight parameter `2 ^ commonNeighborCount G B W e` on an auxiliary edge `e`. -/
noncomputable def bipartiteAuxEdgeLambda {V : Type*} (G : SimpleGraph V)
    (B W : Set V) (e : Sym2 B) : ℝ :=
  (2 : ℝ) ^ commonNeighborCount G B W e

/-- Definitional equation for `bipartiteAuxEdgeLambda`. -/
theorem bipartiteAuxEdgeLambda_def {V : Type*} (G : SimpleGraph V)
    (B W : Set V) (e : Sym2 B) :
    bipartiteAuxEdgeLambda G B W e = (2 : ℝ) ^ commonNeighborCount G B W e := rfl

/-- The number of vertices `w : W` with at most one neighbor in `B`. -/
noncomputable def singleNeighborCount {V : Type*} (G : SimpleGraph V)
    (B W : Set V) : ℕ :=
  Nat.card {w : W // Nat.card {b : B // G.Adj b.1 w.1} ≤ 1}

/-- Definitional equation for `singleNeighborCount`. -/
theorem singleNeighborCount_def {V : Type*} (G : SimpleGraph V) (B W : Set V) :
    singleNeighborCount G B W =
      Nat.card {w : W // Nat.card {b : B // G.Adj b.1 w.1} ≤ 1} := rfl

/-- When the auxiliary graph `bipartiteAuxGraph G B` is bipartite, any three neighbors in `B` of
a vertex `w : W` cannot be pairwise distinct. -/
theorem bipartiteAux_neighbor_pairwise_eq {V : Type*} {G : SimpleGraph V} {B W : Set V}
    (hBW : G.IsBipartiteWith B W) (hBip : (bipartiteAuxGraph G B).IsBipartite)
    (w : W) {b₁ b₂ b₃ : B}
    (h₁ : G.Adj b₁.1 w.1) (h₂ : G.Adj b₂.1 w.1) (h₃ : G.Adj b₃.1 w.1) :
    b₁ = b₂ ∨ b₁ = b₃ ∨ b₂ = b₃ := by
  by_contra hne
  push Not at hne
  rcases hne with ⟨h12, h13, h23⟩
  have hwB : w.1 ∉ B := Set.disjoint_right.mp hBW.disjoint w.2
  obtain ⟨c⟩ := hBip
  have hc12 : c b₁ ≠ c b₂ := c.valid ⟨h12, w.1, hwB, h₁, h₂⟩
  have hc13 : c b₁ ≠ c b₃ := c.valid ⟨h13, w.1, hwB, h₁, h₃⟩
  have hc23 : c b₂ ≠ c b₃ := c.valid ⟨h23, w.1, hwB, h₂, h₃⟩
  omega

/-- When `bipartiteAuxGraph G B` is bipartite, every vertex `w : W` has at most two neighbors
in `B`. -/
theorem card_bipartite_neighbors_le_two {V : Type*} {G : SimpleGraph V} {B W : Set V}
    (hBW : G.IsBipartiteWith B W) (hBip : (bipartiteAuxGraph G B).IsBipartite) (w : W) :
    Nat.card {b : B // G.Adj b.1 w.1} ≤ 2 := by
  classical
  by_cases h0 : IsEmpty {b : B // G.Adj b.1 w.1}
  · simp
  obtain ⟨b₁⟩ := not_isEmpty_iff.mp h0
  by_cases h1 : ∀ b : {b : B // G.Adj b.1 w.1}, b = b₁
  · exact (Nat.card_le_card_of_injective (fun _ : {b : B // G.Adj b.1 w.1} ↦ ())
      (fun x y _ ↦ (h1 x).trans (h1 y).symm)).trans (by simp)
  push Not at h1
  obtain ⟨b₂, hb₂⟩ := h1
  let f : {b : B // G.Adj b.1 w.1} → Bool := fun b ↦ decide (b = b₁)
  have hf : Function.Injective f := fun x y hxy ↦ by
    rcases bipartiteAux_neighbor_pairwise_eq hBW hBip w x.2 b₁.2 b₂.2 with hx1 | hx2 | h12
    · have hfx : f x = true := by simp [f, Subtype.ext hx1]
      rw [hfx] at hxy
      exact (Subtype.ext hx1).trans (of_decide_eq_true hxy.symm).symm
    · have hfx : f x = false := by simp [f, Subtype.ext hx2, hb₂]
      rw [hfx] at hxy
      rcases bipartiteAux_neighbor_pairwise_eq hBW hBip w y.2 b₁.2 b₂.2 with h | h | h
      · exact False.elim (of_decide_eq_false hxy.symm (Subtype.ext h))
      · exact (Subtype.ext hx2).trans (Subtype.ext h).symm
      · exact False.elim (hb₂ (Subtype.ext h).symm)
    · exact False.elim (hb₂ (Subtype.ext h12).symm)
  exact (Nat.card_le_card_of_injective f hf).trans (by simp)

/-- When `bipartiteAuxGraph G B` is bipartite, every edge `e` of `bipartiteAuxGraph G B` has
at least one common neighbor `w : W` whose `B`-neighborhood is `e`. -/
theorem one_le_commonNeighborCount_of_mem_edgeFinset {V : Type*} [Finite V]
    {G : SimpleGraph V} {B W : Set V} [Fintype (bipartiteAuxGraph G B).edgeSet]
    (hBW : G.IsBipartiteWith B W) (hBip : (bipartiteAuxGraph G B).IsBipartite)
    {e : Sym2 B} (he : e ∈ (bipartiteAuxGraph G B).edgeFinset) :
    1 ≤ commonNeighborCount G B W e := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, bipartiteAuxGraph_adj] at he
    rcases he with ⟨huv, w, _, huw, hvw⟩
    have hwW : w ∈ W := hBW.mem_of_mem_adj u.2 huw
    rw [commonNeighborCount_mk]
    have : Nonempty {w' : W // ∀ b : B, G.Adj b.1 w'.1 ↔ b = u ∨ b = v} :=
      ⟨⟨⟨w, hwW⟩, fun b ↦ ⟨fun hbw ↦ by
        rcases bipartiteAux_neighbor_pairwise_eq hBW hBip ⟨w, hwW⟩ hbw huw hvw with
          hbu | hbv | huv'
        · exact Or.inl hbu
        · exact Or.inr hbv
        · exact False.elim (huv huv'),
        fun h ↦ h.elim (fun h ↦ h ▸ huw) (fun h ↦ h ▸ hvw)⟩⟩⟩
    exact Nat.card_pos

/-- When `bipartiteAuxGraph G B` is bipartite, every auxiliary edge `e` satisfies
`2 ≤ bipartiteAuxEdgeLambda G B W e`. -/
theorem two_le_bipartiteAuxEdgeLambda_of_mem_edgeFinset {V : Type*} [Finite V]
    {G : SimpleGraph V} {B W : Set V} [Fintype (bipartiteAuxGraph G B).edgeSet]
    (hBW : G.IsBipartiteWith B W) (hBip : (bipartiteAuxGraph G B).IsBipartite)
    {e : Sym2 B} (he : e ∈ (bipartiteAuxGraph G B).edgeFinset) :
    2 ≤ bipartiteAuxEdgeLambda G B W e := by
  rw [bipartiteAuxEdgeLambda_def]
  calc
    (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
    _ ≤ (2 : ℝ) ^ commonNeighborCount G B W e :=
      pow_le_pow_right₀ (by norm_num) (one_le_commonNeighborCount_of_mem_edgeFinset hBW hBip he)

/-- On a connected bipartite graph with at least two vertices, every vertex `w : W` has at least
one neighbor in `B`. -/
theorem exists_neighbor_in_B_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} {B W : Set V} (hBW : G.IsBipartiteWith B W)
    (hConn : G.Connected) (hCard : 2 ≤ Fintype.card V) (w : W) :
    ∃ b : B, G.Adj b.1 w.1 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, hu⟩ := hConn.preconnected.exists_adj_of_nontrivial w.1
  exact ⟨⟨u, hBW.mem_of_mem_adj' w.2 hu.symm⟩, hu.symm⟩

private def pairAdjPred {V : Type*} (G : SimpleGraph V) (B W : Set V) :
    Sym2 B → W → Prop :=
  Sym2.lift ⟨fun u v w ↦ ∀ b : B, G.Adj b.1 w.1 ↔ b = u ∨ b = v, fun _ _ ↦ by
    ext; simp only [or_comm]⟩

private lemma pairAdjPred_mk {V : Type*} (G : SimpleGraph V) (B W : Set V) (u v : B) (w : W) :
    pairAdjPred G B W s(u, v) w ↔ ∀ b : B, G.Adj b.1 w.1 ↔ b = u ∨ b = v := Iff.rfl

private def isZeroOnPair {B : Type*} (g : B → ℤ) : Sym2 B → Prop :=
  Sym2.lift ⟨fun u v ↦ g u = g v, fun _ _ ↦ propext eq_comm⟩

private lemma isZeroOnPair_mk {B : Type*} (g : B → ℤ) (u v : B) :
    isZeroOnPair g s(u, v) ↔ g u = g v := Iff.rfl

/-- Edge-factorization of the bipartite single-class marginal weight `2 ^ t_B(g)` for any lazy
function `g` on `bipartiteAuxGraph G B`. -/
theorem two_pow_constNeighborCount_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B W : Set V) [Fintype W] [Fintype (bipartiteAuxGraph G B).edgeSet]
    (hBW : G.IsBipartiteWith B W) (hBip : (bipartiteAuxGraph G B).IsBipartite)
    (g : B → ℤ) (hg : ∀ u v : B, (bipartiteAuxGraph G B).Adj u v → |g u - g v| ≤ 1) :
    (2 : ℝ) ^ constNeighborCount G W g =
      (2 : ℝ) ^ singleNeighborCount G B W *
        ∏ e ∈ (bipartiteAuxGraph G B).edgeFinset,
          edgeWeightOnPair (bipartiteAuxEdgeLambda G B W) g e := by
  classical
  let S := bipartiteAuxGraph G B
  let fiber : Sym2 B → Finset W := fun e ↦ Finset.univ.filter (fun w : W ↦ pairAdjPred G B W e w)
  have hfiber_card : ∀ e : Sym2 B, (fiber e).card = commonNeighborCount G B W e := fun e ↦ by
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [commonNeighborCount_mk, Nat.card_eq_fintype_card]
      exact (Fintype.card_of_subtype (fiber s(u, v))
        (fun w ↦ by simp [fiber, pairAdjPred_mk])).symm
  have hdisj : Set.PairwiseDisjoint (S.edgeFinset : Set (Sym2 B)) fiber := by
    intro e₁ _ e₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    apply hne
    induction e₁ using Sym2.inductionOn with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.inductionOn with
      | _ u₂ v₂ =>
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and,
          pairAdjPred_mk] at hw₁ hw₂
        rw [Sym2.eq_iff]
        have h1u := (hw₁ u₂).mp ((hw₂ u₂).mpr (Or.inl rfl))
        have h1v := (hw₁ v₂).mp ((hw₂ v₂).mpr (Or.inr rfl))
        have h2u := (hw₂ u₁).mp ((hw₁ u₁).mpr (Or.inl rfl))
        have h2v := (hw₂ v₁).mp ((hw₁ v₁).mpr (Or.inr rfl))
        tauto
  have hmem_fiber_not_le : ∀ e ∈ S.edgeFinset, ∀ w ∈ fiber e,
      ¬ (Nat.card {b : B // G.Adj b.1 w.1} ≤ 1) := by
    intro e he w hw hle
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, bipartiteAuxGraph_adj] at he
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, pairAdjPred_mk] at hw
      have hFinN : Fintype {b : B // G.Adj b.1 w.1} := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton] at hle
      exact he.1 (congrArg Subtype.val
        (hle.elim ⟨u, (hw u).mpr (Or.inl rfl)⟩ ⟨v, (hw v).mpr (Or.inr rfl)⟩))
  have hconst_iff_of_mem : ∀ e ∈ S.edgeFinset, ∀ w ∈ fiber e,
      (∀ a b : B, G.Adj a.1 w.1 → G.Adj b.1 w.1 → g a = g b) ↔ isZeroOnPair g e := by
    intro e _ w hw
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, pairAdjPred_mk] at hw
      rw [isZeroOnPair_mk]
      refine ⟨fun h ↦ h u v ((hw u).mpr (Or.inl rfl)) ((hw v).mpr (Or.inr rfl)),
        fun huv a b ha hb ↦ ?_⟩
      rcases (hw a).mp ha with rfl | rfl <;> rcases (hw b).mp hb with rfl | rfl <;> simp [huv]
  let W₁ : Finset W := Finset.univ.filter (fun w : W ↦ Nat.card {b : B // G.Adj b.1 w.1} ≤ 1)
  let E₀ : Finset (Sym2 B) := S.edgeFinset.filter (isZeroOnPair g)
  let Wconst : Finset W :=
    Finset.univ.filter (fun w : W ↦ ∀ a b : B, G.Adj a.1 w.1 → G.Adj b.1 w.1 → g a = g b)
  have hWconst_eq : Wconst = W₁ ∪ E₀.biUnion fiber := by
    ext w
    simp only [Wconst, W₁, E₀, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hgw
      by_cases hle : Nat.card {b : B // G.Adj b.1 w.1} ≤ 1
      · exact Or.inl hle
      · right
        have hFinN : Fintype {b : B // G.Adj b.1 w.1} := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton,
          not_subsingleton_iff_nontrivial] at hle
        obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, huv⟩ := hle
        have huv' : u ≠ v := fun h ↦ huv (Subtype.ext h)
        have he : s(u, v) ∈ S.edgeFinset := by
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, bipartiteAuxGraph_adj]
          exact ⟨huv', w.1, Set.disjoint_right.mp hBW.disjoint w.2, hu, hv⟩
        have hwf : w ∈ fiber s(u, v) := by
          simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, pairAdjPred_mk]
          intro b
          refine ⟨fun hb ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ hu) (fun h ↦ h ▸ hv)⟩
          rcases bipartiteAux_neighbor_pairwise_eq hBW hBip w hb hu hv with
            hbu | hbv | huv''
          · exact Or.inl hbu
          · exact Or.inr hbv
          · exact False.elim (huv' huv'')
        exact ⟨s(u, v), ⟨he, (hconst_iff_of_mem s(u, v) he w hwf).mp hgw⟩, hwf⟩
    · rintro (hle | ⟨e, ⟨he, hzero⟩, hwf⟩)
      · intro a b ha hb
        have hFinN : Fintype {b : B // G.Adj b.1 w.1} := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton] at hle
        exact congrArg g (congrArg Subtype.val (hle.elim ⟨a, ha⟩ ⟨b, hb⟩))
      · exact (hconst_iff_of_mem e he w hwf).mpr hzero
  have hdisj_union : Disjoint W₁ (E₀.biUnion fiber) := by
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [W₁, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁
    obtain ⟨e, he, hwf⟩ := Finset.mem_biUnion.mp hw₂
    exact hmem_fiber_not_le e (Finset.mem_filter.mp he).1 w hwf hw₁
  have hcard_const : constNeighborCount G W g =
      singleNeighborCount G B W + ∑ e ∈ E₀, commonNeighborCount G B W e := by
    rw [constNeighborCount_def, singleNeighborCount_def, Nat.card_eq_fintype_card,
      Fintype.card_of_subtype W₁ (fun _ ↦ by simp [W₁])]
    have hWconst_card :
        ((Finset.univ : Finset W).filter
          (fun w ↦ ∀ u₁ u₂ : B, G.Adj u₁.1 w.1 → G.Adj u₂.1 w.1 → g u₁ = g u₂)).card =
          Wconst.card := rfl
    rw [hWconst_card, hWconst_eq, Finset.card_union_of_disjoint hdisj_union,
      Finset.card_biUnion (hdisj.subset (Finset.filter_subset _ _))]
    exact congrArg (W₁.card + ·) (Finset.sum_congr rfl fun e _ ↦ hfiber_card e)
  have hprod : ∏ e ∈ S.edgeFinset, edgeWeightOnPair (bipartiteAuxEdgeLambda G B W) g e =
      ∏ e ∈ E₀, (2 : ℝ) ^ commonNeighborCount G B W e := by
    rw [← Finset.prod_filter_mul_prod_filter_not S.edgeFinset (isZeroOnPair g)]
    have hones : ∏ e ∈ S.edgeFinset.filter (fun e ↦ ¬ isZeroOnPair g e),
        edgeWeightOnPair (bipartiteAuxEdgeLambda G B W) g e = 1 :=
      Finset.prod_eq_one fun e he ↦ by
        rw [Finset.mem_filter] at he
        induction e using Sym2.inductionOn with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, isZeroOnPair_mk] at he
          have hle := abs_le.mp (hg u v he.1)
          have hne0 : g u - g v ≠ 0 := sub_ne_zero.mpr he.2
          rw [edgeWeightOnPair_mk, edgeModelStepWeight_def]
          split_ifs with h0 h1
          · exact False.elim (hne0 h0)
          · rfl
          · exfalso; apply h1; rw [abs_eq (by omega : (0 : ℤ) ≤ 1)]; omega
    have hzeros : ∏ e ∈ E₀, edgeWeightOnPair (bipartiteAuxEdgeLambda G B W) g e =
        ∏ e ∈ E₀, (2 : ℝ) ^ commonNeighborCount G B W e :=
      Finset.prod_congr rfl fun e he ↦ by
        rw [Finset.mem_filter] at he
        induction e using Sym2.inductionOn with
        | _ u v =>
          rw [isZeroOnPair_mk] at he
          simp [edgeWeightOnPair_mk, edgeModelStepWeight_def, bipartiteAuxEdgeLambda_def,
            sub_eq_zero.mpr he.2]
    rw [hzeros, hones, mul_one]
  rw [hcard_const, pow_add, hprod, Finset.prod_pow_eq_pow_sum]

/-- The number of vertices `w : W` having a unique neighbor in `B`. -/
noncomputable def unitNeighborCount {V : Type*} (G : SimpleGraph V)
    (B W : Set V) : ℕ :=
  Nat.card {w : W // Nat.card {b : B // G.Adj b.1 w.1} = 1}

/-- Definitional equation for `unitNeighborCount`. -/
theorem unitNeighborCount_def {V : Type*} (G : SimpleGraph V) (B W : Set V) :
    unitNeighborCount G B W =
      Nat.card {w : W // Nat.card {b : B // G.Adj b.1 w.1} = 1} :=
  rfl

/-- On a connected bipartite graph with at least two vertices, `singleNeighborCount` equals
`unitNeighborCount`. -/
theorem singleNeighborCount_eq_unitNeighborCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} {B W : Set V} (hBW : G.IsBipartiteWith B W)
    (hConn : G.Connected) (hCard : 2 ≤ Fintype.card V) :
    singleNeighborCount G B W = unitNeighborCount G B W := by
  rw [singleNeighborCount_def, unitNeighborCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ ?_)
  obtain ⟨b, hb⟩ := exists_neighbor_in_B_of_connected hBW hConn hCard w
  have hpos : 0 < Nat.card {b : B // G.Adj b.1 w.1} := by
    have : Nonempty {b : B // G.Adj b.1 w.1} := ⟨⟨b, hb⟩⟩
    exact Nat.card_pos
  omega

end BipartiteAuxiliary

/-! ### 3. Boundary Extensions and Partition Function -/

section BoundaryExtensions

private noncomputable def boundaryFinset (V : Type*) [Fintype V] (U : Set V) : Finset V := by
  classical
  exact Finset.univ.filter (· ∈ U)

private lemma mem_boundaryFinset {V : Type*} [Fintype V] {U : Set V} {v : V} :
    v ∈ boundaryFinset V U ↔ v ∈ U := by
  classical
  simp [boundaryFinset]

private lemma boundaryFinset_nonempty {V : Type*} [Fintype V] {U : Set V}
    (hU_ne : U.Nonempty) : (boundaryFinset V U).Nonempty :=
  let ⟨u, hu⟩ := hU_ne; ⟨u, mem_boundaryFinset.mpr hu⟩

private noncomputable def boundaryMin (V : Type*) [Fintype V] (U : Set V)
    (hU_ne : U.Nonempty) (h : V → ℤ) : ℤ :=
  ((boundaryFinset V U).image h).min' (Finset.image_nonempty.mpr (boundaryFinset_nonempty hU_ne))

private noncomputable def boundaryMax (V : Type*) [Fintype V] (U : Set V)
    (hU_ne : U.Nonempty) (h : V → ℤ) : ℤ :=
  ((boundaryFinset V U).image h).max' (Finset.image_nonempty.mpr (boundaryFinset_nonempty hU_ne))

private noncomputable def boundarySpread (V : Type*) [Fintype V] (U : Set V)
    (hU_ne : U.Nonempty) (h : V → ℤ) : ℤ :=
  boundaryMax V U hU_ne h - boundaryMin V U hU_ne h

private lemma boundaryMin_le {V : Type*} [Fintype V] {U : Set V}
    (hU_ne : U.Nonempty) (h : V → ℤ) {u : V} (hu : u ∈ U) :
    boundaryMin V U hU_ne h ≤ h u :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨u, mem_boundaryFinset.mpr hu, rfl⟩)

private lemma le_boundaryMax {V : Type*} [Fintype V] {U : Set V}
    (hU_ne : U.Nonempty) (h : V → ℤ) {u : V} (hu : u ∈ U) :
    h u ≤ boundaryMax V U hU_ne h :=
  Finset.le_max' _ _ (Finset.mem_image.mpr ⟨u, mem_boundaryFinset.mpr hu, rfl⟩)

private lemma boundarySpread_nonneg {V : Type*} [Fintype V] {U : Set V}
    (hU_ne : U.Nonempty) (h : V → ℤ) : 0 ≤ boundarySpread V U hU_ne h := by
  have ⟨u, hu⟩ := hU_ne
  exact sub_nonneg.mpr ((boundaryMin_le hU_ne h hu).trans (le_boundaryMax hU_ne h hu))

private lemma abs_sub_le_boundarySpread {V : Type*} [Fintype V] {U : Set V}
    (hU_ne : U.Nonempty) (h : V → ℤ) {u₁ u₂ : V} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) :
    |h u₁ - h u₂| ≤ boundarySpread V U hU_ne h := by
  have h1min := boundaryMin_le hU_ne h hu₁
  have h1max := le_boundaryMax hU_ne h hu₁
  have h2min := boundaryMin_le hU_ne h hu₂
  have h2max := le_boundaryMax hU_ne h hu₂
  change |h u₁ - h u₂| ≤ boundaryMax V U hU_ne h - boundaryMin V U hU_ne h
  rw [abs_le]
  omega

private lemma boundarySpread_zero {V : Type*} [Fintype V] {U : Set V}
    (hU_ne : U.Nonempty) : boundarySpread V U hU_ne 0 = 0 := by
  have ⟨u, hu⟩ := hU_ne
  have hmin : boundaryMin V U hU_ne 0 = 0 := le_antisymm (by simpa using boundaryMin_le hU_ne 0 hu)
    (Finset.le_min' _ _ _ fun _ hy ↦ by obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hy; exact le_rfl)
  have hmax : boundaryMax V U hU_ne 0 = 0 := le_antisymm
    (Finset.max'_le _ _ _ fun _ hy ↦ by obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hy; exact le_rfl)
    (by simpa using le_boundaryMax hU_ne 0 hu)
  change boundaryMax V U hU_ne 0 - boundaryMin V U hU_ne 0 = 0
  rw [hmax, hmin, sub_zero]

private lemma abs_sub_le_walk_length {V : Type*} {H : SimpleGraph V} {x : V → ℤ}
    (hx : ∀ u v : V, H.Adj u v → |x u - x v| ≤ 1) {a b : V} (p : H.Walk a b) :
    |x a - x b| ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons u v w huv q ih =>
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      |x u - x w| = |(x u - x v) + (x v - x w)| := by ring_nf
      _ ≤ |x u - x v| + |x v - x w| := abs_add_le _ _
      _ ≤ 1 + (q.length : ℤ) := add_le_add (hx u v huv) ih
      _ = (q.length : ℤ) + 1 := add_comm _ _

/-- The finite set of `1`-Lipschitz integer extensions on `H` matching `h` on `U`. -/
noncomputable def boundaryExtensions {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (U : Set V) (h : V → ℤ) : Finset (V → ℤ) := by
  classical
  exact (if hU : (Finset.univ.filter (· ∈ U)).Nonempty then
    Fintype.piFinset (fun _ : V ↦ Finset.Icc
      (((Finset.univ.filter (· ∈ U)).image h).min' (Finset.image_nonempty.mpr hU) -
        Fintype.card V)
      (((Finset.univ.filter (· ∈ U)).image h).max' (Finset.image_nonempty.mpr hU) +
        Fintype.card V))
  else ∅).filter (fun x ↦ (∀ u ∈ U, x u = h u) ∧ (∀ u v : V, H.Adj u v → |x u - x v| ≤ 1))

/-- Definitional equation for `boundaryExtensions`. -/
theorem boundaryExtensions_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (U : Set V) (h : V → ℤ) :
    boundaryExtensions H U h = by
      classical
      exact (if hU : (Finset.univ.filter (· ∈ U)).Nonempty then
        Fintype.piFinset (fun _ : V ↦ Finset.Icc
          (((Finset.univ.filter (· ∈ U)).image h).min' (Finset.image_nonempty.mpr hU) -
            Fintype.card V)
          (((Finset.univ.filter (· ∈ U)).image h).max' (Finset.image_nonempty.mpr hU) +
            Fintype.card V))
      else ∅).filter
        (fun x ↦ (∀ u ∈ U, x u = h u) ∧ (∀ u v : V, H.Adj u v → |x u - x v| ≤ 1)) := rfl

/-- Membership characterization for `boundaryExtensions` when `U` is nonempty and meets every
connected component of `H`. -/
@[simp]
theorem mem_boundaryExtensions_iff {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {U : Set V} (hU_ne : U.Nonempty)
    (hU_meet : ∀ v : V, ∃ u ∈ U, H.Reachable v u) {h x : V → ℤ} :
    x ∈ boundaryExtensions H U h ↔
      (∀ u ∈ U, x u = h u) ∧ (∀ u v : V, H.Adj u v → |x u - x v| ≤ 1) := by
  classical
  have hUfin : (Finset.univ.filter (· ∈ U)).Nonempty :=
    let ⟨u, hu⟩ := hU_ne; ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  rw [boundaryExtensions_def, Finset.mem_filter]
  split_ifs
  rw [Fintype.mem_piFinset]
  refine ⟨fun hmem ↦ hmem.2, fun ⟨hU', hLip⟩ ↦ ⟨fun v ↦ ?_, hU', hLip⟩⟩
  obtain ⟨u, hu, hreach⟩ := hU_meet v
  obtain ⟨p, hp⟩ := hreach.symm.exists_isPath
  have hwalk := (abs_sub_le_walk_length hLip p).trans (Int.ofNat_le.mpr (le_of_lt hp.length_lt))
  have hmin : (Finset.image h (Finset.univ.filter (· ∈ U))).min'
      (Finset.image_nonempty.mpr hUfin) ≤ h u :=
    Finset.min'_le _ _ (Finset.mem_image.mpr
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩, rfl⟩)
  have hmax : h u ≤ (Finset.image h (Finset.univ.filter (· ∈ U))).max'
      (Finset.image_nonempty.mpr hUfin) :=
    Finset.le_max' _ _ (Finset.mem_image.mpr
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩, rfl⟩)
  rw [hU' u hu, abs_le] at hwalk
  rw [Finset.mem_Icc]
  omega

/-- The boundary partition function `Z_H(h)`, summing the edge-factorized weight over all
`1`-Lipschitz integer extensions on `H` matching `h` on `U`. -/
noncomputable def boundaryPartition {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [Fintype H.edgeSet] (U : Set V) (lam : Sym2 V → ℝ) (h : V → ℤ) : ℝ :=
  ∑ x ∈ boundaryExtensions H U h, ∏ e ∈ H.edgeFinset, edgeWeightOnPair lam x e

/-- Definitional equation for `boundaryPartition`. -/
theorem boundaryPartition_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [Fintype H.edgeSet] (U : Set V) (lam : Sym2 V → ℝ) (h : V → ℤ) :
    boundaryPartition H U lam h =
      ∑ x ∈ boundaryExtensions H U h, ∏ e ∈ H.edgeFinset, edgeWeightOnPair lam x e := rfl

/-- When all edge parameters on `H` are nonnegative, `boundaryPartition H U lam h ≥ 0`. -/
theorem boundaryPartition_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [Fintype H.edgeSet] (U : Set V) (lam : Sym2 V → ℝ)
    (hlam : ∀ e ∈ H.edgeFinset, 0 ≤ lam e) (h : V → ℤ) :
    0 ≤ boundaryPartition H U lam h :=
  Finset.sum_nonneg fun x _ ↦ Finset.prod_nonneg fun e he ↦
    edgeWeightOnPair_nonneg_of_le x (hlam e he)

/-- With zero boundary values and `λ_e ≥ 2` on `H`, `boundaryPartition H U lam 0` is strictly
positive. -/
theorem boundaryPartition_pos {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [Fintype H.edgeSet] (U : Set V)
    (hU_ne : U.Nonempty) (hU_meet : ∀ v : V, ∃ u ∈ U, H.Reachable v u)
    (lam : Sym2 V → ℝ) (hlam : ∀ e ∈ H.edgeFinset, 2 ≤ lam e) :
    0 < boundaryPartition H U lam 0 := by
  rw [boundaryPartition_def]
  have h0mem : (0 : V → ℤ) ∈ boundaryExtensions H U 0 :=
    (mem_boundaryExtensions_iff hU_ne hU_meet).mpr ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ by simp⟩
  have h0pos : 0 < ∏ e ∈ H.edgeFinset, edgeWeightOnPair lam (0 : V → ℤ) e :=
    Finset.prod_pos fun e he ↦ by rw [edgeWeightOnPair_zero]; linarith [hlam e he]
  exact lt_of_lt_of_le h0pos (Finset.single_le_sum
    (fun x _ ↦ Finset.prod_nonneg fun e he ↦
      edgeWeightOnPair_nonneg_of_le x (by linarith [hlam e he])) h0mem)

end BoundaryExtensions

/-! ### 4. Cyclic Group Fourier Expansion and Tree-Path Lift -/

section FourierProof

private noncomputable def fourierEdgeCoeff (N : ℕ) [NeZero N] (r : ℝ) (j : ZMod N) : ℂ :=
  (r : ℂ) + ZMod.stdAddChar j + ZMod.stdAddChar (-j)

private noncomputable def periodizedStepWeight (N : ℕ) [NeZero N] (r : ℝ) (k : ZMod N) : ℂ :=
  (N : ℂ)⁻¹ * ∑ j : ZMod N, fourierEdgeCoeff N r j * ZMod.stdAddChar (j * k)

private lemma fourierEdgeCoeff_eq_ofReal (N : ℕ) [NeZero N] (r : ℝ) (j : ZMod N) :
    fourierEdgeCoeff N r j =
      ((r + 2 * Real.cos (2 * Real.pi * ((j.val : ℤ) : ℝ) / N) : ℝ) : ℂ) := by
  have hj : ((j.val : ℤ) : ZMod N) = j := by simp
  have hnj : ((-((j.val : ℤ)) : ℤ) : ZMod N) = -j := by simp
  set θ : ℝ := 2 * Real.pi * ((j.val : ℤ) : ℝ) / N
  have h1 : ZMod.stdAddChar j = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← hj, ZMod.stdAddChar_coe]
    congr 1; simp only [θ, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_intCast, Complex.ofReal_natCast]; ring
  have h2 : ZMod.stdAddChar (-j) = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    rw [← hnj, ZMod.stdAddChar_coe]
    congr 1; simp only [θ, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_intCast, Complex.ofReal_natCast, Int.cast_neg]; ring
  rw [fourierEdgeCoeff, h1, h2]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]; ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring

private lemma fourierEdgeCoeff_nonneg (N : ℕ) [NeZero N] {r : ℝ} (hr : 2 ≤ r) (j : ZMod N) :
    0 ≤ (fourierEdgeCoeff N r j).re ∧ (fourierEdgeCoeff N r j).im = 0 := by
  rw [fourierEdgeCoeff_eq_ofReal, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨by linarith [Real.neg_one_le_cos (2 * Real.pi * ((j.val : ℤ) : ℝ) / N)], rfl⟩

private lemma intCast_eq_iff_of_abs_sub_lt (N : ℕ) {a b : ℤ}
    (hab : |a - b| < (N : ℤ)) (hmod : (a : ZMod N) = (b : ZMod N)) : a = b := by
  have hzero : ((a - b : ℤ) : ZMod N) = 0 := by push_cast; exact sub_eq_zero.mpr hmod
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
  by_contra hne
  have hle : N ≤ (a - b).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) (Int.natCast_dvd.mp hzero)
  have hle' : (N : ℤ) ≤ |a - b| := by rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr hle
  omega

private lemma zmod_zero_one_neg_one_ne {N : ℕ} (hN : 5 ≤ N) :
    (0 : ZMod N) ≠ 1 ∧ (0 : ZMod N) ≠ -1 ∧ (1 : ZMod N) ≠ -1 := by
  have hchk : ∀ a b : ℤ, |a - b| < 5 → (a : ZMod N) = (b : ZMod N) → a = b :=
    fun a b hab ↦ intCast_eq_iff_of_abs_sub_lt N (by omega)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := hchk 0 1 (by norm_num) (by simpa using h); omega
  · have := hchk 0 (-1) (by norm_num) (by simpa using h); omega
  · have := hchk 1 (-1) (by norm_num) (by simpa using h); omega

private lemma periodizedStepWeight_eq {N : ℕ} [NeZero N] (hN : 5 ≤ N) (r : ℝ) (k : ZMod N) :
    periodizedStepWeight N r k =
      if k = 0 then (r : ℂ) else if k = 1 ∨ k = -1 then 1 else 0 := by
  classical
  let Φ : ZMod N → ℂ := fun x ↦ if x = 0 then (r : ℂ) else if x = 1 ∨ x = -1 then 1 else 0
  obtain ⟨h01, h0m1, h1m1⟩ := zmod_zero_one_neg_one_ne hN
  have hdft : ∀ j : ZMod N, ZMod.dft Φ j = fourierEdgeCoeff N r j := by
    intro j
    rw [ZMod.dft_apply]
    simp_rw [mul_comm _ j]
    have hsum : ∑ x : ZMod N, ZMod.stdAddChar (-(j * x)) • Φ x =
        ZMod.stdAddChar (-(j * 0)) • Φ 0 +
          (ZMod.stdAddChar (-(j * 1)) • Φ 1 + ZMod.stdAddChar (-(j * (-1))) • Φ (-1)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod N)),
        ← Finset.add_sum_erase (Finset.univ.erase 0) _
          (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
        ← Finset.add_sum_erase ((Finset.univ.erase 0).erase 1) _
          (Finset.mem_erase.mpr ⟨h1m1.symm, Finset.mem_erase.mpr ⟨h0m1.symm, Finset.mem_univ _⟩⟩)]
      have hrest : ∑ x ∈ ((Finset.univ.erase 0).erase 1).erase (-1),
          ZMod.stdAddChar (-(j * x)) • Φ x = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hx
        simp [Φ, hx.1, hx.2.1, hx.2.2.1]
      rw [hrest, add_zero]
    rw [hsum, (by simp [Φ] : Φ 0 = (r : ℂ)), (by simp [Φ, h01.symm] : Φ 1 = 1),
      (by simp [Φ, h0m1.symm] : Φ (-1) = 1)]
    simp only [smul_eq_mul, mul_zero, neg_zero, AddChar.map_zero_eq_one, one_mul,
      mul_one, mul_neg, neg_neg, fourierEdgeCoeff]
    ring
  have hinv := congrFun (ZMod.dft.symm_apply_apply Φ) k
  rw [ZMod.invDFT_apply] at hinv
  simp only [smul_eq_mul] at hinv
  rw [periodizedStepWeight, ← (Finset.sum_congr rfl fun j _ ↦ by
    rw [hdft j, mul_comm] :
      ∑ j : ZMod N, ZMod.stdAddChar (j * k) * (ZMod.dft Φ) j =
        ∑ j : ZMod N, fourierEdgeCoeff N r j * ZMod.stdAddChar (j * k)), hinv]

private lemma periodizedStepWeight_intCast {N : ℕ} [NeZero N] (hN : 5 ≤ N) (r : ℝ)
    {δ : ℤ} (hδ : |δ| ≤ 1) :
    periodizedStepWeight N r (δ : ZMod N) =
      ((if δ = 0 then r else if |δ| = 1 then 1 else 0 : ℝ) : ℂ) := by
  rw [periodizedStepWeight_eq hN]
  obtain ⟨h01, h0m1, _⟩ := zmod_zero_one_neg_one_ne hN
  rw [abs_le] at hδ
  rcases (by omega : δ = -1 ∨ δ = 0 ∨ δ = 1) with rfl | rfl | rfl
  · simp [h0m1.symm]
  · simp
  · simp [h01.symm]

private lemma periodizedStepWeight_nonneg {N : ℕ} [NeZero N] (hN : 5 ≤ N) {r : ℝ}
    (hr : 0 ≤ r) (k : ZMod N) :
    0 ≤ (periodizedStepWeight N r k).re ∧ (periodizedStepWeight N r k).im = 0 := by
  rw [periodizedStepWeight_eq hN]
  split_ifs <;> simp [hr]

private lemma periodizedStepWeight_eq_zero_of_not_exists {N : ℕ} [NeZero N] (hN : 5 ≤ N)
    (r : ℝ) {k : ZMod N} (hk : ¬ ∃ δ : ℤ, |δ| ≤ 1 ∧ (δ : ZMod N) = k) :
    periodizedStepWeight N r k = 0 := by
  rw [periodizedStepWeight_eq hN]
  split_ifs with hk0 hk1
  · exact False.elim (hk ⟨0, by norm_num, by simpa using hk0.symm⟩)
  · rcases hk1 with rfl | rfl
    · exact False.elim (hk ⟨1, by norm_num, by norm_num⟩)
    · exact False.elim (hk ⟨-1, by norm_num, by norm_num⟩)
  · rfl

private noncomputable def edgeSrc {V : Type*} (e : Sym2 V) : V := e.out.1

private noncomputable def edgeDst {V : Type*} (e : Sym2 V) : V := e.out.2

private lemma mk_edgeSrc_edgeDst {V : Type*} (e : Sym2 V) :
    s(edgeSrc e, edgeDst e) = e := Quot.out_eq e

private def zmodExtend {V : Type*} (U : Set V) [DecidablePred (· ∈ U)] {N : ℕ}
    (y : {v : V // v ∉ U} → ZMod N) (h : V → ℤ) (v : V) : ZMod N :=
  if hv : v ∈ U then (h v : ZMod N) else y ⟨v, hv⟩

private noncomputable def edgeFreqDiv {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [Fintype H.edgeSet] {N : ℕ} (η : H.edgeFinset → ZMod N) (v : V) : ZMod N :=
  ∑ e : H.edgeFinset,
    ((if edgeSrc e.1 = v then η e else 0) - (if edgeDst e.1 = v then η e else 0))

private lemma sum_mul_edgeFreqDiv {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [Fintype H.edgeSet] {N : ℕ} (z : V → ZMod N)
    (η : H.edgeFinset → ZMod N) :
    ∑ e : H.edgeFinset, η e * (z (edgeSrc e.1) - z (edgeDst e.1)) =
      ∑ v : V, z v * edgeFreqDiv H η v := by
  simp only [edgeFreqDiv, Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
  conv_rhs => arg 1; rw [Finset.sum_comm]
  conv_rhs => arg 2; rw [Finset.sum_comm]
  congr 1
  · exact Finset.sum_congr rfl fun e _ ↦ by simp [mul_comm]
  · exact Finset.sum_congr rfl fun e _ ↦ by simp [mul_comm]

private noncomputable def zmodPartition {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [Fintype H.edgeSet] (U : Set V) [DecidablePred (· ∈ U)]
    (N : ℕ) [NeZero N] (lam : Sym2 V → ℝ) (h : V → ℤ) : ℂ :=
  ∑ y : {v : V // v ∉ U} → ZMod N,
    ∏ e ∈ H.edgeFinset,
      periodizedStepWeight N (lam e)
        (zmodExtend U y h (edgeSrc e) - zmodExtend U y h (edgeDst e))

private lemma prod_real_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, 0 ≤ (f i).re ∧ (f i).im = 0) :
    0 ≤ (∏ i ∈ s, f i).re ∧ (∏ i ∈ s, f i).im = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hes ih =>
    rw [Finset.prod_insert hes, Complex.mul_re, Complex.mul_im]
    obtain ⟨h1, hi1⟩ := hf i (Finset.mem_insert_self i s)
    obtain ⟨h2, hi2⟩ := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    rw [hi1, hi2]
    exact ⟨by nlinarith, by ring⟩

private lemma zmodPartition_real_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [Fintype H.edgeSet] (U : Set V) [DecidablePred (· ∈ U)]
    (N : ℕ) [NeZero N] (hN : 5 ≤ N) (lam : Sym2 V → ℝ)
    (hlam : ∀ e ∈ H.edgeFinset, 0 ≤ lam e) (h : V → ℤ) :
    0 ≤ (zmodPartition H U N lam h).re ∧ (zmodPartition H U N lam h).im = 0 := by
  rw [zmodPartition, Complex.re_sum, Complex.im_sum]
  have hprod := fun y ↦ prod_real_nonneg H.edgeFinset
    (fun e ↦ periodizedStepWeight N (lam e)
      (zmodExtend U y h (edgeSrc e) - zmodExtend U y h (edgeDst e)))
    (fun e he ↦ periodizedStepWeight_nonneg hN (hlam e he) _)
  exact ⟨Finset.sum_nonneg fun y _ ↦ (hprod y).1, Finset.sum_eq_zero fun y _ ↦ (hprod y).2⟩

private lemma zmod_sum_stdAddChar_mul {N : ℕ} [NeZero N] (t : ZMod N) :
    ∑ c : ZMod N, ZMod.stdAddChar (c * t) = if t = 0 then (N : ℂ) else 0 := by
  split_ifs with ht
  · simp [ht]
  · simp_rw [mul_comm _ t]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N ht)

private lemma stdAddChar_sum_eq_prod {N : ℕ} [NeZero N] {ι : Type*}
    (s : Finset ι) (f : ι → ZMod N) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.sum_insert his, Finset.prod_insert his, AddChar.map_add_eq_mul, ih]

private lemma zmodPartition_fourier_expansion {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [Fintype H.edgeSet] (U : Set V) [DecidablePred (· ∈ U)]
    (N : ℕ) [NeZero N] (lam : Sym2 V → ℝ) (h : V → ℤ) :
    zmodPartition H U N lam h =
      (N : ℂ)⁻¹ ^ H.edgeFinset.card * (N : ℂ) ^ Fintype.card {v : V // v ∉ U} *
        ∑ η ∈ Finset.univ.filter (fun η : H.edgeFinset → ZMod N ↦
            ∀ v : V, v ∉ U → edgeFreqDiv H η v = 0),
          (∏ e : H.edgeFinset, fourierEdgeCoeff N (lam e.1) (η e)) *
            ZMod.stdAddChar (∑ u : {v : V // v ∈ U}, (h u.1 : ZMod N) * edgeFreqDiv H η u.1) := by
  classical
  have hinner_eq : ∀ y : {v : V // v ∉ U} → ZMod N,
      (∏ e ∈ H.edgeFinset, periodizedStepWeight N (lam e)
        (zmodExtend U y h (edgeSrc e) - zmodExtend U y h (edgeDst e))) =
      (N : ℂ)⁻¹ ^ H.edgeFinset.card *
        ∑ η : H.edgeFinset → ZMod N,
          (∏ e : H.edgeFinset, fourierEdgeCoeff N (lam e.1) (η e)) *
            ZMod.stdAddChar (∑ u : {v : V // v ∈ U}, (h u.1 : ZMod N) * edgeFreqDiv H η u.1) *
            ZMod.stdAddChar (∑ i : {v : V // v ∉ U}, y i * edgeFreqDiv H η i.1) := fun y ↦ by
    rw [← Finset.prod_coe_sort H.edgeFinset]
    simp_rw [periodizedStepWeight, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_coe]
    congr 1
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [Finset.prod_mul_distrib, ← stdAddChar_sum_eq_prod, sum_mul_edgeFreqDiv]
    have hvsplit : (∑ v : V, zmodExtend U y h v * edgeFreqDiv H η v) =
        (∑ u : {v : V // v ∈ U}, (h u.1 : ZMod N) * edgeFreqDiv H η u.1) +
        (∑ i : {v : V // v ∉ U}, y i * edgeFreqDiv H η i.1) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun v ↦ v ∈ U)
        (fun v ↦ zmodExtend U y h v * edgeFreqDiv H η v)]
      congr 1
      · exact Finset.sum_congr rfl fun u _ ↦ by simp [zmodExtend, u.2]
      · exact Finset.sum_congr rfl fun i _ ↦ by simp [zmodExtend, i.2]
    rw [hvsplit, AddChar.map_add_eq_mul, mul_assoc]
  rw [zmodPartition]
  simp_rw [hinner_eq]
  conv_lhs => rw [← Finset.mul_sum]
  rw [mul_assoc ((N : ℂ)⁻¹ ^ H.edgeFinset.card)]
  congr 1
  rw [Finset.sum_comm]
  have hy_sum : ∀ η : H.edgeFinset → ZMod N,
      (∑ y : {v : V // v ∉ U} → ZMod N,
        ZMod.stdAddChar (∑ i : {v : V // v ∉ U}, y i * edgeFreqDiv H η i.1)) =
      if ∀ v : V, v ∉ U → edgeFreqDiv H η v = 0 then
        (N : ℂ) ^ Fintype.card {v : V // v ∉ U}
      else 0 := fun η ↦ by
    simp_rw [stdAddChar_sum_eq_prod]
    rw [← Fintype.prod_sum
      (fun (i : {v : V // v ∉ U}) (c : ZMod N) ↦ ZMod.stdAddChar (c * edgeFreqDiv H η i.1))]
    simp_rw [zmod_sum_stdAddChar_mul]
    split_ifs with hdiv
    · simp [Finset.prod_congr rfl fun (i : {v : V // v ∉ U}) _ ↦
        ite_eq_left_of_eq_true _ _ (eq_true (hdiv i.1 i.2))]
    · push Not at hdiv
      obtain ⟨v, hvU, hv0⟩ := hdiv
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨v, hvU⟩ : {v : V // v ∉ U}))
        (ite_eq_right_of_eq_false _ _ (eq_false hv0))
  simp_rw [← Finset.mul_sum, hy_sum, mul_ite, mul_zero, ← Finset.sum_filter, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma zmodPartition_re_le_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [Fintype H.edgeSet] (U : Set V) [DecidablePred (· ∈ U)]
    (N : ℕ) [NeZero N] (hN : 5 ≤ N) (lam : Sym2 V → ℝ)
    (hlam : ∀ e ∈ H.edgeFinset, 2 ≤ lam e) (h : V → ℤ) :
    (zmodPartition H U N lam h).re ≤ (zmodPartition H U N lam 0).re := by
  have hlam0 : ∀ e ∈ H.edgeFinset, 0 ≤ lam e := fun e he ↦ by linarith [hlam e he]
  obtain ⟨hre, him⟩ := zmodPartition_real_nonneg H U N hN lam hlam0 h
  have hnorm_eq : (zmodPartition H U N lam h).re = ‖zmodPartition H U N lam h‖ := by
    conv_rhs => rw [(Complex.ext rfl him : zmodPartition H U N lam h =
      ((zmodPartition H U N lam h).re : ℂ))]
    rw [Complex.norm_of_nonneg hre]
  rw [hnorm_eq, zmodPartition_fourier_expansion, zmodPartition_fourier_expansion]
  simp_rw [(fun η : H.edgeFinset → ZMod N ↦ by simp : ∀ η : H.edgeFinset → ZMod N,
    ZMod.stdAddChar
      (∑ u : {v : V // v ∈ U}, (((0 : V → ℤ) u.1 : ℤ) : ZMod N) * edgeFreqDiv H η u.1) = 1),
    mul_one]
  let C : ℝ := (N : ℝ)⁻¹ ^ H.edgeFinset.card * (N : ℝ) ^ Fintype.card {v : V // v ∉ U}
  have hCnonneg : 0 ≤ C := by positivity
  rw [(by simp [C] : (N : ℂ)⁻¹ ^ H.edgeFinset.card * (N : ℂ) ^ Fintype.card {v : V // v ∉ U} =
      (C : ℂ)),
    norm_mul, Complex.norm_of_nonneg hCnonneg, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun η _ ↦ ?_))
    hCnonneg
  rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
  obtain ⟨hpre, hpim⟩ := prod_real_nonneg Finset.univ
    (fun e : H.edgeFinset ↦ fourierEdgeCoeff N (lam e.1) (η e))
    (fun e _ ↦ fourierEdgeCoeff_nonneg N (hlam e.1 e.2) (η e))
  rw [(Complex.ext rfl hpim :
    ∏ e : H.edgeFinset, fourierEdgeCoeff N (lam e.1) (η e) =
      ((∏ e : H.edgeFinset, fourierEdgeCoeff N (lam e.1) (η e)).re : ℂ)),
    Complex.norm_of_nonneg hpre, Complex.ofReal_re]

private def walkSignedSum {V : Type*} {G : SimpleGraph V} (δ : V → V → ℤ) :
    ∀ {a b : V}, G.Walk a b → ℤ
  | _, _, .nil => 0
  | a, _, .cons (v := c) _ p => δ c a + walkSignedSum δ p

private lemma abs_walkSignedSum_le {V : Type*} {G : SimpleGraph V} {δ : V → V → ℤ}
    (hδ : ∀ u v : V, |δ u v| ≤ 1) {a b : V} (p : G.Walk a b) :
    |walkSignedSum δ p| ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp [walkSignedSum]
  | @cons u v w _ q ih =>
    rw [walkSignedSum, Walk.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := hδ v u
    have h2 := abs_add_le (δ v u) (walkSignedSum δ q)
    omega

private lemma intCast_walkSignedSum {V : Type*} {G : SimpleGraph V} {N : ℕ}
    {δ : V → V → ℤ} {z : V → ZMod N}
    (hδ : ∀ {u v : V}, G.Adj u v → (δ u v : ZMod N) = z u - z v)
    {a b : V} (p : G.Walk a b) :
    (walkSignedSum δ p : ZMod N) = z b - z a := by
  induction p with
  | nil => simp [walkSignedSum]
  | @cons u v w huv q ih => rw [walkSignedSum, Int.cast_add, hδ huv.symm, ih]; ring

private lemma walk_diff_eq_of_adj_diff_eq {V : Type*} {G : SimpleGraph V} {f g : V → ℤ}
    (hfg : ∀ {u v : V}, G.Adj u v → f u - f v = g u - g v) {a b : V} (p : G.Walk a b) :
    f b - f a = g b - g a := by
  induction p with
  | nil => simp
  | @cons u v w huv q ih => have h1 := hfg huv.symm; omega

private lemma abs_sub_le_add (a b : ℤ) : |a - b| ≤ |a| + |b| := by
  rw [sub_eq_add_neg, ← abs_neg b]; exact abs_add_le a (-b)

private lemma exists_compBase {V : Type*} {H : SimpleGraph V} {U : Set V}
    (hU_meet : ∀ v : V, ∃ u ∈ U, H.Reachable v u) (C : H.ConnectedComponent) :
    ∃ u : V, u ∈ U ∧ H.connectedComponentMk u = C := by
  obtain ⟨v₀, rfl⟩ := C.exists_rep
  obtain ⟨u, hu, hreach⟩ := hU_meet v₀
  exact ⟨u, hu, ConnectedComponent.sound hreach.symm⟩

private noncomputable def compBase {V : Type*} {H : SimpleGraph V} {U : Set V}
    (hU_meet : ∀ v : V, ∃ u ∈ U, H.Reachable v u) (C : H.ConnectedComponent) : V :=
  Classical.choose (exists_compBase hU_meet C)

private lemma compBase_mem {V : Type*} {H : SimpleGraph V} {U : Set V}
    (hU_meet : ∀ v : V, ∃ u ∈ U, H.Reachable v u) (C : H.ConnectedComponent) :
    compBase hU_meet C ∈ U := (Classical.choose_spec (exists_compBase hU_meet C)).1

private lemma compBase_mk {V : Type*} {H : SimpleGraph V} {U : Set V}
    (hU_meet : ∀ v : V, ∃ u ∈ U, H.Reachable v u) (C : H.ConnectedComponent) :
    H.connectedComponentMk (compBase hU_meet C) = C :=
  (Classical.choose_spec (exists_compBase hU_meet C)).2

private noncomputable def chosenPath {V : Type*} {H : SimpleGraph V} {U : Set V}
    (hU_meet : ∀ v : V, ∃ u ∈ U, H.Reachable v u) (v : V) :
    H.Walk (compBase hU_meet (H.connectedComponentMk v)) v :=
  Classical.choose (ConnectedComponent.exact
    (compBase_mk hU_meet (H.connectedComponentMk v))).exists_isPath

private lemma chosenPath_isPath {V : Type*} {H : SimpleGraph V} {U : Set V}
    (hU_meet : ∀ v : V, ∃ u ∈ U, H.Reachable v u) (v : V) :
    (chosenPath hU_meet v).IsPath :=
  Classical.choose_spec (ConnectedComponent.exact
    (compBase_mk hU_meet (H.connectedComponentMk v))).exists_isPath

private def ValidZModExt {V : Type*} (H : SimpleGraph V) [Fintype H.edgeSet]
    (U : Set V) [DecidablePred (· ∈ U)] (N : ℕ) (h : V → ℤ)
    (y : {v : V // v ∉ U} → ZMod N) : Prop :=
  ∀ e ∈ H.edgeFinset, ∃ δ : ℤ, |δ| ≤ 1 ∧
    (δ : ZMod N) = zmodExtend U y h (edgeSrc e) - zmodExtend U y h (edgeDst e)

private noncomputable def zmodDirStep {V : Type*} (H : SimpleGraph V) [Fintype H.edgeSet]
    (U : Set V) [DecidablePred (· ∈ U)] (N : ℕ) (h : V → ℤ)
    (y : {v : V // v ∉ U} → ZMod N) (hy : ValidZModExt H U N h y) (a b : V) : ℤ := by
  classical
  exact if hadj : H.Adj a b then
    let e := s(a, b)
    let d : ℤ := Classical.choose (hy e (H.mem_edgeFinset.mpr hadj))
    if edgeSrc e = a then d else -d
  else 0

private lemma zmodDirStep_abs {V : Type*} (H : SimpleGraph V) [Fintype H.edgeSet]
    (U : Set V) [DecidablePred (· ∈ U)] (N : ℕ) (h : V → ℤ)
    (y : {v : V // v ∉ U} → ZMod N) (hy : ValidZModExt H U N h y) (a b : V) :
    |zmodDirStep H U N h y hy a b| ≤ 1 := by
  classical
  dsimp only [zmodDirStep]
  split_ifs with hadj
  · exact (Classical.choose_spec (hy s(a, b) (H.mem_edgeFinset.mpr hadj))).1
  · simpa [abs_neg] using (Classical.choose_spec (hy s(a, b) (H.mem_edgeFinset.mpr hadj))).1
  · simp

private lemma zmodDirStep_zmod {V : Type*} (H : SimpleGraph V) [Fintype H.edgeSet]
    (U : Set V) [DecidablePred (· ∈ U)] (N : ℕ) (h : V → ℤ)
    (y : {v : V // v ∉ U} → ZMod N) (hy : ValidZModExt H U N h y) {a b : V} (hadj : H.Adj a b) :
    (zmodDirStep H U N h y hy a b : ZMod N) = zmodExtend U y h a - zmodExtend U y h b := by
  classical
  dsimp only [zmodDirStep]
  set e := s(a, b)
  have hd := (Classical.choose_spec (hy e (H.mem_edgeFinset.mpr hadj))).2
  rcases Sym2.eq_iff.mp (mk_edgeSrc_edgeDst e) with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · split_ifs; rw [hd, ha, hb]
  · have hne : edgeSrc e ≠ a := hb ▸ hadj.ne'
    split_ifs; rw [Int.cast_neg, hd, hb, ha]; ring

private noncomputable def zmodLift {V : Type*} (H : SimpleGraph V) [Fintype H.edgeSet]
    (U : Set V) [DecidablePred (· ∈ U)] (hU_meet : ∀ v : V, ∃ u ∈ U, H.Reachable v u)
    (N : ℕ) (h : V → ℤ) (y : {v : V // v ∉ U} → ZMod N) (hy : ValidZModExt H U N h y)
    (v : V) : ℤ :=
  h (compBase hU_meet (H.connectedComponentMk v)) +
    walkSignedSum (zmodDirStep H U N h y hy) (chosenPath hU_meet v)

private lemma zmodLift_close {V : Type*} [Fintype V] (H : SimpleGraph V) [Fintype H.edgeSet]
    (U : Set V) [DecidablePred (· ∈ U)] (hU_meet : ∀ v : V, ∃ u ∈ U, H.Reachable v u)
    (N : ℕ) (h : V → ℤ) (y : {v : V // v ∉ U} → ZMod N) (hy : ValidZModExt H U N h y)
    (v : V) :
    |zmodLift H U hU_meet N h y hy v - h (compBase hU_meet (H.connectedComponentMk v))| ≤
      (Fintype.card V : ℤ) - 1 := by
  have hlen : ((chosenPath hU_meet v).length : ℤ) ≤ (Fintype.card V : ℤ) - 1 := by
    have := (chosenPath_isPath hU_meet v).length_lt
    omega
  rw [zmodLift, add_sub_cancel_left]
  exact (abs_walkSignedSum_le (zmodDirStep_abs H U N h y hy) (chosenPath hU_meet v)).trans hlen

private lemma zmodLift_zmod {V : Type*} (H : SimpleGraph V) [Fintype H.edgeSet]
    (U : Set V) [DecidablePred (· ∈ U)] (hU_meet : ∀ v : V, ∃ u ∈ U, H.Reachable v u)
    (N : ℕ) (h : V → ℤ) (y : {v : V // v ∉ U} → ZMod N) (hy : ValidZModExt H U N h y)
    (v : V) :
    (zmodLift H U hU_meet N h y hy v : ZMod N) = zmodExtend U y h v := by
  let u := compBase hU_meet (H.connectedComponentMk v)
  have huU : u ∈ U := compBase_mem hU_meet (H.connectedComponentMk v)
  have hwalk := intCast_walkSignedSum (zmodDirStep_zmod H U N h y hy) (chosenPath hU_meet v)
  rw [zmodLift, Int.cast_add, hwalk,
    (by simp [zmodExtend, huU] : zmodExtend U y h u = (h u : ZMod N))]
  ring

private lemma zmodLift_boundary {V : Type*} [Fintype V] (H : SimpleGraph V) [Fintype H.edgeSet]
    (U : Set V) [DecidablePred (· ∈ U)] (hU_ne : U.Nonempty)
    (hU_meet : ∀ v : V, ∃ u ∈ U, H.Reachable v u) (N : ℕ) (h : V → ℤ)
    (hN : 2 * (Fintype.card V : ℤ) + 2 * boundarySpread V U hU_ne h + 2 < (N : ℤ))
    (y : {v : V // v ∉ U} → ZMod N) (hy : ValidZModExt H U N h y)
    {v : V} (hvU : v ∈ U) :
    zmodLift H U hU_meet N h y hy v = h v := by
  set M : ℤ := (Fintype.card V : ℤ)
  set D : ℤ := boundarySpread V U hU_ne h
  have hN_lt : 2 * M + 2 * D + 2 < (N : ℤ) := hN
  clear hN
  let u := compBase hU_meet (H.connectedComponentMk v)
  have h1 := zmodLift_close H U hU_meet N h y hy v
  have h2 := abs_sub_le_boundarySpread hU_ne h (compBase_mem hU_meet (H.connectedComponentMk v)) hvU
  have htri : |zmodLift H U hU_meet N h y hy v - h v| ≤
      |zmodLift H U hU_meet N h y hy v - h u| + |h u - h v| := by
    simpa [sub_eq_add_neg, add_assoc] using
      abs_add_le (zmodLift H U hU_meet N h y hy v - h u) (h u - h v)
  exact intCast_eq_iff_of_abs_sub_lt N
    (lt_of_le_of_lt (htri.trans (add_le_add h1 h2)) (by omega))
    (by rw [zmodLift_zmod]; simp [zmodExtend, hvU])

private lemma zmodLift_adj_eq {V : Type*} [Fintype V] (H : SimpleGraph V) [Fintype H.edgeSet]
    (U : Set V) [DecidablePred (· ∈ U)] (hU_ne : U.Nonempty)
    (hU_meet : ∀ v : V, ∃ u ∈ U, H.Reachable v u) (N : ℕ) (h : V → ℤ)
    (hN : 2 * (Fintype.card V : ℤ) + 2 * boundarySpread V U hU_ne h + 2 < (N : ℤ))
    (y : {v : V // v ∉ U} → ZMod N) (hy : ValidZModExt H U N h y)
    {v₁ v₂ : V} (hadj : H.Adj v₁ v₂) :
    zmodLift H U hU_meet N h y hy v₁ - zmodLift H U hU_meet N h y hy v₂ =
      zmodDirStep H U N h y hy v₁ v₂ := by
  set M : ℤ := (Fintype.card V : ℤ)
  set D : ℤ := boundarySpread V U hU_ne h
  have hDnonneg : 0 ≤ D := boundarySpread_nonneg hU_ne h
  have hN_lt : 2 * M + 2 * D + 2 < (N : ℤ) := hN
  clear hN
  have hcomp : H.connectedComponentMk v₁ = H.connectedComponentMk v₂ :=
    ConnectedComponent.sound hadj.reachable
  let u := compBase hU_meet (H.connectedComponentMk v₁)
  set a₁ : ℤ := zmodLift H U hU_meet N h y hy v₁ - h u
  set a₂ : ℤ := zmodLift H U hU_meet N h y hy v₂ - h u
  set d : ℤ := zmodDirStep H U N h y hy v₁ v₂
  have h1 : |a₁| ≤ M - 1 := zmodLift_close H U hU_meet N h y hy v₁
  have h2 : |a₂| ≤ M - 1 := by simpa [a₂, u, hcomp] using zmodLift_close H U hU_meet N h y hy v₂
  have h3 : |d| ≤ 1 := zmodDirStep_abs H U N h y hy v₁ v₂
  have habs : |(zmodLift H U hU_meet N h y hy v₁ - zmodLift H U hU_meet N h y hy v₂) - d| <
      (N : ℤ) := by
    rw [(by simp [a₁, a₂] :
      (zmodLift H U hU_meet N h y hy v₁ - zmodLift H U hU_meet N h y hy v₂) - d = (a₁ - a₂) - d)]
    exact lt_of_le_of_lt (((abs_sub_le_add (a₁ - a₂) d).trans
      (add_le_add (abs_sub_le_add a₁ a₂) le_rfl)).trans (add_le_add (add_le_add h1 h2) h3))
      (by omega)
  exact intCast_eq_iff_of_abs_sub_lt N habs
    (by push_cast; rw [zmodLift_zmod, zmodLift_zmod, zmodDirStep_zmod H U N h y hy hadj])

private def toZModExt {V : Type*} (U : Set V) (N : ℕ) (x : V → ℤ) :
    {v : V // v ∉ U} → ZMod N :=
  fun v ↦ (x v.1 : ZMod N)

private lemma zmodExtend_toZModExt {V : Type*} (U : Set V) [DecidablePred (· ∈ U)]
    {N : ℕ} {x h : V → ℤ} (hxU : ∀ u ∈ U, x u = h u) (v : V) :
    zmodExtend U (toZModExt U N x) h v = (x v : ZMod N) := by
  by_cases hv : v ∈ U <;> simp [zmodExtend, hv, hxU, toZModExt]

private lemma zmodLift_toZMod {V : Type*} [Fintype V]
    (H : SimpleGraph V) [Fintype H.edgeSet] (U : Set V) [DecidablePred (· ∈ U)]
    (hU_ne : U.Nonempty) (hU_meet : ∀ v : V, ∃ u ∈ U, H.Reachable v u)
    (N : ℕ) (h : V → ℤ)
    (hN : 2 * (Fintype.card V : ℤ) + 2 * boundarySpread V U hU_ne h + 2 < (N : ℤ))
    {x : V → ℤ} (hxU : ∀ u ∈ U, x u = h u) (hxLip : ∀ u v : V, H.Adj u v → |x u - x v| ≤ 1)
    (hy : ValidZModExt H U N h (toZModExt U N x)) :
    zmodLift H U hU_meet N h (toZModExt U N x) hy = x := by
  have ⟨u₀, _⟩ := hU_ne
  have : Nonempty V := ⟨u₀⟩
  set M : ℤ := (Fintype.card V : ℤ)
  set D : ℤ := boundarySpread V U hU_ne h
  have hMpos : 1 ≤ M := Int.ofNat_le.mpr Fintype.card_pos
  have hDnonneg : 0 ≤ D := boundarySpread_nonneg hU_ne h
  have hN_lt : 2 * M + 2 * D + 2 < (N : ℤ) := hN
  have hadj_eq : ∀ {v₁ v₂ : V}, H.Adj v₁ v₂ →
      zmodLift H U hU_meet N h (toZModExt U N x) hy v₁ -
        zmodLift H U hU_meet N h (toZModExt U N x) hy v₂ = x v₁ - x v₂ := fun {v₁ v₂} hadj ↦ by
    rw [zmodLift_adj_eq H U hU_ne hU_meet N h hN (toZModExt U N x) hy hadj]
    have h1 := zmodDirStep_abs H U N h (toZModExt U N x) hy v₁ v₂
    have h2 := hxLip v₁ v₂ hadj
    have habs : |zmodDirStep H U N h (toZModExt U N x) hy v₁ v₂ - (x v₁ - x v₂)| < (N : ℤ) := by
      clear hN
      exact lt_of_le_of_lt ((abs_sub_le_add (zmodDirStep H U N h (toZModExt U N x) hy v₁ v₂)
        (x v₁ - x v₂)).trans (add_le_add h1 h2)) (by omega)
    exact intCast_eq_iff_of_abs_sub_lt N habs (by
      rw [zmodDirStep_zmod H U N h (toZModExt U N x) hy hadj,
        zmodExtend_toZModExt U hxU v₁, zmodExtend_toZModExt U hxU v₂]
      push_cast; rfl)
  ext v
  have hwalk := walk_diff_eq_of_adj_diff_eq hadj_eq (chosenPath hU_meet v)
  have huU := compBase_mem hU_meet (H.connectedComponentMk v)
  have hu_eq : zmodLift H U hU_meet N h (toZModExt U N x) hy
      (compBase hU_meet (H.connectedComponentMk v)) =
      x (compBase hU_meet (H.connectedComponentMk v)) := by
    rw [zmodLift_boundary H U hU_ne hU_meet N h hN (toZModExt U N x) hy huU, hxU _ huU]
  clear hN
  omega

private lemma zmodPartition_eq_boundaryPartition {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [Fintype H.edgeSet] (U : Set V) [DecidablePred (· ∈ U)]
    (hU_ne : U.Nonempty) (hU_meet : ∀ v : V, ∃ u ∈ U, H.Reachable v u)
    (N : ℕ) [NeZero N] (h : V → ℤ)
    (hN : 2 * (Fintype.card V : ℤ) + 2 * boundarySpread V U hU_ne h + 2 < (N : ℤ))
    (lam : Sym2 V → ℝ) :
    (boundaryPartition H U lam h : ℂ) = zmodPartition H U N lam h := by
  classical
  have ⟨u₀, _⟩ := hU_ne
  have : Nonempty V := ⟨u₀⟩
  have hMpos : 1 ≤ (Fintype.card V : ℤ) := Int.ofNat_le.mpr Fintype.card_pos
  have hDnonneg := boundarySpread_nonneg hU_ne h
  have hN5 : 5 ≤ N := by omega
  let ValidY := ValidZModExt H U N h
  have hzmod_filter : zmodPartition H U N lam h =
      ∑ y ∈ Finset.univ.filter ValidY,
        ∏ e ∈ H.edgeFinset, periodizedStepWeight N (lam e)
          (zmodExtend U y h (edgeSrc e) - zmodExtend U y h (edgeDst e)) := by
    rw [zmodPartition, ← Finset.sum_filter_add_sum_filter_not Finset.univ ValidY]
    have hrest : ∑ y ∈ Finset.univ.filter (fun y ↦ ¬ ValidY y),
        ∏ e ∈ H.edgeFinset, periodizedStepWeight N (lam e)
          (zmodExtend U y h (edgeSrc e) - zmodExtend U y h (edgeDst e)) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by
        have hy' := (Finset.mem_filter.mp hy).2
        simp only [ValidY, ValidZModExt, not_forall] at hy'
        obtain ⟨e, he, hne⟩ := hy'
        exact Finset.prod_eq_zero he (periodizedStepWeight_eq_zero_of_not_exists hN5 (lam e) hne)
    rw [hrest, add_zero]
  have htoZMod_mem : ∀ x ∈ boundaryExtensions H U h,
      toZModExt U N x ∈ Finset.univ.filter ValidY := fun x hx ↦ by
    have hx' := (mem_boundaryExtensions_iff hU_ne hU_meet).mp hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro e he
    rw [SimpleGraph.mem_edgeFinset, ← mk_edgeSrc_edgeDst e, SimpleGraph.mem_edgeSet] at he
    exact ⟨x (edgeSrc e) - x (edgeDst e), hx'.2 _ _ he, by
      rw [zmodExtend_toZModExt U hx'.1 (edgeSrc e), zmodExtend_toZModExt U hx'.1 (edgeDst e)]
      push_cast; rfl⟩
  rw [hzmod_filter, boundaryPartition_def, Complex.ofReal_sum]
  refine Finset.sum_bij (fun x _ ↦ toZModExt U N x) htoZMod_mem
    (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
    (fun y hy ↦ ⟨zmodLift H U hU_meet N h y (Finset.mem_filter.mp hy).2,
      (mem_boundaryExtensions_iff hU_ne hU_meet).mpr
        ⟨fun _ hvU ↦ zmodLift_boundary H U hU_ne hU_meet N h hN y _ hvU, fun v₁ v₂ hadj ↦ by
          rw [zmodLift_adj_eq H U hU_ne hU_meet N h hN y _ hadj]
          exact zmodDirStep_abs H U N h y _ v₁ v₂⟩,
      by ext v; simp [toZModExt, zmodLift_zmod, zmodExtend, v.2]⟩)
    (fun x hx ↦ ?_)
  · have h1 := (mem_boundaryExtensions_iff hU_ne hU_meet).mp hx₁
    have h2 := (mem_boundaryExtensions_iff hU_ne hU_meet).mp hx₂
    rw [← zmodLift_toZMod H U hU_ne hU_meet N h hN h1.1 h1.2
        (Finset.mem_filter.mp (htoZMod_mem x₁ hx₁)).2,
      ← zmodLift_toZMod H U hU_ne hU_meet N h hN h2.1 h2.2
        (Finset.mem_filter.mp (htoZMod_mem x₂ hx₂)).2]
    congr 1
  · have hx' := (mem_boundaryExtensions_iff hU_ne hU_meet).mp hx
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun e he ↦ ?_
    rw [SimpleGraph.mem_edgeFinset, ← mk_edgeSrc_edgeDst e, SimpleGraph.mem_edgeSet] at he
    have hdiff : zmodExtend U (toZModExt U N x) h (edgeSrc e) -
        zmodExtend U (toZModExt U N x) h (edgeDst e) =
        ((x (edgeSrc e) - x (edgeDst e) : ℤ) : ZMod N) := by
      rw [zmodExtend_toZModExt U hx'.1 (edgeSrc e), zmodExtend_toZModExt U hx'.1 (edgeDst e)]
      push_cast; rfl
    rw [hdiff, periodizedStepWeight_intCast hN5 (lam e) (hx'.2 _ _ he)]
    conv_lhs => rw [← mk_edgeSrc_edgeDst e, edgeWeightOnPair_mk, mk_edgeSrc_edgeDst e,
      edgeModelStepWeight_def]

end FourierProof

/-! ### 5. Main Boundary Inequality -/

section MainTheorem

/-- Constant zero boundary values maximize the boundary partition function `boundaryPartition`
among all prescribed integer boundary values `h : V → ℤ`, whenever `U` is nonempty, meets every
connected component of `H`, and every edge of `H` carries weight parameter `λ_e ≥ 2`. -/
theorem boundaryPartition_le_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [Fintype H.edgeSet] (U : Set V)
    (hU_ne : U.Nonempty) (hU_meet : ∀ v : V, ∃ u ∈ U, H.Reachable v u)
    (lam : Sym2 V → ℝ) (hlam : ∀ e ∈ H.edgeFinset, 2 ≤ lam e) (h : V → ℤ) :
    boundaryPartition H U lam h ≤ boundaryPartition H U lam 0 := by
  classical
  have ⟨u₀, _⟩ := hU_ne
  have : Nonempty V := ⟨u₀⟩
  set M : ℕ := Fintype.card V
  have hMpos : 1 ≤ M := Fintype.card_pos
  set D : ℤ := boundarySpread V U hU_ne h
  have hDnonneg : 0 ≤ D := boundarySpread_nonneg hU_ne h
  set N : ℕ := 2 * M + 2 * D.toNat + 3
  have hNeZero : NeZero N := ⟨by omega⟩
  have hDtoNat : (D.toNat : ℤ) = D := Int.toNat_of_nonneg hDnonneg
  have hN_h : 2 * (Fintype.card V : ℤ) + 2 * boundarySpread V U hU_ne h + 2 < (N : ℤ) := by
    change 2 * (M : ℤ) + 2 * D + 2 < ((2 * M + 2 * D.toNat + 3 : ℕ) : ℤ); push_cast; omega
  have hN_0 : 2 * (Fintype.card V : ℤ) + 2 * boundarySpread V U hU_ne 0 + 2 < (N : ℤ) := by
    rw [boundarySpread_zero hU_ne]
    change 2 * (M : ℤ) + 2 * 0 + 2 < ((2 * M + 2 * D.toNat + 3 : ℕ) : ℤ); push_cast; omega
  have hN5 : 5 ≤ N := by omega
  have heq_h :=
    congrArg Complex.re (zmodPartition_eq_boundaryPartition H U hU_ne hU_meet N h hN_h lam)
  have heq_0 :=
    congrArg Complex.re (zmodPartition_eq_boundaryPartition H U hU_ne hU_meet N 0 hN_0 lam)
  rw [Complex.ofReal_re] at heq_h heq_0
  rw [heq_h, heq_0]
  exact zmodPartition_re_le_zero H U N hN5 lam hlam h

end MainTheorem

end Papers.arxiv_2609_19728
