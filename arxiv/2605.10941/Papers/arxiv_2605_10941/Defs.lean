module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna F. de Rezende, David Engström,
   Yassine Ghannane, Duri Andrea Janett, Artur Riazanov, "Average-Case Hardness of
   Binary-Encoded Clique in Proof and Communication Complexity", arXiv:2605.10941,
   https://arxiv.org/abs/2605.10941. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Probability.Chernoff
public import CslibFrontier.Probability.Product
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Topology.UnitInterval
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Probability.Product.Split
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Preliminaries, Random Block Graphs, and Binary Clique Encodings

This module formalizes the graph-theoretic, probabilistic, CNF-encoding, and communication
preliminaries of Section 2 (`sec-preliminaries.tex`) of de Rezende, Engström, Ghannane,
Janett, and Riazanov, *Average-Case Hardness of Binary-Encoded Clique in Proof and Communication
Complexity* (`arXiv:2605.10941`).

## Main definitions

* `Papers.arxiv_2605_10941.splitHalfEquiv`: splitting a `2 * h`-bit vector into Alice's first
  `h` bits and Bob's last `h` bits.
* `Papers.arxiv_2605_10941.commonNeighborhood`, `Papers.arxiv_2605_10941.blockOfSet`: common
  neighborhood `N^∩(U, i)` of a vertex set inside block `i`, and block projection `B(U)`.
* `Papers.arxiv_2605_10941.bernoulliPMF`, `Papers.arxiv_2605_10941.erdosRenyiPMF`,
  `Papers.arxiv_2605_10941.kPartiteErdosRenyiPMF`: Bernoulli coin, Erdős–Rényi random graph
  `G(V, p)`, and `k`-partite random graph `G(2^b, p, k)` as `PMF`s.
* `Papers.arxiv_2605_10941.bCliqueBlockCNF`, `Papers.arxiv_2605_10941.bCliqueCNF`: block and
  full binary-encoded `k`-clique CNF formulas over `Cslib.Logic.PL.CNF`.
* `Papers.arxiv_2605_10941.bCliqueBlockCommRel`, `Papers.arxiv_2605_10941.bCliqueCommRel`:
  bipartite communication search problems for binary-encoded clique.

## Main results

* `Papers.arxiv_2605_10941.chernoff_upper`, `Papers.arxiv_2605_10941.chernoff_lower`:
  multiplicative Chernoff bounds (`sec-preliminaries.tex:8-19`).
* `Papers.arxiv_2605_10941.bCliqueBlockCNF_eval_true_iff`,
  `Papers.arxiv_2605_10941.bCliqueCNF_satisfiable_iff`: faithfulness of the binary clique
  encodings.
* `Papers.arxiv_2605_10941.bCliqueComm_to_block`: communication-complexity version of
  `lem:blockToBinary` (`sec-preliminaries.tex:163`).
-/

public section

namespace Papers.arxiv_2605_10941

open Finset Cslib.Logic.PL Cslib.Communication Cslib.Probability

/-! ### Multiplicative Chernoff Bounds (Section 2, Theorem 2.1) -/

section Chernoff

/-- Upper-tail multiplicative Chernoff bound for independent `{0, 1}`-valued random variables
(`sec-preliminaries.tex:8-19`). -/
theorem chernoff_upper {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (X : ∀ i, α i → Bool) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let μ : ℝ := ∑ i, ∑ a, (p i a).toReal * if X i a then 1 else 0
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {ω | (1 + δ) * μ ≤ ∑ i, if X i (ω i) then (1 : ℝ) else 0}).toReal ≤
      Real.exp (-(μ * δ ^ 2 / 3)) := by
  intro μ
  have hscore : ∀ i a, a ∈ (p i).support →
      (if X i a then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
    intro i a _
    cases X i a <;> simp
  have h := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one p
    (fun i a ↦ if X i a then (1 : ℝ) else 0) hscore (μ := μ) le_rfl hδ0 hδ1
  rw [mul_comm (δ ^ 2) μ] at h
  exact h

/-- Lower-tail multiplicative Chernoff bound for independent `{0, 1}`-valued random variables
(`sec-preliminaries.tex:8-19`). -/
theorem chernoff_lower {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (X : ∀ i, α i → Bool) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    let μ : ℝ := ∑ i, ∑ a, (p i a).toReal * if X i a then 1 else 0
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {ω | ∑ i, (if X i (ω i) then (1 : ℝ) else 0) ≤ (1 - δ) * μ}).toReal ≤
      Real.exp (-(μ * δ ^ 2 / 2)) := by
  intro μ
  have hscore : ∀ i a, a ∈ (p i).support →
      (if X i a then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
    intro i a _
    cases X i a <;> simp
  have h := Cslib.Probability.PMF.pi_sum_le_one_sub_mul p
    (fun i a ↦ if X i a then (1 : ℝ) else 0) hscore (μ := μ) le_rfl hδ0
  rw [mul_comm (δ ^ 2) μ] at h
  exact h

end Chernoff

/-! ### Block Graphs, Binary Halves, and Erdős–Rényi Random Graphs -/

section BlockGraphs

/-- Equivalence splitting a `2 * h`-bit vector into its first `h` bits (`X`-half) and last
`h` bits (`Y`-half). -/
@[expose, simps]
def splitHalfEquiv (h : ℕ) : (Fin (2 * h) → Bool) ≃ (Fin h → Bool) × (Fin h → Bool) where
  toFun v :=
    (fun a ↦ v ⟨a.1, by omega⟩, fun a ↦ v ⟨h + a.1, by omega⟩)
  invFun p a :=
    if ha : a.1 < h then p.1 ⟨a.1, ha⟩ else p.2 ⟨a.1 - h, by omega⟩
  left_inv v := by
    funext a
    by_cases ha : a.1 < h
    · simp [ha]
    · have h1 : h + (a.1 - h) = a.1 := by omega
      simp [ha, h1]
  right_inv p := by
    ext a
    · simp [a.2]
    · have h1 : ¬ h + a.1 < h := by omega
      simp [h1]

/-- Assemble a vertex in block `i` from its two `h`-bit halves `x_i, y_i : Fin h → Bool`. -/
@[expose]
def mkHalfVertex {k h : ℕ} (i : Fin k) (x y : Fin h → Bool) :
    Fin k × (Fin (2 * h) → Bool) :=
  (i, (splitHalfEquiv h).symm (x, y))

/-- Block index of `mkHalfVertex i x y`. -/
@[simp]
theorem mkHalfVertex_fst {k h : ℕ} (i : Fin k) (x y : Fin h → Bool) :
    (mkHalfVertex i x y).1 = i := rfl

/-- Bit-vector coordinate of `mkHalfVertex i x y`. -/
theorem mkHalfVertex_snd {k h : ℕ} (i : Fin k) (x y : Fin h → Bool) :
    (mkHalfVertex i x y).2 = (splitHalfEquiv h).symm (x, y) := rfl

/-- Splitting `mkHalfVertex i x y` recovers `(x, y)`. -/
theorem splitHalfEquiv_mkHalfVertex {k h : ℕ} (i : Fin k) (x y : Fin h → Bool) :
    splitHalfEquiv h (mkHalfVertex i x y).2 = (x, y) :=
  (splitHalfEquiv h).apply_symm_apply (x, y)

/-- The set of blocks touched by a vertex subset `U` in a `k`-block graph (`B(U)` in Section 2). -/
@[expose]
def blockOfSet {k b : ℕ} (U : Finset (Fin k × (Fin b → Bool))) : Finset (Fin k) :=
  U.image Prod.fst

/-- Membership characterization for `blockOfSet U`. -/
theorem mem_blockOfSet_iff {k b : ℕ} {U : Finset (Fin k × (Fin b → Bool))} {i : Fin k} :
    i ∈ blockOfSet U ↔ ∃ v ∈ U, v.1 = i :=
  Finset.mem_image

/-- The block projection of the empty vertex set is empty. -/
@[simp]
theorem blockOfSet_empty {k b : ℕ} :
    blockOfSet (∅ : Finset (Fin k × (Fin b → Bool))) = ∅ :=
  Finset.image_empty _

/-- The block projection of a singleton vertex set `{v}` is `{v.1}`. -/
@[simp]
theorem blockOfSet_singleton {k b : ℕ} (v : Fin k × (Fin b → Bool)) :
    blockOfSet ({v} : Finset (Fin k × (Fin b → Bool))) = {v.1} :=
  Finset.image_singleton _ _

/-- `blockOfSet` distributes over finite unions. -/
@[simp]
theorem blockOfSet_union {k b : ℕ} (U V : Finset (Fin k × (Fin b → Bool))) :
    blockOfSet (U ∪ V) = blockOfSet U ∪ blockOfSet V :=
  Finset.image_union _ _

/-- The common neighborhood `N^∩(U, i)` of a vertex set `U` inside block `i`. -/
noncomputable def commonNeighborhood {k b : ℕ}
    (G : SimpleGraph (Fin k × (Fin b → Bool)))
    (U : Finset (Fin k × (Fin b → Bool))) (i : Fin k) : Finset (Fin b → Bool) := by
  classical
  exact Finset.univ.filter fun u ↦ ∀ w ∈ U, G.Adj w (i, u)

/-- Membership in `commonNeighborhood G U i`. -/
theorem mem_commonNeighborhood {k b : ℕ} {G : SimpleGraph (Fin k × (Fin b → Bool))}
    {U : Finset (Fin k × (Fin b → Bool))} {i : Fin k} {u : Fin b → Bool} :
    u ∈ commonNeighborhood G U i ↔ ∀ w ∈ U, G.Adj w (i, u) := by
  classical
  simp [commonNeighborhood]

/-- The common neighborhood of the empty set in any block is the whole block. -/
@[simp]
theorem commonNeighborhood_empty {k b : ℕ} (G : SimpleGraph (Fin k × (Fin b → Bool)))
    (i : Fin k) : commonNeighborhood G ∅ i = Finset.univ := by
  ext u
  simp [mem_commonNeighborhood]

/-- Common neighborhoods are antitone in the vertex set `U`. -/
theorem commonNeighborhood_anti {k b : ℕ} (G : SimpleGraph (Fin k × (Fin b → Bool)))
    {U V : Finset (Fin k × (Fin b → Bool))} (hUV : U ⊆ V) (i : Fin k) :
    commonNeighborhood G V i ⊆ commonNeighborhood G U i := by
  intro u hu
  rw [mem_commonNeighborhood] at hu ⊢
  exact fun w hw ↦ hu w (hUV hw)

/-- The complete `k`-partite graph on `k` blocks of size `2^b`, with edges between all vertices in
distinct blocks. -/
@[expose]
def completeKPartite (k b : ℕ) : SimpleGraph (Fin k × (Fin b → Bool)) where
  Adj u v := u.1 ≠ v.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- Adjacency characterization for `completeKPartite k b`. -/
@[simp]
theorem completeKPartite_adj {k b : ℕ} (u v : Fin k × (Fin b → Bool)) :
    (completeKPartite k b).Adj u v ↔ u.1 ≠ v.1 := Iff.rfl

/-- Non-diagonal unordered pairs of vertices in `V`, indexing independent edges of `G(V, p)`. -/
abbrev EdgeSlot (V : Type*) := {e : Sym2 V // ¬ e.IsDiag}

/-- Construct an `EdgeSlot V` from two distinct vertices `u ≠ v`. -/
@[expose]
def mkEdgeSlot {V : Type*} {u v : V} (huv : u ≠ v) : EdgeSlot V :=
  ⟨s(u, v), fun hd ↦ huv (Sym2.mk_isDiag_iff.1 hd)⟩

/-- Underlying unordered pair of `mkEdgeSlot huv`. -/
@[simp]
theorem mkEdgeSlot_val {V : Type*} {u v : V} (huv : u ≠ v) :
    (mkEdgeSlot huv).val = s(u, v) := rfl

/-- Convert an edge-indicator function on `EdgeSlot V` into a `SimpleGraph V`. -/
@[expose]
def graphOfEdgeCoins {V : Type*} (ω : EdgeSlot V → Bool) : SimpleGraph V where
  Adj u v := ∃ h : u ≠ v, ω (mkEdgeSlot h) = true
  symm := ⟨fun _ _ ⟨h, hω⟩ ↦ ⟨h.symm, by
    have heq : mkEdgeSlot h.symm = mkEdgeSlot h := Subtype.ext Sym2.eq_swap
    rw [heq]
    exact hω⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Bernoulli `PMF Bool` with parameter `p : unitInterval` (`true` with probability `p`, `false`
with probability `1 - p`). -/
noncomputable def bernoulliPMF (p : unitInterval) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ))) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add p.2.1 (sub_nonneg.2 p.2.2)]
    simp)

/-- Value of `bernoulliPMF p` on `true`. -/
@[simp]
theorem bernoulliPMF_true (p : unitInterval) :
    bernoulliPMF p true = ENNReal.ofReal (p : ℝ) := by
  simp [bernoulliPMF]

/-- Value of `bernoulliPMF p` on `false`. -/
@[simp]
theorem bernoulliPMF_false (p : unitInterval) :
    bernoulliPMF p false = ENNReal.ofReal (1 - (p : ℝ)) := by
  simp [bernoulliPMF]

/-- Real value of `bernoulliPMF p true`. -/
theorem bernoulliPMF_true_toReal (p : unitInterval) :
    (bernoulliPMF p true).toReal = (p : ℝ) := by
  rw [bernoulliPMF_true, ENNReal.toReal_ofReal p.2.1]

/-- Real value of `bernoulliPMF p false`. -/
theorem bernoulliPMF_false_toReal (p : unitInterval) :
    (bernoulliPMF p false).toReal = 1 - (p : ℝ) := by
  rw [bernoulliPMF_false, ENNReal.toReal_ofReal (sub_nonneg.2 p.2.2)]

/-- Edge-indicator `PMF` for `G(V, p)` as a product of independent `Bernoulli(p)` variables on
`EdgeSlot V`. -/
noncomputable def edgeCoinsPMF (V : Type*) [Fintype V] (p : unitInterval) :
    PMF (EdgeSlot V → Bool) := by
  classical
  exact Cslib.Probability.PMF.pi fun _ : EdgeSlot V ↦ bernoulliPMF p

/-- The Erdős–Rényi random graph `G(V, p)` as a `PMF (SimpleGraph V)`, pushing forward
`edgeCoinsPMF V p` along `graphOfEdgeCoins`. -/
noncomputable def erdosRenyiPMF (V : Type*) [Fintype V] (p : unitInterval) :
    PMF (SimpleGraph V) :=
  (edgeCoinsPMF V p).map graphOfEdgeCoins

/-- The `k`-partite Erdős–Rényi random graph `G(2^b, p, k)` as a `PMF`, obtained by sampling
`G ~ G(k * 2^b, p)` and intersecting with `completeKPartite k b`. -/
noncomputable def kPartiteErdosRenyiPMF (k b : ℕ) (p : unitInterval) :
    PMF (SimpleGraph (Fin k × (Fin b → Bool))) :=
  (erdosRenyiPMF (Fin k × (Fin b → Bool)) p).map (fun G ↦ G ⊓ completeKPartite k b)

/-- Under `graphOfEdgeCoins`, adjacency for `u ≠ v` holds iff the corresponding coin is `true`. -/
theorem graphOfEdgeCoins_adj_iff {V : Type*} (ω : EdgeSlot V → Bool)
    {u v : V} (huv : u ≠ v) :
    (graphOfEdgeCoins ω).Adj u v ↔ ω (mkEdgeSlot huv) = true :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨huv, h⟩⟩

/-- `erdosRenyiPMF` is the pushforward of `edgeCoinsPMF` along `graphOfEdgeCoins`. -/
theorem erdosRenyiPMF_eq_map (V : Type*) [Fintype V] (p : unitInterval) :
    erdosRenyiPMF V p = (edgeCoinsPMF V p).map graphOfEdgeCoins := by
  rfl

/-- `kPartiteErdosRenyiPMF` is the pushforward of `edgeCoinsPMF` along
`fun ω ↦ graphOfEdgeCoins ω ⊓ completeKPartite k b`. -/
theorem kPartiteErdosRenyiPMF_eq_map (k b : ℕ) (p : unitInterval) :
    kPartiteErdosRenyiPMF k b p =
      (edgeCoinsPMF (Fin k × (Fin b → Bool)) p).map
        (fun ω ↦ graphOfEdgeCoins ω ⊓ completeKPartite k b) := by
  simp [kPartiteErdosRenyiPMF, erdosRenyiPMF, PMF.map_comp, Function.comp_def]

/-- Pushing `edgeCoinsPMF V p` forward along an injective map `f : ι → EdgeSlot V` yields the
i.i.d. `bernoulliPMF p` product on `ι`. -/
theorem edgeCoinsPMF_map_comp_injective {V ι : Type*} [Fintype V] [Fintype ι]
    (p : unitInterval) {f : ι → EdgeSlot V} (hf : Function.Injective f) :
    (edgeCoinsPMF V p).map (fun ω i ↦ ω (f i)) =
      Cslib.Probability.PMF.pi fun _ : ι ↦ bernoulliPMF p := by
  classical
  simpa [edgeCoinsPMF] using
    Cslib.Probability.PMF.pi_map_comp_injective (fun _ : EdgeSlot V ↦ bernoulliPMF p) hf

/-- Under `edgeCoinsPMF V p`, the probability that all edge slots in a finite set `E` are `true` is
`p ^ E.card`. -/
theorem edgeCoinsPMF_toOuterMeasure_forall_true {V : Type*} [Fintype V]
    (p : unitInterval) (E : Finset (EdgeSlot V)) :
    (edgeCoinsPMF V p).toOuterMeasure {ω | ∀ e ∈ E, ω e = true} =
      (ENNReal.ofReal (p : ℝ)) ^ E.card := by
  classical
  have hset : {ω : EdgeSlot V → Bool | ∀ e ∈ E, ω e = true} =
      {ω : EdgeSlot V → Bool | ∀ e : EdgeSlot V,
        ω e ∈ if e ∈ E then ({true} : Set Bool) else Set.univ} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h e; split_ifs with he
      · exact h e he
      · trivial
    · intro h e he; simpa [he] using h e
  rw [hset]
  dsimp only [edgeCoinsPMF]
  rw [Cslib.Probability.PMF.toOuterMeasure_pi_forall]
  have hprod : (∏ e : EdgeSlot V, (bernoulliPMF p).toOuterMeasure
      (if e ∈ E then ({true} : Set Bool) else Set.univ)) =
      ∏ _e ∈ E, ENNReal.ofReal (p : ℝ) := by
    rw [← Finset.prod_subset (Finset.subset_univ E)]
    · refine Finset.prod_congr rfl fun e he ↦ ?_
      simp only [he, ↓reduceIte, PMF.toOuterMeasure_apply_singleton, bernoulliPMF_true]
    · intro e _ he
      simp only [he, ↓reduceIte]
      rw [PMF.toOuterMeasure_apply, tsum_fintype, Fintype.sum_bool]
      simp only [Set.indicator_univ, bernoulliPMF_true, bernoulliPMF_false]
      rw [← ENNReal.ofReal_add p.2.1 (sub_nonneg.2 p.2.2)]
      simp
  rw [hprod, Finset.prod_const]

end BlockGraphs

/-! ### Binary Clique Formulas (`BClique_block` and `BClique`, Section 2.3) -/

section BinaryCliqueCNF

/-- Variable type for the block encoding `BClique_block(G, k)`: clique slot `i : Fin k` and bit
position `a : Fin b`. -/
abbrev BlockVar (k b : ℕ) := Fin k × Fin b

/-- Binary bit-width needed to encode a block index in `Fin k`. -/
abbrev blockBitWidth (k : ℕ) : ℕ := Nat.clog 2 k

/-- `k ≤ 2 ^ blockBitWidth k`. -/
theorem le_two_pow_blockBitWidth (k : ℕ) : k ≤ 2 ^ blockBitWidth k :=
  Nat.le_pow_clog (by norm_num) k

/-- If `k ≤ 2 ^ b`, then `blockBitWidth k ≤ b`. -/
theorem blockBitWidth_le_of_le_pow {k b : ℕ} (h : k ≤ 2 ^ b) : blockBitWidth k ≤ b :=
  Nat.clog_le_of_le_pow h

/-- Variable type for the full binary encoding `BClique(G, k)`: clique slot `i : Fin k`, and either
a block-index bit `Fin (blockBitWidth k)` or an intra-block bit `Fin b`. -/
abbrev FullVar (k b : ℕ) := Fin k × (Fin (blockBitWidth k) ⊕ Fin b)

/-- Cardinality of `FullVar k b`. -/
theorem card_fullVar (k b : ℕ) :
    Fintype.card (FullVar k b) = k * (blockBitWidth k + b) := by
  simp [FullVar]

/-- Binary representation of block index `i : Fin k` in `blockBitWidth k = ⌈log₂ k⌉` bits. -/
@[expose]
def blockBits (k : ℕ) (i : Fin k) : Fin (blockBitWidth k) → Bool :=
  fun a ↦ i.1.testBit a.1

/-- `blockBits k` is injective on `Fin k`. -/
theorem blockBits_injective (k : ℕ) : Function.Injective (blockBits k) := by
  intro i j hij
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < blockBitWidth k
  · exact congr_fun hij ⟨t, ht⟩
  · have hpow : k ≤ 2 ^ blockBitWidth k := Nat.le_pow_clog (by norm_num) k
    have hi : i.1 < 2 ^ t :=
      lt_of_lt_of_le (lt_of_lt_of_le i.2 hpow) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hj : j.1 < 2 ^ t :=
      lt_of_lt_of_le (lt_of_lt_of_le j.2 hpow) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow hi, Nat.testBit_lt_two_pow hj]

/-- Clause forbidding block `i` from taking binary value `u` and block `j` from taking `v`:
`⋁_a (x_{i,a} ≠ u_a) ∨ ⋁_a (x_{j,a} ≠ v_a)`. -/
@[expose]
def blockEdgeClause {k b : ℕ} (i j : Fin k) (u v : Fin b → Bool) : Clause (BlockVar k b) :=
  (List.finRange b).map (fun a ↦ ((i, a), !(u a))) ++
    (List.finRange b).map (fun a ↦ ((j, a), !(v a)))

private theorem eq_of_ne_not {a b : Bool} (h : a ≠ !b) : a = b := by
  cases a <;> cases b <;> simp_all

/-- A `blockEdgeClause i j u v` is falsified by `σ` iff `σ` assigns `u` to block `i` and `v` to
block `j`. -/
theorem blockEdgeClause_eval_false_iff {k b : ℕ} (σ : BlockVar k b → Bool)
    (i j : Fin k) (u v : Fin b → Bool) :
    (blockEdgeClause i j u v).eval σ = false ↔
      (∀ a : Fin b, σ (i, a) = u a) ∧ (∀ a : Fin b, σ (j, a) = v a) := by
  rw [Bool.eq_false_iff, ne_eq, Clause.eval_eq_true_iff]
  simp only [blockEdgeClause, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    not_exists, not_and]
  constructor
  · intro h
    exact ⟨fun a ↦ eq_of_ne_not (h ((i, a), !(u a)) (Or.inl ⟨a, rfl⟩)),
      fun a ↦ eq_of_ne_not (h ((j, a), !(v a)) (Or.inr ⟨a, rfl⟩))⟩
  · rintro ⟨hi, hj⟩ l hl
    rcases hl with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · simp [hi a]
    · simp [hj a]

/-- The block-encoded binary clique CNF formula `BClique_block(G, k)`
(`sec-preliminaries.tex:129-133`), containing one edge axiom for every ordered pair of distinct
blocks `i ≠ j` and every non-adjacent pair `(i, u), (j, v)`. -/
noncomputable def bCliqueBlockCNF {k b : ℕ}
    (G : SimpleGraph (Fin k × (Fin b → Bool))) : CNF (BlockVar k b) := by
  classical
  let allVerts : List (Fin b → Bool) := (Finset.univ : Finset (Fin b → Bool)).toList
  exact (List.finRange k).flatMap fun i ↦
    (List.finRange k).flatMap fun j ↦
      if i = j then []
      else allVerts.flatMap fun u ↦
        allVerts.flatMap fun v ↦
          if G.Adj (i, u) (j, v) then [] else [blockEdgeClause i j u v]

/-- Membership of a clause in `bCliqueBlockCNF G`. -/
theorem mem_bCliqueBlockCNF_iff {k b : ℕ} (G : SimpleGraph (Fin k × (Fin b → Bool)))
    (c : Clause (BlockVar k b)) :
    c ∈ bCliqueBlockCNF G ↔
      ∃ (i j : Fin k) (u v : Fin b → Bool),
        i ≠ j ∧ ¬ G.Adj (i, u) (j, v) ∧ c = blockEdgeClause i j u v := by
  classical
  simp only [bCliqueBlockCNF, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, j, h⟩
    by_cases hij : i = j
    · simp [hij] at h
    · simp only [hij, ↓reduceIte, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
        true_and] at h
      rcases h with ⟨u, v, hv⟩
      by_cases hadj : G.Adj (i, u) (j, v)
      · simp [hadj] at hv
      · simp only [hadj, ↓reduceIte, List.mem_singleton] at hv
        exact ⟨i, j, u, v, hij, hadj, hv⟩
  · rintro ⟨i, j, u, v, hij, hadj, rfl⟩
    refine ⟨i, j, ?_⟩
    simp only [hij, ↓reduceIte, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
    exact ⟨u, v, by simp [hadj]⟩

/-- Every clause of `bCliqueBlockCNF G` is nonempty whenever `0 < b`. -/
theorem bCliqueBlockCNF_clause_ne_nil {k b : ℕ} (hb : 0 < b)
    (G : SimpleGraph (Fin k × (Fin b → Bool))) {c : Clause (BlockVar k b)}
    (hc : c ∈ bCliqueBlockCNF G) : c ≠ [] := by
  obtain ⟨i, j, u, v, _, _, rfl⟩ := (mem_bCliqueBlockCNF_iff G c).1 hc
  intro hnil
  have hlen := congrArg List.length hnil
  simp [blockEdgeClause] at hlen
  omega

/-- An assignment `σ` satisfies `bCliqueBlockCNF G` iff the selected vertex `(i, σ (i, ·))` from
each block `i` forms a transversal `k`-clique in `G`. -/
theorem bCliqueBlockCNF_eval_true_iff {k b : ℕ} (G : SimpleGraph (Fin k × (Fin b → Bool)))
    (σ : BlockVar k b → Bool) :
    (bCliqueBlockCNF G).eval σ = true ↔
      ∀ i j : Fin k, i ≠ j → G.Adj (i, fun a ↦ σ (i, a)) (j, fun a ↦ σ (j, a)) := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h i j hij
    by_contra hadj
    have hmem : blockEdgeClause i j (fun a ↦ σ (i, a)) (fun a ↦ σ (j, a)) ∈ bCliqueBlockCNF G :=
      (mem_bCliqueBlockCNF_iff G _).2 ⟨i, j, _, _, hij, hadj, rfl⟩
    have htrue := h _ hmem
    have hfalse : (blockEdgeClause i j (fun a ↦ σ (i, a)) (fun a ↦ σ (j, a))).eval σ = false :=
      (blockEdgeClause_eval_false_iff σ i j _ _).2 ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    simp [hfalse] at htrue
  · intro h c hc
    obtain ⟨i, j, u, v, hij, hadj, rfl⟩ := (mem_bCliqueBlockCNF_iff G c).1 hc
    by_contra hne
    have hfalse : (blockEdgeClause i j u v).eval σ = false := Bool.eq_false_iff.2 hne
    obtain ⟨hu, hv⟩ := (blockEdgeClause_eval_false_iff σ i j u v).1 hfalse
    have hu' : (fun a ↦ σ (i, a)) = u := funext hu
    have hv' : (fun a ↦ σ (j, a)) = v := funext hv
    exact hadj (hu' ▸ hv' ▸ h i j hij)

/-- `bCliqueBlockCNF G` depends only on inter-block edges, so `G` and `G ⊓ completeKPartite k b`
yield identical formulas. -/
theorem bCliqueBlockCNF_inf_completeKPartite {k b : ℕ}
    (G : SimpleGraph (Fin k × (Fin b → Bool))) :
    bCliqueBlockCNF (G ⊓ completeKPartite k b) = bCliqueBlockCNF G := by
  classical
  simp only [bCliqueBlockCNF]
  congr 1; funext i; congr 1; funext j
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    congr 1; funext u; congr 1; funext v
    have hadj : (G ⊓ completeKPartite k b).Adj (i, u) (j, v) ↔ G.Adj (i, u) (j, v) := by
      simp [completeKPartite, hij]
    simp [hadj]

/-- Clause forbidding clique slot `i` from encoding vertex `v₁` and slot `j` from encoding `v₂`. -/
@[expose]
def fullPairClause {k b : ℕ} (i j : Fin k)
    (v₁ v₂ : Fin k × (Fin b → Bool)) : Clause (FullVar k b) :=
  (List.finRange (blockBitWidth k)).map (fun a ↦ ((i, .inl a), !(blockBits k v₁.1 a))) ++
    (List.finRange b).map (fun a ↦ ((i, .inr a), !(v₁.2 a))) ++
    (List.finRange (blockBitWidth k)).map (fun a ↦ ((j, .inl a), !(blockBits k v₂.1 a))) ++
    (List.finRange b).map (fun a ↦ ((j, .inr a), !(v₂.2 a)))

/-- Length of `fullPairClause i j v₁ v₂`. -/
@[simp]
theorem fullPairClause_length {k b : ℕ} (i j : Fin k)
    (v₁ v₂ : Fin k × (Fin b → Bool)) :
    (fullPairClause i j v₁ v₂).length =
      blockBitWidth k + b + blockBitWidth k + b := by
  simp [fullPairClause]
  omega

/-- Clause forbidding clique slot `i` from taking an invalid block-index bit pattern `w` not in
`range (blockBits k)` (vacuous whenever `k` is a power of 2). -/
@[expose]
def invalidBlockClause {k b : ℕ} (i : Fin k) (w : Fin (blockBitWidth k) → Bool) :
    Clause (FullVar k b) :=
  (List.finRange (blockBitWidth k)).map (fun a ↦ ((i, .inl a), !(w a)))

/-- Length of `invalidBlockClause i w`. -/
@[simp]
theorem invalidBlockClause_length {k b : ℕ} (i : Fin k) (w : Fin (blockBitWidth k) → Bool) :
    (invalidBlockClause (b := b) i w).length = blockBitWidth k := by
  simp [invalidBlockClause]

/-- The full binary-encoded `k`-clique CNF formula `BClique(G, k)`
(`sec-preliminaries.tex:109-119`), containing edge axioms (for distinct non-adjacent vertices),
functionality axioms (for equal vertices), and invalid-code exclusion clauses when `k` is not a
power of 2. -/
noncomputable def bCliqueCNF {k b : ℕ}
    (G : SimpleGraph (Fin k × (Fin b → Bool))) : CNF (FullVar k b) := by
  classical
  let allV : List (Fin k × (Fin b → Bool)) := (Finset.univ : Finset _).toList
  let allW : List (Fin (blockBitWidth k) → Bool) := (Finset.univ : Finset _).toList
  let pairClauses : CNF (FullVar k b) :=
    (List.finRange k).flatMap fun i ↦
      (List.finRange k).flatMap fun j ↦
        if i = j then []
        else allV.flatMap fun v₁ ↦
          allV.flatMap fun v₂ ↦
            if G.Adj v₁ v₂ then [] else [fullPairClause i j v₁ v₂]
  let invalidClauses : CNF (FullVar k b) :=
    (List.finRange k).flatMap fun i ↦
      allW.flatMap fun w ↦
        if ∃ r : Fin k, blockBits k r = w then [] else [invalidBlockClause i w]
  exact pairClauses ++ invalidClauses

/-- Membership of a clause in `bCliqueCNF G`. -/
theorem mem_bCliqueCNF_iff {k b : ℕ} (G : SimpleGraph (Fin k × (Fin b → Bool)))
    (c : Clause (FullVar k b)) :
    c ∈ bCliqueCNF G ↔
      (∃ (i j : Fin k) (v₁ v₂ : Fin k × (Fin b → Bool)),
        i ≠ j ∧ ¬ G.Adj v₁ v₂ ∧ c = fullPairClause i j v₁ v₂) ∨
      (∃ (i : Fin k) (w : Fin (blockBitWidth k) → Bool),
        (∀ r : Fin k, blockBits k r ≠ w) ∧ c = invalidBlockClause i w) := by
  classical
  simp only [bCliqueCNF, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro (⟨i, j, h⟩ | ⟨i, w, _, h⟩)
    · left
      by_cases hij : i = j
      · simp [hij] at h
      · simp only [hij, ↓reduceIte, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
          true_and] at h
        rcases h with ⟨v₁, v₂, hv⟩
        by_cases hadj : G.Adj v₁ v₂
        · simp [hadj] at hv
        · simp only [hadj, ↓reduceIte, List.mem_singleton] at hv
          exact ⟨i, j, v₁, v₂, hij, hadj, hv⟩
    · right
      by_cases hex : ∃ r : Fin k, blockBits k r = w
      · simp [hex] at h
      · simp only [hex, ↓reduceIte, List.mem_singleton] at h
        push Not at hex
        exact ⟨i, w, hex, h⟩
  · rintro (⟨i, j, v₁, v₂, hij, hadj, rfl⟩ | ⟨i, w, hne, rfl⟩)
    · left
      refine ⟨i, j, ?_⟩
      simp only [hij, ↓reduceIte, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
      exact ⟨v₁, v₂, by simp [hadj]⟩
    · right
      refine ⟨i, w, Finset.mem_toList.2 (Finset.mem_univ _), ?_⟩
      have hex : ¬ ∃ r : Fin k, blockBits k r = w := by push Not; exact hne
      simp [hex]

/-- Evaluation of `fullPairClause i j v₁ v₂` being `false`. -/
theorem fullPairClause_eval_false_iff {k b : ℕ} (σ : FullVar k b → Bool)
    (i j : Fin k) (v₁ v₂ : Fin k × (Fin b → Bool)) :
    (fullPairClause i j v₁ v₂).eval σ = false ↔
      (∀ a, σ (i, .inl a) = blockBits k v₁.1 a) ∧ (∀ a, σ (i, .inr a) = v₁.2 a) ∧
      (∀ a, σ (j, .inl a) = blockBits k v₂.1 a) ∧ (∀ a, σ (j, .inr a) = v₂.2 a) := by
  rw [Bool.eq_false_iff, ne_eq, Clause.eval_eq_true_iff]
  simp only [fullPairClause, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    not_exists, not_and]
  constructor
  · intro h
    refine ⟨fun a ↦ eq_of_ne_not (h _ (Or.inl (Or.inl (Or.inl ⟨a, rfl⟩)))),
      fun a ↦ eq_of_ne_not (h _ (Or.inl (Or.inl (Or.inr ⟨a, rfl⟩)))),
      fun a ↦ eq_of_ne_not (h _ (Or.inl (Or.inr ⟨a, rfl⟩))),
      fun a ↦ eq_of_ne_not (h _ (Or.inr ⟨a, rfl⟩))⟩
  · rintro ⟨h1, h2, h3, h4⟩ l hl
    rcases hl with ((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩
    · simp [h1 a]
    · simp [h2 a]
    · simp [h3 a]
    · simp [h4 a]

/-- Evaluation of `invalidBlockClause i w` being `false`. -/
theorem invalidBlockClause_eval_false_iff {k b : ℕ} (σ : FullVar k b → Bool)
    (i : Fin k) (w : Fin (blockBitWidth k) → Bool) :
    (invalidBlockClause i w).eval σ = false ↔ ∀ a, σ (i, .inl a) = w a := by
  rw [Bool.eq_false_iff, ne_eq, Clause.eval_eq_true_iff]
  simp only [invalidBlockClause, List.mem_map, List.mem_finRange, true_and, not_exists, not_and]
  constructor
  · intro h a
    exact eq_of_ne_not (h _ ⟨a, rfl⟩)
  · rintro hw l ⟨a, rfl⟩
    simp [hw a]

/-- `bCliqueCNF G` is satisfiable iff `G` contains a `k`-clique (an injective map
`f : Fin k → V(G)` whose image is pairwise adjacent). -/
theorem bCliqueCNF_satisfiable_iff {k b : ℕ} (G : SimpleGraph (Fin k × (Fin b → Bool))) :
    (bCliqueCNF G).Satisfiable ↔
      ∃ f : Fin k → Fin k × (Fin b → Bool), ∀ i j : Fin k, i ≠ j → G.Adj (f i) (f j) := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_eq_true_iff] at hσ
    have hvalid : ∀ i : Fin k, ∃ r : Fin k, blockBits k r = fun a ↦ σ (i, .inl a) := by
      intro i
      by_contra hno
      push Not at hno
      have hmem : invalidBlockClause i (fun a ↦ σ (i, .inl a)) ∈ bCliqueCNF G :=
        (mem_bCliqueCNF_iff G _).2 (Or.inr ⟨i, _, hno, rfl⟩)
      have ht := hσ _ hmem
      have hf : (invalidBlockClause i (fun a ↦ σ (i, .inl a))).eval σ = false :=
        (invalidBlockClause_eval_false_iff σ i _).2 (fun _ ↦ rfl)
      simp [hf] at ht
    choose r hr using hvalid
    refine ⟨fun i ↦ (r i, fun a ↦ σ (i, .inr a)), fun i j hij ↦ ?_⟩
    by_contra hadj
    have hmem : fullPairClause i j (r i, fun a ↦ σ (i, .inr a)) (r j, fun a ↦ σ (j, .inr a)) ∈
        bCliqueCNF G :=
      (mem_bCliqueCNF_iff G _).2 (Or.inl ⟨i, j, _, _, hij, hadj, rfl⟩)
    have ht := hσ _ hmem
    have hf : (fullPairClause i j (r i, fun a ↦ σ (i, .inr a))
        (r j, fun a ↦ σ (j, .inr a))).eval σ = false :=
      (fullPairClause_eval_false_iff σ i j _ _).2
        ⟨fun a ↦ (congr_fun (hr i) a).symm, fun _ ↦ rfl,
          fun a ↦ (congr_fun (hr j) a).symm, fun _ ↦ rfl⟩
    simp [hf] at ht
  · rintro ⟨f, hf⟩
    let σ : FullVar k b → Bool := fun p ↦
      match p.2 with
      | .inl a => blockBits k (f p.1).1 a
      | .inr a => (f p.1).2 a
    refine ⟨σ, (CNF.eval_eq_true_iff σ _).2 fun c hc ↦ ?_⟩
    rcases (mem_bCliqueCNF_iff G c).1 hc with
      ⟨i, j, v₁, v₂, hij, hadj, rfl⟩ | ⟨i, w, hne, rfl⟩
    · by_contra hf'
      have hfalse := Bool.eq_false_iff.2 hf'
      obtain ⟨h1, h2, h3, h4⟩ := (fullPairClause_eval_false_iff σ i j v₁ v₂).1 hfalse
      have hv1 : f i = v₁ :=
        Prod.ext (blockBits_injective k (funext h1)) (funext h2)
      have hv2 : f j = v₂ :=
        Prod.ext (blockBits_injective k (funext h3)) (funext h4)
      exact hadj (hv1 ▸ hv2 ▸ hf i j hij)
    · by_contra hf'
      have hfalse := Bool.eq_false_iff.2 hf'
      have hw := (invalidBlockClause_eval_false_iff σ i w).1 hfalse
      exact hne (f i).1 (funext hw)

/-- The canonical block-respecting embedding `liftBlockAssign` extending an assignment
`σ : BlockVar k b → Bool` to `FullVar k b` by fixing the high bits of slot `i` to
`blockBits k i`. -/
@[expose]
def liftBlockAssign {k b : ℕ} (σ : BlockVar k b → Bool) : FullVar k b → Bool
  | (i, .inl a) => blockBits k i a
  | (i, .inr a) => σ (i, a)

/-- Value of `liftBlockAssign σ` on block-index bits. -/
@[simp]
theorem liftBlockAssign_inl {k b : ℕ} (σ : BlockVar k b → Bool) (i : Fin k)
    (a : Fin (blockBitWidth k)) :
    liftBlockAssign σ (i, .inl a) = blockBits k i a := rfl

/-- Value of `liftBlockAssign σ` on intra-block bits. -/
@[simp]
theorem liftBlockAssign_inr {k b : ℕ} (σ : BlockVar k b → Bool) (i : Fin k) (a : Fin b) :
    liftBlockAssign σ (i, .inr a) = σ (i, a) := rfl

/-- Under `liftBlockAssign`, every clause of `bCliqueCNF G` either becomes tautological or agrees
on all assignments with a clause of `bCliqueBlockCNF (G ⊓ completeKPartite k b)`. -/
theorem eval_bCliqueCNF_liftBlockAssign {k b : ℕ}
    (G : SimpleGraph (Fin k × (Fin b → Bool))) (c : Clause (FullVar k b))
    (hc : c ∈ bCliqueCNF G) :
    (∀ σ : BlockVar k b → Bool, c.eval (liftBlockAssign σ) = true) ∨
      ∃ c' ∈ bCliqueBlockCNF (G ⊓ completeKPartite k b),
        ∀ σ : BlockVar k b → Bool, c.eval (liftBlockAssign σ) = c'.eval σ := by
  rcases (mem_bCliqueCNF_iff G c).1 hc with
    ⟨i, j, v₁, v₂, hij, hadj, rfl⟩ | ⟨i, w, hne, rfl⟩
  · by_cases h1 : v₁.1 = i ∧ v₂.1 = j
    · right
      rcases h1 with ⟨hv1, hv2⟩
      have hv1eq : v₁ = (i, v₁.2) := Prod.ext hv1 rfl
      have hv2eq : v₂ = (j, v₂.2) := Prod.ext hv2 rfl
      have hadj' : ¬ (G ⊓ completeKPartite k b).Adj (i, v₁.2) (j, v₂.2) := by
        intro h
        exact hadj (hv1eq.symm ▸ hv2eq.symm ▸ h.1)
      refine ⟨blockEdgeClause i j v₁.2 v₂.2,
        (mem_bCliqueBlockCNF_iff _ _).2 ⟨i, j, v₁.2, v₂.2, hij, hadj', rfl⟩, fun σ ↦ ?_⟩
      cases hL : (fullPairClause i j v₁ v₂).eval (liftBlockAssign σ) <;>
        cases hR : (blockEdgeClause i j v₁.2 v₂.2).eval σ
      · rfl
      · exfalso
        have hfalse := (fullPairClause_eval_false_iff (liftBlockAssign σ) i j v₁ v₂).1 hL
        have hR' := (blockEdgeClause_eval_false_iff σ i j v₁.2 v₂.2).2 ⟨hfalse.2.1, hfalse.2.2.2⟩
        simp [hR'] at hR
      · exfalso
        have hfalse := (blockEdgeClause_eval_false_iff σ i j v₁.2 v₂.2).1 hR
        have hL' := (fullPairClause_eval_false_iff (liftBlockAssign σ) i j v₁ v₂).2
          ⟨fun a ↦ by simp [liftBlockAssign, hv1], hfalse.1,
            fun a ↦ by simp [liftBlockAssign, hv2], hfalse.2⟩
        simp [hL'] at hL
      · rfl
    · left
      intro σ
      by_contra hne
      have hfalse := (fullPairClause_eval_false_iff (liftBlockAssign σ) i j v₁ v₂).1
        (Bool.eq_false_iff.2 hne)
      have hv1 : i = v₁.1 := blockBits_injective k (funext hfalse.1)
      have hv2 : j = v₂.1 := blockBits_injective k (funext hfalse.2.2.1)
      exact h1 ⟨hv1.symm, hv2.symm⟩
  · left
    intro σ
    by_contra hne'
    have hfalse := (invalidBlockClause_eval_false_iff (liftBlockAssign σ) i w).1
      (Bool.eq_false_iff.2 hne')
    exact hne i (funext hfalse)

end BinaryCliqueCNF

/-! ### Communication Search Problems and Block Restriction (Section 2.4) -/

section CommSearch

/-- The bipartite block-encoded clique communication search problem `S_G = BClique_block^{cc}(G, k)`
(`sec-binCliqueRandComm.tex:18`): Alice gets `x : Fin k → Fin h → Bool`, Bob gets
`y : Fin k → Fin h → Bool`, and valid outputs are ordered pairs `(u, v)` of vertices from
distinct blocks selected by `(x, y)` that are non-adjacent in `G`. -/
@[expose]
def bCliqueBlockCommRel {k h : ℕ} (G : SimpleGraph (Fin k × (Fin (2 * h) → Bool)))
    (x y : Fin k → Fin h → Bool)
    (out : (Fin k × (Fin (2 * h) → Bool)) × (Fin k × (Fin (2 * h) → Bool))) : Prop :=
  out.1.1 ≠ out.2.1 ∧
    out.1 = mkHalfVertex out.1.1 (x out.1.1) (y out.1.1) ∧
    out.2 = mkHalfVertex out.2.1 (x out.2.1) (y out.2.1) ∧
    ¬ G.Adj out.1 out.2

/-- The full binary-encoded clique communication search problem `BClique^{cc}(G, k)`
(`sec-preliminaries.tex:162`): Alice holds the block-index bits and `X`-half of each clique member,
Bob holds the `Y`-half, and valid outputs are pairs `(u, v)` from two distinct slots `i ≠ j` that
are non-adjacent (or equal) in `G`. -/
@[expose]
def bCliqueCommRel {k h : ℕ} (G : SimpleGraph (Fin k × (Fin (2 * h) → Bool)))
    (x : Fin k → (Fin (blockBitWidth k) → Bool) × (Fin h → Bool))
    (y : Fin k → Fin h → Bool)
    (out : (Fin k × (Fin (2 * h) → Bool)) × (Fin k × (Fin (2 * h) → Bool))) : Prop :=
  ∃ i j : Fin k, i ≠ j ∧
    blockBits k out.1.1 = (x i).1 ∧ out.1 = mkHalfVertex out.1.1 (x i).2 (y i) ∧
    blockBits k out.2.1 = (x j).1 ∧ out.2 = mkHalfVertex out.2.1 (x j).2 (y j) ∧
    ¬ G.Adj out.1 out.2

/-- **Communication version of Lemma 2.5 (`sec-preliminaries.tex:163`)**: any public-coin
randomized communication protocol solving `bCliqueCommRel G` with error `ε` yields one solving
`bCliqueBlockCommRel (G ⊓ completeKPartite k (2 * h))` with at most the same cost and error `ε`. -/
theorem bCliqueComm_to_block {k h : ℕ} (G : SimpleGraph (Fin k × (Fin (2 * h) → Bool)))
    (ε : ℝ) :
    PublicCoin.ecomplexity ε (bCliqueBlockCommRel (G ⊓ completeKPartite k (2 * h)))
      Set.univ Set.univ ≤
    PublicCoin.ecomplexity ε (bCliqueCommRel G) Set.univ Set.univ := by
  rw [PublicCoin.le_ecomplexity_iff]
  intro μ hμ
  let embed : (Fin k → Fin h → Bool) →
      (Fin k → (Fin (blockBitWidth k) → Bool) × (Fin h → Bool)) :=
    fun x i ↦ (blockBits k i, x i)
  let μ' : PublicCoin (Fin k → Fin h → Bool) (Fin k → Fin h → Bool)
      ((Fin k × (Fin (2 * h) → Bool)) × (Fin k × (Fin (2 * h) → Bool))) :=
    μ.map (Protocol.comap embed id)
  have hsol : μ'.Solves ε (bCliqueBlockCommRel (G ⊓ completeKPartite k (2 * h)))
      Set.univ Set.univ := by
    intro x _ y _
    have hxy := hμ (embed x) trivial y trivial
    refine le_trans ?_ hxy
    simp only [PublicCoin.errorProb, Cslib.Probability.PMF.errorProb, μ',
      PMF.toOuterMeasure_map_apply]
    refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (μ.toOuterMeasure.mono ?_)
    intro p hp
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Protocol.run_comap, id_eq] at hp ⊢
    intro hrel
    apply hp
    obtain ⟨i, j, hij, hbi, hui, hbj, hvj, hadj⟩ := hrel
    have hi : (p.run (embed x) y).1.1 = i := blockBits_injective k hbi
    have hj : (p.run (embed x) y).2.1 = j := blockBits_injective k hbj
    refine ⟨hi.symm ▸ hj.symm ▸ hij, ?_, ?_, fun h' ↦ hadj h'.1⟩
    · simpa [hi, embed] using hui
    · simpa [hj, embed] using hvj
  have hdepth : μ'.depth ≤ μ.depth := by
    rw [PublicCoin.depth_le_iff]
    intro p' hp'
    rw [PMF.mem_support_map_iff] at hp'
    obtain ⟨p, hp, rfl⟩ := hp'
    simpa [Protocol.depth_comap] using PublicCoin.depth_le_depth hp
  exact le_trans (PublicCoin.ecomplexity_le_depth hsol) hdepth

end CommSearch

end Papers.arxiv_2605_10941
