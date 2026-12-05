module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nur Mohammad Sanfui, Supriyo Dutta,
   "Quantum State Routing and Perfect State Transfer on Signed Graphs under Environmental
   Noise", arXiv:2609.39890 (v1), https://arxiv.org/abs/2609.39890v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.SignedGraph.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Quantum Routers and Signed-Graph Szegedy Quantum Walk Definitions

Core carriers and definitions for quantum state routing and coined Szegedy quantum walks on
edge-duplicated signed graphs (`arXiv:2609.39890v1`, Sections 2–3).

## Main declarations

- `Papers.arxiv_2609_39890.QuantumRouter`: network Hilbert space with unit source state,
  orthonormal destination ports, and control-indexed discrete-time unitary evolution.
- `Papers.arxiv_2609_39890.QuantumRouter.ForwardsWithPhase`,
  `Papers.arxiv_2609_39890.QuantumRouter.ForwardsTo`,
  `Papers.arxiv_2609_39890.QuantumRouter.transferFidelity`,
  `Papers.arxiv_2609_39890.QuantumRouter.ZeroLeakage`,
  `Papers.arxiv_2609_39890.QuantumRouter.PreservesCoherenceWithPhase`,
  `Papers.arxiv_2609_39890.QuantumRouter.IsDeterministic`: router forwarding, fidelity,
  crosstalk-free zero leakage, tensor-payload coherence preservation, and equivalence of the
  three deterministic routing axioms with phase-coherent forwarding.
- `Papers.arxiv_2609_39890.SignedDigraph`, `Papers.arxiv_2609_39890.SignedSimpleGraph`:
  signed directed graphs and undirected signed simple graphs with canonical edge duplication
  `toSignedDigraph` and multigraph bridge `toSignedGraph`.
- `Papers.arxiv_2609_39890.SignedSimpleGraph.outgoingDarts`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.posOutDeg`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.negOutDeg`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.arcProb`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.walkStochasticMatrix`: positive/negative
  out-degrees, bias-`α` arc transition probabilities, and random-walk matrix.
- `Papers.arxiv_2609_39890.SignedSimpleGraph.incidenceVec`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.coinMatrix`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.shiftMatrix`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.szegedyWalk`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.vertexState`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.HasPST`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.AdmitsPST`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.stateFidelity`: coined Szegedy walk operators,
  uniform outgoing vertex states, perfect state transfer, and state-transfer fidelity.

## Source correspondence

Corresponds to `Glued_Tree.tex` (`arXiv:2609.39890v1`):
- Section 2 (`Glued_Tree.tex:80–97`): Definition 1 (`QuantumRouter`, `ForwardsWithPhase`,
  `ForwardsTo`, `ZeroLeakage`) and deterministic router axioms (`transferFidelity`,
  `PreservesCoherenceWithPhase`, `IsDeterministic`,
  `QuantumRouter.isDeterministic_iff_forall_forwardsTo`).
- Section 3 (`Glued_Tree.tex:112–336`): signed digraphs and edge duplication (`SignedDigraph`,
  `SignedSimpleGraph`, `toSignedDigraph`), Equations `\label{outpositivedegree}`–`\label{prob}`
  (`posOutDeg`, `negOutDeg`, `arcProb`), stochastic matrix (`walkStochasticMatrix`), incidence
  vectors and Equation `\label{coin}` (`incidenceVec`, `coinMatrix`, `shiftMatrix`,
  `szegedyWalk`), Definition 2 `\label{pst}` (`vertexState`, `HasPST`, `AdmitsPST`), and
  state-transfer fidelity (`stateFidelity`).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Sections 4, 5, and 6.2).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_39890

open Matrix SimpleGraph
open scoped InnerProductSpace TensorProduct

/-! ### Section 2: Quantum Routers and Deterministic Routing Axioms -/

section QuantumRouter

/-- A quantum router on a complex Hilbert space `H` with classical control space `C` and
destination index type `K`, consisting of a normalized input port `source`, an orthonormal family
of destination ports `dest`, and a control-dependent discrete-time unitary evolution `evol`. -/
structure QuantumRouter (H C K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- The normalized input (sender) port state `|S⟩`. -/
  source : H
  /-- Unit-norm condition `‖|S⟩‖ = 1` on the input port. -/
  norm_source : ‖source‖ = 1
  /-- Family of candidate destination (receiver) port states `|D_k⟩`. -/
  dest : K → H
  /-- Mutual orthonormality `⟨D_i | D_j⟩ = δ_{ij}` of destination ports. -/
  orthonormal_dest : Orthonormal ℂ dest
  /-- Discrete-time unitary evolution operator `U(c)` parameterized by control `c : C`. -/
  evol : C → (H ≃ₗᵢ[ℂ] H)

namespace QuantumRouter

variable {H C K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The `t`-step evolved state `U(c)^t |S⟩` starting from the router's input port. -/
def evolvedSource (R : QuantumRouter H C K) (c : C) (t : ℕ) : H :=
  ((R.evol c).toLinearMap ^ t) R.source

theorem evolvedSource_def (R : QuantumRouter H C K) (c : C) (t : ℕ) :
    R.evolvedSource c t = ((R.evol c).toLinearMap ^ t) R.source := by rfl

@[simp]
theorem evolvedSource_zero (R : QuantumRouter H C K) (c : C) :
    R.evolvedSource c 0 = R.source := by
  simp [evolvedSource]

@[simp]
theorem evolvedSource_succ (R : QuantumRouter H C K) (c : C) (t : ℕ) :
    R.evolvedSource c (t + 1) = R.evol c (R.evolvedSource c t) := by
  simp [evolvedSource, pow_succ']

/-- Deterministic forwarding to destination `k` at control `c` and arrival time `t` with global
phase `e^{i θ}`: `U(c)^t |S⟩ = e^{i θ} |D_k⟩`. -/
def ForwardsWithPhase (R : QuantumRouter H C K) (k : K) (c : C) (t : ℕ) (θ : ℝ) : Prop :=
  R.evolvedSource c t = Complex.exp (Complex.I * (θ : ℂ)) • R.dest k

theorem forwardsWithPhase_def (R : QuantumRouter H C K) (k : K) (c : C) (t : ℕ) (θ : ℝ) :
    R.ForwardsWithPhase k c t θ =
      (R.evolvedSource c t = Complex.exp (Complex.I * (θ : ℂ)) • R.dest k) := by rfl

@[simp]
theorem forwardsWithPhase_iff {R : QuantumRouter H C K} {k : K} {c : C} {t : ℕ} {θ : ℝ} :
    R.ForwardsWithPhase k c t θ ↔
      R.evolvedSource c t = Complex.exp (Complex.I * (θ : ℂ)) • R.dest k := by rfl

/-- Deterministic forwarding to destination `k` at control `c` and arrival time `t` up to some
real phase `θ`. -/
def ForwardsTo (R : QuantumRouter H C K) (k : K) (c : C) (t : ℕ) : Prop :=
  ∃ θ : ℝ, R.ForwardsWithPhase k c t θ

theorem forwardsTo_def (R : QuantumRouter H C K) (k : K) (c : C) (t : ℕ) :
    R.ForwardsTo k c t = ∃ θ : ℝ, R.ForwardsWithPhase k c t θ := by rfl

@[simp]
theorem forwardsTo_iff {R : QuantumRouter H C K} {k : K} {c : C} {t : ℕ} :
    R.ForwardsTo k c t ↔ ∃ θ : ℝ, R.ForwardsWithPhase k c t θ := by rfl

/-- State-transfer fidelity `F_{S → D_k}(t; c) = |⟨D_k | U(c)^t | S⟩|^2`. -/
def transferFidelity (R : QuantumRouter H C K) (k : K) (c : C) (t : ℕ) : ℝ :=
  ‖⟪R.dest k, R.evolvedSource c t⟫_ℂ‖ ^ 2

theorem transferFidelity_def (R : QuantumRouter H C K) (k : K) (c : C) (t : ℕ) :
    R.transferFidelity k c t = ‖⟪R.dest k, R.evolvedSource c t⟫_ℂ‖ ^ 2 := by rfl

/-- Zero-leakage (crosstalk suppression) condition at destination `k`: the evolved state is
orthogonal to every unintended destination port `D_j` (`j ≠ k`). -/
def ZeroLeakage (R : QuantumRouter H C K) (k : K) (c : C) (t : ℕ) : Prop :=
  ∀ j : K, j ≠ k → ⟪R.dest j, R.evolvedSource c t⟫_ℂ = 0

theorem zeroLeakage_def (R : QuantumRouter H C K) (k : K) (c : C) (t : ℕ) :
    R.ZeroLeakage k c t = ∀ j : K, j ≠ k → ⟪R.dest j, R.evolvedSource c t⟫_ℂ = 0 := by rfl

@[simp]
theorem zeroLeakage_iff {R : QuantumRouter H C K} {k : K} {c : C} {t : ℕ} :
    R.ZeroLeakage k c t ↔ ∀ j : K, j ≠ k → ⟪R.dest j, R.evolvedSource c t⟫_ℂ = 0 := by rfl

/-- Coherence preservation for an arbitrary two-level qubit payload `a |0⟩ + b |1⟩` coupled to
the network spatial Hilbert space `H ⊗[ℂ] (Fin 2 → ℂ)`. -/
def PreservesCoherenceWithPhase (R : QuantumRouter H C K) (k : K) (c : C) (t : ℕ) (θ : ℝ) : Prop :=
  ∀ a b : ℂ,
    (((R.evol c).toLinearMap ^ t).rTensor (Fin 2 → ℂ))
        (a • (R.source ⊗ₜ[ℂ] Pi.single (0 : Fin 2) (1 : ℂ)) +
          b • (R.source ⊗ₜ[ℂ] Pi.single (1 : Fin 2) (1 : ℂ))) =
      Complex.exp (Complex.I * (θ : ℂ)) •
        (R.dest k ⊗ₜ[ℂ]
          (a • Pi.single (0 : Fin 2) (1 : ℂ) + b • Pi.single (1 : Fin 2) (1 : ℂ)))

theorem preservesCoherenceWithPhase_def (R : QuantumRouter H C K) (k : K) (c : C) (t : ℕ)
    (θ : ℝ) :
    R.PreservesCoherenceWithPhase k c t θ =
      ∀ a b : ℂ,
        (((R.evol c).toLinearMap ^ t).rTensor (Fin 2 → ℂ))
            (a • (R.source ⊗ₜ[ℂ] Pi.single (0 : Fin 2) (1 : ℂ)) +
              b • (R.source ⊗ₜ[ℂ] Pi.single (1 : Fin 2) (1 : ℂ))) =
          Complex.exp (Complex.I * (θ : ℂ)) •
            (R.dest k ⊗ₜ[ℂ]
              (a • Pi.single (0 : Fin 2) (1 : ℂ) + b • Pi.single (1 : Fin 2) (1 : ℂ))) := by rfl

/-- Full deterministic quantum router predicate combining all three routing axioms: deterministic
forwarding with unit fidelity, zero leakage into unintended ports, and coherence preservation for
arbitrary qubit superpositions. -/
def IsDeterministic (R : QuantumRouter H C K) : Prop :=
  ∀ k : K, ∃ (c : C) (t : ℕ) (θ : ℝ),
    R.ForwardsWithPhase k c t θ ∧
      R.transferFidelity k c t = 1 ∧
      R.ZeroLeakage k c t ∧
      R.PreservesCoherenceWithPhase k c t θ

theorem isDeterministic_def (R : QuantumRouter H C K) :
    R.IsDeterministic =
      ∀ k : K, ∃ (c : C) (t : ℕ) (θ : ℝ),
        R.ForwardsWithPhase k c t θ ∧
          R.transferFidelity k c t = 1 ∧
          R.ZeroLeakage k c t ∧
          R.PreservesCoherenceWithPhase k c t θ := by rfl

/-- Norm preservation of `R.evolvedSource c t` at every discrete time step `t`. -/
@[simp]
theorem norm_evolvedSource (R : QuantumRouter H C K) (c : C) (t : ℕ) :
    ‖R.evolvedSource c t‖ = 1 := by
  induction t with
  | zero => exact R.norm_source
  | succ t ih => rw [evolvedSource_succ, LinearIsometryEquiv.norm_map, ih]

/-- Deterministic forwarding with phase `θ` implies unit state-transfer fidelity `F = 1`. -/
theorem ForwardsWithPhase.transferFidelity_eq_one {R : QuantumRouter H C K} {k : K} {c : C}
    {t : ℕ} {θ : ℝ} (hf : R.ForwardsWithPhase k c t θ) :
    R.transferFidelity k c t = 1 := by
  have hnorm : ‖R.dest k‖ = 1 := R.orthonormal_dest.1 k
  have hinner : ⟪R.dest k, R.dest k⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm]
    simp
  rw [transferFidelity, forwardsWithPhase_iff.mp hf, inner_smul_right, hinner, mul_one,
    mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, one_pow]

/-- Deterministic forwarding to `k` forces zero inner-product leakage at every `j ≠ k`. -/
theorem ForwardsWithPhase.zeroLeakage {R : QuantumRouter H C K} {k : K} {c : C} {t : ℕ} {θ : ℝ}
    (hf : R.ForwardsWithPhase k c t θ) :
    R.ZeroLeakage k c t := by
  intro j hjk
  rw [forwardsWithPhase_iff.mp hf, inner_smul_right, R.orthonormal_dest.2 hjk, mul_zero]

/-- Zero leakage at `k` implies zero leakage fidelity `F_{S → D_j}(t; c) = 0` for all `j ≠ k`. -/
theorem ZeroLeakage.transferFidelity_eq_zero {R : QuantumRouter H C K} {k j : K} {c : C} {t : ℕ}
    (hz : R.ZeroLeakage k c t) (hjk : j ≠ k) :
    R.transferFidelity j c t = 0 := by
  rw [transferFidelity, hz j hjk, norm_zero, sq, mul_zero]

/-- Deterministic forwarding with phase `θ` automatically preserves arbitrary two-level qubit
payload coherence under the tensor-product evolution `U(c)^t ⊗ I`. -/
theorem ForwardsWithPhase.preservesCoherenceWithPhase {R : QuantumRouter H C K} {k : K} {c : C}
    {t : ℕ} {θ : ℝ} (hf : R.ForwardsWithPhase k c t θ) :
    R.PreservesCoherenceWithPhase k c t θ := by
  intro a b
  have hsrc : ((R.evol c).toLinearMap ^ t) R.source =
      Complex.exp (Complex.I * (θ : ℂ)) • R.dest k := hf
  rw [map_add, map_smul, map_smul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hsrc,
    TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul, smul_add,
    ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', smul_comm a, smul_comm b]

/-- A quantum router satisfies all three deterministic routing axioms if and only if every
destination port `k` admits phase-coherent forwarding `R.ForwardsTo k c t`. -/
theorem isDeterministic_iff_forall_forwardsTo (R : QuantumRouter H C K) :
    R.IsDeterministic ↔ ∀ k : K, ∃ (c : C) (t : ℕ), R.ForwardsTo k c t := by
  constructor
  · intro h k
    rcases h k with ⟨c, t, θ, hf, _, _, _⟩
    exact ⟨c, t, θ, hf⟩
  · intro h k
    rcases h k with ⟨c, t, θ, hf⟩
    exact ⟨c, t, θ, hf, hf.transferFidelity_eq_one, hf.zeroLeakage,
      hf.preservesCoherenceWithPhase⟩

end QuantumRouter

end QuantumRouter

/-! ### Section 3: Signed Graphs, Edge Duplication, and Coined Szegedy Quantum Walks -/

section SignedSzegedyDefs

/-- A signed directed graph on vertex type `V`, consisting of a `Digraph V` and a sign assignment
on ordered vertex pairs in `Graph.Sign` (`.pos` or `.neg`). -/
@[ext]
structure SignedDigraph (V : Type*) where
  /-- The underlying directed graph. -/
  digraph : Digraph V
  /-- Sign assigned to each directed arc `(u, v)`. -/
  sign : V × V → Graph.Sign

namespace SignedDigraph

variable {V : Type*} [Fintype V] (D : SignedDigraph V) [DecidableRel D.digraph.Adj]

/-- Positive out-degree `d_o^+(u)` of vertex `u` in a signed directed graph. -/
def posOutDeg (u : V) : ℕ :=
  (Finset.univ.filter fun v : V ↦ D.digraph.Adj u v ∧ D.sign (u, v) = .pos).card

theorem posOutDeg_def (u : V) :
    D.posOutDeg u =
      (Finset.univ.filter fun v : V ↦ D.digraph.Adj u v ∧ D.sign (u, v) = .pos).card := by rfl

/-- Negative out-degree `d_o^-(u)` of vertex `u` in a signed directed graph. -/
def negOutDeg (u : V) : ℕ :=
  (Finset.univ.filter fun v : V ↦ D.digraph.Adj u v ∧ D.sign (u, v) = .neg).card

theorem negOutDeg_def (u : V) :
    D.negOutDeg u =
      (Finset.univ.filter fun v : V ↦ D.digraph.Adj u v ∧ D.sign (u, v) = .neg).card := by rfl

end SignedDigraph

/-- A signed undirected simple graph on vertex type `V`, consisting of `graph : SimpleGraph V`
and an undirected edge-sign assignment `sign : Sym2 V → Graph.Sign`. -/
@[ext]
structure SignedSimpleGraph (V : Type*) where
  /-- The underlying undirected simple graph. -/
  graph : SimpleGraph V
  /-- Sign `.pos` or `.neg` assigned to each unordered vertex pair `Sym2 V`. -/
  sign : Sym2 V → Graph.Sign

namespace SignedSimpleGraph

section General

variable {V : Type*} (S : SignedSimpleGraph V)

/-- Edge duplication converting an undirected signed simple graph `S` into its oppositely oriented
signed directed graph `S.toSignedDigraph`, preserving edge signs on both orientations. -/
def toSignedDigraph : SignedDigraph V where
  digraph := S.graph.toDigraph
  sign p := S.sign s(p.1, p.2)

theorem toSignedDigraph_def :
    S.toSignedDigraph = ⟨S.graph.toDigraph, fun p ↦ S.sign s(p.1, p.2)⟩ := by rfl

@[simp]
theorem toSignedDigraph_adj_iff (u v : V) :
    S.toSignedDigraph.digraph.Adj u v ↔ S.graph.Adj u v := by rfl

/-- Decidability of adjacency in `S.toSignedDigraph.digraph` inherited from `S.graph`. -/
instance instDecidableRelToSignedDigraphAdj [DecidableRel S.graph.Adj] :
    DecidableRel S.toSignedDigraph.digraph.Adj :=
  fun u v ↦ decidable_of_iff (S.graph.Adj u v) (S.toSignedDigraph_adj_iff u v).symm

@[simp]
theorem toSignedDigraph_sign (u v : V) :
    S.toSignedDigraph.sign (u, v) = S.sign s(u, v) := by rfl

theorem toSignedDigraph_sign_swap (u v : V) :
    S.toSignedDigraph.sign (v, u) = S.toSignedDigraph.sign (u, v) := by
  simp [Sym2.eq_swap]

/-- Canonical view of `S` as a `SignedGraph V (Sym2 V)` on `Graph.ofSimpleGraph S.graph`. -/
def toSignedGraph : SignedGraph V (Sym2 V) where
  graph := Graph.ofSimpleGraph S.graph
  sign := S.sign

theorem toSignedGraph_def :
    S.toSignedGraph = ⟨Graph.ofSimpleGraph S.graph, S.sign⟩ := by rfl

/-- Sign of a directed arc (`Dart`) inherited from its underlying undirected edge. -/
def dartSign (e : S.graph.Dart) : Graph.Sign :=
  S.sign e.edge

theorem dartSign_def (e : S.graph.Dart) : S.dartSign e = S.sign e.edge := by rfl

@[simp]
theorem dartSign_mk {u v : V} (h : S.graph.Adj u v) :
    S.dartSign ⟨(u, v), h⟩ = S.sign s(u, v) := by rfl

@[simp]
theorem dartSign_symm (e : S.graph.Dart) : S.dartSign e.symm = S.dartSign e := by
  simp [dartSign]

end General

section ShiftOnly

variable {V : Type*} [DecidableEq V] (S : SignedSimpleGraph V)

/-- Flip-flop shift operator matrix `S` sending each directed arc `|e⟩ = |(u, v)⟩` to its
reversed arc `|e⁻¹⟩ = |(v, u)⟩`. -/
def shiftMatrix : Matrix S.graph.Dart S.graph.Dart ℂ :=
  Matrix.of fun f e ↦ if f = e.symm then 1 else 0

theorem shiftMatrix_def :
    S.shiftMatrix = Matrix.of fun f e ↦ if f = e.symm then 1 else 0 := by rfl

@[simp]
theorem shiftMatrix_apply (f e : S.graph.Dart) :
    S.shiftMatrix f e = if f = e.symm then 1 else 0 := by rfl

end ShiftOnly

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V] (S : SignedSimpleGraph V)
  [DecidableRel S.graph.Adj]

/-- Outgoing arc finset `O_u = {e : S.graph.Dart | e.fst = u}` from vertex `u`. -/
def outgoingDarts (u : V) : Finset S.graph.Dart :=
  Finset.univ.filter fun e : S.graph.Dart ↦ e.fst = u

theorem outgoingDarts_def (u : V) :
    S.outgoingDarts u = Finset.univ.filter fun e : S.graph.Dart ↦ e.fst = u := by rfl

@[simp]
theorem mem_outgoingDarts_iff {u : V} {e : S.graph.Dart} :
    e ∈ S.outgoingDarts u ↔ e.fst = u := by
  simp [outgoingDarts]

/-- Positive outgoing arcs `{e ∈ O_u | σ(e) = +}` from vertex `u`. -/
def posOutgoingDarts (u : V) : Finset S.graph.Dart :=
  (S.outgoingDarts u).filter fun e ↦ S.dartSign e = .pos

theorem posOutgoingDarts_def (u : V) :
    S.posOutgoingDarts u = (S.outgoingDarts u).filter fun e ↦ S.dartSign e = .pos := by rfl

@[simp]
theorem mem_posOutgoingDarts_iff {u : V} {e : S.graph.Dart} :
    e ∈ S.posOutgoingDarts u ↔ e.fst = u ∧ S.dartSign e = .pos := by
  simp [posOutgoingDarts]

/-- Negative outgoing arcs `{e ∈ O_u | σ(e) = -}` from vertex `u`. -/
def negOutgoingDarts (u : V) : Finset S.graph.Dart :=
  (S.outgoingDarts u).filter fun e ↦ S.dartSign e = .neg

theorem negOutgoingDarts_def (u : V) :
    S.negOutgoingDarts u = (S.outgoingDarts u).filter fun e ↦ S.dartSign e = .neg := by rfl

@[simp]
theorem mem_negOutgoingDarts_iff {u : V} {e : S.graph.Dart} :
    e ∈ S.negOutgoingDarts u ↔ e.fst = u ∧ S.dartSign e = .neg := by
  simp [negOutgoingDarts]

/-- Positive out-degree `d_o^+(u)` of vertex `u` in the edge-duplicated signed graph. -/
def posOutDeg (u : V) : ℕ :=
  (S.posOutgoingDarts u).card

theorem posOutDeg_def (u : V) : S.posOutDeg u = (S.posOutgoingDarts u).card := by rfl

/-- Negative out-degree `d_o^-(u)` of vertex `u` in the edge-duplicated signed graph. -/
def negOutDeg (u : V) : ℕ :=
  (S.negOutgoingDarts u).card

theorem negOutDeg_def (u : V) : S.negOutDeg u = (S.negOutgoingDarts u).card := by rfl

/-- Transition probability `p(e)` of selecting outgoing arc `e` under sign-bias parameter `α`. -/
def arcProb (α : ℝ) (e : S.graph.Dart) : ℝ :=
  if S.negOutDeg e.fst = 0 then (S.posOutDeg e.fst : ℝ)⁻¹
  else if S.posOutDeg e.fst = 0 then (S.negOutDeg e.fst : ℝ)⁻¹
  else match S.dartSign e with
    | .pos => α / (S.posOutDeg e.fst : ℝ)
    | .neg => (1 - α) / (S.negOutDeg e.fst : ℝ)

theorem arcProb_def (α : ℝ) (e : S.graph.Dart) :
    S.arcProb α e =
      if S.negOutDeg e.fst = 0 then (S.posOutDeg e.fst : ℝ)⁻¹
      else if S.posOutDeg e.fst = 0 then (S.negOutDeg e.fst : ℝ)⁻¹
      else match S.dartSign e with
        | .pos => α / (S.posOutDeg e.fst : ℝ)
        | .neg => (1 - α) / (S.negOutDeg e.fst : ℝ) := by rfl

/-- Random-walk transition matrix `M = (m_{ij})` on `V`, where `m_{ij} = p((j, i))` when `(j, i)`
is a directed arc and `0` otherwise. -/
def walkStochasticMatrix (α : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if h : S.graph.Adj j i then S.arcProb α ⟨(j, i), h⟩ else 0

theorem walkStochasticMatrix_def (α : ℝ) :
    S.walkStochasticMatrix α =
      Matrix.of fun i j ↦ if h : S.graph.Adj j i then S.arcProb α ⟨(j, i), h⟩ else 0 := by rfl

@[simp]
theorem walkStochasticMatrix_apply (α : ℝ) (i j : V) :
    S.walkStochasticMatrix α i j =
      if h : S.graph.Adj j i then S.arcProb α ⟨(j, i), h⟩ else 0 := by rfl

/-- Vertex incidence vector `a_u = ∑_{e ∈ O_u} √(p(e)) |e⟩` in the complex arc space. -/
def incidenceVec (α : ℝ) (u : V) : S.graph.Dart → ℂ :=
  fun e ↦ if e.fst = u then (Real.sqrt (S.arcProb α e) : ℂ) else 0

theorem incidenceVec_def (α : ℝ) (u : V) :
    S.incidenceVec α u =
      fun e ↦ if e.fst = u then (Real.sqrt (S.arcProb α e) : ℂ) else 0 := by rfl

@[simp]
theorem incidenceVec_apply (α : ℝ) (u : V) (e : S.graph.Dart) :
    S.incidenceVec α u e = if e.fst = u then (Real.sqrt (S.arcProb α e) : ℂ) else 0 := by rfl

/-- Szegedy coin reflection matrix `C_α = 2 (∑_u a_u a_u†) - I` on the arc Hilbert space. -/
def coinMatrix (α : ℝ) : Matrix S.graph.Dart S.graph.Dart ℂ :=
  Matrix.of fun f e ↦
    (2 : ℂ) * (∑ u : V, S.incidenceVec α u f * star (S.incidenceVec α u e)) -
      if f = e then 1 else 0

theorem coinMatrix_def (α : ℝ) :
    S.coinMatrix α =
      Matrix.of fun f e ↦
        (2 : ℂ) * (∑ u : V, S.incidenceVec α u f * star (S.incidenceVec α u e)) -
          if f = e then 1 else 0 := by rfl

@[simp]
theorem coinMatrix_apply (α : ℝ) (f e : S.graph.Dart) :
    S.coinMatrix α f e =
      (2 : ℂ) * (∑ u : V, S.incidenceVec α u f * star (S.incidenceVec α u e)) -
        if f = e then 1 else 0 := by rfl

/-- Coined Szegedy quantum walk evolution matrix `U_α = S C_α` on the edge-duplicated signed
graph. -/
def szegedyWalk (α : ℝ) : Matrix S.graph.Dart S.graph.Dart ℂ :=
  S.shiftMatrix * S.coinMatrix α

theorem szegedyWalk_def (α : ℝ) : S.szegedyWalk α = S.shiftMatrix * S.coinMatrix α := by rfl

/-- Uniform outgoing superposition state `|u⟩ = |O_u|^{-1/2} ∑_{e ∈ O_u} |e⟩` associated with
vertex `u`. -/
def vertexState (u : V) : S.graph.Dart → ℂ :=
  fun e ↦ if e.fst = u then (((Real.sqrt (S.outgoingDarts u).card)⁻¹ : ℝ) : ℂ) else 0

theorem vertexState_def (u : V) :
    S.vertexState u =
      fun e ↦ if e.fst = u then (((Real.sqrt (S.outgoingDarts u).card)⁻¹ : ℝ) : ℂ) else 0 := by rfl

@[simp]
theorem vertexState_apply (u : V) (e : S.graph.Dart) :
    S.vertexState u e =
      if e.fst = u then (((Real.sqrt (S.outgoingDarts u).card)⁻¹ : ℝ) : ℂ) else 0 := by rfl

/-- Perfect State Transfer (PST) from non-isolated vertex `u` to non-isolated vertex `v` at
discrete time `t` under coin parameter `α`: `(U_α)^t |u⟩ = z |v⟩` for some unit-modulus phase
`z : ℂ` with `‖z‖ = 1`. -/
def HasPST (α : ℝ) (u v : V) (t : ℕ) : Prop :=
  0 < S.graph.degree u ∧ 0 < S.graph.degree v ∧
    ∃ z : ℂ, ‖z‖ = 1 ∧ ((S.szegedyWalk α) ^ t).mulVec (S.vertexState u) = z • S.vertexState v

theorem hasPST_def (α : ℝ) (u v : V) (t : ℕ) :
    S.HasPST α u v t =
      (0 < S.graph.degree u ∧ 0 < S.graph.degree v ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧
          ((S.szegedyWalk α) ^ t).mulVec (S.vertexState u) = z • S.vertexState v) := by rfl

@[simp]
theorem hasPST_iff {α : ℝ} {u v : V} {t : ℕ} :
    S.HasPST α u v t ↔
      0 < S.graph.degree u ∧ 0 < S.graph.degree v ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧
          ((S.szegedyWalk α) ^ t).mulVec (S.vertexState u) = z • S.vertexState v := by rfl

/-- Existence of Perfect State Transfer from `u` to `v` at some discrete arrival time `t : ℕ`. -/
def AdmitsPST (α : ℝ) (u v : V) : Prop :=
  ∃ t : ℕ, S.HasPST α u v t

theorem admitsPST_def (α : ℝ) (u v : V) :
    S.AdmitsPST α u v = ∃ t : ℕ, S.HasPST α u v t := by rfl

@[simp]
theorem admitsPST_iff {α : ℝ} {u v : V} :
    S.AdmitsPST α u v ↔ ∃ t : ℕ, S.HasPST α u v t := by rfl

/-- State-transfer fidelity `F_{u → v}(t; α) = |⟨v | (U_α)^t | u⟩|^2`. -/
def stateFidelity (α : ℝ) (u v : V) (t : ℕ) : ℝ :=
  ‖star (S.vertexState v) ⬝ᵥ ((S.szegedyWalk α) ^ t).mulVec (S.vertexState u)‖ ^ 2

theorem stateFidelity_def (α : ℝ) (u v : V) (t : ℕ) :
    S.stateFidelity α u v t =
      ‖star (S.vertexState v) ⬝ᵥ ((S.szegedyWalk α) ^ t).mulVec (S.vertexState u)‖ ^ 2 := by rfl

end Finite

end SignedSimpleGraph

end SignedSzegedyDefs

end Papers.arxiv_2609_39890
