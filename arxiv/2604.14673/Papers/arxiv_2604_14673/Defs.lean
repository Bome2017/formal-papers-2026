module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Cai, Hongying Lin, Bo Zhou,
   "Unbalanced signed bipartite graphs containing no negative $C_4$ with maximum spectral
   radius", arXiv:2604.14673, https://arxiv.org/abs/2604.14673. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ParitySigned
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Set.SymmDiff

/-!
# Signed Bipartite Graphs: Carriers, Switching, and Spectral Invariants

Foundational signed-graph carriers, edge signs, signed adjacency matrix, spectral invariants,
switching relations, cycle-balance and negative-$C_4$-freeness predicates, Zaslavsky's balance
characterization, and chordlessness of shortest negative cycles for `arXiv:2604.14673` under
standard Lean axioms.

## Main declarations

* **Signed graphs and edge signs**: `SignedSimpleGraph`, `SignedSimpleGraph.allPos`,
  `SignedSimpleGraph.neg`, `SignedSimpleGraph.edgeSign`, `SignedSimpleGraph.IsPosEdge`,
  `SignedSimpleGraph.IsNegEdge`, `SignedSimpleGraph.negEdgeFinset`,
  `SignedSimpleGraph.negEdgeCount`.
* **Signed adjacency matrix and spectral invariants**: `SignedSimpleGraph.adjMatrix`,
  `SignedSimpleGraph.isSymm_adjMatrix`, `SignedSimpleGraph.isHermitian_adjMatrix`,
  `SignedSimpleGraph.eigenvalues`, `SignedSimpleGraph.index`, `SignedSimpleGraph.spectralRadius`,
  `SignedSimpleGraph.spectralRadius_eq_max`, `SignedSimpleGraph.spectralRadius_eq_max_eigenvalues`.
* **Switching, switching isomorphism, and sign-symmetry**: `SignedSimpleGraph.switch`,
  `SignedSimpleGraph.IsSwitchingEquiv`, `SignedSimpleGraph.mapEquiv`, `SignedSimpleGraph.IsIso`,
  `SignedSimpleGraph.IsSwitchingIso`, `SignedSimpleGraph.IsSignSymmetric`.
* **Walk/cycle signs, balance, and shortest negative cycles**: `SignedSimpleGraph.IsPosCycle`,
  `SignedSimpleGraph.IsNegCycle`, `SignedSimpleGraph.IsBalanced`,
  `SignedSimpleGraph.IsUnbalanced`, `SignedSimpleGraph.isBalanced_iff_isSwitchingEquiv_allPos`,
  `SignedSimpleGraph.HasNegCycleOfLength`, `SignedSimpleGraph.IsNegC4Free`,
  `SignedSimpleGraph.isChordless_of_minimal_isNegCycle`,
  `SignedSimpleGraph.exists_shortest_negCycle_isChordless`.

## Source correspondence

Corresponds to `signedbi-8.tex`:
* Section 1 (lines 50–153): $\Gamma = (G, \sigma)$, $A(\Gamma)$, $\lambda_1(\Gamma)$,
  $\rho(\Gamma)$, $\Gamma(U)$, switching equivalence/isomorphism, $(G, +)$, $-\Gamma$,
  sign-symmetry, positive/negative cycles, and balance (`\cite[Lemma 5.3]{Z2}`).
* Section 1 (lines 389–393): chordlessness of any minimum-length negative cycle.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_14673

/-! ### 1. Core Signed Graph Carrier and Edge Signs -/

/-- A signed simple graph `Γ = (G, σ)` on vertex type `V`, consisting of an underlying simple graph
`G : SimpleGraph V` and an edge signature `σ : G.EdgeLabeling ℤˣ`. -/
@[ext] structure SignedSimpleGraph (V : Type*) where
  /-- The underlying simple graph `G` of `Γ`. -/
  graph : SimpleGraph V
  /-- The edge signature `σ` assigning a unit `1` or `-1` in `ℤˣ` to each edge of `graph`. -/
  sign : graph.EdgeLabeling ℤˣ

namespace SignedSimpleGraph

section Core
variable {V : Type*}

/-- The all-positive signed graph `(G, +)` on an underlying simple graph `G`. -/
def allPos (G : SimpleGraph V) : SignedSimpleGraph V := ⟨G, SimpleGraph.allPositiveSignature G⟩
theorem allPos_def (G : SimpleGraph V) : allPos G = ⟨G, SimpleGraph.allPositiveSignature G⟩ := rfl
@[simp, grind =] theorem graph_allPos (G : SimpleGraph V) : (allPos G).graph = G := rfl
@[simp, grind =] theorem sign_allPos (G : SimpleGraph V) :
    (allPos G).sign = SimpleGraph.allPositiveSignature G := rfl

/-- The edge-negated signed graph `-Γ`, reversing the sign of every edge of `Γ`. -/
def neg (Γ : SignedSimpleGraph V) : SignedSimpleGraph V := ⟨Γ.graph, fun e ↦ -Γ.sign e⟩
theorem neg_def (Γ : SignedSimpleGraph V) : Γ.neg = ⟨Γ.graph, fun e ↦ -Γ.sign e⟩ := rfl
@[simp, grind =] theorem graph_neg (Γ : SignedSimpleGraph V) : Γ.neg.graph = Γ.graph := rfl
@[simp, grind =] theorem neg_neg (Γ : SignedSimpleGraph V) : Γ.neg.neg = Γ := by
  cases Γ with | mk G σ => simp [neg_def]

/-- Evaluation of the signature of `Γ` on an adjacent vertex pair `u ~ v`. -/
def edgeSign (Γ : SignedSimpleGraph V) {u v : V} (h : Γ.graph.Adj u v) : ℤˣ := Γ.sign.get u v h
theorem edgeSign_def (Γ : SignedSimpleGraph V) {u v : V} (h : Γ.graph.Adj u v) :
    Γ.edgeSign h = Γ.sign.get u v h := rfl
@[grind =] theorem edgeSign_symm (Γ : SignedSimpleGraph V) {u v : V} (h : Γ.graph.Adj u v) :
    Γ.edgeSign h.symm = Γ.edgeSign h := Γ.sign.get_comm u v h.symm
theorem edgeSign_eq_one_or_neg_one (Γ : SignedSimpleGraph V) {u v : V} (h : Γ.graph.Adj u v) :
    Γ.edgeSign h = 1 ∨ Γ.edgeSign h = -1 := Int.units_eq_one_or (Γ.edgeSign h)
@[grind =] theorem edgeSign_mul_self (Γ : SignedSimpleGraph V) {u v : V}
    (h : Γ.graph.Adj u v) : Γ.edgeSign h * Γ.edgeSign h = 1 := by
  rcases Γ.edgeSign_eq_one_or_neg_one h with h1 | h1 <;> simp [h1]

/-- Extensionality for `SignedSimpleGraph` when the underlying graphs are equal. -/
theorem ext_edgeSign {Γ₁ Γ₂ : SignedSimpleGraph V} (hG : Γ₁.graph = Γ₂.graph)
    (hS : ∀ (u v : V) (h : Γ₁.graph.Adj u v), Γ₁.edgeSign h = Γ₂.edgeSign (hG ▸ h)) : Γ₁ = Γ₂ := by
  cases Γ₁ with | mk G₁ σ₁ => cases Γ₂ with | mk G₂ σ₂ =>
  dsimp only at hG; subst hG; congr 1
  exact SimpleGraph.EdgeLabeling.ext_get fun u v h ↦ hS u v h

@[simp, grind =] theorem edgeSign_allPos (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    (allPos G).edgeSign h = 1 := rfl
@[simp, grind =] theorem edgeSign_neg (Γ : SignedSimpleGraph V) {u v : V} (h : Γ.graph.Adj u v) :
    Γ.neg.edgeSign h = -Γ.edgeSign h := rfl

/-- Predicate that `u` and `v` are joined by a positive edge in `Γ`. -/
def IsPosEdge (Γ : SignedSimpleGraph V) (u v : V) : Prop :=
  ∃ h : Γ.graph.Adj u v, Γ.edgeSign h = 1
theorem isPosEdge_def (Γ : SignedSimpleGraph V) (u v : V) :
    Γ.IsPosEdge u v ↔ ∃ h : Γ.graph.Adj u v, Γ.edgeSign h = 1 := Iff.rfl

/-- Predicate that `u` and `v` are joined by a negative edge in `Γ`. -/
def IsNegEdge (Γ : SignedSimpleGraph V) (u v : V) : Prop :=
  ∃ h : Γ.graph.Adj u v, Γ.edgeSign h = -1
theorem isNegEdge_def (Γ : SignedSimpleGraph V) (u v : V) :
    Γ.IsNegEdge u v ↔ ∃ h : Γ.graph.Adj u v, Γ.edgeSign h = -1 := Iff.rfl

theorem IsPosEdge.adj {Γ : SignedSimpleGraph V} {u v : V} (h : Γ.IsPosEdge u v) :
    Γ.graph.Adj u v := h.1
theorem IsNegEdge.adj {Γ : SignedSimpleGraph V} {u v : V} (h : Γ.IsNegEdge u v) :
    Γ.graph.Adj u v := h.1
theorem IsPosEdge.edgeSign_eq {Γ : SignedSimpleGraph V} {u v : V} (hp : Γ.IsPosEdge u v)
    (h : Γ.graph.Adj u v) : Γ.edgeSign h = 1 := hp.2
theorem IsNegEdge.edgeSign_eq {Γ : SignedSimpleGraph V} {u v : V} (hn : Γ.IsNegEdge u v)
    (h : Γ.graph.Adj u v) : Γ.edgeSign h = -1 := hn.2

theorem IsPosEdge.symm {Γ : SignedSimpleGraph V} {u v : V} (h : Γ.IsPosEdge u v) :
    Γ.IsPosEdge v u := ⟨h.1.symm, (Γ.edgeSign_symm h.1).trans h.2⟩
theorem isPosEdge_comm (Γ : SignedSimpleGraph V) (u v : V) :
    Γ.IsPosEdge u v ↔ Γ.IsPosEdge v u := ⟨IsPosEdge.symm, IsPosEdge.symm⟩
theorem IsNegEdge.symm {Γ : SignedSimpleGraph V} {u v : V} (h : Γ.IsNegEdge u v) :
    Γ.IsNegEdge v u := ⟨h.1.symm, (Γ.edgeSign_symm h.1).trans h.2⟩
theorem isNegEdge_comm (Γ : SignedSimpleGraph V) (u v : V) :
    Γ.IsNegEdge u v ↔ Γ.IsNegEdge v u := ⟨IsNegEdge.symm, IsNegEdge.symm⟩

@[simp] theorem not_isPosEdge_self (Γ : SignedSimpleGraph V) (u : V) : ¬ Γ.IsPosEdge u u :=
  fun ⟨h, _⟩ ↦ Γ.graph.loopless.irrefl u h
@[simp] theorem not_isNegEdge_self (Γ : SignedSimpleGraph V) (u : V) : ¬ Γ.IsNegEdge u u :=
  fun ⟨h, _⟩ ↦ Γ.graph.loopless.irrefl u h

theorem not_isPosEdge_and_isNegEdge (Γ : SignedSimpleGraph V) (u v : V) :
    ¬ (Γ.IsPosEdge u v ∧ Γ.IsNegEdge u v) := by
  rintro ⟨⟨_, hp⟩, ⟨_, hn⟩⟩; rw [hp] at hn; exact absurd hn (by decide)

theorem adj_iff_isPosEdge_or_isNegEdge (Γ : SignedSimpleGraph V) (u v : V) :
    Γ.graph.Adj u v ↔ Γ.IsPosEdge u v ∨ Γ.IsNegEdge u v :=
  ⟨fun h ↦ (Γ.edgeSign_eq_one_or_neg_one h).imp (fun h1 ↦ ⟨h, h1⟩) (fun h1 ↦ ⟨h, h1⟩),
    fun h ↦ h.elim IsPosEdge.adj IsNegEdge.adj⟩

theorem isPosEdge_iff_adj_and_not_isNegEdge (Γ : SignedSimpleGraph V) (u v : V) :
    Γ.IsPosEdge u v ↔ Γ.graph.Adj u v ∧ ¬ Γ.IsNegEdge u v :=
  ⟨fun hp ↦ ⟨hp.adj, fun hn ↦ Γ.not_isPosEdge_and_isNegEdge u v ⟨hp, hn⟩⟩,
    fun ⟨h, hn⟩ ↦ ((Γ.adj_iff_isPosEdge_or_isNegEdge u v).mp h).resolve_right hn⟩

theorem isNegEdge_iff_adj_and_not_isPosEdge (Γ : SignedSimpleGraph V) (u v : V) :
    Γ.IsNegEdge u v ↔ Γ.graph.Adj u v ∧ ¬ Γ.IsPosEdge u v :=
  ⟨fun hn ↦ ⟨hn.adj, fun hp ↦ Γ.not_isPosEdge_and_isNegEdge u v ⟨hp, hn⟩⟩,
    fun ⟨h, hp⟩ ↦ ((Γ.adj_iff_isPosEdge_or_isNegEdge u v).mp h).resolve_left hp⟩

/-- Extensionality for `SignedSimpleGraph` via underlying adjacency and negative edges. -/
theorem ext_adj_isNegEdge {Γ₁ Γ₂ : SignedSimpleGraph V}
    (hAdj : ∀ u v, Γ₁.graph.Adj u v ↔ Γ₂.graph.Adj u v)
    (hNeg : ∀ u v, Γ₁.IsNegEdge u v ↔ Γ₂.IsNegEdge u v) : Γ₁ = Γ₂ := by
  have hG : Γ₁.graph = Γ₂.graph := SimpleGraph.ext (funext₂ fun u v ↦ propext (hAdj u v))
  refine ext_edgeSign hG fun u v h₁ ↦ ?_
  have h₂ : Γ₂.graph.Adj u v := hG ▸ h₁
  rcases Γ₁.edgeSign_eq_one_or_neg_one h₁ with hs₁ | hs₁
  · have hn₂ : ¬ Γ₂.IsNegEdge u v :=
      mt (hNeg u v).mpr fun ⟨_, hn⟩ ↦ by rw [hs₁] at hn; exact absurd hn (by decide)
    rcases Γ₂.edgeSign_eq_one_or_neg_one h₂ with hs₂ | hs₂
    · rw [hs₁, hs₂]
    · exact absurd ⟨h₂, hs₂⟩ hn₂
  · rw [hs₁, ((hNeg u v).mp ⟨h₁, hs₁⟩).edgeSign_eq h₂]

@[simp, grind =] theorem isPosEdge_allPos_iff (G : SimpleGraph V) (u v : V) :
    (allPos G).IsPosEdge u v ↔ G.Adj u v := ⟨fun h ↦ h.1, fun h ↦ ⟨h, rfl⟩⟩
@[simp] theorem not_isNegEdge_allPos (G : SimpleGraph V) (u v : V) :
    ¬ (allPos G).IsNegEdge u v := by
  rintro ⟨_, hn⟩; change (1 : ℤˣ) = -1 at hn; exact absurd hn (by decide)
@[simp, grind =] theorem isPosEdge_neg_iff (Γ : SignedSimpleGraph V) (u v : V) :
    Γ.neg.IsPosEdge u v ↔ Γ.IsNegEdge u v := by
  simp only [isPosEdge_def, isNegEdge_def, graph_neg, edgeSign_neg, neg_eq_iff_eq_neg]
@[simp, grind =] theorem isNegEdge_neg_iff (Γ : SignedSimpleGraph V) (u v : V) :
    Γ.neg.IsNegEdge u v ↔ Γ.IsPosEdge u v := by
  simp only [isPosEdge_def, isNegEdge_def, graph_neg, edgeSign_neg, neg_inj]

/-- The finite set of negative edges of a finite signed graph `Γ`. -/
def negEdgeFinset [Fintype V] (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] :
    Finset (Sym2 V) := SimpleGraph.negEdgeFinset Γ.sign
theorem negEdgeFinset_def [Fintype V] (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] :
    Γ.negEdgeFinset = SimpleGraph.negEdgeFinset Γ.sign := rfl

/-- The number of negative edges in a finite signed graph `Γ`. -/
def negEdgeCount [Fintype V] (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] : ℕ :=
  SimpleGraph.negEdgeCount Γ.sign
theorem negEdgeCount_def [Fintype V] (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] :
    Γ.negEdgeCount = SimpleGraph.negEdgeCount Γ.sign := rfl
theorem negEdgeCount_eq_card_negEdgeFinset [Fintype V] (Γ : SignedSimpleGraph V)
    [DecidableRel Γ.graph.Adj] : Γ.negEdgeCount = Γ.negEdgeFinset.card := rfl

@[simp, grind =] theorem sym2_mem_negEdgeFinset_iff [Fintype V] (Γ : SignedSimpleGraph V)
    [DecidableRel Γ.graph.Adj] {u v : V} :
    s(u, v) ∈ Γ.negEdgeFinset ↔ Γ.IsNegEdge u v := SimpleGraph.sym2_mem_negEdgeFinset_iff
@[simp] theorem negEdgeFinset_allPos [Fintype V] (G : SimpleGraph V)
    [d : DecidableRel (allPos G).graph.Adj] : @negEdgeFinset V _ (allPos G) d = ∅ := by
  ext e; induction e using Sym2.inductionOn with | _ u v => simp
@[simp] theorem negEdgeCount_allPos [Fintype V] (G : SimpleGraph V)
    [d : DecidableRel (allPos G).graph.Adj] : @negEdgeCount V _ (allPos G) d = 0 := by
  rw [negEdgeCount_eq_card_negEdgeFinset, negEdgeFinset_allPos, Finset.card_empty]

end Core

/-! ### 2. Signed Adjacency Matrix and Spectral Invariants -/

section Spectrum
variable {V : Type*}

/-- The real signed adjacency matrix $A(\Gamma)$ of a signed graph `Γ`. -/
noncomputable def adjMatrix (Γ : SignedSimpleGraph V) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ by
    classical exact if h : Γ.graph.Adj u v then ((Γ.edgeSign h : ℤ) : ℝ) else 0

theorem adjMatrix_def (Γ : SignedSimpleGraph V) :
    Γ.adjMatrix = Matrix.of fun u v ↦ by
      classical exact if h : Γ.graph.Adj u v then ((Γ.edgeSign h : ℤ) : ℝ) else 0 := rfl

theorem adjMatrix_apply (Γ : SignedSimpleGraph V) (u v : V) [Decidable (Γ.graph.Adj u v)] :
    Γ.adjMatrix u v = if h : Γ.graph.Adj u v then ((Γ.edgeSign h : ℤ) : ℝ) else 0 := by
  rw [adjMatrix_def, Matrix.of_apply]; split_ifs <;> rfl

@[simp, grind =] theorem adjMatrix_apply_of_adj (Γ : SignedSimpleGraph V) {u v : V}
    (h : Γ.graph.Adj u v) : Γ.adjMatrix u v = ((Γ.edgeSign h : ℤ) : ℝ) := by
  classical rw [adjMatrix_apply]; split_ifs; · rfl

@[simp, grind =] theorem adjMatrix_apply_of_not_adj (Γ : SignedSimpleGraph V) {u v : V}
    (h : ¬ Γ.graph.Adj u v) : Γ.adjMatrix u v = 0 := by
  classical rw [adjMatrix_apply]; split_ifs; · rfl

@[grind =] theorem adjMatrix_apply_self (Γ : SignedSimpleGraph V) (u : V) :
    Γ.adjMatrix u u = 0 := Γ.adjMatrix_apply_of_not_adj (Γ.graph.loopless.irrefl u)

theorem adjMatrix_apply_of_isPosEdge {Γ : SignedSimpleGraph V} {u v : V} (h : Γ.IsPosEdge u v) :
    Γ.adjMatrix u v = 1 := by rw [Γ.adjMatrix_apply_of_adj h.adj, h.edgeSign_eq h.adj]; norm_num
theorem adjMatrix_apply_of_isNegEdge {Γ : SignedSimpleGraph V} {u v : V} (h : Γ.IsNegEdge u v) :
    Γ.adjMatrix u v = -1 := by rw [Γ.adjMatrix_apply_of_adj h.adj, h.edgeSign_eq h.adj]; norm_num

@[simp, grind =] theorem adjMatrix_allPos (G : SimpleGraph V) [DecidableRel G.Adj] :
    (allPos G).adjMatrix = G.adjMatrix ℝ := by
  ext u v; by_cases h : G.Adj u v
  · rw [adjMatrix_apply_of_adj (allPos G) h, edgeSign_allPos, SimpleGraph.adjMatrix_apply,
      ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]; norm_num
  · rw [adjMatrix_apply_of_not_adj (allPos G) h, SimpleGraph.adjMatrix_apply,
      ite_eq_right_iff.mpr fun ha ↦ (h ha).elim]

@[simp, grind =] theorem adjMatrix_neg (Γ : SignedSimpleGraph V) :
    Γ.neg.adjMatrix = -Γ.adjMatrix := by
  ext u v; by_cases h : Γ.graph.Adj u v
  · rw [Matrix.neg_apply, adjMatrix_apply_of_adj Γ.neg h, adjMatrix_apply_of_adj Γ h, edgeSign_neg]
    simp
  · rw [Matrix.neg_apply, adjMatrix_apply_of_not_adj Γ.neg h, adjMatrix_apply_of_not_adj Γ h,
      neg_zero]

/-- The signed adjacency matrix `Γ.adjMatrix` is symmetric. -/
theorem isSymm_adjMatrix (Γ : SignedSimpleGraph V) : Γ.adjMatrix.IsSymm := by
  ext u v; rw [Matrix.transpose_apply]; by_cases h : Γ.graph.Adj u v
  · rw [Γ.adjMatrix_apply_of_adj h.symm, Γ.adjMatrix_apply_of_adj h, edgeSign_symm]
  · rw [Γ.adjMatrix_apply_of_not_adj fun hvu ↦ h hvu.symm, Γ.adjMatrix_apply_of_not_adj h]

/-- The signed adjacency matrix `Γ.adjMatrix` is Hermitian. -/
theorem isHermitian_adjMatrix (Γ : SignedSimpleGraph V) : Γ.adjMatrix.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr Γ.isSymm_adjMatrix

/-- The real eigenvalues $\lambda_1(\Gamma) \ge \dots \ge \lambda_n(\Gamma)$ of a finite signed
graph `Γ`, indexed in antitone order by `Fin (Fintype.card V)`. -/
noncomputable def eigenvalues [Fintype V] [DecidableEq V] (Γ : SignedSimpleGraph V) :
    Fin (Fintype.card V) → ℝ := Γ.isHermitian_adjMatrix.eigenvalues₀
theorem eigenvalues_def [Fintype V] [DecidableEq V] (Γ : SignedSimpleGraph V) :
    Γ.eigenvalues = Γ.isHermitian_adjMatrix.eigenvalues₀ := rfl
theorem eigenvalues_antitone [Fintype V] [DecidableEq V] (Γ : SignedSimpleGraph V) :
    Antitone Γ.eigenvalues := Γ.isHermitian_adjMatrix.eigenvalues₀_antitone

/-- The index $\lambda_1(\Gamma)$ (largest eigenvalue of $A(\Gamma)$) of a finite signed graph. -/
noncomputable def index [Fintype V] (Γ : SignedSimpleGraph V) : ℝ :=
  Γ.isSymm_adjMatrix.maxEigenvalue
theorem index_def [Fintype V] (Γ : SignedSimpleGraph V) :
    Γ.index = Γ.isSymm_adjMatrix.maxEigenvalue := rfl
theorem index_eq_eigenvalues_zero [Fintype V] [DecidableEq V] [Nonempty V]
    (Γ : SignedSimpleGraph V) : Γ.index = Γ.eigenvalues ⟨0, Fintype.card_pos⟩ :=
  Γ.isSymm_adjMatrix.maxEigenvalue_eq_eigenvalues₀_zero

private lemma maxEigenvalue_congr_matrix [Fintype V] {A B : Matrix V V ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hAB : A = B) : hA.maxEigenvalue = hB.maxEigenvalue := by
  subst hAB; rfl

theorem index_allPos [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (allPos G).index = G.adjSpectralRadius := by
  rw [G.adjSpectralRadius_eq_maxEigenvalue, index_def]
  exact maxEigenvalue_congr_matrix _ _ (adjMatrix_allPos G)

private lemma isHermitian_eigenvalues_congr_decEq [Fintype V] {A : Matrix V V ℝ}
    (hH : A.IsHermitian) (d₁ d₂ : DecidableEq V) :
    @Matrix.IsHermitian.eigenvalues _ _ _ _ A d₁ hH =
      @Matrix.IsHermitian.eigenvalues _ _ _ _ A d₂ hH := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _; subst hd; rfl

theorem minEigenvalue_adjMatrix_eq_eigenvalues_last [Fintype V] [DecidableEq V] [Nonempty V]
    (Γ : SignedSimpleGraph V) :
    Γ.isSymm_adjMatrix.minEigenvalue =
      Γ.eigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let hH := Γ.isHermitian_adjMatrix
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  rw [Matrix.IsSymm.minEigenvalue_def,
    isHermitian_eigenvalues_congr_decEq hH (Classical.decEq V) ‹DecidableEq V›]
  refine IsLeast.csInf_eq ⟨⟨e last, by simp [Matrix.IsHermitian.eigenvalues, eigenvalues_def, e,
    last]⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  have hj := (e.symm j).isLt
  exact hH.eigenvalues₀_antitone (by change (e.symm j).val ≤ Fintype.card V - 1; omega)

/-- The spectral radius $\rho(\Gamma)$ of a finite signed graph `Γ`. -/
noncomputable def spectralRadius [Fintype V] (Γ : SignedSimpleGraph V) : ℝ :=
  Γ.adjMatrix.realSpectralRadius
theorem spectralRadius_def [Fintype V] (Γ : SignedSimpleGraph V) :
    Γ.spectralRadius = Γ.adjMatrix.realSpectralRadius := rfl
theorem spectralRadius_nonneg [Fintype V] (Γ : SignedSimpleGraph V) : 0 ≤ Γ.spectralRadius :=
  Γ.adjMatrix.realSpectralRadius_nonneg
@[simp, grind =] theorem spectralRadius_isEmpty [Fintype V] [IsEmpty V] (Γ : SignedSimpleGraph V) :
    Γ.spectralRadius = 0 := Γ.adjMatrix.realSpectralRadius_isEmpty

theorem spectralRadius_eq_max [Fintype V] [Nonempty V] (Γ : SignedSimpleGraph V) :
    Γ.spectralRadius = max Γ.index (-Γ.isSymm_adjMatrix.minEigenvalue) :=
  Γ.isSymm_adjMatrix.realSpectralRadius_eq_max_maxEigenvalue_neg_minEigenvalue

theorem spectralRadius_eq_max_eigenvalues [Fintype V] [DecidableEq V] [Nonempty V]
    (Γ : SignedSimpleGraph V) :
    Γ.spectralRadius =
      max (Γ.eigenvalues ⟨0, Fintype.card_pos⟩)
        (-Γ.eigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  rw [spectralRadius_eq_max, index_eq_eigenvalues_zero, minEigenvalue_adjMatrix_eq_eigenvalues_last]

@[simp, grind =] theorem spectralRadius_allPos [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (allPos G).spectralRadius = G.adjSpectralRadius := by
  rw [spectralRadius_def, adjMatrix_allPos, SimpleGraph.adjSpectralRadius_def]

end Spectrum

/-! ### 3. Vertex-Set Switching, Switching Equivalence, Isomorphism, and Sign-Symmetry -/

section Switching
variable {V V₁ V₂ V₃ : Type*}

/-- Vertex-set switching $\Gamma(U)$ of `Γ` at `U : Set V`, reversing signs of edges crossing `U`.
-/
noncomputable def switch (Γ : SignedSimpleGraph V) (U : Set V) : SignedSimpleGraph V where
  graph := Γ.graph
  sign := fun e ↦ by classical exact if e.1.Crosses U then -Γ.sign e else Γ.sign e

theorem switch_def (Γ : SignedSimpleGraph V) (U : Set V) :
    Γ.switch U = ⟨Γ.graph, fun e ↦ by
      classical exact if e.1.Crosses U then -Γ.sign e else Γ.sign e⟩ := rfl
@[simp, grind =] theorem graph_switch (Γ : SignedSimpleGraph V) (U : Set V) :
    (Γ.switch U).graph = Γ.graph := rfl

theorem edgeSign_switch (Γ : SignedSimpleGraph V) (U : Set V) {u v : V} (h : Γ.graph.Adj u v)
    [Decidable ((u ∈ U ∧ v ∉ U) ∨ (v ∈ U ∧ u ∉ U))] :
    (Γ.switch U).edgeSign h =
      if (u ∈ U ∧ v ∉ U) ∨ (v ∈ U ∧ u ∉ U) then -Γ.edgeSign h else Γ.edgeSign h := by
  classical
  change (if s(u, v).Crosses U then -Γ.sign ⟨s(u, v), h⟩ else Γ.sign ⟨s(u, v), h⟩) = _
  simp only [Sym2.crosses_mk_iff, SimpleGraph.EdgeLabeling.get_eq, edgeSign_def]

theorem adjMatrix_switch_apply (Γ : SignedSimpleGraph V) (U : Set V) (u v : V)
    [Decidable (u ∈ U)] [Decidable (v ∈ U)] :
    (Γ.switch U).adjMatrix u v =
      (if u ∈ U then -1 else 1) * Γ.adjMatrix u v * (if v ∈ U then -1 else 1) := by
  classical
  by_cases h : Γ.graph.Adj u v
  · rw [adjMatrix_apply_of_adj (Γ.switch U) h, adjMatrix_apply_of_adj Γ h, edgeSign_switch]
    by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> simp [hu, hv, mul_comm]
  · rw [adjMatrix_apply_of_not_adj (Γ.switch U) h, adjMatrix_apply_of_not_adj Γ h]; ring

theorem sign_switch_coe_finset (Γ : SignedSimpleGraph V) (S : Finset V) :
    (Γ.switch (S : Set V)).sign = SimpleGraph.switchSet Γ.sign S := rfl

theorem switch_eq_mk_switchSet [Fintype V] (Γ : SignedSimpleGraph V) (U : Set V)
    [DecidablePred (· ∈ U)] :
    Γ.switch U = ⟨Γ.graph, SimpleGraph.switchSet Γ.sign U.toFinset⟩ := by
  classical
  refine SignedSimpleGraph.ext rfl (heq_of_eq (SimpleGraph.EdgeLabeling.ext_get fun u v h ↦ ?_))
  have hG : Γ.graph.Adj u v := h
  change (Γ.switch U).edgeSign hG = (SimpleGraph.switchSet Γ.sign U.toFinset).get u v hG
  rw [edgeSign_switch Γ U hG, SimpleGraph.switchSet_get]; simp [Set.mem_toFinset, edgeSign_def]

@[simp, grind =] theorem switch_empty (Γ : SignedSimpleGraph V) : Γ.switch ∅ = Γ := by
  classical
  refine SignedSimpleGraph.ext rfl (heq_of_eq (SimpleGraph.EdgeLabeling.ext_get fun u v h ↦ ?_))
  have hG : Γ.graph.Adj u v := h
  change (Γ.switch ∅).edgeSign hG = Γ.edgeSign hG; rw [edgeSign_switch Γ ∅ hG]; simp

@[simp, grind =] theorem switch_univ (Γ : SignedSimpleGraph V) : Γ.switch Set.univ = Γ := by
  classical
  refine SignedSimpleGraph.ext rfl (heq_of_eq (SimpleGraph.EdgeLabeling.ext_get fun u v h ↦ ?_))
  have hG : Γ.graph.Adj u v := h
  change (Γ.switch Set.univ).edgeSign hG = Γ.edgeSign hG; rw [edgeSign_switch Γ Set.univ hG]; simp

@[simp, grind =] theorem switch_compl (Γ : SignedSimpleGraph V) (U : Set V) :
    Γ.switch Uᶜ = Γ.switch U := by
  classical
  refine SignedSimpleGraph.ext rfl (heq_of_eq (SimpleGraph.EdgeLabeling.ext_get fun u v h ↦ ?_))
  have hG : Γ.graph.Adj u v := h
  change (Γ.switch Uᶜ).edgeSign hG = (Γ.switch U).edgeSign hG
  rw [edgeSign_switch Γ Uᶜ hG, edgeSign_switch Γ U hG]
  by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> simp [hu, hv]

theorem switch_switch (Γ : SignedSimpleGraph V) (U W : Set V) :
    (Γ.switch U).switch W = Γ.switch (symmDiff U W) := by
  classical
  refine SignedSimpleGraph.ext rfl (heq_of_eq (SimpleGraph.EdgeLabeling.ext_get fun u v h ↦ ?_))
  have hG : Γ.graph.Adj u v := h; have hU : (Γ.switch U).graph.Adj u v := h
  change ((Γ.switch U).switch W).edgeSign hU = (Γ.switch (symmDiff U W)).edgeSign hG
  rw [edgeSign_switch (Γ.switch U) W hU, edgeSign_switch Γ U hG,
    edgeSign_switch Γ (symmDiff U W) hG]
  by_cases huU : u ∈ U <;> by_cases hvU : v ∈ U <;>
    by_cases huW : u ∈ W <;> by_cases hvW : v ∈ W <;>
    simp [Set.mem_symmDiff, huU, hvU, huW, hvW]

@[simp, grind =] theorem switch_self (Γ : SignedSimpleGraph V) (U : Set V) :
    (Γ.switch U).switch U = Γ := by
  rw [switch_switch, symmDiff_self, Set.bot_eq_empty, switch_empty]

private lemma walk_sign_switch_aux (Γ : SignedSimpleGraph V) (U : Set V) [DecidablePred (· ∈ U)] :
    ∀ {u v : V} (w : Γ.graph.Walk u v),
      w.sign (Γ.switch U).sign =
        (if u ∈ U then (-1 : ℤˣ) else 1) * (if v ∈ U then (-1 : ℤˣ) else 1) * w.sign Γ.sign
  | x, _, .nil => by change (1 : ℤˣ) = _; by_cases hx : x ∈ U <;> simp [hx]
  | a, c, .cons (v := b) hab q => by
    have ih := walk_sign_switch_aux Γ U q
    change (Γ.switch U).edgeSign hab * q.sign (Γ.switch U).sign =
      (if a ∈ U then (-1 : ℤˣ) else 1) * (if c ∈ U then (-1 : ℤˣ) else 1) *
        (Γ.edgeSign hab * q.sign Γ.sign)
    rw [ih, edgeSign_switch Γ U hab]
    have h1 : (if (a ∈ U ∧ b ∉ U) ∨ (b ∈ U ∧ a ∉ U) then -Γ.edgeSign hab else Γ.edgeSign hab) =
        (if a ∈ U then (-1 : ℤˣ) else 1) * (if b ∈ U then (-1 : ℤˣ) else 1) * Γ.edgeSign hab := by
      by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp [ha, hb]
    have h2 : (if b ∈ U then (-1 : ℤˣ) else 1) * (if b ∈ U then (-1 : ℤˣ) else 1) = 1 := by
      by_cases hb : b ∈ U <;> simp [hb]
    rw [h1]
    calc
      ((if a ∈ U then (-1 : ℤˣ) else 1) * (if b ∈ U then (-1 : ℤˣ) else 1) * Γ.edgeSign hab) *
          (((if b ∈ U then (-1 : ℤˣ) else 1) * (if c ∈ U then (-1 : ℤˣ) else 1)) * q.sign Γ.sign)
        = (if a ∈ U then (-1 : ℤˣ) else 1) *
            ((if b ∈ U then (-1 : ℤˣ) else 1) * (if b ∈ U then (-1 : ℤˣ) else 1)) *
            (if c ∈ U then (-1 : ℤˣ) else 1) * (Γ.edgeSign hab * q.sign Γ.sign) := by ac_rfl
      _ = (if a ∈ U then (-1 : ℤˣ) else 1) * (if c ∈ U then (-1 : ℤˣ) else 1) *
            (Γ.edgeSign hab * q.sign Γ.sign) := by rw [h2, mul_one]

theorem walk_sign_switch (Γ : SignedSimpleGraph V) (U : Set V) {u v : V}
    (w : Γ.graph.Walk u v) [Decidable (u ∈ U)] [Decidable (v ∈ U)] :
    w.sign (Γ.switch U).sign =
      (if u ∈ U then (-1 : ℤˣ) else 1) * (if v ∈ U then (-1 : ℤˣ) else 1) * w.sign Γ.sign := by
  classical convert walk_sign_switch_aux Γ U w

@[simp, grind =] theorem closedWalk_sign_switch (Γ : SignedSimpleGraph V) (U : Set V) {u : V}
    (w : Γ.graph.Walk u u) : w.sign (Γ.switch U).sign = w.sign Γ.sign := by
  classical rw [walk_sign_switch_aux Γ U w]; by_cases hu : u ∈ U <;> simp [hu]

/-- Two signed graphs `Γ₁` and `Γ₂` on `V` are switching equivalent if `Γ₂ = Γ₁.switch U` for some
`U : Set V`. -/
def IsSwitchingEquiv (Γ₁ Γ₂ : SignedSimpleGraph V) : Prop := ∃ U : Set V, Γ₁.switch U = Γ₂
theorem isSwitchingEquiv_def (Γ₁ Γ₂ : SignedSimpleGraph V) :
    Γ₁.IsSwitchingEquiv Γ₂ ↔ ∃ U : Set V, Γ₁.switch U = Γ₂ := Iff.rfl
theorem IsSwitchingEquiv.graph_eq {Γ₁ Γ₂ : SignedSimpleGraph V} (h : Γ₁.IsSwitchingEquiv Γ₂) :
    Γ₁.graph = Γ₂.graph := by obtain ⟨U, rfl⟩ := h; rfl

@[refl] theorem IsSwitchingEquiv.refl (Γ : SignedSimpleGraph V) : Γ.IsSwitchingEquiv Γ :=
  ⟨∅, Γ.switch_empty⟩
@[symm] theorem IsSwitchingEquiv.symm {Γ₁ Γ₂ : SignedSimpleGraph V} (h : Γ₁.IsSwitchingEquiv Γ₂) :
    Γ₂.IsSwitchingEquiv Γ₁ := by obtain ⟨U, rfl⟩ := h; exact ⟨U, Γ₁.switch_self U⟩
@[trans] theorem IsSwitchingEquiv.trans {Γ₁ Γ₂ Γ₃ : SignedSimpleGraph V}
    (h₁₂ : Γ₁.IsSwitchingEquiv Γ₂) (h₂₃ : Γ₂.IsSwitchingEquiv Γ₃) : Γ₁.IsSwitchingEquiv Γ₃ := by
  obtain ⟨U, rfl⟩ := h₁₂; obtain ⟨W, rfl⟩ := h₂₃; exact ⟨symmDiff U W, (Γ₁.switch_switch U W).symm⟩
theorem isSwitchingEquiv_switch (Γ : SignedSimpleGraph V) (U : Set V) :
    Γ.IsSwitchingEquiv (Γ.switch U) := ⟨U, rfl⟩

theorem isSwitchingEquiv_mk_iff [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {σ₁ σ₂ : G.EdgeLabeling ℤˣ} :
    (⟨G, σ₁⟩ : SignedSimpleGraph V).IsSwitchingEquiv ⟨G, σ₂⟩ ↔
      SimpleGraph.IsSwitchingEquiv σ₁ σ₂ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [SimpleGraph.isSwitchingEquiv_iff_exists_switchSet]
  refine ⟨fun ⟨U, hU⟩ ↦ ?_, fun ⟨S, hS⟩ ↦ ⟨(S : Set V), hS ▸ rfl⟩⟩
  rw [switch_eq_mk_switchSet] at hU
  exact ⟨U.toFinset, eq_of_heq (SignedSimpleGraph.mk.inj hU).2⟩

/-- Pushforward of a signed graph `Γ` along a vertex equivalence `e : V₁ ≃ V₂`. -/
def mapEquiv (Γ : SignedSimpleGraph V₁) (e : V₁ ≃ V₂) : SignedSimpleGraph V₂ where
  graph := Γ.graph.comap e.symm
  sign := SimpleGraph.EdgeLabeling.mk (fun _ _ h ↦ Γ.edgeSign h) (fun _ _ h ↦ Γ.edgeSign_symm h)

theorem mapEquiv_def (Γ : SignedSimpleGraph V₁) (e : V₁ ≃ V₂) :
    Γ.mapEquiv e = ⟨Γ.graph.comap e.symm,
      SimpleGraph.EdgeLabeling.mk (fun _ _ h ↦ Γ.edgeSign h) (fun _ _ h ↦ Γ.edgeSign_symm h)⟩ := rfl

@[simp, grind =] theorem graph_mapEquiv (Γ : SignedSimpleGraph V₁) (e : V₁ ≃ V₂) :
    (Γ.mapEquiv e).graph = Γ.graph.comap e.symm := rfl
@[grind =] theorem adj_mapEquiv_iff (Γ : SignedSimpleGraph V₁) (e : V₁ ≃ V₂) (u v : V₂) :
    (Γ.mapEquiv e).graph.Adj u v ↔ Γ.graph.Adj (e.symm u) (e.symm v) := Iff.rfl
@[simp, grind =] theorem edgeSign_mapEquiv (Γ : SignedSimpleGraph V₁) (e : V₁ ≃ V₂) {u v : V₂}
    (h : (Γ.mapEquiv e).graph.Adj u v) : (Γ.mapEquiv e).edgeSign h = Γ.edgeSign h := rfl
@[simp, grind =] theorem isPosEdge_mapEquiv_iff (Γ : SignedSimpleGraph V₁) (e : V₁ ≃ V₂)
    (u v : V₂) : (Γ.mapEquiv e).IsPosEdge u v ↔ Γ.IsPosEdge (e.symm u) (e.symm v) := Iff.rfl
@[simp, grind =] theorem isNegEdge_mapEquiv_iff (Γ : SignedSimpleGraph V₁) (e : V₁ ≃ V₂)
    (u v : V₂) : (Γ.mapEquiv e).IsNegEdge u v ↔ Γ.IsNegEdge (e.symm u) (e.symm v) := Iff.rfl
@[simp, grind =] theorem mapEquiv_refl (Γ : SignedSimpleGraph V) :
    Γ.mapEquiv (Equiv.refl V) = Γ := ext_edgeSign rfl fun _ _ _ ↦ rfl
theorem mapEquiv_trans (Γ : SignedSimpleGraph V₁) (e₁ : V₁ ≃ V₂) (e₂ : V₂ ≃ V₃) :
    (Γ.mapEquiv e₁).mapEquiv e₂ = Γ.mapEquiv (e₁.trans e₂) := ext_edgeSign rfl fun _ _ _ ↦ rfl
@[simp, grind =] theorem mapEquiv_symm_apply (Γ : SignedSimpleGraph V₁) (e : V₁ ≃ V₂) :
    (Γ.mapEquiv e).mapEquiv e.symm = Γ := by
  rw [mapEquiv_trans, Equiv.self_trans_symm, mapEquiv_refl]

theorem switch_mapEquiv (Γ : SignedSimpleGraph V₁) (e : V₁ ≃ V₂) (U : Set V₂) :
    (Γ.mapEquiv e).switch U = (Γ.switch (e ⁻¹' U)).mapEquiv e := by
  classical
  refine SignedSimpleGraph.ext rfl (heq_of_eq (SimpleGraph.EdgeLabeling.ext_get fun u v h ↦ ?_))
  have hm : (Γ.mapEquiv e).graph.Adj u v := h
  have hG : Γ.graph.Adj (e.symm u) (e.symm v) := h
  have hsm : ((Γ.switch (e ⁻¹' U)).mapEquiv e).graph.Adj u v := h
  change ((Γ.mapEquiv e).switch U).edgeSign hm = ((Γ.switch (e ⁻¹' U)).mapEquiv e).edgeSign hsm
  rw [edgeSign_switch (Γ.mapEquiv e) U hm, edgeSign_mapEquiv Γ e hm,
    edgeSign_mapEquiv (Γ.switch (e ⁻¹' U)) e hsm, edgeSign_switch Γ (e ⁻¹' U) hG]
  simp [Set.mem_preimage]

theorem mapEquiv_switch (Γ : SignedSimpleGraph V₁) (e : V₁ ≃ V₂) (S : Set V₁) :
    (Γ.switch S).mapEquiv e = (Γ.mapEquiv e).switch (e '' S) := by
  rw [switch_mapEquiv, Set.preimage_image_eq S e.injective]

@[simp, grind =] theorem adjMatrix_mapEquiv_apply (Γ : SignedSimpleGraph V₁) (e : V₁ ≃ V₂)
    (u v : V₂) : (Γ.mapEquiv e).adjMatrix u v = Γ.adjMatrix (e.symm u) (e.symm v) := by
  by_cases h : Γ.graph.Adj (e.symm u) (e.symm v)
  · have h' : (Γ.mapEquiv e).graph.Adj u v := h
    rw [adjMatrix_apply_of_adj (Γ.mapEquiv e) h', adjMatrix_apply_of_adj Γ h]; rfl
  · have h' : ¬ (Γ.mapEquiv e).graph.Adj u v := h
    rw [adjMatrix_apply_of_not_adj (Γ.mapEquiv e) h', adjMatrix_apply_of_not_adj Γ h]

/-- Canonical graph isomorphism `Γ.graph ≃g (Γ.mapEquiv e).graph` induced by `e : V₁ ≃ V₂`. -/
def graphIsoMapEquiv (Γ : SignedSimpleGraph V₁) (e : V₁ ≃ V₂) :
    Γ.graph ≃g (Γ.mapEquiv e).graph where
  toEquiv := e
  map_rel_iff' {u v} := by simp

/-- Signed-graph isomorphism: `Γ₁.mapEquiv e = Γ₂` for some vertex equivalence `e`. -/
def IsIso (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂) : Prop :=
  ∃ e : V₁ ≃ V₂, Γ₁.mapEquiv e = Γ₂
theorem isIso_def (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂) :
    Γ₁.IsIso Γ₂ ↔ ∃ e : V₁ ≃ V₂, Γ₁.mapEquiv e = Γ₂ := Iff.rfl

theorem isIso_iff_exists_graphIso (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂) :
    Γ₁.IsIso Γ₂ ↔
      ∃ f : Γ₁.graph ≃g Γ₂.graph,
        ∀ u v (h : Γ₁.graph.Adj u v), Γ₁.edgeSign h = Γ₂.edgeSign (f.map_adj_iff.mpr h) := by
  constructor
  · rintro ⟨e, rfl⟩; refine ⟨Γ₁.graphIsoMapEquiv e, fun u v h ↦ ?_⟩; rw [edgeSign_mapEquiv]
    change Γ₁.sign ⟨s(u, v), h⟩ = Γ₁.sign ⟨s(e.symm (e u), e.symm (e v)), _⟩
    congr 1; ext x; simp
  · rintro ⟨f, hf⟩; refine ⟨f.toEquiv, ext_edgeSign ?_ fun u v h ↦ ?_⟩
    · ext x y; change Γ₁.graph.Adj (f.symm x) (f.symm y) ↔ Γ₂.graph.Adj x y
      rw [← f.map_adj_iff]; simp
    · have h₁ : Γ₁.graph.Adj (f.symm u) (f.symm v) := h
      calc (Γ₁.mapEquiv f.toEquiv).edgeSign h = Γ₁.edgeSign h₁ := rfl
        _ = Γ₂.edgeSign (f.map_adj_iff.mpr h₁) := hf (f.symm u) (f.symm v) h₁
        _ = _ := by
          change Γ₂.sign ⟨s(f (f.symm u), f (f.symm v)), _⟩ = Γ₂.sign ⟨s(u, v), _⟩
          congr 1; ext x; simp

/-- Two signed graphs `Γ₁` and `Γ₂` are switching isomorphic if `(Γ₁.mapEquiv e)` is switching
equivalent to `Γ₂` for some `e : V₁ ≃ V₂`. -/
def IsSwitchingIso (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂) : Prop :=
  ∃ e : V₁ ≃ V₂, (Γ₁.mapEquiv e).IsSwitchingEquiv Γ₂
theorem isSwitchingIso_def (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂) :
    Γ₁.IsSwitchingIso Γ₂ ↔ ∃ e : V₁ ≃ V₂, (Γ₁.mapEquiv e).IsSwitchingEquiv Γ₂ := Iff.rfl

theorem isSwitchingIso_iff_exists_switchingEquiv_graphIso
    (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂) :
    Γ₁.IsSwitchingIso Γ₂ ↔
      ∃ Γ' : SignedSimpleGraph V₁, Γ₁.IsSwitchingEquiv Γ' ∧
        ∃ f : Γ'.graph ≃g Γ₂.graph,
          ∀ u v (h : Γ'.graph.Adj u v), Γ'.edgeSign h = Γ₂.edgeSign (f.map_adj_iff.mpr h) := by
  constructor
  · rintro ⟨e, U, hU⟩; rw [switch_mapEquiv] at hU
    exact ⟨Γ₁.switch (e ⁻¹' U), ⟨e ⁻¹' U, rfl⟩, (isIso_iff_exists_graphIso _ _).mp ⟨e, hU⟩⟩
  · rintro ⟨Γ', ⟨S, rfl⟩, hIso⟩
    obtain ⟨e, rfl⟩ := (isIso_iff_exists_graphIso _ _).mpr hIso
    exact ⟨e, e '' S, (mapEquiv_switch Γ₁ e S).symm⟩

@[refl] theorem IsSwitchingIso.refl (Γ : SignedSimpleGraph V) : Γ.IsSwitchingIso Γ :=
  ⟨Equiv.refl V, by rw [mapEquiv_refl]⟩
theorem IsSwitchingEquiv.isSwitchingIso {Γ₁ Γ₂ : SignedSimpleGraph V}
    (h : Γ₁.IsSwitchingEquiv Γ₂) : Γ₁.IsSwitchingIso Γ₂ := ⟨Equiv.refl V, by rwa [mapEquiv_refl]⟩
theorem IsIso.isSwitchingIso {Γ₁ : SignedSimpleGraph V₁} {Γ₂ : SignedSimpleGraph V₂}
    (h : Γ₁.IsIso Γ₂) : Γ₁.IsSwitchingIso Γ₂ := by obtain ⟨e, rfl⟩ := h; exact ⟨e, .refl _⟩

@[symm] theorem IsSwitchingIso.symm {Γ₁ : SignedSimpleGraph V₁} {Γ₂ : SignedSimpleGraph V₂}
    (h : Γ₁.IsSwitchingIso Γ₂) : Γ₂.IsSwitchingIso Γ₁ := by
  obtain ⟨e, U, rfl⟩ := h
  exact ⟨e.symm, e.symm '' U, by rw [← mapEquiv_switch, switch_self, mapEquiv_symm_apply]⟩

@[trans] theorem IsSwitchingIso.trans {Γ₁ : SignedSimpleGraph V₁} {Γ₂ : SignedSimpleGraph V₂}
    {Γ₃ : SignedSimpleGraph V₃} (h₁₂ : Γ₁.IsSwitchingIso Γ₂) (h₂₃ : Γ₂.IsSwitchingIso Γ₃) :
    Γ₁.IsSwitchingIso Γ₃ := by
  obtain ⟨e₁, U₁, rfl⟩ := h₁₂; obtain ⟨e₂, U₂, rfl⟩ := h₂₃
  exact ⟨e₁.trans e₂, symmDiff (e₂ '' U₁) U₂,
    by rw [← mapEquiv_trans, ← switch_switch, ← mapEquiv_switch]⟩

/-- A signed graph `Γ` is sign-symmetric if `Γ` is switching equivalent to `-Γ` (`Γ.neg`). -/
def IsSignSymmetric (Γ : SignedSimpleGraph V) : Prop := Γ.IsSwitchingEquiv Γ.neg
theorem isSignSymmetric_def (Γ : SignedSimpleGraph V) :
    Γ.IsSignSymmetric ↔ Γ.IsSwitchingEquiv Γ.neg := Iff.rfl

/-- Every signed bipartite graph is sign-symmetric. -/
theorem isSignSymmetric_of_isBipartite {Γ : SignedSimpleGraph V} (h : Γ.graph.IsBipartite) :
    Γ.IsSignSymmetric := by
  obtain ⟨s, t, hst⟩ := h.exists_isBipartiteWith
  classical
  refine ⟨s, SignedSimpleGraph.ext rfl (heq_of_eq ?_)⟩
  refine SimpleGraph.EdgeLabeling.ext_get fun u v hadj ↦ ?_
  have hG : Γ.graph.Adj u v := hadj
  change (Γ.switch s).edgeSign hG = Γ.neg.edgeSign hG
  rw [edgeSign_switch Γ s hG, edgeSign_neg Γ hG]
  rcases hst.mem_of_adj hG with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · simp [hu, Set.disjoint_right.mp hst.disjoint hv]
  · simp [hv, Set.disjoint_right.mp hst.disjoint hu]

end Switching

/-! ### 4. Walk/Cycle Signs, Zaslavsky's Balance Theorem, $C_4^-$-Freeness, and Chordlessness -/

section CyclesAndBalance
variable {V V₁ V₂ : Type*}

@[simp, grind =] theorem walk_sign_rotate [DecidableEq V] {G : SimpleGraph V}
    (σ : G.EdgeLabeling ℤˣ) {u v : V} (c : G.Walk v v) (hu : u ∈ c.support) :
    (c.rotate u hu).sign σ = c.sign σ := by
  rw [SimpleGraph.Walk.rotate, SimpleGraph.Walk.sign_append, mul_comm,
    ← SimpleGraph.Walk.sign_append, SimpleGraph.Walk.take_spec]

theorem walk_sign_map_graphIsoMapEquiv (Γ : SignedSimpleGraph V₁) (e : V₁ ≃ V₂)
    {u v : V₁} (w : Γ.graph.Walk u v) :
    (w.map (Γ.graphIsoMapEquiv e).toHom).sign (Γ.mapEquiv e).sign = w.sign Γ.sign := by
  induction w with
  | nil => rfl
  | @cons a b c hab q ih =>
    rw [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.sign_cons, SimpleGraph.Walk.sign_cons, ih]
    congr 1; change Γ.sign ⟨s(e.symm (e a), e.symm (e b)), _⟩ = Γ.sign ⟨s(a, b), hab⟩
    congr 1; ext x; simp

/-- A closed walk `c` in `Γ` is a positive cycle if `c` is a cycle and has sign `+1`. -/
def IsPosCycle (Γ : SignedSimpleGraph V) {u : V} (c : Γ.graph.Walk u u) : Prop :=
  c.IsCycle ∧ c.sign Γ.sign = 1
theorem isPosCycle_def (Γ : SignedSimpleGraph V) {u : V} (c : Γ.graph.Walk u u) :
    Γ.IsPosCycle c ↔ c.IsCycle ∧ c.sign Γ.sign = 1 := Iff.rfl

/-- A closed walk `c` in `Γ` is a negative cycle if `c` is a cycle and has sign `-1`. -/
def IsNegCycle (Γ : SignedSimpleGraph V) {u : V} (c : Γ.graph.Walk u u) : Prop :=
  c.IsCycle ∧ c.sign Γ.sign = -1
theorem isNegCycle_def (Γ : SignedSimpleGraph V) {u : V} (c : Γ.graph.Walk u u) :
    Γ.IsNegCycle c ↔ c.IsCycle ∧ c.sign Γ.sign = -1 := Iff.rfl

theorem isPosCycle_iff_even_countP_neg (Γ : SignedSimpleGraph V) {u : V} (c : Γ.graph.Walk u u) :
    Γ.IsPosCycle c ↔
      c.IsCycle ∧ Even (c.darts.countP fun d ↦ decide (Γ.sign.get d.fst d.snd d.adj = -1)) := by
  rw [isPosCycle_def, SimpleGraph.Walk.sign_eq_one_iff_even_countP_neg]

theorem isNegCycle_iff_odd_countP_neg (Γ : SignedSimpleGraph V) {u : V} (c : Γ.graph.Walk u u) :
    Γ.IsNegCycle c ↔
      c.IsCycle ∧ Odd (c.darts.countP fun d ↦ decide (Γ.sign.get d.fst d.snd d.adj = -1)) := by
  rw [isNegCycle_def, SimpleGraph.Walk.sign_eq_neg_one_iff_odd_countP_neg]

theorem isPosCycle_or_isNegCycle_of_isCycle (Γ : SignedSimpleGraph V) {u : V}
    {c : Γ.graph.Walk u u} (hc : c.IsCycle) : Γ.IsPosCycle c ∨ Γ.IsNegCycle c :=
  (Int.units_eq_one_or (c.sign Γ.sign)).imp (fun h ↦ ⟨hc, h⟩) (fun h ↦ ⟨hc, h⟩)

theorem IsNegCycle.rotate [DecidableEq V] {Γ : SignedSimpleGraph V} {u v : V}
    {c : Γ.graph.Walk v v} (hc : Γ.IsNegCycle c) (hu : u ∈ c.support) :
    Γ.IsNegCycle (c.rotate u hu) := ⟨hc.1.rotate hu, by rw [walk_sign_rotate, hc.2]⟩
theorem IsNegCycle.reverse {Γ : SignedSimpleGraph V} {u : V} {c : Γ.graph.Walk u u}
    (hc : Γ.IsNegCycle c) : Γ.IsNegCycle c.reverse :=
  ⟨hc.1.reverse, by rw [SimpleGraph.Walk.sign_reverse, hc.2]⟩

@[simp, grind =] theorem isPosCycle_switch_iff (Γ : SignedSimpleGraph V) (U : Set V) {u : V}
    (c : Γ.graph.Walk u u) : (Γ.switch U).IsPosCycle c ↔ Γ.IsPosCycle c := by
  change (c.IsCycle ∧ c.sign (Γ.switch U).sign = 1) ↔ (c.IsCycle ∧ c.sign Γ.sign = 1)
  rw [closedWalk_sign_switch]
@[simp, grind =] theorem isNegCycle_switch_iff (Γ : SignedSimpleGraph V) (U : Set V) {u : V}
    (c : Γ.graph.Walk u u) : (Γ.switch U).IsNegCycle c ↔ Γ.IsNegCycle c := by
  change (c.IsCycle ∧ c.sign (Γ.switch U).sign = -1) ↔ (c.IsCycle ∧ c.sign Γ.sign = -1)
  rw [closedWalk_sign_switch]

/-- A signed graph `Γ` is balanced if every cycle in `Γ` is positive. -/
def IsBalanced (Γ : SignedSimpleGraph V) : Prop := SimpleGraph.IsBalanced Γ.sign
theorem isBalanced_def (Γ : SignedSimpleGraph V) :
    Γ.IsBalanced ↔ SimpleGraph.IsBalanced Γ.sign := Iff.rfl

/-- A signed graph `Γ` is unbalanced if it contains at least one negative cycle. -/
def IsUnbalanced (Γ : SignedSimpleGraph V) : Prop :=
  ∃ (u : V) (c : Γ.graph.Walk u u), Γ.IsNegCycle c
theorem isUnbalanced_def (Γ : SignedSimpleGraph V) :
    Γ.IsUnbalanced ↔ ∃ (u : V) (c : Γ.graph.Walk u u), Γ.IsNegCycle c := Iff.rfl

theorem isUnbalanced_iff_not_isBalanced (Γ : SignedSimpleGraph V) :
    Γ.IsUnbalanced ↔ ¬ Γ.IsBalanced := by
  rw [isUnbalanced_def, isBalanced_def, SimpleGraph.isBalanced_def]; push Not
  refine exists_congr fun u ↦ exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  rcases Int.units_eq_one_or (c.sign Γ.sign) with h | h <;> simp [h]
theorem isBalanced_iff_not_isUnbalanced (Γ : SignedSimpleGraph V) :
    Γ.IsBalanced ↔ ¬ Γ.IsUnbalanced := by rw [isUnbalanced_iff_not_isBalanced, not_not]

@[simp, grind =] theorem isBalanced_allPos (G : SimpleGraph V) : (allPos G).IsBalanced :=
  SimpleGraph.isBalanced_allPositive G
@[simp, grind =] theorem isBalanced_switch_iff (Γ : SignedSimpleGraph V) (U : Set V) :
    (Γ.switch U).IsBalanced ↔ Γ.IsBalanced := by
  change (∀ ⦃u : V⦄ (c : Γ.graph.Walk u u), c.IsCycle → c.sign (Γ.switch U).sign = 1) ↔
    (∀ ⦃u : V⦄ (c : Γ.graph.Walk u u), c.IsCycle → c.sign Γ.sign = 1)
  simp only [closedWalk_sign_switch]
@[simp, grind =] theorem isUnbalanced_switch_iff (Γ : SignedSimpleGraph V) (U : Set V) :
    (Γ.switch U).IsUnbalanced ↔ Γ.IsUnbalanced := by
  simp only [isUnbalanced_iff_not_isBalanced, isBalanced_switch_iff]

theorem IsSwitchingEquiv.isBalanced_iff {Γ₁ Γ₂ : SignedSimpleGraph V}
    (h : Γ₁.IsSwitchingEquiv Γ₂) : Γ₁.IsBalanced ↔ Γ₂.IsBalanced := by
  obtain ⟨U, rfl⟩ := h; exact (Γ₁.isBalanced_switch_iff U).symm
theorem IsSwitchingEquiv.isUnbalanced_iff {Γ₁ Γ₂ : SignedSimpleGraph V}
    (h : Γ₁.IsSwitchingEquiv Γ₂) : Γ₁.IsUnbalanced ↔ Γ₂.IsUnbalanced := by
  obtain ⟨U, rfl⟩ := h; exact (Γ₁.isUnbalanced_switch_iff U).symm

private lemma exists_loop_of_not_isPath {G : SimpleGraph V}
    (σ : G.EdgeLabeling ℤˣ) {a b : V} (q : G.Walk a b) (hq : ¬ q.IsPath) :
    ∃ (r : G.Walk a b) (x : V) (c : G.Walk x x),
      0 < c.length ∧ r.length + c.length = q.length ∧ q.sign σ = r.sign σ * c.sign σ := by
  classical
  induction q with
  | nil => exact (hq .nil).elim
  | @cons u v w huv q' ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff, not_and_or] at hq
    rcases hq with hq' | hu_mem
    · obtain ⟨r', x, c, hc_pos, hlen, hsign⟩ := ih hq'
      refine ⟨.cons huv r', x, c, hc_pos, by simp only [SimpleGraph.Walk.length_cons]; omega, ?_⟩
      rw [SimpleGraph.Walk.sign_cons, SimpleGraph.Walk.sign_cons, hsign, mul_assoc]
    · push Not at hu_mem
      let r : G.Walk u w := q'.dropUntil u hu_mem
      let c : G.Walk u u := .cons huv (q'.takeUntil u hu_mem)
      refine ⟨r, u, c, by simp [c], ?_, ?_⟩
      · have happ := congrArg SimpleGraph.Walk.length (q'.take_spec hu_mem)
        rw [SimpleGraph.Walk.length_append] at happ
        simp only [c, r, SimpleGraph.Walk.length_cons]; omega
      · have hsign := congrArg (SimpleGraph.Walk.sign σ) (q'.take_spec hu_mem)
        rw [SimpleGraph.Walk.sign_append] at hsign
        rw [SimpleGraph.Walk.sign_cons, ← hsign]; simp only [c, r, SimpleGraph.Walk.sign_cons]
        ac_rfl

/-- In a balanced signed graph, every closed walk has sign `+1`. -/
theorem IsBalanced.closedWalk_sign_eq_one {Γ : SignedSimpleGraph V} (hbal : Γ.IsBalanced) :
    ∀ {u : V} (w : Γ.graph.Walk u u), w.sign Γ.sign = 1 := by
  classical
  suffices ∀ n : ℕ, ∀ {u : V} (w : Γ.graph.Walk u u), w.length = n → w.sign Γ.sign = 1 from
    fun {u} w ↦ this w.length w rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u w hlen; cases w with
    | nil => rfl
    | @cons _ v _ hadj p =>
      by_cases hp : p.IsPath
      · by_cases he : s(u, v) ∈ p.edges
        · rw [hp.eq_adj_toWalk_of_mem_edges (Sym2.eq_swap ▸ he)]
          simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.sign_cons, SimpleGraph.Walk.sign_nil,
            mul_one, ← edgeSign_def]
          rw [Γ.edgeSign_symm hadj]; exact Γ.edgeSign_mul_self hadj
        · exact hbal (SimpleGraph.Walk.cons hadj p) ((p.cons_isCycle_iff hadj).mpr ⟨hp, he⟩)
      · obtain ⟨r, x, c, hc_pos, hr_len, hp_sign⟩ := exists_loop_of_not_isPath Γ.sign p hp
        have hn : p.length + 1 = n := hlen
        have h1 := ih (r.length + 1) (by omega) (SimpleGraph.Walk.cons hadj r) rfl
        have h2 := ih c.length (by omega) c rfl
        rw [SimpleGraph.Walk.sign_cons, hp_sign, ← mul_assoc, ← SimpleGraph.Walk.sign_cons,
          h1, h2, mul_one]

private lemma walk_sign_copy {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) {a b a' b' : V}
    (p : G.Walk a b) (ha : a = a') (hb : b = b') : (p.copy ha hb).sign σ = p.sign σ := by
  subst ha; subst hb; rfl

/-- **Zaslavsky's balance characterization**: a signed graph `Γ` is balanced if and only if it is
switching equivalent to `allPos Γ.graph`. -/
theorem isBalanced_iff_isSwitchingEquiv_allPos (Γ : SignedSimpleGraph V) :
    Γ.IsBalanced ↔ Γ.IsSwitchingEquiv (allPos Γ.graph) := by
  refine ⟨fun hbal ↦ ?_, fun hsw ↦ hsw.isBalanced_iff.mpr (isBalanced_allPos Γ.graph)⟩
  classical
  let base : V → V := fun x ↦ (Γ.graph.connectedComponentMk x).nonempty_supp.some
  let U : Set V := {x : V | ∃ p : Γ.graph.Walk (base x) x, p.sign Γ.sign = -1}
  have hwalk_unique : ∀ {a b : V} (p q : Γ.graph.Walk a b), p.sign Γ.sign = q.sign Γ.sign := by
    intro a b p q
    have hclosed := hbal.closedWalk_sign_eq_one (p.append q.reverse)
    rw [SimpleGraph.Walk.sign_append, SimpleGraph.Walk.sign_reverse] at hclosed
    rcases Int.units_eq_one_or (p.sign Γ.sign) with hp | hp <;>
      rcases Int.units_eq_one_or (q.sign Γ.sign) with hq | hq <;> simp_all
  refine ⟨U, SignedSimpleGraph.ext rfl (heq_of_eq ?_)⟩
  refine SimpleGraph.EdgeLabeling.ext_get fun u v h ↦ ?_
  have hadj : Γ.graph.Adj u v := h
  change (Γ.switch U).edgeSign hadj = 1
  rw [edgeSign_switch Γ U hadj]
  have hcc : Γ.graph.connectedComponentMk u = Γ.graph.connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
  have hbase : base v = base u := congrArg (fun c ↦ c.nonempty_supp.some) hcc.symm
  obtain ⟨pu⟩ : Γ.graph.Reachable (base u) u := SimpleGraph.ConnectedComponent.eq.mp
    (Γ.graph.connectedComponentMk u).nonempty_supp.some_mem
  let pv : Γ.graph.Walk (base u) v := pu.append hadj.toWalk
  have huU : u ∈ U ↔ pu.sign Γ.sign = -1 :=
    ⟨fun ⟨p, hp⟩ ↦ (hwalk_unique pu p).trans hp, fun hs ↦ ⟨pu, hs⟩⟩
  have hvU : v ∈ U ↔ pv.sign Γ.sign = -1 :=
    ⟨fun ⟨p, hp⟩ ↦ (hwalk_unique pv (p.copy hbase rfl)).trans ((walk_sign_copy _ p _ _).trans hp),
      fun hs ↦ ⟨pv.copy hbase.symm rfl, (walk_sign_copy _ pv _ _).trans hs⟩⟩
  have hpv_sign : pv.sign Γ.sign = pu.sign Γ.sign * Γ.edgeSign hadj := by
    simp [pv, SimpleGraph.Adj.toWalk, edgeSign_def]
  rcases Int.units_eq_one_or (pu.sign Γ.sign) with hpu | hpu <;>
    rcases Γ.edgeSign_eq_one_or_neg_one hadj with he | he
  · have hnu : u ∉ U := fun hm ↦ absurd ((huU.mp hm).symm.trans hpu) (by decide)
    have hpv1 : pv.sign Γ.sign = 1 := by simp [hpv_sign, hpu, he]
    have hnv : v ∉ U := fun hm ↦ absurd ((hvU.mp hm).symm.trans hpv1) (by decide)
    simp [hnu, hnv, he]
  · have hnu : u ∉ U := fun hm ↦ absurd ((huU.mp hm).symm.trans hpu) (by decide)
    have hv : v ∈ U := hvU.mpr (by simp [hpv_sign, hpu, he])
    simp [hnu, hv, he]
  · have hu : u ∈ U := huU.mpr hpu
    have hv : v ∈ U := hvU.mpr (by simp [hpv_sign, hpu, he])
    simp [hu, hv, he]
  · have hu : u ∈ U := huU.mpr hpu
    have hpv1 : pv.sign Γ.sign = 1 := by simp [hpv_sign, hpu, he]
    have hnv : v ∉ U := fun hm ↦ absurd ((hvU.mp hm).symm.trans hpv1) (by decide)
    simp [hu, hnv, he]

/-- Predicate that `Γ` contains a negative cycle of length `m`. -/
def HasNegCycleOfLength (Γ : SignedSimpleGraph V) (m : ℕ) : Prop :=
  ∃ (u : V) (c : Γ.graph.Walk u u), Γ.IsNegCycle c ∧ c.length = m
theorem hasNegCycleOfLength_def (Γ : SignedSimpleGraph V) (m : ℕ) :
    Γ.HasNegCycleOfLength m ↔ ∃ (u : V) (c : Γ.graph.Walk u u), Γ.IsNegCycle c ∧ c.length = m :=
  Iff.rfl

/-- Predicate that `Γ` contains no negative 4-cycle ($C_4^-$). -/
def IsNegC4Free (Γ : SignedSimpleGraph V) : Prop := ¬ Γ.HasNegCycleOfLength 4
theorem isNegC4Free_def (Γ : SignedSimpleGraph V) :
    Γ.IsNegC4Free ↔ ¬ Γ.HasNegCycleOfLength 4 := Iff.rfl

@[simp, grind =] theorem hasNegCycleOfLength_switch_iff (Γ : SignedSimpleGraph V) (U : Set V)
    (m : ℕ) : (Γ.switch U).HasNegCycleOfLength m ↔ Γ.HasNegCycleOfLength m := by
  change (∃ (u : V) (c : Γ.graph.Walk u u), (Γ.switch U).IsNegCycle c ∧ c.length = m) ↔ _
  simp only [isNegCycle_switch_iff, hasNegCycleOfLength_def]
@[simp, grind =] theorem isNegC4Free_switch_iff (Γ : SignedSimpleGraph V) (U : Set V) :
    (Γ.switch U).IsNegC4Free ↔ Γ.IsNegC4Free := by simp [isNegC4Free_def]

private lemma hasNegCycleOfLength_mapEquiv_imp (Γ : SignedSimpleGraph V₁) (e : V₁ ≃ V₂) {m : ℕ}
    (h : Γ.HasNegCycleOfLength m) : (Γ.mapEquiv e).HasNegCycleOfLength m := by
  obtain ⟨u, c, ⟨hc_cyc, hc_sign⟩, hlen⟩ := h
  let cw := c.map (Γ.graphIsoMapEquiv e).toHom
  exact ⟨(Γ.graphIsoMapEquiv e).toHom u, cw,
    ⟨hc_cyc.map e.injective, (walk_sign_map_graphIsoMapEquiv Γ e c).trans hc_sign⟩,
    (SimpleGraph.Walk.length_map _ _).trans hlen⟩

theorem hasNegCycleOfLength_mapEquiv_iff (Γ : SignedSimpleGraph V₁) (e : V₁ ≃ V₂) (m : ℕ) :
    (Γ.mapEquiv e).HasNegCycleOfLength m ↔ Γ.HasNegCycleOfLength m :=
  ⟨fun h ↦ Γ.mapEquiv_symm_apply e ▸ hasNegCycleOfLength_mapEquiv_imp (Γ.mapEquiv e) e.symm h,
    hasNegCycleOfLength_mapEquiv_imp Γ e⟩

theorem isNegC4Free_mapEquiv_iff (Γ : SignedSimpleGraph V₁) (e : V₁ ≃ V₂) :
    (Γ.mapEquiv e).IsNegC4Free ↔ Γ.IsNegC4Free := by
  simp [isNegC4Free_def, hasNegCycleOfLength_mapEquiv_iff]

theorem IsSwitchingIso.hasNegCycleOfLength_iff {Γ₁ : SignedSimpleGraph V₁}
    {Γ₂ : SignedSimpleGraph V₂} (h : Γ₁.IsSwitchingIso Γ₂) (m : ℕ) :
    Γ₁.HasNegCycleOfLength m ↔ Γ₂.HasNegCycleOfLength m := by
  obtain ⟨e, U, rfl⟩ := h; rw [hasNegCycleOfLength_switch_iff, hasNegCycleOfLength_mapEquiv_iff]

theorem IsSwitchingIso.isNegC4Free_iff {Γ₁ : SignedSimpleGraph V₁}
    {Γ₂ : SignedSimpleGraph V₂} (h : Γ₁.IsSwitchingIso Γ₂) :
    Γ₁.IsNegC4Free ↔ Γ₂.IsNegC4Free := by simp [isNegC4Free_def, h.hasNegCycleOfLength_iff 4]

theorem IsSwitchingIso.isUnbalanced_iff {Γ₁ : SignedSimpleGraph V₁}
    {Γ₂ : SignedSimpleGraph V₂} (h : Γ₁.IsSwitchingIso Γ₂) :
    Γ₁.IsUnbalanced ↔ Γ₂.IsUnbalanced := by
  have h₁ : Γ₁.IsUnbalanced ↔ ∃ m, Γ₁.HasNegCycleOfLength m :=
    ⟨fun ⟨u, c, hc⟩ ↦ ⟨c.length, u, c, hc, rfl⟩, fun ⟨_, u, c, hc, _⟩ ↦ ⟨u, c, hc⟩⟩
  have h₂ : Γ₂.IsUnbalanced ↔ ∃ m, Γ₂.HasNegCycleOfLength m :=
    ⟨fun ⟨u, c, hc⟩ ↦ ⟨c.length, u, c, hc, rfl⟩, fun ⟨_, u, c, hc, _⟩ ↦ ⟨u, c, hc⟩⟩
  rw [h₁, h₂]; exact exists_congr fun m ↦ h.hasNegCycleOfLength_iff m

/-- Four-vertex characterization of a negative 4-cycle in `Γ`. -/
theorem hasNegCycleOfLength_four_iff (Γ : SignedSimpleGraph V) :
    Γ.HasNegCycleOfLength 4 ↔
      ∃ (v₀ v₁ v₂ v₃ : V) (h₀₁ : Γ.graph.Adj v₀ v₁) (h₁₂ : Γ.graph.Adj v₁ v₂)
        (h₂₃ : Γ.graph.Adj v₂ v₃) (h₃₀ : Γ.graph.Adj v₃ v₀),
        v₀ ≠ v₂ ∧ v₁ ≠ v₃ ∧
        Γ.edgeSign h₀₁ * Γ.edgeSign h₁₂ * Γ.edgeSign h₂₃ * Γ.edgeSign h₃₀ = -1 := by
  constructor
  · rintro ⟨v₀, c, ⟨hc_cyc, hc_sign⟩, hlen⟩
    match c with
    | .cons h₀₁ (.cons h₁₂ (.cons h₂₃ (.cons h₃₀ .nil))) =>
      rename_i v₁ v₂ v₃
      have hnodup : [v₁, v₂, v₃, v₀].Nodup := hc_cyc.support_nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnodup
      obtain ⟨hn₁, hn₂, _⟩ := hnodup
      simp only [SimpleGraph.Walk.sign_cons, SimpleGraph.Walk.sign_nil, mul_one] at hc_sign
      refine ⟨v₀, v₁, v₂, v₃, h₀₁, h₁₂, h₂₃, h₃₀, fun h ↦ hn₂ (Or.inr h.symm),
        fun h ↦ hn₁ (Or.inr (Or.inl h)), ?_⟩
      simpa only [edgeSign_def, mul_assoc] using hc_sign
    | .nil => simp at hlen
    | .cons _ .nil => simp at hlen
    | .cons _ (.cons _ .nil) => simp at hlen
    | .cons _ (.cons _ (.cons _ .nil)) => simp at hlen
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))) =>
      simp only [SimpleGraph.Walk.length_cons] at hlen; omega
  · rintro ⟨v₀, v₁, v₂, v₃, h₀₁, h₁₂, h₂₃, h₃₀, hv₀₂, hv₁₃, hprod⟩
    let c : Γ.graph.Walk v₀ v₀ := .cons h₀₁ (.cons h₁₂ (.cons h₂₃ (.cons h₃₀ .nil)))
    have h₀₁_ne := Γ.graph.ne_of_adj h₀₁; have h₁₂_ne := Γ.graph.ne_of_adj h₁₂
    have h₂₃_ne := Γ.graph.ne_of_adj h₂₃; have h₃₀_ne := Γ.graph.ne_of_adj h₃₀
    have hp_path : (SimpleGraph.Walk.cons h₁₂ (.cons h₂₃ (.cons h₃₀ .nil))).IsPath := by
      rw [SimpleGraph.Walk.isPath_def]; simp [h₁₂_ne, hv₁₃, h₀₁_ne.symm, h₂₃_ne, hv₀₂.symm, h₃₀_ne]
    have hnot_mem :
        s(v₀, v₁) ∉ (SimpleGraph.Walk.cons h₁₂ (.cons h₂₃ (.cons h₃₀ .nil))).edges := by
      simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk, Prod.mk.injEq]; tauto
    have hc_cyc : c.IsCycle := (SimpleGraph.Walk.cons_isCycle_iff _ h₀₁).mpr ⟨hp_path, hnot_mem⟩
    have hc_sign : c.sign Γ.sign = -1 := by
      simp only [c, SimpleGraph.Walk.sign_cons, SimpleGraph.Walk.sign_nil, mul_one, ← edgeSign_def]
      simpa only [mul_assoc] using hprod
    exact ⟨v₀, c, ⟨hc_cyc, hc_sign⟩, rfl⟩

/-- Homomorphism characterization of `IsNegC4Free` via `SimpleGraph.cycleGraph 4`. -/
theorem isNegC4Free_iff_forall_cycleGraph_four (Γ : SignedSimpleGraph V) :
    Γ.IsNegC4Free ↔
      ∀ f : SimpleGraph.cycleGraph 4 →g Γ.graph, Function.Injective f →
        ((SimpleGraph.cycleGraph.cycle 1).map f).sign Γ.sign ≠ -1 := by
  rw [isNegC4Free_def]
  constructor
  · intro hno f hinj hsign
    exact hno ⟨f 0, (SimpleGraph.cycleGraph.cycle 1).map f,
      ⟨SimpleGraph.cycleGraph.isCycle_cycle.map hinj, hsign⟩,
      by rw [SimpleGraph.Walk.length_map, SimpleGraph.cycleGraph.length_cycle]⟩
  · intro hall h4
    obtain ⟨v₀, v₁, v₂, v₃, h₀₁, h₁₂, h₂₃, h₃₀, hv₀₂, hv₁₃, hprod⟩ :=
      (hasNegCycleOfLength_four_iff Γ).mp h4
    let g : Fin 4 → V | 0 => v₀ | 1 => v₃ | 2 => v₂ | 3 => v₁
    have h₀₁_ne := Γ.graph.ne_of_adj h₀₁; have h₁₂_ne := Γ.graph.ne_of_adj h₁₂
    have h₂₃_ne := Γ.graph.ne_of_adj h₂₃; have h₃₀_ne := Γ.graph.ne_of_adj h₃₀
    have hginj : Function.Injective g := by
      intro i j hij; fin_cases i <;> fin_cases j <;> dsimp only [g] at hij
      all_goals first | rfl | exact absurd hij (by assumption) |
        exact absurd hij.symm (by assumption)
    let f : SimpleGraph.cycleGraph 4 →g Γ.graph :=
      { toFun := g
        map_rel' := by
          intro i j hij; fin_cases i <;> fin_cases j <;>
            first | exact absurd hij (by decide) | exact h₃₀.symm | exact h₀₁ | exact h₃₀ |
              exact h₂₃.symm | exact h₂₃ | exact h₁₂.symm | exact h₀₁.symm | exact h₁₂ }
    apply hall f hginj
    have hmap : (SimpleGraph.cycleGraph.cycle 1).map f =
        .cons (f.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 0 3))
          (.cons (f.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 3 2))
            (.cons (f.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 2 1))
              (.cons (f.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 1 0)) .nil))) := by
      apply SimpleGraph.Walk.ext_getVert_le_length
      · simp
      · intro k hk
        have hk4 : k ≤ 4 := by
          simpa only [SimpleGraph.Walk.length_map, SimpleGraph.cycleGraph.length_cycle] using hk
        have hgv : ((SimpleGraph.cycleGraph.cycle 1).map f).getVert k =
            f ⟨(4 - k) % 4, Nat.mod_lt _ (by omega)⟩ := by
          rw [SimpleGraph.Walk.getVert_map, SimpleGraph.cycleGraph.getVert_cycle hk4]
        rw [hgv]
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with
          rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hmap]
    simp only [SimpleGraph.Walk.sign_cons, SimpleGraph.Walk.sign_nil, mul_one, ← edgeSign_def]
    have e₁ : Γ.edgeSign (f.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 0 3)) =
        Γ.edgeSign h₀₁ := rfl
    have e₂ : Γ.edgeSign (f.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 3 2)) =
        Γ.edgeSign h₁₂ := rfl
    have e₃ : Γ.edgeSign (f.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 2 1)) =
        Γ.edgeSign h₂₃ := rfl
    have e₄ : Γ.edgeSign (f.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 1 0)) =
        Γ.edgeSign h₃₀ := rfl
    rw [e₁, e₂, e₃, e₄]; simpa only [mul_assoc] using hprod

/-- Every negative cycle of minimum length in `Γ` is chordless (an induced cycle). -/
theorem isChordless_of_minimal_isNegCycle {Γ : SignedSimpleGraph V} {u : V}
    {c : Γ.graph.Walk u u} (hc : Γ.IsNegCycle c)
    (hmin : ∀ (v : V) (c' : Γ.graph.Walk v v), Γ.IsNegCycle c' → c.length ≤ c'.length) :
    c.IsChordless := by
  classical
  rw [SimpleGraph.Walk.isChordless_iff_forall_mem_edges]
  intro x y hx hy hxy; by_contra hnot_edge
  let c₁ : Γ.graph.Walk x x := c.rotate x hx
  have hc₁_cyc : c₁.IsCycle := hc.1.rotate hx
  have hc₁_sign : c₁.sign Γ.sign = -1 := by rw [walk_sign_rotate, hc.2]
  have hc₁_len : c₁.length = c.length := SimpleGraph.Walk.length_rotate c x hx
  have hy₁ : y ∈ c₁.support := (c.mem_support_rotate_iff x hx).mpr hy
  have hnot_edge₁ : s(x, y) ∉ c₁.edges := fun hm ↦
    hnot_edge ((c.rotate_edges x hx).perm.mem_iff.mp hm)
  let P : Γ.graph.Walk x y := c₁.takeUntil y hy₁
  let Q : Γ.graph.Walk y x := c₁.dropUntil y hy₁
  have hPQ : P.append Q = c₁ := c₁.take_spec hy₁
  have hP_path : P.IsPath := hc₁_cyc.isPath_takeUntil hy₁
  have hQ_path : Q.IsPath := SimpleGraph.Walk.IsCycle.isPath_of_append_right
    (SimpleGraph.Walk.not_nil_of_ne (Γ.graph.ne_of_adj hxy)) (hPQ.symm ▸ hc₁_cyc)
  let cP : Γ.graph.Walk y y := .cons hxy.symm P
  let cQ : Γ.graph.Walk x x := .cons hxy Q
  have hcP_cyc : cP.IsCycle := (P.cons_isCycle_iff hxy.symm).mpr
    ⟨hP_path, fun hm ↦ hnot_edge₁ (c₁.edges_takeUntil_subset_edges hy₁ (Sym2.eq_swap ▸ hm))⟩
  have hcQ_cyc : cQ.IsCycle := (Q.cons_isCycle_iff hxy).mpr
    ⟨hQ_path, fun hm ↦ hnot_edge₁ (c₁.edges_dropUntil_subset_edges hy₁ hm)⟩
  have hlenP := hcP_cyc.three_le_length; have hlenQ := hcQ_cyc.three_le_length
  have hsum_len : P.length + Q.length = c.length := by
    rw [← SimpleGraph.Walk.length_append, hPQ, hc₁_len]
  have hcP_lt : cP.length < c.length := by
    simp only [cP, cQ, SimpleGraph.Walk.length_cons] at hlenP hlenQ ⊢; omega
  have hcQ_lt : cQ.length < c.length := by
    simp only [cP, cQ, SimpleGraph.Walk.length_cons] at hlenP hlenQ ⊢; omega
  have hPQ_sign : P.sign Γ.sign * Q.sign Γ.sign = -1 := by
    rw [← SimpleGraph.Walk.sign_append, hPQ, hc₁_sign]
  have hprod_cPcQ : cP.sign Γ.sign * cQ.sign Γ.sign = -1 := by
    simp only [cP, cQ, SimpleGraph.Walk.sign_cons, ← edgeSign_def]
    rw [Γ.edgeSign_symm hxy]
    calc (Γ.edgeSign hxy * P.sign Γ.sign) * (Γ.edgeSign hxy * Q.sign Γ.sign)
        = (Γ.edgeSign hxy * Γ.edgeSign hxy) * (P.sign Γ.sign * Q.sign Γ.sign) := by ac_rfl
      _ = -1 := by rw [Γ.edgeSign_mul_self hxy, hPQ_sign, one_mul]
  rcases Int.units_eq_one_or (cP.sign Γ.sign) with hsP | hsP
  · rw [hsP, one_mul] at hprod_cPcQ
    exact absurd (hmin x cQ ⟨hcQ_cyc, hprod_cPcQ⟩) (not_le.mpr hcQ_lt)
  · exact absurd (hmin y cP ⟨hcP_cyc, hsP⟩) (not_le.mpr hcP_lt)

/-- Every unbalanced signed graph contains a shortest negative cycle, which is chordless. -/
theorem exists_shortest_negCycle_isChordless {Γ : SignedSimpleGraph V} (h : Γ.IsUnbalanced) :
    ∃ (u : V) (c : Γ.graph.Walk u u),
      Γ.IsNegCycle c ∧ c.IsChordless ∧
      ∀ (v : V) (c' : Γ.graph.Walk v v), Γ.IsNegCycle c' → c.length ≤ c'.length := by
  classical
  have hex : ∃ m : ℕ, Γ.HasNegCycleOfLength m := by
    obtain ⟨u, c, hc⟩ := h; exact ⟨c.length, u, c, hc, rfl⟩
  obtain ⟨u, c, hc, hlen⟩ := Nat.find_spec hex
  have hmin : ∀ (v : V) (c' : Γ.graph.Walk v v), Γ.IsNegCycle c' → c.length ≤ c'.length :=
    fun v c' hc' ↦ hlen ▸ Nat.find_min' hex ⟨v, c', hc', rfl⟩
  exact ⟨u, c, hc, isChordless_of_minimal_isNegCycle hc hmin, hmin⟩

theorem even_length_of_isBipartite_isCycle {Γ : SignedSimpleGraph V} (hbip : Γ.graph.IsBipartite)
    {u : V} {c : Γ.graph.Walk u u} (_ : c.IsCycle) : Even c.length :=
  SimpleGraph.isBipartite_iff_forall_walk_even_length.mp hbip u c

/-- Every negative cycle in a bipartite $C_4^-$-free signed graph has even length at least `6`. -/
theorem six_le_length_of_bipartite_negC4Free_isNegCycle {Γ : SignedSimpleGraph V}
    (hbip : Γ.graph.IsBipartite) (hc4 : Γ.IsNegC4Free) {u : V} {c : Γ.graph.Walk u u}
    (hc : Γ.IsNegCycle c) : Even c.length ∧ 6 ≤ c.length := by
  obtain ⟨k, hk⟩ := even_length_of_isBipartite_isCycle hbip hc.1
  have hge3 := hc.1.three_le_length
  have hne4 : c.length ≠ 4 := fun h4 ↦ hc4 ⟨u, c, hc, h4⟩
  exact ⟨⟨k, hk⟩, by omega⟩

end CyclesAndBalance

end SignedSimpleGraph

end Papers.arxiv_2604_14673
