module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Godard and Lucas Reis,
   "Graphs from quadratic forms and vector spaces over finite fields", arXiv:2605.21866 (v1),
   https://arxiv.org/abs/2605.21866v1. Original paper copyright (c) 2026 Jean Godard and Lucas Reis,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.FieldTheory.Finite.Basic

/-!
# Binary Quadratic Forms and Subspace Graphs over Fields

This module formalizes the foundational definitions, canonical quadratic-form reductions,
undirectedness characterization, degree and trivial clique bounds, and even-characteristic
component classification from Jean Godard and Lucas Reis, *Graphs from quadratic forms and vector
spaces over finite fields* (`arXiv:2605.21866v1`).

Given a field extension $E / F$, a binary quadratic form $Q(X, Y) = a X^2 + b X Y + c Y^2$ on
$E \times E$, and an $F$-subspace $V \subseteq E$, the directed graph $\Gamma(Q, V)$ on vertex set
$E$ has a directed edge $x \to y$ whenever $x \neq y$ and $Q(x, y) \in V$. We establish:

1. **Binary quadratic forms over commutative rings**: coordinate extraction (`quadFormCoeffA`,
   `quadFormCoeffB`, `quadFormCoeffC`), explicit constructor (`mkBinaryQuadForm`) valid in arbitrary
   characteristic (including characteristic $2$), the $E$-linear equivalence
   `binaryQuadFormLinearEquiv : (E × E × E) ≃ₗ[E] QuadraticForm E (E × E)`, and the four canonical
   forms $Q_*(X, Y) = X Y$ (`quadStar`), $Q_+(X, Y) = X^2 + Y^2$ (`quadPlus`),
   $Q_-(X, Y) = X^2 - Y^2$ (`quadMinus`), and $Q_b(X, Y) = X^2 + b X Y + Y^2$ (`quadParam b`).
2. **Directed and undirected subspace graphs**: `quadDigraph`, `IsUndirectedQuadDigraph`,
   `quadSimpleGraph`, and the four canonical undirected specializations `graphStar`, `graphPlus`,
   `graphMinus`, and `graphParam`, together with complete-graph collapse at $V = \top$ and universal
   connectedness of `graphStar`.
3. **Scalar scaling and canonical form reduction**: left-multiplication subspace scaling
   `scaleSubmodule`, equality of `quadDigraph` under simultaneous scaling, the graph isomorphism
   `quadSimpleGraphIsoScale`, and reduction of every nonzero symmetric/skew-symmetric binary
   quadratic form to a nonzero scalar multiple of `quadStar`, `quadPlus`, `quadMinus`, or
   `quadParam b` ($b \neq 0$).
4. **Characterization of universally undirected quadratic forms**:
   `isUndirectedQuadDigraph_forall_iff` over any finite field extension $E / F$ of degree
   $[E : F] \ge 2$ (in arbitrary characteristic), its odd-characteristic specialization `thm_first`,
   its characteristic-$2$ specialization `isUndirectedQuadDigraph_forall_iff_of_char_two`, and a
   degree-$1$ sharpness counterexample over $\mathbb{F}_3$.
5. **Degree bounds and trivial clique bounds**: `Nat.card (G.neighborSet x) ≤ 2 * Fintype.card V`
   for `graphPlus`, `graphMinus`, and `graphParam`, unconditional clique bounds
   `≤ 2 * Fintype.card V + 1`, and the sharp `≤ 2 * Fintype.card V` clique bounds (for $Q_\pm$ in
   odd characteristic and for $Q_b$ whenever $V \neq \bot$ via Vieta root-sum cancellation).
6. **Even-characteristic structure of $Q_\pm$**: coincidence `quadMinus = quadPlus` and
   `graphMinus = graphPlus` in characteristic $2$, the Frobenius preimage subspace
   `frobeniusPreimageSubmodule V = {u : E | u ^ 2 ∈ V}` of cardinality `#V` and $F$-dimension
   $\dim_F V$, the bijection `connectedComponentGraphPlusEquivQuotientOfCharTwo` between connected
   components of `graphPlus V` and cosets in `E ⧸ frobeniusPreimageSubmodule V`, component count
   `#E / #V`, maximal-clique structure of size `#V` on each component, and exact clique number
   `cliqueNum (graphPlus V) = Fintype.card V`.

## Main declarations

* `QuadraticSubspaceGraph.quadFormCoeffA`, `QuadraticSubspaceGraph.quadFormCoeffB`,
  `QuadraticSubspaceGraph.quadFormCoeffC`, `QuadraticSubspaceGraph.mkBinaryQuadForm`,
  `QuadraticSubspaceGraph.binaryQuadFormLinearEquiv`
* `QuadraticSubspaceGraph.quadStar`, `QuadraticSubspaceGraph.quadPlus`,
  `QuadraticSubspaceGraph.quadMinus`, `QuadraticSubspaceGraph.quadParam`
* `QuadraticSubspaceGraph.quadDigraph`, `QuadraticSubspaceGraph.IsUndirectedQuadDigraph`,
  `QuadraticSubspaceGraph.quadSimpleGraph`
* `QuadraticSubspaceGraph.graphStar`, `QuadraticSubspaceGraph.graphPlus`,
  `QuadraticSubspaceGraph.graphMinus`, `QuadraticSubspaceGraph.graphParam`,
  `QuadraticSubspaceGraph.connected_graphStar`
* `QuadraticSubspaceGraph.scaleSubmodule`, `QuadraticSubspaceGraph.quadSimpleGraphIsoScale`,
  `QuadraticSubspaceGraph.exists_smul_canonical_quadForm`
* `QuadraticSubspaceGraph.isUndirectedQuadDigraph_forall_iff`,
  `QuadraticSubspaceGraph.thm_first`,
  `QuadraticSubspaceGraph.isUndirectedQuadDigraph_forall_iff_of_char_two`,
  `QuadraticSubspaceGraph.isUndirectedQuadDigraph_zmod_three_counterexample`
* `QuadraticSubspaceGraph.natCard_neighborSet_graphPlus_le`,
  `QuadraticSubspaceGraph.natCard_neighborSet_graphPlus_le_natCard`,
  `QuadraticSubspaceGraph.natCard_neighborSet_graphMinus_le`,
  `QuadraticSubspaceGraph.natCard_neighborSet_graphMinus_le_natCard`,
  `QuadraticSubspaceGraph.natCard_neighborSet_graphParam_le`,
  `QuadraticSubspaceGraph.natCard_neighborSet_graphParam_le_natCard`,
  `QuadraticSubspaceGraph.cliqueNum_graphPlus_le_two_mul_card`,
  `QuadraticSubspaceGraph.cliqueNum_graphPlus_le_two_mul_natCard`,
  `QuadraticSubspaceGraph.cliqueNum_graphMinus_le_two_mul_card`,
  `QuadraticSubspaceGraph.cliqueNum_graphMinus_le_two_mul_natCard`,
  `QuadraticSubspaceGraph.cliqueNum_graphParam_le_two_mul_card`,
  `QuadraticSubspaceGraph.cliqueNum_graphParam_le_two_mul_natCard`
* `QuadraticSubspaceGraph.frobeniusPreimageSubmodule`,
  `QuadraticSubspaceGraph.connectedComponentGraphPlusEquivQuotientOfCharTwo`,
  `QuadraticSubspaceGraph.natCard_connectedComponent_graphPlus_of_char_two`,
  `QuadraticSubspaceGraph.natCard_connectedComponent_graphPlus_of_char_two_natCard`,
  `QuadraticSubspaceGraph.card_connectedComponent_graphPlus_of_char_two`,
  `QuadraticSubspaceGraph.isMaximalClique_supp_connectedComponent_graphPlus_of_char_two`,
  `QuadraticSubspaceGraph.cliqueNum_graphPlus_of_char_two`,
  `QuadraticSubspaceGraph.cliqueNum_graphPlus_of_char_two_natCard`

## Source correspondence

* `godard-reis.tex` (`arXiv:2605.21866v1`):
  * Definition 1.1 (`lines 99–103`): `QuadraticSubspaceGraph.quadDigraph`,
    `QuadraticSubspaceGraph.IsUndirectedQuadDigraph`, `QuadraticSubspaceGraph.quadSimpleGraph`.
  * Theorem 1.2 (`lines 105–107` and Section 4.1 `lines 299–311`, with the
    standing assumption $n \ge 2$ from the abstract `line 83` and proof `line 305`):
    `QuadraticSubspaceGraph.isUndirectedQuadDigraph_forall_iff`,
    `QuadraticSubspaceGraph.thm_first`,
    `QuadraticSubspaceGraph.isUndirectedQuadDigraph_zmod_three_counterexample`.
  * Canonical forms, scalar scaling, $Q_*$ connectedness, and $V = \mathbb{F}_{q^n}$ completeness
    (`lines 109–119`): `QuadraticSubspaceGraph.quadStar`, `QuadraticSubspaceGraph.quadPlus`,
    `QuadraticSubspaceGraph.quadMinus`, `QuadraticSubspaceGraph.quadParam`,
    `QuadraticSubspaceGraph.graphStar`, `QuadraticSubspaceGraph.graphPlus`,
    `QuadraticSubspaceGraph.graphMinus`, `QuadraticSubspaceGraph.graphParam`,
    `QuadraticSubspaceGraph.scaleSubmodule`, `QuadraticSubspaceGraph.quadSimpleGraphIsoScale`,
    `QuadraticSubspaceGraph.exists_smul_canonical_quadForm`,
    `QuadraticSubspaceGraph.connected_graphStar`,
    `QuadraticSubspaceGraph.quadSimpleGraph_top_eq_top`.
  * Vertex degree bound $\le 2 \# V$ and trivial clique bound $\omega(Q, V) \le 2 \# V$
    (`lines 117–118`): `QuadraticSubspaceGraph.natCard_neighborSet_graphPlus_le`,
    `QuadraticSubspaceGraph.natCard_neighborSet_graphPlus_le_natCard`,
    `QuadraticSubspaceGraph.natCard_neighborSet_graphMinus_le`,
    `QuadraticSubspaceGraph.natCard_neighborSet_graphMinus_le_natCard`,
    `QuadraticSubspaceGraph.natCard_neighborSet_graphParam_le`,
    `QuadraticSubspaceGraph.natCard_neighborSet_graphParam_le_natCard`,
    `QuadraticSubspaceGraph.cliqueNum_graphPlus_le_two_mul_card_add_one`,
    `QuadraticSubspaceGraph.cliqueNum_graphMinus_le_two_mul_card_add_one`,
    `QuadraticSubspaceGraph.cliqueNum_graphParam_le_two_mul_card_add_one`,
    `QuadraticSubspaceGraph.cliqueNum_graphPlus_le_two_mul_card`,
    `QuadraticSubspaceGraph.cliqueNum_graphPlus_le_two_mul_natCard`,
    `QuadraticSubspaceGraph.cliqueNum_graphMinus_le_two_mul_card`,
    `QuadraticSubspaceGraph.cliqueNum_graphMinus_le_two_mul_natCard`,
    `QuadraticSubspaceGraph.cliqueNum_graphParam_le_two_mul_card`,
    `QuadraticSubspaceGraph.cliqueNum_graphParam_le_two_mul_natCard`.
  * Section 5.1, even characteristic (`line 370`):
    `QuadraticSubspaceGraph.isUndirectedQuadDigraph_forall_iff_of_char_two`,
    `QuadraticSubspaceGraph.quadMinus_eq_quadPlus_of_char_two`,
    `QuadraticSubspaceGraph.graphMinus_eq_graphPlus_of_char_two`,
    `QuadraticSubspaceGraph.frobeniusPreimageSubmodule`,
    `QuadraticSubspaceGraph.graphPlus_adj_iff_of_char_two`,
    `QuadraticSubspaceGraph.connectedComponentGraphPlusEquivQuotientOfCharTwo`,
    `QuadraticSubspaceGraph.natCard_connectedComponent_graphPlus_of_char_two`,
    `QuadraticSubspaceGraph.natCard_connectedComponent_graphPlus_of_char_two_natCard`,
    `QuadraticSubspaceGraph.card_connectedComponent_graphPlus_of_char_two`,
    `QuadraticSubspaceGraph.isMaximalClique_supp_connectedComponent_graphPlus_of_char_two`,
    `QuadraticSubspaceGraph.ncard_supp_connectedComponent_graphPlus_of_char_two`,
    `QuadraticSubspaceGraph.ncard_supp_connectedComponent_graphPlus_of_char_two_natCard`,
    `QuadraticSubspaceGraph.cliqueNum_graphPlus_of_char_two`,
    `QuadraticSubspaceGraph.cliqueNum_graphPlus_of_char_two_natCard`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2605_21866

namespace QuadraticSubspaceGraph

/-! ### 1. Binary Quadratic Forms over Commutative Rings -/

section BinaryQuadraticForm

variable {E : Type*} [CommRing E]

/-- Coefficient $a = Q(1, 0)$ of $X^2$ in a binary quadratic form $Q$ on $E \times E$. -/
def quadFormCoeffA (Q : QuadraticForm E (E × E)) : E := Q (1, 0)

theorem quadFormCoeffA_def (Q : QuadraticForm E (E × E)) : quadFormCoeffA Q = Q (1, 0) := by
  unfold quadFormCoeffA; rfl

/-- Coefficient $b = Q(1, 1) - Q(1, 0) - Q(0, 1)$ of $X Y$ in a binary quadratic form $Q$ on
$E \times E$, defined via the polar bilinear form at $(1, 0)$ and $(0, 1)$. -/
def quadFormCoeffB (Q : QuadraticForm E (E × E)) : E := QuadraticMap.polar Q (1, 0) (0, 1)

theorem quadFormCoeffB_def (Q : QuadraticForm E (E × E)) :
    quadFormCoeffB Q = QuadraticMap.polar Q (1, 0) (0, 1) := by unfold quadFormCoeffB; rfl

/-- Coefficient $c = Q(0, 1)$ of $Y^2$ in a binary quadratic form $Q$ on $E \times E$. -/
def quadFormCoeffC (Q : QuadraticForm E (E × E)) : E := Q (0, 1)

theorem quadFormCoeffC_def (Q : QuadraticForm E (E × E)) : quadFormCoeffC Q = Q (0, 1) := by
  unfold quadFormCoeffC; rfl

/-- Construct the binary quadratic form $(x, y) \mapsto a x^2 + b x y + c y^2$ on $E \times E$ over
any commutative ring $E$ (valid in all characteristics, including characteristic $2$). -/
def mkBinaryQuadForm (a b c : E) : QuadraticForm E (E × E) where
  toFun z := a * z.1 ^ 2 + b * z.1 * z.2 + c * z.2 ^ 2
  toFun_smul r z := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  exists_companion' :=
    ⟨LinearMap.mk₂ E
        (fun z w ↦ 2 * a * z.1 * w.1 + b * (z.1 * w.2 + z.2 * w.1) + 2 * c * z.2 * w.2)
        (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
        (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
        (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring),
      fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, LinearMap.mk₂_apply]; ring⟩

@[simp, grind =]
theorem mkBinaryQuadForm_apply (a b c x y : E) :
    mkBinaryQuadForm a b c (x, y) = a * x ^ 2 + b * x * y + c * y ^ 2 := by
  unfold mkBinaryQuadForm; rfl

@[simp]
theorem quadFormCoeffA_mkBinaryQuadForm (a b c : E) :
    quadFormCoeffA (mkBinaryQuadForm a b c) = a := by simp [quadFormCoeffA_def]

@[simp]
theorem quadFormCoeffB_mkBinaryQuadForm (a b c : E) :
    quadFormCoeffB (mkBinaryQuadForm a b c) = b := by
  simp only [quadFormCoeffB_def, QuadraticMap.polar, Prod.mk_add_mk, add_zero, zero_add,
    mkBinaryQuadForm_apply]
  ring

@[simp]
theorem quadFormCoeffC_mkBinaryQuadForm (a b c : E) :
    quadFormCoeffC (mkBinaryQuadForm a b c) = c := by simp [quadFormCoeffC_def]

/-- Every binary quadratic form $Q$ on $E \times E$ evaluates at $(x, y)$ as
$a x^2 + b x y + c y^2$, where $a = Q(1, 0)$, $b = \mathrm{polar}_Q((1, 0), (0, 1))$, and
$c = Q(0, 1)$. -/
theorem quadForm_apply_eq (Q : QuadraticForm E (E × E)) (x y : E) :
    Q (x, y) = quadFormCoeffA Q * x ^ 2 + quadFormCoeffB Q * x * y + quadFormCoeffC Q * y ^ 2 := by
  have hxy : (x, y) = x • ((1 : E), (0 : E)) + y • ((0 : E), (1 : E)) := by ext <;> simp
  conv_lhs => rw [hxy]
  rw [QuadraticMap.map_add ⇑Q, Q.map_smul, Q.map_smul, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right]
  simp only [smul_eq_mul, quadFormCoeffA_def, quadFormCoeffB_def, quadFormCoeffC_def]
  ring

@[simp]
theorem mkBinaryQuadForm_quadFormCoeff (Q : QuadraticForm E (E × E)) :
    mkBinaryQuadForm (quadFormCoeffA Q) (quadFormCoeffB Q) (quadFormCoeffC Q) = Q := by
  ext ⟨x, y⟩
  exact (quadForm_apply_eq Q x y).symm

/-- A binary quadratic form on $E \times E$ vanishes if and only if all three of its coefficients
vanish. -/
theorem quadForm_eq_zero_iff (Q : QuadraticForm E (E × E)) :
    Q = 0 ↔ quadFormCoeffA Q = 0 ∧ quadFormCoeffB Q = 0 ∧ quadFormCoeffC Q = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb, hc⟩ ↦ ?_⟩
  · subst h
    simp [quadFormCoeffA_def, quadFormCoeffB_def, quadFormCoeffC_def, QuadraticMap.polar]
  · rw [← mkBinaryQuadForm_quadFormCoeff Q, ha, hb, hc]
    ext ⟨x, y⟩
    simp

variable (E) in
/-- Bundled $E$-linear equivalence between coefficient triples $(a, b, c) \in E \times E \times E$
and binary quadratic forms on $E \times E$. -/
def binaryQuadFormLinearEquiv : (E × E × E) ≃ₗ[E] QuadraticForm E (E × E) where
  toFun t := mkBinaryQuadForm t.1 t.2.1 t.2.2
  map_add' s t := by
    ext ⟨x, y⟩
    simp only [Prod.fst_add, Prod.snd_add, mkBinaryQuadForm_apply, add_apply]
    ring
  map_smul' r t := by
    ext ⟨x, y⟩
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mkBinaryQuadForm_apply,
      RingHom.id_apply, smul_apply]
    ring
  invFun Q := (quadFormCoeffA Q, quadFormCoeffB Q, quadFormCoeffC Q)
  left_inv t := by rcases t with ⟨a, b, c⟩; simp
  right_inv Q := mkBinaryQuadForm_quadFormCoeff Q

@[simp]
theorem binaryQuadFormLinearEquiv_apply (t : E × E × E) :
    binaryQuadFormLinearEquiv E t = mkBinaryQuadForm t.1 t.2.1 t.2.2 := by
  unfold binaryQuadFormLinearEquiv; rfl

@[simp]
theorem binaryQuadFormLinearEquiv_symm_apply (Q : QuadraticForm E (E × E)) :
    (binaryQuadFormLinearEquiv E).symm Q =
      (quadFormCoeffA Q, quadFormCoeffB Q, quadFormCoeffC Q) := by
  unfold binaryQuadFormLinearEquiv; rfl

/-- The canonical hyperbolic product form $Q_*(X, Y) = X Y$ on $E \times E$. -/
def quadStar : QuadraticForm E (E × E) := mkBinaryQuadForm 0 1 0

theorem quadStar_def : (quadStar : QuadraticForm E (E × E)) = mkBinaryQuadForm 0 1 0 := by
  unfold quadStar; rfl

@[simp, grind =]
theorem quadStar_apply (x y : E) : quadStar (x, y) = x * y := by simp [quadStar_def]

/-- The canonical sum-of-squares form $Q_+(X, Y) = X^2 + Y^2$ on $E \times E$. -/
def quadPlus : QuadraticForm E (E × E) := mkBinaryQuadForm 1 0 1

theorem quadPlus_def : (quadPlus : QuadraticForm E (E × E)) = mkBinaryQuadForm 1 0 1 := by
  unfold quadPlus; rfl

@[simp, grind =]
theorem quadPlus_apply (x y : E) : quadPlus (x, y) = x ^ 2 + y ^ 2 := by simp [quadPlus_def]

/-- The canonical difference-of-squares form $Q_-(X, Y) = X^2 - Y^2$ on $E \times E$. -/
def quadMinus : QuadraticForm E (E × E) := mkBinaryQuadForm 1 0 (-1)

theorem quadMinus_def : (quadMinus : QuadraticForm E (E × E)) = mkBinaryQuadForm 1 0 (-1) := by
  unfold quadMinus; rfl

@[simp, grind =]
theorem quadMinus_apply (x y : E) : quadMinus (x, y) = x ^ 2 - y ^ 2 := by
  simp [quadMinus_def, sub_eq_add_neg]

/-- The canonical one-parameter binary quadratic form $Q_b(X, Y) = X^2 + b X Y + Y^2$ on
$E \times E$. -/
def quadParam (b : E) : QuadraticForm E (E × E) := mkBinaryQuadForm 1 b 1

theorem quadParam_def (b : E) : quadParam b = mkBinaryQuadForm 1 b 1 := by unfold quadParam; rfl

@[simp, grind =]
theorem quadParam_apply (b x y : E) : quadParam b (x, y) = x ^ 2 + b * x * y + y ^ 2 := by
  simp [quadParam_def]

end BinaryQuadraticForm

section CanonicalFormNonzero

variable {E : Type*} [CommRing E] [Nontrivial E]

@[simp]
theorem quadStar_ne_zero : (quadStar : QuadraticForm E (E × E)) ≠ 0 := by
  rw [ne_eq, quadForm_eq_zero_iff]; simp [quadStar_def]

@[simp]
theorem quadPlus_ne_zero : (quadPlus : QuadraticForm E (E × E)) ≠ 0 := by
  rw [ne_eq, quadForm_eq_zero_iff]; simp [quadPlus_def]

@[simp]
theorem quadMinus_ne_zero : (quadMinus : QuadraticForm E (E × E)) ≠ 0 := by
  rw [ne_eq, quadForm_eq_zero_iff]; simp [quadMinus_def]

@[simp]
theorem quadParam_ne_zero (b : E) : quadParam b ≠ 0 := by
  rw [ne_eq, quadForm_eq_zero_iff]; simp [quadParam_def]

end CanonicalFormNonzero

/-! ### 2. Directed and Undirected Subspace Graphs -/

section SubspaceGraphs

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The directed graph $\Gamma(Q, V)$ on vertex set $E$ associated to a binary quadratic form $Q$ on
$E \times E$ and an $F$-subspace $V \subseteq E$, with directed edges $x \to y$ whenever $x \neq y$
and $Q(x, y) \in V$. -/
def quadDigraph (Q : QuadraticForm E (E × E)) (V : Submodule F E) : Digraph E where
  Adj x y := x ≠ y ∧ Q (x, y) ∈ V

theorem quadDigraph_def (Q : QuadraticForm E (E × E)) (V : Submodule F E) :
    quadDigraph Q V = ⟨fun x y ↦ x ≠ y ∧ Q (x, y) ∈ V⟩ := by unfold quadDigraph; rfl

@[simp, grind =]
theorem quadDigraph_adj (Q : QuadraticForm E (E × E)) (V : Submodule F E) (x y : E) :
    (quadDigraph Q V).Adj x y ↔ x ≠ y ∧ Q (x, y) ∈ V := by unfold quadDigraph; rfl

/-- The directed graph $\Gamma(Q, V)$ is undirected if for all $x, y \in E$, a directed edge
$x \to y$ implies a directed edge $y \to x$. -/
def IsUndirectedQuadDigraph (Q : QuadraticForm E (E × E)) (V : Submodule F E) : Prop :=
  ∀ ⦃x y : E⦄, (quadDigraph Q V).Adj x y → (quadDigraph Q V).Adj y x

theorem isUndirectedQuadDigraph_def (Q : QuadraticForm E (E × E)) (V : Submodule F E) :
    IsUndirectedQuadDigraph Q V =
      (∀ ⦃x y : E⦄, (quadDigraph Q V).Adj x y → (quadDigraph Q V).Adj y x) := by
  unfold IsUndirectedQuadDigraph; rfl

@[simp, grind =]
theorem isUndirectedQuadDigraph_iff (Q : QuadraticForm E (E × E)) (V : Submodule F E) :
    IsUndirectedQuadDigraph Q V ↔ ∀ ⦃x y : E⦄, x ≠ y → (Q (x, y) ∈ V ↔ Q (y, x) ∈ V) := by
  unfold IsUndirectedQuadDigraph
  refine ⟨fun h x y hxy ↦ ⟨fun hQ ↦ (h ⟨hxy, hQ⟩).2, fun hQ ↦ (h ⟨hxy.symm, hQ⟩).2⟩,
    fun h x y ⟨hxy, hQ⟩ ↦ ⟨hxy.symm, (h hxy).mp hQ⟩⟩

/-- When $\Gamma(Q, V)$ is undirected, `quadSimpleGraph Q V hSymm` is the corresponding simple graph
on vertex set $E$ with edges $\{x, y\}$ whenever $x \neq y$ and $Q(x, y) \in V$. -/
def quadSimpleGraph (Q : QuadraticForm E (E × E)) (V : Submodule F E)
    (hSymm : IsUndirectedQuadDigraph Q V) : SimpleGraph E where
  Adj x y := x ≠ y ∧ Q (x, y) ∈ V
  symm := ⟨fun _ _ h ↦ hSymm h⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem quadSimpleGraph_def (Q : QuadraticForm E (E × E)) (V : Submodule F E)
    (hSymm : IsUndirectedQuadDigraph Q V) :
    quadSimpleGraph Q V hSymm =
      { Adj := fun x y ↦ x ≠ y ∧ Q (x, y) ∈ V
        symm := ⟨fun _ _ h ↦ by unfold IsUndirectedQuadDigraph at hSymm; exact hSymm h⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  unfold quadSimpleGraph; rfl

@[simp, grind =]
theorem quadSimpleGraph_adj (Q : QuadraticForm E (E × E)) (V : Submodule F E)
    (hSymm : IsUndirectedQuadDigraph Q V) (x y : E) :
    (quadSimpleGraph Q V hSymm).Adj x y ↔ x ≠ y ∧ Q (x, y) ∈ V := by unfold quadSimpleGraph; rfl

/-- For every $F$-subspace $V \subseteq E$, the directed graph $\Gamma(Q_*, V)$ is undirected. -/
theorem isUndirectedQuadDigraph_quadStar (V : Submodule F E) :
    IsUndirectedQuadDigraph (quadStar : QuadraticForm E (E × E)) V :=
  fun _ _ ⟨hxy, h⟩ ↦ ⟨hxy.symm, by simpa [mul_comm] using h⟩

/-- For every $F$-subspace $V \subseteq E$, the directed graph $\Gamma(Q_+, V)$ is undirected. -/
theorem isUndirectedQuadDigraph_quadPlus (V : Submodule F E) :
    IsUndirectedQuadDigraph (quadPlus : QuadraticForm E (E × E)) V :=
  fun _ _ ⟨hxy, h⟩ ↦ ⟨hxy.symm, by simpa [add_comm] using h⟩

/-- For every $F$-subspace $V \subseteq E$, the directed graph $\Gamma(Q_-, V)$ is undirected. -/
theorem isUndirectedQuadDigraph_quadMinus (V : Submodule F E) :
    IsUndirectedQuadDigraph (quadMinus : QuadraticForm E (E × E)) V := by
  intro x y ⟨hxy, h⟩
  simp only [quadDigraph_adj, quadMinus_apply] at h ⊢
  exact ⟨hxy.symm, by simpa [neg_sub] using V.neg_mem h⟩

/-- For every $b \in E$ and every $F$-subspace $V \subseteq E$, the directed graph $\Gamma(Q_b, V)$
is undirected. -/
theorem isUndirectedQuadDigraph_quadParam (b : E) (V : Submodule F E) :
    IsUndirectedQuadDigraph (quadParam b) V := by
  intro x y ⟨hxy, h⟩
  simp only [quadDigraph_adj, quadParam_apply] at h ⊢
  refine ⟨hxy.symm, ?_⟩
  have heq : y ^ 2 + b * y * x + x ^ 2 = x ^ 2 + b * x * y + y ^ 2 := by ring
  rwa [heq]

/-- The simple graph $\Gamma(Q_*, V)$ on $E$ with adjacency $x \neq y \wedge x y \in V$. -/
def graphStar (V : Submodule F E) : SimpleGraph E :=
  quadSimpleGraph quadStar V (isUndirectedQuadDigraph_quadStar V)

theorem graphStar_def (V : Submodule F E) :
    graphStar V = quadSimpleGraph quadStar V (isUndirectedQuadDigraph_quadStar V) := by
  unfold graphStar; rfl

@[simp, grind =]
theorem graphStar_adj (V : Submodule F E) (x y : E) :
    (graphStar V).Adj x y ↔ x ≠ y ∧ x * y ∈ V := by simp [graphStar_def]

/-- The simple graph $\Gamma(Q_+, V)$ on $E$ with adjacency $x \neq y \wedge x^2 + y^2 \in V$. -/
def graphPlus (V : Submodule F E) : SimpleGraph E :=
  quadSimpleGraph quadPlus V (isUndirectedQuadDigraph_quadPlus V)

theorem graphPlus_def (V : Submodule F E) :
    graphPlus V = quadSimpleGraph quadPlus V (isUndirectedQuadDigraph_quadPlus V) := by
  unfold graphPlus; rfl

@[simp, grind =]
theorem graphPlus_adj (V : Submodule F E) (x y : E) :
    (graphPlus V).Adj x y ↔ x ≠ y ∧ x ^ 2 + y ^ 2 ∈ V := by simp [graphPlus_def]

/-- The simple graph $\Gamma(Q_-, V)$ on $E$ with adjacency $x \neq y \wedge x^2 - y^2 \in V$. -/
def graphMinus (V : Submodule F E) : SimpleGraph E :=
  quadSimpleGraph quadMinus V (isUndirectedQuadDigraph_quadMinus V)

theorem graphMinus_def (V : Submodule F E) :
    graphMinus V = quadSimpleGraph quadMinus V (isUndirectedQuadDigraph_quadMinus V) := by
  unfold graphMinus; rfl

@[simp, grind =]
theorem graphMinus_adj (V : Submodule F E) (x y : E) :
    (graphMinus V).Adj x y ↔ x ≠ y ∧ x ^ 2 - y ^ 2 ∈ V := by simp [graphMinus_def]

/-- The simple graph $\Gamma(Q_b, V)$ on $E$ with adjacency
$x \neq y \wedge x^2 + b x y + y^2 \in V$. -/
def graphParam (b : E) (V : Submodule F E) : SimpleGraph E :=
  quadSimpleGraph (quadParam b) V (isUndirectedQuadDigraph_quadParam b V)

theorem graphParam_def (b : E) (V : Submodule F E) :
    graphParam b V =
      quadSimpleGraph (quadParam b) V (isUndirectedQuadDigraph_quadParam b V) := by
  unfold graphParam; rfl

@[simp, grind =]
theorem graphParam_adj (b : E) (V : Submodule F E) (x y : E) :
    (graphParam b V).Adj x y ↔ x ≠ y ∧ x ^ 2 + b * x * y + y ^ 2 ∈ V := by simp [graphParam_def]

/-- When $V = \top$ is the full ambient field $E$, the directed graph $\Gamma(Q, \top)$ is
undirected for every binary quadratic form $Q$. -/
theorem isUndirectedQuadDigraph_top (Q : QuadraticForm E (E × E)) :
    IsUndirectedQuadDigraph Q (⊤ : Submodule F E) :=
  fun _ _ ⟨hxy, _⟩ ↦ ⟨hxy.symm, Submodule.mem_top⟩

/-- When $V = \top$ is the full ambient field $E$, the simple graph $\Gamma(Q, \top)$ is the
complete graph $\top$ on $E$, regardless of the quadratic form $Q$. -/
theorem quadSimpleGraph_top_eq_top (Q : QuadraticForm E (E × E))
    (hSymm : IsUndirectedQuadDigraph Q (⊤ : Submodule F E)) :
    quadSimpleGraph Q (⊤ : Submodule F E) hSymm = ⊤ := by ext x y; simp

@[simp]
theorem graphStar_top : graphStar (⊤ : Submodule F E) = ⊤ := by ext x y; simp

@[simp]
theorem graphPlus_top : graphPlus (⊤ : Submodule F E) = ⊤ := by ext x y; simp

@[simp]
theorem graphMinus_top : graphMinus (⊤ : Submodule F E) = ⊤ := by ext x y; simp

@[simp]
theorem graphParam_top (b : E) : graphParam b (⊤ : Submodule F E) = ⊤ := by ext x y; simp

/-- For every $F$-subspace $V \subseteq E$, the product graph $\Gamma(Q_*, V)$ is connected because
$0$ is adjacent to every nonzero element of $E$. -/
theorem connected_graphStar (V : Submodule F E) : (graphStar V).Connected :=
  SimpleGraph.Connected.of_isUniversal (v := (0 : E)) fun _ hy ↦
    (graphStar_adj V _ _).mpr ⟨hy, by simp [V.zero_mem]⟩

end SubspaceGraphs

/-! ### 3. Scalar Scaling and Canonical Form Classification -/

section Scaling

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Left-multiplication scaling $c V = \{c v : v \in V\}$ of an $F$-subspace $V \subseteq E$ by a
scalar $c \in E$. -/
def scaleSubmodule (c : E) (V : Submodule F E) : Submodule F E :=
  V.map (LinearMap.mulLeft F c)

theorem scaleSubmodule_def (c : E) (V : Submodule F E) :
    scaleSubmodule c V = V.map (LinearMap.mulLeft F c) := by unfold scaleSubmodule; rfl

/-- For $c \neq 0$, an element $x \in E$ belongs to $c V$ if and only if $c^{-1} x \in V$. -/
theorem mem_scaleSubmodule_iff {c : E} (hc : c ≠ 0) (V : Submodule F E) (x : E) :
    x ∈ scaleSubmodule c V ↔ c⁻¹ * x ∈ V := by
  rw [scaleSubmodule_def, Submodule.mem_map]
  refine ⟨?_, fun hx ↦ ⟨c⁻¹ * x, hx, ?_⟩⟩
  · rintro ⟨v, hv, rfl⟩
    simpa [LinearMap.mulLeft_apply, inv_mul_cancel_left₀ hc] using hv
  · simp [LinearMap.mulLeft_apply, mul_inv_cancel_left₀ hc]

@[simp]
theorem mul_mem_scaleSubmodule_iff {c : E} (hc : c ≠ 0) (V : Submodule F E) (x : E) :
    c * x ∈ scaleSubmodule c V ↔ x ∈ V := by
  rw [mem_scaleSubmodule_iff hc, inv_mul_cancel_left₀ hc]

/-- Scaling an $F$-subspace $V \subseteq E$ by a nonzero element $c \in E$ preserves its
$F$-dimension. -/
theorem finrank_scaleSubmodule {c : E} (hc : c ≠ 0) (V : Submodule F E) :
    Module.finrank F (scaleSubmodule c V) = Module.finrank F V :=
  LinearEquiv.finrank_eq (V.equivMapOfInjective (LinearMap.mulLeft F c)
    (mul_right_injective₀ hc)).symm

/-- Scaling a finite $F$-subspace $V \subseteq E$ by a nonzero element $c \in E$ preserves its
`Fintype` cardinality. -/
theorem card_scaleSubmodule {c : E} (hc : c ≠ 0) (V : Submodule F E)
    [Fintype V] [Fintype (scaleSubmodule c V)] :
    Fintype.card (scaleSubmodule c V) = Fintype.card V :=
  Fintype.card_congr (V.equivMapOfInjective (LinearMap.mulLeft F c)
    (mul_right_injective₀ hc)).toEquiv.symm

/-- Scaling a subspace $V \subseteq E$ by a nonzero element $c \in E$ preserves `Nat.card`. -/
theorem natCard_scaleSubmodule {c : E} (hc : c ≠ 0) (V : Submodule F E) :
    Nat.card (scaleSubmodule c V) = Nat.card V :=
  Nat.card_congr (V.equivMapOfInjective (LinearMap.mulLeft F c)
    (mul_right_injective₀ hc)).toEquiv.symm

/-- Simultaneously scaling a quadratic form $Q$ and a subspace $V$ by a nonzero scalar $c \in E$
leaves the directed adjacency relation of $\Gamma(Q, V)$ unchanged. -/
theorem quadDigraph_smul_scaleSubmodule_adj {c : E} (hc : c ≠ 0)
    (Q : QuadraticForm E (E × E)) (V : Submodule F E) :
    (quadDigraph (c • Q) (scaleSubmodule c V)).Adj = (quadDigraph Q V).Adj := by
  ext x y
  simp [quadDigraph_adj, smul_eq_mul, mul_mem_scaleSubmodule_iff hc]

@[simp]
theorem quadDigraph_smul_scaleSubmodule {c : E} (hc : c ≠ 0)
    (Q : QuadraticForm E (E × E)) (V : Submodule F E) :
    quadDigraph (c • Q) (scaleSubmodule c V) = quadDigraph Q V :=
  Digraph.ext_iff.mpr (quadDigraph_smul_scaleSubmodule_adj hc Q V)

theorem isUndirectedQuadDigraph_smul_scaleSubmodule_iff {c : E} (hc : c ≠ 0)
    (Q : QuadraticForm E (E × E)) (V : Submodule F E) :
    IsUndirectedQuadDigraph (c • Q) (scaleSubmodule c V) ↔ IsUndirectedQuadDigraph Q V := by
  simp [IsUndirectedQuadDigraph, quadDigraph_smul_scaleSubmodule hc]

/-- Simultaneously scaling $Q$ and $V$ by $c \neq 0$ yields the identical simple graph on $E$. -/
theorem quadSimpleGraph_smul_scaleSubmodule_eq {c : E} (hc : c ≠ 0)
    (Q : QuadraticForm E (E × E)) (V : Submodule F E)
    (hSymm : IsUndirectedQuadDigraph Q V)
    (hSymm' : IsUndirectedQuadDigraph (c • Q) (scaleSubmodule c V)) :
    quadSimpleGraph (c • Q) (scaleSubmodule c V) hSymm' = quadSimpleGraph Q V hSymm := by
  ext x y
  simp [quadSimpleGraph_adj, smul_eq_mul, mul_mem_scaleSubmodule_iff hc]

/-- The identity map on $E$ defines a canonical graph isomorphism
$\Gamma(Q, V) \simeq_g \Gamma(c Q, c V)$ for every nonzero scalar $c \in E$. -/
def quadSimpleGraphIsoScale {c : E} (hc : c ≠ 0)
    (Q : QuadraticForm E (E × E)) (V : Submodule F E)
    (hSymm : IsUndirectedQuadDigraph Q V)
    (hSymm' : IsUndirectedQuadDigraph (c • Q) (scaleSubmodule c V)) :
    quadSimpleGraph Q V hSymm ≃g quadSimpleGraph (c • Q) (scaleSubmodule c V) hSymm' where
  toEquiv := Equiv.refl E
  map_rel_iff' := by simp [quadSimpleGraph_adj, smul_eq_mul, mul_mem_scaleSubmodule_iff hc]

@[simp]
theorem quadSimpleGraphIsoScale_apply {c : E} (hc : c ≠ 0)
    (Q : QuadraticForm E (E × E)) (V : Submodule F E)
    (hSymm : IsUndirectedQuadDigraph Q V)
    (hSymm' : IsUndirectedQuadDigraph (c • Q) (scaleSubmodule c V)) (x : E) :
    quadSimpleGraphIsoScale hc Q V hSymm hSymm' x = x := by
  unfold quadSimpleGraphIsoScale; rfl

@[simp]
theorem quadSimpleGraphIsoScale_symm_apply {c : E} (hc : c ≠ 0)
    (Q : QuadraticForm E (E × E)) (V : Submodule F E)
    (hSymm : IsUndirectedQuadDigraph Q V)
    (hSymm' : IsUndirectedQuadDigraph (c • Q) (scaleSubmodule c V)) (x : E) :
    (quadSimpleGraphIsoScale hc Q V hSymm hSymm').symm x = x := by
  unfold quadSimpleGraphIsoScale; rfl

/-- Every nonzero binary quadratic form $Q(X, Y) = a X^2 + b X Y + c Y^2$ over a field $E$
satisfying $a = c$ or $(b = 0 \wedge a = -c \wedge a \neq 0)$ is a nonzero scalar multiple of one of
the four canonical forms $Q_*$, $Q_+$, $Q_-$, or $Q_{b'}$ with $b' \neq 0$. -/
theorem exists_smul_canonical_quadForm {Q : QuadraticForm E (E × E)} (hQ : Q ≠ 0)
    (hCoeff : quadFormCoeffA Q = quadFormCoeffC Q ∨
      (quadFormCoeffB Q = 0 ∧ quadFormCoeffA Q = -quadFormCoeffC Q ∧ quadFormCoeffA Q ≠ 0)) :
    ∃ c : E, c ≠ 0 ∧
      (Q = c • quadStar ∨ Q = c • quadPlus ∨ Q = c • quadMinus ∨
        ∃ b : E, b ≠ 0 ∧ Q = c • quadParam b) := by
  set a := quadFormCoeffA Q
  set b := quadFormCoeffB Q
  set c := quadFormCoeffC Q
  rcases hCoeff with hac | ⟨hb0, haneg, ha0⟩
  · by_cases ha0 : a = 0
    · have hc0 : c = 0 := hac.symm.trans ha0
      have hb0 : b ≠ 0 := fun hb ↦ hQ ((quadForm_eq_zero_iff Q).mpr ⟨ha0, hb, hc0⟩)
      refine ⟨b, hb0, Or.inl ?_⟩
      ext ⟨x, y⟩
      rw [quadForm_apply_eq]
      simp [a, b, c, ha0, hc0, smul_eq_mul]
      ring
    · by_cases hb0 : b = 0
      · refine ⟨a, ha0, Or.inr (Or.inl ?_)⟩
        ext ⟨x, y⟩
        rw [quadForm_apply_eq]
        simp [a, b, c, ← hac, hb0, smul_eq_mul]
        ring
      · refine ⟨a, ha0, Or.inr (Or.inr (Or.inr ⟨a⁻¹ * b, mul_ne_zero (inv_ne_zero ha0) hb0, ?_⟩))⟩
        ext ⟨x, y⟩
        rw [quadForm_apply_eq]
        simp only [a, b, c, ← hac, smul_apply, quadParam_apply, smul_eq_mul]
        have hab : a * (a⁻¹ * b * x * y) = b * x * y := by
          calc
            a * (a⁻¹ * b * x * y) = (a * a⁻¹) * (b * x * y) := by ring
            _ = b * x * y := by rw [mul_inv_cancel₀ ha0, one_mul]
        linear_combination -hab
  · refine ⟨a, ha0, Or.inr (Or.inr (Or.inl ?_))⟩
    ext ⟨x, y⟩
    rw [quadForm_apply_eq]
    have hc_eq : c = -a := by linear_combination haneg
    simp only [a, b, c, hb0, hc_eq, smul_apply, quadMinus_apply, smul_eq_mul]
    ring

end Scaling

/-! ### 4. Characterization of Universally Undirected Quadratic Forms -/

section UndirectedClassification

/-- Sufficient condition for $\Gamma(Q, V)$ to be undirected for every $F$-subspace $V \subseteq E$
over arbitrary fields $E / F$: either $a = c$, or $b = 0$ and $a = -c$. -/
theorem isUndirectedQuadDigraph_of_coeff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {Q : QuadraticForm E (E × E)}
    (hCoeff : quadFormCoeffA Q = quadFormCoeffC Q ∨
      (quadFormCoeffB Q = 0 ∧ quadFormCoeffA Q = -quadFormCoeffC Q))
    (V : Submodule F E) :
    IsUndirectedQuadDigraph Q V := by
  rw [isUndirectedQuadDigraph_iff]
  intro x y _
  rcases hCoeff with hac | ⟨hb0, haneg⟩
  · have hsymm : Q (x, y) = Q (y, x) := by
      rw [quadForm_apply_eq Q x y, quadForm_apply_eq Q y x, hac]; ring
    rw [hsymm]
  · have hskew : Q (x, y) = -Q (y, x) := by
      rw [quadForm_apply_eq Q x y, quadForm_apply_eq Q y x, hb0, haneg]; ring
    rw [hskew, V.neg_mem_iff]

private lemma coeff_of_forall_isUndirected_of_three_le_card {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] (hq3 : 3 ≤ Nat.card F) (hn : 2 ≤ Module.finrank F E)
    {Q : QuadraticForm E (E × E)} (hQ : Q ≠ 0)
    (hAll : ∀ V : Submodule F E, IsUndirectedQuadDigraph Q V) :
    quadFormCoeffA Q = quadFormCoeffC Q ∨
      (quadFormCoeffB Q = 0 ∧ quadFormCoeffA Q = -quadFormCoeffC Q ∧ quadFormCoeffA Q ≠ 0) := by
  classical
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card] at hq3
  set a := quadFormCoeffA Q
  set b := quadFormCoeffB Q
  set c := quadFormCoeffC Q
  let S : Finset E := Finset.univ.erase 1
  have hS_card : S.card = Fintype.card E - 1 := by simp [S, Finset.card_erase_of_mem]
  have h_rel : ∀ v ∈ S, ∃ μ : F, Q (v, 1) = algebraMap F E μ * Q (1, v) := fun v hv ↦ by
    have hv1 : (1 : E) ≠ v := (Finset.mem_erase.mp hv).1.symm
    let U : Submodule F E := Submodule.span F {Q (1, v)}
    have hv1_mem : Q (v, 1) ∈ U := ((isUndirectedQuadDigraph_iff Q U).mp (hAll U) hv1).mp
      (Submodule.subset_span (Set.mem_singleton _))
    rcases Submodule.mem_span_singleton.mp hv1_mem with ⟨μ, hμ⟩
    exact ⟨μ, by rw [← hμ, Algebra.smul_def]⟩
  let f : E → F := fun v ↦ if hv : v ∈ S then (h_rel v hv).choose else 0
  have hf_spec : ∀ v ∈ S, Q (v, 1) = algebraMap F E (f v) * Q (1, v) := fun v hv ↦ by
    simp only [f, dite_eq_left hv]; exact (h_rel v hv).choose_spec
  have hmul_lt : (Finset.univ : Finset F).card * 2 < S.card := by
    rw [Finset.card_univ, hS_card, Module.card_eq_pow_finrank (K := F) (V := E)]
    have hpow : Fintype.card F ^ 2 ≤ Fintype.card F ^ Module.finrank F E :=
      Nat.pow_le_pow_right (by omega) hn
    have h3q : Fintype.card F * 2 + 1 < Fintype.card F ^ 2 := by nlinarith
    omega
  obtain ⟨μ, -, hfiber⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := f) (s := S) (t := Finset.univ) (n := 2) (fun _ _ ↦ Finset.mem_univ _) hmul_lt
  let μE : E := algebraMap F E μ
  let P : Polynomial E :=
    Polynomial.C (a - μE * c) * Polynomial.X ^ 2 +
      Polynomial.C (b * (1 - μE)) * Polynomial.X + Polynomial.C (c - μE * a)
  have hP_eval : ∀ y : E, P.eval y = Q (y, 1) - μE * Q (1, y) := fun y ↦ by
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, quadForm_apply_eq Q y 1, quadForm_apply_eq Q 1 y]
    simp only [a, b, c]; ring
  have hP_zero : P = 0 := by
    by_contra hP0
    have hdeg : P.natDegree ≤ 2 := by dsimp only [P]; compute_degree!
    have hroots : {v ∈ S | f v = μ}.card ≤ P.natDegree := by
      refine Polynomial.card_le_degree_of_subset_roots fun v hv ↦ ?_
      obtain ⟨hvS, hfv⟩ := Finset.mem_filter.mp hv
      rw [Polynomial.mem_roots hP0, Polynomial.IsRoot.def, hP_eval, sub_eq_zero]
      simpa [μE, hfv] using hf_spec v hvS
    omega
  have hc2 : P.coeff 2 = 0 := by rw [hP_zero, Polynomial.coeff_zero]
  have hc1 : P.coeff 1 = 0 := by rw [hP_zero, Polynomial.coeff_zero]
  have hc0 : P.coeff 0 = 0 := by rw [hP_zero, Polynomial.coeff_zero]
  have h_amc : a - μE * c = 0 := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C] at hc2; simpa using hc2
  have h_b1m : b * (1 - μE) = 0 := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C] at hc1; simpa using hc1
  have h_cma : c - μE * a = 0 := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C] at hc0; simpa using hc0
  have ha_eq : a = μE * c := sub_eq_zero.mp h_amc
  have hc_eq : c = μE * a := sub_eq_zero.mp h_cma
  by_cases hμ0 : μE = 0
  · rw [hμ0, zero_mul] at ha_eq hc_eq; rw [hμ0, sub_zero, mul_one] at h_b1m
    exact absurd ((quadForm_eq_zero_iff Q).mpr ⟨ha_eq, h_b1m, hc_eq⟩) hQ
  · by_cases hμ1 : μE = 1
    · rw [hμ1, one_mul] at ha_eq; exact Or.inl ha_eq
    · have hb0 : b = 0 := (mul_eq_zero.mp h_b1m).resolve_right (sub_ne_zero.mpr (Ne.symm hμ1))
      have hc_ne : c ≠ 0 := fun hc0' ↦ by
        rw [hc0', mul_zero] at ha_eq
        exact hQ ((quadForm_eq_zero_iff Q).mpr ⟨ha_eq, hb0, hc0'⟩)
      have hμ_sq : μE ^ 2 = 1 := by
        have hsq : c = μE ^ 2 * c := by
          calc c = μE * a := hc_eq
          _ = μE * (μE * c) := by rw [ha_eq]
          _ = μE ^ 2 * c := by ring
        exact mul_right_cancel₀ hc_ne (by linear_combination -hsq)
      have hμ_neg1 : μE = -1 := (sq_eq_one_iff.mp hμ_sq).resolve_left hμ1
      rw [hμ_neg1, neg_one_mul] at ha_eq
      exact Or.inr ⟨hb0, ha_eq, by simpa [ha_eq] using hc_ne⟩

/-- Over a finite field extension $E / F$ of degree $[E : F] \ge 2$, the directed graph
$\Gamma(Q, V)$ of a nonzero binary quadratic form $Q(X, Y) = a X^2 + b X Y + c Y^2$ is undirected
for every $F$-subspace $V \subseteq E$ if and only if $a = c$ or $(b = 0, a = -c, a \neq 0)$. This
holds in every characteristic, including characteristic $2$. -/
theorem isUndirectedQuadDigraph_forall_iff {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] (hn : 2 ≤ Module.finrank F E)
    {Q : QuadraticForm E (E × E)} (hQ : Q ≠ 0) :
    (∀ V : Submodule F E, IsUndirectedQuadDigraph Q V) ↔
      quadFormCoeffA Q = quadFormCoeffC Q ∨
        (quadFormCoeffB Q = 0 ∧ quadFormCoeffA Q = -quadFormCoeffC Q ∧ quadFormCoeffA Q ≠ 0) := by
  refine ⟨fun hAll ↦ ?_, fun hCoeff V ↦ ?_⟩
  · have hq_gt_one : 1 < Nat.card F := Finite.one_lt_card
    by_cases hq2 : Nat.card F = 2
    · classical
      let _ := Fintype.ofFinite F
      rw [Nat.card_eq_fintype_card] at hq2
      set a := quadFormCoeffA Q
      set c := quadFormCoeffC Q
      have hF01 : ∀ r : F, r = 0 ∨ r = 1 := fun r ↦ by
        by_contra! hr
        have hc3 : ({0, 1, r} : Finset F).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [zero_ne_one, hr.1.symm]),
            Finset.card_insert_of_notMem (by simp [hr.2.symm]), Finset.card_singleton]
        have hle : ({0, 1, r} : Finset F).card ≤ Fintype.card F :=
          Finset.card_le_univ ({0, 1, r} : Finset F)
        omega
      have hbot := (isUndirectedQuadDigraph_iff Q (⊥ : Submodule F E)).mp (hAll ⊥) one_ne_zero
      have hac_zero : a = 0 ↔ c = 0 := by
        simpa [a, c, quadFormCoeffA_def, quadFormCoeffC_def] using hbot
      by_cases ha0 : a = 0
      · exact Or.inl (ha0.trans (hac_zero.mp ha0).symm)
      · have hc0 : c ≠ 0 := fun hc ↦ ha0 (hac_zero.mpr hc)
        let Vₐ : Submodule F E := Submodule.span F {a}
        have hc_mem : c ∈ Vₐ := ((isUndirectedQuadDigraph_iff Q Vₐ).mp (hAll Vₐ) one_ne_zero).mp
          (Submodule.subset_span (Set.mem_singleton a))
        rcases Submodule.mem_span_singleton.mp hc_mem with ⟨r, hr⟩
        rcases hF01 r with rfl | rfl
        · simp only [zero_smul] at hr; exact absurd hr.symm hc0
        · simp only [one_smul] at hr; exact Or.inl hr
    · exact coeff_of_forall_isUndirected_of_three_le_card (by omega) hn hQ hAll
  · rcases hCoeff with hac | ⟨hb0, haneg, _⟩
    · exact isUndirectedQuadDigraph_of_coeff (Or.inl hac) V
    · exact isUndirectedQuadDigraph_of_coeff (Or.inr ⟨hb0, haneg⟩) V

/-- Odd-characteristic classification of universally undirected quadratic subspace graphs: over a
finite field extension $E / F$ of odd characteristic and degree $[E : F] \ge 2$, the directed graph
$\Gamma(Q, V)$ of a nonzero binary quadratic form $Q$ is undirected for every $F$-subspace
$V \subseteq E$ if and only if $a = c$ or $(b = 0, a = -c, a \neq 0)$. -/
theorem thm_first {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hchar : ringChar E ≠ 2) (hn : 2 ≤ Module.finrank F E)
    {Q : QuadraticForm E (E × E)} (hQ : Q ≠ 0) :
    (∀ V : Submodule F E, IsUndirectedQuadDigraph Q V) ↔
      quadFormCoeffA Q = quadFormCoeffC Q ∨
        (quadFormCoeffB Q = 0 ∧ quadFormCoeffA Q = -quadFormCoeffC Q ∧ quadFormCoeffA Q ≠ 0) := by
  refine ⟨fun hAll ↦ ?_, fun hCoeff V ↦ ?_⟩
  · classical
    let _ := Fintype.ofFinite F
    have hq3 : 3 ≤ Nat.card F := by
      rw [Nat.card_eq_fintype_card]
      have h2F : (2 : F) ≠ 0 := fun h20 ↦ Ring.two_ne_zero hchar <| by
        have := congrArg (algebraMap F E) h20
        rwa [map_ofNat, map_zero] at this
      have h12 : (1 : F) ≠ 2 := fun h12 ↦ one_ne_zero (by linear_combination -h12)
      have hc3 : ({0, 1, (2 : F)} : Finset F).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [zero_ne_one, h2F.symm]),
          Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
      exact hc3 ▸ Finset.card_le_univ ({0, 1, (2 : F)} : Finset F)
    exact coeff_of_forall_isUndirected_of_three_le_card hq3 hn hQ hAll
  · rcases hCoeff with hac | ⟨hb0, haneg, _⟩
    · exact isUndirectedQuadDigraph_of_coeff (Or.inl hac) V
    · exact isUndirectedQuadDigraph_of_coeff (Or.inr ⟨hb0, haneg⟩) V

/-- In characteristic $2$, $-c = c$, so for any finite field extension $E / F$ of degree
$[E : F] \ge 2$ and any nonzero binary quadratic form $Q$ on $E \times E$, $\Gamma(Q, V)$ is
undirected for every $F$-subspace $V \subseteq E$ if and only if $a = c$. -/
theorem isUndirectedQuadDigraph_forall_iff_of_char_two {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] [CharP E 2] (hn : 2 ≤ Module.finrank F E)
    {Q : QuadraticForm E (E × E)} (hQ : Q ≠ 0) :
    (∀ V : Submodule F E, IsUndirectedQuadDigraph Q V) ↔
      quadFormCoeffA Q = quadFormCoeffC Q := by
  rw [isUndirectedQuadDigraph_forall_iff hn hQ]
  refine ⟨?_, Or.inl⟩
  rintro (hac | ⟨-, haneg, -⟩)
  · exact hac
  · rwa [CharTwo.neg_eq] at haneg

/-- Sharpness witness for the standing hypothesis $2 \le \dim_F E$ in
`isUndirectedQuadDigraph_forall_iff`: over $F = E = \mathbb{Z}/3\mathbb{Z}$ ($\dim_F E = 1$), the
binary quadratic form $Q(X, Y) = X^2 + X Y - Y^2$ is nonzero with $a \neq c$ and $b \neq 0$, yet
$\Gamma(Q, V)$ is undirected for every $\mathbb{F}_3$-subspace $V \subseteq \mathbb{F}_3$. -/
theorem isUndirectedQuadDigraph_zmod_three_counterexample :
    let Q : QuadraticForm (ZMod 3) (ZMod 3 × ZMod 3) := mkBinaryQuadForm 1 1 (-1)
    Module.finrank (ZMod 3) (ZMod 3) = 1 ∧
      ringChar (ZMod 3) ≠ 2 ∧
      Q ≠ 0 ∧
      quadFormCoeffA Q ≠ quadFormCoeffC Q ∧
      quadFormCoeffB Q ≠ 0 ∧
      ∀ V : Submodule (ZMod 3) (ZMod 3), IsUndirectedQuadDigraph Q V := by
  refine ⟨Module.finrank_self (ZMod 3), ?_, ?_, ?_, ?_, ?_⟩
  · rw [ZMod.ringChar_zmod_n 3]; decide
  · rw [ne_eq, quadForm_eq_zero_iff]; simp
  · simp only [quadFormCoeffA_mkBinaryQuadForm, quadFormCoeffC_mkBinaryQuadForm]; decide
  · simp only [quadFormCoeffB_mkBinaryQuadForm]; decide
  · intro V
    rcases eq_bot_or_eq_top V with rfl | rfl
    · rw [isUndirectedQuadDigraph_iff]
      intro x y hxy
      simp only [Submodule.mem_bot, mkBinaryQuadForm_apply]
      revert x y hxy
      decide
    · exact isUndirectedQuadDigraph_top _

end UndirectedClassification

/-! ### 5. Degree Bounds and Trivial Clique Bounds -/

section DegreeAndCliqueBounds

private lemma card_filter_quad_eq_le_two {E : Type*} [Field E] [DecidableEq E]
    (a₂ a₁ a₀ : E) (ha₂ : a₂ ≠ 0) (T : Finset E) :
    #{y ∈ T | a₂ * y ^ 2 + a₁ * y + a₀ = 0} ≤ 2 := by
  let P : Polynomial E :=
    Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
  have hP0 : P ≠ 0 := by
    intro h
    have hc : P.coeff 2 = 0 := by rw [h, Polynomial.coeff_zero]
    have ha₂0 : a₂ = 0 := by
      simpa [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] using hc
    exact ha₂ ha₂0
  have hdeg : P.natDegree ≤ 2 := by dsimp only [P]; compute_degree!
  refine (Polynomial.card_le_degree_of_subset_roots (p := P) fun y hy ↦ ?_).trans hdeg
  have hy' := Finset.mem_filter.mp hy
  rw [Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
  simpa [P] using hy'.2

private lemma card_filter_quad_mem_le_two_mul_card {F E : Type*} [Field F] [Field E]
    [Algebra F E] {Q : QuadraticForm E (E × E)}
    (hc : quadFormCoeffC Q ≠ 0) (V : Submodule F E) [Fintype V] (x : E) (T : Finset E)
    (hmaps : ∀ y ∈ T, Q (x, y) ∈ V) :
    #T ≤ 2 * Fintype.card V := by
  classical
  let Vfin : Finset E := V.carrier.toFinset
  have hVfin_card : #Vfin = Fintype.card V := Set.toFinset_card V.carrier
  have hfib : ∀ v ∈ Vfin, #{y ∈ T | Q (x, y) = v} ≤ 2 := by
    intro v _
    have hrew : {y ∈ T | Q (x, y) = v} =
        {y ∈ T | quadFormCoeffC Q * y ^ 2 + (quadFormCoeffB Q * x) * y +
          (quadFormCoeffA Q * x ^ 2 - v) = 0} := by
      ext y
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      rw [quadForm_apply_eq Q x y, ← sub_eq_zero]
      exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    rw [hrew]
    exact card_filter_quad_eq_le_two _ _ _ hc T
  have hmaps' : ∀ y ∈ T, Q (x, y) ∈ Vfin := fun y hy ↦ Set.mem_toFinset.mpr (hmaps y hy)
  calc
    #T = ∑ v ∈ Vfin, #{y ∈ T | Q (x, y) = v} := Finset.card_eq_sum_card_fiberwise hmaps'
    _ ≤ ∑ _v ∈ Vfin, 2 := Finset.sum_le_sum hfib
    _ = #Vfin * 2 := by simp
    _ = 2 * Fintype.card V := by rw [hVfin_card, mul_comm]

private lemma natCard_neighborSet_le_of_coeffC_ne_zero {F E : Type*} [Field F] [Field E]
    [Finite E] [Algebra F E] {Q : QuadraticForm E (E × E)} {V : Submodule F E}
    (hSymm : IsUndirectedQuadDigraph Q V) (hc : quadFormCoeffC Q ≠ 0)
    [Fintype V] (x : E) :
    Nat.card ((quadSimpleGraph Q V hSymm).neighborSet x) ≤ 2 * Fintype.card V := by
  classical
  let _ := Fintype.ofFinite E
  let G := quadSimpleGraph Q V hSymm
  let N : Finset E := (G.neighborSet x).toFinset
  have hN_card : Nat.card (G.neighborSet x) = #N := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  rw [hN_card]
  refine card_filter_quad_mem_le_two_mul_card hc V x N fun y hy ↦ ?_
  exact ((quadSimpleGraph_adj Q V hSymm x y).mp (Set.mem_toFinset.mp hy)).2

private lemma cliqueNum_le_of_natCard_neighborSet_le {E : Type*} [Finite E]
    (G : SimpleGraph E) {k : ℕ} (hdeg : ∀ x : E, Nat.card (G.neighborSet x) ≤ k) :
    G.cliqueNum ≤ k + 1 := by
  classical
  let _ := Fintype.ofFinite E
  obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [← hS.card_eq, Finset.card_empty]; exact Nat.zero_le _
  · have hsub : S.erase x ⊆ (G.neighborSet x).toFinset := by
      intro y hy
      obtain ⟨hyx, hyS⟩ := Finset.mem_erase.mp hy
      rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet]
      exact hS.isClique hx hyS hyx.symm
    have herase : #(S.erase x) ≤ Nat.card (G.neighborSet x) := by
      calc
        #(S.erase x) ≤ #(G.neighborSet x).toFinset := Finset.card_le_card hsub
        _ = Fintype.card (G.neighborSet x) := Set.toFinset_card _
        _ = Nat.card (G.neighborSet x) := Nat.card_eq_fintype_card.symm
    have hcard : #S = #(S.erase x) + 1 := (Finset.card_erase_add_one hx).symm
    rw [← hS.card_eq, hcard]
    exact Nat.add_le_add_right (herase.trans (hdeg x)) 1

section FiniteAmbient

variable {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]

/-- Every vertex in $\Gamma(Q_+, V)$ has at most $2 \# V$ neighbors. -/
theorem natCard_neighborSet_graphPlus_le (V : Submodule F E) [Fintype V] (x : E) :
    Nat.card ((graphPlus V).neighborSet x) ≤ 2 * Fintype.card V := by
  rw [graphPlus_def]
  exact natCard_neighborSet_le_of_coeffC_ne_zero (isUndirectedQuadDigraph_quadPlus V)
    (by simp [quadPlus_def]) x

/-- Every vertex in $\Gamma(Q_-, V)$ has at most $2 \# V$ neighbors. -/
theorem natCard_neighborSet_graphMinus_le (V : Submodule F E) [Fintype V] (x : E) :
    Nat.card ((graphMinus V).neighborSet x) ≤ 2 * Fintype.card V := by
  rw [graphMinus_def]
  exact natCard_neighborSet_le_of_coeffC_ne_zero (isUndirectedQuadDigraph_quadMinus V)
    (by simp [quadMinus_def]) x

/-- Every vertex in $\Gamma(Q_b, V)$ has at most $2 \# V$ neighbors. -/
theorem natCard_neighborSet_graphParam_le (b : E) (V : Submodule F E) [Fintype V] (x : E) :
    Nat.card ((graphParam b V).neighborSet x) ≤ 2 * Fintype.card V := by
  rw [graphParam_def]
  exact natCard_neighborSet_le_of_coeffC_ne_zero (isUndirectedQuadDigraph_quadParam b V)
    (by simp [quadParam_def]) x

/-- Unconditional degree-based upper bound $\omega(Q_+, V) \le 2 \# V + 1$ valid in every
characteristic and for every $F$-subspace $V \subseteq E$. -/
theorem cliqueNum_graphPlus_le_two_mul_card_add_one (V : Submodule F E) [Fintype V] :
    (graphPlus V).cliqueNum ≤ 2 * Fintype.card V + 1 :=
  cliqueNum_le_of_natCard_neighborSet_le (graphPlus V) (natCard_neighborSet_graphPlus_le V)

/-- Unconditional degree-based upper bound $\omega(Q_-, V) \le 2 \# V + 1$ valid in every
characteristic and for every $F$-subspace $V \subseteq E$. -/
theorem cliqueNum_graphMinus_le_two_mul_card_add_one (V : Submodule F E) [Fintype V] :
    (graphMinus V).cliqueNum ≤ 2 * Fintype.card V + 1 :=
  cliqueNum_le_of_natCard_neighborSet_le (graphMinus V) (natCard_neighborSet_graphMinus_le V)

/-- Unconditional degree-based upper bound $\omega(Q_b, V) \le 2 \# V + 1$ valid in every
characteristic and for every $F$-subspace $V \subseteq E$. -/
theorem cliqueNum_graphParam_le_two_mul_card_add_one (b : E) (V : Submodule F E) [Fintype V] :
    (graphParam b V).cliqueNum ≤ 2 * Fintype.card V + 1 :=
  cliqueNum_le_of_natCard_neighborSet_le (graphParam b V) (natCard_neighborSet_graphParam_le b V)

/-- In odd characteristic, $\omega(Q_+, V) \le 2 \# V$ for every $F$-subspace $V \subseteq E$: if a
clique $S$ had $2 \# V + 1 \ge 3$ vertices, then for any distinct $x, y, z \in S$ we have
$2 x^2 = (x^2 + y^2) + (x^2 + z^2) - (y^2 + z^2) \in V$, hence $x^2 \in V$ for all $x \in S$, which
bounds $\# S \le 2 \# V$. -/
theorem cliqueNum_graphPlus_le_two_mul_card (hchar : ringChar E ≠ 2)
    (V : Submodule F E) [Fintype V] :
    (graphPlus V).cliqueNum ≤ 2 * Fintype.card V := by
  classical
  have h2 : (2 : E) ≠ 0 := Ring.two_ne_zero hchar
  obtain ⟨S, hS⟩ := (graphPlus V).exists_isNClique_cliqueNum
  by_contra! hgt
  have hle : (graphPlus V).cliqueNum ≤ 2 * Fintype.card V + 1 :=
    cliqueNum_graphPlus_le_two_mul_card_add_one V
  have hScard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨0⟩
  have hS3 : 3 ≤ #S := by rw [hS.card_eq]; omega
  have hx_sq : ∀ x ∈ S, x ^ 2 ∈ V := by
    intro x hx
    have herase1 : 2 ≤ #(S.erase x) := by
      have := Finset.card_erase_add_one hx
      omega
    obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp (by omega : 1 < #(S.erase x))
    obtain ⟨hyx, hyS⟩ := Finset.mem_erase.mp hy
    obtain ⟨hzx, hzS⟩ := Finset.mem_erase.mp hz
    have hxy := ((graphPlus_adj V x y).mp (hS.isClique hx hyS hyx.symm)).2
    have hxz := ((graphPlus_adj V x z).mp (hS.isClique hx hzS hzx.symm)).2
    have hyz' := ((graphPlus_adj V y z).mp (hS.isClique hyS hzS hyz)).2
    have h2x : 2 * x ^ 2 ∈ V := by
      have heq : 2 * x ^ 2 = (x ^ 2 + y ^ 2) + (x ^ 2 + z ^ 2) - (y ^ 2 + z ^ 2) := by ring
      rw [heq]
      exact V.sub_mem (V.add_mem hxy hxz) hyz'
    have h2F : (2 : F) ≠ 0 := fun h20 ↦ h2 <| by
      have := congrArg (algebraMap F E) h20
      rwa [map_ofNat, map_zero] at this
    have hsmul : (2 : F)⁻¹ • (2 * x ^ 2) ∈ V := V.smul_mem (2 : F)⁻¹ h2x
    rw [Algebra.smul_def, map_inv₀, map_ofNat] at hsmul
    rwa [inv_mul_cancel_left₀ h2] at hsmul
  have hbound : #S ≤ 2 * Fintype.card V :=
    card_filter_quad_mem_le_two_mul_card (Q := quadPlus) (by simp [quadPlus_def]) V 0 S
      fun y hy ↦ by simpa using hx_sq y hy
  rw [hS.card_eq] at hbound
  exact hgt.not_ge hbound

/-- `Nat.card` form of `natCard_neighborSet_graphPlus_le` without a `Fintype V` binder. -/
theorem natCard_neighborSet_graphPlus_le_natCard (V : Submodule F E) (x : E) :
    Nat.card ((graphPlus V).neighborSet x) ≤ 2 * Nat.card V := by
  let _ := Fintype.ofFinite V
  simpa only [Nat.card_eq_fintype_card (α := V)] using natCard_neighborSet_graphPlus_le V x

/-- `Nat.card` form of `natCard_neighborSet_graphMinus_le` without a `Fintype V` binder. -/
theorem natCard_neighborSet_graphMinus_le_natCard (V : Submodule F E) (x : E) :
    Nat.card ((graphMinus V).neighborSet x) ≤ 2 * Nat.card V := by
  let _ := Fintype.ofFinite V
  simpa only [Nat.card_eq_fintype_card (α := V)] using natCard_neighborSet_graphMinus_le V x

/-- `Nat.card` form of `natCard_neighborSet_graphParam_le` without a `Fintype V` binder. -/
theorem natCard_neighborSet_graphParam_le_natCard (b : E) (V : Submodule F E) (x : E) :
    Nat.card ((graphParam b V).neighborSet x) ≤ 2 * Nat.card V := by
  let _ := Fintype.ofFinite V
  simpa only [Nat.card_eq_fintype_card (α := V)] using natCard_neighborSet_graphParam_le b V x

/-- `Nat.card` form of `cliqueNum_graphPlus_le_two_mul_card` without a `Fintype V` binder. -/
theorem cliqueNum_graphPlus_le_two_mul_natCard (hchar : ringChar E ≠ 2) (V : Submodule F E) :
    (graphPlus V).cliqueNum ≤ 2 * Nat.card V := by
  let _ := Fintype.ofFinite V
  simpa only [Nat.card_eq_fintype_card] using cliqueNum_graphPlus_le_two_mul_card hchar V

end FiniteAmbient

section MinusCliqueBound

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- For every finite $F$-subspace $V \subseteq E$ (in any characteristic), $\omega(Q_-, V) \le
2 \# V$: for any nonempty clique $S$ and $x_0 \in S$, every $y \in S$ satisfies
$x_0^2 - y^2 \in V$, and for each $v \in V$ the equation $x_0^2 - y^2 = v$ has at most $2$
solutions in $E$. -/
theorem cliqueNum_graphMinus_le_two_mul_card (V : Submodule F E) [Fintype V] :
    (graphMinus V).cliqueNum ≤ 2 * Fintype.card V := by
  classical
  by_cases hBdd : BddAbove {n | ∃ s, (graphMinus V).IsNClique n s}
  · obtain ⟨S, hS⟩ := Nat.sSup_mem ⟨0, by simp⟩ hBdd
    change (graphMinus V).IsNClique (graphMinus V).cliqueNum S at hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · rw [← hS.card_eq, Finset.card_empty]; exact Nat.zero_le _
    · rw [← hS.card_eq]
      refine card_filter_quad_mem_le_two_mul_card (Q := quadMinus) (by simp [quadMinus_def])
        V x₀ S fun y hy ↦ ?_
      by_cases hyx : x₀ = y
      · subst hyx; simp [V.zero_mem]
      · rw [quadMinus_apply]
        exact ((graphMinus_adj V x₀ y).mp (hS.isClique hx₀ hy hyx)).2
  · simp [SimpleGraph.cliqueNum, hBdd]

/-- `Nat.card` form of `cliqueNum_graphMinus_le_two_mul_card` over a finite field $E$ without a
`Fintype V` binder. -/
theorem cliqueNum_graphMinus_le_two_mul_natCard [Finite E] (V : Submodule F E) :
    (graphMinus V).cliqueNum ≤ 2 * Nat.card V := by
  let _ := Fintype.ofFinite V
  simpa only [Nat.card_eq_fintype_card] using cliqueNum_graphMinus_le_two_mul_card V

end MinusCliqueBound

section ParamCliqueBound

variable {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]

/-- For every nonzero $F$-subspace $V \subseteq E$ ($V \neq \bot$) and every $b \in E$, the clique
number of $\Gamma(Q_b, V)$ satisfies $\omega(Q_b, V) \le 2 \# V$ (in every characteristic). -/
theorem cliqueNum_graphParam_le_two_mul_card (b : E) {V : Submodule F E} [Fintype V]
    (hV0 : V ≠ ⊥) :
    (graphParam b V).cliqueNum ≤ 2 * Fintype.card V := by
  classical
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite E
  obtain ⟨S, hS⟩ := (graphParam b V).exists_isNClique_cliqueNum
  by_contra! hgt
  have hle : (graphParam b V).cliqueNum ≤ 2 * Fintype.card V + 1 :=
    cliqueNum_graphParam_le_two_mul_card_add_one b V
  have hcard_eq : #S = 2 * Fintype.card V + 1 := by
    have := hS.card_eq; omega
  have hV_nontriv : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV0
  have hV_card_ge_two : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hS3 : 3 ≤ #S := by omega
  have hnsmul_zero : ∀ u : E, (Fintype.card V) • u = 0 := by
    intro u
    have hpos : 0 < Module.finrank F V := Module.finrank_pos
    rw [Module.card_eq_pow_finrank (K := F) (V := V), nsmul_eq_mul, Nat.cast_pow]
    have hq : ((Fintype.card F : ℕ) : E) = 0 := by
      rw [← map_natCast (algebraMap F E), FiniteField.cast_card_eq_zero, map_zero]
    rw [hq, zero_pow hpos.ne', zero_mul]
  let Vfin : Finset E := V.carrier.toFinset
  have hVfin_card : #Vfin = Fintype.card V := Set.toFinset_card V.carrier
  have hsum_erase_zero : ∀ x ∈ S, ∑ y ∈ S.erase x, y = 0 := by
    intro x hx
    let T := S.erase x
    have hT_card : #T = 2 * #Vfin := by
      have h1 : #T + 1 = #S := Finset.card_erase_add_one hx
      omega
    have hmaps : ∀ y ∈ T, quadParam b (x, y) ∈ Vfin := by
      intro y hy
      obtain ⟨hyx, hyS⟩ := Finset.mem_erase.mp hy
      rw [Set.mem_toFinset, Submodule.mem_carrier, quadParam_apply]
      exact ((graphParam_adj b V x y).mp (hS.isClique hx hyS hyx.symm)).2
    have hfib_le : ∀ v ∈ Vfin, #{y ∈ T | quadParam b (x, y) = v} ≤ 2 := by
      intro v _
      have hrew : {y ∈ T | quadParam b (x, y) = v} =
          {y ∈ T | (1 : E) * y ^ 2 + (b * x) * y + (x ^ 2 - v) = 0} := by
        ext y
        simp only [Finset.mem_filter, quadParam_apply, and_congr_right_iff]
        intro _
        rw [← sub_eq_zero]
        exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
      rw [hrew]
      exact card_filter_quad_eq_le_two 1 (b * x) (x ^ 2 - v) one_ne_zero T
    have hfib_sum : ∑ v ∈ Vfin, #{y ∈ T | quadParam b (x, y) = v} = ∑ _v ∈ Vfin, 2 := by
      rw [← Finset.card_eq_sum_card_fiberwise hmaps, hT_card]
      simp [mul_comm]
    have hfib_eq : ∀ v ∈ Vfin, #{y ∈ T | quadParam b (x, y) = v} = 2 :=
      (Finset.sum_eq_sum_iff_of_le hfib_le).mp hfib_sum
    have hfib_vieta : ∀ v ∈ Vfin, ∑ y ∈ T with quadParam b (x, y) = v, y = -(b * x) := by
      intro v hv
      obtain ⟨y₁, y₂, hy₁₂, hpair⟩ := Finset.card_eq_two.mp (hfib_eq v hv)
      have hy₁_mem : y₁ ∈ {y ∈ T | quadParam b (x, y) = v} := by rw [hpair]; simp
      have hy₂_mem : y₂ ∈ {y ∈ T | quadParam b (x, y) = v} := by rw [hpair]; simp
      have hq₁ : x ^ 2 + b * x * y₁ + y₁ ^ 2 = v := by
        simpa [quadParam_apply] using (Finset.mem_filter.mp hy₁_mem).2
      have hq₂ : x ^ 2 + b * x * y₂ + y₂ ^ 2 = v := by
        simpa [quadParam_apply] using (Finset.mem_filter.mp hy₂_mem).2
      have hdiff : (y₁ - y₂) * (y₁ + y₂ + b * x) = 0 := by linear_combination hq₁ - hq₂
      have hsum_pair : y₁ + y₂ + b * x = 0 :=
        (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hy₁₂)
      rw [hpair, Finset.sum_pair hy₁₂]
      linear_combination hsum_pair
    calc
      ∑ y ∈ T, y = ∑ v ∈ Vfin, ∑ y ∈ T with quadParam b (x, y) = v, y :=
        (Finset.sum_fiberwise_of_maps_to hmaps id).symm
      _ = ∑ _v ∈ Vfin, -(b * x) := Finset.sum_congr rfl hfib_vieta
      _ = #Vfin • -(b * x) := Finset.sum_const _
      _ = 0 := by rw [hVfin_card]; exact hnsmul_zero _
  obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < #S)
  have heq₁ : ∑ y ∈ S, y = x₁ := by
    have := Finset.add_sum_erase S (fun y ↦ y) hx₁
    rw [hsum_erase_zero x₁ hx₁, add_zero] at this
    exact this.symm
  have heq₂ : ∑ y ∈ S, y = x₂ := by
    have := Finset.add_sum_erase S (fun y ↦ y) hx₂
    rw [hsum_erase_zero x₂ hx₂, add_zero] at this
    exact this.symm
  exact hx₁₂ (heq₁.symm.trans heq₂)

/-- `Nat.card` form of `cliqueNum_graphParam_le_two_mul_card` without a `Fintype V` binder. -/
theorem cliqueNum_graphParam_le_two_mul_natCard (b : E) {V : Submodule F E} (hV0 : V ≠ ⊥) :
    (graphParam b V).cliqueNum ≤ 2 * Nat.card V := by
  let _ := Fintype.ofFinite V
  simpa only [Nat.card_eq_fintype_card] using cliqueNum_graphParam_le_two_mul_card b hV0

end ParamCliqueBound

end DegreeAndCliqueBounds

/-! ### 6. Even Characteristic Structure of $Q_\pm$ (`CharP E 2`) -/

section EvenCharacteristic

section GeneralCharTwo

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [CharP E 2]

/-- In characteristic $2$, $Q_-(X, Y) = X^2 - Y^2$ coincides with $Q_+(X, Y) = X^2 + Y^2$. -/
@[simp]
theorem quadMinus_eq_quadPlus_of_char_two :
    (quadMinus : QuadraticForm E (E × E)) = quadPlus := by
  ext ⟨x, y⟩; simp [CharTwo.sub_eq_add]

/-- In characteristic $2$, the simple graph $\Gamma(Q_-, V)$ coincides with $\Gamma(Q_+, V)$. -/
@[simp]
theorem graphMinus_eq_graphPlus_of_char_two (V : Submodule F E) :
    graphMinus V = graphPlus V := by
  ext x y; simp [CharTwo.sub_eq_add]

/-- The Frobenius preimage $\tilde{V} = \{u \in E : u^2 \in V\}$ of an $F$-subspace $V \subseteq E$
over a field $E$ of characteristic $2$; since $(u + w)^2 = u^2 + w^2$ and
$(c \cdot u)^2 = c^2 \cdot u^2$, $\tilde{V}$ is an $F$-subspace of $E$. -/
def frobeniusPreimageSubmodule (V : Submodule F E) : Submodule F E where
  carrier := {u : E | u ^ 2 ∈ V}
  zero_mem' := by simp [V.zero_mem]
  add_mem' {u w} hu hw := by
    change (u + w) ^ 2 ∈ V
    rw [CharTwo.add_sq]
    exact V.add_mem hu hw
  smul_mem' c {u} hu := by
    change (c • u) ^ 2 ∈ V
    rw [Algebra.smul_def, mul_pow, ← map_pow, ← Algebra.smul_def]
    exact V.smul_mem (c ^ 2) hu

theorem frobeniusPreimageSubmodule_def (V : Submodule F E) :
    (frobeniusPreimageSubmodule V : Set E) = {u : E | u ^ 2 ∈ V} := by
  unfold frobeniusPreimageSubmodule; rfl

@[simp, grind =]
theorem mem_frobeniusPreimageSubmodule_iff (V : Submodule F E) (u : E) :
    u ∈ frobeniusPreimageSubmodule V ↔ u ^ 2 ∈ V := by unfold frobeniusPreimageSubmodule; rfl

/-- In characteristic $2$, $x^2 + y^2 = (x + y)^2$, so $x$ and $y$ are adjacent in $\Gamma(Q_+, V)$
if and only if $x \neq y$ and $x + y \in \tilde{V}$. -/
theorem graphPlus_adj_iff_of_char_two (V : Submodule F E) (x y : E) :
    (graphPlus V).Adj x y ↔ x ≠ y ∧ x + y ∈ frobeniusPreimageSubmodule V := by
  rw [graphPlus_adj, mem_frobeniusPreimageSubmodule_iff, CharTwo.add_sq]

/-- In characteristic $2$, two vertices $x, y \in E$ lie in the same connected component of
$\Gamma(Q_+, V)$ if and only if $x - y \in \tilde{V}$ (equivalently $x + y \in \tilde{V}$). -/
theorem graphPlus_reachable_iff_of_char_two (V : Submodule F E) (x y : E) :
    (graphPlus V).Reachable x y ↔ x - y ∈ frobeniusPreimageSubmodule V := by
  let U := frobeniusPreimageSubmodule V
  refine ⟨fun hr ↦ ?_, fun hxy ↦ ?_⟩
  · obtain ⟨w⟩ := hr
    induction w with
    | nil => simp
    | @cons u v z hadj _ ih =>
      have huv : u - v ∈ U := by
        rw [CharTwo.sub_eq_add]
        exact ((graphPlus_adj_iff_of_char_two V u v).mp hadj).2
      have huz : u - z = (u - v) + (v - z) := by abel
      rw [huz]
      exact U.add_mem huv ih
  · by_cases hne : x = y
    · subst hne; exact SimpleGraph.Reachable.rfl
    · refine SimpleGraph.Adj.reachable ((graphPlus_adj_iff_of_char_two V x y).mpr ⟨hne, ?_⟩)
      rwa [← CharTwo.sub_eq_add]

/-- Canonical bijection between the connected components of $\Gamma(Q_+, V)$ in characteristic $2$
and the additive quotient $E \⧸ \tilde{V}$. -/
def connectedComponentGraphPlusEquivQuotientOfCharTwo (V : Submodule F E) :
    (graphPlus V).ConnectedComponent ≃ (E ⧸ frobeniusPreimageSubmodule V) where
  toFun := SimpleGraph.ConnectedComponent.lift Submodule.Quotient.mk fun x y p _ ↦ by
    rw [Submodule.Quotient.eq]
    exact (graphPlus_reachable_iff_of_char_two V x y).mp p.reachable
  invFun := Quotient.lift (graphPlus V).connectedComponentMk fun x y hxy ↦ by
    rw [SimpleGraph.ConnectedComponent.eq, graphPlus_reachable_iff_of_char_two]
    exact (Submodule.Quotient.eq (frobeniusPreimageSubmodule V)).mp (Quotient.sound hxy)
  left_inv c := c.ind fun _ ↦ rfl
  right_inv q := Quotient.inductionOn' q fun _ ↦ rfl

@[simp]
theorem connectedComponentGraphPlusEquivQuotientOfCharTwo_apply_mk (V : Submodule F E) (x : E) :
    connectedComponentGraphPlusEquivQuotientOfCharTwo V ((graphPlus V).connectedComponentMk x) =
      Submodule.Quotient.mk x := by
  unfold connectedComponentGraphPlusEquivQuotientOfCharTwo; rfl

@[simp]
theorem connectedComponentGraphPlusEquivQuotientOfCharTwo_symm_apply_mk
    (V : Submodule F E) (x : E) :
    (connectedComponentGraphPlusEquivQuotientOfCharTwo V).symm (Submodule.Quotient.mk x) =
      (graphPlus V).connectedComponentMk x := by
  unfold connectedComponentGraphPlusEquivQuotientOfCharTwo; rfl

/-- Every connected component of $\Gamma(Q_+, V)$ in characteristic $2$ induces a maximal clique
(namely a coset $x + \tilde{V}$). -/
theorem isMaximalClique_supp_connectedComponent_graphPlus_of_char_two (V : Submodule F E)
    (c : (graphPlus V).ConnectedComponent) :
    Maximal (graphPlus V).IsClique c.supp := by
  refine c.ind fun x₀ ↦ ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
      graphPlus_reachable_iff_of_char_two] at hx hy
    rw [graphPlus_adj_iff_of_char_two]
    refine ⟨hxy, ?_⟩
    have hsum : x + y = (x - x₀) + (y - x₀) := by
      rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add]
      calc
        x + y = x + y + (x₀ + x₀) := by rw [CharTwo.add_self_eq_zero, add_zero]
        _ = (x + x₀) + (y + x₀) := by abel
    rw [hsum]
    exact (frobeniusPreimageSubmodule V).add_mem hx hy
  · intro t ht hsub y hy
    have hx₀ : x₀ ∈ t := hsub SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    by_cases hyx : y = x₀
    · subst hyx; exact SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    · exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
        (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (ht hy hx₀ hyx))

end GeneralCharTwo

section FiniteCharTwo

variable {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E] [CharP E 2]

/-- Over a finite field $E$ of characteristic $2$, the Frobenius map $u \mapsto u^2$ is bijective,
so $\tilde{V}$ has the same cardinality as $V$. -/
theorem card_frobeniusPreimageSubmodule (V : Submodule F E)
    [Fintype (frobeniusPreimageSubmodule V)] [Fintype V] :
    Fintype.card (frobeniusPreimageSubmodule V) = Fintype.card V := by
  let φ : E ≃+* E := frobeniusEquiv E 2
  have hφ : ∀ u : E, φ u = u ^ 2 := fun _ ↦ rfl
  let e : frobeniusPreimageSubmodule V ≃ V :=
    { toFun := fun u ↦ ⟨φ u.1, by rw [hφ]; exact u.2⟩
      invFun := fun v ↦ ⟨φ.symm v.1, by
        rw [mem_frobeniusPreimageSubmodule_iff, ← hφ, φ.apply_symm_apply]
        exact v.2⟩
      left_inv := fun u ↦ Subtype.ext (φ.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (φ.apply_symm_apply v.1) }
  exact Fintype.card_congr e

/-- `Nat.card` version of `card_frobeniusPreimageSubmodule` without `Fintype` submodule binders. -/
theorem natCard_frobeniusPreimageSubmodule (V : Submodule F E) :
    Nat.card (frobeniusPreimageSubmodule V) = Nat.card V := by
  let _ := Fintype.ofFinite (frobeniusPreimageSubmodule V)
  let _ := Fintype.ofFinite V
  simp only [Nat.card_eq_fintype_card]
  exact card_frobeniusPreimageSubmodule V

/-- Over a finite field extension $E / F$ in characteristic $2$, the Frobenius preimage subspace
$\tilde{V}$ has the same $F$-dimension as $V$. -/
theorem finrank_frobeniusPreimageSubmodule [Finite F] (V : Submodule F E) :
    Module.finrank F (frobeniusPreimageSubmodule V) = Module.finrank F V := by
  have h := natCard_frobeniusPreimageSubmodule V
  rw [Module.natCard_eq_pow_finrank (K := F) (V := frobeniusPreimageSubmodule V),
    Module.natCard_eq_pow_finrank (K := F) (V := V)] at h
  exact Nat.pow_right_injective Finite.one_lt_card h

/-- In characteristic $2$, the number of connected components of $\Gamma(Q_+, V)$ equals
`Nat.card E / Fintype.card V`. -/
theorem natCard_connectedComponent_graphPlus_of_char_two (V : Submodule F E) [Fintype V] :
    Nat.card (graphPlus V).ConnectedComponent = Nat.card E / Fintype.card V := by
  let U := frobeniusPreimageSubmodule V
  let _ := Fintype.ofFinite U
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup U.toAddSubgroup
  have hquot : Nat.card (graphPlus V).ConnectedComponent = Nat.card (E ⧸ U.toAddSubgroup) :=
    Nat.card_congr (connectedComponentGraphPlusEquivQuotientOfCharTwo V)
  have hU_card : Nat.card U.toAddSubgroup = Fintype.card V := by
    change Nat.card U = Fintype.card V
    rw [Nat.card_eq_fintype_card, card_frobeniusPreimageSubmodule V]
  have hV_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨0⟩
  rw [hU_card] at hlag
  rw [hquot]
  exact eq_comm.mp (Nat.div_eq_of_eq_mul_left hV_pos hlag)

/-- `Nat.card` form of `natCard_connectedComponent_graphPlus_of_char_two` without a `Fintype V`
binder. -/
theorem natCard_connectedComponent_graphPlus_of_char_two_natCard (V : Submodule F E) :
    Nat.card (graphPlus V).ConnectedComponent = Nat.card E / Nat.card V := by
  let _ := Fintype.ofFinite V
  simpa only [Nat.card_eq_fintype_card (α := V)] using
    natCard_connectedComponent_graphPlus_of_char_two V

end FiniteCharTwo

section FintypeCharTwo

variable {F E : Type*} [Field F] [Field E] [Fintype E] [Algebra F E] [CharP E 2]

/-- `Fintype.card` version of `natCard_connectedComponent_graphPlus_of_char_two`. -/
theorem card_connectedComponent_graphPlus_of_char_two (V : Submodule F E) [Fintype V]
    [Fintype (graphPlus V).ConnectedComponent] :
    Fintype.card (graphPlus V).ConnectedComponent = Fintype.card E / Fintype.card V := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card (α := E),
    natCard_connectedComponent_graphPlus_of_char_two]

end FintypeCharTwo

section ComponentSizeAndCliqueCharTwo

variable {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E] [CharP E 2]

/-- Every connected component $c$ of $\Gamma(Q_+, V)$ in characteristic $2$ has support of size
`#V`, representing a single coset $x + \tilde{V}$. -/
theorem ncard_supp_connectedComponent_graphPlus_of_char_two (V : Submodule F E) [Fintype V]
    (c : (graphPlus V).ConnectedComponent) :
    c.supp.ncard = Fintype.card V := by
  refine c.ind fun x₀ ↦ ?_
  classical
  let _ := Fintype.ofFinite E
  let U := frobeniusPreimageSubmodule V
  let _ := Fintype.ofFinite U
  rw [Set.ncard_def, ENat.toNat_eq_iff (Fintype.card_pos_iff.mpr ⟨(0 : V)⟩).ne',
    Set.encard_eq_coe_toFinset_card]
  congr 1
  rw [Set.toFinset_card, ← card_frobeniusPreimageSubmodule V]
  let e : U ≃ ((graphPlus V).connectedComponentMk x₀).supp :=
    { toFun := fun u ↦ ⟨x₀ + u.1, by
        simp only [SimpleGraph.ConnectedComponent.mem_supp_iff,
          SimpleGraph.ConnectedComponent.eq, graphPlus_reachable_iff_of_char_two]
        have hsub : x₀ + u.1 - x₀ = u.1 := by ring
        rw [hsub]
        exact u.2⟩
      invFun := fun y ↦ ⟨y.1 - x₀, by
        have hy := y.2
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
          SimpleGraph.ConnectedComponent.eq, graphPlus_reachable_iff_of_char_two] at hy
        exact hy⟩
      left_inv := fun u ↦ Subtype.ext (by ring)
      right_inv := fun y ↦ Subtype.ext (by ring) }
  exact (Fintype.card_congr e).symm

/-- In characteristic $2$, the clique number of $\Gamma(Q_+, V)$ is `#V` for every $F$-subspace
$V \subseteq E$. -/
theorem cliqueNum_graphPlus_of_char_two (V : Submodule F E) [Fintype V] :
    (graphPlus V).cliqueNum = Fintype.card V := by
  classical
  let _ := Fintype.ofFinite E
  have hsupp_card : ∀ c : (graphPlus V).ConnectedComponent, #c.supp.toFinset = Fintype.card V := by
    intro c
    rw [← Set.ncard_coe_finset, Set.coe_toFinset,
      ncard_supp_connectedComponent_graphPlus_of_char_two]
  let c₀ : (graphPlus V).ConnectedComponent := (graphPlus V).connectedComponentMk 0
  have hc₀_clique : (graphPlus V).IsClique c₀.supp :=
    (isMaximalClique_supp_connectedComponent_graphPlus_of_char_two V c₀).prop
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := (graphPlus V).exists_isNClique_cliqueNum
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [← hS.card_eq, Finset.card_empty]; exact Nat.zero_le _
    · let cx := (graphPlus V).connectedComponentMk x
      have hsub : (S : Set E) ⊆ cx.supp := by
        intro y hy
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
        by_cases hyx : y = x
        · subst hyx; exact SimpleGraph.Reachable.rfl
        · exact (hS.isClique hy hx hyx).reachable
      calc
        (graphPlus V).cliqueNum = #S := hS.card_eq.symm
        _ ≤ #cx.supp.toFinset := Finset.card_le_card (Set.subset_toFinset.mpr hsub)
        _ = Fintype.card V := hsupp_card cx
  · rw [← hsupp_card c₀]
    exact SimpleGraph.IsClique.card_le_cliqueNum (by simpa using hc₀_clique)

/-- `Nat.card` form of `ncard_supp_connectedComponent_graphPlus_of_char_two` without a `Fintype V`
binder. -/
theorem ncard_supp_connectedComponent_graphPlus_of_char_two_natCard (V : Submodule F E)
    (c : (graphPlus V).ConnectedComponent) :
    c.supp.ncard = Nat.card V := by
  let _ := Fintype.ofFinite V
  simpa only [Nat.card_eq_fintype_card] using
    ncard_supp_connectedComponent_graphPlus_of_char_two V c

/-- `Nat.card` form of `cliqueNum_graphPlus_of_char_two` without a `Fintype V` binder. -/
theorem cliqueNum_graphPlus_of_char_two_natCard (V : Submodule F E) :
    (graphPlus V).cliqueNum = Nat.card V := by
  let _ := Fintype.ofFinite V
  simpa only [Nat.card_eq_fintype_card] using cliqueNum_graphPlus_of_char_two V

end ComponentSizeAndCliqueCharTwo

end EvenCharacteristic

end QuadraticSubspaceGraph

end Papers.arxiv_2605_21866
