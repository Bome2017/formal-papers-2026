module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius A. Zeiss, "A counterexample to the
   quantum Hedetniemi conjecture", arXiv:2609.20690, https://arxiv.org/abs/2609.20690v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.LovaszTheta
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import PaperLib.Combinatorics.SimpleGraph.TensorPower
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.Projection
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Core Definitions for the Quantum Hedetniemi Counterexample

This module defines the C⋆-algebraic and quantum graph colorings, chromatic parameters, and matrix
support predicates used throughout the formalization of Julius A. Zeiss, *"A counterexample to the
quantum Hedetniemi conjecture"* (`arXiv:2609.20690`), re-using canonical `SimpleGraph.tensorProd`,
`SimpleGraph.tensorProdFst`, `SimpleGraph.tensorProdSnd`, and `SimpleGraph.lexProd` from
`PaperLib`.

## Main declarations

* `Papers.arxiv_2609_20690.IsCStarColoring`, `IsCStarColorable`, `cstarChromaticNumber`:
  projective `k`-colorings in a unital ring with star, C⋆-colorability, and the
  C⋆-chromatic number `χ_{C*}`.
* `Papers.arxiv_2609_20690.IsQuantumColorable`, `quantumChromaticNumber`: quantum colorability
  via finite-dimensional matrix algebras and the quantum chromatic number `χ_q`.
* `Papers.arxiv_2609_20690.IsSupportedOn`, `matrixSum`: real symmetric matrices supported on a
  graph, their entry sum, and compatibility with the Lovász feasible spectraplex.

## Source correspondence

Corresponds to Section 1 of `main.tex`:
* Categorical product `G × H` and lexicographic product `F[K_t]`: `SimpleGraph.tensorProd`,
  `SimpleGraph.tensorProdFst`, `SimpleGraph.tensorProdSnd`, `SimpleGraph.lexProd`.
* Projective coloring relations (`\eqref{eq:relations}`): `IsCStarColoring`,
  `isCStarColoring_iff`.
* C⋆-chromatic number `χ_{C*}` and quantum chromatic number `χ_q`:
  `IsCStarColorable`, `cstarChromaticNumber`, `IsQuantumColorable`, `quantumChromaticNumber`.
* Matrix support (`M` supported on `X`) and entry sum `\mathrm{sum}(M)`:
  `IsSupportedOn`, `matrixSum`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Matrix

namespace Papers.arxiv_2609_20690


/-! ### C⋆-algebraic and quantum graph colorings -/

section Colorings

/-- A projective `k`-coloring of a simple graph `G` in a unital star-ring `A`: each vertex `v` is
assigned a `k`-tuple of star projections summing to `1` such that adjacent vertices have
orthogonal projections for every color. -/
structure IsCStarColoring {V : Type*} (G : SimpleGraph V) (k : ℕ) {A : Type*}
    [Ring A] [StarRing A] (P : V → Fin k → A) : Prop where
  /-- Every assigned operator `P v a` is a star projection. -/
  isProj : ∀ v a, IsStarProjection (P v a)
  /-- The projections at each vertex `v` sum to `1`. -/
  sum_eq_one : ∀ v, ∑ a : Fin k, P v a = 1
  /-- Projections for the same color at adjacent vertices are orthogonal. -/
  orthog_adj : ∀ {u v}, G.Adj u v → ∀ a, P u a * P v a = 0

/-- Characterization of `IsCStarColoring` by its three defining conditions. -/
theorem isCStarColoring_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} {A : Type*}
    [Ring A] [StarRing A] {P : V → Fin k → A} :
    IsCStarColoring G k P ↔
      (∀ v a, IsStarProjection (P v a)) ∧
      (∀ v, ∑ a : Fin k, P v a = 1) ∧
      (∀ {u v}, G.Adj u v → ∀ a, P u a * P v a = 0) :=
  ⟨fun h ↦ ⟨h.isProj, h.sum_eq_one, h.orthog_adj⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Definitional characterization of `IsCStarColoring`. -/
theorem isCStarColoring_def {V : Type*} {G : SimpleGraph V} {k : ℕ} {A : Type*}
    [Ring A] [StarRing A] {P : V → Fin k → A} :
    IsCStarColoring G k P ↔
      (∀ v a, IsStarProjection (P v a)) ∧
      (∀ v, ∑ a : Fin k, P v a = 1) ∧
      (∀ {u v}, G.Adj u v → ∀ a, P u a * P v a = 0) :=
  isCStarColoring_iff

/-- A simple graph `G` is `k`-C⋆-colorable if it admits a projective `k`-coloring in some
nonzero unital C⋆-algebra. -/
def IsCStarColorable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (A : Type) (_ : CStarAlgebra A) (_ : Nontrivial A) (P : V → Fin k → A),
    IsCStarColoring G k P

/-- Definitional unfolding of `IsCStarColorable`. -/
theorem isCStarColorable_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    IsCStarColorable G k =
      ∃ (A : Type) (_ : CStarAlgebra A) (_ : Nontrivial A) (P : V → Fin k → A),
        IsCStarColoring G k P :=
  rfl

/-- Characterization of `IsCStarColorable`. -/
theorem isCStarColorable_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    IsCStarColorable G k ↔
      ∃ (A : Type) (_ : CStarAlgebra A) (_ : Nontrivial A) (P : V → Fin k → A),
        IsCStarColoring G k P :=
  Iff.rfl

/-- The C⋆-chromatic number of `G`: the least `k` for which `G` is `k`-C⋆-colorable, or `⊤` if
no such `k` exists. -/
noncomputable def cstarChromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : IsCStarColorable G k), (k : ℕ∞)

/-- Definitional unfolding of `cstarChromaticNumber`. -/
theorem cstarChromaticNumber_def {V : Type*} (G : SimpleGraph V) :
    cstarChromaticNumber G = ⨅ (k : ℕ) (_ : IsCStarColorable G k), (k : ℕ∞) :=
  rfl

/-- Lower-bound characterization for `cstarChromaticNumber`. -/
theorem le_cstarChromaticNumber_iff {V : Type*} {G : SimpleGraph V} {n : ℕ∞} :
    n ≤ cstarChromaticNumber G ↔ ∀ k, IsCStarColorable G k → n ≤ (k : ℕ∞) := by
  simp [cstarChromaticNumber_def]

/-- Natural-number lower-bound characterization for `cstarChromaticNumber`. -/
theorem natCast_le_cstarChromaticNumber_iff {V : Type*} {G : SimpleGraph V} {n : ℕ} :
    (n : ℕ∞) ≤ cstarChromaticNumber G ↔ ∀ k, IsCStarColorable G k → n ≤ k := by
  simp [le_cstarChromaticNumber_iff]

/-- Every `k`-C⋆-colorable graph has C⋆-chromatic number at most `k`. -/
theorem cstarChromaticNumber_le_of_isCStarColorable {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : IsCStarColorable G k) :
    cstarChromaticNumber G ≤ k := by
  rw [cstarChromaticNumber_def]
  exact iInf₂_le k h

/-- A projective `k`-coloring in a nonzero unital C⋆-algebra bounds `cstarChromaticNumber` above
by `k`. -/
theorem cstarChromaticNumber_le_of_isCStarColoring {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {A : Type} [CStarAlgebra A] [Nontrivial A] {P : V → Fin k → A} (hP : IsCStarColoring G k P) :
    cstarChromaticNumber G ≤ k :=
  cstarChromaticNumber_le_of_isCStarColorable ⟨A, ‹_›, ‹_›, P, hP⟩

/-- A simple graph `G` is quantum `k`-colorable if it admits a projective `k`-coloring in
`CStarMatrix (Fin d) (Fin d) ℂ` for some positive integer `d`. -/
def IsQuantumColorable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (d : ℕ) (_ : NeZero d) (P : V → Fin k → CStarMatrix (Fin d) (Fin d) ℂ),
    IsCStarColoring G k P

/-- Definitional unfolding of `IsQuantumColorable`. -/
theorem isQuantumColorable_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    IsQuantumColorable G k =
      ∃ (d : ℕ) (_ : NeZero d) (P : V → Fin k → CStarMatrix (Fin d) (Fin d) ℂ),
        IsCStarColoring G k P :=
  rfl

/-- Characterization of `IsQuantumColorable`. -/
theorem isQuantumColorable_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    IsQuantumColorable G k ↔
      ∃ (d : ℕ) (_ : NeZero d) (P : V → Fin k → CStarMatrix (Fin d) (Fin d) ℂ),
        IsCStarColoring G k P :=
  Iff.rfl

/-- The quantum chromatic number of `G`: the least `k` for which `G` is quantum `k`-colorable,
or `⊤` if no such `k` exists. -/
noncomputable def quantumChromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : IsQuantumColorable G k), (k : ℕ∞)

/-- Definitional unfolding of `quantumChromaticNumber`. -/
theorem quantumChromaticNumber_def {V : Type*} (G : SimpleGraph V) :
    quantumChromaticNumber G = ⨅ (k : ℕ) (_ : IsQuantumColorable G k), (k : ℕ∞) :=
  rfl

/-- Lower-bound characterization for `quantumChromaticNumber`. -/
theorem le_quantumChromaticNumber_iff {V : Type*} {G : SimpleGraph V} {n : ℕ∞} :
    n ≤ quantumChromaticNumber G ↔ ∀ k, IsQuantumColorable G k → n ≤ (k : ℕ∞) := by
  simp [quantumChromaticNumber_def]

/-- Natural-number lower-bound characterization for `quantumChromaticNumber`. -/
theorem natCast_le_quantumChromaticNumber_iff {V : Type*} {G : SimpleGraph V} {n : ℕ} :
    (n : ℕ∞) ≤ quantumChromaticNumber G ↔ ∀ k, IsQuantumColorable G k → n ≤ k := by
  simp [le_quantumChromaticNumber_iff]

/-- Every quantum `k`-colorable graph has quantum chromatic number at most `k`. -/
theorem quantumChromaticNumber_le_of_isQuantumColorable {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : IsQuantumColorable G k) :
    quantumChromaticNumber G ≤ k := by
  rw [quantumChromaticNumber_def]
  exact iInf₂_le k h

/-- A projective `k`-coloring in `CStarMatrix (Fin d) (Fin d) ℂ` (`d ≠ 0`) bounds
`quantumChromaticNumber` above by `k`. -/
theorem quantumChromaticNumber_le_of_isCStarColoring {V : Type*} {G : SimpleGraph V} {k d : ℕ}
    [NeZero d] {P : V → Fin k → CStarMatrix (Fin d) (Fin d) ℂ} (hP : IsCStarColoring G k P) :
    quantumChromaticNumber G ≤ k :=
  quantumChromaticNumber_le_of_isQuantumColorable ⟨d, ‹_›, P, hP⟩

end Colorings

/-! ### Matrix support and entry sum -/

section MatrixSupport

/-- A real matrix `M` is supported on a simple graph `G` if `M` is symmetric and vanishes on every
distinct pair of nonadjacent vertices of `G`. -/
def IsSupportedOn {V : Type*} (G : SimpleGraph V) (M : Matrix V V ℝ) : Prop :=
  M.IsSymm ∧ ∀ u v, u ≠ v → ¬ G.Adj u v → M u v = 0

/-- Definitional unfolding of `IsSupportedOn`. -/
theorem isSupportedOn_def {V : Type*} (G : SimpleGraph V) (M : Matrix V V ℝ) :
    IsSupportedOn G M = (M.IsSymm ∧ ∀ u v, u ≠ v → ¬ G.Adj u v → M u v = 0) :=
  rfl

/-- Characterization of `IsSupportedOn`. -/
@[simp]
theorem isSupportedOn_iff {V : Type*} {G : SimpleGraph V} {M : Matrix V V ℝ} :
    IsSupportedOn G M ↔ M.IsSymm ∧ ∀ u v, u ≠ v → ¬ G.Adj u v → M u v = 0 :=
  Iff.rfl

/-- Membership in the Lovász feasible spectraplex of the complement graph `Gᶜ` coincides with
positive semidefiniteness, trace `1`, and support on `G`. -/
theorem mem_lovaszThetaSet_compl_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {B : Matrix V V ℝ} :
    B ∈ Gᶜ.lovaszThetaSet ↔ B.PosSemidef ∧ B.trace = 1 ∧ IsSupportedOn G B := by
  rw [SimpleGraph.mem_lovaszThetaSet_iff, isSupportedOn_iff]
  refine ⟨fun ⟨hpsd, htr, hadj⟩ ↦ ⟨hpsd, htr, ?_, fun u v hne hnad ↦ ?_⟩,
    fun ⟨hpsd, htr, _, hsupp⟩ ↦ ⟨hpsd, htr, fun u v hadj ↦ ?_⟩⟩
  · exact Matrix.isHermitian_iff_isSymm.mp hpsd.isHermitian
  · exact hadj u v ((G.compl_adj u v).mpr ⟨hne, hnad⟩)
  · rcases (G.compl_adj u v).mp hadj with ⟨hne, hnad⟩
    exact hsupp u v hne hnad

/-- The sum of all entries of a real square matrix. -/
def matrixSum {V : Type*} [Fintype V] (M : Matrix V V ℝ) : ℝ :=
  ∑ u : V, ∑ v : V, M u v

/-- Definitional unfolding of `matrixSum`. -/
theorem matrixSum_def {V : Type*} [Fintype V] (M : Matrix V V ℝ) :
    matrixSum M = ∑ u : V, ∑ v : V, M u v :=
  rfl

/-- The entry sum of the zero matrix is `0`. -/
@[simp]
theorem matrixSum_zero {V : Type*} [Fintype V] :
    matrixSum (0 : Matrix V V ℝ) = 0 := by
  simp [matrixSum_def]

/-- Entry sum is additive. -/
@[simp]
theorem matrixSum_add {V : Type*} [Fintype V] (M N : Matrix V V ℝ) :
    matrixSum (M + N) = matrixSum M + matrixSum N := by
  simp [matrixSum_def, Finset.sum_add_distrib]

/-- Entry sum preserves subtraction. -/
@[simp]
theorem matrixSum_sub {V : Type*} [Fintype V] (M N : Matrix V V ℝ) :
    matrixSum (M - N) = matrixSum M - matrixSum N := by
  simp [matrixSum_def, Finset.sum_sub_distrib]

/-- Entry sum commutes with negation. -/
@[simp]
theorem matrixSum_neg {V : Type*} [Fintype V] (M : Matrix V V ℝ) :
    matrixSum (-M) = -matrixSum M := by
  simp [matrixSum_def, Finset.sum_neg_distrib]

/-- Entry sum scales homogeneously under scalar multiplication. -/
@[simp]
theorem matrixSum_smul {V : Type*} [Fintype V] (r : ℝ) (M : Matrix V V ℝ) :
    matrixSum (r • M) = r * matrixSum M := by
  simp [matrixSum_def, Finset.mul_sum]

/-- The entry sum of the identity matrix equals the number of vertices. -/
@[simp]
theorem matrixSum_one {V : Type*} [Fintype V] [DecidableEq V] :
    matrixSum (1 : Matrix V V ℝ) = (Fintype.card V : ℝ) := by
  simp [matrixSum_def, Matrix.one_apply]

/-- Transposing a matrix preserves its entry sum. -/
@[simp]
theorem matrixSum_transpose {V : Type*} [Fintype V] (M : Matrix V V ℝ) :
    matrixSum Mᵀ = matrixSum M := by
  simpa [matrixSum_def] using Finset.sum_comm

/-- Reindexing rows and columns by an equivalence preserves the entry sum. -/
@[simp]
theorem matrixSum_submatrix_equiv {V W : Type*} [Fintype V] [Fintype W] (e : W ≃ V)
    (M : Matrix V V ℝ) :
    matrixSum (M.submatrix e e) = matrixSum M := by
  simp only [matrixSum_def, Matrix.submatrix_apply]
  calc ∑ u : W, ∑ v : W, M (e u) (e v)
    _ = ∑ u : W, ∑ v : V, M (e u) v :=
      Finset.sum_congr rfl fun u _ ↦ Equiv.sum_comp e fun v ↦ M (e u) v
    _ = ∑ u : V, ∑ v : V, M u v :=
      Equiv.sum_comp e fun u ↦ ∑ v : V, M u v

/-- Any matrix in `Gᶜ.lovaszThetaSet` has `matrixSum` at most `Gᶜ.lovaszTheta`. -/
theorem matrixSum_le_lovaszTheta_compl {V : Type*} [Fintype V] {G : SimpleGraph V}
    {B : Matrix V V ℝ} (hB : B ∈ Gᶜ.lovaszThetaSet) :
    matrixSum B ≤ Gᶜ.lovaszTheta := by
  rw [matrixSum_def]
  exact SimpleGraph.sum_le_lovaszTheta hB

/-- Attainment of `Gᶜ.lovaszTheta` in terms of `matrixSum`. -/
theorem exists_mem_lovaszThetaSet_compl_eq_lovaszTheta {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ B ∈ Gᶜ.lovaszThetaSet, matrixSum B = Gᶜ.lovaszTheta := by
  simpa only [matrixSum_def] using Gᶜ.exists_mem_lovaszThetaSet_eq_lovaszTheta

/-- Upper-bound characterization of `Gᶜ.lovaszTheta` in terms of `matrixSum`. -/
theorem lovaszTheta_compl_le_iff {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {c : ℝ} :
    Gᶜ.lovaszTheta ≤ c ↔ ∀ B ∈ Gᶜ.lovaszThetaSet, matrixSum B ≤ c := by
  simpa only [matrixSum_def] using Gᶜ.lovaszTheta_le_iff

end MatrixSupport

end Papers.arxiv_2609_20690
