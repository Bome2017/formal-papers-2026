module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Apollonio, Veronica Tora, Davide
   Vergni, "The Critical Patch Size Problem in Random Graphs", arXiv:2604.00624,
   https://arxiv.org/abs/2604.00624. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Dirichlet Laplacian Matrix and Principal Eigenvalue of Discrete Habitats

This module formalizes the foundational Section 2 definitions and matrix identities for discrete
habitats `(G, S)` from Apollonio, Tora, and Vergni (`arXiv:2604.00624`):

1. **Sink/internal degree decomposition & Dirichlet matrix**: `sinkDegree`, `internalDegree`,
   `degree_eq_internalDegree_add_sinkDegree`, `dirichletLapMatrix` (`L^{(S)}(G)`), Hermiticity and
   positive semidefiniteness, the decomposition `L^{(S)}(G) = Z + \widetilde{L}^{(S)}(G)` into
   sink-degree diagonal and induced non-sink Laplacian, and the `groundedLapMatrix` identity.
2. **Dirichlet eigenvalue & habitat viability**: `dirichletEigenvalue` (`\xi^{(S)}(G)`),
   `IsHealthy` (`\xi^{(S)}(G) \le \rho`), `IsDeadly` (`\rho < \xi^{(S)}(G)`),
   `boundaryEdgeCount` (`\delta^{(S)}(G)`), `minSinkDegree` (`\zeta^{(S)}(G)`), and
   `avgSinkDegree` (`\vartheta^{(S)}(G)`).

Deterministic spectral bounds, invariance, sharpness, and connectivity positivity are formalized
in `Papers.arxiv_2604_00624.DirichletBounds`.

## Source correspondence

Corresponds to `cps_on_binomial_random_260331.tex`
(`arXiv:2604.00624`, Section 2 `\label{sec:preliminaries}`, `\eqref{eq:degree_dec}`,
`\eqref{eq:identity}`, `\eqref{eq:survivalConditions}`, and Section 4 definitions
`\delta^{(S)}(G)`, `\zeta^{(S)}(G)`, `\vartheta^{(S)}(G)`).

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_00624

open Finset Matrix SimpleGraph
open scoped Matrix

/-! ### 1. Non-sink vertices, degree decomposition, and Dirichlet Laplacian -/

section NonSinkBasics

/-- The subtype of non-sink vertices `v ∉ S` of a discrete habitat `(G, S)`. -/
abbrev NonSink (V : Type*) (S : Finset V) : Type _ := {v : V // v ∉ S}

/-- The canonical sink subset `{0, ..., s - 1}` of `Fin n`. -/
def standardSinks (n s : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.1 < s

theorem standardSinks_def (n s : ℕ) :
    standardSinks n s = Finset.univ.filter fun i : Fin n ↦ i.1 < s := rfl

@[simp, grind =]
theorem mem_standardSinks {n s : ℕ} {i : Fin n} :
    i ∈ standardSinks n s ↔ i.1 < s := by
  simp [standardSinks_def]

@[simp, grind =]
theorem card_standardSinks {n s : ℕ} (hs : s ≤ n) :
    #(standardSinks n s) = s := by
  have hbij : #(standardSinks n s) = #(Finset.range s) := by
    refine Finset.card_bij (fun (i : Fin n) _ ↦ i.1) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (mem_standardSinks.mp hi)
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro k hk
      have hkn : k < n := lt_of_lt_of_le (Finset.mem_range.mp hk) hs
      exact ⟨⟨k, hkn⟩, mem_standardSinks.mpr (Finset.mem_range.mp hk), rfl⟩
  rw [hbij, Finset.card_range]

theorem nonempty_nonSink_iff {V : Type*} [Fintype V] (S : Finset V) :
    Nonempty (NonSink V S) ↔ #S < Fintype.card V := by
  classical
  constructor
  · rintro ⟨⟨v, hv⟩⟩
    exact Finset.card_lt_card ⟨Finset.subset_univ S, fun h ↦ hv (h (Finset.mem_univ v))⟩
  · intro hlt
    obtain ⟨v, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨⟨v, hv.2⟩⟩

theorem card_nonSink {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Fintype.card (NonSink V S) = Fintype.card V - #S := by
  simp [Fintype.card_subtype_compl]

/-- Zero-extension of a vector on non-sink vertices `V \ S` to all of `V`. -/
def extendByZero {V : Type*} [DecidableEq V] {S : Finset V} (x : NonSink V S → ℝ) (v : V) : ℝ :=
  if hv : v ∈ S then 0 else x ⟨v, hv⟩

@[simp]
theorem extendByZero_of_mem {V : Type*} [DecidableEq V] {S : Finset V}
    (x : NonSink V S → ℝ) {v : V} (hv : v ∈ S) :
    extendByZero x v = 0 := by
  simp [extendByZero, hv]

@[simp]
theorem extendByZero_of_notMem {V : Type*} [DecidableEq V] {S : Finset V}
    (x : NonSink V S → ℝ) {v : V} (hv : v ∉ S) :
    extendByZero x v = x ⟨v, hv⟩ := by
  simp [extendByZero, hv]

end NonSinkBasics

section DegreesAndMatrix

/-- Number of neighbors of a non-sink vertex `u` in the sink set `S` (`z_u(G)`). -/
noncomputable def sinkDegree {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (u : NonSink V S) : ℕ := by
  classical
  exact #(S.filter fun j ↦ G.Adj u.1 j)

theorem sinkDegree_def {V : Type*} (G : SimpleGraph V) (S : Finset V) (u : NonSink V S) :
    sinkDegree G S u = by
      classical
      exact #(S.filter fun j ↦ G.Adj u.1 j) := rfl

theorem sinkDegree_eq_card_filter {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (u : NonSink V S) :
    sinkDegree G S u = #(S.filter fun j ↦ G.Adj u.1 j) := by
  rw [sinkDegree_def]
  congr 1
  ext j
  simp

/-- Number of neighbors of a non-sink vertex `u` outside `S` (`\widetilde{d}_G(u)`). -/
noncomputable def internalDegree {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (u : NonSink V S) : ℕ := by
  classical
  exact #((Finset.univ \ S).filter fun j ↦ G.Adj u.1 j)

theorem internalDegree_def {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (u : NonSink V S) :
    internalDegree G S u = by
      classical
      exact #((Finset.univ \ S).filter fun j ↦ G.Adj u.1 j) := rfl

theorem internalDegree_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u : NonSink V S) :
    internalDegree G S u = #((Finset.univ \ S).filter fun j ↦ G.Adj u.1 j) := by
  rw [internalDegree_def]
  congr 1
  ext j
  simp

/-- Degree decomposition (`\eqref{eq:degree_dec}`): for any non-sink vertex `u`,
`d_G(u) = \widetilde{d}_G(u) + z_u(G)`. -/
theorem degree_eq_internalDegree_add_sinkDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) (u : NonSink V S) [DecidableRel G.Adj] :
    G.degree u.1 = internalDegree G S u + sinkDegree G S u := by
  classical
  have hpart : (Finset.univ.filter fun j ↦ G.Adj u.1 j) =
      ((Finset.univ \ S).filter fun j ↦ G.Adj u.1 j) ∪ (S.filter fun j ↦ G.Adj u.1 j) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_sdiff]
    tauto
  have hdisj : Disjoint ((Finset.univ \ S).filter fun j ↦ G.Adj u.1 j)
      (S.filter fun j ↦ G.Adj u.1 j) := by
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj₁).1).2 (Finset.mem_filter.mp hj₂).1
  have hdeg : G.degree u.1 = #(Finset.univ.filter fun j ↦ G.Adj u.1 j) := by
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    ext j
    simp [SimpleGraph.mem_neighborFinset]
  rw [hdeg, hpart, Finset.card_union_of_disjoint hdisj,
    internalDegree_eq_card_filter, sinkDegree_eq_card_filter]

/-- Decidability-independent real graph Laplacian `L(G) = D(G) - A(G)` on `SimpleGraph V`. -/
noncomputable def lapMatrixReal {V : Type*} [Fintype V] (G : SimpleGraph V) : Matrix V V ℝ := by
  classical
  exact G.lapMatrix ℝ

theorem lapMatrixReal_eq_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    lapMatrixReal G = G.lapMatrix ℝ := by
  classical
  ext u v
  by_cases huv : u = v
  · subst huv
    simp only [lapMatrixReal, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
      Matrix.diagonal_apply, ↓reduceIte, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, sub_zero,
      Nat.cast_inj, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp
  · simp [lapMatrixReal, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
      huv]

@[simp]
theorem lapMatrixReal_apply_same {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    lapMatrixReal G v v = (G.degree v : ℝ) := by
  classical
  rw [lapMatrixReal_eq_lapMatrix]
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]

@[simp]
theorem lapMatrixReal_apply_of_ne {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) :
    lapMatrixReal G u v = if G.Adj u v then -1 else 0 := by
  classical
  rw [lapMatrixReal_eq_lapMatrix]
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
    Matrix.diagonal_apply_ne _ huv, SimpleGraph.adjMatrix_apply, zero_sub]
  split_ifs <;> simp

theorem isHermitian_lapMatrixReal {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (lapMatrixReal G).IsHermitian := by
  classical
  rw [lapMatrixReal_eq_lapMatrix]
  exact G.isHermitian_lapMatrix (R := ℝ)

theorem posSemidef_lapMatrixReal {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (lapMatrixReal G).PosSemidef := by
  classical
  rw [lapMatrixReal_eq_lapMatrix]
  exact G.posSemidef_lapMatrix (R := ℝ)

/-- The Dirichlet matrix `L^{(S)}(G)` of a habitat `(G, S)`, obtained as the principal submatrix of
`L(G)` indexed by non-sink vertices `V \ S`. -/
noncomputable def dirichletLapMatrix {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) :
    Matrix (NonSink V S) (NonSink V S) ℝ :=
  (lapMatrixReal G).submatrix Subtype.val Subtype.val

theorem dirichletLapMatrix_def {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    dirichletLapMatrix G S = (lapMatrixReal G).submatrix Subtype.val Subtype.val := rfl

@[simp, grind =]
theorem dirichletLapMatrix_apply {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (u v : NonSink V S) :
    dirichletLapMatrix G S u v = lapMatrixReal G u.1 v.1 := rfl

/-- `dirichletLapMatrix G S` is real symmetric, hence Hermitian. -/
theorem isHermitian_dirichletLapMatrix {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) :
    (dirichletLapMatrix G S).IsHermitian :=
  (isHermitian_lapMatrixReal G).submatrix Subtype.val

/-- Quadratic form identity extending a non-sink vector by `0` on `S`. -/
theorem dotProduct_dirichletLapMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (x : NonSink V S → ℝ) :
    x ⬝ᵥ (dirichletLapMatrix G S *ᵥ x) =
      extendByZero x ⬝ᵥ (lapMatrixReal G *ᵥ extendByZero x) := by
  simp only [dotProduct, mulVec, dirichletLapMatrix_apply]
  have hinner : ∀ u : NonSink V S,
      (∑ v : NonSink V S, lapMatrixReal G u.1 v.1 * x v) =
        ∑ w : V, lapMatrixReal G u.1 w * extendByZero x w := by
    intro u
    have hsub : (∑ v : NonSink V S, lapMatrixReal G u.1 v.1 * x v) =
        ∑ w ∈ Finset.univ \ S, lapMatrixReal G u.1 w * extendByZero x w := by
      refine Finset.sum_bij (fun (v : NonSink V S) _ ↦ v.1) ?_ ?_ ?_ ?_
      · intro v _
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v.1, v.2⟩
      · intro v₁ _ v₂ _ h
        exact Subtype.ext h
      · intro w hw
        have hwS : w ∉ S := (Finset.mem_sdiff.mp hw).2
        exact ⟨⟨w, hwS⟩, Finset.mem_univ _, rfl⟩
      · intro v _
        rw [extendByZero_of_notMem x v.2]
    rw [hsub]
    refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
    have hwS : w ∈ S := by
      by_contra hnot
      exact hw (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩)
    simp [extendByZero_of_mem x hwS]
  simp_rw [hinner]
  have houter : (∑ u : NonSink V S, x u * ∑ w : V, lapMatrixReal G u.1 w * extendByZero x w) =
      ∑ u ∈ Finset.univ \ S,
        extendByZero x u * ∑ w : V, lapMatrixReal G u w * extendByZero x w := by
    refine Finset.sum_bij (fun (u : NonSink V S) _ ↦ u.1) ?_ ?_ ?_ ?_
    · intro u _
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u.1, u.2⟩
    · intro u₁ _ u₂ _ h
      exact Subtype.ext h
    · intro w hw
      have hwS : w ∉ S := (Finset.mem_sdiff.mp hw).2
      exact ⟨⟨w, hwS⟩, Finset.mem_univ _, rfl⟩
    · intro u _
      rw [extendByZero_of_notMem x u.2]
  rw [houter]
  refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
  have hwS : w ∈ S := by
    by_contra hnot
    exact hw (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩)
  simp [extendByZero_of_mem x hwS]

/-- `dirichletLapMatrix G S` is positive semidefinite for every graph `G` and sink set `S`. -/
theorem posSemidef_dirichletLapMatrix {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) :
    (dirichletLapMatrix G S).PosSemidef := by
  classical
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_dirichletLapMatrix G S, fun x ↦ ?_⟩
  have hnonneg : 0 ≤ x ⬝ᵥ (dirichletLapMatrix G S *ᵥ x) := by
    rw [dotProduct_dirichletLapMatrix_mulVec]
    have hpsd := (posSemidef_lapMatrixReal G).dotProduct_mulVec_nonneg (extendByZero x)
    simpa using hpsd
  simpa using hnonneg

/-- Structural identity (`\eqref{eq:identity}`):
`L^{(S)}(G) = \mathrm{diag}(z) + L(G[V \setminus S])`. -/
theorem dirichletLapMatrix_eq_diagonal_add_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    dirichletLapMatrix G S =
      Matrix.diagonal (fun u : NonSink V S ↦ (sinkDegree G S u : ℝ)) +
        lapMatrixReal (G.induce {v : V | v ∉ S}) := by
  classical
  rw [dirichletLapMatrix_def]
  refine Matrix.ext fun u v ↦ ?_
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.diagonal_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, lapMatrixReal_apply_same]
    have hdeg := degree_eq_internalDegree_add_sinkDegree G S u
    have hind_deg : (G.induce {v : V | v ∉ S}).degree u = internalDegree G S u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, internalDegree_eq_card_filter]
      refine Finset.card_bij (fun (w : NonSink V S) _ ↦ w.1) ?_ ?_ ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w.1, w.2⟩, hw⟩
      · intro w₁ _ w₂ _ h
        exact Subtype.ext h
      · intro j hj
        obtain ⟨hjS, hadj⟩ := Finset.mem_filter.mp hj
        have hj' : j ∉ S := (Finset.mem_sdiff.mp hjS).2
        refine ⟨⟨j, hj'⟩, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact hadj
    rw [hdeg, hind_deg, Nat.cast_add, add_comm]
  · have hval : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr huv
    simp only [huv, ↓reduceIte, lapMatrixReal_apply_of_ne G hval,
      lapMatrixReal_apply_of_ne (G.induce {v : V | v ∉ S}) huv, SimpleGraph.comap_adj,
      Function.Embedding.coe_subtype, zero_add]

/-- `dirichletLapMatrix G S` agrees with `SimpleGraph.groundedLapMatrix` on `G[V \ S]` with
pinning weights `z_u(G)`. -/
theorem dirichletLapMatrix_eq_groundedLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    dirichletLapMatrix G S =
      (G.induce {v : V | v ∉ S}).groundedLapMatrix (fun _ _ ↦ (1 : ℝ))
        (fun u ↦ (sinkDegree G S u : ℝ)) := by
  classical
  rw [dirichletLapMatrix_eq_diagonal_add_induce, SimpleGraph.groundedLapMatrix_def, add_comm]
  congr 1
  refine Matrix.ext fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv
    rw [lapMatrixReal_apply_same, SimpleGraph.weightedLapMatrix_apply_same,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    have hcard : #((G.induce {v : V | v ∉ S}).neighborFinset u) =
        #(Finset.univ.filter fun k : NonSink V S ↦ (G.induce {v : V | v ∉ S}).Adj k u) := by
      congr 1
      ext k
      simp [SimpleGraph.adj_comm]
    rw [hcard, Finset.sum_boole]
    congr 2
  · rw [lapMatrixReal_apply_of_ne _ huv, SimpleGraph.weightedLapMatrix_apply_of_ne _ _ huv]

/-- The Dirichlet eigenvalue `\xi^{(S)}(G) = \lambda_{\min}(L^{(S)}(G))` of a habitat `(G, S)`
with at least one non-sink vertex (`#S < Fintype.card V`). -/
noncomputable def dirichletEigenvalue {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) [Nonempty (NonSink V S)] : ℝ := by
  classical
  exact (isHermitian_dirichletLapMatrix G S).eigenvaluesInc ⟨0, Fintype.card_pos⟩

theorem dirichletEigenvalue_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) [Nonempty (NonSink V S)] :
    dirichletEigenvalue G S = by
      classical
      exact (isHermitian_dirichletLapMatrix G S).eigenvaluesInc ⟨0, Fintype.card_pos⟩ := rfl

theorem dirichletEigenvalue_nonneg {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) [Nonempty (NonSink V S)] :
    0 ≤ dirichletEigenvalue G S := by
  classical
  exact (posSemidef_dirichletLapMatrix G S).eigenvaluesInc_nonneg _

/-- A discrete habitat `(G, S)` is healthy (viable) at reaction-to-diffusion ratio `ρ` when
`\xi^{(S)}(G) ≤ ρ` (`\eqref{eq:survivalConditions}`). -/
def IsHealthy {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) [Nonempty (NonSink V S)] (ρ : ℝ) : Prop :=
  dirichletEigenvalue G S ≤ ρ

@[simp, grind =]
theorem isHealthy_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) [Nonempty (NonSink V S)] (ρ : ℝ) :
    IsHealthy G S ρ ↔ dirichletEigenvalue G S ≤ ρ := Iff.rfl

/-- A discrete habitat `(G, S)` is deadly (non-viable) at reaction-to-diffusion ratio `ρ` when
`ρ < \xi^{(S)}(G)`. -/
def IsDeadly {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) [Nonempty (NonSink V S)] (ρ : ℝ) : Prop :=
  ρ < dirichletEigenvalue G S

@[simp, grind =]
theorem isDeadly_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) [Nonempty (NonSink V S)] (ρ : ℝ) :
    IsDeadly G S ρ ↔ ρ < dirichletEigenvalue G S := Iff.rfl

theorem not_isHealthy_iff_isDeadly {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) [Nonempty (NonSink V S)] (ρ : ℝ) :
    ¬ IsHealthy G S ρ ↔ IsDeadly G S ρ :=
  not_le

/-- Number of boundary edges `\delta^{(S)}(G)` of `G` with exactly one endpoint in `S`. -/
noncomputable def boundaryEdgeCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) : ℕ := by
  classical
  exact ∑ u : NonSink V S, sinkDegree G S u

theorem boundaryEdgeCount_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) :
    boundaryEdgeCount G S = by
      classical
      exact ∑ u : NonSink V S, sinkDegree G S u := rfl

/-- Minimum sink degree `\zeta^{(S)}(G) = \min_{u \notin S} z_u(G)` across non-sink vertices. -/
noncomputable def minSinkDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) [Nonempty (NonSink V S)] : ℕ := by
  classical
  exact Finset.univ.inf' Finset.univ_nonempty (sinkDegree G S)

theorem minSinkDegree_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) [Nonempty (NonSink V S)] :
    minSinkDegree G S = by
      classical
      exact Finset.univ.inf' Finset.univ_nonempty (sinkDegree G S) := rfl

theorem minSinkDegree_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) [Nonempty (NonSink V S)] (u : NonSink V S) :
    minSinkDegree G S ≤ sinkDegree G S u := by
  classical
  rw [minSinkDegree_def]
  convert Finset.inf'_le (sinkDegree G S) (Finset.mem_univ u)

theorem exists_sinkDegree_eq_minSinkDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) [Nonempty (NonSink V S)] :
    ∃ u : NonSink V S, sinkDegree G S u = minSinkDegree G S := by
  classical
  rw [minSinkDegree_def]
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (NonSink V S)))
    Finset.univ_nonempty (sinkDegree G S)
  exact ⟨u, hu.symm⟩

/-- Average sink degree `\vartheta^{(S)}(G) = \delta^{(S)}(G) / (n - s)` across non-sink
vertices. -/
noncomputable def avgSinkDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) : ℝ := by
  classical
  exact (boundaryEdgeCount G S : ℝ) / (Fintype.card (NonSink V S) : ℝ)

theorem avgSinkDegree_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) :
    avgSinkDegree G S = by
      classical
      exact (boundaryEdgeCount G S : ℝ) / (Fintype.card (NonSink V S) : ℝ) := rfl

theorem avgSinkDegree_nonneg {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) :
    0 ≤ avgSinkDegree G S := by
  classical
  rw [avgSinkDegree_def]; positivity

theorem avgSinkDegree_le_card_sinks {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) [Nonempty (NonSink V S)] :
    avgSinkDegree G S ≤ (#S : ℝ) := by
  classical
  rw [avgSinkDegree_def, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  have hsum : boundaryEdgeCount G S ≤ #S * Fintype.card (NonSink V S) := by
    rw [boundaryEdgeCount_def]
    calc ∑ u : NonSink V S, sinkDegree G S u
        ≤ ∑ _u : NonSink V S, #S := Finset.sum_le_sum fun u _ ↦ by
            rw [sinkDegree_eq_card_filter]; exact Finset.card_filter_le _ _
      _ = #S * Fintype.card (NonSink V S) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  exact_mod_cast hsum

end DegreesAndMatrix

end Papers.arxiv_2604_00624
