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

public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Papers.arxiv_2604_14673.OpsAndExtremal

import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.Nosal
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Spectral Theory of Signed Graphs, Switching Invariance, and Perturbations

Spectral preliminaries for signed graphs and signed bipartite graphs in `arXiv:2604.14673` under
standard Lean axioms: trace and sum-of-squares eigenvalue identities, the average-row-sum equitable
quotient matrix and spectrum inclusion, switching and switching-isomorphism invariance of
characteristic polynomials, eigenvalues, index, and spectral radius, sign-symmetric and bipartite
spectral symmetry, Zaslavsky's positive-cycle criterion for switching equivalence, existence of a
nonnegative unit eigenvector up to switching, Stanić's underlying-graph index bound and connected
balance rigidity, the Brunetti–Stanić edge-perturbation strict index inequalities, the bipartite
vertex-deletion Nosal bound, and existence of spectral-radius maximizers in $\mathbf{\Gamma}_{r,s}$.

## Main declarations

* **Equitable quotient matrices**: `equitableQuotientMatrix`,
  `isEquitablePartition_equitableQuotientMatrix`, `equitableQuotientMatrix_charpoly_dvd`,
  `equitableQuotientMatrix_setOf_isRoot_subset`, `equitableQuotientMatrix_roots_le`,
  `equitableQuotientMatrix_splits_charpoly`.
* **Trace and eigenvalue moments**: `SignedSimpleGraph.trace_adjMatrix`,
  `SignedSimpleGraph.trace_adjMatrix_mul_adjMatrix`, `SignedSimpleGraph.roots_charpoly_adjMatrix`,
  `SignedSimpleGraph.charpoly_adjMatrix_eq_prod`, `SignedSimpleGraph.sum_eigenvalues_eq_zero`,
  `SignedSimpleGraph.sum_sq_eigenvalues_eq_two_mul_card_edgeFinset`.
* **Switching invariance and sign-symmetry**:
  `SignedSimpleGraph.IsSwitchingEquiv.charpoly_adjMatrix_eq`,
  `SignedSimpleGraph.IsSwitchingEquiv.eigenvalues_eq`,
  `SignedSimpleGraph.IsSwitchingEquiv.index_eq`,
  `SignedSimpleGraph.IsSwitchingEquiv.spectralRadius_eq`,
  `SignedSimpleGraph.IsSwitchingIso.charpoly_adjMatrix_eq`,
  `SignedSimpleGraph.IsSwitchingIso.eigenvalues_eq`,
  `SignedSimpleGraph.IsSwitchingIso.index_eq`,
  `SignedSimpleGraph.IsSwitchingIso.spectralRadius_eq`,
  `SignedSimpleGraph.index_neg`, `SignedSimpleGraph.minEigenvalue_adjMatrix_neg`,
  `SignedSimpleGraph.IsSignSymmetric.index_eq_neg_minEigenvalue`,
  `SignedSimpleGraph.IsSignSymmetric.eigenvalues_last_eq_neg_index`,
  `SignedSimpleGraph.IsSignSymmetric.spectralRadius_eq_index`,
  `SignedSimpleGraph.spectralRadius_eq_index_of_isBipartite`,
  `SignedSimpleGraph.HasBipartiteSizes.spectralRadius_eq_index`.
* **Positive-cycle switching criterion and nonnegative eigenvectors**:
  `SignedSimpleGraph.isSwitchingEquiv_iff_forall_isPosCycle`,
  `SignedSimpleGraph.isSwitchingEquiv_iff_same_isPosCycle`,
  `SignedSimpleGraph.exists_isSwitchingEquiv_nonneg_unit_eigenvector`.
* **Underlying-graph index bound and edge perturbations**:
  `SignedSimpleGraph.index_le_adjSpectralRadius`,
  `SignedSimpleGraph.Connected.index_eq_adjSpectralRadius_iff_isBalanced`,
  `SignedSimpleGraph.dotProduct_adjMatrix_mulVec_le_index_mul`,
  `SignedSimpleGraph.rayleigh_eq_and_eigenvector_of_index_le`,
  `SignedSimpleGraph.index_lt_addPosEdge`,
  `SignedSimpleGraph.index_lt_deleteEdge_of_isNegEdge`,
  `SignedSimpleGraph.index_lt_flipEdge_of_isNegEdge`.
* **Vertex-deletion Nosal bound and extremal class $\mathbf{\Gamma}_{r,s}$**:
  `SignedSimpleGraph.index_le_sqrt_card_edgeFinset_deleteVerts_of_eq_zero`,
  `SignedSimpleGraph.InExtremalClass`, `inExtremalClass_extremalGraph`,
  `exists_maximizer_inExtremalClass`.

## Source correspondence

Corresponds to `signedbi-8.tex`:
* Section 1 (line 67): $\sum_{i=1}^n \lambda_i^2(\Gamma) = 2m$.
* Section 1 (lines 121–128): sign-symmetric and bipartite signed graphs satisfy
  $\rho(\Gamma) = \lambda_1(\Gamma) = -\lambda_n(\Gamma)$ (`\cite{BB,BC}`).
* Section 2, Lemma 2.1 (`\label{QM}`, lines 438–444): spectrum containment for the average-row-sum
  quotient matrix of an equitable partition (`\cite[Lemma 2.3.1]{BH}`).
* Section 2, Lemma 2.2 (`\label{under}`, lines 447–449): $\lambda_1(\Gamma) \le \lambda_1(G)$, with
  equality for connected $\Gamma$ iff $\Gamma$ is balanced (`\cite{St1}`).
* Section 2, Lemma 2.3 (`\label{SE}`, lines 453–455): switching equivalence iff identical class of
  positive cycles (`\cite{Z1}`).
* Section 2, Lemma 2.4 (`\label{same}`, lines 459–461): switching-equivalent signed graphs have the
  same spectrum (`\cite{Za}`).
* Section 2, Lemma 2.5 (`\label{L+}`, lines 467–469): switching equivalence to $\Gamma^*$ whose
  index admits a nonnegative eigenvector (`\cite{Stan,SL}`).
* Section 2, Lemma 2.6 (`\label{add}`, lines 476–479): strict index increase under positive edge
  addition, negative edge deletion, or negative edge sign reversal (`\cite{BS}`).
* Section 3 (lines 586–588) and Claim 3.3 (`\label{x2}`, lines 650–661): class
  $\mathbf{\Gamma}_{r,s}$, maximizer existence, and vertex-deletion spectral upper bound.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2604_14673

/-! ### 1. Average-Row-Sum Equitable Quotient Matrix -/

section EquitableQuotient

variable {V k : Type*} [Fintype V] [DecidableEq k]

/-- The average-row-sum quotient matrix of `B : Matrix V V ℝ` with respect to a partition
`π : V → k`, whose `(a, b)`-entry is the average of the cell row sums from fiber `a` into fiber
`b`. -/
noncomputable def equitableQuotientMatrix (π : V → k) (B : Matrix V V ℝ) : Matrix k k ℝ :=
  Matrix.of fun a b ↦
    (∑ i ∈ Finset.univ.filter (fun i ↦ π i = a),
      ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), B i j) /
    ((Finset.univ.filter (fun i ↦ π i = a)).card : ℝ)

/-- Definitional unfolding of `equitableQuotientMatrix`. -/
theorem equitableQuotientMatrix_def (π : V → k) (B : Matrix V V ℝ) :
    equitableQuotientMatrix π B =
      Matrix.of fun a b ↦
        (∑ i ∈ Finset.univ.filter (fun i ↦ π i = a),
          ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), B i j) /
        ((Finset.univ.filter (fun i ↦ π i = a)).card : ℝ) := rfl

/-- Entry formula for `equitableQuotientMatrix`. -/
@[simp, grind =]
theorem equitableQuotientMatrix_apply (π : V → k) (B : Matrix V V ℝ) (a b : k) :
    equitableQuotientMatrix π B a b =
      (∑ i ∈ Finset.univ.filter (fun i ↦ π i = a),
        ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), B i j) /
      ((Finset.univ.filter (fun i ↦ π i = a)).card : ℝ) := rfl

/-- When `π : V → k` has constant block row sums on every pair of fibers `(a, b)`, `π` is an
equitable partition of `B` with quotient matrix `equitableQuotientMatrix π B`. -/
theorem isEquitablePartition_equitableQuotientMatrix {π : V → k} {B : Matrix V V ℝ}
    (hrow : ∀ (a b : k) (i₁ i₂ : V), π i₁ = a → π i₂ = a →
      ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), B i₁ j =
        ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), B i₂ j) :
    Matrix.IsEquitablePartition π (equitableQuotientMatrix π B) B := by
  intro i₀ b
  set S : Finset V := Finset.univ.filter (fun i ↦ π i = π i₀)
  have hi₀ : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩
  have hcard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i₀, hi₀⟩).ne'
  have hsum :
      ∑ i ∈ S, ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), B i j =
        (S.card : ℝ) * ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), B i₀ j := by
    rw [Finset.sum_congr rfl fun i hi ↦
      hrow (π i₀) b i i₀ (Finset.mem_filter.mp hi).2 rfl, Finset.sum_const, nsmul_eq_mul]
  rw [equitableQuotientMatrix_apply, hsum, mul_div_cancel_left₀ _ hcard_ne]

/-- If `π : V → k` is surjective and has constant block row sums for `B`, then the characteristic
polynomial of `equitableQuotientMatrix π B` divides `B.charpoly`. -/
theorem equitableQuotientMatrix_charpoly_dvd [DecidableEq V] [Fintype k]
    {π : V → k} (hπ : Function.Surjective π) {B : Matrix V V ℝ}
    (hrow : ∀ (a b : k) (i₁ i₂ : V), π i₁ = a → π i₂ = a →
      ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), B i₁ j =
        ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), B i₂ j) :
    (equitableQuotientMatrix π B).charpoly ∣ B.charpoly :=
  (isEquitablePartition_equitableQuotientMatrix hrow).charpoly_dvd hπ

/-- Set-level real spectrum containment for `equitableQuotientMatrix π B` under a surjective
partition `π` with constant block row sums. -/
theorem equitableQuotientMatrix_setOf_isRoot_subset [DecidableEq V] [Fintype k]
    {π : V → k} (hπ : Function.Surjective π) {B : Matrix V V ℝ}
    (hrow : ∀ (a b : k) (i₁ i₂ : V), π i₁ = a → π i₂ = a →
      ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), B i₁ j =
        ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), B i₂ j) :
    {μ : ℝ | (equitableQuotientMatrix π B).charpoly.IsRoot μ} ⊆
      {μ : ℝ | B.charpoly.IsRoot μ} :=
  (isEquitablePartition_equitableQuotientMatrix hrow).setOf_isRoot_charpoly_subset hπ

/-- Multiset-level real root containment for `equitableQuotientMatrix π B` under a surjective
partition `π` with constant block row sums. -/
theorem equitableQuotientMatrix_roots_le [DecidableEq V] [Fintype k]
    {π : V → k} (hπ : Function.Surjective π) {B : Matrix V V ℝ}
    (hrow : ∀ (a b : k) (i₁ i₂ : V), π i₁ = a → π i₂ = a →
      ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), B i₁ j =
        ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), B i₂ j) :
    (equitableQuotientMatrix π B).charpoly.roots ≤ B.charpoly.roots :=
  (isEquitablePartition_equitableQuotientMatrix hrow).roots_charpoly_le hπ

/-- For a real symmetric matrix `B` and surjective equitable partition `π`, the characteristic
polynomial of `equitableQuotientMatrix π B` splits completely over `ℝ`. -/
theorem equitableQuotientMatrix_splits_charpoly [Fintype k]
    {π : V → k} (hπ : Function.Surjective π) {B : Matrix V V ℝ} (hB : B.IsSymm)
    (hrow : ∀ (a b : k) (i₁ i₂ : V), π i₁ = a → π i₂ = a →
      ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), B i₁ j =
        ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), B i₂ j) :
    (equitableQuotientMatrix π B).charpoly.Splits :=
  (isEquitablePartition_equitableQuotientMatrix hrow).splits_charpoly hπ
    (Matrix.isHermitian_iff_isSymm.mpr hB)

end EquitableQuotient

namespace SignedSimpleGraph

/-! ### 2. Trace and Sum-of-Squares Eigenvalue Identities -/

section Moments

variable {V : Type*} [Fintype V]

/-- The trace of the signed adjacency matrix `Γ.adjMatrix` is `0`. -/
@[simp, grind =]
theorem trace_adjMatrix (Γ : SignedSimpleGraph V) : Γ.adjMatrix.trace = 0 := by
  simp [Matrix.trace, Matrix.diag_apply]

/-- The trace of `Γ.adjMatrix * Γ.adjMatrix` equals twice the number of edges of `Γ.graph`. -/
theorem trace_adjMatrix_mul_adjMatrix (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] :
    (Γ.adjMatrix * Γ.adjMatrix).trace = 2 * (Γ.graph.edgeFinset.card : ℝ) := by
  have hsq : ∀ u v : V, Γ.adjMatrix u v ^ 2 = if Γ.graph.Adj u v then 1 else 0 := fun u v ↦ by
    by_cases h : Γ.graph.Adj u v
    · rcases Γ.edgeSign_eq_one_or_neg_one h with hs | hs <;> simp [h, hs]
    · simp [h]
  calc
    (Γ.adjMatrix * Γ.adjMatrix).trace
        = ∑ u : V, ∑ v : V, Γ.adjMatrix u v * Γ.adjMatrix v u := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    _ = ∑ u : V, ∑ v : V, Γ.adjMatrix u v ^ 2 :=
          Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
            rw [Γ.isSymm_adjMatrix.apply u v, sq]
    _ = ∑ u : V, ∑ v : V, (if Γ.graph.Adj u v then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hsq u v
    _ = ∑ u : V, (Γ.graph.degree u : ℝ) := Finset.sum_congr rfl fun u _ ↦ by
          rw [Finset.sum_boole, ← SimpleGraph.neighborFinset_eq_filter,
            SimpleGraph.card_neighborFinset_eq_degree]
    _ = 2 * (Γ.graph.edgeFinset.card : ℝ) := by
          exact_mod_cast Γ.graph.sum_degrees_eq_twice_card_edges

/-- The multiset of real roots of `Γ.adjMatrix.charpoly` coincides with the multiset of entries of
`Γ.eigenvalues`. -/
theorem roots_charpoly_adjMatrix [DecidableEq V] (Γ : SignedSimpleGraph V) :
    Γ.adjMatrix.charpoly.roots = Multiset.map Γ.eigenvalues Finset.univ.val := by
  simpa [eigenvalues_def] using Γ.isHermitian_adjMatrix.roots_charpoly_eq_eigenvalues₀

/-- Linear factorization of `Γ.adjMatrix.charpoly` over `ℝ` into its real eigenvalues. -/
theorem charpoly_adjMatrix_eq_prod [DecidableEq V] (Γ : SignedSimpleGraph V) :
    Γ.adjMatrix.charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (Γ.eigenvalues i)) := by
  rw [Γ.isHermitian_adjMatrix.charpoly_eq]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    _ _ fun _ ↦ rfl

/-- The sum of the eigenvalues of any finite signed graph is `0`. -/
theorem sum_eigenvalues_eq_zero [DecidableEq V] (Γ : SignedSimpleGraph V) :
    ∑ i : Fin (Fintype.card V), Γ.eigenvalues i = 0 := by
  have hsum : ∑ i : Fin (Fintype.card V), Γ.eigenvalues i =
      ∑ v : V, Γ.isHermitian_adjMatrix.eigenvalues v :=
    (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl).symm
  rw [hsum]
  simpa [Γ.trace_adjMatrix] using Γ.isHermitian_adjMatrix.trace_eq_sum_eigenvalues.symm

/-- Trace-square identity for a finite signed graph: the sum of the squares of its eigenvalues
equals twice the number of edges of its underlying graph. -/
theorem sum_sq_eigenvalues_eq_two_mul_card_edgeFinset [DecidableEq V] (Γ : SignedSimpleGraph V)
    [DecidableRel Γ.graph.Adj] :
    ∑ i : Fin (Fintype.card V), Γ.eigenvalues i ^ 2 = 2 * (Γ.graph.edgeFinset.card : ℝ) := by
  let hH := Γ.isHermitian_adjMatrix
  let U : Matrix V V ℝ := hH.eigenvectorUnitary
  let D : Matrix V V ℝ := Matrix.diagonal hH.eigenvalues
  have hspec : Γ.adjMatrix = U * D * star U := by simpa [U, D] using hH.spectral_theorem
  have hstarU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
  have hsum_eq : ∑ i : Fin (Fintype.card V), Γ.eigenvalues i ^ 2 =
      ∑ v : V, hH.eigenvalues v ^ 2 :=
    (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl).symm
  rw [hsum_eq, ← Γ.trace_adjMatrix_mul_adjMatrix]
  symm
  calc
    (Γ.adjMatrix * Γ.adjMatrix).trace
        = ((U * D * star U) * (U * D * star U)).trace := by rw [← hspec]
    _ = (U * (D * (star U * U) * D) * star U).trace := by simp only [Matrix.mul_assoc]
    _ = (U * (D * D) * star U).trace := by rw [hstarU, Matrix.mul_one]
    _ = (star U * (U * (D * D))).trace := Matrix.trace_mul_comm _ _
    _ = ((star U * U) * (D * D)).trace := by rw [Matrix.mul_assoc]
    _ = (D * D).trace := by rw [hstarU, Matrix.one_mul]
    _ = ∑ v : V, hH.eigenvalues v ^ 2 := by
          simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, sq]

end Moments

/-! ### 3. Switching Invariance of Spectrum and Sign-Symmetry -/

section SwitchingSpectrum

variable {V V₁ V₂ : Type*}

private noncomputable def switchSignVec (U : Set V) (v : V) : ℝ := by
  classical exact if v ∈ U then -1 else 1

private lemma switchSignVec_eq_one_or_neg_one (U : Set V) (v : V) :
    switchSignVec U v = 1 ∨ switchSignVec U v = -1 := by
  dsimp [switchSignVec]; split_ifs <;> simp

private lemma switchSignVec_mul_self (U : Set V) (v : V) :
    switchSignVec U v * switchSignVec U v = 1 := by
  rcases switchSignVec_eq_one_or_neg_one U v with h | h <;> simp [h]

private lemma diagonal_switchSignVec_mul_self [Fintype V] [DecidableEq V] (U : Set V) :
    Matrix.diagonal (switchSignVec U) * Matrix.diagonal (switchSignVec U) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext v; exact switchSignVec_mul_self U v

private lemma adjMatrix_switch_eq_conj_diagonal [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) (U : Set V) :
    (Γ.switch U).adjMatrix =
      Matrix.diagonal (switchSignVec U) * Γ.adjMatrix * Matrix.diagonal (switchSignVec U) := by
  classical
  ext u v
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, adjMatrix_switch_apply]
  dsimp [switchSignVec]

/-- On an empty vertex type, the index of any signed graph is `0`. -/
@[simp, grind =]
theorem index_isEmpty [Fintype V] [IsEmpty V] (Γ : SignedSimpleGraph V) : Γ.index = 0 := by
  rw [index_def, Matrix.IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]

private lemma minEigenvalue_adjMatrix_isEmpty [Fintype V] [IsEmpty V] (Γ : SignedSimpleGraph V) :
    Γ.isSymm_adjMatrix.minEigenvalue = 0 := by
  rw [Matrix.IsSymm.minEigenvalue_def, Set.range_eq_empty, Real.sInf_empty]

/-- The index of any finite signed graph is nonnegative. -/
theorem index_nonneg [Fintype V] (Γ : SignedSimpleGraph V) : 0 ≤ Γ.index := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · obtain ⟨v₀⟩ := hV
    let e : V → ℝ := Pi.single v₀ 1
    have he1 : e ⬝ᵥ e = 1 := by simp [e]
    have he0 : e ⬝ᵥ (Γ.adjMatrix *ᵥ e) = 0 := by
      simp [e, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hle := Γ.isSymm_adjMatrix.dotProduct_mulVec_le_maxEigenvalue_mul e
    rw [he0, he1, mul_one] at hle; exact hle

/-- Vertex-set switching preserves the characteristic polynomial of `Γ.adjMatrix`. -/
theorem charpoly_adjMatrix_switch [Fintype V] [DecidableEq V] (Γ : SignedSimpleGraph V)
    (U : Set V) : ((Γ.switch U).adjMatrix).charpoly = Γ.adjMatrix.charpoly := by
  rw [adjMatrix_switch_eq_conj_diagonal, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    diagonal_switchSignVec_mul_self, Matrix.one_mul]

/-- Vertex-set switching preserves the ordered eigenvalue tuple `Γ.eigenvalues`. -/
@[simp, grind =]
theorem eigenvalues_switch [Fintype V] [DecidableEq V] (Γ : SignedSimpleGraph V) (U : Set V) :
    (Γ.switch U).eigenvalues = Γ.eigenvalues := by
  funext i
  have h := Γ.isHermitian_adjMatrix.eigenvalues₀_conj_diagonal_sign
    (switchSignVec_eq_one_or_neg_one U) i
  have heq : (Γ.switch U).eigenvalues i =
      (Γ.isHermitian_adjMatrix.conj_diagonal (switchSignVec U)).eigenvalues₀ i := by
    rw [eigenvalues_def]; congr 1; exact adjMatrix_switch_eq_conj_diagonal Γ U
  exact heq.trans h

/-- Switching-equivalent finite signed graphs have identical characteristic polynomials. -/
theorem IsSwitchingEquiv.charpoly_adjMatrix_eq [Fintype V] [DecidableEq V]
    {Γ₁ Γ₂ : SignedSimpleGraph V} (h : Γ₁.IsSwitchingEquiv Γ₂) :
    Γ₁.adjMatrix.charpoly = Γ₂.adjMatrix.charpoly := by
  obtain ⟨U, rfl⟩ := h; exact (Γ₁.charpoly_adjMatrix_switch U).symm

/-- Switching-equivalent finite signed graphs have identical ordered eigenvalue tuples. -/
theorem IsSwitchingEquiv.eigenvalues_eq [Fintype V] [DecidableEq V]
    {Γ₁ Γ₂ : SignedSimpleGraph V} (h : Γ₁.IsSwitchingEquiv Γ₂) :
    Γ₁.eigenvalues = Γ₂.eigenvalues := by
  obtain ⟨U, rfl⟩ := h; exact (Γ₁.eigenvalues_switch U).symm

/-- Switching-equivalent finite signed graphs have equal indices. -/
theorem IsSwitchingEquiv.index_eq [Fintype V] {Γ₁ Γ₂ : SignedSimpleGraph V}
    (h : Γ₁.IsSwitchingEquiv Γ₂) : Γ₁.index = Γ₂.index := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [index_isEmpty, index_isEmpty]
  · rw [index_eq_eigenvalues_zero, index_eq_eigenvalues_zero, h.eigenvalues_eq]

/-- Switching-equivalent finite signed graphs have equal minimum eigenvalues. -/
theorem IsSwitchingEquiv.minEigenvalue_adjMatrix_eq [Fintype V] {Γ₁ Γ₂ : SignedSimpleGraph V}
    (h : Γ₁.IsSwitchingEquiv Γ₂) :
    Γ₁.isSymm_adjMatrix.minEigenvalue = Γ₂.isSymm_adjMatrix.minEigenvalue := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [minEigenvalue_adjMatrix_isEmpty, minEigenvalue_adjMatrix_isEmpty]
  · rw [minEigenvalue_adjMatrix_eq_eigenvalues_last, minEigenvalue_adjMatrix_eq_eigenvalues_last,
      h.eigenvalues_eq]

/-- Switching-equivalent finite signed graphs have equal spectral radii. -/
theorem IsSwitchingEquiv.spectralRadius_eq [Fintype V] {Γ₁ Γ₂ : SignedSimpleGraph V}
    (h : Γ₁.IsSwitchingEquiv Γ₂) : Γ₁.spectralRadius = Γ₂.spectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [spectralRadius_isEmpty, spectralRadius_isEmpty]
  · rw [spectralRadius_eq_max, spectralRadius_eq_max, h.index_eq, h.minEigenvalue_adjMatrix_eq]

/-- Vertex-set switching preserves the index of a finite signed graph. -/
@[simp, grind =]
theorem index_switch [Fintype V] (Γ : SignedSimpleGraph V) (U : Set V) :
    (Γ.switch U).index = Γ.index :=
  (Γ.isSwitchingEquiv_switch U).symm.index_eq

/-- Vertex-set switching preserves the spectral radius of a finite signed graph. -/
@[simp, grind =]
theorem spectralRadius_switch [Fintype V] (Γ : SignedSimpleGraph V) (U : Set V) :
    (Γ.switch U).spectralRadius = Γ.spectralRadius :=
  (Γ.isSwitchingEquiv_switch U).symm.spectralRadius_eq

private lemma adjMatrix_mapEquiv_eq_reindex (Γ : SignedSimpleGraph V₁) (e : V₁ ≃ V₂) :
    (Γ.mapEquiv e).adjMatrix = Matrix.reindex e e Γ.adjMatrix := by ext u v; simp

/-- Relabeling vertices along `e : V₁ ≃ V₂` preserves the characteristic polynomial of
`Γ.adjMatrix`. -/
theorem charpoly_adjMatrix_mapEquiv [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (Γ : SignedSimpleGraph V₁) (e : V₁ ≃ V₂) :
    ((Γ.mapEquiv e).adjMatrix).charpoly = Γ.adjMatrix.charpoly := by
  rw [adjMatrix_mapEquiv_eq_reindex, Matrix.charpoly_reindex]

/-- Relabeling vertices along `e : V₁ ≃ V₂` preserves the ordered eigenvalue tuple up to
`finCongr`. -/
theorem eigenvalues_mapEquiv [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (Γ : SignedSimpleGraph V₁) (e : V₁ ≃ V₂) :
    Γ.eigenvalues = (Γ.mapEquiv e).eigenvalues ∘ finCongr (Fintype.card_congr e) := by
  have hlist : List.ofFn Γ.eigenvalues = List.ofFn (Γ.mapEquiv e).eigenvalues := by
    rw [eigenvalues_def, eigenvalues_def,
      ← Γ.isHermitian_adjMatrix.sort_roots_charpoly_eq_eigenvalues₀,
      ← (Γ.mapEquiv e).isHermitian_adjMatrix.sort_roots_charpoly_eq_eigenvalues₀,
      Γ.charpoly_adjMatrix_mapEquiv e]
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hi₂ : i.val < Fintype.card V₂ := Fintype.card_congr e ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hi₂, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg (Γ.mapEquiv e).eigenvalues (Fin.ext rfl))

/-- Switching-isomorphic finite signed graphs have equal vertex cardinalities. -/
theorem IsSwitchingIso.card_eq [Fintype V₁] [Fintype V₂]
    {Γ₁ : SignedSimpleGraph V₁} {Γ₂ : SignedSimpleGraph V₂} (h : Γ₁.IsSwitchingIso Γ₂) :
    Fintype.card V₁ = Fintype.card V₂ := by
  obtain ⟨e, _⟩ := h; exact Fintype.card_congr e

/-- Switching-isomorphic finite signed graphs have identical characteristic polynomials. -/
theorem IsSwitchingIso.charpoly_adjMatrix_eq [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {Γ₁ : SignedSimpleGraph V₁} {Γ₂ : SignedSimpleGraph V₂}
    (h : Γ₁.IsSwitchingIso Γ₂) : Γ₁.adjMatrix.charpoly = Γ₂.adjMatrix.charpoly := by
  obtain ⟨e, hsw⟩ := h
  exact (Γ₁.charpoly_adjMatrix_mapEquiv e).symm.trans hsw.charpoly_adjMatrix_eq

/-- Switching-isomorphic finite signed graphs have identical ordered eigenvalue tuples up to
`finCongr`. -/
theorem IsSwitchingIso.eigenvalues_eq [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {Γ₁ : SignedSimpleGraph V₁} {Γ₂ : SignedSimpleGraph V₂} (h : Γ₁.IsSwitchingIso Γ₂) :
    Γ₁.eigenvalues = Γ₂.eigenvalues ∘ finCongr h.card_eq := by
  obtain ⟨e, hsw⟩ := id h
  rw [Γ₁.eigenvalues_mapEquiv e, hsw.eigenvalues_eq]

/-- Switching-isomorphic finite signed graphs have equal indices. -/
theorem IsSwitchingIso.index_eq [Fintype V₁] [Fintype V₂]
    {Γ₁ : SignedSimpleGraph V₁} {Γ₂ : SignedSimpleGraph V₂} (h : Γ₁.IsSwitchingIso Γ₂) :
    Γ₁.index = Γ₂.index := by
  classical
  obtain ⟨e, -⟩ := id h
  rcases isEmpty_or_nonempty V₁ with hV₁ | hV₁
  · have : IsEmpty V₂ := e.symm.isEmpty
    rw [index_isEmpty, index_isEmpty]
  · have : Nonempty V₂ := hV₁.map e
    rw [index_eq_eigenvalues_zero, index_eq_eigenvalues_zero, h.eigenvalues_eq]; rfl

/-- Switching-isomorphic finite signed graphs have equal minimum eigenvalues. -/
theorem IsSwitchingIso.minEigenvalue_adjMatrix_eq [Fintype V₁] [Fintype V₂]
    {Γ₁ : SignedSimpleGraph V₁} {Γ₂ : SignedSimpleGraph V₂} (h : Γ₁.IsSwitchingIso Γ₂) :
    Γ₁.isSymm_adjMatrix.minEigenvalue = Γ₂.isSymm_adjMatrix.minEigenvalue := by
  classical
  obtain ⟨e, -⟩ := id h
  rcases isEmpty_or_nonempty V₁ with hV₁ | hV₁
  · have : IsEmpty V₂ := e.symm.isEmpty
    rw [minEigenvalue_adjMatrix_isEmpty, minEigenvalue_adjMatrix_isEmpty]
  · have : Nonempty V₂ := hV₁.map e
    rw [minEigenvalue_adjMatrix_eq_eigenvalues_last, minEigenvalue_adjMatrix_eq_eigenvalues_last,
      h.eigenvalues_eq]
    exact congrArg Γ₂.eigenvalues (Fin.ext (by simp [h.card_eq]))

/-- Switching-isomorphic finite signed graphs have equal spectral radii. -/
theorem IsSwitchingIso.spectralRadius_eq [Fintype V₁] [Fintype V₂]
    {Γ₁ : SignedSimpleGraph V₁} {Γ₂ : SignedSimpleGraph V₂} (h : Γ₁.IsSwitchingIso Γ₂) :
    Γ₁.spectralRadius = Γ₂.spectralRadius := by
  obtain ⟨e, -⟩ := id h
  rcases isEmpty_or_nonempty V₁ with hV₁ | hV₁
  · have : IsEmpty V₂ := e.symm.isEmpty
    rw [spectralRadius_isEmpty, spectralRadius_isEmpty]
  · have : Nonempty V₂ := hV₁.map e
    rw [spectralRadius_eq_max, spectralRadius_eq_max, h.index_eq, h.minEigenvalue_adjMatrix_eq]

/-- Relabeling vertices along `e : V₁ ≃ V₂` preserves the index of a finite signed graph. -/
@[simp, grind =]
theorem index_mapEquiv [Fintype V₁] [Fintype V₂] (Γ : SignedSimpleGraph V₁) (e : V₁ ≃ V₂) :
    (Γ.mapEquiv e).index = Γ.index :=
  (IsIso.isSwitchingIso ⟨e, rfl⟩).symm.index_eq

/-- Relabeling vertices along `e : V₁ ≃ V₂` preserves the spectral radius of a finite signed
graph. -/
@[simp, grind =]
theorem spectralRadius_mapEquiv [Fintype V₁] [Fintype V₂] (Γ : SignedSimpleGraph V₁)
    (e : V₁ ≃ V₂) : (Γ.mapEquiv e).spectralRadius = Γ.spectralRadius :=
  (IsIso.isSwitchingIso ⟨e, rfl⟩).symm.spectralRadius_eq

/-- Edge negation reverses and negates the ordered eigenvalue tuple of a finite signed graph. -/
theorem eigenvalues_neg [Fintype V] [DecidableEq V] (Γ : SignedSimpleGraph V)
    (i : Fin (Fintype.card V)) :
    Γ.neg.eigenvalues i = -Γ.eigenvalues (Fin.rev i) := by
  have heq : Γ.neg.eigenvalues i = Γ.isHermitian_adjMatrix.neg.eigenvalues₀ i := by
    rw [eigenvalues_def]; congr 1; exact Γ.adjMatrix_neg
  exact heq.trans (Γ.isHermitian_adjMatrix.eigenvalues₀_neg i)

/-- On a nonempty finite vertex set, the index of `-Γ` equals minus the minimum eigenvalue of
`Γ.adjMatrix`. -/
theorem index_neg [Fintype V] [Nonempty V] (Γ : SignedSimpleGraph V) :
    Γ.neg.index = -Γ.isSymm_adjMatrix.minEigenvalue := by
  classical
  rw [index_eq_eigenvalues_zero, minEigenvalue_adjMatrix_eq_eigenvalues_last, eigenvalues_neg]
  congr 2

/-- On a nonempty finite vertex set, the minimum eigenvalue of `(-Γ).adjMatrix` equals minus the
index of `Γ`. -/
theorem minEigenvalue_adjMatrix_neg [Fintype V] [Nonempty V] (Γ : SignedSimpleGraph V) :
    Γ.neg.isSymm_adjMatrix.minEigenvalue = -Γ.index := by
  have h := index_neg Γ.neg; rw [neg_neg] at h; linarith

/-- Edge negation preserves the spectral radius of a finite signed graph. -/
@[simp, grind =]
theorem spectralRadius_neg [Fintype V] (Γ : SignedSimpleGraph V) :
    Γ.neg.spectralRadius = Γ.spectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [spectralRadius_isEmpty, spectralRadius_isEmpty]
  · rw [spectralRadius_eq_max, spectralRadius_eq_max, index_neg, minEigenvalue_adjMatrix_neg,
      _root_.neg_neg, max_comm]

/-- A sign-symmetric finite signed graph has spectrum symmetric about zero. -/
theorem IsSignSymmetric.eigenvalues_rev [Fintype V] [DecidableEq V] {Γ : SignedSimpleGraph V}
    (h : Γ.IsSignSymmetric) (i : Fin (Fintype.card V)) :
    Γ.eigenvalues (Fin.rev i) = -Γ.eigenvalues i := by
  have heq := congrFun h.eigenvalues_eq i; rw [eigenvalues_neg] at heq; linarith

/-- For a sign-symmetric signed graph on a nonempty finite vertex set, `Γ.index` equals minus the
minimum eigenvalue of `Γ.adjMatrix`. -/
theorem IsSignSymmetric.index_eq_neg_minEigenvalue [Fintype V] [Nonempty V]
    {Γ : SignedSimpleGraph V} (h : Γ.IsSignSymmetric) :
    Γ.index = -Γ.isSymm_adjMatrix.minEigenvalue := by
  rw [← index_neg, h.index_eq]

/-- For a sign-symmetric signed graph on a nonempty finite vertex set, the minimum eigenvalue of
`Γ.adjMatrix` equals `-Γ.index`. -/
theorem IsSignSymmetric.minEigenvalue_eq_neg_index [Fintype V] [Nonempty V]
    {Γ : SignedSimpleGraph V} (h : Γ.IsSignSymmetric) :
    Γ.isSymm_adjMatrix.minEigenvalue = -Γ.index := by
  linarith [h.index_eq_neg_minEigenvalue]

/-- For a sign-symmetric signed graph on a nonempty finite vertex set, the smallest eigenvalue
equals `-Γ.index`. -/
theorem IsSignSymmetric.eigenvalues_last_eq_neg_index [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : SignedSimpleGraph V} (h : Γ.IsSignSymmetric) :
    Γ.eigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = -Γ.index := by
  rw [← minEigenvalue_adjMatrix_eq_eigenvalues_last, h.minEigenvalue_eq_neg_index]

/-- Every finite sign-symmetric signed graph has spectral radius equal to its index. -/
theorem IsSignSymmetric.spectralRadius_eq_index [Fintype V] {Γ : SignedSimpleGraph V}
    (h : Γ.IsSignSymmetric) : Γ.spectralRadius = Γ.index := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [spectralRadius_isEmpty, index_isEmpty]
  · rw [spectralRadius_eq_max, ← h.index_eq_neg_minEigenvalue, max_self]

/-- Every finite signed bipartite graph has spectral radius equal to its index. -/
theorem spectralRadius_eq_index_of_isBipartite [Fintype V] {Γ : SignedSimpleGraph V}
    (h : Γ.graph.IsBipartite) : Γ.spectralRadius = Γ.index :=
  (isSignSymmetric_of_isBipartite h).spectralRadius_eq_index

/-- Every finite signed `(r, s)`-bipartite graph has spectral radius equal to its index. -/
theorem HasBipartiteSizes.spectralRadius_eq_index [Fintype V] {Γ : SignedSimpleGraph V} {r s : ℕ}
    (h : Γ.HasBipartiteSizes r s) : Γ.spectralRadius = Γ.index :=
  h.isSignSymmetric.spectralRadius_eq_index

end SwitchingSpectrum

/-! ### 4. Zaslavsky's Positive-Cycle Criterion and Nonnegative Eigenvectors -/

section PositiveCyclesAndEigenvector

variable {V : Type*}

private def signMul {G : SimpleGraph V} (σ₁ σ₂ : G.EdgeLabeling ℤˣ) : G.EdgeLabeling ℤˣ :=
  fun e ↦ σ₁ e * σ₂ e

private lemma walk_sign_signMul {G : SimpleGraph V} (σ₁ σ₂ : G.EdgeLabeling ℤˣ) :
    ∀ {a b : V} (w : G.Walk a b), w.sign (signMul σ₁ σ₂) = w.sign σ₁ * w.sign σ₂
  | _, _, .nil => rfl
  | _, _, .cons hab q => by
    rw [SimpleGraph.Walk.sign_cons, SimpleGraph.Walk.sign_cons, SimpleGraph.Walk.sign_cons,
      walk_sign_signMul σ₁ σ₂ q]
    change (σ₁ ⟨_, hab⟩ * σ₂ ⟨_, hab⟩) * (q.sign σ₁ * q.sign σ₂) =
      (σ₁ ⟨_, hab⟩ * q.sign σ₁) * (σ₂ ⟨_, hab⟩ * q.sign σ₂)
    ac_rfl

/-- Two edge signatures `σ₁, σ₂` on the same underlying simple graph `G` produce
switching-equivalent signed graphs if and only if they have the same positive cycles. -/
theorem isSwitchingEquiv_iff_forall_isPosCycle {G : SimpleGraph V}
    (σ₁ σ₂ : G.EdgeLabeling ℤˣ) :
    (⟨G, σ₁⟩ : SignedSimpleGraph V).IsSwitchingEquiv ⟨G, σ₂⟩ ↔
      ∀ (u : V) (c : G.Walk u u),
        (⟨G, σ₁⟩ : SignedSimpleGraph V).IsPosCycle c ↔
          (⟨G, σ₂⟩ : SignedSimpleGraph V).IsPosCycle c := by
  let Γ₁ : SignedSimpleGraph V := ⟨G, σ₁⟩
  let Γ₂ : SignedSimpleGraph V := ⟨G, σ₂⟩
  constructor
  · rintro ⟨U, hU⟩ u c
    have hsign : (Γ₁.switch U).sign = σ₂ := eq_of_heq (SignedSimpleGraph.mk.inj hU).2
    change Γ₁.IsPosCycle c ↔ (c.IsCycle ∧ c.sign σ₂ = 1)
    rw [← hsign]; exact (Γ₁.isPosCycle_switch_iff U c).symm
  · intro hpos
    let τ : SignedSimpleGraph V := ⟨G, signMul σ₁ σ₂⟩
    have hbal : τ.IsBalanced := by
      intro u c hc
      rw [walk_sign_signMul σ₁ σ₂ c]
      rcases Int.units_eq_one_or (c.sign σ₁) with hs₁ | hs₁
      · simp [hs₁, ((hpos u c).mp ⟨hc, hs₁⟩).2]
      · rcases Int.units_eq_one_or (c.sign σ₂) with hs₂ | hs₂
        · have hs₁' : c.sign σ₁ = 1 := ((hpos u c).mpr ⟨hc, hs₂⟩).2
          rw [hs₁] at hs₁'; exact absurd hs₁' (by decide)
        · simp [hs₁, hs₂]
    obtain ⟨U, hU⟩ := (isBalanced_iff_isSwitchingEquiv_allPos τ).mp hbal
    refine ⟨U, SignedSimpleGraph.ext rfl (heq_of_eq ?_)⟩
    refine SimpleGraph.EdgeLabeling.ext_get fun x y hxy ↦ ?_
    have hτU : (τ.switch U).edgeSign hxy = 1 := by
      have hsig : (τ.switch U).sign = SimpleGraph.allPositiveSignature G :=
        eq_of_heq (SignedSimpleGraph.mk.inj hU).2
      change (τ.switch U).sign.get x y hxy = 1; rw [hsig]; rfl
    classical
    change (Γ₁.switch U).edgeSign hxy = Γ₂.edgeSign hxy
    rw [edgeSign_switch τ U hxy] at hτU; rw [edgeSign_switch Γ₁ U hxy]
    have hτ_edge : τ.edgeSign hxy = Γ₁.edgeSign hxy * Γ₂.edgeSign hxy := rfl
    rw [hτ_edge] at hτU
    rcases Γ₁.edgeSign_eq_one_or_neg_one hxy with h₁ | h₁ <;>
      rcases Γ₂.edgeSign_eq_one_or_neg_one hxy with h₂ | h₂ <;>
      split_ifs at hτU ⊢ <;> simp_all

/-- **Zaslavsky's switching-equivalence criterion**: two signed graphs `Γ₁` and `Γ₂` on `V` are
switching equivalent if and only if they have the same underlying graph and the same positive
cycles. -/
theorem isSwitchingEquiv_iff_same_isPosCycle (Γ₁ Γ₂ : SignedSimpleGraph V) :
    Γ₁.IsSwitchingEquiv Γ₂ ↔
      ∃ hG : Γ₁.graph = Γ₂.graph,
        ∀ (u : V) (c : Γ₁.graph.Walk u u), Γ₁.IsPosCycle c ↔ Γ₂.IsPosCycle (hG ▸ c) := by
  cases Γ₁ with | mk G₁ σ₁ =>
  cases Γ₂ with | mk G₂ σ₂ =>
  constructor
  · intro h; have hG : G₁ = G₂ := h.graph_eq; subst hG
    exact ⟨rfl, (isSwitchingEquiv_iff_forall_isPosCycle σ₁ σ₂).mp h⟩
  · rintro ⟨hG, hpos⟩; dsimp only at hG; subst hG
    exact (isSwitchingEquiv_iff_forall_isPosCycle σ₁ σ₂).mpr hpos

/-- Every signed graph `Γ` on a nonempty finite vertex set is switching equivalent to a signed
graph `Γstar` whose index admits a nonnegative Euclidean unit eigenvector. -/
theorem exists_isSwitchingEquiv_nonneg_unit_eigenvector [Fintype V] [Nonempty V]
    (Γ : SignedSimpleGraph V) :
    ∃ Γstar : SignedSimpleGraph V, Γ.IsSwitchingEquiv Γstar ∧
      ∃ x : V → ℝ, (∀ v, 0 ≤ x v) ∧ x ⬝ᵥ x = 1 ∧ Γstar.adjMatrix *ᵥ x = Γstar.index • x := by
  classical
  obtain ⟨y, hy1, hy_eig⟩ := Γ.isSymm_adjMatrix.exists_unit_eigenvector_maxEigenvalue
  let U : Set V := {v : V | y v < 0}
  let Γstar : SignedSimpleGraph V := Γ.switch U
  let x : V → ℝ := fun v ↦ |y v|
  let θ : V → ℝ := fun v ↦ if v ∈ U then -1 else 1
  have hθx : ∀ v : V, θ v * x v = y v := fun v ↦ by
    dsimp [θ, x, U]; split_ifs with hv
    · rw [abs_of_neg hv]; ring
    · rw [abs_of_nonneg (not_lt.mp hv), one_mul]
  have hθy : ∀ v : V, θ v * y v = x v := fun v ↦ by
    dsimp [θ, x, U]; split_ifs with hv
    · rw [abs_of_neg hv]; ring
    · rw [abs_of_nonneg (not_lt.mp hv), one_mul]
  refine ⟨Γstar, Γ.isSwitchingEquiv_switch U, x, fun v ↦ abs_nonneg (y v), ?_, ?_⟩
  · calc
      x ⬝ᵥ x = ∑ v : V, |y v| * |y v| := rfl
      _ = ∑ v : V, y v * y v := Finset.sum_congr rfl fun v _ ↦ abs_mul_abs_self (y v)
      _ = 1 := hy1
  · rw [index_switch]; ext u
    simp only [Γstar, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ v : V, (Γ.switch U).adjMatrix u v * x v
          = ∑ v : V, θ u * (Γ.adjMatrix u v * (θ v * x v)) :=
            Finset.sum_congr rfl fun v _ ↦ by rw [adjMatrix_switch_apply]; dsimp [θ]; ring
      _ = θ u * ∑ v : V, Γ.adjMatrix u v * y v := by
            rw [← Finset.mul_sum]
            exact congrArg (θ u * ·) (Finset.sum_congr rfl fun v _ ↦ by rw [hθx v])
      _ = θ u * (Γ.index * y u) := by
            simpa [Matrix.mulVec, dotProduct, index_def] using
              congrArg (θ u * ·) (congrFun hy_eig u)
      _ = Γ.index * x u := by rw [← mul_left_comm, hθy u]

end PositiveCyclesAndEigenvector

/-! ### 5. Underlying-Graph Index Bound and Connected Balance Rigidity -/

section UnderlyingBound

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private lemma adjMatrix_quad_term_le (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj]
    (x : V → ℝ) (u v : V) :
    Γ.adjMatrix u v * x u * x v ≤ Γ.graph.adjMatrix ℝ u v * |x u| * |x v| := by
  by_cases h : Γ.graph.Adj u v
  · rw [Γ.adjMatrix_apply_of_adj h, SimpleGraph.adjMatrix_apply,
      ite_eq_left_iff.mpr fun hn ↦ (hn h).elim, one_mul, ← abs_mul]
    rcases Γ.edgeSign_eq_one_or_neg_one h with hs | hs
    · rw [hs]; simpa using le_abs_self (x u * x v)
    · rw [hs]; simpa [neg_mul] using neg_le_abs (x u * x v)
  · rw [Γ.adjMatrix_apply_of_not_adj h, SimpleGraph.adjMatrix_apply,
      ite_eq_right_iff.mpr fun ha ↦ (h ha).elim]
    ring_nf; exact le_rfl

private lemma dotProduct_adjMatrix_le_graph_adjMatrix_abs (Γ : SignedSimpleGraph V)
    [DecidableRel Γ.graph.Adj] (x : V → ℝ) :
    x ⬝ᵥ (Γ.adjMatrix *ᵥ x) ≤ (fun v ↦ |x v|) ⬝ᵥ (Γ.graph.adjMatrix ℝ *ᵥ fun v ↦ |x v|) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  linarith [adjMatrix_quad_term_le Γ x u v]

/-- The index of any finite signed graph is bounded above by the adjacency spectral radius of its
underlying simple graph. -/
theorem index_le_adjSpectralRadius (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] :
    Γ.index ≤ Γ.graph.adjSpectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [index_isEmpty, SimpleGraph.adjSpectralRadius_isEmpty]
  · obtain ⟨x, hx1, hx_eig⟩ := Γ.isSymm_adjMatrix.exists_unit_eigenvector_maxEigenvalue
    let y : V → ℝ := fun v ↦ |x v|
    have hy1 : y ⬝ᵥ y = 1 :=
      (Finset.sum_congr rfl fun v _ ↦ abs_mul_abs_self (x v)).trans hx1
    have hx_ray : x ⬝ᵥ (Γ.adjMatrix *ᵥ x) = Γ.index := by
      rw [hx_eig, dotProduct_smul, smul_eq_mul, hx1, mul_one, index_def]
    calc
      Γ.index = x ⬝ᵥ (Γ.adjMatrix *ᵥ x) := hx_ray.symm
      _ ≤ y ⬝ᵥ (Γ.graph.adjMatrix ℝ *ᵥ y) := dotProduct_adjMatrix_le_graph_adjMatrix_abs Γ x
      _ ≤ Γ.graph.adjSpectralRadius * (y ⬝ᵥ y) := Γ.graph.adjSpectralRadius_dotProduct_mulVec_le y
      _ = Γ.graph.adjSpectralRadius := by rw [hy1, mul_one]

/-- For a connected finite signed graph `Γ`, its index equals the adjacency spectral radius of
`Γ.graph` if and only if `Γ` is balanced. -/
theorem Connected.index_eq_adjSpectralRadius_iff_isBalanced {Γ : SignedSimpleGraph V}
    [DecidableRel Γ.graph.Adj] (hconn : Γ.graph.Connected) :
    Γ.index = Γ.graph.adjSpectralRadius ↔ Γ.IsBalanced := by
  have : Nonempty V := hconn.nonempty
  constructor
  · intro heq
    obtain ⟨x, hx1, hx_eig⟩ := Γ.isSymm_adjMatrix.exists_unit_eigenvector_maxEigenvalue
    let y : V → ℝ := fun v ↦ |x v|
    have hy_nn : ∀ v, 0 ≤ y v := fun v ↦ abs_nonneg (x v)
    have hy1 : y ⬝ᵥ y = 1 :=
      (Finset.sum_congr rfl fun v _ ↦ abs_mul_abs_self (x v)).trans hx1
    have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy1
    have hx_ray : x ⬝ᵥ (Γ.adjMatrix *ᵥ x) = Γ.graph.adjSpectralRadius := by
      rw [hx_eig, dotProduct_smul, smul_eq_mul, hx1, mul_one, ← index_def, heq]
    have hle := dotProduct_adjMatrix_le_graph_adjMatrix_abs Γ x
    have hhi : y ⬝ᵥ (Γ.graph.adjMatrix ℝ *ᵥ y) ≤ Γ.graph.adjSpectralRadius := by
      simpa [hy1] using Γ.graph.adjSpectralRadius_dotProduct_mulVec_le y
    have hy_ray : y ⬝ᵥ (Γ.graph.adjMatrix ℝ *ᵥ y) = Γ.graph.adjSpectralRadius :=
      le_antisymm hhi (hx_ray ▸ hle)
    have hy_att : y ⬝ᵥ (Γ.graph.adjMatrix ℝ *ᵥ y) =
        (Γ.graph.isSymm_adjMatrix (α := ℝ)).maxEigenvalue * (y ⬝ᵥ y) := by
      rw [← Γ.graph.adjSpectralRadius_eq_maxEigenvalue, hy1, mul_one, hy_ray]
    have hy_eig : Γ.graph.adjMatrix ℝ *ᵥ y = Γ.graph.adjSpectralRadius • y := by
      rw [Γ.graph.adjSpectralRadius_eq_maxEigenvalue]
      exact (Γ.graph.isSymm_adjMatrix (α := ℝ)).mulVec_eq_maxEigenvalue_smul_of_dotProduct hy_att
    have hy_pos : ∀ v, 0 < y v := hconn.pos_of_adjMatrix_mulVec_eq_smul hy_nn hy_ne hy_eig
    have hsum0 :
        ∑ u : V, ∑ v : V,
          (Γ.graph.adjMatrix ℝ u v * |x u| * |x v| - Γ.adjMatrix u v * x u * x v) = 0 := by
      have hrew :
          ∑ u : V, ∑ v : V,
            (Γ.graph.adjMatrix ℝ u v * |x u| * |x v| - Γ.adjMatrix u v * x u * x v) =
            y ⬝ᵥ (Γ.graph.adjMatrix ℝ *ᵥ y) - x ⬝ᵥ (Γ.adjMatrix *ᵥ x) := by
        simp only [dotProduct, Matrix.mulVec, y, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
      rw [hrew, hy_ray, hx_ray, sub_self]
    have hterm_nn : ∀ u v : V,
        0 ≤ Γ.graph.adjMatrix ℝ u v * |x u| * |x v| - Γ.adjMatrix u v * x u * x v :=
      fun u v ↦ sub_nonneg.mpr (adjMatrix_quad_term_le Γ x u v)
    have hterm0 : ∀ u v : V,
        Γ.graph.adjMatrix ℝ u v * |x u| * |x v| - Γ.adjMatrix u v * x u * x v = 0 := by
      intro u v
      have hu0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ hterm_nn a b).mp hsum0 u (Finset.mem_univ u)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hterm_nn u b).mp hu0 v (Finset.mem_univ v)
    classical
    let U : Set V := {v : V | x v < 0}
    let θ : V → ℝ := fun v ↦ if v ∈ U then -1 else 1
    have hθ_abs : ∀ v : V, θ v * x v = |x v| := fun v ↦ by
      dsimp [θ, U]; split_ifs with hv
      · rw [abs_of_neg hv]; ring
      · rw [abs_of_nonneg (not_lt.mp hv), one_mul]
    have hθ_sq : ∀ v : V, θ v * θ v = 1 := fun v ↦ by dsimp [θ]; split_ifs <;> norm_num
    refine (Γ.isBalanced_iff_isSwitchingEquiv_allPos).mpr
      ⟨U, SignedSimpleGraph.ext rfl (heq_of_eq ?_)⟩
    refine SimpleGraph.EdgeLabeling.ext_get fun u v hadj ↦ ?_
    have hG : Γ.graph.Adj u v := hadj
    have hprod_eq : Γ.adjMatrix u v * x u * x v = |x u| * |x v| := by
      have h0 := sub_eq_zero.mp (hterm0 u v)
      rw [SimpleGraph.adjMatrix_apply, ite_eq_left_iff.mpr fun hn ↦ (hn hG).elim, one_mul] at h0
      exact h0.symm
    have hsw_mat : (Γ.switch U).adjMatrix u v * (|x u| * |x v|) = 1 * (|x u| * |x v|) := by
      rw [adjMatrix_switch_apply, ← hθ_abs u, ← hθ_abs v]
      change (θ u * Γ.adjMatrix u v * θ v) * ((θ u * x u) * (θ v * x v)) =
        1 * ((θ u * x u) * (θ v * x v))
      calc
        (θ u * Γ.adjMatrix u v * θ v) * ((θ u * x u) * (θ v * x v))
            = (θ u * θ u) * (θ v * θ v) * (Γ.adjMatrix u v * x u * x v) := by ring
        _ = |x u| * |x v| := by rw [hθ_sq u, hθ_sq v, one_mul, one_mul, hprod_eq]
        _ = 1 * ((θ u * x u) * (θ v * x v)) := by rw [hθ_abs u, hθ_abs v, one_mul]
    have hentry : (Γ.switch U).adjMatrix u v = 1 :=
      mul_right_cancel₀ (mul_pos (hy_pos u) (hy_pos v)).ne' hsw_mat
    rw [adjMatrix_apply_of_adj (Γ.switch U) hG] at hentry
    change (Γ.switch U).edgeSign hG = 1
    rcases (Γ.switch U).edgeSign_eq_one_or_neg_one hG with hs | hs
    · exact hs
    · rw [hs] at hentry; norm_num at hentry
  · intro hbal
    rw [((Γ.isBalanced_iff_isSwitchingEquiv_allPos).mp hbal).index_eq, index_allPos]

end UnderlyingBound

/-! ### 6. Rayleigh Equality and Brunetti–Stanić Edge-Perturbation Inequalities -/

section Perturbations

variable {V : Type*} [Fintype V]

/-- Rayleigh upper bound for the index of a finite signed graph:
`x ⬝ᵥ (Γ.adjMatrix *ᵥ x) ≤ Γ.index * (x ⬝ᵥ x)` for every `x : V → ℝ`. -/
theorem dotProduct_adjMatrix_mulVec_le_index_mul (Γ : SignedSimpleGraph V) (x : V → ℝ) :
    x ⬝ᵥ (Γ.adjMatrix *ᵥ x) ≤ Γ.index * (x ⬝ᵥ x) :=
  Γ.isSymm_adjMatrix.dotProduct_mulVec_le_maxEigenvalue_mul x

private lemma rayleigh_eq_and_eigenvector_of_ne_zero {Γ Γ' : SignedSimpleGraph V} {x : V → ℝ}
    (hx : x ≠ 0) (hx_eig : Γ.adjMatrix *ᵥ x = Γ.index • x)
    (hle : Γ'.index ≤ Γ.index) (hdiff : 0 ≤ x ⬝ᵥ ((Γ'.adjMatrix - Γ.adjMatrix) *ᵥ x)) :
    Γ'.index = Γ.index ∧
      x ⬝ᵥ ((Γ'.adjMatrix - Γ.adjMatrix) *ᵥ x) = 0 ∧
      Γ'.adjMatrix *ᵥ x = Γ.index • x ∧
      (Γ'.adjMatrix - Γ.adjMatrix) *ᵥ x = 0 := by
  have hx_pos : 0 < x ⬝ᵥ x := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx
  have hx_ray : x ⬝ᵥ (Γ.adjMatrix *ᵥ x) = Γ.index * (x ⬝ᵥ x) := by
    rw [hx_eig, dotProduct_smul, smul_eq_mul]
  have hsub : x ⬝ᵥ ((Γ'.adjMatrix - Γ.adjMatrix) *ᵥ x) =
      x ⬝ᵥ (Γ'.adjMatrix *ᵥ x) - Γ.index * (x ⬝ᵥ x) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, hx_ray]
  have hhi := Γ'.dotProduct_adjMatrix_mulVec_le_index_mul x
  have hidx_mul : Γ'.index * (x ⬝ᵥ x) ≤ Γ.index * (x ⬝ᵥ x) :=
    mul_le_mul_of_nonneg_right hle hx_pos.le
  have hidx_eq : Γ'.index = Γ.index := mul_right_cancel₀ hx_pos.ne' (by linarith)
  have hatt : x ⬝ᵥ (Γ'.adjMatrix *ᵥ x) = Γ'.isSymm_adjMatrix.maxEigenvalue * (x ⬝ᵥ x) := by
    change x ⬝ᵥ (Γ'.adjMatrix *ᵥ x) = Γ'.index * (x ⬝ᵥ x); linarith
  have heig' : Γ'.adjMatrix *ᵥ x = Γ.index • x := by
    rw [← hidx_eq, index_def]
    exact Γ'.isSymm_adjMatrix.mulVec_eq_maxEigenvalue_smul_of_dotProduct hatt
  exact ⟨hidx_eq, by linarith, heig', by rw [Matrix.sub_mulVec, heig', hx_eig, sub_self]⟩

/-- Rayleigh equality rigidity: if `x` is a unit eigenvector of `Γ.adjMatrix` for `Γ.index`,
`Γ'.index ≤ Γ.index`, and `0 ≤ x ⬝ᵥ ((Γ'.adjMatrix - Γ.adjMatrix) *ᵥ x)`, then `Γ'.index = Γ.index`
and `x` is also an eigenvector of `Γ'.adjMatrix` for `Γ.index` annihilated by
`Γ'.adjMatrix - Γ.adjMatrix`. -/
theorem rayleigh_eq_and_eigenvector_of_index_le {Γ Γ' : SignedSimpleGraph V} {x : V → ℝ}
    (hx1 : x ⬝ᵥ x = 1) (hx_eig : Γ.adjMatrix *ᵥ x = Γ.index • x)
    (hle : Γ'.index ≤ Γ.index) (hdiff : 0 ≤ x ⬝ᵥ ((Γ'.adjMatrix - Γ.adjMatrix) *ᵥ x)) :
    Γ'.index = Γ.index ∧
      x ⬝ᵥ ((Γ'.adjMatrix - Γ.adjMatrix) *ᵥ x) = 0 ∧
      Γ'.adjMatrix *ᵥ x = Γ.index • x ∧
      (Γ'.adjMatrix - Γ.adjMatrix) *ᵥ x = 0 :=
  rayleigh_eq_and_eigenvector_of_ne_zero (fun h0 ↦ by simp [h0] at hx1) hx_eig hle hdiff

private lemma index_lt_of_single_edge_delta {Γ Γ' : SignedSimpleGraph V} {x : V → ℝ}
    (hx : x ≠ 0) (hx_eig : Γ.adjMatrix *ᵥ x = Γ.index • x) {u v : V} (hne : u ≠ v)
    (hprod : 0 ≤ x u * x v) (hnz : x u ≠ 0 ∨ x v ≠ 0) {c : ℝ} (hc : 0 < c)
    (hΔ : ∀ a b : V,
      Γ'.adjMatrix a b - Γ.adjMatrix a b = by classical exact if s(a, b) = s(u, v) then c else 0) :
    Γ.index < Γ'.index := by
  classical
  have hmulVec_u : ((Γ'.adjMatrix - Γ.adjMatrix) *ᵥ x) u = c * x v := by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, hΔ]
    rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hbv
      have hne_s : s(u, b) ≠ s(u, v) := by
        rw [ne_eq, Sym2.eq_iff]; rintro (⟨-, rfl⟩ | ⟨rfl, -⟩); exacts [hbv rfl, hne rfl]
      simp [hne_s]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  have hmulVec_v : ((Γ'.adjMatrix - Γ.adjMatrix) *ᵥ x) v = c * x u := by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, hΔ]
    rw [Finset.sum_eq_single u]
    · simp [Sym2.eq_swap]
    · intro b _ hbu
      have hne_s : s(v, b) ≠ s(u, v) := by
        rw [ne_eq, Sym2.eq_iff]; rintro (⟨rfl, -⟩ | ⟨-, rfl⟩); exacts [hne rfl, hbu rfl]
      simp [hne_s]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  have hmulVec_other : ∀ a : V, a ≠ u → a ≠ v → ((Γ'.adjMatrix - Γ.adjMatrix) *ᵥ x) a = 0 := by
    intro a hau hav
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, hΔ]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne_s : s(a, b) ≠ s(u, v) := by
      rw [ne_eq, Sym2.eq_iff]; rintro (⟨rfl, -⟩ | ⟨rfl, -⟩); exacts [hau rfl, hav rfl]
    simp [hne_s]
  have hquad : x ⬝ᵥ ((Γ'.adjMatrix - Γ.adjMatrix) *ᵥ x) = 2 * c * (x u * x v) := by
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩)]
    have hrest : ∑ a ∈ (Finset.univ.erase u).erase v,
        x a * ((Γ'.adjMatrix - Γ.adjMatrix) *ᵥ x) a = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        obtain ⟨hav, hau⟩ := Finset.mem_erase.mp ha
        rw [hmulVec_other a (Finset.mem_erase.mp hau).1 hav, mul_zero]
    rw [hrest, add_zero, hmulVec_u, hmulVec_v]; ring
  by_contra! hle
  have hdiff_nn : 0 ≤ x ⬝ᵥ ((Γ'.adjMatrix - Γ.adjMatrix) *ᵥ x) := by
    rw [hquad]; exact mul_nonneg (by linarith) hprod
  obtain ⟨-, -, -, hvec0⟩ := rayleigh_eq_and_eigenvector_of_ne_zero hx hx_eig hle hdiff_nn
  have hxv0 : x v = 0 :=
    (mul_eq_zero.mp (hmulVec_u.symm.trans (congrFun hvec0 u))).resolve_left hc.ne'
  have hxu0 : x u = 0 :=
    (mul_eq_zero.mp (hmulVec_v.symm.trans (congrFun hvec0 v))).resolve_left hc.ne'
  exact hnz.elim (fun h ↦ h hxu0) (fun h ↦ h hxv0)

/-- **Brunetti–Stanić positive-edge addition lemma**: if `x` is an eigenvector of `Γ` for `Γ.index`,
`0 ≤ x u * x v`, at least one of `x u, x v` is nonzero, and `u ≠ v` are non-adjacent in `Γ`, then
`Γ.index < (Γ.addPosEdge u v).index`. -/
theorem index_lt_addPosEdge {Γ : SignedSimpleGraph V} {x : V → ℝ}
    (hx : x ≠ 0) (hx_eig : Γ.adjMatrix *ᵥ x = Γ.index • x) {u v : V}
    (hprod : 0 ≤ x u * x v) (hnz : x u ≠ 0 ∨ x v ≠ 0)
    (hne : u ≠ v) (hnadj : ¬ Γ.graph.Adj u v) :
    Γ.index < (Γ.addPosEdge u v).index := by
  refine index_lt_of_single_edge_delta hx hx_eig hne hprod hnz zero_lt_one fun a b ↦ ?_
  classical
  change (Γ.addPosEdges {s(u, v)}).adjMatrix a b - Γ.adjMatrix a b = _
  rw [adjMatrix_addPosEdges_apply]; simp only [Set.mem_singleton_iff]
  by_cases hab : Γ.graph.Adj a b
  · have hne_s : s(a, b) ≠ s(u, v) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [hnadj hab, hnadj hab.symm]
    simp [hab, hne_s]
  · rw [Γ.adjMatrix_apply_of_not_adj hab]
    by_cases hs : s(a, b) = s(u, v)
    · have hab_ne : a ≠ b := by
        rintro rfl; rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl
      simp [hab, hs, hab_ne]
    · simp [hab, hs]

/-- **Brunetti–Stanić negative-edge deletion lemma**: if `x` is an eigenvector of `Γ` for `Γ.index`,
`0 ≤ x u * x v`, at least one of `x u, x v` is nonzero, and `u v` is a negative edge of `Γ`, then
`Γ.index < (Γ.deleteEdge u v).index`. -/
theorem index_lt_deleteEdge_of_isNegEdge {Γ : SignedSimpleGraph V} {x : V → ℝ}
    (hx : x ≠ 0) (hx_eig : Γ.adjMatrix *ᵥ x = Γ.index • x) {u v : V}
    (hprod : 0 ≤ x u * x v) (hnz : x u ≠ 0 ∨ x v ≠ 0) (hneg : Γ.IsNegEdge u v) :
    Γ.index < (Γ.deleteEdge u v).index := by
  refine index_lt_of_single_edge_delta hx hx_eig (Γ.graph.ne_of_adj hneg.adj) hprod hnz zero_lt_one
    fun a b ↦ ?_
  classical
  change (Γ.deleteEdges {s(u, v)}).adjMatrix a b - Γ.adjMatrix a b = _
  rw [adjMatrix_deleteEdges_apply]; simp only [Set.mem_singleton_iff]
  by_cases hs : s(a, b) = s(u, v)
  · have hneg_ab : Γ.IsNegEdge a b := by
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hneg, hneg.symm]
    rw [ite_eq_left_iff.mpr fun hn ↦ (hn hs).elim, ite_eq_left_iff.mpr fun hn ↦ (hn hs).elim,
      Γ.adjMatrix_apply_of_isNegEdge hneg_ab]; norm_num
  · simp [hs]

/-- **Brunetti–Stanić negative-edge sign-reversal lemma**: if `x` is an eigenvector of `Γ` for
`Γ.index`, `0 ≤ x u * x v`, at least one of `x u, x v` is nonzero, and `u v` is a negative edge of
`Γ`, then `Γ.index < (Γ.flipEdge u v).index`. -/
theorem index_lt_flipEdge_of_isNegEdge {Γ : SignedSimpleGraph V} {x : V → ℝ}
    (hx : x ≠ 0) (hx_eig : Γ.adjMatrix *ᵥ x = Γ.index • x) {u v : V}
    (hprod : 0 ≤ x u * x v) (hnz : x u ≠ 0 ∨ x v ≠ 0) (hneg : Γ.IsNegEdge u v) :
    Γ.index < (Γ.flipEdge u v).index := by
  refine index_lt_of_single_edge_delta hx hx_eig (Γ.graph.ne_of_adj hneg.adj) hprod hnz
    (by norm_num : (0 : ℝ) < 2) fun a b ↦ ?_
  classical
  rw [adjMatrix_flipEdge_apply]
  by_cases hs : s(a, b) = s(u, v)
  · have hneg_ab : Γ.IsNegEdge a b := by
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hneg, hneg.symm]
    rw [ite_eq_left_iff.mpr fun hn ↦ (hn hs).elim, ite_eq_left_iff.mpr fun hn ↦ (hn hs).elim,
      Γ.adjMatrix_apply_of_isNegEdge hneg_ab]; norm_num
  · simp [hs]

end Perturbations

/-! ### 7. Bipartite Vertex-Deletion Spectral Bound and Extremal Class $\mathbf{\Gamma}_{r,s}$ -/

section DeleteVertsAndExtremalClass

/-- If a unit eigenvector `x` of a finite signed bipartite graph `Γ` for `Γ.index` vanishes on a
vertex subset `U`, then `Γ.index ≤ √|E(Γ - U)|`. -/
theorem index_le_sqrt_card_edgeFinset_deleteVerts_of_eq_zero {V : Type*} [Fintype V]
    {Γ : SignedSimpleGraph V} {x : V → ℝ} (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : Γ.adjMatrix *ᵥ x = Γ.index • x) (U : Set V) [DecidablePred (· ∈ U)]
    (hU : ∀ v ∈ U, x v = 0) (hbip : Γ.graph.IsBipartite)
    [DecidableRel (Γ.deleteVerts U).graph.Adj] :
    Γ.index ≤ Real.sqrt ((Γ.deleteVerts U).graph.edgeFinset.card : ℝ) := by
  let y : {v : V // v ∉ U} → ℝ := fun v ↦ x v.1
  have sum_outside : ∀ f : V → ℝ, (∀ v ∈ U, f v = 0) →
      ∑ v : V, f v = ∑ w : {v : V // v ∉ U}, f w.1 := fun f hf ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ U) f,
      Finset.sum_eq_zero fun v hv ↦ hf v (Finset.mem_filter.mp hv).2, zero_add]
    exact Finset.sum_subtype (Finset.univ.filter (· ∉ U)) (fun _ ↦ by simp) f
  have hy1 : y ⬝ᵥ y = 1 :=
    (sum_outside (fun v ↦ x v * x v) fun v hv ↦ by rw [hU v hv, zero_mul]).symm.trans hx1
  have hmulVec_eq : ∀ u : {v : V // v ∉ U},
      ((Γ.deleteVerts U).adjMatrix *ᵥ y) u = (Γ.adjMatrix *ᵥ x) u.1 := fun u ↦ by
    symm
    refine (sum_outside (fun v ↦ Γ.adjMatrix u.1 v * x v) fun v hv ↦ by
      rw [hU v hv, mul_zero]).trans ?_
    exact Finset.sum_congr rfl fun w _ ↦ by dsimp [y]; rw [adjMatrix_deleteVerts_apply]
  have hy_ray : y ⬝ᵥ ((Γ.deleteVerts U).adjMatrix *ᵥ y) = Γ.index := by
    have hx_ray : x ⬝ᵥ (Γ.adjMatrix *ᵥ x) = Γ.index := by
      rw [hx_eig, dotProduct_smul, smul_eq_mul, hx1, mul_one]
    symm; refine hx_ray.symm.trans ((sum_outside (fun v ↦ x v * (Γ.adjMatrix *ᵥ x) v)
      fun v hv ↦ by rw [hU v hv, zero_mul]).trans ?_)
    exact Finset.sum_congr rfl fun u _ ↦ by dsimp [y]; rw [hmulVec_eq u]
  have hcf : (Γ.deleteVerts U).graph.CliqueFree 3 := by
    classical
    obtain ⟨c⟩ := hbip; intro s hs
    obtain ⟨a, b, d, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp hs
    have h1 := c.valid hab; have h2 := c.valid hac; have h3 := c.valid hbc
    omega
  calc
    Γ.index = y ⬝ᵥ ((Γ.deleteVerts U).adjMatrix *ᵥ y) := hy_ray.symm
    _ ≤ (Γ.deleteVerts U).index * (y ⬝ᵥ y) :=
        (Γ.deleteVerts U).dotProduct_adjMatrix_mulVec_le_index_mul y
    _ = (Γ.deleteVerts U).index := by rw [hy1, mul_one]
    _ ≤ (Γ.deleteVerts U).graph.adjSpectralRadius := (Γ.deleteVerts U).index_le_adjSpectralRadius
    _ ≤ Real.sqrt ((Γ.deleteVerts U).graph.edgeFinset.card : ℝ) :=
        hcf.adjSpectralRadius_le_sqrt_card_edgeFinset

/-- Membership in the extremal class $\mathbf{\Gamma}_{r,s}$: `Γ` is an unbalanced signed
`(r, s)`-bipartite graph containing no negative $C_4$. -/
def InExtremalClass {V : Type*} (Γ : SignedSimpleGraph V) (r s : ℕ) : Prop :=
  Γ.IsUnbalanced ∧ Γ.HasBipartiteSizes r s ∧ Γ.IsNegC4Free

/-- Definitional unfolding of `SignedSimpleGraph.InExtremalClass`. -/
theorem inExtremalClass_def {V : Type*} (Γ : SignedSimpleGraph V) (r s : ℕ) :
    Γ.InExtremalClass r s ↔ Γ.IsUnbalanced ∧ Γ.HasBipartiteSizes r s ∧ Γ.IsNegC4Free := Iff.rfl

/-- Every graph in `InExtremalClass r s` is unbalanced. -/
theorem InExtremalClass.isUnbalanced {V : Type*} {Γ : SignedSimpleGraph V} {r s : ℕ}
    (h : Γ.InExtremalClass r s) : Γ.IsUnbalanced := h.1

/-- Every graph in `InExtremalClass r s` has bipartite sizes `(r, s)`. -/
theorem InExtremalClass.hasBipartiteSizes {V : Type*} {Γ : SignedSimpleGraph V} {r s : ℕ}
    (h : Γ.InExtremalClass r s) : Γ.HasBipartiteSizes r s := h.2.1

/-- Every graph in `InExtremalClass r s` contains no negative $C_4$. -/
theorem InExtremalClass.isNegC4Free {V : Type*} {Γ : SignedSimpleGraph V} {r s : ℕ}
    (h : Γ.InExtremalClass r s) : Γ.IsNegC4Free := h.2.2

/-- Partite-size symmetry of `InExtremalClass`. -/
theorem InExtremalClass.symm {V : Type*} {Γ : SignedSimpleGraph V} {r s : ℕ}
    (h : Γ.InExtremalClass r s) : Γ.InExtremalClass s r := ⟨h.1, h.2.1.symm, h.2.2⟩

/-- Every graph in `InExtremalClass r s` satisfies `3 ≤ r`. -/
theorem InExtremalClass.three_le_left {V : Type*} {Γ : SignedSimpleGraph V} {r s : ℕ}
    (h : Γ.InExtremalClass r s) : 3 ≤ r :=
  three_le_left_of_unbalanced_bipartite_negC4Free h.1 h.2.1 h.2.2

/-- Every graph in `InExtremalClass r s` satisfies `3 ≤ s`. -/
theorem InExtremalClass.three_le_right {V : Type*} {Γ : SignedSimpleGraph V} {r s : ℕ}
    (h : Γ.InExtremalClass r s) : 3 ≤ s :=
  three_le_right_of_unbalanced_bipartite_negC4Free h.1 h.2.1 h.2.2

/-- Every finite graph in `InExtremalClass r s` has spectral radius equal to its index. -/
theorem InExtremalClass.spectralRadius_eq_index {V : Type*} [Fintype V] {Γ : SignedSimpleGraph V}
    {r s : ℕ} (h : Γ.InExtremalClass r s) : Γ.spectralRadius = Γ.index :=
  h.hasBipartiteSizes.spectralRadius_eq_index

/-- Vertex-set switching preserves membership in `InExtremalClass r s`. -/
@[simp, grind =]
theorem inExtremalClass_switch_iff {V : Type*} (Γ : SignedSimpleGraph V) (U : Set V) (r s : ℕ) :
    (Γ.switch U).InExtremalClass r s ↔ Γ.InExtremalClass r s := by simp [inExtremalClass_def]

/-- Switching equivalence preserves membership in `InExtremalClass r s`. -/
theorem IsSwitchingEquiv.inExtremalClass_iff {V : Type*} {Γ₁ Γ₂ : SignedSimpleGraph V}
    (h : Γ₁.IsSwitchingEquiv Γ₂) (r s : ℕ) :
    Γ₁.InExtremalClass r s ↔ Γ₂.InExtremalClass r s := by
  obtain ⟨U, rfl⟩ := h; exact (Γ₁.inExtremalClass_switch_iff U r s).symm

/-- Switching isomorphism preserves membership in `InExtremalClass r s`. -/
theorem IsSwitchingIso.inExtremalClass_iff {V₁ V₂ : Type*}
    {Γ₁ : SignedSimpleGraph V₁} {Γ₂ : SignedSimpleGraph V₂}
    (h : Γ₁.IsSwitchingIso Γ₂) (r s : ℕ) :
    Γ₁.InExtremalClass r s ↔ Γ₂.InExtremalClass r s :=
  and_congr h.isUnbalanced_iff (and_congr (h.hasBipartiteSizes_iff r s) h.isNegC4Free_iff)

/-- On any finite vertex type `V`, `SignedSimpleGraph V` is finite. -/
instance instFinite {V : Type*} [Finite V] : Finite (SignedSimpleGraph V) := by
  have : Finite (SimpleGraph V) :=
    Finite.of_injective SimpleGraph.Adj fun _ _ h ↦ SimpleGraph.ext h
  have : Finite ℤˣ :=
    Finite.of_surjective (fun b : Bool ↦ if b then (1 : ℤˣ) else -1) fun u ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl; exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  have : ∀ G : SimpleGraph V, Finite (G.EdgeLabeling ℤˣ) := fun _ ↦ Pi.finite
  exact Finite.of_injective (fun Γ : SignedSimpleGraph V ↦ (⟨Γ.graph, Γ.sign⟩ :
    Σ G : SimpleGraph V, G.EdgeLabeling ℤˣ)) fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl

end DeleteVertsAndExtremalClass

end SignedSimpleGraph

/-- When `3 ≤ r` and `3 ≤ s`, `extremalGraph r s` belongs to `InExtremalClass r s`. -/
theorem inExtremalClass_extremalGraph {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) :
    (extremalGraph r s).InExtremalClass r s :=
  ⟨isUnbalanced_extremalGraph hr hs, hasBipartiteSizes_extremalGraph r s,
    isNegC4Free_extremalGraph r s⟩

/-- For all `3 ≤ r` and `3 ≤ s`, there exists a signed graph `Γ₀` on `Fin r ⊕ Fin s` belonging to
`InExtremalClass r s` that maximizes both spectral radius and index among all finite signed graphs
in `InExtremalClass r s` on arbitrary vertex types. -/
theorem exists_maximizer_inExtremalClass {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) :
    ∃ Γ₀ : SignedSimpleGraph (Fin r ⊕ Fin s),
      Γ₀.InExtremalClass r s ∧
      ∀ {W : Type*} [Fintype W] (Γ : SignedSimpleGraph W),
        Γ.InExtremalClass r s → Γ.spectralRadius ≤ Γ₀.spectralRadius ∧ Γ.index ≤ Γ₀.index := by
  classical
  let _ : Fintype (SignedSimpleGraph (Fin r ⊕ Fin s)) := Fintype.ofFinite _
  let S : Finset (SignedSimpleGraph (Fin r ⊕ Fin s)) :=
    Finset.univ.filter fun Γ ↦ Γ.InExtremalClass r s
  have hS_ne : S.Nonempty :=
    ⟨extremalGraph r s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      inExtremalClass_extremalGraph hr hs⟩⟩
  obtain ⟨Γ₀, hΓ₀_mem, hmax⟩ := Finset.exists_max_image S SignedSimpleGraph.spectralRadius hS_ne
  have hΓ₀ : Γ₀.InExtremalClass r s := (Finset.mem_filter.mp hΓ₀_mem).2
  refine ⟨Γ₀, hΓ₀, fun {W} _ Γ hΓ ↦ ?_⟩
  have hcard : Fintype.card W = Fintype.card (Fin r ⊕ Fin s) := by
    rw [hΓ.hasBipartiteSizes.card_eq_add, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  let e : W ≃ Fin r ⊕ Fin s := Fintype.equivOfCardEq hcard
  have hiso : Γ.IsSwitchingIso (Γ.mapEquiv e) := SignedSimpleGraph.IsIso.isSwitchingIso ⟨e, rfl⟩
  have hmap_mem : Γ.mapEquiv e ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiso.inExtremalClass_iff r s).mp hΓ⟩
  have hρ : Γ.spectralRadius ≤ Γ₀.spectralRadius := by
    rw [hiso.spectralRadius_eq]; exact hmax (Γ.mapEquiv e) hmap_mem
  have hidx : Γ.index ≤ Γ₀.index := by
    rwa [← hΓ.spectralRadius_eq_index, ← hΓ₀.spectralRadius_eq_index]
  exact ⟨hρ, hidx⟩

end Papers.arxiv_2604_14673
