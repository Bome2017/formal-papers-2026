module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koyar Afrasyab, "Edge-addition monotonicity
   of positive p-energy fails for every p >= 1", arXiv:2609.13476,
   https://arxiv.org/abs/2609.13476. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths

import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
import PaperLib.Combinatorics.WeightedSpectrum.Equitable
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Positive $p$-Energy, Chain Graph Construction, and Equitable Quotient Decomposition

This module formalizes in Lean with standard axioms the foundational definitions and equitable
spectral reduction from Section 1 and Section 2 of Koyar Afrasyab, *"Edge-addition monotonicity of
positive $p$-energy fails for every $p \ge 1$"* (`arXiv:2609.13476`).

## Main declarations

- **Positive and negative $p$-energies**:
  - `Papers.arxiv_2609_13476.matrixPosEnergy`, `matrixPosEnergy_eq_sum_eigenvalues₀`,
    `matrixPosEnergy_eq_sum_charpoly_roots`: positive $p$-energy of a real Hermitian matrix and its
    characteristic-polynomial root representation.
  - `Papers.arxiv_2609_13476.posEnergy`, `negEnergy`: positive and negative $p$-energies of a
    finite simple graph, defined without decidability binders, together with isomorphism invariance,
    root-sum formulas (`posEnergy_eq_sum_charpoly_roots`, `negEnergy_eq_sum_charpoly_roots`), and
    integer spectral moment identities (`posEnergy_add_negEnergy_natCast_of_even`,
    `posEnergy_sub_negEnergy_natCast_of_odd`, and specializations at $m = 2, 3, 4$).
- **Chain graph family $H_{n,d,k}^{(0)}$ and $H_{n,d,k}^{(1)}$**:
  - `Papers.arxiv_2609_13476.ChainVertex`, `chainU`, `chainV`, `chainBlock`: vertex carrier for a
    chain of $k$ blocks of size $n$ with two endpoint vertices $u, v$.
  - `Papers.arxiv_2609_13476.IsRegularBipartiteRel`, `circulantBipartiteRel`,
    `isRegularBipartiteRel_circulantBipartiteRel`, `circulantBipartiteRel_self`: $d$-regular
    bipartite adjacency relations and explicit circulant realizations.
  - `Papers.arxiv_2609_13476.generalChainGraphZero`, `generalChainGraphOne`, `chainGraphZero`,
    `chainGraphOne`, `connected_generalChainGraphZero`, `connected_chainGraphZero`: general and
    circulant chain graphs before and after adding the missing edge $uv$, and connectivity for
    $d \ge 1$.
- **Quotient matrix $B_t(n,d)$ and equitable orthogonal cancellation**:
  - `Papers.arxiv_2609_13476.chainQuotientMatrix`, `isSymm_chainQuotientMatrix`,
    `isHermitian_chainQuotientMatrix`: the $(k + 2) \times (k + 2)$ equitable quotient matrix.
  - `Papers.arxiv_2609_13476.posEnergy_generalChainGraphOne_sub_generalChainGraphZero`,
    `posEnergy_chainGraphOne_sub_chainGraphZero`,
    `posEnergy_chainGraphOne_sub_chainGraphZero_of_le`: exact cancellation of the orthogonal
    complement spectrum in every positive $p$-energy difference.
  - `Papers.arxiv_2609_13476.charpoly_adjMatrix_chainGraphZero_self`,
    `charpoly_adjMatrix_chainGraphOne_self`: exact characteristic polynomial factorization
    $(X + 1)^{k(n - 1)} \chi_{B_t(n,n)}(X)$ in the complete-join regime $d = n$.

## Source correspondence

- Positive and negative $p$-energies and integer moments (`main.tex`, lines 20–38, 405–416,
  450–459, 551–586): `matrixPosEnergy`, `posEnergy`, `negEnergy`, and moment identities.
- Chain construction $H_{n,d,k}^{(0)}$ and $H_{n,d,k}^{(1)}$, regular bipartite existence, and
  connectivity (`main.tex`, Section 2, lines 78–83): `generalChainGraphZero`,
  `generalChainGraphOne`, `circulantBipartiteRel`, `chainGraphZero`, `chainGraphOne`,
  `connected_generalChainGraphZero`, `connected_chainGraphZero`.
- Equitable partition, quotient matrix $B_t(n,d)$, orthogonal complement cancellation, and $d = n$
  characteristic polynomials (`main.tex`, Section 2, lines 84–99, and Section 4, lines 373–384):
  `chainQuotientMatrix`, `posEnergy_generalChainGraphOne_sub_generalChainGraphZero`,
  `posEnergy_chainGraphOne_sub_chainGraphZero`, `charpoly_adjMatrix_chainGraphZero_self`,
  `charpoly_adjMatrix_chainGraphOne_self`.

## Formalization Notes

None.
-/

public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2609_13476

/-! ### 1. Positive and Negative $p$-Energies on Hermitian Matrices and Simple Graphs -/

/-- The positive $p$-energy $\sum_{\lambda_i > 0} \lambda_i^p$ of a real Hermitian matrix `M`. -/
noncomputable def matrixPosEnergy {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (p : ℝ) : ℝ :=
  ∑ i : ι, if 0 < hM.eigenvalues i then (hM.eigenvalues i) ^ p else 0

/-- Definitional expansion of `matrixPosEnergy`. -/
theorem matrixPosEnergy_def {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (p : ℝ) :
    matrixPosEnergy hM p =
      ∑ i : ι, if 0 < hM.eigenvalues i then (hM.eigenvalues i) ^ p else 0 := by rfl

/-- The positive $p$-energy of any real Hermitian matrix is nonnegative for every real `p`. -/
theorem matrixPosEnergy_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (p : ℝ) : 0 ≤ matrixPosEnergy hM p := by
  rw [matrixPosEnergy_def]; refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs with hi
  · exact Real.rpow_nonneg hi.le p
  · exact le_rfl

/-- Expressing `matrixPosEnergy` over the nonincreasing sorted eigenvalues `hM.eigenvalues₀`. -/
theorem matrixPosEnergy_eq_sum_eigenvalues₀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (p : ℝ) :
    matrixPosEnergy hM p =
      ∑ i : Fin (Fintype.card ι),
        if 0 < hM.eigenvalues₀ i then (hM.eigenvalues₀ i) ^ p else 0 := by
  rw [matrixPosEnergy_def]
  refine (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))) _ _
    fun i ↦ ?_).symm
  rw [hM.eigenvalues_apply_equivOfCardEq]

/-- For a real Hermitian matrix `M`, its positive $p$-energy equals the sum of `x ^ p` over the
positive roots of `M.charpoly` counted with multiplicity. -/
theorem matrixPosEnergy_eq_sum_charpoly_roots {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (p : ℝ) :
    matrixPosEnergy hM p =
      (M.charpoly.roots.map fun x : ℝ ↦ if 0 < x then x ^ p else 0).sum := by
  rw [hM.roots_charpoly_eq_eigenvalues, Multiset.map_map, matrixPosEnergy_def,
    Finset.sum_eq_multiset_sum]; rfl

/-- The positive $p$-energy $\mathcal{E}_p^+(G) = \sum_{\lambda_i(G) > 0} \lambda_i(G)^p$ of a
finite simple graph `G`, defined without decidability binders on `V` or `G.Adj`. -/
noncomputable def posEnergy {V : Type*} [Fintype V] (G : SimpleGraph V) (p : ℝ) : ℝ :=
  let dV := Classical.decEq V; let dG := Classical.decRel G.Adj
  ∑ i : Fin (Fintype.card V),
    if 0 < @SimpleGraph.adjEigenvalues V _ dV G dG i then
      (@SimpleGraph.adjEigenvalues V _ dV G dG i) ^ p else 0

/-- Definitional expansion of `posEnergy`. -/
theorem posEnergy_def {V : Type*} [Fintype V] (G : SimpleGraph V) (p : ℝ) :
    posEnergy G p =
      let dV := Classical.decEq V; let dG := Classical.decRel G.Adj
      ∑ i : Fin (Fintype.card V),
        if 0 < @SimpleGraph.adjEigenvalues V _ dV G dG i then
          (@SimpleGraph.adjEigenvalues V _ dV G dG i) ^ p else 0 := by rfl

/-- Under any `[DecidableEq V]` and `[DecidableRel G.Adj]` instances, `posEnergy G p` agrees with
the sum over `G.adjEigenvalues`. -/
theorem posEnergy_eq_sum_adjEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) :
    posEnergy G p =
      ∑ i : Fin (Fintype.card V),
        if 0 < G.adjEigenvalues i then (G.adjEigenvalues i) ^ p else 0 := by
  rw [posEnergy_def]; convert rfl

/-- The positive $p$-energy of a finite simple graph equals `matrixPosEnergy` of its real adjacency
matrix. -/
theorem posEnergy_eq_matrixPosEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) :
    posEnergy G p = matrixPosEnergy G.isHermitian_adjMatrix_real p := by
  rw [posEnergy_eq_sum_adjEigenvalues, matrixPosEnergy_eq_sum_eigenvalues₀,
    SimpleGraph.adjEigenvalues_def]

/-- The positive $p$-energy of a finite simple graph equals the sum of `x ^ p` over the positive
roots of `(G.adjMatrix ℝ).charpoly` counted with multiplicity. -/
theorem posEnergy_eq_sum_charpoly_roots {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) :
    posEnergy G p =
      (((G.adjMatrix ℝ).charpoly.roots).map fun x : ℝ ↦ if 0 < x then x ^ p else 0).sum := by
  rw [posEnergy_eq_matrixPosEnergy, matrixPosEnergy_eq_sum_charpoly_roots]

/-- The positive $p$-energy of any finite simple graph is nonnegative. -/
theorem posEnergy_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (p : ℝ) :
    0 ≤ posEnergy G p := by
  classical rw [posEnergy_eq_matrixPosEnergy]; exact matrixPosEnergy_nonneg _ p

/-- The edgeless graph `⊥` has positive $p$-energy equal to `0`. -/
@[simp]
theorem posEnergy_bot {V : Type*} [Fintype V] (p : ℝ) : posEnergy (⊥ : SimpleGraph V) p = 0 := by
  classical
  rw [posEnergy_eq_sum_charpoly_roots]
  have hbot : (⊥ : SimpleGraph V).adjMatrix ℝ = 0 := by ext u v; simp [SimpleGraph.adjMatrix_apply]
  rw [hbot, Matrix.charpoly_zero, Polynomial.roots_X_pow, Multiset.map_nsmul, Multiset.sum_nsmul]
  simp

/-- Isomorphic finite simple graphs have equal positive $p$-energy for every real `p`. -/
theorem posEnergy_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (p : ℝ) : posEnergy G p = posEnergy H p := by
  classical
  rw [posEnergy_eq_sum_charpoly_roots, posEnergy_eq_sum_charpoly_roots, e.charpoly_adjMatrix_eq ℝ]

/-- The negative $p$-energy $\mathcal{E}_p^-(G) = \sum_{\lambda_i(G) < 0} (-\lambda_i(G))^p$ of a
finite simple graph `G`, defined without decidability binders on `V` or `G.Adj`. -/
noncomputable def negEnergy {V : Type*} [Fintype V] (G : SimpleGraph V) (p : ℝ) : ℝ :=
  let dV := Classical.decEq V; let dG := Classical.decRel G.Adj
  ∑ i : Fin (Fintype.card V),
    if @SimpleGraph.adjEigenvalues V _ dV G dG i < 0 then
      (-@SimpleGraph.adjEigenvalues V _ dV G dG i) ^ p else 0

/-- Definitional expansion of `negEnergy`. -/
theorem negEnergy_def {V : Type*} [Fintype V] (G : SimpleGraph V) (p : ℝ) :
    negEnergy G p =
      let dV := Classical.decEq V; let dG := Classical.decRel G.Adj
      ∑ i : Fin (Fintype.card V),
        if @SimpleGraph.adjEigenvalues V _ dV G dG i < 0 then
          (-@SimpleGraph.adjEigenvalues V _ dV G dG i) ^ p else 0 := by rfl

/-- Under any `[DecidableEq V]` and `[DecidableRel G.Adj]` instances, `negEnergy G p` agrees with
the sum over `G.adjEigenvalues`. -/
theorem negEnergy_eq_sum_adjEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) :
    negEnergy G p =
      ∑ i : Fin (Fintype.card V),
        if G.adjEigenvalues i < 0 then (-G.adjEigenvalues i) ^ p else 0 := by
  rw [negEnergy_def]; convert rfl

/-- The negative $p$-energy of a finite simple graph equals the sum of `(-x) ^ p` over the negative
roots of `(G.adjMatrix ℝ).charpoly` counted with multiplicity. -/
theorem negEnergy_eq_sum_charpoly_roots {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) :
    negEnergy G p =
      (((G.adjMatrix ℝ).charpoly.roots).map fun x : ℝ ↦ if x < 0 then (-x) ^ p else 0).sum := by
  rw [G.roots_charpoly_adjMatrix_real, Multiset.map_map, negEnergy_eq_sum_adjEigenvalues,
    Finset.sum_eq_multiset_sum]; rfl

/-- The negative $p$-energy of any finite simple graph is nonnegative. -/
theorem negEnergy_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (p : ℝ) :
    0 ≤ negEnergy G p := by
  classical rw [negEnergy_eq_sum_adjEigenvalues]; refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs with hi
  · exact Real.rpow_nonneg (neg_nonneg.mpr hi.le) p
  · exact le_rfl

/-- The edgeless graph `⊥` has negative $p$-energy equal to `0`. -/
@[simp]
theorem negEnergy_bot {V : Type*} [Fintype V] (p : ℝ) : negEnergy (⊥ : SimpleGraph V) p = 0 := by
  classical
  rw [negEnergy_eq_sum_charpoly_roots]
  have hbot : (⊥ : SimpleGraph V).adjMatrix ℝ = 0 := by ext u v; simp [SimpleGraph.adjMatrix_apply]
  rw [hbot, Matrix.charpoly_zero, Polynomial.roots_X_pow, Multiset.map_nsmul, Multiset.sum_nsmul]
  simp

/-- Isomorphic finite simple graphs have equal negative $p$-energy for every real `p`. -/
theorem negEnergy_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (p : ℝ) : negEnergy G p = negEnergy H p := by
  classical
  rw [negEnergy_eq_sum_charpoly_roots, negEnergy_eq_sum_charpoly_roots, e.charpoly_adjMatrix_eq ℝ]

/-- For every positive even integer `m ≥ 1`, `posEnergy G m + negEnergy G m = tr(A(G)^m)`. -/
theorem posEnergy_add_negEnergy_natCast_of_even {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (hm1 : 1 ≤ m) (hmeven : Even m) :
    posEnergy G (m : ℝ) + negEnergy G (m : ℝ) = ((G.adjMatrix ℝ) ^ m).trace := by
  rw [posEnergy_eq_sum_adjEigenvalues, negEnergy_eq_sum_adjEigenvalues,
    G.trace_adjMatrix_pow_eq_sum_adjEigenvalues_pow m, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases lt_trichotomy (G.adjEigenvalues i) 0 with hx | hx | hx
  · simp [not_lt_of_gt hx, hx, Real.rpow_natCast, hmeven.neg_pow]
  · rw [hx]; simp [Nat.ne_of_gt hm1]
  · simp [hx, not_lt_of_gt hx, Real.rpow_natCast]

/-- At `p = 2`, `posEnergy G 2 + negEnergy G 2 = tr(A(G)^2)`. -/
theorem posEnergy_two_add_negEnergy_two_eq_trace_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    posEnergy G 2 + negEnergy G 2 = ((G.adjMatrix ℝ) ^ 2).trace := by
  simpa using posEnergy_add_negEnergy_natCast_of_even G (m := 2) (by omega) even_two

/-- At `p = 4`, `posEnergy G 4 + negEnergy G 4 = tr(A(G)^4)`. -/
theorem posEnergy_four_add_negEnergy_four_eq_trace_pow_four {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    posEnergy G 4 + negEnergy G 4 = ((G.adjMatrix ℝ) ^ 4).trace := by
  simpa using posEnergy_add_negEnergy_natCast_of_even G (m := 4) (by omega) ⟨2, rfl⟩

/-- For every odd integer `m`, `posEnergy G m - negEnergy G m = tr(A(G)^m)`. -/
theorem posEnergy_sub_negEnergy_natCast_of_odd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (hmodd : Odd m) :
    posEnergy G (m : ℝ) - negEnergy G (m : ℝ) = ((G.adjMatrix ℝ) ^ m).trace := by
  have hm0 : m ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hmodd
  rw [posEnergy_eq_sum_adjEigenvalues, negEnergy_eq_sum_adjEigenvalues,
    G.trace_adjMatrix_pow_eq_sum_adjEigenvalues_pow m, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases lt_trichotomy (G.adjEigenvalues i) 0 with hx | hx | hx
  · simp [not_lt_of_gt hx, hx, Real.rpow_natCast, hmodd.neg_pow]
  · rw [hx]; simp [hm0]
  · simp [hx, not_lt_of_gt hx, Real.rpow_natCast]

/-- At `p = 3`, `posEnergy G 3 - negEnergy G 3 = tr(A(G)^3)`. -/
theorem posEnergy_three_sub_negEnergy_three_eq_trace_cube {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    posEnergy G 3 - negEnergy G 3 = ((G.adjMatrix ℝ) ^ 3).trace := by
  simpa using posEnergy_sub_negEnergy_natCast_of_odd G (m := 3) ⟨1, rfl⟩

/-! ### 2. Chain Graph Family $H_{n,d,k}^{(0)}$ and $H_{n,d,k}^{(1)}$ -/

/-- Vertex type of the chain graph with `k` blocks of size `n` and two endpoint vertices `u, v`. -/
abbrev ChainVertex (k n : ℕ) : Type := (Fin k × Fin n) ⊕ Bool

/-- The left endpoint vertex `u` of `ChainVertex k n`. -/
def chainU {k n : ℕ} : ChainVertex k n := Sum.inr false

/-- The right endpoint vertex `v` of `ChainVertex k n`. -/
def chainV {k n : ℕ} : ChainVertex k n := Sum.inr true

/-- Vertex `a : Fin n` inside clique block `i : Fin k` of `ChainVertex k n`. -/
def chainBlock {k n : ℕ} (i : Fin k) (a : Fin n) : ChainVertex k n := Sum.inl (i, a)

/-- Cardinality of `ChainVertex k n` is `k * n + 2`. -/
theorem card_chainVertex (k n : ℕ) : Fintype.card (ChainVertex k n) = k * n + 2 := by
  simp [ChainVertex]

/-- The two endpoint vertices `chainU` and `chainV` are distinct. -/
@[simp] theorem chainU_ne_chainV {k n : ℕ} : (chainU : ChainVertex k n) ≠ chainV := by rintro ⟨⟩
@[simp] theorem chainV_ne_chainU {k n : ℕ} : (chainV : ChainVertex k n) ≠ chainU := by rintro ⟨⟩
@[simp] theorem chainBlock_ne_chainU {k n : ℕ} (i : Fin k) (a : Fin n) : chainBlock i a ≠ chainU :=
  Sum.inl_ne_inr
@[simp] theorem chainBlock_ne_chainV {k n : ℕ} (i : Fin k) (a : Fin n) : chainBlock i a ≠ chainV :=
  Sum.inl_ne_inr
@[simp] theorem chainU_ne_chainBlock {k n : ℕ} (i : Fin k) (a : Fin n) : chainU ≠ chainBlock i a :=
  Sum.inr_ne_inl
@[simp] theorem chainV_ne_chainBlock {k n : ℕ} (i : Fin k) (a : Fin n) : chainV ≠ chainBlock i a :=
  Sum.inr_ne_inl
@[simp] theorem chainBlock_inj {k n : ℕ} {i j : Fin k} {a b : Fin n} :
    chainBlock i a = chainBlock j b ↔ i = j ∧ a = b := by simp [chainBlock]

/-- A binary relation `R : Fin n → Fin n → Prop` represents a `d`-regular balanced bipartite graph
on `Fin n ⊕ Fin n` if every left vertex has `d` right neighbors and every right vertex has `d` left
neighbors. Defined without `Decidable` binders on `R`. -/
def IsRegularBipartiteRel {n : ℕ} (d : ℕ) (R : Fin n → Fin n → Prop) : Prop :=
  (∀ a : Fin n,
      (@Finset.filter (Fin n) (fun b ↦ R a b) (Classical.decPred _) Finset.univ).card = d) ∧
    (∀ b : Fin n,
      (@Finset.filter (Fin n) (fun a ↦ R a b) (Classical.decPred _) Finset.univ).card = d)

/-- Definitional expansion of `IsRegularBipartiteRel`. -/
theorem isRegularBipartiteRel_def {n : ℕ} (d : ℕ) (R : Fin n → Fin n → Prop) :
    IsRegularBipartiteRel d R =
      ((∀ a : Fin n,
          (@Finset.filter (Fin n) (fun b ↦ R a b) (Classical.decPred _) Finset.univ).card = d) ∧
        (∀ b : Fin n,
          (@Finset.filter (Fin n) (fun a ↦ R a b)
            (Classical.decPred _) Finset.univ).card = d)) := by
  rfl

/-- Characterization of `IsRegularBipartiteRel` under any `[DecidableRel R]` instance. -/
theorem isRegularBipartiteRel_iff {n : ℕ} (d : ℕ) (R : Fin n → Fin n → Prop) [DecidableRel R] :
    IsRegularBipartiteRel d R ↔
      (∀ a : Fin n, (Finset.univ.filter fun b : Fin n ↦ R a b).card = d) ∧
        (∀ b : Fin n, (Finset.univ.filter fun a : Fin n ↦ R a b).card = d) := by
  rw [isRegularBipartiteRel_def]; convert Iff.rfl

private def generalChainAdjZero (n k : ℕ) (R : Fin (k - 1) → Fin n → Fin n → Prop) :
    ChainVertex k n → ChainVertex k n → Prop
  | Sum.inl (i, a), Sum.inl (j, b) =>
      (i = j ∧ a ≠ b) ∨
        (∃ h : i.val + 1 = j.val, R ⟨i.val, by omega⟩ a b) ∨
        (∃ h : j.val + 1 = i.val, R ⟨j.val, by omega⟩ b a)
  | Sum.inr false, Sum.inl (i, _) => 1 ≤ k ∧ i.val = 0
  | Sum.inl (i, _), Sum.inr false => 1 ≤ k ∧ i.val = 0
  | Sum.inr true, Sum.inl (i, _) => 1 ≤ k ∧ i.val = k - 1
  | Sum.inl (i, _), Sum.inr true => 1 ≤ k ∧ i.val = k - 1
  | Sum.inr _, Sum.inr _ => False

/-- The general chain graph $H_{n,d,k}^{(0)}$ on `ChainVertex k n`, consisting of `k` cliques of
order `n`, inter-block edges between consecutive blocks given by `R`, `chainU` joined to block `0`,
and `chainV` joined to block `k - 1` (with `chainU` and `chainV` nonadjacent). -/
def generalChainGraphZero (n k : ℕ) (R : Fin (k - 1) → Fin n → Fin n → Prop) :
    SimpleGraph (ChainVertex k n) where
  Adj := generalChainAdjZero n k R
  symm := ⟨fun x y h ↦ by
    rcases x with ⟨i, a⟩ | (_ | _) <;> rcases y with ⟨j, b⟩ | (_ | _)
    · simp only [generalChainAdjZero] at h ⊢
      rcases h with ⟨rfl, hab⟩ | ⟨hij, hr⟩ | ⟨hji, hr⟩
      · exact Or.inl ⟨rfl, hab.symm⟩
      · exact Or.inr (Or.inr ⟨hij, hr⟩)
      · exact Or.inr (Or.inl ⟨hji, hr⟩)
    all_goals exact h⟩
  loopless := ⟨fun x h ↦ by
    rcases x with ⟨i, a⟩ | (_ | _)
    · simp only [generalChainAdjZero] at h
      rcases h with ⟨_, hab⟩ | ⟨hij, _⟩ | ⟨hji, _⟩
      · exact hab rfl
      · omega
      · omega
    all_goals exact h⟩

/-- In `generalChainGraphZero`, the endpoints `chainU` and `chainV` are nonadjacent. -/
@[simp]
theorem not_adj_generalChainGraphZero_chainU_chainV (n k : ℕ)
    (R : Fin (k - 1) → Fin n → Fin n → Prop) :
    ¬ (generalChainGraphZero n k R).Adj chainU chainV := by exact id

/-- The general chain graph $H_{n,d,k}^{(1)} = H_{n,d,k}^{(0)} + uv$ obtained by adding the edge
between `chainU` and `chainV`. -/
def generalChainGraphOne (n k : ℕ) (R : Fin (k - 1) → Fin n → Fin n → Prop) :
    SimpleGraph (ChainVertex k n) :=
  generalChainGraphZero n k R ⊔ SimpleGraph.fromEdgeSet {s(chainU, chainV)}

/-- Definitional expansion of `generalChainGraphOne`. -/
theorem generalChainGraphOne_def (n k : ℕ) (R : Fin (k - 1) → Fin n → Fin n → Prop) :
    generalChainGraphOne n k R =
      generalChainGraphZero n k R ⊔ SimpleGraph.fromEdgeSet {s(chainU, chainV)} := by rfl

/-- In `generalChainGraphOne`, the endpoints `chainU` and `chainV` are adjacent. -/
@[simp]
theorem adj_generalChainGraphOne_chainU_chainV (n k : ℕ)
    (R : Fin (k - 1) → Fin n → Fin n → Prop) :
    (generalChainGraphOne n k R).Adj chainU chainV := by
  rw [generalChainGraphOne_def, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]
  exact Or.inr ⟨Set.mem_singleton _, chainU_ne_chainV⟩

/-- Explicit circulant bipartite relation on `Fin n × Fin n` of degree `min d n`: `a` is related to
`b` iff `(b - a) mod n < d`. -/
def circulantBipartiteRel (n d : ℕ) (a b : Fin n) : Prop :=
  (b.val + n - a.val) % n < d

instance instDecidableRelCirculantBipartiteRel (n d : ℕ) :
    DecidableRel (circulantBipartiteRel n d) :=
  fun a b ↦ inferInstanceAs (Decidable ((b.val + n - a.val) % n < d))

/-- Definitional iff for `circulantBipartiteRel`. -/
@[simp, grind =]
theorem circulantBipartiteRel_iff (n d : ℕ) (a b : Fin n) :
    circulantBipartiteRel n d a b ↔ (b.val + n - a.val) % n < d := by rfl

/-- When `d = n` and `1 ≤ n`, `circulantBipartiteRel n n` holds for all pairs `(a, b)`, joining
consecutive blocks completely. -/
theorem circulantBipartiteRel_self {n : ℕ} (hn : 1 ≤ n) (a b : Fin n) :
    circulantBipartiteRel n n a b :=
  Nat.mod_lt _ hn

private lemma mod_sub_self_cancel {n x y : ℕ} (hx : x < n) (hy : y < n) :
    (x + n - (x + n - y) % n) % n = y := by
  by_cases h : y ≤ x
  · have h1 : (x + n - y) % n = x - y := by
      rw [show x + n - y = (x - y) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show x + n - (x - y) = y + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  · have h1 : (x + n - y) % n = x + n - y := Nat.mod_eq_of_lt (by omega)
    rw [h1, show x + n - (x + n - y) = y by omega, Nat.mod_eq_of_lt hy]

/-- For `1 ≤ n` and any `d : ℕ`, `circulantBipartiteRel n d` is a `(min d n)`-regular bipartite
relation on `Fin n`. -/
theorem isRegularBipartiteRel_circulantBipartiteRel {n d : ℕ} (hn : 1 ≤ n) :
    IsRegularBipartiteRel (min d n) (circulantBipartiteRel n d) := by
  rw [isRegularBipartiteRel_iff]
  have hbij_range : (Finset.univ.filter fun r : Fin n ↦ r.val < d).card = min d n := by
    rw [← Finset.card_range (min d n)]
    refine Finset.card_bij (fun r _ ↦ r.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_range.mpr (lt_min hr r.isLt)
    · intro m hm
      rw [Finset.mem_range, lt_min_iff] at hm
      exact ⟨⟨m, hm.2⟩, by simp [hm.1], rfl⟩
  constructor
  · intro a
    let f : Fin n ≃ Fin n :=
      { toFun := fun b ↦ ⟨(b.val + n - a.val) % n, Nat.mod_lt _ hn⟩
        invFun := fun r ↦ ⟨(a.val + r.val) % n, Nat.mod_lt _ hn⟩
        left_inv := fun b ↦ by
          apply Fin.ext; dsimp only
          have ha := a.isLt; have hb := b.isLt
          have h1 : (a.val + (b.val + n - a.val) % n) % n = (a.val + (b.val + n - a.val)) % n := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [h1, show a.val + (b.val + n - a.val) = b.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hb]
        right_inv := fun r ↦ by
          apply Fin.ext; dsimp only
          have ha := a.isLt; have hr := r.isLt
          by_cases hlt : a.val + r.val < n
          · rw [Nat.mod_eq_of_lt hlt, show a.val + r.val + n - a.val = r.val + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hr]
          · have hsub : (a.val + r.val) % n = a.val + r.val - n := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hsub, show a.val + r.val - n + n - a.val = r.val by omega, Nat.mod_eq_of_lt hr] }
    rw [← hbij_range]
    refine Finset.card_bij (fun b _ ↦ f b) (fun b hb ↦ ?_) (fun _ _ _ _ h ↦ f.injective h) ?_
    · rw [Finset.mem_filter] at hb ⊢
      exact ⟨Finset.mem_univ _, hb.2⟩
    · intro r hr
      refine ⟨f.symm r, ?_, f.apply_symm_apply r⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, circulantBipartiteRel_iff] at hr ⊢
      have hval : ((f.symm r).val + n - a.val) % n = r.val :=
        congrArg Fin.val (f.apply_symm_apply r)
      rwa [hval]
  · intro b
    let g : Fin n ≃ Fin n :=
      { toFun := fun a ↦ ⟨(b.val + n - a.val) % n, Nat.mod_lt _ hn⟩
        invFun := fun r ↦ ⟨(b.val + n - r.val) % n, Nat.mod_lt _ hn⟩
        left_inv := fun a ↦ Fin.ext (mod_sub_self_cancel b.isLt a.isLt)
        right_inv := fun r ↦ Fin.ext (mod_sub_self_cancel b.isLt r.isLt) }
    rw [← hbij_range]
    refine Finset.card_bij (fun a _ ↦ g a) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ g.injective h) ?_
    · rw [Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_univ _, ha.2⟩
    · intro r hr
      refine ⟨g.symm r, ?_, g.apply_symm_apply r⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, circulantBipartiteRel_iff] at hr ⊢
      have hval : (b.val + n - (g.symm r).val) % n = r.val :=
        congrArg Fin.val (g.apply_symm_apply r)
      rwa [hval]

/-- When `1 ≤ n` and `d ≤ n`, `circulantBipartiteRel n d` is `d`-regular. -/
theorem isRegularBipartiteRel_circulantBipartiteRel_of_le {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n) :
    IsRegularBipartiteRel d (circulantBipartiteRel n d) := by
  simpa [Nat.min_eq_left hd] using isRegularBipartiteRel_circulantBipartiteRel (d := d) hn

/-- The canonical circulant chain graph $H_{n,d,k}^{(0)}$ on `ChainVertex k n`. -/
def chainGraphZero (n d k : ℕ) : SimpleGraph (ChainVertex k n) :=
  generalChainGraphZero n k (fun _ ↦ circulantBipartiteRel n d)

/-- The canonical circulant chain graph $H_{n,d,k}^{(1)} = H_{n,d,k}^{(0)} + uv$. -/
def chainGraphOne (n d k : ℕ) : SimpleGraph (ChainVertex k n) :=
  chainGraphZero n d k ⊔ SimpleGraph.fromEdgeSet {s(chainU, chainV)}

/-- `chainGraphOne` coincides with `generalChainGraphOne` for constant `circulantBipartiteRel`. -/
theorem chainGraphOne_eq_generalChainGraphOne (n d k : ℕ) :
    chainGraphOne n d k = generalChainGraphOne n k (fun _ ↦ circulantBipartiteRel n d) := by rfl

/-- `chainGraphZero` coincides with `generalChainGraphZero` for constant `circulantBipartiteRel`. -/
theorem chainGraphZero_eq_generalChainGraphZero (n d k : ℕ) :
    chainGraphZero n d k = generalChainGraphZero n k (fun _ ↦ circulantBipartiteRel n d) := by
  rfl

/-- Explicit adjacency characterization for `generalChainGraphZero`. -/
theorem generalChainGraphZero_adj_iff (n k : ℕ) (R : Fin (k - 1) → Fin n → Fin n → Prop)
    (x y : ChainVertex k n) :
    (generalChainGraphZero n k R).Adj x y ↔
      match x, y with
      | Sum.inl (i, a), Sum.inl (j, b) =>
          (i = j ∧ a ≠ b) ∨
            (if _ : i.val + 1 = j.val then R ⟨i.val, by omega⟩ a b else False) ∨
            (if _ : j.val + 1 = i.val then R ⟨j.val, by omega⟩ b a else False)
      | Sum.inr false, Sum.inl (i, _) => 1 ≤ k ∧ i.val = 0
      | Sum.inl (i, _), Sum.inr false => 1 ≤ k ∧ i.val = 0
      | Sum.inr true, Sum.inl (i, _) => 1 ≤ k ∧ i.val = k - 1
      | Sum.inl (i, _), Sum.inr true => 1 ≤ k ∧ i.val = k - 1
      | Sum.inr _, Sum.inr _ => False := by
  rcases x with ⟨i, a⟩ | (_ | _) <;> rcases y with ⟨j, b⟩ | (_ | _)
  · simp only [generalChainGraphZero, generalChainAdjZero]; simp
  all_goals rfl

/-- Explicit adjacency characterization for `generalChainGraphOne`. -/
theorem generalChainGraphOne_adj_iff (n k : ℕ) (R : Fin (k - 1) → Fin n → Fin n → Prop)
    (x y : ChainVertex k n) :
    (generalChainGraphOne n k R).Adj x y ↔
      (generalChainGraphZero n k R).Adj x y ∨
        ((x = chainU ∧ y = chainV) ∨ (x = chainV ∧ y = chainU)) := by
  rw [generalChainGraphOne_def, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
    Set.mem_singleton_iff, Sym2.eq_iff]
  exact ⟨fun h ↦ h.elim Or.inl fun h' ↦ Or.inr h'.1,
    fun h ↦ h.elim Or.inl fun h' ↦ Or.inr ⟨h', h'.elim
      (fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ chainU_ne_chainV)
      (fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ chainV_ne_chainU)⟩⟩

/-- Decidable adjacency for `generalChainGraphZero` when each inter-block relation is decidable. -/
instance instDecidableRelGeneralChainGraphZero (n k : ℕ)
    (R : Fin (k - 1) → Fin n → Fin n → Prop) [∀ s, DecidableRel (R s)] :
    DecidableRel (generalChainGraphZero n k R).Adj
  | Sum.inl (i, a), Sum.inl (j, b) =>
    decidable_of_iff _ (generalChainGraphZero_adj_iff n k R (.inl (i, a)) (.inl (j, b))).symm
  | Sum.inr false, Sum.inl (i, a) =>
    decidable_of_iff _ (generalChainGraphZero_adj_iff n k R (.inr false) (.inl (i, a))).symm
  | Sum.inl (i, a), Sum.inr false =>
    decidable_of_iff _ (generalChainGraphZero_adj_iff n k R (.inl (i, a)) (.inr false)).symm
  | Sum.inr true, Sum.inl (i, a) =>
    decidable_of_iff _ (generalChainGraphZero_adj_iff n k R (.inr true) (.inl (i, a))).symm
  | Sum.inl (i, a), Sum.inr true =>
    decidable_of_iff _ (generalChainGraphZero_adj_iff n k R (.inl (i, a)) (.inr true)).symm
  | Sum.inr false, Sum.inr b2 =>
    decidable_of_iff _ (generalChainGraphZero_adj_iff n k R (.inr false) (.inr b2)).symm
  | Sum.inr true, Sum.inr b2 =>
    decidable_of_iff _ (generalChainGraphZero_adj_iff n k R (.inr true) (.inr b2)).symm

/-- Decidable adjacency for `generalChainGraphOne` when each inter-block relation is decidable. -/
instance instDecidableRelGeneralChainGraphOne (n k : ℕ)
    (R : Fin (k - 1) → Fin n → Fin n → Prop) [∀ s, DecidableRel (R s)] :
    DecidableRel (generalChainGraphOne n k R).Adj := fun x y ↦
  decidable_of_iff _ (generalChainGraphOne_adj_iff n k R x y).symm

/-- Decidable adjacency for `chainGraphZero`. -/
instance instDecidableRelChainGraphZero (n d k : ℕ) : DecidableRel (chainGraphZero n d k).Adj :=
  fun x y ↦ decidable_of_iff
    ((generalChainGraphZero n k (fun _ ↦ circulantBipartiteRel n d)).Adj x y)
    (by rw [chainGraphZero_eq_generalChainGraphZero])

/-- Decidable adjacency for `chainGraphOne`. -/
instance instDecidableRelChainGraphOne (n d k : ℕ) : DecidableRel (chainGraphOne n d k).Adj :=
  fun x y ↦ decidable_of_iff
    ((generalChainGraphOne n k (fun _ ↦ circulantBipartiteRel n d)).Adj x y)
    (by rw [chainGraphOne_eq_generalChainGraphOne])

/-- In `chainGraphZero`, the endpoints `chainU` and `chainV` are nonadjacent. -/
@[simp] theorem not_adj_chainGraphZero_chainU_chainV (n d k : ℕ) :
    ¬ (chainGraphZero n d k).Adj chainU chainV :=
  not_adj_generalChainGraphZero_chainU_chainV n k _

/-- Whenever `1 ≤ k`, `1 ≤ n`, `1 ≤ d`, and each consecutive inter-block relation `R s` is
`d`-regular, the general chain graph $H_{n,d,k}^{(0)}$ is connected. -/
theorem connected_generalChainGraphZero {n d k : ℕ} {R : Fin (k - 1) → Fin n → Fin n → Prop}
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hd : 1 ≤ d) (hR : ∀ s, IsRegularBipartiteRel d (R s)) :
    (generalChainGraphZero n k R).Connected := by
  classical
  set G := generalChainGraphZero n k R
  have hreach_block : ∀ (m : ℕ) (hm : m < k) (a : Fin n),
      G.Reachable chainU (chainBlock ⟨m, hm⟩ a) := by
    intro m; induction m with
    | zero => intro hm a; exact SimpleGraph.Adj.reachable ⟨hk, rfl⟩
    | succ m ih =>
      intro hm a; have hm_lt : m < k := by omega
      let s : Fin (k - 1) := ⟨m, by omega⟩
      have hreg := (isRegularBipartiteRel_iff d (R s)).mp (hR s)
      have hpos : 0 < (Finset.univ.filter fun b : Fin n ↦ R s b a).card := by rw [hreg.2 a]; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos; rw [Finset.mem_filter] at hb
      have hadj : G.Adj (chainBlock ⟨m, hm_lt⟩ b) (chainBlock ⟨m + 1, hm⟩ a) :=
        Or.inr (Or.inl ⟨rfl, hb.2⟩)
      exact (ih hm_lt b).trans hadj.reachable
  refine (G.connected_iff_exists_forall_reachable).mpr ⟨chainU, fun x ↦ ?_⟩
  rcases x with ⟨i, a⟩ | (_ | _)
  · exact hreach_block i.val i.isLt a
  · exact SimpleGraph.Reachable.refl _
  · exact (hreach_block (k - 1) (by omega) ⟨0, hn⟩).trans
      (SimpleGraph.Adj.reachable (G := G) ⟨hk, rfl⟩)

/-- Whenever `1 ≤ k`, `1 ≤ n`, and `1 ≤ d`, the circulant chain graph `chainGraphZero n d k` is
connected. -/
theorem connected_chainGraphZero {n d k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (chainGraphZero n d k).Connected :=
  connected_generalChainGraphZero hk hn (Nat.le_min.mpr ⟨hd, hn⟩)
    (fun _ ↦ isRegularBipartiteRel_circulantBipartiteRel hn)

/-! ### 3. Quotient Matrix $B_t(n, d)$, Equitable Orthogonal Decomposition, and $d = n$ Charpoly -/

/-- Entry formula for the `(k + 2) × (k + 2)` equitable quotient matrix $B_t(n, d)$: index `0` is
`u`, index `i + 1` (`i : Fin k`) is block $C_{i + 1}$, and index `k + 1` is `v`. -/
private noncomputable def chainQuotientEntry (k n d : ℕ) (t : ℝ) (p q : Fin (k + 2)) : ℝ :=
  if (p.val = 0 ∧ q.val = k + 1) ∨ (p.val = k + 1 ∧ q.val = 0) then t
  else if 1 ≤ k ∧ ((p.val = 0 ∧ q.val = 1) ∨ (p.val = 1 ∧ q.val = 0)) then Real.sqrt (n : ℝ)
  else if 1 ≤ k ∧ ((p.val = k ∧ q.val = k + 1) ∨ (p.val = k + 1 ∧ q.val = k)) then
    Real.sqrt (n : ℝ)
  else if (1 ≤ p.val ∧ p.val ≤ k) ∧ (1 ≤ q.val ∧ q.val ≤ k) then
    if p.val = q.val then (n : ℝ) - 1
    else if p.val + 1 = q.val ∨ q.val + 1 = p.val then (d : ℝ) else 0
  else 0

/-- The `(k + 2) × (k + 2)` equitable quotient matrix $B_t(n, d)$ in the normalized block-constant
basis. -/
noncomputable def chainQuotientMatrix (k n d : ℕ) (t : ℝ) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := Matrix.of (chainQuotientEntry k n d t)

/-- The quotient matrix `chainQuotientMatrix k n d t` is symmetric. -/
theorem isSymm_chainQuotientMatrix (k n d : ℕ) (t : ℝ) :
    (chainQuotientMatrix k n d t).IsSymm := by
  ext p q; change chainQuotientEntry k n d t q p = chainQuotientEntry k n d t p q
  unfold chainQuotientEntry; split_ifs <;> first | rfl | omega

/-- The quotient matrix `chainQuotientMatrix k n d t` is Hermitian over `ℝ`. -/
theorem isHermitian_chainQuotientMatrix (k n d : ℕ) (t : ℝ) :
    (chainQuotientMatrix k n d t).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_chainQuotientMatrix k n d t)

@[simp] theorem chainQuotientMatrix_zero_zero (k n d : ℕ) (t : ℝ) :
    chainQuotientMatrix k n d t 0 0 = 0 := by
  change chainQuotientEntry k n d t ⟨0, _⟩ ⟨0, _⟩ = 0; unfold chainQuotientEntry; simp

@[simp] theorem chainQuotientMatrix_last_last (k n d : ℕ) (t : ℝ) :
    chainQuotientMatrix k n d t ⟨k + 1, by omega⟩ ⟨k + 1, by omega⟩ = 0 := by
  change chainQuotientEntry k n d t ⟨k + 1, _⟩ ⟨k + 1, _⟩ = 0; unfold chainQuotientEntry; simp

@[simp] theorem chainQuotientMatrix_zero_last (k n d : ℕ) (t : ℝ) :
    chainQuotientMatrix k n d t 0 ⟨k + 1, by omega⟩ = t := by
  change chainQuotientEntry k n d t ⟨0, _⟩ ⟨k + 1, _⟩ = t; unfold chainQuotientEntry; simp

@[simp] theorem chainQuotientMatrix_last_zero (k n d : ℕ) (t : ℝ) :
    chainQuotientMatrix k n d t ⟨k + 1, by omega⟩ 0 = t := by
  change chainQuotientEntry k n d t ⟨k + 1, _⟩ ⟨0, _⟩ = t; unfold chainQuotientEntry; simp

@[simp]
theorem chainQuotientMatrix_zero_block {k n d : ℕ} (t : ℝ) (i : Fin k) :
    chainQuotientMatrix k n d t 0 ⟨i.val + 1, by omega⟩ =
      if i.val = 0 then Real.sqrt (n : ℝ) else 0 := by
  have hi_lt := i.isLt
  change chainQuotientEntry k n d t ⟨0, _⟩ ⟨i.val + 1, _⟩ = _; unfold chainQuotientEntry
  by_cases hi : i.val = 0 <;>
    simp [hi, hi_lt.ne, show 1 ≤ k by omega, show k ≠ 0 by omega]

@[simp]
theorem chainQuotientMatrix_block_zero {k n d : ℕ} (t : ℝ) (i : Fin k) :
    chainQuotientMatrix k n d t ⟨i.val + 1, by omega⟩ 0 =
      if i.val = 0 then Real.sqrt (n : ℝ) else 0 := by
  have h := congrFun (congrFun (isSymm_chainQuotientMatrix k n d t).symm ⟨i.val + 1, by omega⟩) 0
  simpa using h.trans (chainQuotientMatrix_zero_block t i)

@[simp]
theorem chainQuotientMatrix_last_block {k n d : ℕ} (t : ℝ) (i : Fin k) :
    chainQuotientMatrix k n d t ⟨k + 1, by omega⟩ ⟨i.val + 1, by omega⟩ =
      if i.val = k - 1 then Real.sqrt (n : ℝ) else 0 := by
  have hi_lt := i.isLt
  change chainQuotientEntry k n d t ⟨k + 1, _⟩ ⟨i.val + 1, _⟩ = _; unfold chainQuotientEntry
  by_cases hi : i.val = k - 1 <;> simp [hi, show 1 ≤ k by omega, show k ≠ 0 by omega,
    show i.val + 1 = k ↔ i.val = k - 1 by omega]

@[simp]
theorem chainQuotientMatrix_block_last {k n d : ℕ} (t : ℝ) (i : Fin k) :
    chainQuotientMatrix k n d t ⟨i.val + 1, by omega⟩ ⟨k + 1, by omega⟩ =
      if i.val = k - 1 then Real.sqrt (n : ℝ) else 0 := by
  have h := congrFun (congrFun (isSymm_chainQuotientMatrix k n d t).symm ⟨i.val + 1, by omega⟩)
    ⟨k + 1, by omega⟩
  simpa using h.trans (chainQuotientMatrix_last_block t i)

@[simp]
theorem chainQuotientMatrix_block_block {k n d : ℕ} (t : ℝ) (i j : Fin k) :
    chainQuotientMatrix k n d t ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ =
      if i = j then (n : ℝ) - 1
      else if (SimpleGraph.pathGraph k).Adj i j then (d : ℝ)
      else 0 := by
  have hi_lt := i.isLt; have hj_lt := j.isLt
  change chainQuotientEntry k n d t ⟨i.val + 1, _⟩ ⟨j.val + 1, _⟩ = _; unfold chainQuotientEntry
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, or_self, ↓reduceIte,
    show ¬ (1 ≤ k ∧ ((i.val + 1 = k ∧ j.val + 1 = k + 1) ∨
      (i.val + 1 = k + 1 ∧ j.val + 1 = k))) by omega,
    show (1 ≤ i.val + 1 ∧ i.val + 1 ≤ k) ∧ (1 ≤ j.val + 1 ∧ j.val + 1 ≤ k) by omega,
    show i.val + 1 = j.val + 1 ↔ i = j by simp [Fin.ext_iff],
    show (i.val + 1) + 1 = j.val + 1 ∨ (j.val + 1) + 1 = i.val + 1 ↔
      (SimpleGraph.pathGraph k).Adj i j by rw [SimpleGraph.pathGraph_adj]; omega,
    true_and]

/-- For `k = 0`, `chainQuotientMatrix 0 n d t` is the `2 × 2` matrix `![![0, t], ![t, 0]]`. -/
theorem chainQuotientMatrix_zero (n d : ℕ) (t : ℝ) :
    chainQuotientMatrix 0 n d t = ![![0, t], ![t, 0]] := by
  ext p q; fin_cases p <;> fin_cases q <;> simp [chainQuotientMatrix, chainQuotientEntry]

section EquitableDecomposition

/-- Normalized block-constant basis vectors `u_0, ..., u_{k+1}` in
`EuclideanSpace ℝ (ChainVertex k n)`: `u_0 = e_{chainU}`, `u_{i+1} = (1 / √n) • 1_{C_i}`, and
`u_{k+1} = e_{chainV}`. -/
noncomputable def chainBasisVec (k n : ℕ) (p : Fin (k + 2)) :
    EuclideanSpace ℝ (ChainVertex k n) :=
  if p.val = 0 then EuclideanSpace.single chainU 1
  else if p.val = k + 1 then EuclideanSpace.single chainV 1
  else ∑ i : Fin k, if p.val = i.val + 1 then
    ∑ a : Fin n, EuclideanSpace.single (chainBlock i a) (Real.sqrt (n : ℝ))⁻¹ else 0

/-- The equitable block-constant subspace `W_const` of `EuclideanSpace ℝ (ChainVertex k n)`,
spanned by `chainBasisVec k n`. -/
noncomputable def chainConstSubspace (k n : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (ChainVertex k n)) :=
  Submodule.span ℝ (Set.range (chainBasisVec k n))

private lemma fin_k_add_two_cases {k : ℕ} (p : Fin (k + 2)) :
    p = 0 ∨ p = ⟨k + 1, by omega⟩ ∨ ∃ i : Fin k, p = ⟨i.val + 1, by omega⟩ := by
  by_cases hp0 : p.val = 0
  · exact Or.inl (Fin.ext hp0)
  · by_cases hpk : p.val = k + 1
    · exact Or.inr (Or.inl (Fin.ext hpk))
    · exact Or.inr (Or.inr ⟨⟨p.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩)

private lemma chainBasisVec_zero (k n : ℕ) :
    chainBasisVec k n 0 = EuclideanSpace.single chainU 1 := by simp [chainBasisVec]

private lemma chainBasisVec_last (k n : ℕ) :
    chainBasisVec k n ⟨k + 1, by omega⟩ = EuclideanSpace.single chainV 1 := by
  have h0 : k + 1 ≠ 0 := by omega
  unfold chainBasisVec; dsimp only
  rw [ite_eq_right_iff.mpr (absurd · h0), ite_eq_left_iff.mpr (absurd rfl ·)]

private lemma chainBasisVec_block (k n : ℕ) (i : Fin k) :
    chainBasisVec k n ⟨i.val + 1, by omega⟩ =
      ∑ a : Fin n, EuclideanSpace.single (chainBlock i a) (Real.sqrt (n : ℝ))⁻¹ := by
  have hi_lt := i.isLt
  have h0 : i.val + 1 ≠ 0 := by omega
  have h1 : i.val + 1 ≠ k + 1 := by omega
  unfold chainBasisVec; dsimp only
  rw [ite_eq_right_iff.mpr (absurd · h0), ite_eq_right_iff.mpr (absurd · h1),
    Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact ite_eq_right_iff.mpr (absurd · (fun h ↦ hji (Fin.ext (by omega)).symm))
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma inner_single_left_real {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι) (c : ℝ)
    (w : EuclideanSpace ℝ ι) :
    inner ℝ (EuclideanSpace.single x c) w = c * w.ofLp x := by
  simpa using EuclideanSpace.inner_single_left (𝕜 := ℝ) x c w

private lemma ofLp_single_apply {ι : Type*} [DecidableEq ι] (x y : ι) (c : ℝ) :
    (EuclideanSpace.single x c : EuclideanSpace ℝ ι).ofLp y = if y = x then c else 0 := by
  simp [EuclideanSpace.single, PiLp.single_apply, eq_comm]

private lemma inner_single_single_real {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι)
    (c d : ℝ) :
    inner ℝ (EuclideanSpace.single x c) (EuclideanSpace.single y d) =
      if x = y then c * d else 0 := by
  rw [inner_single_left_real, ofLp_single_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy]

/-- For `1 ≤ n`, the vectors `chainBasisVec k n` form an orthonormal family in
`EuclideanSpace ℝ (ChainVertex k n)`. -/
theorem orthonormal_chainBasisVec {k n : ℕ} (hn : 1 ≤ n) :
    Orthonormal ℝ (chainBasisVec k n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsq : (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]
  rw [orthonormal_iff_ite]; intro p q
  rcases fin_k_add_two_cases p with rfl | rfl | ⟨i, rfl⟩ <;>
    rcases fin_k_add_two_cases q with rfl | rfl | ⟨j, rfl⟩
  · simp [chainBasisVec_zero]
  · simp [Fin.ext_iff, chainBasisVec_zero, chainBasisVec_last, inner_single_single_real]
  · simp [Fin.ext_iff, chainBasisVec_zero, chainBasisVec_block, inner_sum,
      inner_single_single_real]
  · simp [Fin.ext_iff, chainBasisVec_last, chainBasisVec_zero, inner_single_single_real]
  · simp [chainBasisVec_last]
  · simp [Fin.ext_iff, j.isLt.ne.symm, chainBasisVec_last, chainBasisVec_block, inner_sum,
      inner_single_single_real]
  · simp [Fin.ext_iff, chainBasisVec_block, chainBasisVec_zero, sum_inner,
      inner_single_single_real]
  · simp [Fin.ext_iff, i.isLt.ne, chainBasisVec_block, chainBasisVec_last, sum_inner,
      inner_single_single_real]
  · rw [chainBasisVec_block, chainBasisVec_block, sum_inner]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, inner_sum, inner_single_single_real, chainBlock_inj, true_and, hsq]
      simp [Finset.sum_ite_eq, hn_pos.ne']
    · simp [Fin.ext_iff, show i.val ≠ j.val from Fin.val_ne_of_ne hij, hij, inner_sum,
        inner_single_single_real]

/-- Dimension of `chainConstSubspace k n` when `1 ≤ n`. -/
theorem finrank_chainConstSubspace {k n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (chainConstSubspace k n) = k + 2 := by
  rw [chainConstSubspace, finrank_span_eq_card (orthonormal_chainBasisVec hn).linearIndependent,
    Fintype.card_fin]

/-- Dimension of `(chainConstSubspace k n)ᗮ` when `1 ≤ n` is `k * (n - 1)`. -/
theorem finrank_orthogonal_chainConstSubspace {k n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (chainConstSubspace k n)ᗮ = k * (n - 1) := by
  have hsum := (chainConstSubspace k n).finrank_add_finrank_orthogonal
  rw [finrank_chainConstSubspace hn, finrank_euclideanSpace, card_chainVertex] at hsum
  have hkn : k + k * (n - 1) = k * n := by
    have : 1 + (n - 1) = n := by omega
    calc k + k * (n - 1) = k * (1 + (n - 1)) := by ring
      _ = k * n := by rw [this]
  omega

/-- Explicit characterization of `(chainConstSubspace k n)ᗮ` when `1 ≤ n`: vectors vanishing at
`chainU` and `chainV` and summing to `0` on every block `C_i`. -/
theorem mem_orthogonal_chainConstSubspace_iff {k n : ℕ} (hn : 1 ≤ n)
    (w : EuclideanSpace ℝ (ChainVertex k n)) :
    w ∈ (chainConstSubspace k n)ᗮ ↔
      w.ofLp chainU = 0 ∧ w.ofLp chainV = 0 ∧
        ∀ i : Fin k, ∑ a : Fin n, w.ofLp (chainBlock i a) = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt_ne : (Real.sqrt (n : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hn_pos).ne'
  rw [chainConstSubspace, Submodule.mem_orthogonal]
  constructor
  · intro horth
    have h0 := horth (chainBasisVec k n 0) (Submodule.subset_span ⟨_, rfl⟩)
    have hlast := horth (chainBasisVec k n ⟨k + 1, by omega⟩) (Submodule.subset_span ⟨_, rfl⟩)
    rw [chainBasisVec_zero, inner_single_left_real, one_mul] at h0
    rw [chainBasisVec_last, inner_single_left_real, one_mul] at hlast
    refine ⟨h0, hlast, fun i ↦ ?_⟩
    have hi := horth (chainBasisVec k n ⟨i.val + 1, by omega⟩) (Submodule.subset_span ⟨_, rfl⟩)
    rw [chainBasisVec_block, sum_inner] at hi
    simp only [inner_single_left_real, ← Finset.mul_sum] at hi
    exact (mul_eq_zero.mp hi).resolve_left hsqrt_ne
  · rintro ⟨hu, hv, hsum⟩ y hy
    refine Submodule.span_induction (p := fun y _ ↦ inner ℝ y w = 0) ?_ (by simp)
      (fun u₁ u₂ _ _ h1 h2 ↦ by rw [inner_add_left, h1, h2, add_zero])
      (fun c u₁ _ h1 ↦ by rw [inner_smul_left, h1, mul_zero]) hy
    rintro _ ⟨p, rfl⟩
    rcases fin_k_add_two_cases p with rfl | rfl | ⟨i, rfl⟩
    · rw [chainBasisVec_zero, inner_single_left_real, hu, mul_zero]
    · rw [chainBasisVec_last, inner_single_left_real, hv, mul_zero]
    · rw [chainBasisVec_block, sum_inner]
      simp only [inner_single_left_real, ← Finset.mul_sum, hsum i, mul_zero]

private lemma adj_generalChainGraphOne_iff (n k : ℕ) (R : Fin (k - 1) → Fin n → Fin n → Prop)
    (x y : ChainVertex k n) :
    (generalChainGraphOne n k R).Adj x y ↔
      (generalChainGraphZero n k R).Adj x y ∨
        (x = chainU ∧ y = chainV) ∨ (x = chainV ∧ y = chainU) := by
  rw [generalChainGraphOne_def, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
    Set.mem_singleton_iff, Sym2.eq_iff]
  exact ⟨fun h ↦ h.elim Or.inl (fun h' ↦ h'.1.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr)),
    fun h ↦ h.elim Or.inl (fun h' ↦ h'.elim
      (fun ⟨hx, hy⟩ ↦ Or.inr ⟨Or.inl ⟨hx, hy⟩, hx ▸ hy ▸ chainU_ne_chainV⟩)
      (fun ⟨hx, hy⟩ ↦ Or.inr ⟨Or.inr ⟨hx, hy⟩, hx ▸ hy ▸ chainV_ne_chainU⟩))⟩

private lemma adjMatrix_generalChainGraphOne_eq_add {n k : ℕ}
    (R : Fin (k - 1) → Fin n → Fin n → Prop)
    [DecidableRel (generalChainGraphZero n k R).Adj]
    [DecidableRel (generalChainGraphOne n k R).Adj] :
    (generalChainGraphOne n k R).adjMatrix ℝ =
      (generalChainGraphZero n k R).adjMatrix ℝ +
        Matrix.of fun x y : ChainVertex k n ↦
          if (x = chainU ∧ y = chainV) ∨ (x = chainV ∧ y = chainU) then 1 else 0 := by
  ext x y
  simp only [SimpleGraph.adjMatrix_apply, Matrix.add_apply, Matrix.of_apply,
    adj_generalChainGraphOne_iff]
  by_cases h0 : (generalChainGraphZero n k R).Adj x y
  · have hnot : ¬ ((x = chainU ∧ y = chainV) ∨ (x = chainV ∧ y = chainU)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact not_adj_generalChainGraphZero_chainU_chainV n k R h0
      · exact not_adj_generalChainGraphZero_chainU_chainV n k R h0.symm
    simp [h0, hnot]
  · by_cases huv : (x = chainU ∧ y = chainV) ∨ (x = chainV ∧ y = chainU) <;> simp [h0, huv]

private lemma toEuclideanLin_single_ofLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (y : ι) (c : ℝ) (x : ι) :
    (M.toEuclideanLin (EuclideanSpace.single y c)).ofLp x = M x y * c := by
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, ofLp_single_apply,
    mul_ite, mul_zero]
  rw [Finset.sum_eq_single y (fun z _ hzy ↦ ite_eq_right_iff.mpr (absurd · hzy))
    (fun hy ↦ absurd (Finset.mem_univ y) hy), ite_eq_left_iff.mpr (absurd rfl ·)]

private lemma ofLp_sum_chainBasisVec {k n : ℕ} (f : Fin (k + 2) → ℝ) (x : ChainVertex k n) :
    (∑ p : Fin (k + 2), f p • chainBasisVec k n p).ofLp x =
      match x with
      | Sum.inr false => f 0
      | Sum.inr true => f ⟨k + 1, by omega⟩
      | Sum.inl (i, _) => f ⟨i.val + 1, by omega⟩ * (Real.sqrt (n : ℝ))⁻¹ := by
  have hofLp : (∑ p : Fin (k + 2), f p • chainBasisVec k n p).ofLp x =
      ∑ p : Fin (k + 2), f p * (chainBasisVec k n p).ofLp x := by
    change (WithLp.linearEquiv 2 ℝ (ChainVertex k n → ℝ) _) x = _
    rw [map_sum]; simp [Finset.sum_apply]
  have hsum_single : ∀ (i : Fin k) (y : ChainVertex k n),
      (∑ a : Fin n, EuclideanSpace.single (chainBlock i a) (Real.sqrt (n : ℝ))⁻¹).ofLp y =
        match y with
        | Sum.inl (j, _) => if i = j then (Real.sqrt (n : ℝ))⁻¹ else 0
        | Sum.inr _ => 0 := by
    intro i y
    have hy : (∑ a : Fin n, EuclideanSpace.single (chainBlock i a) (Real.sqrt (n : ℝ))⁻¹).ofLp y =
        ∑ a : Fin n, (EuclideanSpace.single (chainBlock i a) (Real.sqrt (n : ℝ))⁻¹).ofLp y := by
      change (WithLp.linearEquiv 2 ℝ (ChainVertex k n → ℝ) _) y = _
      rw [map_sum, Finset.sum_apply]; rfl
    rw [hy]
    rcases y with ⟨j, b⟩ | c
    · simp only [ofLp_single_apply, chainBlock, Sum.inl.injEq, Prod.mk.injEq]
      by_cases hij : i = j
      · subst hij; simp [Finset.sum_ite_eq]
      · simp [hij, Ne.symm hij]
    · refine Finset.sum_eq_zero fun a _ ↦ ?_; rw [ofLp_single_apply]; simp [chainBlock]
  rw [hofLp]
  rcases x with ⟨i, a⟩ | (_ | _)
  · rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
    · simp [chainBasisVec_block, hsum_single]
    · intro p _ hp; rcases fin_k_add_two_cases p with rfl | rfl | ⟨j, rfl⟩
      · rw [chainBasisVec_zero, ofLp_single_apply]; simp [chainU]
      · rw [chainBasisVec_last, ofLp_single_apply]; simp [chainV]
      · simp [chainBasisVec_block, hsum_single, show j ≠ i from fun h ↦ hp (by subst h; rfl)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single 0]
    · rw [chainBasisVec_zero, ofLp_single_apply]; simp [chainU]
    · intro p _ hp; rcases fin_k_add_two_cases p with rfl | rfl | ⟨j, rfl⟩
      · exact absurd rfl hp
      · rw [chainBasisVec_last, ofLp_single_apply]; simp [chainV]
      · simp [chainBasisVec_block, hsum_single]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single ⟨k + 1, by omega⟩]
    · rw [chainBasisVec_last, ofLp_single_apply]; simp [chainV]
    · intro p _ hp; rcases fin_k_add_two_cases p with rfl | rfl | ⟨j, rfl⟩
      · rw [chainBasisVec_zero, ofLp_single_apply]; simp [chainU]
      · exact absurd rfl hp
      · simp [chainBasisVec_block, hsum_single]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of `(generalChainGraphZero n k R).adjMatrix ℝ` on `chainBasisVec k n q`. -/
private lemma toEuclideanLin_adjMatrix_generalChainGraphZero_chainBasisVec
    {k n d : ℕ} {R : Fin (k - 1) → Fin n → Fin n → Prop}
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hR : ∀ s, IsRegularBipartiteRel d (R s))
    [DecidableRel (generalChainGraphZero n k R).Adj] (q : Fin (k + 2)) :
    ((generalChainGraphZero n k R).adjMatrix ℝ).toEuclideanLin (chainBasisVec k n q) =
      ∑ p : Fin (k + 2), chainQuotientMatrix k n d 0 p q • chainBasisVec k n p := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsqrt_mul : (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ = Real.sqrt (n : ℝ) := by
    calc (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹
        = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ))⁻¹ := by
            rw [Real.mul_self_sqrt hn_pos.le]
      _ = Real.sqrt (n : ℝ) := by rw [mul_assoc, mul_inv_cancel₀ hsqrt_ne, mul_one]
  apply PiLp.ext; intro x
  rw [ofLp_sum_chainBasisVec (fun p ↦ chainQuotientMatrix k n d 0 p q) x]
  rcases fin_k_add_two_cases q with rfl | rfl | ⟨j, rfl⟩
  · rw [chainBasisVec_zero, toEuclideanLin_single_ofLp, mul_one]
    rcases x with ⟨i, a⟩ | (_ | _)
    · dsimp only; rw [chainQuotientMatrix_block_zero, SimpleGraph.adjMatrix_apply]
      have hadj : (generalChainGraphZero n k R).Adj (Sum.inl (i, a)) chainU ↔ i.val = 0 := by
        simp [generalChainGraphZero, generalChainAdjZero, chainU, hk]
      simp only [hadj]; by_cases hi : i.val = 0 <;> simp [hi, hsqrt_ne]
    · dsimp only; rw [chainQuotientMatrix_zero_zero, SimpleGraph.adjMatrix_apply]
      exact ite_eq_right_iff.mpr (absurd · id)
    · dsimp only; rw [chainQuotientMatrix_last_zero, SimpleGraph.adjMatrix_apply]
      exact ite_eq_right_iff.mpr (absurd · id)
  · rw [chainBasisVec_last, toEuclideanLin_single_ofLp, mul_one]
    rcases x with ⟨i, a⟩ | (_ | _)
    · dsimp only; rw [chainQuotientMatrix_block_last, SimpleGraph.adjMatrix_apply]
      have hadj : (generalChainGraphZero n k R).Adj (Sum.inl (i, a)) chainV ↔ i.val = k - 1 := by
        simp [generalChainGraphZero, generalChainAdjZero, chainV, hk]
      simp only [hadj]; by_cases hi : i.val = k - 1 <;> simp [hi, hsqrt_ne]
    · dsimp only; rw [chainQuotientMatrix_zero_last, SimpleGraph.adjMatrix_apply]
      exact ite_eq_right_iff.mpr (absurd · id)
    · dsimp only; rw [chainQuotientMatrix_last_last, SimpleGraph.adjMatrix_apply]
      exact ite_eq_right_iff.mpr (absurd · id)
  · rw [chainBasisVec_block, map_sum]
    have hsum_lhs :
        (∑ b : Fin n, ((generalChainGraphZero n k R).adjMatrix ℝ).toEuclideanLin
          (EuclideanSpace.single (chainBlock j b) (Real.sqrt (n : ℝ))⁻¹)).ofLp x =
        (∑ b : Fin n, ((generalChainGraphZero n k R).adjMatrix ℝ) x (chainBlock j b)) *
          (Real.sqrt (n : ℝ))⁻¹ := by
      change (WithLp.linearEquiv 2 ℝ (ChainVertex k n → ℝ) _) x = _
      rw [map_sum, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ ↦ toEuclideanLin_single_ofLp _ _ _ _
    rw [hsum_lhs]
    rcases x with ⟨i, a⟩ | (_ | _)
    · dsimp only
      rw [chainQuotientMatrix_block_block]
      congr 1
      have hcard :
          ∑ b : Fin n, ((generalChainGraphZero n k R).adjMatrix ℝ)
            (Sum.inl (i, a)) (chainBlock j b) =
            ((Finset.univ.filter fun b : Fin n ↦
              (generalChainGraphZero n k R).Adj (Sum.inl (i, a)) (Sum.inl (j, b))).card : ℝ) := by
        simp [SimpleGraph.adjMatrix_apply, chainBlock]
      rw [hcard]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        have hfilt : (Finset.univ.filter fun b : Fin n ↦
            (generalChainGraphZero n k R).Adj (Sum.inl (i, a)) (Sum.inl (i, b))) =
            Finset.univ.erase a := by
          ext b; simp [Finset.mem_erase, ne_comm, generalChainGraphZero, generalChainAdjZero]
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
          Fintype.card_fin, Nat.cast_sub hn, Nat.cast_one]
      · simp only [hij, ↓reduceIte]
        by_cases hpath : (SimpleGraph.pathGraph k).Adj i j
        · simp only [hpath, ↓reduceIte]
          have hi_lt := i.isLt; have hj_lt := j.isLt
          rw [SimpleGraph.pathGraph_adj] at hpath
          rcases hpath with hij1 | hji1
          · let s : Fin (k - 1) := ⟨i.val, by omega⟩
            have hreg := (isRegularBipartiteRel_iff d (R s)).mp (hR s)
            have hfilt :
                (Finset.univ.filter fun b : Fin n ↦
                  (generalChainGraphZero n k R).Adj (Sum.inl (i, a)) (Sum.inl (j, b))) =
                  Finset.univ.filter (fun b : Fin n ↦ R s a b) := by
              ext b
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, generalChainGraphZero,
                generalChainAdjZero, hij, false_and, false_or]
              exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ by have := h2.1; omega),
                fun hr ↦ Or.inl ⟨hij1, hr⟩⟩
            rw [hfilt, hreg.1 a]
          · let s : Fin (k - 1) := ⟨j.val, by omega⟩
            have hreg := (isRegularBipartiteRel_iff d (R s)).mp (hR s)
            have hfilt :
                (Finset.univ.filter fun b : Fin n ↦
                  (generalChainGraphZero n k R).Adj (Sum.inl (i, a)) (Sum.inl (j, b))) =
                  Finset.univ.filter (fun b : Fin n ↦ R s b a) := by
              ext b
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, generalChainGraphZero,
                generalChainAdjZero, hij, false_and, false_or]
              exact ⟨fun h ↦ h.elim (fun h1 ↦ by have := h1.1; omega) (fun h2 ↦ h2.2),
                fun hr ↦ Or.inr ⟨hji1, hr⟩⟩
            rw [hfilt, hreg.2 a]
        · simp only [hpath, ↓reduceIte]
          rw [SimpleGraph.pathGraph_adj] at hpath; push Not at hpath
          have hempty :
              (Finset.univ.filter fun b : Fin n ↦
                (generalChainGraphZero n k R).Adj (Sum.inl (i, a)) (Sum.inl (j, b))) = ∅ := by
            ext b
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
              generalChainGraphZero, generalChainAdjZero, hij, false_and, false_or]
            exact fun h ↦ h.elim (fun h1 ↦ hpath.1 h1.1) (fun h2 ↦ hpath.2 h2.1)
          rw [hempty, Finset.card_empty, Nat.cast_zero]
    · dsimp only
      rw [chainQuotientMatrix_zero_block]
      have hsum_u :
          ∑ b : Fin n, ((generalChainGraphZero n k R).adjMatrix ℝ)
            (Sum.inr false) (chainBlock j b) = if j.val = 0 then (n : ℝ) else 0 := by
        have hadj : ∀ b : Fin n,
            (generalChainGraphZero n k R).Adj (Sum.inr false) (chainBlock j b) ↔ j.val = 0 :=
          fun _ ↦ by simp [generalChainGraphZero, generalChainAdjZero, chainBlock, hk]
        simp [SimpleGraph.adjMatrix_apply, hadj]
      rw [hsum_u]
      by_cases hj0 : j.val = 0 <;> simp [hj0, hsqrt_mul]
    · dsimp only
      rw [chainQuotientMatrix_last_block]
      have hsum_v :
          ∑ b : Fin n, ((generalChainGraphZero n k R).adjMatrix ℝ)
            (Sum.inr true) (chainBlock j b) = if j.val = k - 1 then (n : ℝ) else 0 := by
        have hadj : ∀ b : Fin n,
            (generalChainGraphZero n k R).Adj (Sum.inr true) (chainBlock j b) ↔ j.val = k - 1 :=
          fun _ ↦ by simp [generalChainGraphZero, generalChainAdjZero, chainBlock, hk]
        simp [SimpleGraph.adjMatrix_apply, hadj]
      rw [hsum_v]
      by_cases hjk : j.val = k - 1 <;> simp [hjk, hsqrt_mul]

/-- Action of `(generalChainGraphOne n k R).adjMatrix ℝ` on `chainBasisVec k n q`. -/
private lemma toEuclideanLin_adjMatrix_generalChainGraphOne_chainBasisVec
    {k n d : ℕ} {R : Fin (k - 1) → Fin n → Fin n → Prop}
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hR : ∀ s, IsRegularBipartiteRel d (R s))
    [DecidableRel (generalChainGraphOne n k R).Adj] (q : Fin (k + 2)) :
    ((generalChainGraphOne n k R).adjMatrix ℝ).toEuclideanLin (chainBasisVec k n q) =
      ∑ p : Fin (k + 2), chainQuotientMatrix k n d 1 p q • chainBasisVec k n p := by
  classical
  have hQdiff :
      chainQuotientMatrix k n d 1 =
        chainQuotientMatrix k n d 0 +
          Matrix.of fun p q' : Fin (k + 2) ↦
            if (p.val = 0 ∧ q'.val = k + 1) ∨ (p.val = k + 1 ∧ q'.val = 0) then 1 else 0 := by
    ext p q'
    change chainQuotientEntry k n d 1 p q' =
      chainQuotientEntry k n d 0 p q' +
        if (p.val = 0 ∧ q'.val = k + 1) ∨ (p.val = k + 1 ∧ q'.val = 0) then 1 else 0
    unfold chainQuotientEntry
    split_ifs <;> ring
  rw [adjMatrix_generalChainGraphOne_eq_add, map_add, LinearMap.add_apply,
    toEuclideanLin_adjMatrix_generalChainGraphZero_chainBasisVec hk hn hR q, hQdiff]
  simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  apply PiLp.ext
  intro x
  rw [ofLp_sum_chainBasisVec]
  rcases fin_k_add_two_cases q with rfl | rfl | ⟨j, rfl⟩
  · rw [chainBasisVec_zero, toEuclideanLin_single_ofLp, mul_one, Matrix.of_apply]
    rcases x with ⟨i, a⟩ | (_ | _)
    · simp [Matrix.of_apply, i.isLt.ne, chainU, chainV]
    · dsimp only [Matrix.of_apply]; simp [chainU, chainV]
    · dsimp only [Matrix.of_apply]; simp [chainU, chainV]
  · rw [chainBasisVec_last, toEuclideanLin_single_ofLp, mul_one, Matrix.of_apply]
    rcases x with ⟨i, a⟩ | (_ | _)
    · simp [Matrix.of_apply, chainU, chainV]
    · dsimp only [Matrix.of_apply]; simp [chainU, chainV]
    · dsimp only [Matrix.of_apply]; simp [chainU, chainV]
  · rw [chainBasisVec_block, map_sum]
    have hlhs :
        (∑ b : Fin n, (Matrix.of fun x' y' : ChainVertex k n ↦
          if (x' = chainU ∧ y' = chainV) ∨ (x' = chainV ∧ y' = chainU) then (1 : ℝ)
          else 0).toEuclideanLin
            (EuclideanSpace.single (chainBlock j b) (Real.sqrt (n : ℝ))⁻¹)).ofLp x = 0 := by
      have hsum :
          (∑ b : Fin n, (Matrix.of fun x' y' : ChainVertex k n ↦
            if (x' = chainU ∧ y' = chainV) ∨ (x' = chainV ∧ y' = chainU) then (1 : ℝ)
            else 0).toEuclideanLin
              (EuclideanSpace.single (chainBlock j b) (Real.sqrt (n : ℝ))⁻¹)).ofLp x =
          ∑ b : Fin n, ((Matrix.of fun x' y' : ChainVertex k n ↦
            if (x' = chainU ∧ y' = chainV) ∨ (x' = chainV ∧ y' = chainU) then (1 : ℝ)
            else 0).toEuclideanLin
              (EuclideanSpace.single (chainBlock j b) (Real.sqrt (n : ℝ))⁻¹)).ofLp x := by
        change (WithLp.linearEquiv 2 ℝ (ChainVertex k n → ℝ) _) x = _
        rw [map_sum, Finset.sum_apply]; rfl
      rw [hsum]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [toEuclideanLin_single_ofLp, Matrix.of_apply]
      simp [chainBlock_ne_chainU, chainBlock_ne_chainV]
    rw [hlhs]
    rcases x with ⟨i, a⟩ | (_ | _)
    · simp [Matrix.of_apply]
    · simp [Matrix.of_apply, j.isLt.ne]
    · simp [Matrix.of_apply]

/-- Invariance of `chainConstSubspace k n` under `(generalChainGraphZero n k R).adjMatrix ℝ`. -/
theorem chainConstSubspace_invariant_generalChainGraphZero
    {k n d : ℕ} {R : Fin (k - 1) → Fin n → Fin n → Prop}
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hR : ∀ s, IsRegularBipartiteRel d (R s))
    [DecidableRel (generalChainGraphZero n k R).Adj] :
    ∀ x ∈ chainConstSubspace k n,
      ((generalChainGraphZero n k R).adjMatrix ℝ).toEuclideanLin x ∈ chainConstSubspace k n := by
  intro x hx
  refine Submodule.span_induction (p := fun x _ ↦
      ((generalChainGraphZero n k R).adjMatrix ℝ).toEuclideanLin x ∈ chainConstSubspace k n)
    ?_ (by simp)
    (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
    (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hx
  rintro _ ⟨q, rfl⟩
  rw [toEuclideanLin_adjMatrix_generalChainGraphZero_chainBasisVec hk hn hR q]
  exact sum_mem fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

/-- Invariance of `chainConstSubspace k n` under `(generalChainGraphOne n k R).adjMatrix ℝ`. -/
theorem chainConstSubspace_invariant_generalChainGraphOne
    {k n d : ℕ} {R : Fin (k - 1) → Fin n → Fin n → Prop}
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hR : ∀ s, IsRegularBipartiteRel d (R s))
    [DecidableRel (generalChainGraphOne n k R).Adj] :
    ∀ x ∈ chainConstSubspace k n,
      ((generalChainGraphOne n k R).adjMatrix ℝ).toEuclideanLin x ∈ chainConstSubspace k n := by
  intro x hx
  refine Submodule.span_induction (p := fun x _ ↦
      ((generalChainGraphOne n k R).adjMatrix ℝ).toEuclideanLin x ∈ chainConstSubspace k n)
    ?_ (by simp)
    (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
    (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hx
  rintro _ ⟨q, rfl⟩
  rw [toEuclideanLin_adjMatrix_generalChainGraphOne_chainBasisVec hk hn hR q]
  exact sum_mem fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

private lemma orthogonal_invariant_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {S : Submodule ℝ (EuclideanSpace ℝ ι)}
    (hS : ∀ x ∈ S, M.toEuclideanLin x ∈ S) :
    ∀ w ∈ Sᗮ, M.toEuclideanLin w ∈ Sᗮ := by
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  intro w hw u hu
  rw [← hsymm u w]
  exact hw (M.toEuclideanLin u) (hS u hu)

/-- On `(chainConstSubspace k n)ᗮ`, the adjacency operators of `generalChainGraphOne n k R` and
`generalChainGraphZero n k R` coincide identically. -/
theorem toEuclideanLin_generalChainGraphOne_eq_on_orthogonal
    {k n : ℕ} (hn : 1 ≤ n) (R : Fin (k - 1) → Fin n → Fin n → Prop)
    [DecidableRel (generalChainGraphZero n k R).Adj]
    [DecidableRel (generalChainGraphOne n k R).Adj]
    {w : EuclideanSpace ℝ (ChainVertex k n)} (hw : w ∈ (chainConstSubspace k n)ᗮ) :
    ((generalChainGraphOne n k R).adjMatrix ℝ).toEuclideanLin w =
      ((generalChainGraphZero n k R).adjMatrix ℝ).toEuclideanLin w := by
  obtain ⟨hwU, hwV, _⟩ := (mem_orthogonal_chainConstSubspace_iff hn w).mp hw
  rw [adjMatrix_generalChainGraphOne_eq_add, map_add, LinearMap.add_apply]
  suffices (Matrix.of fun x y : ChainVertex k n ↦
      if (x = chainU ∧ y = chainV) ∨ (x = chainV ∧ y = chainU) then (1 : ℝ)
      else 0).toEuclideanLin w = 0 by rw [this, add_zero]
  apply PiLp.ext; intro x
  simp only [WithLp.ofLp_zero, Pi.zero_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.mulVec, dotProduct, Matrix.of_apply]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases h : (x = chainU ∧ y = chainV) ∨ (x = chainV ∧ y = chainU)
  · rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [hwU, hwV]
  · simp [h]

private lemma charpoly_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    M.toEuclideanLin.charpoly = M.charpoly := by
  let e := WithLp.linearEquiv 2 ℝ (ι → ℝ)
  have hconj : e.symm.conj M.mulVecLin = M.toEuclideanLin := by ext x; rfl
  rw [← hconj, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_mulVecLin]

private lemma charpoly_restrict_of_span_basis {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (v : Fin m → E) (hli : LinearIndependent ℝ v) (f : Module.End ℝ E)
    (hf : ∀ x ∈ Submodule.span ℝ (Set.range v), f x ∈ Submodule.span ℝ (Set.range v))
    (Q : Matrix (Fin m) (Fin m) ℝ)
    (hv : ∀ q : Fin m, f (v q) = ∑ p : Fin m, Q p q • v p) :
    (f.restrict hf).charpoly = Q.charpoly := by
  let b : Module.Basis (Fin m) ℝ (Submodule.span ℝ (Set.range v)) := Module.Basis.span hli
  have hb_coe : ∀ p : Fin m, (b p : E) = v p :=
    fun p ↦ congrArg Subtype.val (Module.Basis.span_apply hli p)
  have hb_act : ∀ q : Fin m, f.restrict hf (b q) = ∑ p : Fin m, Q p q • b p := by
    intro q; apply Subtype.ext
    have h1 : ((f.restrict hf (b q) : Submodule.span ℝ (Set.range v)) : E) = f (b q) := rfl
    have h2 : ((∑ p : Fin m, Q p q • b p : Submodule.span ℝ (Set.range v)) : E) =
        ∑ p : Fin m, Q p q • v p := by
      rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun p _ ↦ by rw [SetLike.val_smul, hb_coe]
    rw [h1, hb_coe q, h2, hv q]
  have hmat : LinearMap.toMatrix b b (f.restrict hf) = Q := by
    ext p q
    rw [LinearMap.toMatrix_apply, hb_act q, b.repr_sum_self]
  rw [← LinearMap.charpoly_toMatrix (f.restrict hf) b, hmat]

/-- Simultaneous characteristic-polynomial factorization of `generalChainGraphZero` and
`generalChainGraphOne` with a common orthogonal-complement factor `p_orth`. -/
theorem exists_charpoly_orth_generalChainGraph
    {k n d : ℕ} {R : Fin (k - 1) → Fin n → Fin n → Prop}
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hR : ∀ s, IsRegularBipartiteRel d (R s))
    [DecidableRel (generalChainGraphZero n k R).Adj]
    [DecidableRel (generalChainGraphOne n k R).Adj] :
    ∃ p_orth : ℝ[X], p_orth ≠ 0 ∧
      ((generalChainGraphZero n k R).adjMatrix ℝ).charpoly =
        p_orth * (chainQuotientMatrix k n d 0).charpoly ∧
      ((generalChainGraphOne n k R).adjMatrix ℝ).charpoly =
        p_orth * (chainQuotientMatrix k n d 1).charpoly := by
  set W := chainConstSubspace k n
  set f₀ := ((generalChainGraphZero n k R).adjMatrix ℝ).toEuclideanLin
  set f₁ := ((generalChainGraphOne n k R).adjMatrix ℝ).toEuclideanLin
  have hW₀ : ∀ x ∈ W, f₀ x ∈ W := chainConstSubspace_invariant_generalChainGraphZero hk hn hR
  have hW₁ : ∀ x ∈ W, f₁ x ∈ W := chainConstSubspace_invariant_generalChainGraphOne hk hn hR
  have hWo₀ : ∀ w ∈ Wᗮ, f₀ w ∈ Wᗮ :=
    orthogonal_invariant_of_isHermitian (generalChainGraphZero n k R).isHermitian_adjMatrix_real hW₀
  have hWo₁ : ∀ w ∈ Wᗮ, f₁ w ∈ Wᗮ :=
    orthogonal_invariant_of_isHermitian (generalChainGraphOne n k R).isHermitian_adjMatrix_real hW₁
  have hres_eq : f₁.restrict hWo₁ = f₀.restrict hWo₀ := by
    apply LinearMap.ext; rintro ⟨w, hw⟩; apply Subtype.ext
    exact toEuclideanLin_generalChainGraphOne_eq_on_orthogonal hn R hw
  have hli := (orthonormal_chainBasisVec (k := k) hn).linearIndependent
  have hcharW₀ : (f₀.restrict hW₀).charpoly = (chainQuotientMatrix k n d 0).charpoly :=
    charpoly_restrict_of_span_basis _ hli f₀ hW₀ _
      (toEuclideanLin_adjMatrix_generalChainGraphZero_chainBasisVec hk hn hR)
  have hcharW₁ : (f₁.restrict hW₁).charpoly = (chainQuotientMatrix k n d 1).charpoly :=
    charpoly_restrict_of_span_basis _ hli f₁ hW₁ _
      (toEuclideanLin_adjMatrix_generalChainGraphOne_chainBasisVec hk hn hR)
  refine ⟨(f₀.restrict hWo₀).charpoly, (LinearMap.charpoly_monic _).ne_zero, ?_, ?_⟩
  · rw [← charpoly_toEuclideanLin,
      LinearMap.charpoly_eq_mul_of_isCompl_invariant f₀ W.isCompl_orthogonal.symm hWo₀ hW₀, hcharW₀]
  · rw [← charpoly_toEuclideanLin,
      LinearMap.charpoly_eq_mul_of_isCompl_invariant f₁ W.isCompl_orthogonal.symm hWo₁ hW₁,
      hres_eq, hcharW₁]

/-- **Equitable orthogonal-complement cancellation** for positive $p$-energy: for any `1 ≤ k`,
`1 ≤ n`, `d : ℕ`, and `d`-regular bipartite relations `R`, the positive $p$-energy difference
between $H_{n,d,k}^{(1)}$ and $H_{n,d,k}^{(0)}$ equals the positive $p$-energy difference between
the quotient matrices $B_1(n, d)$ and $B_0(n, d)$. -/
theorem posEnergy_generalChainGraphOne_sub_generalChainGraphZero
    {k n d : ℕ} {R : Fin (k - 1) → Fin n → Fin n → Prop}
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hR : ∀ s, IsRegularBipartiteRel d (R s)) (p : ℝ) :
    posEnergy (generalChainGraphOne n k R) p - posEnergy (generalChainGraphZero n k R) p =
      matrixPosEnergy (isHermitian_chainQuotientMatrix k n d 1) p -
        matrixPosEnergy (isHermitian_chainQuotientMatrix k n d 0) p := by
  classical
  obtain ⟨p_orth, hp_orth, hchar0, hchar1⟩ := exists_charpoly_orth_generalChainGraph hk hn hR
  have hB0_ne : (chainQuotientMatrix k n d 0).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hB1_ne : (chainQuotientMatrix k n d 1).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  rw [posEnergy_eq_sum_charpoly_roots, posEnergy_eq_sum_charpoly_roots,
    matrixPosEnergy_eq_sum_charpoly_roots, matrixPosEnergy_eq_sum_charpoly_roots, hchar0, hchar1,
    Polynomial.roots_mul (mul_ne_zero hp_orth hB0_ne),
    Polynomial.roots_mul (mul_ne_zero hp_orth hB1_ne),
    Multiset.map_add, Multiset.sum_add, Multiset.map_add, Multiset.sum_add]; ring

/-- Positive $p$-energy difference for `chainGraphOne` and `chainGraphZero`. -/
theorem posEnergy_chainGraphOne_sub_chainGraphZero
    {k n : ℕ} (d : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (p : ℝ) :
    posEnergy (chainGraphOne n d k) p - posEnergy (chainGraphZero n d k) p =
      matrixPosEnergy (isHermitian_chainQuotientMatrix k n (min d n) 1) p -
        matrixPosEnergy (isHermitian_chainQuotientMatrix k n (min d n) 0) p := by
  rw [chainGraphOne_eq_generalChainGraphOne, chainGraphZero]
  exact posEnergy_generalChainGraphOne_sub_generalChainGraphZero hk hn
    (fun _ ↦ isRegularBipartiteRel_circulantBipartiteRel hn) p

/-- Positive $p$-energy difference for `chainGraphOne` and `chainGraphZero` when `d ≤ n`. -/
theorem posEnergy_chainGraphOne_sub_chainGraphZero_of_le
    {k n d : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hd : d ≤ n) (p : ℝ) :
    posEnergy (chainGraphOne n d k) p - posEnergy (chainGraphZero n d k) p =
      matrixPosEnergy (isHermitian_chainQuotientMatrix k n d 1) p -
        matrixPosEnergy (isHermitian_chainQuotientMatrix k n d 0) p := by
  simpa [Nat.min_eq_left hd] using posEnergy_chainGraphOne_sub_chainGraphZero d hk hn p

/-! #### Complete-Join (`d = n`) Characteristic Polynomial Formula -/

/-- When `d = n`, `(chainGraphZero n n k).adjMatrix ℝ` acts as `-1` (`w ↦ -w`) on the orthogonal
complement `(chainConstSubspace k n)ᗮ`. -/
theorem toEuclideanLin_chainGraphZero_self_on_orthogonal
    {k n : ℕ} (hn : 1 ≤ n)
    [DecidableRel (chainGraphZero n n k).Adj]
    {w : EuclideanSpace ℝ (ChainVertex k n)} (hw : w ∈ (chainConstSubspace k n)ᗮ) :
    ((chainGraphZero n n k).adjMatrix ℝ).toEuclideanLin w = -w := by
  obtain ⟨hwU, hwV, hwBlock⟩ := (mem_orthogonal_chainConstSubspace_iff hn w).mp hw
  apply PiLp.ext; intro x
  simp only [WithLp.ofLp_neg, Pi.neg_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.mulVec, dotProduct]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hsum_inr : ∀ u : ChainVertex k n,
      ∑ b : Bool, ((chainGraphZero n n k).adjMatrix ℝ) u (Sum.inr b) * w.ofLp (Sum.inr b) = 0 := by
    intro u; refine Finset.sum_eq_zero fun b _ ↦ ?_
    cases b
    · change _ * w.ofLp chainU = 0; rw [hwU, mul_zero]
    · change _ * w.ofLp chainV = 0; rw [hwV, mul_zero]
  rw [hsum_inr x, add_zero]
  rcases x with ⟨i, a⟩ | (_ | _)
  · rw [Finset.sum_eq_single i]
    · have hdiag :
          ∑ b : Fin n, ((chainGraphZero n n k).adjMatrix ℝ) (Sum.inl (i, a)) (Sum.inl (i, b)) *
              w.ofLp (Sum.inl (i, b)) + w.ofLp (Sum.inl (i, a)) =
            ∑ b : Fin n, w.ofLp (Sum.inl (i, b)) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a),
          ← Finset.sum_erase_add (Finset.univ : Finset (Fin n))
            (fun b ↦ w.ofLp (Sum.inl (i, b))) (Finset.mem_univ a)]
        have hself : ((chainGraphZero n n k).adjMatrix ℝ) (Sum.inl (i, a)) (Sum.inl (i, a)) = 0 :=
          by simp [SimpleGraph.adjMatrix_apply]
        rw [hself, zero_mul, add_zero]
        congr 1; refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hadj : (chainGraphZero n n k).Adj (Sum.inl (i, a)) (Sum.inl (i, b)) :=
          Or.inl ⟨rfl, (Finset.mem_erase.mp hb).1.symm⟩
        simp [SimpleGraph.adjMatrix_apply, hadj]
      have hzero : ∑ b : Fin n, w.ofLp (Sum.inl (i, b)) = 0 := hwBlock i
      linarith
    · intro j _ hji
      by_cases hpath : (SimpleGraph.pathGraph k).Adj i j
      · have hall : ∀ b : Fin n, (chainGraphZero n n k).Adj (Sum.inl (i, a)) (Sum.inl (j, b)) := by
          intro b; rw [SimpleGraph.pathGraph_adj] at hpath
          exact hpath.elim (fun h ↦ Or.inr (Or.inl ⟨h, circulantBipartiteRel_self hn a b⟩))
            (fun h ↦ Or.inr (Or.inr ⟨h, circulantBipartiteRel_self hn b a⟩))
        have hcongr :
            ∑ b : Fin n, ((chainGraphZero n n k).adjMatrix ℝ) (Sum.inl (i, a)) (Sum.inl (j, b)) *
                w.ofLp (Sum.inl (j, b)) = ∑ b : Fin n, w.ofLp (Sum.inl (j, b)) :=
          Finset.sum_congr rfl fun b _ ↦ by simp [SimpleGraph.adjMatrix_apply, hall b]
        rw [hcongr]; exact hwBlock j
      · refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hnadj : ¬ (chainGraphZero n n k).Adj (Sum.inl (i, a)) (Sum.inl (j, b)) := by
          rw [SimpleGraph.pathGraph_adj] at hpath; push Not at hpath
          simp only [chainGraphZero, generalChainGraphZero, generalChainAdjZero, hji.symm,
            false_and, false_or]
          exact fun h ↦ h.elim (fun h1 ↦ hpath.1 h1.1) (fun h2 ↦ hpath.2 h2.1)
        simp [SimpleGraph.adjMatrix_apply, hnadj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · change _ = -w.ofLp chainU; rw [hwU, neg_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : 1 ≤ k ∧ i.val = 0
    · have hcongr :
          ∑ b : Fin n, ((chainGraphZero n n k).adjMatrix ℝ) (Sum.inr false) (Sum.inl (i, b)) *
              w.ofLp (Sum.inl (i, b)) = ∑ b : Fin n, w.ofLp (Sum.inl (i, b)) :=
        Finset.sum_congr rfl fun b _ ↦ by
          have hadj : (chainGraphZero n n k).Adj (Sum.inr false) (Sum.inl (i, b)) := hi
          simp [SimpleGraph.adjMatrix_apply, hadj]
      rw [hcongr]; exact hwBlock i
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hnadj : ¬ (chainGraphZero n n k).Adj (Sum.inr false) (Sum.inl (i, b)) := hi
      simp [SimpleGraph.adjMatrix_apply, hnadj]
  · change _ = -w.ofLp chainV; rw [hwV, neg_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : 1 ≤ k ∧ i.val = k - 1
    · have hcongr :
          ∑ b : Fin n, ((chainGraphZero n n k).adjMatrix ℝ) (Sum.inr true) (Sum.inl (i, b)) *
              w.ofLp (Sum.inl (i, b)) = ∑ b : Fin n, w.ofLp (Sum.inl (i, b)) :=
        Finset.sum_congr rfl fun b _ ↦ by
          have hadj : (chainGraphZero n n k).Adj (Sum.inr true) (Sum.inl (i, b)) := hi
          simp [SimpleGraph.adjMatrix_apply, hadj]
      rw [hcongr]; exact hwBlock i
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hnadj : ¬ (chainGraphZero n n k).Adj (Sum.inr true) (Sum.inl (i, b)) := hi
      simp [SimpleGraph.adjMatrix_apply, hnadj]

/-- **Complete-join (`d = n`) characteristic polynomial of `chainGraphZero n n k`**:
for `1 ≤ k` and `1 ≤ n`,
`((chainGraphZero n n k).adjMatrix ℝ).charpoly =
  (X + 1) ^ (k * (n - 1)) * (chainQuotientMatrix k n n 0).charpoly`. -/
theorem charpoly_adjMatrix_chainGraphZero_self {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    [DecidableRel (chainGraphZero n n k).Adj] :
    ((chainGraphZero n n k).adjMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ (k * (n - 1)) * (chainQuotientMatrix k n n 0).charpoly := by
  let d0' : DecidableRel (generalChainGraphZero n k (fun _ ↦ circulantBipartiteRel n n)).Adj :=
    ‹DecidableRel (chainGraphZero n n k).Adj›
  have hR : ∀ _s : Fin (k - 1), IsRegularBipartiteRel n (circulantBipartiteRel n n) :=
    fun _ ↦ isRegularBipartiteRel_circulantBipartiteRel_of_le hn le_rfl
  set W := chainConstSubspace k n
  set f₀ := ((chainGraphZero n n k).adjMatrix ℝ).toEuclideanLin
  have hW₀ : ∀ x ∈ W, f₀ x ∈ W :=
    @chainConstSubspace_invariant_generalChainGraphZero k n n _ hk hn hR d0'
  have hWo₀ : ∀ w ∈ Wᗮ, f₀ w ∈ Wᗮ :=
    orthogonal_invariant_of_isHermitian (chainGraphZero n n k).isHermitian_adjMatrix_real hW₀
  have hres_orth : f₀.restrict hWo₀ = (-1 : ℝ) • (1 : Module.End ℝ Wᗮ) := by
    apply LinearMap.ext; rintro ⟨w, hw⟩; apply Subtype.ext
    have hl : ((f₀.restrict hWo₀ ⟨w, hw⟩ : Wᗮ) : EuclideanSpace ℝ (ChainVertex k n)) = f₀ w := rfl
    have hr : ((((-1 : ℝ) • (1 : Module.End ℝ Wᗮ)) ⟨w, hw⟩ : Wᗮ) :
        EuclideanSpace ℝ (ChainVertex k n)) = -w := by simp
    rw [hl, hr]; exact toEuclideanLin_chainGraphZero_self_on_orthogonal hn hw
  have hchar_orth : (f₀.restrict hWo₀).charpoly = (Polynomial.X + 1) ^ (k * (n - 1)) := by
    rw [hres_orth, LinearMap.charpoly_smul_one, finrank_orthogonal_chainConstSubspace hn,
      map_neg, map_one, sub_neg_eq_add]
  have hli := (orthonormal_chainBasisVec (k := k) hn).linearIndependent
  have hcharW₀ : (f₀.restrict hW₀).charpoly = (chainQuotientMatrix k n n 0).charpoly :=
    charpoly_restrict_of_span_basis _ hli f₀ hW₀ _
      (@toEuclideanLin_adjMatrix_generalChainGraphZero_chainBasisVec k n n _ hk hn hR d0')
  rw [← charpoly_toEuclideanLin,
    LinearMap.charpoly_eq_mul_of_isCompl_invariant f₀ W.isCompl_orthogonal.symm hWo₀ hW₀,
    hchar_orth, hcharW₀]

/-- **Complete-join (`d = n`) characteristic polynomial of `chainGraphOne n n k`**:
for `1 ≤ k` and `1 ≤ n`,
`((chainGraphOne n n k).adjMatrix ℝ).charpoly =
  (X + 1) ^ (k * (n - 1)) * (chainQuotientMatrix k n n 1).charpoly`. -/
theorem charpoly_adjMatrix_chainGraphOne_self {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    [DecidableRel (chainGraphOne n n k).Adj] :
    ((chainGraphOne n n k).adjMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ (k * (n - 1)) * (chainQuotientMatrix k n n 1).charpoly := by
  let d0 : DecidableRel (chainGraphZero n n k).Adj := Classical.decRel _
  let d0' : DecidableRel (generalChainGraphZero n k (fun _ ↦ circulantBipartiteRel n n)).Adj := d0
  let d1' : DecidableRel (generalChainGraphOne n k (fun _ ↦ circulantBipartiteRel n n)).Adj :=
    ‹DecidableRel (chainGraphOne n n k).Adj›
  have hR : ∀ _s : Fin (k - 1), IsRegularBipartiteRel n (circulantBipartiteRel n n) :=
    fun _ ↦ isRegularBipartiteRel_circulantBipartiteRel_of_le hn le_rfl
  set W := chainConstSubspace k n
  set f₁ := ((chainGraphOne n n k).adjMatrix ℝ).toEuclideanLin
  have hW₁ : ∀ x ∈ W, f₁ x ∈ W :=
    @chainConstSubspace_invariant_generalChainGraphOne k n n _ hk hn hR d1'
  have hWo₁ : ∀ w ∈ Wᗮ, f₁ w ∈ Wᗮ :=
    orthogonal_invariant_of_isHermitian (chainGraphOne n n k).isHermitian_adjMatrix_real hW₁
  have hres_orth : f₁.restrict hWo₁ = (-1 : ℝ) • (1 : Module.End ℝ Wᗮ) := by
    apply LinearMap.ext; rintro ⟨w, hw⟩; apply Subtype.ext
    have hl : ((f₁.restrict hWo₁ ⟨w, hw⟩ : Wᗮ) : EuclideanSpace ℝ (ChainVertex k n)) = f₁ w := rfl
    have hr : ((((-1 : ℝ) • (1 : Module.End ℝ Wᗮ)) ⟨w, hw⟩ : Wᗮ) :
        EuclideanSpace ℝ (ChainVertex k n)) = -w := by simp
    have heq := @toEuclideanLin_generalChainGraphOne_eq_on_orthogonal k n hn
      (fun _ ↦ circulantBipartiteRel n n) d0' d1' w hw
    have hneg := @toEuclideanLin_chainGraphZero_self_on_orthogonal k n hn d0 w hw
    rw [hl, hr]; exact heq.trans hneg
  have hchar_orth : (f₁.restrict hWo₁).charpoly = (Polynomial.X + 1) ^ (k * (n - 1)) := by
    rw [hres_orth, LinearMap.charpoly_smul_one, finrank_orthogonal_chainConstSubspace hn,
      map_neg, map_one, sub_neg_eq_add]
  have hli := (orthonormal_chainBasisVec (k := k) hn).linearIndependent
  have hcharW₁ : (f₁.restrict hW₁).charpoly = (chainQuotientMatrix k n n 1).charpoly :=
    charpoly_restrict_of_span_basis _ hli f₁ hW₁ _
      (@toEuclideanLin_adjMatrix_generalChainGraphOne_chainBasisVec k n n _ hk hn hR d1')
  rw [← charpoly_toEuclideanLin,
    LinearMap.charpoly_eq_mul_of_isCompl_invariant f₁ W.isCompl_orthogonal.symm hWo₁ hW₁,
    hchar_orth, hcharW₁]

end EquitableDecomposition

end Papers.arxiv_2609_13476
