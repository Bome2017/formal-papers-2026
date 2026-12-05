module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakshi Jain, Y. M. Borse, R. Barabde, "On
   main eigenvalues of zero-divisor graphs of reduced rings", arXiv:2604.26603,
   https://arxiv.org/abs/2604.26603v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.MainEigenvalue
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Quotient Walk Matrices and Main Eigenvalues

This module formalizes the spectral preliminaries on equitable partitions, quotient walk
matrices, and Vandermonde determinants used to determine the main eigenvalues of zero-divisor
graphs and their induced bipartite subgraphs:

## Main declarations

- `walkMatrix`: the `|κ| × |κ|` walk matrix `W(B) = [1, B 1, …, B^{|κ|-1} 1]` of a square
  matrix `B`, with definitional and entrywise APIs (`walkMatrix_def`, `walkMatrix_apply`).
- `pow_mulVec_one_of_isEquitablePartition`: lifting powers of a quotient matrix acting on the
  all-ones vector along an equitable partition.
- `exists_eigenvector_of_isMainEigenvalue` and `isRoot_charpoly_of_isMainEigenvalue`:
  Cvetković's theorem that every main eigenvalue of a finite simple graph `G` is an eigenvalue
  (and root of the characteristic polynomial) of every surjective equitable quotient matrix `B`.
- `ncard_mainEigenvalues_eq_rank_walkMatrix`: Huang–Huang–Lu's theorem that the number of
  distinct main eigenvalues of `G` equals `rank(W(B))` for any surjective equitable quotient
  matrix `B`.
- `mainEigenvalues_eq_charpoly_roots_of_det_walkMatrix_ne_zero`: when `det(W(B)) ≠ 0` and
  `det(B) ≠ 0`, `G` has `|κ|` distinct main eigenvalues, coinciding with all characteristic
  roots of `B`, and none of them is zero.
- `det_transpose_vandermonde` and `det_transpose_vandermonde_ne_zero_iff`: product formula and
  nonsingularity criterion for the transpose Vandermonde matrix `(x_k^{i-1})_{i,k}`.

## Source correspondence

Corresponds to Section 2 of
`V2_Arxiv_Main_eigenvalues_of_ZDG_RR.tex` (`arXiv:2604.26603v2`):
- `\label{main eig of G is an eig of Quotient}`: `exists_eigenvector_of_isMainEigenvalue`,
  `isRoot_charpoly_of_isMainEigenvalue`.
- `\label{lem: main eigen. = rank of W(B)}`: `ncard_mainEigenvalues_eq_rank_walkMatrix`.
- Definition at L177–193 and `\label{lem: vandermonde determinant}`:
  `det_transpose_vandermonde`, `det_transpose_vandermonde_ne_zero_iff`.

## Formalization Notes

None.

All results are proved under standard Lean axioms.
-/

@[expose] public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2604_26603

/-! ### 1. Walk Matrix and Equitable Partition Powers -/

section WalkMatrix

variable {κ R : Type*} [Fintype κ] [DecidableEq κ] [Semiring R]

/-- The **walk matrix** `W(B)` of a square matrix `B : Matrix κ κ R`, whose `(i, k)`-entry is
`((B ^ k) *ᵥ 1) i` for `0 ≤ k < Fintype.card κ`. -/
def walkMatrix (B : Matrix κ κ R) : Matrix κ (Fin (Fintype.card κ)) R :=
  Matrix.of fun i k ↦ ((B ^ k.1) *ᵥ fun _ : κ ↦ (1 : R)) i

/-- Definitional unfolding of `walkMatrix`. -/
theorem walkMatrix_def (B : Matrix κ κ R) :
    walkMatrix B = Matrix.of fun i k ↦ ((B ^ k.1) *ᵥ fun _ : κ ↦ (1 : R)) i := rfl

@[simp, grind =]
theorem walkMatrix_apply (B : Matrix κ κ R) (i : κ) (k : Fin (Fintype.card κ)) :
    walkMatrix B i k = ((B ^ k.1) *ᵥ fun _ : κ ↦ (1 : R)) i := rfl

private theorem walkMatrix_col (B : Matrix κ κ R) (k : Fin (Fintype.card κ)) :
    (walkMatrix B).col k = (B ^ k.1) *ᵥ fun _ : κ ↦ (1 : R) := rfl

/-- Along an equitable partition `π : α → κ` with quotient matrix `M`, the `k`-step walk count
vector `(A ^ k) *ᵥ 1` lifts `(M ^ k) *ᵥ 1` via `π`. -/
theorem pow_mulVec_one_of_isEquitablePartition {α : Type*} [Fintype α] [DecidableEq α]
    {π : α → κ} {M : Matrix κ κ R} {A : Matrix α α R}
    (heq : Matrix.IsEquitablePartition π M A) (k : ℕ) :
    (A ^ k) *ᵥ (fun _ : α ↦ (1 : R)) = ((M ^ k) *ᵥ fun _ : κ ↦ (1 : R)) ∘ π := by
  induction k with
  | zero =>
    ext v
    simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, heq.mulVec_comp]
    congr 1
    rw [pow_succ', ← Matrix.mulVec_mulVec]

end WalkMatrix

/-! ### 2. Cvetković's Quotient Eigenvalue Theorem -/

section Cvetkovic

private lemma fiber_card_mul_quotient_eq {V κ : Type*} [Fintype V] [DecidableEq κ]
    {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → κ} {B : Matrix κ κ ℝ}
    (heq : Matrix.IsEquitablePartition π B (G.adjMatrix ℝ)) (c d : κ) :
    ((Finset.univ.filter (fun v : V ↦ π v = c)).card : ℝ) * B c d =
      ((Finset.univ.filter (fun v : V ↦ π v = d)).card : ℝ) * B d c := by
  have hsum : ∀ x y : κ,
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = x),
          ∑ u ∈ Finset.univ.filter (fun u : V ↦ π u = y), (G.adjMatrix ℝ) v u =
        ((Finset.univ.filter (fun v : V ↦ π v = x)).card : ℝ) * B x y := fun x y ↦ by
    rw [Finset.sum_congr rfl fun v hv ↦ by rw [heq v y, (Finset.mem_filter.mp hv).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [← hsum c d]
  simp only [SimpleGraph.adjMatrix_apply]
  rw [Finset.sum_comm]
  simp_rw [G.adj_comm]
  have hsum' := hsum d c
  simp only [SimpleGraph.adjMatrix_apply] at hsum'
  exact hsum'

/-- **Cvetković's quotient eigenvector theorem**: every main eigenvalue `μ` of a finite simple
graph `G` is an eigenvalue of any surjective equitable quotient matrix `B`. -/
theorem exists_eigenvector_of_isMainEigenvalue {V κ : Type*} [Fintype V] [Fintype κ]
    [DecidableEq κ] {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → κ}
    (hπ : Function.Surjective π) {B : Matrix κ κ ℝ}
    (heq : Matrix.IsEquitablePartition π B (G.adjMatrix ℝ)) {μ : ℝ}
    (hμ : G.IsMainEigenvalue μ) :
    ∃ w : κ → ℝ, w ≠ 0 ∧ B *ᵥ w = μ • w := by
  rw [SimpleGraph.isMainEigenvalue_def] at hμ
  obtain ⟨x, _, hAx, hsumx⟩ := hμ
  let s : κ → ℝ := fun c ↦ ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = c), x v
  let n : κ → ℝ := fun c ↦ ((Finset.univ.filter (fun v : V ↦ π v = c)).card : ℝ)
  have hn_ne : ∀ c : κ, n c ≠ 0 := fun c ↦ by
    obtain ⟨v, hv⟩ := hπ c
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
      ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩).ne'
  have hs_ne : s ≠ 0 := by
    intro hs0
    apply hsumx
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset κ))
      (fun v _ ↦ Finset.mem_univ (π v)) x]
    simp [s, hs0]
  refine ⟨fun c ↦ s c / n c, ?_, ?_⟩
  · intro hw0
    apply hs_ne
    ext c
    have hwc : s c / n c = 0 := congrFun hw0 c
    exact (div_eq_zero_iff.mp hwc).resolve_right (hn_ne c)
  · ext c
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ d : κ, B c d * (s d / n d) = (B d c * s d) / n c := fun d ↦ by
      have hbal : n c * B c d = n d * B d c := fiber_card_mul_quotient_eq heq c d
      have hnc := hn_ne c
      have hnd := hn_ne d
      calc
        B c d * (s d / n d) = (n c * B c d) * s d / (n c * n d) := by field_simp [hnc, hnd]
        _ = (n d * B d c) * s d / (n c * n d) := by rw [hbal]
        _ = (B d c * s d) / n c := by field_simp [hnc, hnd]
    simp_rw [hterm, ← Finset.sum_div]
    have hnum : ∑ d : κ, B d c * s d = μ * s c := by
      calc
        ∑ d : κ, B d c * ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = d), x v
            = ∑ d : κ, ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = d), B (π v) c * x v :=
              Finset.sum_congr rfl fun d _ ↦ by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
        _ = ∑ v : V, B (π v) c * x v :=
              Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset κ))
                (fun v _ ↦ Finset.mem_univ (π v)) _
        _ = ∑ v : V, (∑ u ∈ Finset.univ.filter (fun u : V ↦ π u = c),
              (G.adjMatrix ℝ) v u) * x v :=
              Finset.sum_congr rfl fun v _ ↦ by rw [heq v c]
        _ = ∑ u ∈ Finset.univ.filter (fun u : V ↦ π u = c),
              ∑ v : V, (G.adjMatrix ℝ) u v * x v := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm (f := fun v u ↦ (G.adjMatrix ℝ) v u * x v)]
              exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
                simp only [SimpleGraph.adjMatrix_apply, G.adj_comm]
        _ = ∑ u ∈ Finset.univ.filter (fun u : V ↦ π u = c), μ * x u :=
              Finset.sum_congr rfl fun u _ ↦ by
                simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hAx u
        _ = μ * s c := by rw [Finset.mul_sum]
    rw [hnum, mul_div_assoc]

/-- **Cvetković's quotient root theorem**: every main eigenvalue `μ` of a finite simple graph `G`
is a root of the characteristic polynomial of any surjective equitable quotient matrix `B`. -/
theorem isRoot_charpoly_of_isMainEigenvalue {V κ : Type*} [Fintype V] [Fintype κ]
    [DecidableEq κ] {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → κ}
    (hπ : Function.Surjective π) {B : Matrix κ κ ℝ}
    (heq : Matrix.IsEquitablePartition π B (G.adjMatrix ℝ)) {μ : ℝ}
    (hμ : G.IsMainEigenvalue μ) :
    B.charpoly.IsRoot μ := by
  obtain ⟨w, hw_ne, hBw⟩ := exists_eigenvector_of_isMainEigenvalue hπ heq hμ
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
  by_contra hdet
  have hunit : IsUnit (Matrix.scalar κ μ - B) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet)
  have hmul0 : (Matrix.scalar κ μ - B) *ᵥ w = 0 := by
    ext c
    simp [Matrix.sub_mulVec, hBw]
  have hw0 : w = 0 :=
    (Matrix.mulVec_injective_of_isUnit hunit) (hmul0.trans (Matrix.mulVec_zero _).symm)
  exact hw_ne hw0

end Cvetkovic

/-! ### 3. Transpose Vandermonde Determinant -/

section TransposeVandermonde

/-- Product formula for the determinant of the transpose Vandermonde matrix
`(x_k^{i-1})_{1 ≤ i, k ≤ n}`. -/
theorem det_transpose_vandermonde {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    ((Matrix.vandermonde x)ᵀ).det = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  rw [Matrix.det_transpose, Matrix.det_vandermonde]

/-- Over an integral domain, the transpose Vandermonde matrix has nonzero determinant if and only
if the nodes `x_1, …, x_n` are pairwise distinct. -/
theorem det_transpose_vandermonde_ne_zero_iff {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {x : Fin n → R} :
    ((Matrix.vandermonde x)ᵀ).det ≠ 0 ↔ Function.Injective x := by
  rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]

end TransposeVandermonde

/-! ### 4. Huang–Huang–Lu's Walk-Matrix Rank Theorem -/

section WalkMatrixRank

private noncomputable def graphEigenbasis {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
  G.isHermitian_adjMatrix_real.eigenvectorBasis.reindex
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm

private lemma mulVec_graphEigenbasis {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    (G.adjMatrix ℝ) *ᵥ (graphEigenbasis G i).ofLp =
      G.adjEigenvalues i • (graphEigenbasis G i).ofLp := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hval : G.isHermitian_adjMatrix_real.eigenvalues (e i) = G.adjEigenvalues i := by
    rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq G.isHermitian_adjMatrix_real i,
      SimpleGraph.adjEigenvalues_def]
  simpa [graphEigenbasis, OrthonormalBasis.reindex_apply, e, hval] using
    G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis (e i)

private noncomputable def mainEigenProj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) : EuclideanSpace ℝ V :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i = r),
    (∑ v : V, (graphEigenbasis G i).ofLp v) • graphEigenbasis G i

private lemma mulVec_mainEigenProj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) :
    (G.adjMatrix ℝ) *ᵥ (mainEigenProj G r).ofLp = r • (mainEigenProj G r).ofLp := by
  simp only [mainEigenProj, WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum,
    Matrix.mulVec_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [mulVec_graphEigenbasis G i, (Finset.mem_filter.mp hi).2, smul_comm]

private lemma pow_mulVec_mainEigenProj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (r : ℝ) :
    ((G.adjMatrix ℝ) ^ k) *ᵥ (mainEigenProj G r).ofLp = (r ^ k) • (mainEigenProj G r).ofLp := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, mulVec_mainEigenProj,
      smul_smul, pow_succ]

private lemma inner_mainEigenProj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r s : ℝ) :
    @inner ℝ _ _ (mainEigenProj G r) (mainEigenProj G s) = if r = s then
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i = r),
        (∑ v : V, (graphEigenbasis G i).ofLp v) ^ 2 else 0 := by
  simp only [mainEigenProj, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  split_ifs with hrs
  · subst hrs
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [(graphEigenbasis G).orthonormal.2 hji, mul_zero])
      (fun hi' ↦ absurd hi hi'), real_inner_self_eq_norm_sq,
      (graphEigenbasis G).orthonormal.1 i, one_pow, mul_one, sq]
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i = r),
        (∑ v : V, (graphEigenbasis G i).ofLp v) *
          @inner ℝ _ _ (graphEigenbasis G i) (graphEigenbasis G j) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hij : i ≠ j := by
          intro h; subst h
          exact hrs ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
        rw [(graphEigenbasis G).orthonormal.2 hij, mul_zero]
    rw [h0, mul_zero]

private lemma mainEigenProj_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℝ} (hr : r ∈ G.mainEigenvalues) :
    mainEigenProj G r ≠ 0 := by
  rw [SimpleGraph.mem_mainEigenvalues_iff,
    G.isMainEigenvalue_iff_exists_eigenvectorBasis] at hr
  rcases hr with ⟨i, hi, hsum⟩
  intro hE0
  have hinner0 :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ G.adjEigenvalues j = r),
        (∑ v : V, (graphEigenbasis G j).ofLp v) ^ 2 = 0 := by
    simpa [hE0] using (inner_mainEigenProj G r r).symm
  have hle : (∑ v : V, (graphEigenbasis G i).ofLp v) ^ 2 ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ G.adjEigenvalues j = r),
        (∑ v : V, (graphEigenbasis G j).ofLp v) ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ (∑ v : V, (graphEigenbasis G j).ofLp v) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  have hsi := sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hinner0) (sq_nonneg _))
  exact hsum (by simpa [graphEigenbasis, OrthonormalBasis.reindex_apply] using hsi)

private lemma linearIndependent_mainEigenProj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset ℝ)
    (hM : (M : Set ℝ) = G.mainEigenvalues) :
    LinearIndependent ℝ (fun r : M ↦ (mainEigenProj G r.1).ofLp) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum r
  have hE : ∑ s : M, c s • mainEigenProj G s.1 = 0 :=
    WithLp.ofLp_injective 2 (by simpa using hsum)
  have hinner : @inner ℝ _ _ (mainEigenProj G r.1) (∑ s : M, c s • mainEigenProj G s.1) = 0 := by
    rw [hE, inner_zero_right]
  rw [inner_sum] at hinner
  simp_rw [inner_smul_right] at hinner
  rw [Finset.sum_eq_single r] at hinner
  · exact (mul_eq_zero.mp hinner).resolve_right fun h0 ↦
      mainEigenProj_ne_zero G (hM ▸ Finset.mem_coe.mpr r.2) (inner_self_eq_zero.mp h0)
  · intro s _ hsr
    have hne : r.1 ≠ s.1 := fun h ↦ hsr (Subtype.ext h.symm)
    simp [inner_mainEigenProj G r.1 s.1, hne]
  · intro hr'
    exact absurd (Finset.mem_univ r) hr'

private lemma sum_mainEigenProj_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset ℝ)
    (hM : (M : Set ℝ) = G.mainEigenvalues) :
    (∑ r ∈ M, (mainEigenProj G r).ofLp) = fun _ : V ↦ (1 : ℝ) := by
  let jE : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  have hE : ∑ r ∈ M, mainEigenProj G r = jE := by
    have hrepr := ((graphEigenbasis G).sum_repr jE).symm
    have hcoeff : ∀ i, ((graphEigenbasis G).repr jE).ofLp i =
        ∑ v, (graphEigenbasis G i).ofLp v := fun i ↦ by
      rw [(graphEigenbasis G).repr_apply_apply, real_inner_comm,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp [jE, dotProduct]
    simp_rw [hcoeff] at hrepr
    rw [hrepr]
    simp only [mainEigenProj]
    rw [← Finset.sum_biUnion (fun _ _ _ _ hrs ↦
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hrs (h1.symm.trans h2))]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    by_cases hsum0 : ∑ v : V, (graphEigenbasis G i).ofLp v = 0
    · simp [hsum0]
    · exfalso
      apply hi
      refine Finset.mem_biUnion.mpr ⟨G.adjEigenvalues i, ?_,
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
      rw [← Finset.mem_coe, hM, SimpleGraph.mem_mainEigenvalues_iff,
        G.isMainEigenvalue_iff_exists_eigenvectorBasis]
      exact ⟨i, rfl, by simpa [graphEigenbasis, OrthonormalBasis.reindex_apply] using hsum0⟩
  simpa [jE] using congrArg WithLp.ofLp hE

private lemma span_pow_mulVec_one_eq_fin {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) :
    Submodule.span ℝ (Set.range fun k : ℕ ↦ (B ^ k) *ᵥ fun _ : κ ↦ (1 : ℝ)) =
      Submodule.span ℝ
        (Set.range fun k : Fin (Fintype.card κ) ↦ (B ^ k.1) *ᵥ fun _ : κ ↦ (1 : ℝ)) := by
  by_cases hemp : IsEmpty κ
  · exact Subsingleton.elim _ _
  rw [not_isEmpty_iff] at hemp
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨k, rfl⟩
    dsimp only
    let p : ℝ[X] := Polynomial.X ^ k %ₘ B.charpoly
    have hpow : B ^ k = Polynomial.aeval B p := Matrix.pow_eq_aeval_mod_charpoly B k
    have hdeg_lt : p.degree < B.charpoly.degree :=
      Polynomial.degree_modByMonic_lt (Polynomial.X ^ k) (Matrix.charpoly_monic B)
    rw [Matrix.charpoly_degree_eq_dim B] at hdeg_lt
    have hnat_lt : p.natDegree < Fintype.card κ := by
      by_cases hp0 : p = 0
      · simp [hp0, Fintype.card_pos]
      · rw [Polynomial.degree_eq_natDegree hp0, Nat.cast_lt] at hdeg_lt
        exact hdeg_lt
    have hp_sum : p = ∑ j ∈ Finset.range (Fintype.card κ), Polynomial.monomial j (p.coeff j) :=
      Polynomial.as_sum_range' p (Fintype.card κ) hnat_lt
    have haeval : B ^ k = ∑ j : Fin (Fintype.card κ), p.coeff j.1 • B ^ j.1 := by
      rw [hpow]
      conv_lhs => rw [hp_sum]
      rw [map_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
    rw [haeval, Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [Matrix.smul_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rintro _ ⟨k, rfl⟩
    exact ⟨k.1, rfl⟩

/-- **Huang–Huang–Lu's walk-matrix rank theorem**: for any finite simple graph `G` and any
surjective equitable partition `π` of `G` with quotient matrix `B`, the number of distinct main
eigenvalues of `G` equals the rank of the quotient walk matrix `walkMatrix B`. -/
theorem ncard_mainEigenvalues_eq_rank_walkMatrix {V κ : Type*} [Fintype V] [Fintype κ]
    [DecidableEq κ] {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → κ}
    (hπ : Function.Surjective π) {B : Matrix κ κ ℝ}
    (heq : Matrix.IsEquitablePartition π B (G.adjMatrix ℝ)) :
    G.mainEigenvalues.ncard = (walkMatrix B).rank := by
  classical
  let M : Finset ℝ := G.finite_mainEigenvalues.toFinset
  have hM : (M : Set ℝ) = G.mainEigenvalues := G.finite_mainEigenvalues.coe_toFinset
  have hncard : G.mainEigenvalues.ncard = M.card := by
    rw [← hM, Set.ncard_coe_finset]
  let lift : (κ → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun v ↦ v ∘ π, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hlift_inj : Function.Injective lift := fun v₁ v₂ hv ↦
    funext fun c ↦ let ⟨v, hv'⟩ := hπ c; hv' ▸ congrFun hv v
  let K_all : Submodule ℝ (κ → ℝ) :=
    Submodule.span ℝ (Set.range fun k : ℕ ↦ (B ^ k) *ᵥ fun _ : κ ↦ (1 : ℝ))
  let W_all : Submodule ℝ (V → ℝ) :=
    Submodule.span ℝ (Set.range fun k : ℕ ↦ ((G.adjMatrix ℝ) ^ k) *ᵥ fun _ : V ↦ (1 : ℝ))
  let U_span : Submodule ℝ (V → ℝ) :=
    Submodule.span ℝ (Set.range fun r : M ↦ (mainEigenProj G r.1).ofLp)
  have hcol_eq : Set.range (walkMatrix B).col =
      Set.range fun k : Fin (Fintype.card κ) ↦ (B ^ k.1) *ᵥ fun _ : κ ↦ (1 : ℝ) := by
    ext v
    simp only [Set.mem_range, walkMatrix_col]
  have hK_eq : K_all = Submodule.span ℝ (Set.range (walkMatrix B).col) := by
    rw [hcol_eq]
    exact span_pow_mulVec_one_eq_fin B
  have hrank_K : (walkMatrix B).rank = Module.finrank ℝ K_all := by
    rw [hK_eq, Matrix.rank_eq_finrank_span_cols]
  have hmap : K_all.map lift = W_all := by
    rw [Submodule.map_span]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, lift, LinearMap.coe_mk,
      AddHom.coe_mk]
    exact exists_congr fun k ↦ by rw [pow_mulVec_one_of_isEquitablePartition heq k]
  have hrank_W : (walkMatrix B).rank = Module.finrank ℝ W_all := by
    rw [hrank_K, ← hmap, (Submodule.equivMapOfInjective lift hlift_inj K_all).finrank_eq]
  have hApow : ∀ k : ℕ, ((G.adjMatrix ℝ) ^ k) *ᵥ (fun _ : V ↦ (1 : ℝ)) =
      ∑ r : M, (r.1 ^ k) • (mainEigenProj G r.1).ofLp := fun k ↦ by
    rw [← sum_mainEigenProj_eq_one G M hM, Matrix.mulVec_sum, ← Finset.sum_coe_sort M]
    exact Finset.sum_congr rfl fun r _ ↦ pow_mulVec_mainEigenProj G k r.1
  have hWU : W_all ≤ U_span := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [hApow k]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  have hUW : U_span ≤ W_all := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, rfl⟩
    let eM : Fin M.card ≃ M := (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
    let ρ : Fin M.card → ℝ := fun i ↦ (eM i).1
    have hρ_inj : Function.Injective ρ := fun i j hij ↦
      eM.injective (Subtype.ext hij)
    let Vmat : Matrix (Fin M.card) (Fin M.card) ℝ := (Matrix.vandermonde ρ)ᵀ
    have hdetV : Vmat.det ≠ 0 := det_transpose_vandermonde_ne_zero_iff.mpr hρ_inj
    have hVinv : Vmat⁻¹ * Vmat = 1 := Matrix.nonsing_inv_mul Vmat (Ne.isUnit hdetV)
    let i₀ : Fin M.card := eM.symm r
    have hlin : ∑ k : Fin M.card, (Vmat⁻¹ i₀ k) •
        (((G.adjMatrix ℝ) ^ k.1) *ᵥ fun _ : V ↦ (1 : ℝ)) ∈ W_all :=
      Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k.1, rfl⟩)
    have heval : ∑ k : Fin M.card, (Vmat⁻¹ i₀ k) •
        (((G.adjMatrix ℝ) ^ k.1) *ᵥ fun _ : V ↦ (1 : ℝ)) =
        (mainEigenProj G r.1).ofLp := by
      simp_rw [hApow]
      simp_rw [← eM.sum_comp (fun x : M ↦ (x.1 ^ _) • (mainEigenProj G x.1).ofLp)]
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hcoeff : ∀ j : Fin M.card,
          ∑ k : Fin M.card, (Vmat⁻¹ i₀ k * (eM j).1 ^ k.1) • (mainEigenProj G (eM j).1).ofLp =
            ((1 : Matrix (Fin M.card) (Fin M.card) ℝ) i₀ j) •
              (mainEigenProj G (eM j).1).ofLp := fun j ↦ by
        rw [← Finset.sum_smul]
        congr 1
        have hmul_ij := congrFun (congrFun hVinv i₀) j
        simpa [Vmat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply, ρ]
          using hmul_ij
      simp_rw [hcoeff]
      rw [Finset.sum_eq_single i₀]
      · simp [i₀]
      · intro j _ hji
        simp [hji.symm]
      · intro hi₀'
        exact absurd (Finset.mem_univ i₀) hi₀'
    rwa [heval] at hlin
  have hfinrank_U : Module.finrank ℝ U_span = M.card := by
    rw [finrank_span_eq_card (linearIndependent_mainEigenProj G M hM), Fintype.card_coe]
  rw [hncard, hrank_W, le_antisymm hWU hUW, hfinrank_U]

end WalkMatrixRank

/-! ### 5. Full-Rank Quotient Spectral Characterization -/

section FullRankQuotient

/-- **Full-rank quotient characterization (general index type)**: if `π : V → κ` is a surjective
equitable partition of `G` with quotient matrix `B` such that `rank(W(B)) = Fintype.card κ` and
`det(B) ≠ 0`, then `G` has `Fintype.card κ` distinct main eigenvalues, `G.mainEigenvalues`
coincides with all characteristic roots of `B`, and every main eigenvalue of `G` is nonzero. -/
theorem mainEigenvalues_eq_charpoly_roots_of_rank_walkMatrix_eq_card {V κ : Type*}
    [Fintype V] [Fintype κ] [DecidableEq κ] {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : V → κ} (hπ : Function.Surjective π) {B : Matrix κ κ ℝ}
    (heq : Matrix.IsEquitablePartition π B (G.adjMatrix ℝ))
    (hrankW : (walkMatrix B).rank = Fintype.card κ) (hdetB : B.det ≠ 0) :
    G.mainEigenvalues.ncard = Fintype.card κ ∧
      G.mainEigenvalues = {μ : ℝ | B.charpoly.IsRoot μ} ∧
      ∀ μ ∈ G.mainEigenvalues, μ ≠ 0 := by
  have hncard : G.mainEigenvalues.ncard = Fintype.card κ := by
    rw [ncard_mainEigenvalues_eq_rank_walkMatrix hπ heq, hrankW]
  have hsub : G.mainEigenvalues ⊆ {μ : ℝ | B.charpoly.IsRoot μ} := fun μ hμ ↦
    isRoot_charpoly_of_isMainEigenvalue hπ heq ((SimpleGraph.mem_mainEigenvalues_iff G μ).mp hμ)
  have hroots_eq : (B.charpoly.roots.toFinset : Set ℝ) = {μ : ℝ | B.charpoly.IsRoot μ} := by
    ext μ
    simp [Polynomial.mem_roots (Matrix.charpoly_monic B).ne_zero]
  have hfin : ({μ : ℝ | B.charpoly.IsRoot μ}).Finite := by
    rw [← hroots_eq]
    exact B.charpoly.roots.toFinset.finite_toSet
  have hle : ({μ : ℝ | B.charpoly.IsRoot μ}).ncard ≤ G.mainEigenvalues.ncard := by
    rw [hncard, ← hroots_eq, Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' B.charpoly).trans_eq (Matrix.charpoly_natDegree_eq_dim B))
  have heq_set : G.mainEigenvalues = {μ : ℝ | B.charpoly.IsRoot μ} :=
    Set.eq_of_subset_of_ncard_le hsub hle hfin
  refine ⟨hncard, heq_set, fun μ hμ hμ0 ↦ ?_⟩
  subst hμ0
  have hroot0 : B.charpoly.eval 0 = 0 := (hsub hμ).eq_zero
  have heval0 : B.charpoly.eval 0 = (-B).det := by
    rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
  rw [heval0, Matrix.det_neg, mul_eq_zero] at hroot0
  exact hroot0.elim (fun h1 ↦ pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) h1) hdetB

/-- **Full-rank quotient characterization**: if `π : V → Fin r` is a surjective equitable
partition of `G` with `r × r` quotient matrix `B` such that `det(W(B)) ≠ 0` and `det(B) ≠ 0`,
then `G` has `r` distinct main eigenvalues, `G.mainEigenvalues` coincides with all
characteristic roots of `B`, and every main eigenvalue of `G` is nonzero. -/
theorem mainEigenvalues_eq_charpoly_roots_of_det_walkMatrix_ne_zero {V : Type*}
    [Fintype V] {r : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : V → Fin r} (hπ : Function.Surjective π) {B : Matrix (Fin r) (Fin r) ℝ}
    (heq : Matrix.IsEquitablePartition π B (G.adjMatrix ℝ))
    (hdetW : ((walkMatrix B).submatrix id (finCongr (Fintype.card_fin r).symm)).det ≠ 0)
    (hdetB : B.det ≠ 0) :
    G.mainEigenvalues.ncard = r ∧
      G.mainEigenvalues = {μ : ℝ | B.charpoly.IsRoot μ} ∧
      ∀ μ ∈ G.mainEigenvalues, μ ≠ 0 := by
  have hrankW : (walkMatrix B).rank = Fintype.card (Fin r) := by
    have hrank_sub :
        ((walkMatrix B).submatrix id (finCongr (Fintype.card_fin r).symm)).rank = r := by
      simpa using Matrix.rank_of_det_ne_zero hdetW
    have hcol_sub :
        Set.range ((walkMatrix B).submatrix id (finCongr (Fintype.card_fin r).symm)).col =
          Set.range (walkMatrix B).col := by
      ext v
      simp only [Set.mem_range]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨finCongr (Fintype.card_fin r).symm k, hk⟩,
        fun ⟨k, hk⟩ ↦ ⟨finCongr (Fintype.card_fin r) k, by
          ext i
          simpa using congrFun hk i⟩⟩
    rw [Matrix.rank_eq_finrank_span_cols, hcol_sub, ← Matrix.rank_eq_finrank_span_cols] at hrank_sub
    simpa using hrank_sub
  simpa using mainEigenvalues_eq_charpoly_roots_of_rank_walkMatrix_eq_card hπ heq hrankW hdetB

end FullRankQuotient

end Papers.arxiv_2604_26603
