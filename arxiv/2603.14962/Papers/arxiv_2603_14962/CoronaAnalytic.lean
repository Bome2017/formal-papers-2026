module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdi, Edy Tri Baskoro, Aditya Purwa
   Santika, "Further Results on the Quadratic Embedding Constants of Corona Graphs",
   arXiv:2603.14962, https://arxiv.org/abs/2603.14962. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.MainEigenvalue
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Adjacency Spectrum, Shifted Resolvents, and the Corona Spectral Function

This module develops the spectral theory of the second factor `H` appearing in the quadratic
embedding constant of Frucht--Harary corona graphs `G ⊙ H` under standard Lean axioms.

In the first part, we define the classicalized real adjacency spectrum `adjSpectrum H` and minimum
adjacency eigenvalue `minAdjEigenvalue H` without requiring decidability typeclasses on callers,
establish determinant and sorted-eigenvalue characterizations, prove the symmetric kernel/range
orthogonality dichotomy for `A_H + (2 + λ) I` when `ker(A_H + (2 + λ) I) ∩ 1^⊥ = {0}`, and derive
spectral bounds and zero-sum minimum-eigenvalue eigenvectors for `κ`-regular graphs.

In the second part, we construct the positive orthonormal-projection weights
`mainEigenvalueWeight H θ` on the main eigenvalues of `H`, analyze the shifted resolvent vector
`(A_H + (2 + λ) I)⁻¹ 1` and its quadratic form `coronaResolventQuad H λ`, and define the rational
continuation `coronaPsi H` (`ψ_H`) via cleared-denominator polynomials over the main eigenvalues.
The inverse `coronaPsiInv H` and regular-graph threshold formulas are developed in the companion
module `CoronaPsiInverse`.

## Main declarations

- **Adjacency spectrum, kernel dichotomy, and minimum eigenvalue**:
  `adjSpectrum`, `adjSpectrum_def`, `mem_adjSpectrum_iff_exists_eigenvector`,
  `adjSpectrum_eq_range_adjEigenvalues`, `finite_adjSpectrum`, `nonempty_adjSpectrum`,
  `mem_adjSpectrum_iff_det_eq_zero`, `mainEigenvalues_subset_adjSpectrum`,
  `not_exists_shiftedAdj_mulVec_eq_one_of_ker_inter_ortho_eq_bot`,
  `exists_main_unit_ker_basis_of_ker_inter_ortho_eq_bot`,
  `exists_smul_of_shiftedAdj_mulVec_eq_zero_of_ker_inter_ortho_eq_bot`,
  `minAdjEigenvalue`, `minAdjEigenvalue_def`, `isLeast_adjSpectrum_minAdjEigenvalue`,
  `minAdjEigenvalue_mem_adjSpectrum`, `minAdjEigenvalue_le_of_mem_adjSpectrum`,
  `mem_adjSpectrum_of_isRegularOfDegree`, `abs_le_of_mem_adjSpectrum_of_isRegularOfDegree`,
  `neg_deg_le_minAdjEigenvalue_of_isRegularOfDegree`,
  `minAdjEigenvalue_le_deg_of_isRegularOfDegree`,
  `minAdjEigenvalue_lt_zero_of_isRegularOfDegree`,
  `exists_zero_sum_eigenvector_minAdjEigenvalue_of_isRegularOfDegree`.
- **Main eigenvalue weights, shifted resolvent, and rational continuation `ψ_H`**:
  `mainEigenvalueFinset`, `mainEigenvalueWeight`, `mainEigenvalueWeight_pos`,
  `sum_mainEigenvalueWeight`, `isUnit_shiftedAdj_of_not_mem_adjSpectrum`,
  `coronaResolventVec`, `shiftedAdj_mulVec_coronaResolventVec`, `coronaResolventQuad`,
  `coronaResolventQuad_eq_sum`, `sum_sq_coronaResolventVec_eq_sum`,
  `coronaPsiNumerPoly`, `coronaPsiDenomPoly`, `coronaPsi`, `coronaPsi_def`,
  `coronaPsiDenomPoly_eq_mul_one_add_resolvent`, `coronaPsi_eq_resolvent_div`.

## Source correspondence

Corresponds to `FBS-Mathematical_Sciences.tex`:
- Section 1 (lines 145--163), Section 2 (lines 356--367), and Section 3 (lines 426--434,
  610--625): `adjSpectrum`, `mem_adjSpectrum_iff_det_eq_zero`,
  `not_exists_shiftedAdj_mulVec_eq_one_of_ker_inter_ortho_eq_bot`,
  `exists_smul_of_shiftedAdj_mulVec_eq_zero_of_ker_inter_ortho_eq_bot`,
  `coronaPsi`, `coronaPsi_eq_resolvent_div`.
- Section 4 (lines 718--815): `minAdjEigenvalue`,
  `exists_zero_sum_eigenvector_minAdjEigenvalue_of_isRegularOfDegree`.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2603_14962

/-! ### 1. Adjacency Spectrum, Kernel Dichotomy, and Minimum Eigenvalue -/

section AdjacencySpectrum

variable {V₂ : Type*}

/-- Real adjacency matrix of a simple graph `H` using classical decidability so callers need not
provide `[DecidableRel H.Adj]`. -/
noncomputable def clAdjMatrix (H : SimpleGraph V₂) : Matrix V₂ V₂ ℝ := by
  classical
  exact H.adjMatrix ℝ

private lemma clAdjMatrix_eq (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    clAdjMatrix H = H.adjMatrix ℝ := by
  unfold clAdjMatrix
  ext i j
  simp only [SimpleGraph.adjMatrix_apply]
  split_ifs <;> rfl

/-- Definitional unfolding of `clAdjMatrix` when `[DecidableRel H.Adj]` is in scope. -/
theorem clAdjMatrix_def (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    clAdjMatrix H = H.adjMatrix ℝ :=
  clAdjMatrix_eq H

private lemma isHermitian_clAdjMatrix (H : SimpleGraph V₂) : (clAdjMatrix H).IsHermitian := by
  classical
  rw [clAdjMatrix_eq]
  exact H.isHermitian_adjMatrix_real

private lemma isSymm_clAdjMatrix (H : SimpleGraph V₂) : (clAdjMatrix H).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_clAdjMatrix H)

/-- Shifted adjacency matrix `A_H + c I` using classical decidability. -/
noncomputable def shiftedAdj (H : SimpleGraph V₂) (c : ℝ) : Matrix V₂ V₂ ℝ := by
  classical
  exact clAdjMatrix H + c • (1 : Matrix V₂ V₂ ℝ)

private lemma shiftedAdj_eq [DecidableEq V₂] (H : SimpleGraph V₂) [DecidableRel H.Adj] (c : ℝ) :
    shiftedAdj H c = H.adjMatrix ℝ + c • (1 : Matrix V₂ V₂ ℝ) := by
  unfold shiftedAdj
  rw [clAdjMatrix_eq]
  have hd : Classical.decEq V₂ = ‹DecidableEq V₂› := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  congr!

/-- Definitional unfolding of `shiftedAdj` when `[DecidableEq V₂]` and `[DecidableRel H.Adj]` are in
scope. -/
theorem shiftedAdj_def [DecidableEq V₂] (H : SimpleGraph V₂) [DecidableRel H.Adj] (c : ℝ) :
    shiftedAdj H c = H.adjMatrix ℝ + c • (1 : Matrix V₂ V₂ ℝ) :=
  shiftedAdj_eq H c

private lemma isSymm_shiftedAdj (H : SimpleGraph V₂) (c : ℝ) : (shiftedAdj H c).IsSymm := by
  classical
  unfold shiftedAdj
  exact (isSymm_clAdjMatrix H).add (Matrix.isSymm_one.smul c)

variable [Fintype V₂]

/-- The set of real eigenvalues of the adjacency matrix of a finite simple graph `H`. -/
def adjSpectrum (H : SimpleGraph V₂) : Set ℝ :=
  {θ : ℝ | ∃ x : V₂ → ℝ, x ≠ 0 ∧ clAdjMatrix H *ᵥ x = θ • x}

/-- Definitional expansion of `adjSpectrum` under `[DecidableRel H.Adj]`. -/
theorem adjSpectrum_def (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    adjSpectrum H = {θ : ℝ | ∃ x : V₂ → ℝ, x ≠ 0 ∧ (H.adjMatrix ℝ) *ᵥ x = θ • x} := by
  ext θ
  simp only [adjSpectrum, Set.mem_ofPred_eq]
  rw [clAdjMatrix_eq]

/-- Membership in `adjSpectrum H` via a nonzero real eigenvector (classicalized adjacency matrix).
-/
theorem mem_adjSpectrum_iff_exists_eigenvector (H : SimpleGraph V₂) (θ : ℝ) :
    θ ∈ adjSpectrum H ↔
      ∃ x : V₂ → ℝ, x ≠ 0 ∧ (by classical exact H.adjMatrix ℝ) *ᵥ x = θ • x := by
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  rw [adjSpectrum_def]
  rfl

/-- Classicalized orthonormal eigenbasis of `H.adjMatrix ℝ`. -/
noncomputable def clEigenbasis (H : SimpleGraph V₂) :
    OrthonormalBasis (Fin (Fintype.card V₂)) ℝ (EuclideanSpace ℝ V₂) := by
  classical
  exact (H.isHermitian_adjMatrix_real.eigenvectorBasis.reindex
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V₂))).symm)

/-- Classicalized sorted real adjacency eigenvalues of `H`. -/
noncomputable def clEigenvalues (H : SimpleGraph V₂) : Fin (Fintype.card V₂) → ℝ := by
  classical
  exact H.adjEigenvalues

private lemma clEigenvalues_eq [DecidableEq V₂] (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    clEigenvalues H = H.adjEigenvalues := by
  unfold clEigenvalues
  have hd1 : Classical.decEq V₂ = ‹DecidableEq V₂› := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  have hd2 : Classical.decRel H.Adj = ‹DecidableRel H.Adj› :=
    funext₂ fun _ _ ↦ Subsingleton.elim _ _
  congr!

private lemma clAdjMatrix_mulVec_clEigenbasis (H : SimpleGraph V₂)
    (i : Fin (Fintype.card V₂)) :
    clAdjMatrix H *ᵥ (clEigenbasis H i).ofLp =
      clEigenvalues H i • (clEigenbasis H i).ofLp := by
  classical
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V₂))
  have hval : H.isHermitian_adjMatrix_real.eigenvalues (e i) = H.adjEigenvalues i := by
    rw [H.isHermitian_adjMatrix_real.eigenvalues_apply_equivOfCardEq,
      SimpleGraph.adjEigenvalues_def]
  simpa [clAdjMatrix_eq, clEigenbasis, clEigenvalues, OrthonormalBasis.reindex_apply, e, hval] using
    H.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis (e i)

private lemma clEigenbasis_repr_eq_zero_of_mulVec {H : SimpleGraph V₂} {θ : ℝ} {x : V₂ → ℝ}
    (hx : clAdjMatrix H *ᵥ x = θ • x) {i : Fin (Fintype.card V₂)}
    (hne : clEigenvalues H i ≠ θ) :
    ((clEigenbasis H).repr (WithLp.toLp 2 x)).ofLp i = 0 := by
  classical
  let xE : EuclideanSpace ℝ V₂ := WithLp.toLp 2 x
  have hsymm := ((Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_clAdjMatrix H))
    (clEigenbasis H i) xE).symm
  have h1 : ((clAdjMatrix H).toEuclideanLin xE).ofLp = (θ • xE).ofLp := by
    simpa [Matrix.toLpLin_apply, xE] using hx
  have h2 : ((clAdjMatrix H).toEuclideanLin (clEigenbasis H i)).ofLp =
      (clEigenvalues H i • clEigenbasis H i).ofLp := by
    simpa [Matrix.toLpLin_apply] using clAdjMatrix_mulVec_clEigenbasis H i
  rw [WithLp.ofLp_injective 2 h1, WithLp.ofLp_injective 2 h2, inner_smul_right, inner_smul_left,
    RCLike.conj_to_real, ← (clEigenbasis H).repr_apply_apply] at hsymm
  exact (mul_eq_zero.mp (by linarith :
    (clEigenvalues H i - θ) * ((clEigenbasis H).repr xE).ofLp i = 0)).resolve_left
      (sub_ne_zero.mpr hne)

/-- Under explicit decidability instances, `adjSpectrum H` coincides with `Set.range` of the sorted
eigenvalue tuple `H.adjEigenvalues`. -/
theorem adjSpectrum_eq_range_adjEigenvalues [DecidableEq V₂] (H : SimpleGraph V₂)
    [DecidableRel H.Adj] :
    adjSpectrum H = Set.range H.adjEigenvalues := by
  rw [← clEigenvalues_eq H]
  ext θ
  constructor
  · rintro ⟨x, hx0, hx⟩
    let xE : EuclideanSpace ℝ V₂ := WithLp.toLp 2 x
    have hxE : (clEigenbasis H).repr xE ≠ 0 := by
      intro h0
      apply hx0
      have h0' : xE = 0 := (clEigenbasis H).repr.map_eq_zero_iff.mp h0
      exact congrArg WithLp.ofLp h0'
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ((WithLp.ofLp_eq_zero 2).ne.mpr hxE)
    refine ⟨i, ?_⟩
    by_contra hne
    exact hi (clEigenbasis_repr_eq_zero_of_mulVec hx hne)
  · rintro ⟨i, rfl⟩
    refine ⟨(clEigenbasis H i).ofLp, ?_, clAdjMatrix_mulVec_clEigenbasis H i⟩
    exact (WithLp.ofLp_eq_zero 2).ne.mpr ((clEigenbasis H).orthonormal.ne_zero i)

/-- Every finite simple graph has a finite real adjacency spectrum. -/
theorem finite_adjSpectrum (H : SimpleGraph V₂) : (adjSpectrum H).Finite := by
  classical
  rw [adjSpectrum_eq_range_adjEigenvalues]
  exact Set.finite_range _

/-- On a nonempty finite vertex type, `adjSpectrum H` is nonempty. -/
theorem nonempty_adjSpectrum [Nonempty V₂] (H : SimpleGraph V₂) : (adjSpectrum H).Nonempty := by
  classical
  rw [adjSpectrum_eq_range_adjEigenvalues]
  have : Nonempty (Fin (Fintype.card V₂)) := Fin.pos_iff_nonempty.mp Fintype.card_pos
  exact Set.range_nonempty _

private lemma shiftedAdj_mulVec_eq_zero_iff {H : SimpleGraph V₂} {lam : ℝ} {x : V₂ → ℝ} :
    shiftedAdj H (2 + lam) *ᵥ x = 0 ↔ clAdjMatrix H *ᵥ x = (-2 - lam) • x := by
  classical
  unfold shiftedAdj
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  constructor <;> intro h <;> ext i
  · have hi := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    linarith
  · have hi := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    linarith

/-- Kernel characterization of `shiftedAdj H (2 + lam)` via `clAdjMatrix H`. -/
theorem shiftedAdj_mulVec_eq_zero_iff_clAdj {H : SimpleGraph V₂} {lam : ℝ} {x : V₂ → ℝ} :
    shiftedAdj H (2 + lam) *ᵥ x = 0 ↔ clAdjMatrix H *ᵥ x = (-2 - lam) • x :=
  shiftedAdj_mulVec_eq_zero_iff

/-- Determinant characterization of shifted spectral membership: `-2 - lam ∈ adjSpectrum H` if and
only if `det (A_H + (lam + 2) • I) = 0`. -/
theorem mem_adjSpectrum_iff_det_eq_zero [DecidableEq V₂] (H : SimpleGraph V₂)
    [DecidableRel H.Adj] (lam : ℝ) :
    -2 - lam ∈ adjSpectrum H ↔
      ((H.adjMatrix ℝ) + (lam + 2) • (1 : Matrix V₂ V₂ ℝ)).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  have hshift : H.adjMatrix ℝ + (lam + 2) • (1 : Matrix V₂ V₂ ℝ) = shiftedAdj H (2 + lam) := by
    rw [shiftedAdj_eq, add_comm lam 2]
  rw [hshift]
  simp only [adjSpectrum, Set.mem_ofPred_eq, ne_eq]
  exact exists_congr fun x ↦ and_congr_right fun _ ↦
    (shiftedAdj_mulVec_eq_zero_iff (H := H) (lam := lam) (x := x)).symm

/-- Every main eigenvalue of `H` belongs to `adjSpectrum H`. -/
theorem mainEigenvalues_subset_adjSpectrum (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    H.mainEigenvalues ⊆ adjSpectrum H := by
  rw [adjSpectrum_def]
  intro θ hθ
  rw [SimpleGraph.mem_mainEigenvalues_iff, SimpleGraph.isMainEigenvalue_def] at hθ
  obtain ⟨x, hx0, hmul, _⟩ := hθ
  exact ⟨x, hx0, hmul⟩

/-- **Symmetric range/kernel orthogonality (part 1)**: if `-2 - lam ∈ adjSpectrum H` and
`ker(A_H + (2 + lam) I) ∩ 1^⊥ = {0}`, then the all-ones vector `1` does not lie in the column
space of `A_H + (2 + lam) I`. -/
theorem not_exists_shiftedAdj_mulVec_eq_one_of_ker_inter_ortho_eq_bot
    [DecidableEq V₂] (H : SimpleGraph V₂) [DecidableRel H.Adj] {lam : ℝ}
    (hspec : -2 - lam ∈ adjSpectrum H)
    (hker : ¬ ∃ x : V₂ → ℝ, x ≠ 0 ∧
      ((H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)) *ᵥ x = 0 ∧ ∑ i, x i = 0) :
    ¬ ∃ y : V₂ → ℝ, ((H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)) *ᵥ y = 1 := by
  rintro ⟨y, hy⟩
  rw [adjSpectrum_def] at hspec
  obtain ⟨x, hx0, hx⟩ := hspec
  have hx_ker : ((H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)) *ᵥ x = 0 := by
    rw [← shiftedAdj_eq, shiftedAdj_mulVec_eq_zero_iff, clAdjMatrix_eq]
    exact hx
  apply hker
  refine ⟨x, hx0, hx_ker, ?_⟩
  let M := (H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)
  have hM : M.IsSymm := (H.isSymm_adjMatrix (α := ℝ)).add (Matrix.isSymm_one.smul (2 + lam))
  have hsum : ∑ i, x i = (1 : V₂ → ℝ) ⬝ᵥ x := by simp [dotProduct]
  rw [hsum, ← hy]
  change (M *ᵥ y) ⬝ᵥ x = 0
  have hcom := hM.dotProduct_mulVec_comm (x := x) (y := y)
  rw [dotProduct_comm] at hcom
  rw [hcom, show M *ᵥ x = 0 from hx_ker, dotProduct_zero]

/-- **Symmetric range/kernel orthogonality (part 2)**: if `-2 - lam ∈ adjSpectrum H` and
`ker(A_H + (2 + lam) I) ∩ 1^⊥ = {0}`, then `-2 - lam` is a main eigenvalue of `H` whose shifted
kernel is 1-dimensional and spanned by a unit vector `x₀` with nonzero coordinate sum. -/
theorem exists_main_unit_ker_basis_of_ker_inter_ortho_eq_bot
    [DecidableEq V₂] (H : SimpleGraph V₂) [DecidableRel H.Adj] {lam : ℝ}
    (hspec : -2 - lam ∈ adjSpectrum H)
    (hker : ¬ ∃ x : V₂ → ℝ, x ≠ 0 ∧
      ((H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)) *ᵥ x = 0 ∧ ∑ i, x i = 0) :
    -2 - lam ∈ H.mainEigenvalues ∧
      ∃ x₀ : V₂ → ℝ, x₀ ⬝ᵥ x₀ = 1 ∧
        ((H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)) *ᵥ x₀ = 0 ∧
        ∑ i, x₀ i ≠ 0 ∧
        ∀ x : V₂ → ℝ, ((H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)) *ᵥ x = 0 →
          ∃ c : ℝ, x = c • x₀ := by
  rw [adjSpectrum_def] at hspec
  obtain ⟨w, hw0, hw⟩ := hspec
  let M := (H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)
  have hw_ker : M *ᵥ w = 0 := by
    dsimp [M]
    rw [← shiftedAdj_eq, shiftedAdj_mulVec_eq_zero_iff, clAdjMatrix_eq]
    exact hw
  have hw_sum : ∑ i, w i ≠ 0 := fun hs ↦ hker ⟨w, hw0, hw_ker, hs⟩
  have hmain : -2 - lam ∈ H.mainEigenvalues := by
    rw [SimpleGraph.mem_mainEigenvalues_iff, SimpleGraph.isMainEigenvalue_def]
    exact ⟨w, hw0, hw, hw_sum⟩
  have hw_pos : 0 < w ⬝ᵥ w := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := w)).mpr hw0
  let s : ℝ := (Real.sqrt (w ⬝ᵥ w))⁻¹
  have hs_ne : s ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hw_pos)
  let x₀ : V₂ → ℝ := s • w
  have hx₀_ker : M *ᵥ x₀ = 0 := by
    dsimp [x₀]
    rw [Matrix.mulVec_smul, hw_ker, smul_zero]
  refine ⟨hmain, x₀, ?_, hx₀_ker, ?_, fun x hx ↦ ?_⟩
  · dsimp [x₀]
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hsq : s * s = (w ⬝ᵥ w)⁻¹ := by simp only [s, ← mul_inv, Real.mul_self_sqrt hw_pos.le]
    rw [hsq, inv_mul_cancel₀ hw_pos.ne']
  · dsimp [x₀]
    simp only [← Finset.mul_sum]
    exact mul_ne_zero hs_ne hw_sum
  · have hx₀_sum : ∑ i, x₀ i ≠ 0 := by
      dsimp [x₀]
      simp only [← Finset.mul_sum]
      exact mul_ne_zero hs_ne hw_sum
    let c : ℝ := (∑ i, x i) / (∑ i, x₀ i)
    refine ⟨c, ?_⟩
    by_contra hne
    have hdiff_ne : x - c • x₀ ≠ 0 := sub_ne_zero.mpr hne
    have hdiff_ker : M *ᵥ (x - c • x₀) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, show M *ᵥ x = 0 from hx, hx₀_ker,
        smul_zero, sub_zero]
    have hdiff_sum : ∑ i, (x - c • x₀) i = 0 := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      rw [div_mul_cancel₀ _ hx₀_sum, sub_self]
    exact hker ⟨x - c • x₀, hdiff_ne, hdiff_ker, hdiff_sum⟩

/-- **Parameterized 1-dimensional kernel factorization**: under the hypotheses of
`exists_main_unit_ker_basis_of_ker_inter_ortho_eq_bot`, any family `ξ : V₂ → V₁ → ℝ` annihilated
fiberwise by `A_H + (2 + lam) I` factors as `ξ i = x₀ i • u` for a unit kernel generator `x₀` with
`∑ i, x₀ i ≠ 0` and a vector `u : V₁ → ℝ`. -/
theorem exists_smul_of_shiftedAdj_mulVec_eq_zero_of_ker_inter_ortho_eq_bot
    {V₁ : Type*} [DecidableEq V₂] (H : SimpleGraph V₂) [DecidableRel H.Adj] {lam : ℝ}
    (hspec : -2 - lam ∈ adjSpectrum H)
    (hker : ¬ ∃ x : V₂ → ℝ, x ≠ 0 ∧
      ((H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)) *ᵥ x = 0 ∧ ∑ i, x i = 0)
    {ξ : V₂ → V₁ → ℝ}
    (hξ : ∀ v i, (((H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)) *ᵥ
      (fun j ↦ ξ j v)) i = 0) :
    ∃ (x₀ : V₂ → ℝ) (u : V₁ → ℝ), x₀ ⬝ᵥ x₀ = 1 ∧
      ((H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)) *ᵥ x₀ = 0 ∧
      ∑ i, x₀ i ≠ 0 ∧ ∀ i, ξ i = x₀ i • u := by
  obtain ⟨_, x₀, hx₀_norm, hx₀_ker, hx₀_sum, hspan⟩ :=
    exists_main_unit_ker_basis_of_ker_inter_ortho_eq_bot H hspec hker
  have hv_span : ∀ v : V₁, ∃ c : ℝ, (fun j ↦ ξ j v) = c • x₀ := fun v ↦
    hspan (fun j ↦ ξ j v) (funext (hξ v))
  choose u hu using hv_span
  refine ⟨x₀, u, hx₀_norm, hx₀_ker, hx₀_sum, fun i ↦ funext fun v ↦ ?_⟩
  have huv := congrFun (hu v) i
  simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using huv

/-- The minimum real eigenvalue `min ev(A_H)` of the adjacency matrix of a finite simple graph `H`.
-/
noncomputable def minAdjEigenvalue (H : SimpleGraph V₂) : ℝ :=
  sInf (adjSpectrum H)

/-- Definitional unfolding of `minAdjEigenvalue`. -/
theorem minAdjEigenvalue_def (H : SimpleGraph V₂) :
    minAdjEigenvalue H = sInf (adjSpectrum H) :=
  rfl

/-- On a nonempty finite vertex type, `minAdjEigenvalue H` is the least element of `adjSpectrum H`.
-/
theorem isLeast_adjSpectrum_minAdjEigenvalue [Nonempty V₂] (H : SimpleGraph V₂) :
    IsLeast (adjSpectrum H) (minAdjEigenvalue H) := by
  refine ⟨(finite_adjSpectrum H).isCompact.sInf_mem (nonempty_adjSpectrum H), ?_⟩
  intro θ hθ
  exact csInf_le (finite_adjSpectrum H).bddBelow hθ

/-- On a nonempty finite vertex type, `minAdjEigenvalue H` belongs to `adjSpectrum H`. -/
theorem minAdjEigenvalue_mem_adjSpectrum [Nonempty V₂] (H : SimpleGraph V₂) :
    minAdjEigenvalue H ∈ adjSpectrum H :=
  (isLeast_adjSpectrum_minAdjEigenvalue H).1

/-- Any real adjacency eigenvalue `θ ∈ adjSpectrum H` satisfies `minAdjEigenvalue H ≤ θ`. -/
theorem minAdjEigenvalue_le_of_mem_adjSpectrum (H : SimpleGraph V₂) {θ : ℝ}
    (hθ : θ ∈ adjSpectrum H) :
    minAdjEigenvalue H ≤ θ :=
  csInf_le (finite_adjSpectrum H).bddBelow hθ

section RegularSpectrum

/-- For a `κ`-regular graph `H` on a nonempty finite vertex type, `(κ : ℝ)` is an adjacency
eigenvalue (with eigenvector `1`). -/
theorem mem_adjSpectrum_of_isRegularOfDegree [Nonempty V₂] {H : SimpleGraph V₂}
    [DecidableRel H.Adj] {κ : ℕ} (hH : H.IsRegularOfDegree κ) :
    (κ : ℝ) ∈ adjSpectrum H := by
  rw [adjSpectrum_def]
  refine ⟨fun _ ↦ (1 : ℝ), ?_, ?_⟩
  · obtain ⟨v₀⟩ := ‹Nonempty V₂›
    exact Function.ne_iff.mpr ⟨v₀, one_ne_zero⟩
  · ext v
    have hrow : ((H.adjMatrix ℝ) *ᵥ (fun _ : V₂ ↦ (1 : ℝ))) v = (H.degree v : ℝ) * 1 :=
      H.adjMatrix_mulVec_const_apply (v := v) (a := (1 : ℝ))
    rw [hrow, hH.degree_eq v]
    simp

/-- Every real adjacency eigenvalue `θ` of a `κ`-regular finite simple graph satisfies
`|θ| ≤ κ`. -/
theorem abs_le_of_mem_adjSpectrum_of_isRegularOfDegree {H : SimpleGraph V₂} [DecidableRel H.Adj]
    {κ : ℕ} (hH : H.IsRegularOfDegree κ) {θ : ℝ} (hθ : θ ∈ adjSpectrum H) :
    |θ| ≤ (κ : ℝ) := by
  rw [adjSpectrum_def] at hθ
  obtain ⟨x, hx0, hx⟩ := hθ
  have hne : (Finset.univ : Finset V₂).Nonempty := by
    obtain ⟨v, _⟩ := Function.ne_iff.mp hx0
    exact ⟨v, Finset.mem_univ v⟩
  obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_max_image Finset.univ (fun v ↦ |x v|) hne
  have hv₀_pos : 0 < |x v₀| := by
    by_contra hle
    apply hx0
    ext v
    exact abs_eq_zero.mp (le_antisymm ((hv₀_max v (Finset.mem_univ v)).trans (not_lt.mp hle))
      (abs_nonneg _))
  have hrow := congrFun hx v₀
  rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
  have habs : |θ| * |x v₀| ≤ (κ : ℝ) * |x v₀| := by
    rw [← abs_mul, ← hrow]
    calc
      |∑ u ∈ H.neighborFinset v₀, x u|
        ≤ ∑ u ∈ H.neighborFinset v₀, |x u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ H.neighborFinset v₀, |x v₀| :=
          Finset.sum_le_sum fun u _ ↦ hv₀_max u (Finset.mem_univ u)
      _ = (κ : ℝ) * |x v₀| := by
          rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree,
            hH.degree_eq v₀]
  exact le_of_mul_le_mul_right habs hv₀_pos

/-- For a `κ`-regular graph on a nonempty finite vertex type, `-κ ≤ minAdjEigenvalue H`. -/
theorem neg_deg_le_minAdjEigenvalue_of_isRegularOfDegree [Nonempty V₂] {H : SimpleGraph V₂}
    [DecidableRel H.Adj] {κ : ℕ} (hH : H.IsRegularOfDegree κ) :
    -(κ : ℝ) ≤ minAdjEigenvalue H :=
  (abs_le.mp (abs_le_of_mem_adjSpectrum_of_isRegularOfDegree hH
    (minAdjEigenvalue_mem_adjSpectrum H))).1

/-- For a `κ`-regular graph on a nonempty finite vertex type, `minAdjEigenvalue H ≤ κ`. -/
theorem minAdjEigenvalue_le_deg_of_isRegularOfDegree [Nonempty V₂] {H : SimpleGraph V₂}
    [DecidableRel H.Adj] {κ : ℕ} (hH : H.IsRegularOfDegree κ) :
    minAdjEigenvalue H ≤ (κ : ℝ) :=
  minAdjEigenvalue_le_of_mem_adjSpectrum H (mem_adjSpectrum_of_isRegularOfDegree hH)

/-- If `H` is `κ`-regular with `κ ≥ 1` on a finite vertex type, then `minAdjEigenvalue H < 0`. -/
theorem minAdjEigenvalue_lt_zero_of_isRegularOfDegree [Nonempty V₂] {H : SimpleGraph V₂}
    [DecidableRel H.Adj] {κ : ℕ} (hH : H.IsRegularOfDegree κ) (hκ : 1 ≤ κ) :
    minAdjEigenvalue H < 0 := by
  classical
  have hsum := H.sum_adjEigenvalues_eq_zero
  have hκ_mem := mem_adjSpectrum_of_isRegularOfDegree hH
  by_contra hge
  push Not at hge
  have hall_nonneg : ∀ i : Fin (Fintype.card V₂), 0 ≤ H.adjEigenvalues i := fun i ↦
    hge.trans (minAdjEigenvalue_le_of_mem_adjSpectrum H (by
      rw [adjSpectrum_eq_range_adjEigenvalues]; exact ⟨i, rfl⟩))
  have hall_zero : ∀ i ∈ Finset.univ, H.adjEigenvalues i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hall_nonneg i).mp hsum
  rw [adjSpectrum_eq_range_adjEigenvalues] at hκ_mem
  obtain ⟨i, hi⟩ := hκ_mem
  have hκ0 : (κ : ℝ) = 0 := hi.symm.trans (hall_zero i (Finset.mem_univ i))
  have hκ_pos : (0 : ℝ) < κ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hκ))
  linarith

/-- On any nontrivial finite vertex type (`|V₂| ≥ 2`), `minAdjEigenvalue H` of a `κ`-regular graph
`H` always admits a nonzero real eigenvector orthogonal to the all-ones vector `1` (even when
`κ = 0`, where `minAdjEigenvalue H = 0` has geometric multiplicity `|V₂| ≥ 2`). -/
theorem exists_zero_sum_eigenvector_minAdjEigenvalue_of_isRegularOfDegree [Nontrivial V₂]
    {H : SimpleGraph V₂} [DecidableRel H.Adj] {κ : ℕ} (hH : H.IsRegularOfDegree κ) :
    ∃ x : V₂ → ℝ, x ≠ 0 ∧ (H.adjMatrix ℝ) *ᵥ x = minAdjEigenvalue H • x ∧ ∑ i, x i = 0 := by
  classical
  by_cases hκ : κ = 0
  · subst hκ
    have hbot : H = ⊥ := by
      ext u v
      simp only [SimpleGraph.bot_adj, iff_false]
      intro hadj
      have hdeg := hH.degree_eq u
      have hmem : v ∈ H.neighborFinset u := (H.mem_neighborFinset u v).mpr hadj
      have hcard : (H.neighborFinset u).card = 0 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg]
      have hemp : H.neighborFinset u = ∅ := Finset.card_eq_zero.mp hcard
      rw [hemp] at hmem
      exact Finset.notMem_empty v hmem
    subst hbot
    have hspec0 : adjSpectrum (⊥ : SimpleGraph V₂) = {0} := by
      ext θ
      rw [adjSpectrum_def]
      have hadj0 : (⊥ : SimpleGraph V₂).adjMatrix ℝ = 0 := by
        ext i j; simp [SimpleGraph.adjMatrix_apply]
      rw [hadj0]
      simp only [Matrix.zero_mulVec, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, hx0, h0⟩
        exact (smul_eq_zero.mp h0.symm).resolve_right hx0
      · rintro rfl
        obtain ⟨u, _v, _⟩ := exists_pair_ne V₂
        refine ⟨fun w ↦ if w = u then 1 else 0, Function.ne_iff.mpr ⟨u, by simp⟩, by simp⟩
    have hmin0 : minAdjEigenvalue (⊥ : SimpleGraph V₂) = 0 := by
      rw [minAdjEigenvalue_def, hspec0, csInf_singleton]
    obtain ⟨u, v, huv⟩ := exists_pair_ne V₂
    let x : V₂ → ℝ := fun w ↦ if w = u then 1 else if w = v then -1 else 0
    refine ⟨x, Function.ne_iff.mpr ⟨u, by simp [x]⟩, ?_, ?_⟩
    · rw [hmin0, zero_smul]
      ext w; simp
    · have hsum_u : ∑ w : V₂, (if w = u then (1 : ℝ) else if w = v then -1 else 0) =
          1 + ∑ w ∈ Finset.univ.erase u, (if w = v then (-1 : ℝ) else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        simp only [↓reduceIte, add_right_inj]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        simp [Finset.ne_of_mem_erase hw]
      have hsum_v : ∑ w ∈ Finset.univ.erase u, (if w = v then (-1 : ℝ) else 0) = -1 := by
        rw [Finset.sum_ite_eq' (Finset.univ.erase u) v]
        simp [Finset.mem_erase, huv.symm]
      dsimp [x]
      linarith
  · have hκ1 : 1 ≤ κ := Nat.one_le_iff_ne_zero.mpr hκ
    have hlt : minAdjEigenvalue H < (κ : ℝ) :=
      (minAdjEigenvalue_lt_zero_of_isRegularOfDegree hH hκ1).trans_le (Nat.cast_nonneg κ)
    have hmin := minAdjEigenvalue_mem_adjSpectrum H
    rw [adjSpectrum_def] at hmin
    obtain ⟨x, hx0, hx⟩ := hmin
    refine ⟨x, hx0, hx, ?_⟩
    have hones : (H.adjMatrix ℝ) *ᵥ (1 : V₂ → ℝ) = (κ : ℝ) • (1 : V₂ → ℝ) := by
      ext v
      have hrow : ((H.adjMatrix ℝ) *ᵥ (fun _ : V₂ ↦ (1 : ℝ))) v = (H.degree v : ℝ) * 1 :=
        H.adjMatrix_mulVec_const_apply (v := v) (a := (1 : ℝ))
      change ((H.adjMatrix ℝ) *ᵥ (fun _ : V₂ ↦ (1 : ℝ))) v = (κ : ℝ) * 1
      rw [hrow, hH.degree_eq v]
    have hsym := (H.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm (x := 1) (y := x)
    rw [hones, hx] at hsym
    have hlhs : x ⬝ᵥ ((κ : ℝ) • (1 : V₂ → ℝ)) = (κ : ℝ) * ∑ i, x i := by
      simp [dotProduct, ← Finset.sum_mul, mul_comm]
    have hrhs : (1 : V₂ → ℝ) ⬝ᵥ (minAdjEigenvalue H • x) = minAdjEigenvalue H * ∑ i, x i := by
      simp [dotProduct, ← Finset.mul_sum]
    have hsym' : (κ : ℝ) * ∑ i, x i = minAdjEigenvalue H * ∑ i, x i := by
      rw [← hlhs, ← hrhs]
      exact hsym.symm
    have hmul : ((κ : ℝ) - minAdjEigenvalue H) * ∑ i, x i = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hlt.ne')

end RegularSpectrum

end AdjacencySpectrum

/-! ### 2. Main Eigenvalue Weights, Shifted Resolvent, and Rational Continuation `ψ_H` -/

section CoronaPsi

variable {V₂ : Type*} [Fintype V₂]

/-- The finite set `M` of main eigenvalues of `H` (classicalized so callers need no decidability
typeclasses). -/
noncomputable def mainEigenvalueFinset (H : SimpleGraph V₂) : Finset ℝ := by
  classical
  exact H.finite_mainEigenvalues.toFinset

theorem mem_mainEigenvalueFinset_iff (H : SimpleGraph V₂) [DecidableRel H.Adj] (θ : ℝ) :
    θ ∈ mainEigenvalueFinset H ↔ θ ∈ H.mainEigenvalues := by
  unfold mainEigenvalueFinset
  have hd : Classical.decRel H.Adj = ‹DecidableRel H.Adj› := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  have hset : @SimpleGraph.mainEigenvalues V₂ _ H (Classical.decRel H.Adj) = H.mainEigenvalues := by
    congr!
  rw [Set.Finite.mem_toFinset, hset]

theorem nonempty_mainEigenvalueFinset [Nonempty V₂] (H : SimpleGraph V₂) :
    (mainEigenvalueFinset H).Nonempty := by
  classical
  obtain ⟨θ, hθ⟩ := H.nonempty_mainEigenvalues
  exact ⟨θ, (mem_mainEigenvalueFinset_iff H θ).mpr hθ⟩

/-- The spectral projection weight `w_θ = ∑_{λ_k = θ} (∑_v e_k(v))² = ‖P_θ 1‖²` of the all-ones
vector onto the `θ`-eigenspace of `H.adjMatrix ℝ`. -/
noncomputable def mainEigenvalueWeight (H : SimpleGraph V₂) (θ : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ clEigenvalues H i = θ),
    (∑ v : V₂, (clEigenbasis H i).ofLp v) ^ 2

theorem mainEigenvalueWeight_nonneg (H : SimpleGraph V₂) (θ : ℝ) :
    0 ≤ mainEigenvalueWeight H θ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sum_clEigenbasis_congr [DecidableEq V₂] (H : SimpleGraph V₂) [DecidableRel H.Adj]
    (i : Fin (Fintype.card V₂)) :
    ∑ v : V₂, (clEigenbasis H i).ofLp v =
      ∑ v : V₂, (H.isHermitian_adjMatrix_real.eigenvectorBasis
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V₂)) i)).ofLp v := by
  have hd1 : Classical.decEq V₂ = ‹DecidableEq V₂› := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  have hd2 : Classical.decRel H.Adj = ‹DecidableRel H.Adj› :=
    funext₂ fun _ _ ↦ Subsingleton.elim _ _
  unfold clEigenbasis
  simp only [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
  congr!

/-- For every main eigenvalue `θ ∈ mainEigenvalueFinset H`, `0 < mainEigenvalueWeight H θ`. -/
theorem mainEigenvalueWeight_pos (H : SimpleGraph V₂) {θ : ℝ}
    (hθ : θ ∈ mainEigenvalueFinset H) :
    0 < mainEigenvalueWeight H θ := by
  classical
  rw [mem_mainEigenvalueFinset_iff, SimpleGraph.mem_mainEigenvalues_iff,
    SimpleGraph.isMainEigenvalue_iff_exists_eigenvectorBasis] at hθ
  obtain ⟨i, hi_val, hi_sum⟩ := hθ
  have hi_cl : clEigenvalues H i = θ := (clEigenvalues_eq H).symm ▸ hi_val
  have hi_sum_cl : ∑ v : V₂, (clEigenbasis H i).ofLp v ≠ 0 := by
    rw [sum_clEigenbasis_congr]; exact hi_sum
  refine lt_of_lt_of_le (sq_pos_of_ne_zero hi_sum_cl) ?_
  unfold mainEigenvalueWeight
  exact Finset.single_le_sum (f := fun j ↦ (∑ v : V₂, (clEigenbasis H j).ofLp v) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_cl⟩)

private lemma repr_allOnes_clEigenbasis (H : SimpleGraph V₂) (i : Fin (Fintype.card V₂)) :
    ((clEigenbasis H).repr (WithLp.toLp 2 (fun _ : V₂ ↦ (1 : ℝ)))).ofLp i =
      ∑ v : V₂, (clEigenbasis H i).ofLp v := by
  rw [(clEigenbasis H).repr_apply_apply, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

private lemma sum_clEigenbasis_eq_zero_of_not_mem (H : SimpleGraph V₂)
    (i : Fin (Fintype.card V₂)) (hi : clEigenvalues H i ∉ mainEigenvalueFinset H) :
    ∑ v : V₂, (clEigenbasis H i).ofLp v = 0 := by
  classical
  by_contra hne
  apply hi
  rw [mem_mainEigenvalueFinset_iff, SimpleGraph.mem_mainEigenvalues_iff,
    SimpleGraph.isMainEigenvalue_iff_exists_eigenvectorBasis]
  refine ⟨i, congrFun (clEigenvalues_eq H).symm i, ?_⟩
  rwa [← sum_clEigenbasis_congr H i]

/-- Parseval's identity for the main-eigenvalue weights: their sum over all main eigenvalues equals
`|V₂| = ‖1‖²`. -/
theorem sum_mainEigenvalueWeight (H : SimpleGraph V₂) :
    ∑ θ ∈ mainEigenvalueFinset H, mainEigenvalueWeight H θ = (Fintype.card V₂ : ℝ) := by
  classical
  let jE : EuclideanSpace ℝ V₂ := WithLp.toLp 2 (fun _ : V₂ ↦ (1 : ℝ))
  have hnorm : ∑ i : Fin (Fintype.card V₂), (∑ v : V₂, (clEigenbasis H i).ofLp v) ^ 2 =
      (Fintype.card V₂ : ℝ) := by
    have hparseval : ‖(clEigenbasis H).repr jE‖ ^ 2 = ‖jE‖ ^ 2 := by
      rw [LinearIsometryEquiv.norm_map]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hparseval
    simp only [Real.norm_eq_abs, sq_abs] at hparseval
    calc
      ∑ i : Fin (Fintype.card V₂), (∑ v : V₂, (clEigenbasis H i).ofLp v) ^ 2
        = ∑ i : Fin (Fintype.card V₂), ((clEigenbasis H).repr jE).ofLp i ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← repr_allOnes_clEigenbasis H i]
      _ = (Fintype.card V₂ : ℝ) := by simpa [jE] using hparseval
  rw [← hnorm]
  unfold mainEigenvalueWeight
  rw [← Finset.sum_biUnion (fun _ _ _ _ hrs ↦
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hrs (h1.symm.trans h2))]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  have hnot : clEigenvalues H i ∉ mainEigenvalueFinset H := fun hmem ↦
    hi (Finset.mem_biUnion.mpr ⟨clEigenvalues H i, hmem,
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩)
  rw [sum_clEigenbasis_eq_zero_of_not_mem H i hnot, zero_pow two_ne_zero]

/-- When `-2 - lam ∉ adjSpectrum H`, the shifted adjacency matrix `A_H + (2 + lam) • I` is a unit.
-/
theorem isUnit_shiftedAdj_of_not_mem_adjSpectrum [DecidableEq V₂] (H : SimpleGraph V₂)
    [DecidableRel H.Adj] {lam : ℝ} (h : -2 - lam ∉ adjSpectrum H) :
    IsUnit ((H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, add_comm (2 : ℝ) lam]
  exact mt (mem_adjSpectrum_iff_det_eq_zero H lam).mpr h

/-- The shifted resolvent vector `(A_H + (2 + lam) I)⁻¹ 1` (classicalized). -/
noncomputable def coronaResolventVec (H : SimpleGraph V₂) (lam : ℝ) : V₂ → ℝ := by
  classical
  exact (shiftedAdj H (2 + lam))⁻¹ *ᵥ (1 : V₂ → ℝ)

theorem coronaResolventVec_def [DecidableEq V₂] (H : SimpleGraph V₂) [DecidableRel H.Adj]
    (lam : ℝ) :
    coronaResolventVec H lam =
      ((H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ))⁻¹ *ᵥ (1 : V₂ → ℝ) := by
  unfold coronaResolventVec
  have hmat : shiftedAdj H (2 + lam) =
      H.adjMatrix ℝ + (2 + lam) • (1 : Matrix V₂ V₂ ℝ) := shiftedAdj_eq H (2 + lam)
  rw [hmat]
  have hd : Classical.decEq V₂ = ‹DecidableEq V₂› := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  congr!

theorem shiftedAdj_mulVec_coronaResolventVec [DecidableEq V₂] (H : SimpleGraph V₂)
    [DecidableRel H.Adj] {lam : ℝ} (h : -2 - lam ∉ adjSpectrum H) :
    ((H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)) *ᵥ coronaResolventVec H lam = 1 := by
  rw [coronaResolventVec_def, Matrix.mulVec_mulVec]
  have hunit : IsUnit ((H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)).det :=
    isUnit_iff_ne_zero.mpr (by
      rw [add_comm (2 : ℝ) lam]
      exact mt (mem_adjSpectrum_iff_det_eq_zero H lam).mpr h)
  rw [Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- The shifted resolvent quadratic form `⟨1, (A_H + (2 + lam) I)⁻¹ 1⟩`. -/
noncomputable def coronaResolventQuad (H : SimpleGraph V₂) (lam : ℝ) : ℝ :=
  (1 : V₂ → ℝ) ⬝ᵥ coronaResolventVec H lam

theorem coronaResolventQuad_def (H : SimpleGraph V₂) (lam : ℝ) :
    coronaResolventQuad H lam = (1 : V₂ → ℝ) ⬝ᵥ coronaResolventVec H lam :=
  rfl

private lemma repr_coronaResolventVec (H : SimpleGraph V₂) {lam : ℝ}
    (h : -2 - lam ∉ adjSpectrum H) (i : Fin (Fintype.card V₂)) :
    ((clEigenbasis H).repr (WithLp.toLp 2 (coronaResolventVec H lam))).ofLp i =
      (∑ v : V₂, (clEigenbasis H i).ofLp v) / (lam + 2 + clEigenvalues H i) := by
  classical
  have hmul : shiftedAdj H (2 + lam) *ᵥ coronaResolventVec H lam = (1 : V₂ → ℝ) := by
    have hmul' := shiftedAdj_mulVec_coronaResolventVec H h
    rwa [← shiftedAdj_eq] at hmul'
  have heig_ne : lam + 2 + clEigenvalues H i ≠ 0 := by
    intro h0
    apply h
    rw [adjSpectrum_eq_range_adjEigenvalues]
    exact ⟨i, by rw [← clEigenvalues_eq H]; linarith⟩
  let rE : EuclideanSpace ℝ V₂ := WithLp.toLp 2 (coronaResolventVec H lam)
  let jE : EuclideanSpace ℝ V₂ := WithLp.toLp 2 (fun _ : V₂ ↦ (1 : ℝ))
  have hsymm : @inner ℝ _ _ (clEigenbasis H i)
      ((shiftedAdj H (2 + lam)).toEuclideanLin rE) =
      @inner ℝ _ _ ((shiftedAdj H (2 + lam)).toEuclideanLin (clEigenbasis H i)) rE :=
    ((Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_shiftedAdj H (2 + lam))))
      (clEigenbasis H i) rE).symm
  have hrE : (shiftedAdj H (2 + lam)).toEuclideanLin rE = jE := by
    refine WithLp.ofLp_injective 2 ?_
    ext v
    have hv := congrFun hmul v
    simpa [Matrix.toLpLin_apply, rE, jE] using hv
  have hbE : (shiftedAdj H (2 + lam)).toEuclideanLin (clEigenbasis H i) =
      (lam + 2 + clEigenvalues H i) • clEigenbasis H i := by
    refine WithLp.ofLp_injective 2 ?_
    ext v
    have hv := congrFun (clAdjMatrix_mulVec_clEigenbasis H i) v
    simp only [Matrix.toLpLin_apply, shiftedAdj, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv ⊢
    linarith
  rw [hrE, hbE, inner_smul_left, RCLike.conj_to_real, ← (clEigenbasis H).repr_apply_apply,
    ← (clEigenbasis H).repr_apply_apply, repr_allOnes_clEigenbasis] at hsymm
  exact eq_div_of_mul_eq heig_ne (by linarith)

/-- Spectral partial-fraction decomposition of `coronaResolventQuad H lam`:
`⟨1, (A_H + (2 + lam) I)⁻¹ 1⟩ = ∑_{θ ∈ M} w_θ / (lam + 2 + θ)`. -/
theorem coronaResolventQuad_eq_sum (H : SimpleGraph V₂) {lam : ℝ}
    (h : -2 - lam ∉ adjSpectrum H) :
    coronaResolventQuad H lam =
      ∑ θ ∈ mainEigenvalueFinset H, mainEigenvalueWeight H θ / (lam + 2 + θ) := by
  classical
  let rE : EuclideanSpace ℝ V₂ := WithLp.toLp 2 (coronaResolventVec H lam)
  let jE : EuclideanSpace ℝ V₂ := WithLp.toLp 2 (fun _ : V₂ ↦ (1 : ℝ))
  have hdot : coronaResolventQuad H lam = @inner ℝ _ _ jE rE := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp [coronaResolventQuad, rE, jE, dotProduct]
  rw [hdot, ← (clEigenbasis H).repr.inner_map_map jE rE, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]
  have hsum : (star ((clEigenbasis H).repr jE).ofLp ⬝ᵥ ((clEigenbasis H).repr rE).ofLp) =
      ∑ i : Fin (Fintype.card V₂),
        (∑ v : V₂, (clEigenbasis H i).ofLp v) ^ 2 / (lam + 2 + clEigenvalues H i) := by
    simp only [dotProduct, star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [repr_allOnes_clEigenbasis H i, repr_coronaResolventVec H h i, mul_div_assoc', sq]
  rw [hsum]
  unfold mainEigenvalueWeight
  simp_rw [Finset.sum_div]
  have hbi : ∑ θ ∈ mainEigenvalueFinset H,
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ clEigenvalues H i = θ),
        (∑ v : V₂, (clEigenbasis H i).ofLp v) ^ 2 / (lam + 2 + θ) =
      ∑ θ ∈ mainEigenvalueFinset H,
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ clEigenvalues H i = θ),
        (∑ v : V₂, (clEigenbasis H i).ofLp v) ^ 2 / (lam + 2 + clEigenvalues H i) :=
    Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr rfl fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2]
  rw [hbi, ← Finset.sum_biUnion (fun _ _ _ _ hrs ↦
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hrs (h1.symm.trans h2))]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  have hnot : clEigenvalues H i ∉ mainEigenvalueFinset H := fun hmem ↦
    hi (Finset.mem_biUnion.mpr ⟨clEigenvalues H i, hmem,
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩)
  rw [sum_clEigenbasis_eq_zero_of_not_mem H i hnot, zero_pow two_ne_zero, zero_div]

/-- Squared Euclidean norm identity for the shifted resolvent vector:
`‖(A_H + (2 + lam) I)⁻¹ 1‖² = ∑_{θ ∈ M} w_θ / (lam + 2 + θ)²`. -/
theorem sum_sq_coronaResolventVec_eq_sum (H : SimpleGraph V₂) {lam : ℝ}
    (h : -2 - lam ∉ adjSpectrum H) :
    ∑ v : V₂, (coronaResolventVec H lam v) ^ 2 =
      ∑ θ ∈ mainEigenvalueFinset H, mainEigenvalueWeight H θ / (lam + 2 + θ) ^ 2 := by
  classical
  let rE : EuclideanSpace ℝ V₂ := WithLp.toLp 2 (coronaResolventVec H lam)
  have hparseval : ‖rE‖ ^ 2 = ‖(clEigenbasis H).repr rE‖ ^ 2 := by
    rw [LinearIsometryEquiv.norm_map]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hparseval
  simp only [Real.norm_eq_abs, sq_abs] at hparseval
  have hlhs : ∑ v : V₂, (coronaResolventVec H lam v) ^ 2 = ∑ x : V₂, (rE.ofLp x) ^ 2 := rfl
  rw [hlhs, hparseval]
  have hrepr : ∑ i : Fin (Fintype.card V₂), ((clEigenbasis H).repr rE).ofLp i ^ 2 =
      ∑ i : Fin (Fintype.card V₂),
        (∑ v : V₂, (clEigenbasis H i).ofLp v) ^ 2 / (lam + 2 + clEigenvalues H i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [repr_coronaResolventVec H h i, div_pow]
  rw [hrepr]
  unfold mainEigenvalueWeight
  simp_rw [Finset.sum_div]
  have hbi : ∑ θ ∈ mainEigenvalueFinset H,
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ clEigenvalues H i = θ),
        (∑ v : V₂, (clEigenbasis H i).ofLp v) ^ 2 / (lam + 2 + θ) ^ 2 =
      ∑ θ ∈ mainEigenvalueFinset H,
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ clEigenvalues H i = θ),
        (∑ v : V₂, (clEigenbasis H i).ofLp v) ^ 2 / (lam + 2 + clEigenvalues H i) ^ 2 :=
    Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr rfl fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2]
  rw [hbi, ← Finset.sum_biUnion (fun _ _ _ _ hrs ↦
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hrs (h1.symm.trans h2))]
  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
  have hnot : clEigenvalues H i ∉ mainEigenvalueFinset H := fun hmem ↦
    hi (Finset.mem_biUnion.mpr ⟨clEigenvalues H i, hmem,
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩)
  rw [sum_clEigenbasis_eq_zero_of_not_mem H i hnot, zero_pow two_ne_zero, zero_div]

/-- Cleared-denominator product `P_H(lam) = ∏_{θ ∈ M} (lam + 2 + θ)` over the main eigenvalues of
`H`. -/
noncomputable def coronaPsiNumerPoly (H : SimpleGraph V₂) (lam : ℝ) : ℝ :=
  ∏ θ ∈ mainEigenvalueFinset H, (lam + 2 + θ)

theorem coronaPsiNumerPoly_def (H : SimpleGraph V₂) (lam : ℝ) :
    coronaPsiNumerPoly H lam = ∏ θ ∈ mainEigenvalueFinset H, (lam + 2 + θ) :=
  rfl

/-- Cleared-denominator polynomial
`Q_H(lam) = P_H(lam) + lam * ∑_{θ ∈ M} w_θ * ∏_{η ∈ M \ {θ}} (lam + 2 + η)` for the rational
continuation of `ψ_H(lam)`. -/
noncomputable def coronaPsiDenomPoly (H : SimpleGraph V₂) (lam : ℝ) : ℝ :=
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  coronaPsiNumerPoly H lam +
    lam * ∑ θ ∈ mainEigenvalueFinset H,
      mainEigenvalueWeight H θ * ∏ η ∈ (mainEigenvalueFinset H).erase θ, (lam + 2 + η)

theorem coronaPsiDenomPoly_def (H : SimpleGraph V₂) (lam : ℝ) :
    let _ : DecidableEq ℝ := Classical.decEq ℝ
    coronaPsiDenomPoly H lam = coronaPsiNumerPoly H lam +
      lam * ∑ θ ∈ mainEigenvalueFinset H,
        mainEigenvalueWeight H θ * ∏ η ∈ (mainEigenvalueFinset H).erase θ, (lam + 2 + η) :=
  rfl

theorem continuous_coronaPsiNumerPoly (H : SimpleGraph V₂) :
    Continuous (coronaPsiNumerPoly H) := by
  have heq : coronaPsiNumerPoly H = fun lam ↦ ∏ θ ∈ mainEigenvalueFinset H, (lam + 2 + θ) := rfl
  rw [heq]
  fun_prop

theorem continuous_coronaPsiDenomPoly (H : SimpleGraph V₂) :
    Continuous (coronaPsiDenomPoly H) := by
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  have heq : coronaPsiDenomPoly H = fun lam ↦
      (∏ θ ∈ mainEigenvalueFinset H, (lam + 2 + θ)) +
        lam * ∑ θ ∈ mainEigenvalueFinset H,
          mainEigenvalueWeight H θ * ∏ η ∈ (mainEigenvalueFinset H).erase θ, (lam + 2 + η) := rfl
  rw [heq]
  fun_prop

/-- The corona spectral rational function `ψ_H(lam) = (lam * P_H(lam)) / Q_H(lam)`, analytically
continued across removable singularities at non-main eigenvalues of `H`. -/
noncomputable def coronaPsi (H : SimpleGraph V₂) (lam : ℝ) : ℝ :=
  (lam * coronaPsiNumerPoly H lam) / coronaPsiDenomPoly H lam

theorem coronaPsi_def (H : SimpleGraph V₂) (lam : ℝ) :
    coronaPsi H lam = (lam * coronaPsiNumerPoly H lam) / coronaPsiDenomPoly H lam :=
  rfl

theorem coronaPsiNumerPoly_ne_zero_of_not_mem_main (H : SimpleGraph V₂) {lam : ℝ}
    (h : -2 - lam ∉ mainEigenvalueFinset H) :
    coronaPsiNumerPoly H lam ≠ 0 := by
  rw [coronaPsiNumerPoly, Finset.prod_ne_zero_iff]
  intro θ hθ h0
  exact h (by convert hθ using 1; linarith)

theorem coronaPsiNumerPoly_ne_zero_of_not_mem_adjSpectrum (H : SimpleGraph V₂) {lam : ℝ}
    (h : -2 - lam ∉ adjSpectrum H) :
    coronaPsiNumerPoly H lam ≠ 0 := by
  classical
  refine coronaPsiNumerPoly_ne_zero_of_not_mem_main H fun hmem ↦ h ?_
  exact mainEigenvalues_subset_adjSpectrum H ((mem_mainEigenvalueFinset_iff H _).mp hmem)

/-- Partial-fraction clearing identity `Q_H(lam) = P_H(lam) * (1 + lam * ∑_{θ ∈ M} w_θ/(lam+2+θ))`
away from the main-eigenvalue poles. -/
theorem coronaPsiDenomPoly_eq_mul_sum (H : SimpleGraph V₂) {lam : ℝ}
    (h : -2 - lam ∉ mainEigenvalueFinset H) :
    coronaPsiDenomPoly H lam =
      coronaPsiNumerPoly H lam *
        (1 + lam * ∑ θ ∈ mainEigenvalueFinset H, mainEigenvalueWeight H θ / (lam + 2 + θ)) := by
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  unfold coronaPsiDenomPoly coronaPsiNumerPoly
  dsimp only
  rw [mul_add, mul_one, mul_left_comm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine congrArg (∏ θ ∈ mainEigenvalueFinset H, (lam + 2 + θ) + ·) (Finset.sum_congr rfl ?_)
  intro θ hθ
  have hne : lam + 2 + θ ≠ 0 := fun h0 ↦ h (by convert hθ using 1; linarith)
  have hprod : ∏ x ∈ mainEigenvalueFinset H, (lam + 2 + x) =
      (lam + 2 + θ) * ∏ η ∈ (mainEigenvalueFinset H).erase θ, (lam + 2 + η) :=
    (Finset.mul_prod_erase (mainEigenvalueFinset H) (fun η ↦ lam + 2 + η) hθ).symm
  field_simp [hne]
  rw [hprod]
  ring

/-- Whenever `-2 - lam ∉ adjSpectrum H`,
`Q_H(lam) = P_H(lam) * (1 + lam * coronaResolventQuad H lam)`. -/
theorem coronaPsiDenomPoly_eq_mul_one_add_resolvent (H : SimpleGraph V₂) {lam : ℝ}
    (h : -2 - lam ∉ adjSpectrum H) :
    coronaPsiDenomPoly H lam =
      coronaPsiNumerPoly H lam * (1 + lam * coronaResolventQuad H lam) := by
  classical
  have hmain : -2 - lam ∉ mainEigenvalueFinset H := fun hm ↦
    h (mainEigenvalues_subset_adjSpectrum H ((mem_mainEigenvalueFinset_iff H _).mp hm))
  rw [coronaPsiDenomPoly_eq_mul_sum H hmain, coronaResolventQuad_eq_sum H h]

/-- Away from `adjSpectrum H`, `Q_H(lam) = 0 ↔ 1 + lam * coronaResolventQuad H lam = 0`. -/
theorem coronaPsiDenomPoly_eq_zero_iff_resolvent (H : SimpleGraph V₂) {lam : ℝ}
    (h : -2 - lam ∉ adjSpectrum H) :
    coronaPsiDenomPoly H lam = 0 ↔ 1 + lam * coronaResolventQuad H lam = 0 := by
  rw [coronaPsiDenomPoly_eq_mul_one_add_resolvent H h, mul_eq_zero]
  exact ⟨fun h0 ↦ h0.resolve_left (coronaPsiNumerPoly_ne_zero_of_not_mem_adjSpectrum H h),
    Or.inr⟩

/-- **Resolvent representation of `ψ_H`**: whenever `-2 - lam ∉ adjSpectrum H`, `coronaPsi H lam`
agrees identically with `lam / (1 + lam * ⟨1, (A_H + (2 + lam) I)⁻¹ 1⟩)`. -/
theorem coronaPsi_eq_resolvent_div [DecidableEq V₂] (H : SimpleGraph V₂) [DecidableRel H.Adj]
    {lam : ℝ} (h : -2 - lam ∉ adjSpectrum H) :
    coronaPsi H lam =
      lam / (1 + lam * ((1 : V₂ → ℝ) ⬝ᵥ
        (((H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ))⁻¹ *ᵥ 1))) := by
  rw [coronaPsi_def, coronaPsiDenomPoly_eq_mul_one_add_resolvent H h, coronaResolventQuad_def,
    coronaResolventVec_def, mul_comm lam (coronaPsiNumerPoly H lam),
    mul_div_mul_left _ _ (coronaPsiNumerPoly_ne_zero_of_not_mem_adjSpectrum H h)]

end CoronaPsi

end Papers.arxiv_2603_14962
