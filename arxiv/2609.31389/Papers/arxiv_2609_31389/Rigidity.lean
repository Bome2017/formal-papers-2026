module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zilin Jiang, Jeck Lim, Skand Parvatikar,
   "Unbalancing unit vectors", arXiv:2609.31389, https://arxiv.org/abs/2609.31389. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31389.CubeSection
public import Papers.arxiv_2609_31389.SpectralSwitching

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Trace

/-!
# Rigidity of Extreme Symmetric Hollow Matrices

This module formalizes the all-ones matrix `J_n` and Lemma 10 of
Zilin Jiang, Jeck Lim, and Skand Parvatikar, *Unbalancing unit vectors* (`arXiv:2609.31389`),
together with a concrete `Fin 3` sanity witness.

## Main declarations

* `Papers.arxiv_2609_31389.allOnesMatrix`: the all-ones square real matrix `J_ι`.
* `odd_and_eq_sub_allOnesMatrix_div_of_isIrreducible`: Lemma 10, proving that any symmetric
  irreducible hollow matrix `M` of order `n`
  with nonpositive entries, unique negative eigenvalue `-1`, and `ε^T M ε ≤ 1` on `{±1}^n` has
  odd order `n ≥ 3` and satisfies `M = (n - 1)⁻¹ • (I_n - J_n)`.
* `Papers.arxiv_2609_31389.rigidity_fin3_witness`: verification of all hypotheses of Lemma 10 for
  `M₃ = 2⁻¹ • (I_3 - J_3)`.

## Source correspondence

* `vaaler.tex`, `\label{lem:rigidity}` (lines 294--359):
  `allOnesMatrix`, `odd_and_eq_sub_allOnesMatrix_div_of_isIrreducible`,
  `odd_and_eq_sub_allOnesMatrix_div_of_neg_isIrreducible`.
-/

public section

open Filter Matrix MeasureTheory Set Submodule WithLp
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2609_31389

/-! ### All-ones matrix `J_n` -/

/-- The all-ones square real matrix `J_ι` with `(J_ι)_{i,j} = 1`. -/
def allOnesMatrix (ι : Type*) : Matrix ι ι ℝ :=
  Matrix.of fun _ _ ↦ 1

theorem allOnesMatrix_def (ι : Type*) :
    allOnesMatrix ι = Matrix.of fun _ _ ↦ 1 := by rfl

@[simp, grind =]
theorem allOnesMatrix_apply (ι : Type*) (i j : ι) :
    allOnesMatrix ι i j = 1 := by rfl

theorem isSymm_allOnesMatrix (ι : Type*) :
    (allOnesMatrix ι).IsSymm := by
  ext i j
  rfl

theorem allOnesMatrix_mulVec {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    allOnesMatrix ι *ᵥ v = fun _ ↦ ∑ j : ι, v j := by
  ext i
  simp [Matrix.mulVec, dotProduct]

theorem dotProduct_allOnesMatrix_mulVec {ι : Type*} [Fintype ι] (v w : ι → ℝ) :
    v ⬝ᵥ (allOnesMatrix ι *ᵥ w) = (∑ i : ι, v i) * (∑ j : ι, w j) := by
  simp [allOnesMatrix_mulVec, dotProduct, Finset.sum_mul]

theorem allOnesMatrix_mul_allOnesMatrix (ι : Type*) [Fintype ι] :
    allOnesMatrix ι * allOnesMatrix ι = (Fintype.card ι : ℝ) • allOnesMatrix ι := by
  ext i j
  simp [Matrix.mul_apply, Finset.sum_const, nsmul_eq_mul]

@[simp]
theorem trace_allOnesMatrix (ι : Type*) [Fintype ι] :
    (allOnesMatrix ι).trace = (Fintype.card ι : ℝ) := by
  simp [Matrix.trace]

/-! ### Private spectral and projection helpers for Lemma 10 -/

private theorem inner_euclideanSpace_eq_dotProduct' {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℝ ι) : ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private theorem norm_sq_eq_dotProduct' {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [dotProduct, sq]

private theorem isSymm_vecMulVec_self {ι : Type*} (u : ι → ℝ) :
    (Matrix.vecMulVec u u).IsSymm := by
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

private theorem vecMulVec_self_mulVec {ι : Type*} [Fintype ι] (u w : ι → ℝ) :
    Matrix.vecMulVec u u *ᵥ w = (u ⬝ᵥ w) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem trace_vecMulVec_self {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    (Matrix.vecMulVec u u).trace = u ⬝ᵥ u := by
  simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct]

private theorem trace_mul_vecMulVec_self {ι : Type*} [Fintype ι]
    (B : Matrix ι ι ℝ) (u : ι → ℝ) :
    (B * Matrix.vecMulVec u u).trace = u ⬝ᵥ (B *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm (B i j), mul_comm (u j), mul_assoc, mul_comm (u j)]

private theorem dotProduct_mulVec_comm_of_isSymm' {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x y : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  conv_lhs => rw [Matrix.dotProduct_mulVec, ← hA.eq, Matrix.vecMul_transpose, dotProduct_comm]

/-- If `A = -M` is symmetric with `1`-eigenspace spanned by `u` and every negative eigenvalue of `M`
is `-1`, then `M` is positive semidefinite on `uᗮ` and `Q = M + u uᵀ` is positive semidefinite. -/
private theorem posSemidef_add_vecMulVec_of_neg_perron
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hMsym : M.IsSymm)
    (hneg : ∀ μ : ℝ, μ < 0 → Module.End.HasEigenvalue (Matrix.toEuclideanLin M) μ → μ = -1)
    {u : ι → ℝ} (hu_unit : u ⬝ᵥ u = 1) (hMu : M *ᵥ u = -u)
    (hmult1 : (Finset.univ.filter fun i ↦
      (Matrix.isHermitian_iff_isSymm.mpr hMsym.neg).eigenvalues i = 1).card = 1) :
    (M + Matrix.vecMulVec u u).PosSemidef := by
  set A : Matrix ι ι ℝ := -M
  have hAsym : A.IsSymm := hMsym.neg
  let hAH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hAsym
  let U : Matrix ι ι ℝ := hAH.eigenvectorUnitary
  let ev : ι → ℝ := hAH.eigenvalues
  have hAu : A *ᵥ u = (1 : ℝ) • u := by
    simp [A, Matrix.neg_mulVec, hMu]
  let uVec : EuclideanSpace ℝ ι := toLp 2 u
  have huVec_ne : uVec ≠ 0 := by
    intro h0
    have h1 : u ⬝ᵥ u = 0 := by simp [show u = 0 from congrArg WithLp.ofLp h0]
    linarith
  have huVec_eig : uVec ∈ Module.End.eigenspace (Matrix.toEuclideanLin A) 1 := by
    rw [Module.End.mem_eigenspace_iff]
    ext i
    simpa [uVec, Matrix.toLpLin_apply] using congrFun hAu i
  have heig_span : Module.End.eigenspace (Matrix.toEuclideanLin A) 1 = ℝ ∙ uVec := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · exact (Submodule.span_singleton_le_iff_mem uVec _).mpr huVec_eig
    · rw [finrank_span_singleton huVec_ne, finrank_eigenspace_toEuclideanLin_eq_card_filter hAsym 1]
      exact hmult1.symm
  have horth_nonneg : ∀ z : ι → ℝ, u ⬝ᵥ z = 0 → 0 ≤ z ⬝ᵥ (M *ᵥ z) := by
    intro z hz
    let y : ι → ℝ := star U *ᵥ z
    have hUz : U *ᵥ y = z := by
      have hUU : U * star U = 1 := Unitary.coe_mul_star_self hAH.eigenvectorUnitary
      rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
    have hspec : A = U * Matrix.diagonal ev * star U := by
      simpa [U, ev, Unitary.conjStarAlgAut_apply] using hAH.spectral_theorem
    have hquadA : z ⬝ᵥ (A *ᵥ z) = ∑ k : ι, ev k * y k ^ 2 := by
      have hAz : A *ᵥ z = U *ᵥ (Matrix.diagonal ev *ᵥ y) := by
        rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hAz, ← hUz]
      have hUU' : Uᵀ * U = 1 := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
        exact Unitary.coe_star_mul_self hAH.eigenvectorUnitary
      have hUtUy : Uᵀ *ᵥ (U *ᵥ y) = y := by
        calc
          Uᵀ *ᵥ (U *ᵥ y) = (Uᵀ * U) *ᵥ y := Matrix.mulVec_mulVec y Uᵀ U
          _ = y := by rw [hUU', Matrix.one_mulVec]
      have hsymU : (U *ᵥ y) ⬝ᵥ (U *ᵥ (Matrix.diagonal ev *ᵥ y)) =
          y ⬝ᵥ (Matrix.diagonal ev *ᵥ y) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUtUy]
      rw [hsymU]
      simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
    have hsum_le : ∑ k : ι, ev k * y k ^ 2 ≤ 0 := by
      refine Finset.sum_nonpos fun k _ ↦ ?_
      by_cases hevk : ev k = 1
      · have hcol_U : U.col k = ⇑(hAH.eigenvectorBasis k) := hAH.eigenvectorUnitary_col_eq k
        have hcol_eig : toLp 2 (U.col k) ∈ Module.End.eigenspace (Matrix.toEuclideanLin A) 1 := by
          rw [Module.End.mem_eigenspace_iff, ← hevk, hcol_U]
          have hcol := hAH.mulVec_eigenvectorBasis k
          ext i
          simpa [ev, Matrix.toLpLin_apply] using congrFun hcol i
        rw [heig_span, Submodule.mem_span_singleton] at hcol_eig
        rcases hcol_eig with ⟨c, hc⟩
        have hyk : y k = 0 := by
          have hcol_eq : U.col k = c • u := congrArg WithLp.ofLp hc.symm
          have hyk_def : y k = U.col k ⬝ᵥ z := by
            simp [y, Matrix.mulVec, dotProduct, Matrix.star_apply, star_trivial, Matrix.col_apply]
          rw [hyk_def, hcol_eq, smul_dotProduct, smul_eq_mul, hz, mul_zero]
        simp [hyk]
      · have hevk_le : ev k ≤ 0 := by
          by_contra! hpos
          have heigM : Module.End.HasEigenvalue (Matrix.toEuclideanLin M) (-ev k) := by
            have heigA : Module.End.HasEigenvalue (Matrix.toEuclideanLin A) (ev k) :=
              (hasEigenvalue_toEuclideanLin_iff_exists_eigenvalues hAsym).mpr ⟨k, rfl⟩
            obtain ⟨w, hw0, hAw⟩ := hasEigenvalue_toEuclideanLin_iff.mp heigA
            refine hasEigenvalue_toEuclideanLin_iff.mpr ⟨w, hw0, ?_⟩
            have hMw : M *ᵥ w = -(ev k • w) := by
              have : -(M *ᵥ w) = ev k • w := by simpa [A, Matrix.neg_mulVec] using hAw
              exact neg_eq_iff_eq_neg.mp this
            simpa [neg_smul] using hMw
          have hneg1 := hneg (-ev k) (neg_lt_zero.mpr hpos) heigM
          exact hevk (by linarith)
        exact mul_nonpos_of_nonpos_of_nonneg hevk_le (sq_nonneg _)
    have hMz : z ⬝ᵥ (M *ᵥ z) = -(z ⬝ᵥ (A *ᵥ z)) := by
      simp [A, Matrix.neg_mulVec, dotProduct_neg]
    linarith
  set Q : Matrix ι ι ℝ := M + Matrix.vecMulVec u u
  have hQsym : Q.IsSymm := hMsym.add (isSymm_vecMulVec_self u)
  have hQu : Q *ᵥ u = 0 := by
    rw [Matrix.add_mulVec, vecMulVec_self_mulVec, hu_unit, one_smul, hMu, neg_add_cancel]
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hQsym) fun w ↦ ?_
  rw [star_trivial]
  let c : ℝ := u ⬝ᵥ w
  let z : ι → ℝ := w - c • u
  have hzu : u ⬝ᵥ z = 0 := by
    simp only [z, c, dotProduct_sub, dotProduct_smul, smul_eq_mul, hu_unit, mul_one, sub_self]
  have hw_eq : w = z + c • u := by simp [z]
  have hQw : z ⬝ᵥ (Q *ᵥ u) = 0 := by rw [hQu, dotProduct_zero]
  have huQz : u ⬝ᵥ (Q *ᵥ z) = 0 := by
    rw [dotProduct_mulVec_comm_of_isSymm' hQsym, hQw]
  have huQu : u ⬝ᵥ (Q *ᵥ u) = 0 := by rw [hQu, dotProduct_zero]
  have hquad : w ⬝ᵥ (Q *ᵥ w) = z ⬝ᵥ (Q *ᵥ z) := by
    conv_lhs => rw [hw_eq]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hQw, huQz, huQu]
    ring
  have hQz_eq : z ⬝ᵥ (Q *ᵥ z) = z ⬝ᵥ (M *ᵥ z) := by
    simp only [Q, Matrix.add_mulVec, vecMulVec_self_mulVec, hzu, zero_smul, add_zero]
  rw [hquad, hQz_eq]
  exact horth_nonneg z hzu

/-- Orthogonal projection matrix onto `(ℝ ∙ uVec)ᗮ` when `‖uVec‖ = 1` is `1 - u uᵀ`. -/
private theorem projMatrix_orthogonal_span_singleton_of_norm_eq_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {uVec : EuclideanSpace ℝ ι} (hu : ‖uVec‖ = 1) :
    projMatrix (ℝ ∙ uVec)ᗮ = 1 - Matrix.vecMulVec uVec.ofLp uVec.ofLp := by
  have horth : (ℝ ∙ uVec) ⟂ (ℝ ∙ uVec)ᗮ := Submodule.isOrtho_orthogonal_right (ℝ ∙ uVec)
  have hsup : (ℝ ∙ uVec) ⊔ (ℝ ∙ uVec)ᗮ = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection
  have hsum : projMatrix (ℝ ∙ uVec) + projMatrix (ℝ ∙ uVec)ᗮ = 1 := by
    rw [← projMatrix_sup_of_isOrtho horth, hsup, projMatrix_top]
  rw [projMatrix_span_singleton_of_norm_eq_one hu] at hsum
  exact eq_sub_of_add_eq' hsum

/-! ### Main rigidity theorem (`\label{lem:rigidity}`, Lemma 10) -/

/-- **Lemma 10**: Every symmetric hollow matrix `M` of order `n` with
nonpositive entries such that `|M|` is irreducible, `-1` is the unique negative eigenvalue of `M`,
and `ε^T M ε ≤ 1` for all `ε ∈ {±1}^n` has odd order `n ≥ 3` and satisfies
`M = (n - 1)⁻¹ • (I_n - J_n)`. -/
theorem odd_and_eq_sub_allOnesMatrix_div_of_isIrreducible
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {M : Matrix ι ι ℝ}
    (hMsym : M.IsSymm) (hMhol : ∀ i, M i i = 0) (hMnonpos : ∀ i j, M i j ≤ 0)
    (hMirr : (absMatrix M).IsIrreducible)
    (hneg : ∀ μ : ℝ, μ < 0 → Module.End.HasEigenvalue (Matrix.toEuclideanLin M) μ → μ = -1)
    (hmax : ∀ ε ∈ signCube ι, ε.ofLp ⬝ᵥ (M *ᵥ ε.ofLp) ≤ 1) :
    Odd (Fintype.card ι) ∧ 3 ≤ Fintype.card ι ∧
      M = ((Fintype.card ι - 1 : ℝ)⁻¹) • ((1 : Matrix ι ι ℝ) - allOnesMatrix ι) := by
  classical
  set A : Matrix ι ι ℝ := -M
  have hAsym : A.IsSymm := hMsym.neg
  have hAirr : A.IsIrreducible := by
    dsimp only [A]
    rwa [← absMatrix_eq_neg_of_nonpos hMnonpos]
  obtain ⟨r, hr_pos, hmult_r, _, u, ⟨hu_pos, hu_unit, hAu⟩, hu_uniq⟩ :=
    exists_pos_unit_perron_of_isSymm_isIrreducible hAsym hAirr
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hu_ne : u ≠ 0 := fun h ↦ (hu_pos i₀).ne' (congrFun h i₀)
  have hr_eq_one : r = 1 := by
    have heigM : Module.End.HasEigenvalue (Matrix.toEuclideanLin M) (-r) := by
      refine hasEigenvalue_toEuclideanLin_iff.mpr ⟨u, hu_ne, ?_⟩
      have : -(M *ᵥ u) = r • u := by simpa [A, Matrix.neg_mulVec] using hAu
      have h1 : M *ᵥ u = -(r • u) := neg_eq_iff_eq_neg.mp this
      simpa [neg_smul] using h1
    have hneg_r := hneg (-r) (neg_lt_zero.mpr hr_pos) heigM
    linarith
  rw [hr_eq_one, one_smul] at hAu
  rw [hr_eq_one] at hmult_r
  have hMu : M *ᵥ u = -u := by
    have : -(M *ᵥ u) = u := by simpa [A, Matrix.neg_mulVec] using hAu
    exact neg_eq_iff_eq_neg.mp this
  set Q : Matrix ι ι ℝ := M + Matrix.vecMulVec u u
  let K : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range (Matrix.toEuclideanLin Q)
  have hQsym : Q.IsSymm := hMsym.add (isSymm_vecMulVec_self u)
  have hQu : Q *ᵥ u = 0 := by
    rw [Matrix.add_mulVec, vecMulVec_self_mulVec, hu_unit, one_smul, hMu, neg_add_cancel]
  have hQ_psd : Q.PosSemidef :=
    posSemidef_add_vecMulVec_of_neg_perron hMsym hneg hu_unit hMu hmult_r
  have hQ_trace : Q.trace = 1 := by
    have hMtr : M.trace = 0 := by simp [Matrix.trace, hMhol]
    rw [Matrix.trace_add, hMtr, trace_vecMulVec_self, hu_unit, zero_add]
  let uVec : EuclideanSpace ℝ ι := toLp 2 u
  have huVec_norm : ‖uVec‖ = 1 := by
    have hsq : ‖uVec‖ ^ 2 = 1 := by simpa [uVec, norm_sq_eq_dotProduct'] using hu_unit
    nlinarith [norm_nonneg uVec]
  have hK_le_orth : K ≤ (ℝ ∙ uVec)ᗮ := by
    rintro x ⟨y, rfl⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_euclideanSpace_eq_dotProduct']
    change u ⬝ᵥ (Q *ᵥ y.ofLp) = 0
    rw [dotProduct_mulVec_comm_of_isSymm' hQsym, hQu, dotProduct_zero]
  have hK_ortho : K ⟂ (ℝ ∙ uVec) := Submodule.isOrtho_iff_le.mpr hK_le_orth
  have hQ_le_trace : ∀ x ∈ unitCube ι ∩ (K : Set (EuclideanSpace ℝ ι)),
      x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) ≤ Q.trace := by
    intro x hx
    have hux : u ⬝ᵥ x.ofLp = 0 := by
      have hx_orth : x ∈ (ℝ ∙ uVec)ᗮ := hK_le_orth hx.2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
        inner_euclideanSpace_eq_dotProduct'] at hx_orth
      exact hx_orth
    have hQx_eq : x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) = x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
      simp only [Q, Matrix.add_mulVec, vecMulVec_self_mulVec, hux, zero_smul, add_zero]
    rw [hQx_eq, hQ_trace]
    exact dotProduct_mulVec_le_of_forall_mem_signCube hMhol hmax hx.1
  obtain ⟨μ, hμ_prob, hμ_supp, hmom, hae_Q⟩ :=
    exists_probMeasure_tritCube_inter_of_posSemidef_le_trace hQ_psd hQ_le_trace
  change μ.support ⊆ tritCube ι ∩ (K : Set (EuclideanSpace ℝ ι)) at hμ_supp
  change secondMomentMatrix μ = projMatrix K at hmom
  change ∀ᵐ v ∂μ, v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp) = Q.trace at hae_Q
  have hsupp_cube : μ.support ⊆ unitCube ι := fun _ hv ↦ tritCube_subset_unitCube ι (hμ_supp hv).1
  have hsupp_Q : ∀ v ∈ μ.support, v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp) = 1 := by
    rw [hQ_trace] at hae_Q
    exact forall_mem_support_eq_of_ae_eq (by simp only [dotProduct, Matrix.mulVec]; fun_prop) hae_Q
  have hsupp_M : ∀ v ∈ μ.support, v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = 1 := by
    intro v hv
    have huv : u ⬝ᵥ v.ofLp = 0 := by
      have hv_orth : v ∈ (ℝ ∙ uVec)ᗮ := hK_le_orth (hμ_supp hv).2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
        inner_euclideanSpace_eq_dotProduct'] at hv_orth
      exact hv_orth
    have hQv : v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp) = v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
      simp only [Q, Matrix.add_mulVec, vecMulVec_self_mulVec, huv, zero_smul, add_zero]
    linarith [hsupp_Q v hv]
  have hsupp_max : ∀ v ∈ μ.support,
      IsMaxOn (fun x : EuclideanSpace ℝ ι ↦ x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)) (unitCube ι) v := by
    intro v hv x hx
    change x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) ≤ v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)
    rw [hsupp_M v hv]
    exact dotProduct_mulVec_le_of_forall_mem_signCube hMhol hmax hx
  have hsupp_entry : ∀ v ∈ μ.support,
      (∀ i : ι, (∑ j ∈ Finset.univ.filter (fun j ↦ v.ofLp j = 0), |M i j|) ≤
        v.ofLp i * (M *ᵥ v.ofLp) i) ∧
      (∀ j : ι, v.ofLp j = 0 → (M *ᵥ v.ofLp) j = 0) := fun v hv ↦
    sum_abs_le_mul_mulVec_and_eq_zero_of_isMaxOn_unitCube hMsym hMhol (hμ_supp hv).1
      (hsupp_max v hv)
  let s : ι → ℝ := fun j ↦ ∑ i : ι, |M i j|
  have hs_sum_le : ∀ v ∈ μ.support,
      (∑ j ∈ Finset.univ.filter (fun j ↦ v.ofLp j = 0), s j) ≤ 1 := by
    intro v hv
    calc
      ∑ j ∈ Finset.univ.filter (fun j ↦ v.ofLp j = 0), s j
        = ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ v.ofLp j = 0), |M i j| :=
            Finset.sum_comm
      _ ≤ ∑ i : ι, v.ofLp i * (M *ᵥ v.ofLp) i :=
            Finset.sum_le_sum fun i _ ↦ (hsupp_entry v hv).1 i
      _ = v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := rfl
      _ = 1 := hsupp_M v hv
  have hproj_diag_le : ∀ j : ι, projMatrix K j j + u j ^ 2 ≤ 1 := by
    intro j
    have h1 := projMatrix_diag_add_le_one hK_ortho j
    rw [projMatrix_span_singleton_of_norm_eq_one huVec_norm] at h1
    simpa [uVec, Matrix.vecMulVec_apply, sq] using h1
  have hs_le_one : ∀ j : ι, s j ≤ 1 := by
    intro j
    have hmeas_pos : 0 < (μ {v : EuclideanSpace ℝ ι | v.ofLp j = 0}).toReal := by
      rw [toReal_measure_ofLp_eq_zero (fun _ hv ↦ (hμ_supp hv).1) j, hmom]
      have hu2 : 0 < u j ^ 2 := sq_pos_of_pos (hu_pos j)
      linarith [hproj_diag_le j]
    have hmeas_ne : μ {v : EuclideanSpace ℝ ι | v.ofLp j = 0} ≠ 0 := fun h0 ↦ by
      simp [h0] at hmeas_pos
    have hex_supp : ∃ v ∈ μ.support, v.ofLp j = 0 := by
      by_contra! hne
      have hsub : {v : EuclideanSpace ℝ ι | v.ofLp j = 0} ⊆ (μ.support)ᶜ := fun v hv hv_supp ↦
        hne v hv_supp hv
      exact hmeas_ne (measure_mono_null hsub μ.measure_compl_support)
    obtain ⟨v, hv_supp, hvj⟩ := hex_supp
    have hmem_f : j ∈ Finset.univ.filter (fun k : ι ↦ v.ofLp k = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj⟩
    have hsingle : s j ≤ ∑ k ∈ Finset.univ.filter (fun k ↦ v.ofLp k = 0), s k :=
      Finset.single_le_sum (f := s) (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hmem_f
    exact hsingle.trans (hs_sum_le v hv_supp)
  have hs_eq_one : ∀ j : ι, s j = 1 := by
    have hsum_us : ∑ j : ι, u j * s j = ∑ j : ι, u j := by
      calc
        ∑ j : ι, u j * s j
          = ∑ j : ι, ∑ i : ι, |M i j| * u j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [s, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ = ∑ i : ι, ∑ j : ι, |M i j| * u j := Finset.sum_comm
        _ = ∑ i : ι, (A *ᵥ u) i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [Matrix.mulVec, dotProduct, A, abs_of_nonpos (hMnonpos i _)]
        _ = ∑ i : ι, u i := by rw [hAu]
    have hdiff0 : ∑ j : ι, u j * (1 - s j) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum_us, sub_self]
    intro j
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hu_pos k).le (sub_nonneg.mpr (hs_le_one k))).mp hdiff0 j (Finset.mem_univ j)
    have hsub0 : 1 - s j = 0 := (mul_eq_zero.mp hterm).resolve_left (hu_pos j).ne'
    linarith
  let n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hu_const : ∀ j : ι, u j = (Real.sqrt n)⁻¹ := by
    let u' : ι → ℝ := fun _ ↦ (Real.sqrt n)⁻¹
    have hu'_pos : ∀ j : ι, 0 < u' j := fun _ ↦ inv_pos.mpr (Real.sqrt_pos.mpr hn_pos)
    have hu'_unit : u' ⬝ᵥ u' = 1 := by
      have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
      simp only [u', dotProduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change n * ((Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹) = 1
      rw [← mul_inv, hsq, mul_inv_cancel₀ hn_pos.ne']
    have hAu' : A *ᵥ u' = u' := by
      ext i
      calc
        (A *ᵥ u') i = ∑ j : ι, |M i j| * (Real.sqrt n)⁻¹ := by
              simp [Matrix.mulVec, dotProduct, A, u', abs_of_nonpos (hMnonpos i _)]
        _ = (∑ j : ι, |M j i|) * (Real.sqrt n)⁻¹ := by
              rw [← Finset.sum_mul]
              congr 1
              exact Finset.sum_congr rfl fun j _ ↦ by rw [hMsym.apply i j]
        _ = s i * (Real.sqrt n)⁻¹ := rfl
        _ = u' i := by rw [hs_eq_one i, one_mul, show u' i = (Real.sqrt n)⁻¹ from rfl]
    have hu_eq := hu_uniq u' ⟨hu'_pos, hu'_unit, by simpa [hr_eq_one] using hAu'⟩
    intro j
    exact congrFun hu_eq.symm j
  have hu_sq : ∀ j : ι, u j ^ 2 = n⁻¹ := by
    intro j
    rw [hu_const j, sq, ← mul_inv, Real.mul_self_sqrt hn_pos.le]
  let Zcard : EuclideanSpace ℝ ι → ℝ := fun v ↦
    ((Finset.univ.filter fun j : ι ↦ v.ofLp j = 0).card : ℝ)
  have hZcard_le : ∀ v ∈ μ.support, Zcard v ≤ 1 := by
    intro v hv
    have hsum := hs_sum_le v hv
    simp only [hs_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    exact hsum
  have hint_Zcard : ∑ v ∈ tritCubeFinset ι, probWeight μ v * Zcard v =
      ∑ j : ι, (1 - projMatrix K j j) := by
    calc
      ∑ v ∈ tritCubeFinset ι, probWeight μ v * Zcard v
        = ∑ v ∈ tritCubeFinset ι, ∑ j : ι,
            probWeight μ v * (if v.ofLp j = 0 then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              simp only [Zcard, Finset.card_eq_sum_ones, Nat.cast_sum,
                Finset.sum_filter, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases hj : v.ofLp j = 0 <;> simp [hj]
      _ = ∑ j : ι, ∑ v ∈ tritCubeFinset ι,
            probWeight μ v * (if v.ofLp j = 0 then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ j : ι, ∑ v ∈ (tritCubeFinset ι).filter (fun v ↦ v.ofLp j = 0), probWeight μ v := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            by_cases hv : v.ofLp j = 0 <;> simp [hv]
      _ = ∑ j : ι, (1 - projMatrix K j j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [sum_probWeight_filter_ofLp_eq_zero (fun _ hv ↦ (hμ_supp hv).1) j, hmom]
  have hsum_proj_compl_ge : 1 ≤ ∑ j : ι, (1 - projMatrix K j j) := by
    calc
      (1 : ℝ) = ∑ _ : ι, n⁻¹ := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            exact (mul_inv_cancel₀ hn_pos.ne').symm
      _ = ∑ j : ι, u j ^ 2 := Finset.sum_congr rfl fun j _ ↦ (hu_sq j).symm
      _ ≤ ∑ j : ι, (1 - projMatrix K j j) :=
            Finset.sum_le_sum fun j _ ↦ by linarith [hproj_diag_le j]
  have hZcard_eq_one : ∀ v ∈ μ.support,
      (Finset.univ.filter fun j : ι ↦ v.ofLp j = 0).card = 1 := by
    have hdiff_sum : ∑ v ∈ tritCubeFinset ι, probWeight μ v * (1 - Zcard v) ≤ 0 := by
      have htot := sum_probWeight_tritCubeFinset (fun _ hv ↦ (hμ_supp hv).1)
      have hexp : ∑ v ∈ tritCubeFinset ι, probWeight μ v * (1 - Zcard v) =
          (∑ v ∈ tritCubeFinset ι, probWeight μ v) -
            ∑ v ∈ tritCubeFinset ι, probWeight μ v * Zcard v := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      linarith [htot, hint_Zcard, hsum_proj_compl_ge]
    have hnonneg_term : ∀ v ∈ tritCubeFinset ι, 0 ≤ probWeight μ v * (1 - Zcard v) := by
      intro v _
      by_cases hv : v ∈ μ.support
      · exact mul_nonneg (probWeight_nonneg μ v) (sub_nonneg.mpr (hZcard_le v hv))
      · have hw0 : probWeight μ v = 0 := by
          by_contra! hne
          have hpos : 0 < probWeight μ v := lt_of_le_of_ne (probWeight_nonneg μ v) hne.symm
          exact hv ((probWeight_pos_iff_mem_support_of_support_subset_tritCube
            (fun _ h ↦ (hμ_supp h).1)).mp hpos)
        rw [hw0]
        simp
    have hsum0 : ∑ v ∈ tritCubeFinset ι, probWeight μ v * (1 - Zcard v) = 0 :=
      le_antisymm hdiff_sum (Finset.sum_nonneg hnonneg_term)
    intro v hv
    have hv_fin : v ∈ tritCubeFinset ι := mem_tritCubeFinset_iff.mpr (hμ_supp hv).1
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg_term).mp hsum0 v hv_fin
    have hw_pos : 0 < probWeight μ v :=
      (probWeight_pos_iff_mem_support_of_support_subset_tritCube
        (fun _ h ↦ (hμ_supp h).1)).mpr hv
    have h1z : 1 - Zcard v = 0 := (mul_eq_zero.mp hterm0).resolve_left hw_pos.ne'
    have hz1 : Zcard v = 1 := by linarith
    have hnat : ((Finset.univ.filter fun j : ι ↦ v.ofLp j = 0).card : ℝ) = ((1 : ℕ) : ℝ) := by
      simpa [Zcard] using hz1
    exact Nat.cast_injective hnat
  have hproj_diag_eq : ∀ j : ι, projMatrix K j j = 1 - n⁻¹ := by
    have hsum_gap : ∑ j : ι, (1 - projMatrix K j j - u j ^ 2) = 0 := by
      have htot := sum_probWeight_tritCubeFinset (fun _ hv ↦ (hμ_supp hv).1)
      have hnonneg_v : ∀ v ∈ tritCubeFinset ι, 0 ≤ probWeight μ v * (1 - Zcard v) := by
        intro v _
        by_cases hv : v ∈ μ.support
        · exact mul_nonneg (probWeight_nonneg μ v) (sub_nonneg.mpr (hZcard_le v hv))
        · have hw0 : probWeight μ v = 0 := by
            by_contra! hne
            have hpos : 0 < probWeight μ v := lt_of_le_of_ne (probWeight_nonneg μ v) hne.symm
            exact hv ((probWeight_pos_iff_mem_support_of_support_subset_tritCube
              (fun _ h ↦ (hμ_supp h).1)).mp hpos)
          rw [hw0]
          simp
      have hsum_v0 : ∑ v ∈ tritCubeFinset ι, probWeight μ v * (1 - Zcard v) = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        by_cases hvs : v ∈ μ.support
        · have hz1 : Zcard v = 1 := by simp [Zcard, hZcard_eq_one v hvs]
          simp [hz1]
        · have hw0 : probWeight μ v = 0 := by
            by_contra! hne
            have hpos : 0 < probWeight μ v := lt_of_le_of_ne (probWeight_nonneg μ v) hne.symm
            exact hvs ((probWeight_pos_iff_mem_support_of_support_subset_tritCube
              (fun _ h ↦ (hμ_supp h).1)).mp hpos)
          rw [hw0]
          simp
      have hint1 : ∑ j : ι, (1 - projMatrix K j j) = 1 := by
        have hexp : ∑ v ∈ tritCubeFinset ι, probWeight μ v * (1 - Zcard v) =
            (∑ v ∈ tritCubeFinset ι, probWeight μ v) -
              ∑ v ∈ tritCubeFinset ι, probWeight μ v * Zcard v := by
          simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
        linarith [htot, hint_Zcard, hsum_v0]
      have hintu : ∑ j : ι, u j ^ 2 = 1 := by
        calc
          ∑ j : ι, u j ^ 2 = ∑ _ : ι, n⁻¹ := Finset.sum_congr rfl fun j _ ↦ hu_sq j
          _ = 1 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            exact mul_inv_cancel₀ hn_pos.ne'
      simp only [Finset.sum_sub_distrib, hint1, hintu, sub_self]
    intro j
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by linarith [hproj_diag_le k]).mp
      hsum_gap j (Finset.mem_univ j)
    linarith [hu_sq j]
  have hK_eq_orth : K = (ℝ ∙ uVec)ᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq hK_le_orth ?_
    have htrK : (Module.finrank ℝ K : ℝ) = n - 1 := by
      rw [← trace_projMatrix K]
      simp only [Matrix.trace, Matrix.diag_apply, hproj_diag_eq, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change n * 1 - n * n⁻¹ = n - 1
      rw [mul_one, mul_inv_cancel₀ hn_pos.ne']
    have hfin_orth : Module.finrank ℝ (ℝ ∙ uVec) + Module.finrank ℝ (ℝ ∙ uVec)ᗮ =
        Module.finrank ℝ (EuclideanSpace ℝ ι) :=
      Submodule.finrank_add_finrank_orthogonal (ℝ ∙ uVec)
    have huVec_ne : uVec ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at huVec_norm
      norm_num at huVec_norm
    rw [finrank_span_singleton huVec_ne, finrank_euclideanSpace] at hfin_orth
    have hcard_ge : 1 ≤ Fintype.card ι := Fintype.card_pos
    have hK_nat : Module.finrank ℝ K = Fintype.card ι - 1 := by
      have : (Module.finrank ℝ K : ℝ) = ((Fintype.card ι - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hcard_ge, Nat.cast_one]
        exact htrK
      exact Nat.cast_injective this
    omega
  have hprojK_eq : projMatrix K = 1 - Matrix.vecMulVec u u := by
    rw [hK_eq_orth, projMatrix_orthogonal_span_singleton_of_norm_eq_one huVec_norm]
  have hex_J : ∀ v ∈ μ.support, ∃! j : ι, v.ofLp j = 0 := by
    intro v hv
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (hZcard_eq_one v hv)
    refine ⟨j₀, ?_, ?_⟩
    · have : j₀ ∈ Finset.univ.filter (fun j : ι ↦ v.ofLp j = 0) := by simp [hj₀]
      exact (Finset.mem_filter.mp this).2
    · intro j hj
      have : j ∈ Finset.univ.filter (fun k : ι ↦ v.ofLp k = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      rw [hj₀, Finset.mem_singleton] at this
      exact this
  choose J hJ_zero hJ_uniq using hex_J
  have hMv_entry : ∀ v (hv : v ∈ μ.support) (i : ι),
      (M *ᵥ v.ofLp) i = v.ofLp i * |M i (J v hv)| := by
    intro v hv i
    have hfilt : (Finset.univ.filter fun j : ι ↦ v.ofLp j = 0) = {J v hv} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨hJ_uniq v hv j, fun h ↦ h ▸ hJ_zero v hv⟩
    have hsum_eq : ∑ k : ι, |M k (J v hv)| = ∑ k : ι, v.ofLp k * (M *ᵥ v.ofLp) k := by
      calc
        ∑ k : ι, |M k (J v hv)| = s (J v hv) := rfl
        _ = 1 := hs_eq_one (J v hv)
        _ = v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := (hsupp_M v hv).symm
    have hle_k : ∀ k : ι, |M k (J v hv)| ≤ v.ofLp k * (M *ᵥ v.ofLp) k := by
      intro k
      simpa [hfilt] using (hsupp_entry v hv).1 k
    have heq_i : v.ofLp i * (M *ᵥ v.ofLp) i = |M i (J v hv)| := by
      have hdiff0 : ∑ k : ι, (v.ofLp k * (M *ᵥ v.ofLp) k - |M k (J v hv)|) = 0 := by
        simp only [Finset.sum_sub_distrib, hsum_eq, sub_self]
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        sub_nonneg.mpr (hle_k k)).mp hdiff0 i (Finset.mem_univ i)
      linarith
    by_cases hi : i = J v hv
    · subst hi
      rw [hJ_zero v hv, zero_mul]
      exact (hsupp_entry v hv).2 (J v hv) (hJ_zero v hv)
    · have hvi_ne : v.ofLp i ≠ 0 := fun h0 ↦ hi (hJ_uniq v hv i h0)
      have hvi_sq : (v.ofLp i) ^ 2 = 1 :=
        sq_ofLp_of_mem_tritCube_of_ne_zero (hμ_supp hv).1 hvi_ne
      calc
        (M *ᵥ v.ofLp) i = (v.ofLp i) ^ 2 * (M *ᵥ v.ofLp) i := by rw [hvi_sq, one_mul]
        _ = v.ofLp i * (v.ofLp i * (M *ᵥ v.ofLp) i) := by ring
        _ = v.ofLp i * |M i (J v hv)| := by rw [heq_i]
  have hex_supp : ∃ v, v ∈ μ.support := by
    have htot := sum_probWeight_tritCubeFinset (fun _ hv ↦ (hμ_supp hv).1)
    by_contra! hemp
    have h0 : ∑ v ∈ tritCubeFinset ι, probWeight μ v = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_contra! hne
      have hpos : 0 < probWeight μ v := lt_of_le_of_ne (probWeight_nonneg μ v) hne.symm
      exact hemp v (mem_support_of_probWeight_pos hpos)
    linarith
  obtain ⟨v₀, hv₀⟩ := hex_supp
  have hodd : Odd (Fintype.card ι) := by
    have huv₀ : u ⬝ᵥ v₀.ofLp = 0 := by
      have hv₀_orth : v₀ ∈ (ℝ ∙ uVec)ᗮ := hK_le_orth (hμ_supp hv₀).2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
        inner_euclideanSpace_eq_dotProduct'] at hv₀_orth
      exact hv₀_orth
    have hsum_v₀ : ∑ i : ι, v₀.ofLp i = 0 := by
      have h1 : (Real.sqrt n)⁻¹ * ∑ i : ι, v₀.ofLp i = 0 := by
        simpa [dotProduct, hu_const, Finset.mul_sum] using huv₀
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr hn_pos).ne')
    let S : Finset ι := Finset.univ.erase (J v₀ hv₀)
    let P : Finset ι := S.filter fun i ↦ v₀.ofLp i = 1
    let N : Finset ι := S.filter fun i ↦ v₀.ofLp i = -1
    have hS_sum : ∑ i ∈ S, v₀.ofLp i = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ v₀.ofLp i)
        (Finset.mem_univ (J v₀ hv₀))
      rw [hJ_zero v₀ hv₀, zero_add] at hsplit
      linarith
    have hPN_disj : Disjoint P N :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
    have hPN_union : P ∪ N = S := by
      ext i
      simp only [P, N, S, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        and_true]
      refine ⟨fun h ↦ by rcases h with ⟨hi, _⟩ | ⟨hi, _⟩ <;> exact hi, fun hi ↦ ?_⟩
      have hne0 : v₀.ofLp i ≠ 0 := fun h0 ↦ hi (hJ_uniq v₀ hv₀ i h0)
      rcases mem_tritCube_iff.mp (hμ_supp hv₀).1 i with h0 | h1 | hm1
      · exact absurd h0 hne0
      · exact Or.inl ⟨hi, h1⟩
      · exact Or.inr ⟨hi, hm1⟩
    have hS_split : ∑ i ∈ S, v₀.ofLp i = (P.card : ℝ) - (N.card : ℝ) := by
      rw [← hPN_union, Finset.sum_union hPN_disj]
      have hP : ∑ i ∈ P, v₀.ofLp i = (P.card : ℝ) := by
        refine (Finset.sum_congr (g := fun _ ↦ (1 : ℝ)) rfl fun i hi ↦
          (Finset.mem_filter.mp (show i ∈ S.filter (fun k ↦ v₀.ofLp k = 1) from hi)).2).trans
            (by simp [P])
      have hN : ∑ i ∈ N, v₀.ofLp i = -(N.card : ℝ) := by
        refine (Finset.sum_congr (g := fun _ ↦ (-1 : ℝ)) rfl fun i hi ↦
          (Finset.mem_filter.mp (show i ∈ S.filter (fun k ↦ v₀.ofLp k = -1) from hi)).2).trans
            (by simp [N])
      rw [hP, hN]; ring
    have hdiff : (P.card : ℝ) - (N.card : ℝ) = 0 := hS_split.symm.trans hS_sum
    have hcard_eq : P.card = N.card := Nat.cast_injective (sub_eq_zero.mp hdiff)
    have hS_card : S.card = 2 * P.card := by
      rw [← hPN_union, Finset.card_union_of_disjoint hPN_disj, hcard_eq]; ring
    have hcard_sub : Fintype.card ι - 1 = 2 * P.card := by
      simpa [S, Finset.card_erase_of_mem (Finset.mem_univ (J v₀ hv₀))] using hS_card
    have hcard_ge : 1 ≤ Fintype.card ι := Fintype.card_pos
    exact ⟨P.card, by omega⟩
  have hcard_ge3 : 3 ≤ Fintype.card ι := by
    rcases hodd with ⟨k, hk⟩
    by_contra! hlt
    have hk0 : k = 0 := by omega
    have hcard1 : Fintype.card ι = 1 := by omega
    have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hM0 : M = 0 := by
      ext i j
      rw [Subsingleton.elim i j, hMhol j, Matrix.zero_apply]
    obtain ⟨m, hm_pos, hm_entry⟩ :=
      (Matrix.isIrreducible_iff_exists_pow_pos (nonneg_absMatrix M)).mp hMirr i₀ i₀
    simp [hM0, zero_pow hm_pos.ne'] at hm_entry
  have hn_ge3 : 3 ≤ n := by
    have h3 : (3 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard_ge3
    exact h3
  have htr_M2 : (M * M).trace = ∑ i : ι, ∑ j : ι, (M i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hMsym.apply j i, sq]
  have hint_way1 : ∫ v, ‖Matrix.toEuclideanLin M v‖ ^ 2 ∂μ =
      (∑ i : ι, ∑ j : ι, (M i j) ^ 2) - 1 := by
    have hnorm : ∀ v : EuclideanSpace ℝ ι,
        ‖Matrix.toEuclideanLin M v‖ ^ 2 = v.ofLp ⬝ᵥ ((M * M) *ᵥ v.ofLp) := by
      intro v
      rw [norm_sq_eq_dotProduct']
      change (M *ᵥ v.ofLp) ⬝ᵥ (M *ᵥ v.ofLp) = v.ofLp ⬝ᵥ ((M * M) *ᵥ v.ofLp)
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_comm_of_isSymm' hMsym]
    simp_rw [hnorm]
    rw [← trace_mul_secondMomentMatrix hsupp_cube (M * M), hmom, hprojK_eq, mul_sub, mul_one,
      Matrix.trace_sub, htr_M2, trace_mul_vecMulVec_self]
    have hM2u : (M * M) *ᵥ u = u := by
      rw [← Matrix.mulVec_mulVec, hMu, Matrix.mulVec_neg, hMu, neg_neg]
    rw [hM2u, hu_unit]
  have hint_way2 : ∫ v, ‖Matrix.toEuclideanLin M v‖ ^ 2 ∂μ =
      n⁻¹ * ∑ i : ι, ∑ j : ι, (M i j) ^ 2 := by
    rw [integral_eq_sum_tritCubeFinset (fun _ hv ↦ (hμ_supp hv).1)]
    have hterm_eq : ∀ v ∈ tritCubeFinset ι,
        probWeight μ v * ‖Matrix.toEuclideanLin M v‖ ^ 2 =
          ∑ j : ι, (probWeight μ v * (if v.ofLp j = 0 then (1 : ℝ) else 0)) *
            ∑ i : ι, (M i j) ^ 2 := by
      intro v _
      by_cases hv : v ∈ μ.support
      · have hnorm_v : ‖Matrix.toEuclideanLin M v‖ ^ 2 = ∑ i : ι, (M i (J v hv)) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
          have hmv_i : (Matrix.toEuclideanLin M v).ofLp i = (M *ᵥ v.ofLp) i := rfl
          rw [hmv_i, hMv_entry v hv i, mul_pow, sq_abs]
          by_cases hi : i = J v hv
          · subst hi; simp [hMhol]
          · have hvi_ne : v.ofLp i ≠ 0 := fun h0 ↦ hi (hJ_uniq v hv i h0)
            rw [sq_ofLp_of_mem_tritCube_of_ne_zero (hμ_supp hv).1 hvi_ne, one_mul]
        rw [hnorm_v]
        symm
        rw [Finset.sum_eq_single (J v hv)]
        · simp [probWeight_apply, hJ_zero v hv]
        · intro j _ hj_ne
          have hvj : v.ofLp j ≠ 0 := fun h0 ↦ hj_ne (hJ_uniq v hv j h0)
          simp [probWeight_apply, hvj]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · have hw0 : probWeight μ v = 0 := by
          by_contra! hne
          have hpos : 0 < probWeight μ v := lt_of_le_of_ne (probWeight_nonneg μ v) hne.symm
          exact hv ((probWeight_pos_iff_mem_support_of_support_subset_tritCube
            (fun _ h ↦ (hμ_supp h).1)).mp hpos)
        rw [hw0]
        simp
    calc
      ∑ v ∈ tritCubeFinset ι, probWeight μ v • ‖Matrix.toEuclideanLin M v‖ ^ 2
        = ∑ v ∈ tritCubeFinset ι, probWeight μ v * ‖Matrix.toEuclideanLin M v‖ ^ 2 := rfl
      _ = ∑ v ∈ tritCubeFinset ι, ∑ j : ι,
            (probWeight μ v * (if v.ofLp j = 0 then (1 : ℝ) else 0)) *
              ∑ i : ι, (M i j) ^ 2 := Finset.sum_congr rfl hterm_eq
      _ = ∑ j : ι, ∑ v ∈ tritCubeFinset ι,
            (probWeight μ v * (if v.ofLp j = 0 then (1 : ℝ) else 0)) *
              ∑ i : ι, (M i j) ^ 2 := Finset.sum_comm
      _ = ∑ j : ι, (∑ v ∈ (tritCubeFinset ι).filter (fun v ↦ v.ofLp j = 0), probWeight μ v) *
            ∑ i : ι, (M i j) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_mul, Finset.sum_filter]
          congr 1
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hv : v.ofLp j = 0 <;> simp [hv]
      _ = ∑ j : ι, n⁻¹ * ∑ i : ι, (M i j) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [sum_probWeight_filter_ofLp_eq_zero (fun _ hv ↦ (hμ_supp hv).1) j, hmom,
            hproj_diag_eq j]
          ring
      _ = n⁻¹ * ∑ i : ι, ∑ j : ι, (M i j) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
  have hsum_sq : ∑ i : ι, ∑ j : ι, (M i j) ^ 2 = n / (n - 1) := by
    have heq : n⁻¹ * (∑ i : ι, ∑ j : ι, (M i j) ^ 2) =
        (∑ i : ι, ∑ j : ι, (M i j) ^ 2) - 1 := by linarith [hint_way1, hint_way2]
    have hmul : ∑ i : ι, ∑ j : ι, (M i j) ^ 2 =
        n * (∑ i : ι, ∑ j : ι, (M i j) ^ 2) - n := by
      have h1 := congrArg (fun x ↦ n * x) heq
      rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, mul_sub, mul_one] at h1
      exact h1
    have hn1_ne : n - 1 ≠ 0 := by linarith
    rw [eq_div_iff hn1_ne]
    linarith
  have hsum_abs : ∑ i : ι, ∑ j : ι, |M i j| = n := by
    calc
      ∑ i : ι, ∑ j : ι, |M i j| = ∑ j : ι, s j := Finset.sum_comm
      _ = n := by
            simp only [hs_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
            rfl
  let offDiag : Finset (ι × ι) := Finset.univ.filter fun p : ι × ι ↦ p.1 ≠ p.2
  have hoff_card : (offDiag.card : ℝ) = n * (n - 1) := by
    have hcomp : offDiagᶜ = Finset.univ.image (fun i : ι ↦ (i, i)) := by
      ext ⟨i, j⟩
      simp [offDiag, eq_comm]
    have hdiag_card : (Finset.univ.image (fun i : ι ↦ (i, i))).card = Fintype.card ι :=
      (Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1).trans Finset.card_univ
    have hsum_card : offDiag.card + offDiagᶜ.card = Fintype.card (ι × ι) :=
      Finset.card_add_card_compl offDiag
    rw [hcomp, hdiag_card, Fintype.card_prod] at hsum_card
    have hle_prod : Fintype.card ι ≤ Fintype.card ι * Fintype.card ι :=
      Nat.le_mul_self (Fintype.card ι)
    have hoff_nat : offDiag.card = Fintype.card ι * Fintype.card ι - Fintype.card ι := by omega
    rw [hoff_nat, Nat.cast_sub hle_prod, Nat.cast_mul]
    ring
  have hoff_abs : ∑ p ∈ offDiag, |M p.1 p.2| = n := by
    rw [← hsum_abs, ← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not
      Finset.univ (fun p : ι × ι ↦ p.1 ≠ p.2)]
    have hdiag0 : ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ ¬ p.1 ≠ p.2), |M p.1 p.2| = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        have hp_eq : p.1 = p.2 := not_not.mp (Finset.mem_filter.mp hp).2
        simp [hp_eq, hMhol]
    rw [hdiag0, add_zero]
  have hoff_sq : ∑ p ∈ offDiag, (M p.1 p.2) ^ 2 = n / (n - 1) := by
    rw [← hsum_sq, ← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not
      Finset.univ (fun p : ι × ι ↦ p.1 ≠ p.2)]
    have hdiag0 : ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ ¬ p.1 ≠ p.2), (M p.1 p.2) ^ 2 = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        have hp_eq : p.1 = p.2 := not_not.mp (Finset.mem_filter.mp hp).2
        simp [hp_eq, hMhol]
    rw [hdiag0, add_zero]
  have hcs_zero : ∑ p ∈ offDiag, (|M p.1 p.2| - (n - 1)⁻¹) ^ 2 = 0 := by
    have hexp : ∑ p ∈ offDiag, (|M p.1 p.2| - (n - 1)⁻¹) ^ 2 =
        (∑ p ∈ offDiag, (M p.1 p.2) ^ 2) - 2 * (n - 1)⁻¹ * (∑ p ∈ offDiag, |M p.1 p.2|) +
          (offDiag.card : ℝ) * ((n - 1)⁻¹) ^ 2 := by
      have hsq_abs : ∀ p ∈ offDiag,
          (|M p.1 p.2| - (n - 1)⁻¹) ^ 2 =
            (M p.1 p.2) ^ 2 - 2 * (n - 1)⁻¹ * |M p.1 p.2| + ((n - 1)⁻¹) ^ 2 := fun p _ ↦ by
        rw [sub_sq, sq_abs]
        ring
      rw [Finset.sum_congr rfl hsq_abs, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [hexp, hoff_sq, hoff_abs, hoff_card]
    have hn1_ne : n - 1 ≠ 0 := by linarith
    field_simp [hn1_ne]
    ring
  have habs_off : ∀ i j : ι, i ≠ j → |M i j| = (n - 1)⁻¹ := by
    intro i j hij
    have hp_mem : (i, j) ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ sq_nonneg _).mp hcs_zero (i, j) hp_mem
    have h0 : |M i j| - (n - 1)⁻¹ = 0 := sq_eq_zero_iff.mp hterm
    linarith
  refine ⟨hodd, hcard_ge3, ?_⟩
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, allOnesMatrix_apply,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp [hMhol]
  · simp only [hij, ite_false, zero_sub, mul_neg, mul_one]
    have habs_eq : |M i j| = -M i j := abs_of_nonpos (hMnonpos i j)
    have hval := habs_off i j hij
    rw [habs_eq] at hval
    linarith

/-- Variant of `odd_and_eq_sub_allOnesMatrix_div_of_isIrreducible` taking `(-M).IsIrreducible`
directly. -/
theorem odd_and_eq_sub_allOnesMatrix_div_of_neg_isIrreducible
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {M : Matrix ι ι ℝ}
    (hMsym : M.IsSymm) (hMhol : ∀ i, M i i = 0) (hMnonpos : ∀ i j, M i j ≤ 0)
    (hnegIrr : (-M).IsIrreducible)
    (hneg : ∀ μ : ℝ, μ < 0 → Module.End.HasEigenvalue (Matrix.toEuclideanLin M) μ → μ = -1)
    (hmax : ∀ ε ∈ signCube ι, ε.ofLp ⬝ᵥ (M *ᵥ ε.ofLp) ≤ 1) :
    Odd (Fintype.card ι) ∧ 3 ≤ Fintype.card ι ∧
      M = ((Fintype.card ι - 1 : ℝ)⁻¹) • ((1 : Matrix ι ι ℝ) - allOnesMatrix ι) :=
  odd_and_eq_sub_allOnesMatrix_div_of_isIrreducible hMsym hMhol hMnonpos
    (by rwa [absMatrix_eq_neg_of_nonpos hMnonpos]) hneg hmax

/-! ### Concrete `Fin 3` sanity witness -/

/-- Concrete `Fin 3` witness verifying all hypotheses of Lemma 10 for
`M₃ = 2⁻¹ • (I_3 - J_3)`. -/
theorem rigidity_fin3_witness :
    let M₃ : Matrix (Fin 3) (Fin 3) ℝ :=
      (2 : ℝ)⁻¹ • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - allOnesMatrix (Fin 3))
    M₃.IsSymm ∧
    (∀ i, M₃ i i = 0) ∧
    (∀ i j, M₃ i j ≤ 0) ∧
    (absMatrix M₃).IsIrreducible ∧
    (∀ μ : ℝ, μ < 0 → Module.End.HasEigenvalue (Matrix.toEuclideanLin M₃) μ → μ = -1) ∧
    (∀ ε ∈ signCube (Fin 3), ε.ofLp ⬝ᵥ (M₃ *ᵥ ε.ofLp) ≤ 1) := by
  intro M₃
  have hsym : M₃.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [M₃, allOnesMatrix]
  have hhol : ∀ i, M₃ i i = 0 := by
    intro i
    fin_cases i <;> norm_num [M₃, allOnesMatrix]
  have hnonpos : ∀ i j, M₃ i j ≤ 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [M₃, allOnesMatrix]
  have hirr : (absMatrix M₃).IsIrreducible := by
    refine (Matrix.isIrreducible_iff_exists_pow_pos (nonneg_absMatrix M₃)).mpr fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      refine ⟨2, by norm_num, ?_⟩
      fin_cases i <;>
        norm_num [sq, Matrix.mul_apply, Fin.sum_univ_three, M₃, allOnesMatrix]
    · refine ⟨1, by norm_num, ?_⟩
      fin_cases i <;> fin_cases j <;> simp_all [M₃, allOnesMatrix]
  have hneg : ∀ μ : ℝ, μ < 0 → Module.End.HasEigenvalue (Matrix.toEuclideanLin M₃) μ → μ = -1 := by
    intro μ hμ_lt hμ_eig
    obtain ⟨v, hv0, hMv⟩ := hasEigenvalue_toEuclideanLin_iff.mp hμ_eig
    have h0 : -(2 : ℝ)⁻¹ * (v 1 + v 2) = μ * v 0 := by
      have hc := congrFun hMv 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
        Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
        M₃, allOnesMatrix] at hc
      norm_num at hc
      linarith
    have h1 : -(2 : ℝ)⁻¹ * (v 0 + v 2) = μ * v 1 := by
      have hc := congrFun hMv 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
        Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
        M₃, allOnesMatrix] at hc
      norm_num at hc
      linarith
    have h2 : -(2 : ℝ)⁻¹ * (v 0 + v 1) = μ * v 2 := by
      have hc := congrFun hMv 2
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
        Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
        M₃, allOnesMatrix] at hc
      norm_num at hc
      linarith
    by_cases hsum : v 0 + v 1 + v 2 = 0
    · exfalso
      have hv0' : v 0 = 0 := by nlinarith
      have hv1' : v 1 = 0 := by nlinarith
      have hv2' : v 2 = 0 := by nlinarith
      exact hv0 (funext fun i ↦ by fin_cases i <;> assumption)
    · have hmul : (μ + 1) * (v 0 + v 1 + v 2) = 0 := by linarith
      have hμ1 : μ + 1 = 0 := (mul_eq_zero.mp hmul).resolve_right hsum
      linarith
  have hmax : ∀ ε ∈ signCube (Fin 3), ε.ofLp ⬝ᵥ (M₃ *ᵥ ε.ofLp) ≤ 1 := by
    intro ε hε
    rw [mem_signCube_iff] at hε
    rcases hε 0 with h0 | h0 <;> rcases hε 1 with h1 | h1 <;> rcases hε 2 with h2 | h2 <;>
      norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_three, h0, h1, h2, M₃, allOnesMatrix]
  exact ⟨hsym, hhol, hnonpos, hirr, hneg, hmax⟩

end Papers.arxiv_2609_31389
