module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Varun Sivashankar, "Upper bound on the
   $k$-th eigenvalue of a graph", arXiv:2603.28738, https://arxiv.org/abs/2603.28738v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.AscendingWeyl
public import PaperLib.Analysis.Matrix.Interlacing
public import Papers.arxiv_2603_28738.Defs
public import Papers.arxiv_2603_28738.ProjectionBound
public import TauCeti.Analysis.InnerProductSpace.KyFan
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Bottom-`r` Matrix Eigenvalue Bounds and Upper Bound on the `k`-th Graph Eigenvalue

This module establishes the Ky Fan variational formulas over rank-`r` orthogonal projections, the
lower bound on the sum and largest of the `r` smallest eigenvalues of a symmetric matrix with
off-diagonal entries in `[0, 1]` and nonnegative diagonal, and the general upper bound
`λ_k(G) ≤ α_k |V(G)| - 1` (hence `c_k ≤ α_k`) for all `k ≥ 2`, following Varun Sivashankar,
*Upper bound on the $k$-th eigenvalue of a graph* (`arXiv:2603.28738v1`).

## Main declarations

* `Papers.arxiv_2603_28738.trace_mul_le_sum_top_eigenvalues₀`,
  `Papers.arxiv_2603_28738.exists_isRankOrthogonalProjection_trace_eq_sum_top_eigenvalues₀`,
  `Papers.arxiv_2603_28738.sum_top_eigenvalues₀_eq_sSup_trace`:
  Ky Fan variational characterization of the sum of the `r` largest eigenvalues over rank-`r`
  orthogonal projections.
* `Papers.arxiv_2603_28738.sum_bottom_eigenvalues₀_le_trace`,
  `Papers.arxiv_2603_28738.exists_isRankOrthogonalProjection_trace_eq_sum_bottom_eigenvalues₀`,
  `Papers.arxiv_2603_28738.sum_bottom_eigenvalues₀_eq_sInf_trace`:
  Ky Fan variational characterization of the sum of the `r` smallest eigenvalues over rank-`r`
  orthogonal projections.
* `Papers.arxiv_2603_28738.neg_betaConst_div_two_mul_card_le_trace`,
  `Papers.arxiv_2603_28738.neg_betaConst_div_two_mul_card_le_sum_bottom_eigenvalues₀`,
  `Papers.arxiv_2603_28738.neg_betaConst_div_two_mul_le_sum_bottom_eigenvalues₀`,
  `Papers.arxiv_2603_28738.neg_betaConst_div_two_mul_card_le_eigenvalues₀`,
  `Papers.arxiv_2603_28738.neg_betaConst_div_two_mul_le_eigenvalues₀`:
  lower bounds `-(β_r / 2) n` and `-(β_r / (2 r)) n` on the bottom-`r` eigenvalues of symmetric
  matrices with off-diagonal entries in `[0, 1]` and nonnegative diagonal.
* `Papers.arxiv_2603_28738.neg_card_div_two_le_min_eigenvalues₀`,
  `Papers.arxiv_2603_28738.adjEigenvalues_completeGraph_one_eq_neg_one`,
  `Papers.arxiv_2603_28738.adjEigenvalues_two_le`:
  Hong-Nikiforov `k = 2` base case and second eigenvalue `-1` of the complete graph.
* `Papers.arxiv_2603_28738.adjEigenvalues_le_alphaConst_mul_sub_one`,
  `Papers.arxiv_2603_28738.adjEigenvalues_fin_le_alphaConst_mul_sub_one`,
  `Papers.arxiv_2603_28738.bddAbove_nikiforovSet`,
  `Papers.arxiv_2603_28738.nikiforovConst_le_alphaConst`,
  `Papers.arxiv_2603_28738.adjEigenvalues_three_le`,
  `Papers.arxiv_2603_28738.nikiforovConst_three_le`:
  main upper bound `λ_k(G) ≤ α_k n - 1`, `c_k ≤ α_k`, and recovery of Tang's `k = 3` bound.
* `Papers.arxiv_2603_28738.alphaConst_lt_nikiforovUniversalBound`,
  `Papers.arxiv_2603_28738.alphaConst_le_nikiforovUniversalBound`,
  `Papers.arxiv_2603_28738.alphaConst_two_eq_nikiforovUniversalBound`:
  strict improvement `α_k < 1 / (2 √(k - 1))` over Nikiforov's universal bound for `k ≥ 3` and
  boundary equality at `k = 2`.

## Source correspondence

* `main.tex` lines 447-451 (`trace_mul_le_sum_top_eigenvalues₀`,
  `sum_top_eigenvalues₀_eq_sSup_trace`, `sum_bottom_eigenvalues₀_le_trace`,
  `sum_bottom_eigenvalues₀_eq_sInf_trace`)
* `main.tex` lines 425-491, `\label{thm:bottom-r}`
  (`neg_betaConst_div_two_mul_card_le_trace`,
  `neg_betaConst_div_two_mul_card_le_sum_bottom_eigenvalues₀`,
  `neg_betaConst_div_two_mul_card_le_eigenvalues₀`)
* `main.tex` lines 129-145 & 493-545, `\label{thm:main-general}`
  (`neg_card_div_two_le_min_eigenvalues₀`, `adjEigenvalues_completeGraph_one_eq_neg_one`,
  `adjEigenvalues_two_le`, `adjEigenvalues_le_alphaConst_mul_sub_one`,
  `nikiforovConst_le_alphaConst`, `adjEigenvalues_three_le`, `nikiforovConst_three_le`)
* `main.tex` lines 148-150
  (`alphaConst_lt_nikiforovUniversalBound`, `alphaConst_le_nikiforovUniversalBound`,
  `alphaConst_two_eq_nikiforovUniversalBound`)

## Formalization Notes

* `main.tex` lines 148-149 (`arXiv:2603.28738v1`): the introductory
  prose remark writes `α_k < 1 / (2 √(k - 1))` for `k ≥ 2`; at the boundary `k = 2` both sides
  equal `1 / 2` (`alphaConst_two_eq_nikiforovUniversalBound`), while strict inequality holds for
  every `k ≥ 3` (`alphaConst_lt_nikiforovUniversalBound`) and weak inequality holds for all `k ≥ 2`
  (`alphaConst_le_nikiforovUniversalBound`).
-/

public section

namespace Papers.arxiv_2603_28738

open scoped Matrix InnerProductSpace

/-! ### 1. Ky Fan Variational Principle for Rank-`r` Orthogonal Projections -/

private theorem euclidean_inner_eq_sum {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι) :
    inner ℝ u v = ∑ i : ι, u.ofLp i * v.ofLp i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

private theorem toEuclideanLin_apply_ofLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    (A.toEuclideanLin x).ofLp i = ∑ j : ι, A i j * x.ofLp j := by
  rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]

private theorem trace_mul_factor_eq_sum_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {r : ℕ} (B : Matrix ι (Fin r) ℝ) :
    (A * (B * Bᵀ)).trace =
      ∑ a : Fin r, inner ℝ (A.toEuclideanLin (WithLp.toLp 2 fun i ↦ B i a))
        (WithLp.toLp 2 fun i ↦ B i a) := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, euclidean_inner_eq_sum,
    toEuclideanLin_apply_ofLp]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- For every real symmetric matrix `A ∈ ℝ^{ι × ι}`, integer `r ≤ |ι|`, and rank-`r` orthogonal
projection `Q`, `tr(A Q)` is bounded above by the sum of the `r` largest eigenvalues of `A`. -/
theorem trace_mul_le_sum_top_eigenvalues₀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {r : ℕ} (hrn : r ≤ Fintype.card ι)
    {Q : Matrix ι ι ℝ} (hQ : IsRankOrthogonalProjection r Q) :
    (A * Q).trace ≤ ∑ j : Fin r, hA.eigenvalues₀ ⟨j.1, Nat.lt_of_lt_of_le j.2 hrn⟩ := by
  rcases hQ.exists_orthonormal_factor with ⟨B, hBTB, rfl⟩
  let w : Fin r → EuclideanSpace ℝ ι := fun a ↦ WithLp.toLp 2 fun i ↦ B i a
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]; intro a b; rw [euclidean_inner_eq_sum]
    simpa [w, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congrFun (congrFun hBTB a) b
  have hT : (Matrix.toEuclideanLin A).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hn : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  have hkf := hT.sum_re_inner_apply_self_le_sum_eigenvalues hn hw
  rw [trace_mul_factor_eq_sum_inner]
  refine (le_of_eq_of_le (by simp [w]) hkf).trans_eq ?_
  rw [Fintype.card_fin]
  have hfilt : (Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ (j : ℕ) < r) =
      Finset.univ.map (Fin.castLEEmb hrn) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
  rw [hfilt, Finset.sum_map]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- For every real symmetric matrix `A ∈ ℝ^{ι × ι}` and integer `r ≤ |ι|`, there exists a rank-`r`
orthogonal projection `Q` such that `tr(A Q)` equals the sum of the `r` largest eigenvalues of
`A`. -/
theorem exists_isRankOrthogonalProjection_trace_eq_sum_top_eigenvalues₀
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {r : ℕ} (hrn : r ≤ Fintype.card ι) :
    ∃ Q : Matrix ι ι ℝ, IsRankOrthogonalProjection r Q ∧
      (A * Q).trace = ∑ j : Fin r, hA.eigenvalues₀ ⟨j.1, Nat.lt_of_lt_of_le j.2 hrn⟩ := by
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let idx : Fin r → ι := fun a ↦ e (Fin.castLE hrn a)
  have hidx : Function.Injective idx := e.injective.comp (Fin.castLE_injective hrn)
  let B : Matrix ι (Fin r) ℝ := Matrix.of fun i a ↦ (hA.eigenvectorBasis (idx a)).ofLp i
  have hBTB : Bᵀ * B = 1 := by
    ext a b
    have horth := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal (idx a) (idx b)
    rw [euclidean_inner_eq_sum] at horth; simp only [hidx.eq_iff] at horth
    simpa [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using horth
  refine ⟨B * Bᵀ, isRankOrthogonalProjection_of_orthonormal_factor B hBTB rfl, ?_⟩
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have heig := hA.mulVec_eigenvectorBasis (idx a)
  have hcol : ∀ i : ι, (∑ l : ι, A i l * B l a) =
      hA.eigenvalues (idx a) * (hA.eigenvectorBasis (idx a)).ofLp i := fun i ↦ by
    simpa [B, Matrix.mulVec, dotProduct] using congrFun heig i
  have hnorm : ∑ i : ι, (hA.eigenvectorBasis (idx a)).ofLp i *
      (hA.eigenvectorBasis (idx a)).ofLp i = 1 := by
    have h1 := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal (idx a) (idx a)
    rw [euclidean_inner_eq_sum] at h1; simpa using h1
  calc
    (Bᵀ * (A * B)).diag a = ∑ i : ι, B i a * (∑ l : ι, A i l * B l a) := by
          simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    _ = hA.eigenvalues (idx a) * ∑ i : ι, (hA.eigenvectorBasis (idx a)).ofLp i *
          (hA.eigenvectorBasis (idx a)).ofLp i := by
          simp_rw [hcol, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [B, Matrix.of_apply]; ring
    _ = hA.eigenvalues (idx a) := by rw [hnorm, mul_one]
    _ = hA.eigenvalues₀ ⟨a.1, Nat.lt_of_lt_of_le a.2 hrn⟩ :=
          hA.eigenvalues_apply_equivOfCardEq ⟨a.1, Nat.lt_of_lt_of_le a.2 hrn⟩

/-- Ky Fan variational formula for the `r` largest eigenvalues: for `r ≤ |ι|`, the sum of the `r`
largest eigenvalues of `A` equals `sup { tr(A Q) : IsRankOrthogonalProjection r Q }`. -/
theorem sum_top_eigenvalues₀_eq_sSup_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {r : ℕ} (hrn : r ≤ Fintype.card ι) :
    (∑ j : Fin r, hA.eigenvalues₀ ⟨j.1, Nat.lt_of_lt_of_le j.2 hrn⟩) =
      sSup {x : ℝ | ∃ Q : Matrix ι ι ℝ, IsRankOrthogonalProjection r Q ∧ x = (A * Q).trace} := by
  let s := ∑ j : Fin r, hA.eigenvalues₀ ⟨j.1, Nat.lt_of_lt_of_le j.2 hrn⟩
  let S := {x : ℝ | ∃ Q : Matrix ι ι ℝ, IsRankOrthogonalProjection r Q ∧ x = (A * Q).trace}
  rcases exists_isRankOrthogonalProjection_trace_eq_sum_top_eigenvalues₀ hA hrn with ⟨Q₀, hQ₀, htr⟩
  have hmem : s ∈ S := ⟨Q₀, hQ₀, htr.symm⟩
  have hub : ∀ x ∈ S, x ≤ s := fun _ ⟨_, hQ, hx⟩ ↦ hx ▸ trace_mul_le_sum_top_eigenvalues₀ hA hrn hQ
  exact le_antisymm (le_csSup ⟨s, hub⟩ hmem) (csSup_le ⟨s, hmem⟩ hub)

private theorem sum_top_eigenvalues₀_neg_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {r : ℕ} (hrn : r ≤ Fintype.card ι) :
    (∑ j : Fin r, hA.neg.eigenvalues₀ ⟨j.1, Nat.lt_of_lt_of_le j.2 hrn⟩) =
      -(∑ j : Fin r, hA.eigenvalues₀ ⟨Fintype.card ι - r + j.1, by omega⟩) := by
  have hneg_eig : ∀ k : Fin (Fintype.card ι), hA.neg.eigenvalues₀ k = -hA.eigenvalues₀ k.rev :=
    fun k ↦ by
      rw [← hA.neg.eigenvaluesInc_rev_eq_eigenvalues₀, hA.eigenvaluesInc_neg, Fin.rev_rev,
        hA.eigenvaluesInc_def]
  simp_rw [hneg_eig, Finset.sum_neg_distrib, neg_inj]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; ext; simp only [Fin.revPerm_apply, Fin.val_rev]; omega

/-- For every real symmetric matrix `A ∈ ℝ^{ι × ι}`, integer `r ≤ |ι|`, and rank-`r` orthogonal
projection `Q`, the sum of the `r` smallest eigenvalues of `A` is bounded above by `tr(A Q)`. -/
theorem sum_bottom_eigenvalues₀_le_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {r : ℕ} (hrn : r ≤ Fintype.card ι)
    {Q : Matrix ι ι ℝ} (hQ : IsRankOrthogonalProjection r Q) :
    (∑ j : Fin r, hA.eigenvalues₀ ⟨Fintype.card ι - r + j.1, by omega⟩) ≤ (A * Q).trace := by
  have htop := trace_mul_le_sum_top_eigenvalues₀ hA.neg hrn hQ
  rw [sum_top_eigenvalues₀_neg_eq hA hrn, Matrix.neg_mul, Matrix.trace_neg] at htop
  linarith

/-- For every real symmetric matrix `A ∈ ℝ^{ι × ι}` and integer `r ≤ |ι|`, there exists a rank-`r`
orthogonal projection `Q` such that `tr(A Q)` equals the sum of the `r` smallest eigenvalues of
`A`. -/
theorem exists_isRankOrthogonalProjection_trace_eq_sum_bottom_eigenvalues₀
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {r : ℕ} (hrn : r ≤ Fintype.card ι) :
    ∃ Q : Matrix ι ι ℝ, IsRankOrthogonalProjection r Q ∧
      (A * Q).trace = ∑ j : Fin r, hA.eigenvalues₀ ⟨Fintype.card ι - r + j.1, by omega⟩ := by
  rcases exists_isRankOrthogonalProjection_trace_eq_sum_top_eigenvalues₀ hA.neg hrn with
    ⟨Q, hQ, htr⟩
  rw [sum_top_eigenvalues₀_neg_eq hA hrn, Matrix.neg_mul, Matrix.trace_neg] at htr
  exact ⟨Q, hQ, by linarith⟩

/-- Ky Fan variational formula for the `r` smallest eigenvalues: for `r ≤ |ι|`, the sum of the `r`
smallest eigenvalues of `A` equals `inf { tr(A Q) : IsRankOrthogonalProjection r Q }`. -/
theorem sum_bottom_eigenvalues₀_eq_sInf_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {r : ℕ} (hrn : r ≤ Fintype.card ι) :
    (∑ j : Fin r, hA.eigenvalues₀ ⟨Fintype.card ι - r + j.1, by omega⟩) =
      sInf {x : ℝ | ∃ Q : Matrix ι ι ℝ, IsRankOrthogonalProjection r Q ∧ x = (A * Q).trace} := by
  let s := ∑ j : Fin r, hA.eigenvalues₀ ⟨Fintype.card ι - r + j.1, by omega⟩
  let S := {x : ℝ | ∃ Q : Matrix ι ι ℝ, IsRankOrthogonalProjection r Q ∧ x = (A * Q).trace}
  rcases exists_isRankOrthogonalProjection_trace_eq_sum_bottom_eigenvalues₀ hA hrn with
    ⟨Q₀, hQ₀, htr⟩
  have hmem : s ∈ S := ⟨Q₀, hQ₀, htr.symm⟩
  have hlb : ∀ x ∈ S, s ≤ x := fun _ ⟨_, hQ, hx⟩ ↦ hx ▸ sum_bottom_eigenvalues₀_le_trace hA hrn hQ
  exact le_antisymm (le_csInf ⟨s, hmem⟩ hlb) (csInf_le ⟨s, hlb⟩ hmem)

/-! ### 2. Lower Bounds on the Bottom-`r` Eigenvalues of Bounded-Entry Symmetric Matrices -/

private theorem sum_diag_add_offDiag {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι → ℝ) :
    (∑ i : ι, f i i) + (∑ i : ι, ∑ j ∈ Finset.univ.erase i, f i j) =
      ∑ i : ι, ∑ j : ι, f i j := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.add_sum_erase Finset.univ (fun j ↦ f i j)
    (Finset.mem_univ i)

private theorem min_zero_eq_sub_abs_div_two (x : ℝ) : min x 0 = (x - |x|) / 2 := by
  rcases le_total 0 x with hx | hx
  · rw [min_eq_right hx, abs_of_nonneg hx]; ring
  · rw [min_eq_left hx, abs_of_nonpos hx]; ring

/-- For every matrix `A ∈ ℝ^{ι × ι}` with off-diagonal entries in `[0, 1]` and nonnegative diagonal,
and every rank-`r` orthogonal projection `Q ∈ ℝ^{ι × ι}` (`r ≥ 2`), one has
`-(β_r / 2) |ι| ≤ tr(A Q)`. -/
theorem neg_betaConst_div_two_mul_card_le_trace {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hoff : ∀ i j : ι, i ≠ j → 0 ≤ A i j ∧ A i j ≤ 1)
    (hdiag : ∀ i : ι, 0 ≤ A i i) {r : ℕ} (hr : 2 ≤ r)
    {Q : Matrix ι ι ℝ} (hQ : IsRankOrthogonalProjection r Q) :
    -(betaConst r / 2) * (Fintype.card ι : ℝ) ≤ (A * Q).trace := by
  classical
  have h1Q : 0 ≤ ∑ i : ι, ∑ j : ι, Q i j := by
    simpa [dotProduct, Matrix.mulVec] using
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ.posSemidef).2 fun _ : ι ↦ (1 : ℝ)
  have htrQ : ∑ i : ι, Q i i = (r : ℝ) := hQ.trace_eq
  have htrQ_abs : ∑ i : ι, |Q i i| = (r : ℝ) :=
    (Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hQ.diag_nonneg i)).trans htrQ
  have hoff_sum : -(r : ℝ) ≤ ∑ i : ι, ∑ j ∈ Finset.univ.erase i, Q i j := by
    linarith [sum_diag_add_offDiag Q]
  have hoff_abs : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, |Q i j| = entrywiseL1Norm Q - (r : ℝ) := by
    have hsplit := sum_diag_add_offDiag fun i j : ι ↦ |Q i j|
    rw [← entrywiseL1Norm_def] at hsplit; linarith
  have hmin_sum : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, min (Q i j) 0 =
      ((∑ i : ι, ∑ j ∈ Finset.univ.erase i, Q i j) -
        (∑ i : ι, ∑ j ∈ Finset.univ.erase i, |Q i j|)) / 2 := by
    simp_rw [min_zero_eq_sub_abs_div_two, ← Finset.sum_div, ← Finset.sum_sub_distrib]
  have hl1 : entrywiseL1Norm Q ≤ betaConst r * (Fintype.card ι : ℝ) :=
    entrywiseL1Norm_le_betaConst_mul_card hr hQ
  have hmin_bound : -(betaConst r / 2) * (Fintype.card ι : ℝ) ≤
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, min (Q i j) 0 := by
    rw [hmin_sum, hoff_abs]; linarith
  have htrAQ : (A * Q).trace =
      (∑ i : ι, A i i * Q i i) + ∑ i : ι, ∑ j ∈ Finset.univ.erase i, A i j * Q i j := by
    rw [sum_diag_add_offDiag fun i j : ι ↦ A i j * Q i j, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hQji : Q j i = Q i j := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hQ.transpose_eq i) j
    simp [hQji]
  have hdiag_nonneg : 0 ≤ ∑ i : ι, A i i * Q i i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hdiag i) (hQ.diag_nonneg i)
  have hoff_le : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, min (Q i j) 0 ≤
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, A i j * Q i j := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
    rcases hoff i j (Finset.mem_erase.mp hj).1.symm with ⟨ha0, ha1⟩
    rcases le_total 0 (Q i j) with hq | hq
    · rw [min_eq_right hq]; exact mul_nonneg ha0 hq
    · rw [min_eq_left hq]; nlinarith
  linarith

/-- For every real symmetric matrix `A ∈ ℝ^{ι × ι}` with off-diagonal entries in `[0, 1]` and
nonnegative diagonal, and every integer `2 ≤ r ≤ |ι|`, the sum of the `r` smallest eigenvalues of
`A` is at least `-(β_r / 2) |ι|`. -/
theorem neg_betaConst_div_two_mul_card_le_sum_bottom_eigenvalues₀
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hoff : ∀ i j : ι, i ≠ j → 0 ≤ A i j ∧ A i j ≤ 1) (hdiag : ∀ i : ι, 0 ≤ A i i)
    {r : ℕ} (hr : 2 ≤ r) (hrn : r ≤ Fintype.card ι) :
    -(betaConst r / 2) * (Fintype.card ι : ℝ) ≤
      ∑ j : Fin r, hA.eigenvalues₀ ⟨Fintype.card ι - r + j.1, by omega⟩ := by
  rcases exists_isRankOrthogonalProjection_trace_eq_sum_bottom_eigenvalues₀ hA hrn with
    ⟨Q, hQ, htr⟩
  exact htr ▸ neg_betaConst_div_two_mul_card_le_trace hoff hdiag hr hQ

/-- `Fin n` specialization of `neg_betaConst_div_two_mul_card_le_sum_bottom_eigenvalues₀`: for a
symmetric `n × n` real matrix `A` with off-diagonal entries in `[0, 1]`, nonnegative diagonal, and
`2 ≤ r ≤ n`, the sum of the `r` smallest eigenvalues of `A` is at least `-(β_r / 2) n`. -/
theorem neg_betaConst_div_two_mul_le_sum_bottom_eigenvalues₀
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hoff : ∀ i j : Fin n, i ≠ j → 0 ≤ A i j ∧ A i j ≤ 1) (hdiag : ∀ i : Fin n, 0 ≤ A i i)
    {r : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n) :
    -(betaConst r / 2) * (n : ℝ) ≤
      ∑ j : Fin r, hA.eigenvalues₀ ⟨n - r + j.1, by rw [Fintype.card_fin]; omega⟩ := by
  simpa [Fintype.card_fin] using neg_betaConst_div_two_mul_card_le_sum_bottom_eigenvalues₀ hA hoff
    hdiag hr (by rw [Fintype.card_fin]; exact hrn)

/-- For every real symmetric matrix `A ∈ ℝ^{ι × ι}` with off-diagonal entries in `[0, 1]` and
nonnegative diagonal, and every integer `2 ≤ r ≤ |ι|`, the `(|ι| - r + 1)`-th largest eigenvalue
`μ_{|ι|-r+1}(A)` (at `0`-based index `|ι| - r`) satisfies `-(β_r / (2 r)) |ι| ≤ μ_{|ι|-r+1}(A)`. -/
theorem neg_betaConst_div_two_mul_card_le_eigenvalues₀
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hoff : ∀ i j : ι, i ≠ j → 0 ≤ A i j ∧ A i j ≤ 1) (hdiag : ∀ i : ι, 0 ≤ A i i)
    {r : ℕ} (hr : 2 ≤ r) (hrn : r ≤ Fintype.card ι) :
    -(betaConst r / (2 * (r : ℝ))) * (Fintype.card ι : ℝ) ≤
      hA.eigenvalues₀ ⟨Fintype.card ι - r, by omega⟩ := by
  have hsum := neg_betaConst_div_two_mul_card_le_sum_bottom_eigenvalues₀ hA hoff hdiag hr hrn
  have hanti : ∑ j : Fin r, hA.eigenvalues₀ ⟨Fintype.card ι - r + j.1, by omega⟩ ≤
      (r : ℝ) * hA.eigenvalues₀ ⟨Fintype.card ι - r, by omega⟩ := by
    calc
      ∑ j : Fin r, hA.eigenvalues₀ ⟨Fintype.card ι - r + j.1, by omega⟩
        ≤ ∑ _ : Fin r, hA.eigenvalues₀ ⟨Fintype.card ι - r, by omega⟩ :=
            Finset.sum_le_sum fun j _ ↦ hA.eigenvalues₀_antitone
              (show Fintype.card ι - r ≤ Fintype.card ι - r + j.1 by omega)
      _ = (r : ℝ) * hA.eigenvalues₀ ⟨Fintype.card ι - r, by omega⟩ := by simp
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hcomb := hsum.trans hanti
  rw [show -(betaConst r / (2 * (r : ℝ))) * (Fintype.card ι : ℝ) =
    (-(betaConst r / 2) * (Fintype.card ι : ℝ)) / (r : ℝ) by field_simp]
  exact (div_le_iff₀ hr_pos).mpr (by linarith)

/-- `Fin n` specialization of `neg_betaConst_div_two_mul_card_le_eigenvalues₀`: for `2 ≤ r ≤ n`,
`-(β_r / (2 r)) n ≤ μ_{n-r+1}(A)` (at `0`-based index `n - r`). -/
theorem neg_betaConst_div_two_mul_le_eigenvalues₀
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hoff : ∀ i j : Fin n, i ≠ j → 0 ≤ A i j ∧ A i j ≤ 1) (hdiag : ∀ i : Fin n, 0 ≤ A i i)
    {r : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n) :
    -(betaConst r / (2 * (r : ℝ))) * (n : ℝ) ≤
      hA.eigenvalues₀ ⟨n - r, by rw [Fintype.card_fin]; omega⟩ := by
  simpa [Fintype.card_fin] using neg_betaConst_div_two_mul_card_le_eigenvalues₀ hA hoff hdiag hr
    (by rw [Fintype.card_fin]; exact hrn)

/-! ### 3. Minimum Eigenvalue Base Case (`r = 1`, `k = 2`) -/

/-- For every nonempty real symmetric matrix `A ∈ ℝ^{ι × ι}` with off-diagonal entries in `[0, 1]`
and nonnegative diagonal, the smallest eigenvalue satisfies `-|ι| / 2 ≤ μ_{|ι|}(A)`. -/
theorem neg_card_div_two_le_min_eigenvalues₀
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hoff : ∀ i j : ι, i ≠ j → 0 ≤ A i j ∧ A i j ≤ 1) (hdiag : ∀ i : ι, 0 ≤ A i i)
    (hcard : 1 ≤ Fintype.card ι) :
    -(Fintype.card ι : ℝ) / 2 ≤ hA.eigenvalues₀ ⟨Fintype.card ι - 1, by omega⟩ := by
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let m : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, by omega⟩
  let v : EuclideanSpace ℝ ι := hA.eigenvectorBasis (e m)
  have hv_norm : ∑ i : ι, v.ofLp i ^ 2 = 1 := by
    have h1 := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal (e m) (e m)
    rw [euclidean_inner_eq_sum] at h1; simpa [sq] using h1
  have hrayleigh : ∑ i : ι, ∑ j : ι, v.ofLp i * (A i j * v.ofLp j) = hA.eigenvalues₀ m := by
    have heig := hA.mulVec_eigenvectorBasis (e m)
    have hrow : ∀ i : ι, ∑ j : ι, A i j * v.ofLp j = hA.eigenvalues (e m) * v.ofLp i := fun i ↦ by
      simpa [v, Matrix.mulVec, dotProduct] using congrFun heig i
    calc
      ∑ i : ι, ∑ j : ι, v.ofLp i * (A i j * v.ofLp j)
        = ∑ i : ι, v.ofLp i * (∑ j : ι, A i j * v.ofLp j) :=
            Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = hA.eigenvalues (e m) * ∑ i : ι, v.ofLp i ^ 2 := by
            simp_rw [hrow, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = hA.eigenvalues₀ m := by rw [hv_norm, mul_one, hA.eigenvalues_apply_equivOfCardEq m]
  let p : ι → ℝ := fun i ↦ max (v.ofLp i) 0
  let q : ι → ℝ := fun i ↦ max (-v.ofLp i) 0
  have hp0 : ∀ i, 0 ≤ p i := fun _ ↦ le_max_right _ _
  have hq0 : ∀ i, 0 ≤ q i := fun _ ↦ le_max_right _ _
  have hpq_sub : ∀ i, v.ofLp i = p i - q i := fun i ↦ by
    rcases le_total 0 (v.ofLp i) with hv0 | hv0
    · simp [p, q, max_eq_left hv0, max_eq_right (neg_nonpos.mpr hv0)]
    · simp [p, q, max_eq_right hv0, max_eq_left (neg_nonneg.mpr hv0)]
  have hpq_add : ∀ i, p i + q i = |v.ofLp i| := fun i ↦ by
    rcases le_total 0 (v.ofLp i) with hv0 | hv0
    · simp [p, q, max_eq_left hv0, max_eq_right (neg_nonpos.mpr hv0), abs_of_nonneg hv0]
    · simp [p, q, max_eq_right hv0, max_eq_left (neg_nonneg.mpr hv0), abs_of_nonpos hv0]
  have hpt : ∀ i j : ι, -(p i * q j + q i * p j) ≤ v.ofLp i * (A i j * v.ofLp j) := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; nlinarith [mul_nonneg (hdiag i) (sq_nonneg (v.ofLp i)), hp0 i, hq0 i]
    · rcases hoff i j hij with ⟨ha0, ha1⟩
      rw [hpq_sub i, hpq_sub j]
      have hpp : 0 ≤ A i j * (p i * p j + q i * q j) :=
        mul_nonneg ha0 (add_nonneg (mul_nonneg (hp0 i) (hp0 j)) (mul_nonneg (hq0 i) (hq0 j)))
      have hpq_le : A i j * (p i * q j + q i * p j) ≤ p i * q j + q i * p j := by
        simpa using mul_le_mul_of_nonneg_right ha1
          (add_nonneg (mul_nonneg (hp0 i) (hq0 j)) (mul_nonneg (hq0 i) (hp0 j)))
      linarith [show (p i - q i) * (A i j * (p j - q j)) =
        A i j * (p i * p j + q i * q j) - A i j * (p i * q j + q i * p j) by ring]
  have hsum_pq : -2 * (∑ i : ι, p i) * (∑ i : ι, q i) ≤ hA.eigenvalues₀ m := by
    rw [← hrayleigh]
    refine (le_of_eq ?_).trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j)
    simp only [neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
    ring
  have hcs : (∑ i : ι, |v.ofLp i|) ^ 2 ≤ (Fintype.card ι : ℝ) := by
    simpa [hv_norm] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ)) fun i ↦ |v.ofLp i|
  have habs_eq : ∑ i : ι, p i + ∑ i : ι, q i = ∑ i : ι, |v.ofLp i| := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hpq_add i
  have hamgm : 4 * (∑ i : ι, p i) * (∑ i : ι, q i) ≤ (∑ i : ι, |v.ofLp i|) ^ 2 := by
    rw [← habs_eq]; nlinarith [sq_nonneg (∑ i : ι, p i - ∑ i : ι, q i)]
  linarith

/-! ### 4. Complete Graph Spectrum and General Graph Eigenvalue Bound -/

private theorem eigenvalues₀_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ i = hB.eigenvalues₀ i := by
  rw [← hA.eigenvaluesInc_rev_eq_eigenvalues₀, ← hB.eigenvaluesInc_rev_eq_eigenvalues₀,
    Matrix.IsHermitian.eigenvaluesInc_congr h hA hB]

/-- On any finite vertex set `V` with `|V| ≥ 2`, the second largest adjacency eigenvalue of the
complete graph `⊤ : SimpleGraph V` (whose adjacency matrix is `J - I`) equals `-1`. -/
theorem adjEigenvalues_completeGraph_one_eq_neg_one
    {V : Type*} [Fintype V] [DecidableEq V] (hV : 2 ≤ Fintype.card V)
    [DecidableRel (⊤ : SimpleGraph V).Adj] :
    (⊤ : SimpleGraph V).adjEigenvalues ⟨1, by omega⟩ = -1 := by
  let J : Matrix V V ℝ := Matrix.vecMulVec (fun _ : V ↦ (1 : ℝ)) (fun _ : V ↦ (1 : ℝ))
  have hJ_herm : J.IsHermitian := by ext i j; simp [J, Matrix.vecMulVec_apply]
  have hJ : J.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hJ_herm, fun x ↦ ?_⟩
    have hsq : star x ⬝ᵥ J *ᵥ x = (∑ i : V, x i) ^ 2 := by
      simp [J, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul]
    exact hsq ▸ sq_nonneg _
  have hrank : J.rank ≤ 1 := by
    let col : Matrix V (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    have hJ_eq : J = col * colᵀ := by
      ext i j; simp [J, col, Matrix.mul_apply, Matrix.vecMulVec_apply]
    exact hJ_eq ▸ (Matrix.rank_mul_le_left col colᵀ).trans
      ((Matrix.rank_le_card_width col).trans_eq (Fintype.card_fin 1))
  have hJ_eig : hJ.isHermitian.eigenvalues₀ ⟨1, by omega⟩ = 0 :=
    hJ.eigenvalues₀_eq_zero_of_rank_le hrank ⟨1, by omega⟩ (by simp)
  have htop_eq : (⊤ : SimpleGraph V).adjMatrix ℝ =
      (-1 : ℝ) • (1 : Matrix V V ℝ) + (1 : ℝ) • J := by
    ext i j
    by_cases hij : i = j <;> simp [J, SimpleGraph.adjMatrix_apply, Matrix.vecMulVec_apply, hij]
  let hAff := hJ.isHermitian.smul_one_add_smul_real (-1) 1
  rw [SimpleGraph.adjEigenvalues_def,
    eigenvalues₀_congr htop_eq (SimpleGraph.isHermitian_adjMatrix_real _) hAff,
    ← hAff.eigenvaluesInc_rev_eq_eigenvalues₀,
    hJ.isHermitian.eigenvaluesInc_smul_one_add_real_of_nonneg (-1) zero_le_one hAff,
    hJ.isHermitian.eigenvaluesInc_rev_eq_eigenvalues₀, hJ_eig]
  ring

private theorem adjMatrix_add_compl_eq_top {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] [DecidableRel (⊤ : SimpleGraph V).Adj] :
    G.adjMatrix ℝ + Gᶜ.adjMatrix ℝ = (⊤ : SimpleGraph V).adjMatrix ℝ := by
  classical
  ext i j
  by_cases hij : i = j <;> by_cases hadj : G.Adj i j <;>
    simp [SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj, hij, hadj]

private theorem adjMatrix_offDiag_bounds {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    (i j : V) (_ : i ≠ j) :
    0 ≤ H.adjMatrix ℝ i j ∧ H.adjMatrix ℝ i j ≤ 1 := by
  by_cases h : H.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]

private theorem adjMatrix_diag_nonneg {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    (i : V) : 0 ≤ H.adjMatrix ℝ i i := by
  simp [SimpleGraph.adjMatrix_apply]

/-- Classical sharp bound on the second adjacency eigenvalue (`k = 2`): for every simple graph `G`
on `|V| ≥ 2` vertices, `λ_2(G) ≤ |V| / 2 - 1`. -/
theorem adjEigenvalues_two_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) :
    G.adjEigenvalues ⟨1, by omega⟩ ≤ (Fintype.card V : ℝ) / 2 - 1 := by
  classical
  let hG := G.isHermitian_adjMatrix_real
  let hGc := Gᶜ.isHermitian_adjMatrix_real
  have hweyl := hG.le_eigenvalues₀_add hGc (i := ⟨1, by omega⟩)
    (j := ⟨Fintype.card V - 1, by omega⟩) (k := ⟨1, by omega⟩) (by dsimp; omega)
  have htop : (hG.add hGc).eigenvalues₀ ⟨1, by omega⟩ = -1 := by
    rw [eigenvalues₀_congr (adjMatrix_add_compl_eq_top G) (hG.add hGc)
      (SimpleGraph.isHermitian_adjMatrix_real _), ← SimpleGraph.adjEigenvalues_def,
      adjEigenvalues_completeGraph_one_eq_neg_one hV]
  have hmin := neg_card_div_two_le_min_eigenvalues₀ hGc (adjMatrix_offDiag_bounds Gᶜ)
    (adjMatrix_diag_nonneg Gᶜ) (by omega)
  rw [SimpleGraph.adjEigenvalues_def]; linarith

/-- For every integer `k ≥ 2` and every finite simple graph `G` on `|V| ≥ k` vertices, the `k`-th
largest adjacency eigenvalue satisfies `λ_k(G) ≤ α_k |V| - 1`, where
`α_k = ((k - 2) √(k + 1) + 2) / (2 k (k - 1))`. -/
theorem adjEigenvalues_le_alphaConst_mul_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (hn : k ≤ Fintype.card V) :
    G.adjEigenvalues ⟨k - 1, by omega⟩ ≤ alphaConst k * (Fintype.card V : ℝ) - 1 := by
  by_cases hk2 : k = 2
  · subst hk2; have h2 := adjEigenvalues_two_le G hn; rw [alphaConst_two]; linarith
  · classical
    let r : ℕ := k - 1
    have hr : 2 ≤ r := by omega
    have hrn : r ≤ Fintype.card V := by omega
    let hG := G.isHermitian_adjMatrix_real
    let hGc := Gᶜ.isHermitian_adjMatrix_real
    have hweyl := hG.le_eigenvalues₀_add hGc (i := ⟨k - 1, by omega⟩)
      (j := ⟨Fintype.card V - r, by omega⟩) (k := ⟨1, by omega⟩) (by dsimp [r]; omega)
    have htop : (hG.add hGc).eigenvalues₀ ⟨1, by omega⟩ = -1 := by
      rw [eigenvalues₀_congr (adjMatrix_add_compl_eq_top G) (hG.add hGc)
        (SimpleGraph.isHermitian_adjMatrix_real _), ← SimpleGraph.adjEigenvalues_def,
        adjEigenvalues_completeGraph_one_eq_neg_one (by omega)]
    have hbot := neg_betaConst_div_two_mul_card_le_eigenvalues₀ hGc
      (adjMatrix_offDiag_bounds Gᶜ) (adjMatrix_diag_nonneg Gᶜ) hr hrn
    have hcast : (r : ℝ) = (k : ℝ) - 1 := by
      simpa [r] using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ k)
    have hcoeff : betaConst r / (2 * (r : ℝ)) = alphaConst k :=
      hcast ▸ betaConst_pred_div_eq_alphaConst hk
    rw [hcoeff] at hbot; rw [SimpleGraph.adjEigenvalues_def]; linarith

/-- `Fin n` specialization of `adjEigenvalues_le_alphaConst_mul_sub_one`: for `2 ≤ k ≤ n` and every
`G : SimpleGraph (Fin n)`, `λ_k(G) ≤ α_k n - 1`. -/
theorem adjEigenvalues_fin_le_alphaConst_mul_sub_one {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.adjEigenvalues ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ ≤ alphaConst k * (n : ℝ) - 1 := by
  simpa [Fintype.card_fin] using
    adjEigenvalues_le_alphaConst_mul_sub_one G hk (by rw [Fintype.card_fin]; exact hn)

private theorem mem_nikiforovSet_le_alphaConst {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx : x ∈ nikiforovSet k) :
    x ≤ alphaConst k := by
  rw [nikiforovSet_def] at hx
  rcases hx with ⟨n, hn, _, G, rfl⟩
  have hbound := @adjEigenvalues_fin_le_alphaConst_mul_sub_one n k hk hn G (Classical.decRel G.Adj)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by have : 2 ≤ n := le_trans hk hn; positivity
  exact (div_le_iff₀ hn_pos).mpr (by linarith)

/-- For every `k ≥ 2`, Nikiforov's normalized eigenvalue set `nikiforovSet k` is bounded above. -/
theorem bddAbove_nikiforovSet {k : ℕ} (hk : 2 ≤ k) : BddAbove (nikiforovSet k) :=
  ⟨alphaConst k, fun _ hx ↦ mem_nikiforovSet_le_alphaConst hk hx⟩

/-- For every `k ≥ 2`, Nikiforov's extremal constant satisfies `c_k ≤ α_k`. -/
theorem nikiforovConst_le_alphaConst {k : ℕ} (hk : 2 ≤ k) :
    nikiforovConst k ≤ alphaConst k := by
  rw [nikiforovConst_def]
  exact csSup_le (nikiforovSet_nonempty (by omega)) fun _ hx ↦ mem_nikiforovSet_le_alphaConst hk hx

/-- Specialization at `k = 3` recovering Tang's bound `λ_3(G) ≤ |V| / 3 - 1` for every simple graph
`G` on `|V| ≥ 3` vertices. -/
theorem adjEigenvalues_three_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 3 ≤ Fintype.card V) :
    G.adjEigenvalues ⟨2, by omega⟩ ≤ (Fintype.card V : ℝ) / 3 - 1 := by
  have h := adjEigenvalues_le_alphaConst_mul_sub_one G (k := 3) (by omega) hV
  rw [alphaConst_three] at h; linarith

/-- Specialization at `k = 3` giving `c_3 ≤ 1 / 3`. -/
theorem nikiforovConst_three_le : nikiforovConst 3 ≤ 1 / 3 :=
  (nikiforovConst_le_alphaConst (by omega)).trans_eq alphaConst_three

/-! ### 5. Comparison with Nikiforov's Universal `1 / (2 √(k - 1))` Bound -/

/-- At the boundary `k = 2`, `α_2 = 1 / 2` coincides with Nikiforov's universal coefficient
`1 / (2 √(2 - 1))`. -/
theorem alphaConst_two_eq_nikiforovUniversalBound :
    alphaConst 2 = 1 / (2 * Real.sqrt ((2 : ℝ) - 1)) := by
  rw [alphaConst_two]; norm_num

/-- For every `k ≥ 3`, `α_k` strictly improves Nikiforov's universal bound `1 / (2 √(k - 1))`:
`α_k < 1 / (2 √(k - 1))`. -/
theorem alphaConst_lt_nikiforovUniversalBound {k : ℕ} (hk : 3 ≤ k) :
    alphaConst k < 1 / (2 * Real.sqrt ((k : ℝ) - 1)) := by
  rw [alphaConst_def]
  have hx3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set x : ℝ := (k : ℝ)
  set u : ℝ := Real.sqrt (x - 1)
  set v : ℝ := Real.sqrt (x + 1)
  have hu_sq : u ^ 2 = x - 1 := Real.sq_sqrt (by linarith)
  have hv_sq : v ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hv_nonneg : 0 ≤ v := Real.sqrt_nonneg _
  have hu_gt_one : 1 < u := by nlinarith
  have hdiff : (x * u - 2) ^ 2 - ((x - 2) * v) ^ 2 = 2 * x * (u - 1) ^ 2 := by
    linear_combination (x ^ 2 - 2 * x) * hu_sq - (x - 2) ^ 2 * hv_sq
  have hsq_lt : ((x - 2) * v) ^ 2 < (x * u - 2) ^ 2 := by
    have hpos : 0 < 2 * x * (u - 1) ^ 2 := mul_pos (by linarith) (sq_pos_of_pos (by linarith))
    linarith
  have hnum_lt : (x - 2) * v + 2 < x * u := by
    have h1 : 0 ≤ (x - 2) * v := mul_nonneg (by linarith) hv_nonneg
    have h2 : 0 < x * u - 2 := by nlinarith
    by_contra! hle; nlinarith
  have hden_pos : 0 < 2 * x * (x - 1) := by nlinarith
  have hrhs_eq : 1 / (2 * u) = (x * u) / (2 * x * (x - 1)) := by
    have hx0 : x ≠ 0 := by linarith
    have hxm1 : x - 1 ≠ 0 := by linarith
    have hu0 : u ≠ 0 := hu_pos.ne'
    field_simp; nlinarith [hu_sq]
  exact hrhs_eq ▸ div_lt_div_of_pos_right hnum_lt hden_pos

/-- For every `k ≥ 2`, `α_k ≤ 1 / (2 √(k - 1))`. -/
theorem alphaConst_le_nikiforovUniversalBound {k : ℕ} (hk : 2 ≤ k) :
    alphaConst k ≤ 1 / (2 * Real.sqrt ((k : ℝ) - 1)) := by
  by_cases hk2 : k = 2
  · exact hk2 ▸ alphaConst_two_eq_nikiforovUniversalBound.le
  · exact (alphaConst_lt_nikiforovUniversalBound (by omega)).le

end Papers.arxiv_2603_28738
