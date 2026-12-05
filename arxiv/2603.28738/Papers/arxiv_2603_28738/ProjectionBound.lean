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

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Papers.arxiv_2603_28738.Defs
public import Papers.arxiv_2603_28738.PositiveKernels
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Entrywise `ℓ₁` Upper Bound for Rank-`r` Orthogonal Projections

This module proves the sharp entrywise `ℓ₁` bound `‖Q‖₁ ≤ β_r n` for rank-`r` orthogonal
projections `Q ∈ ℝ^{n × n}` (`r ≥ 2`), where `β_r = (r + √(r + 2)) / (1 + √(r + 2))`, following
Varun Sivashankar, *Upper bound on the $k$-th eigenvalue of a graph* (`arXiv:2603.28738v1`).

The proof factors `Q = B Bᵀ` with `Bᵀ B = I_r`, expresses the rows of `B` in polar form `c_i u_i`
with `u_i ∈ S^{r-1}`, bounds `C^2 + r X^2 ≤ r n` via the traceless matrix embedding `φ(u)`, and
combines spherical positive semidefiniteness of `f_4^r` with an explicit quartic polynomial
majorant `a_r + b_r f_2^r(t) - γ_r f_4^r(t) ≥ |t|` on `[-1, 1]` whose gap `H(t)` vanishes at `1`
and to second order at `1 / √(r + 2)`. Concrete rank-`r` witnesses for all `r ≤ n` and the exact
equality case `r = 2, n = 3 = binom(2 + 1, 2)` (`Q = I_3 - (1 / 3) J_3`, `‖Q‖₁ = 4 = β_2 · 3`)
are also established.

## Main declarations

* `Papers.arxiv_2603_28738.isRankOrthogonalProjection_of_orthonormal_factor`,
  `Papers.arxiv_2603_28738.IsRankOrthogonalProjection.exists_orthonormal_factor`,
  `Papers.arxiv_2603_28738.isRankOrthogonalProjection_iff_exists_orthonormal_factor`:
  characterization of rank-`r` orthogonal projections as `Q = B Bᵀ` with `Bᵀ B = I_r`.
* `Papers.arxiv_2603_28738.IsRankOrthogonalProjection.trace_eq`,
  `Papers.arxiv_2603_28738.IsRankOrthogonalProjection.diag_nonneg`,
  `Papers.arxiv_2603_28738.IsRankOrthogonalProjection.card_ge`,
  `Papers.arxiv_2603_28738.IsRankOrthogonalProjection.exists_row_polar_model`:
  trace `tr(Q) = r`, diagonal nonnegativity, `r ≤ |ι|`, and spherical row polar model.
* `Papers.arxiv_2603_28738.sq_sum_add_mul_frobenius_sq_le`,
  `Papers.arxiv_2603_28738.entrywiseL1Norm_le_of_majorant`:
  frame Cauchy-Schwarz bound `C^2 + r X^2 ≤ r |ι|` and abstract majorant reduction `‖Q‖₁ ≤ a r |ι|`.
* `Papers.arxiv_2603_28738.majorantGap`, `Papers.arxiv_2603_28738.majorantGap_eq_factored`,
  `Papers.arxiv_2603_28738.abs_le_scalar_majorant`,
  `Papers.arxiv_2603_28738.bCoeff_le_mul_aCoeff`,
  `Papers.arxiv_2603_28738.eq_coeff_of_majorantGap_conditions`:
  quartic scalar majorant, `b_r ≤ r a_r`, and uniqueness from vanishing at `1` and `1 / s`.
* `Papers.arxiv_2603_28738.entrywiseL1Norm_le_betaConst_mul_card`,
  `Papers.arxiv_2603_28738.entrywiseL1Norm_le_betaConst_mul`,
  `Papers.arxiv_2603_28738.exists_isRankOrthogonalProjection_fin`,
  `Papers.arxiv_2603_28738.centeredProjection3`,
  `Papers.arxiv_2603_28738.entrywiseL1Norm_centeredProjection3_eq_betaConst_mul`:
  main `ℓ₁` bound `‖Q‖₁ ≤ β_r n`, existence for `r ≤ n`, and exact equality at `r = 2, n = 3`.

## Source correspondence

* `main.tex` lines 228-247 & 447-456,
  `\label{eq:projection-model}` (`IsRankOrthogonalProjection.exists_orthonormal_factor`,
  `IsRankOrthogonalProjection.trace_eq`, `IsRankOrthogonalProjection.exists_row_polar_model`)
* `main.tex` lines 266-294, `\label{lem:CS-ineq}`
  (`sq_sum_add_mul_frobenius_sq_le`)
* `main.tex` lines 304-346, `\label{lem:abstract-majorant}`
  (`entrywiseL1Norm_le_of_majorant`)
* `main.tex` lines 352-405, `\label{lem:scalar-majorant}`
  (`majorantGap`, `majorantGap_eq_factored`, `abs_le_scalar_majorant`, `mul_aCoeff_sub_bCoeff_eq`,
  `bCoeff_le_mul_aCoeff`)
* `main.tex` lines 409-420, completion of `\label{thm:l1-proj}`
  (`entrywiseL1Norm_le_betaConst_mul_card`, `entrywiseL1Norm_le_betaConst_mul`)
* `main.tex` lines 582-584, `\label{motivation}`
  (`majorantGap_one`, `majorantGap_one_div_sParam`, `deriv_majorantGap_one_div_sParam`,
  `eq_coeff_of_majorantGap_conditions`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_28738

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Orthonormal Factorization, Trace, and Spherical Row Model -/

private theorem euclidean_inner_eq_sum {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι) :
    inner ℝ u v = ∑ i : ι, u.ofLp i * v.ofLp i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

/-- If `B ∈ ℝ^{ι × r}` has orthonormal columns (`Bᵀ B = I_r`), then `Q = B Bᵀ` is a rank-`r`
orthogonal projection. -/
theorem isRankOrthogonalProjection_of_orthonormal_factor {ι : Type*} [Fintype ι]
    {r : ℕ} {Q : Matrix ι ι ℝ} (B : Matrix ι (Fin r) ℝ)
    (hBTB : Bᵀ * B = 1) (hBBT : B * Bᵀ = Q) :
    IsRankOrthogonalProjection r Q := by
  classical
  subst hBBT
  rw [isRankOrthogonalProjection_iff]
  refine ⟨?_, ?_, le_antisymm ?_ ?_⟩
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc B, hBTB, Matrix.mul_one]
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  · exact (Matrix.rank_mul_le_left B Bᵀ).trans
      ((Matrix.rank_le_card_width B).trans_eq (Fintype.card_fin r))
  · have h1 : Bᵀ * (B * Bᵀ) * B = (1 : Matrix (Fin r) (Fin r) ℝ) := by
      calc
        Bᵀ * (B * Bᵀ) * B = (Bᵀ * B) * (Bᵀ * B) := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hBTB, mul_one]
    calc
      r = Fintype.card (Fin r) := (Fintype.card_fin r).symm
      _ = (1 : Matrix (Fin r) (Fin r) ℝ).rank := Matrix.rank_one.symm
      _ = (Bᵀ * (B * Bᵀ) * B).rank := by rw [h1]
      _ ≤ (Bᵀ * (B * Bᵀ)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (B * Bᵀ).rank := Matrix.rank_mul_le_right _ _

/-- Every rank-`r` orthogonal projection `Q ∈ ℝ^{ι × ι}` factors as `Q = B Bᵀ` for some matrix
`B ∈ ℝ^{ι × r}` with orthonormal columns `Bᵀ B = I_r`. -/
theorem IsRankOrthogonalProjection.exists_orthonormal_factor {ι : Type*} [Fintype ι]
    {r : ℕ} {Q : Matrix ι ι ℝ} (hQ : IsRankOrthogonalProjection r Q) :
    ∃ B : Matrix ι (Fin r) ℝ, Bᵀ * B = 1 ∧ B * Bᵀ = Q := by
  classical
  let K : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range Q.toEuclideanLin
  have hfin : Module.finrank ℝ K = r := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin Q, hQ.rank_eq]
  let b : OrthonormalBasis (Fin r) ℝ K := (stdOrthonormalBasis ℝ K).reindex (finCongr hfin)
  let B : Matrix ι (Fin r) ℝ := Matrix.of fun i a ↦ ((b a : K) : EuclideanSpace ℝ ι).ofLp i
  have h_toLin : ∀ (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (k : ι),
      (A.toEuclideanLin x).ofLp k = ∑ l : ι, A k l * x.ofLp l := fun A x k ↦ by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
  refine ⟨B, ?_, ?_⟩
  · ext a c
    have horth := orthonormal_iff_ite.mp b.orthonormal a c
    rw [Submodule.coe_inner, euclidean_inner_eq_sum] at horth
    simpa [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using horth
  · ext i j
    have hself : ∀ a : Fin r,
        Q.toEuclideanLin ((b a : K) : EuclideanSpace ℝ ι) = ((b a : K) : EuclideanSpace ℝ ι) := by
      intro a
      rcases (b a).2 with ⟨w, hw⟩
      rw [← hw]
      have hmul : Q.toEuclideanLin (Q.toEuclideanLin w) = (Q * Q).toEuclideanLin w := by
        ext k
        simp only [h_toLin, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmul, hQ.mul_self]
    have hsymm : ∀ u x : EuclideanSpace ℝ ι,
        inner ℝ u (Q.toEuclideanLin x) = inner ℝ (Q.toEuclideanLin u) x := fun u x ↦ by
      simp only [euclidean_inner_eq_sum, h_toLin, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hQkl : Q k l = Q l k := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hQ.transpose_eq l) k
      rw [hQkl]; ring
    let ej : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pi.single j (1 : ℝ))
    let y : K := ⟨Q.toEuclideanLin ej, LinearMap.mem_range_self _ ej⟩
    let ev : K →ₗ[ℝ] ℝ :=
      { toFun := fun z ↦ (z : EuclideanSpace ℝ ι).ofLp i
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
    have hrepr := congrArg ev (b.sum_repr' y)
    simp only [map_sum, map_smul, smul_eq_mul, Submodule.coe_inner] at hrepr
    change ∑ a : Fin r, inner ℝ ((b a : K) : EuclideanSpace ℝ ι) (Q.toEuclideanLin ej) *
      ((b a : K) : EuclideanSpace ℝ ι).ofLp i = (Q.toEuclideanLin ej).ofLp i at hrepr
    have hej_inner : ∀ u : EuclideanSpace ℝ ι, inner ℝ u ej = u.ofLp j := fun u ↦ by
      simp [ej, euclidean_inner_eq_sum]
    have hQej : (Q.toEuclideanLin ej).ofLp i = Q i j := by simp [ej, h_toLin]
    rw [hQej] at hrepr
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ← hrepr]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hsymm _ ej, hself a, hej_inner]; ring

/-- A square matrix `Q ∈ ℝ^{ι × ι}` is a rank-`r` orthogonal projection if and only if `Q = B Bᵀ`
for some `B ∈ ℝ^{ι × r}` satisfying `Bᵀ B = I_r`. -/
theorem isRankOrthogonalProjection_iff_exists_orthonormal_factor {ι : Type*} [Fintype ι]
    {r : ℕ} {Q : Matrix ι ι ℝ} :
    IsRankOrthogonalProjection r Q ↔
      ∃ B : Matrix ι (Fin r) ℝ, Bᵀ * B = 1 ∧ B * Bᵀ = Q :=
  ⟨IsRankOrthogonalProjection.exists_orthonormal_factor,
    fun ⟨B, hBTB, hBBT⟩ ↦ isRankOrthogonalProjection_of_orthonormal_factor B hBTB hBBT⟩

/-- Every rank-`r` orthogonal projection `Q` has trace `tr(Q) = r`. -/
theorem IsRankOrthogonalProjection.trace_eq {ι : Type*} [Fintype ι]
    {r : ℕ} {Q : Matrix ι ι ℝ} (hQ : IsRankOrthogonalProjection r Q) :
    Q.trace = (r : ℝ) := by
  rcases hQ.exists_orthonormal_factor with ⟨B, hBTB, rfl⟩
  rw [Matrix.trace_mul_comm, hBTB, Matrix.trace_one, Fintype.card_fin]

/-- Every diagonal entry of a rank-`r` orthogonal projection is nonnegative. -/
theorem IsRankOrthogonalProjection.diag_nonneg {ι : Type*} [Fintype ι]
    {r : ℕ} {Q : Matrix ι ι ℝ} (hQ : IsRankOrthogonalProjection r Q) (i : ι) :
    0 ≤ Q i i := by
  rcases hQ.exists_orthonormal_factor with ⟨B, _, rfl⟩
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun a _ ↦ by rw [Matrix.transpose_apply]; exact mul_self_nonneg (B i a)

/-- If `Q ∈ ℝ^{ι × ι}` is a rank-`r` orthogonal projection, then `r ≤ Fintype.card ι`. -/
theorem IsRankOrthogonalProjection.card_ge {ι : Type*} [Fintype ι]
    {r : ℕ} {Q : Matrix ι ι ℝ} (hQ : IsRankOrthogonalProjection r Q) :
    r ≤ Fintype.card ι := by
  classical
  rw [← hQ.rank_eq]
  exact Matrix.rank_le_card_width Q

/-- Polar row decomposition of a rank-`r` orthogonal projection (`r ≥ 1`): there exist nonnegative
weights `c : ι → ℝ` and unit vectors `u : ι → S^{r-1}` such that `∑_i c_i^2 u_i u_iᵀ = I_r` and
`Q_{ij} = c_i c_j ⟪u_i, u_j⟫_ℝ` for all `i, j : ι`. -/
theorem IsRankOrthogonalProjection.exists_row_polar_model {ι : Type*} [Fintype ι]
    {r : ℕ} (hr : 1 ≤ r) {Q : Matrix ι ι ℝ} (hQ : IsRankOrthogonalProjection r Q) :
    ∃ (c : ι → ℝ) (u : ι → EuclideanSpace ℝ (Fin r)),
      (∀ i, 0 ≤ c i) ∧ (∀ i, ‖u i‖ = 1) ∧
      (∑ i : ι, (c i ^ 2) • Matrix.vecMulVec (u i).ofLp (u i).ofLp =
        (1 : Matrix (Fin r) (Fin r) ℝ)) ∧
      (∀ i j : ι, Q i j = c i * c j * inner ℝ (u i) (u j)) := by
  rcases hQ.exists_orthonormal_factor with ⟨B, hBTB, hBBT⟩
  let x : ι → EuclideanSpace ℝ (Fin r) := fun i ↦ WithLp.toLp 2 (B i)
  let c : ι → ℝ := fun i ↦ ‖x i‖
  let u₀ : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let u : ι → EuclideanSpace ℝ (Fin r) := fun i ↦ if x i = 0 then u₀ else (c i)⁻¹ • x i
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀]
  have hx_eq : ∀ i : ι, c i • u i = x i := fun i ↦ by
    by_cases hxi : x i = 0
    · simp [c, u, hxi]
    · have hci : c i ≠ 0 := norm_ne_zero_iff.mpr hxi
      simp [u, hxi, smul_smul, mul_inv_cancel₀ hci]
  refine ⟨c, u, fun i ↦ norm_nonneg (x i), fun i ↦ ?_, ?_, fun i j ↦ ?_⟩
  · by_cases hxi : x i = 0
    · simp [u, hxi, hu₀]
    · have hci : 0 < c i := norm_pos_iff.mpr hxi
      simp only [u, hxi, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hci]
      exact inv_mul_cancel₀ hci.ne'
  · ext a d
    have hsum : (∑ i : ι, (c i ^ 2) • Matrix.vecMulVec (u i).ofLp (u i).ofLp) a d =
        ∑ i : ι, B i a * B i d := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hxa := congrFun (congrArg WithLp.ofLp (hx_eq i)) a
      have hxd := congrFun (congrArg WithLp.ofLp (hx_eq i)) d
      simp only [PiLp.smul_apply, smul_eq_mul, x] at hxa hxd
      rw [← hxa, ← hxd]; ring
    rw [hsum]
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hBTB a) d
  · have hinner : c i * c j * inner ℝ (u i) (u j) = inner ℝ (x i) (x j) := by
      rw [← hx_eq i, ← hx_eq j, real_inner_smul_left, real_inner_smul_right]; ring
    rw [hinner, euclidean_inner_eq_sum, ← hBBT, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [x, Matrix.transpose_apply]

/-! ### 2. Frame Cauchy-Schwarz Inequality for the Quadratic Embedding -/

private theorem frobenius_norm_sq_sum_smul_phiMap {ι : Type*} [Fintype ι] {r : ℕ} (hr : 1 ≤ r)
    {u : ι → EuclideanSpace ℝ (Fin r)} (hu : ∀ i, ‖u i‖ = 1) (c : ι → ℝ) :
    ‖∑ i : ι, c i • phiMap r (u i)‖ ^ 2 =
      ∑ i : ι, ∑ j : ι, c i * c j * f2Kernel r (inner ℝ (u i) (u j)) := by
  have hsmul : ∀ (a b : ℝ) (A B : Matrix (Fin r) (Fin r) ℝ),
      ⟪a • A, b • B⟫_ℝ = a * b * ⟪A, B⟫_ℝ := fun a b A B ↦ by
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [sq, ← real_inner_self_eq_norm_mul_norm, inner_sum]
  simp only [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsmul, frobenius_phiMap_eq_f2Kernel_of_norm_eq_one hr (hu j) (hu i),
    real_inner_comm (u j) (u i)]
  ring

/-- For unit vectors `u : ι → S^{r-1}` (`r ≥ 2`) and weights `c : ι → ℝ` satisfying the tight-frame
identity `∑_i c_i^2 u_i u_iᵀ = I_r`, one has
`(∑_i c_i)^2 + r ‖∑_i c_i φ(u_i)‖_F^2 ≤ r |ι|`. -/
theorem sq_sum_add_mul_frobenius_sq_le {ι : Type*} [Fintype ι] {r : ℕ} (hr : 2 ≤ r)
    {u : ι → EuclideanSpace ℝ (Fin r)} (hu : ∀ i, ‖u i‖ = 1) (c : ι → ℝ)
    (hframe : ∑ i : ι, (c i ^ 2) • Matrix.vecMulVec (u i).ofLp (u i).ofLp = 1) :
    (∑ i : ι, c i) ^ 2 + (r : ℝ) * ‖∑ i : ι, c i • phiMap r (u i)‖ ^ 2 ≤
      (r : ℝ) * (Fintype.card ι : ℝ) := by
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hC2 : (∑ i : ι, c i) ^ 2 = ∑ i : ι, ∑ j : ι, c i * c j := by
    rw [sq, Finset.sum_mul]; simp only [Finset.mul_sum]
  have hcombine : (∑ i : ι, c i) ^ 2 + (r : ℝ) * ‖∑ i : ι, c i • phiMap r (u i)‖ ^ 2 =
      (r : ℝ) * ∑ i : ι, ∑ j : ι, c i * c j * inner ℝ (u i) (u j) ^ 2 := by
    rw [hC2, frobenius_norm_sq_sum_smul_phiMap (by omega) hu c, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [f2Kernel_apply]; field_simp; ring
  have hcs : ∑ i : ι, ∑ j : ι, c i * c j * inner ℝ (u i) (u j) ^ 2 ≤
      ∑ i : ι, ∑ j : ι, c j ^ 2 * inner ℝ (u i) (u j) ^ 2 := by
    have hhalf : ∑ i : ι, ∑ j : ι, c i * c j * inner ℝ (u i) (u j) ^ 2 ≤
        ∑ i : ι, ∑ j : ι, ((c i ^ 2 + c j ^ 2) / 2) * inner ℝ (u i) (u j) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (by linarith [two_mul_le_add_sq (c i) (c j)]) (sq_nonneg _)
    have hsym : ∑ i : ι, ∑ j : ι, c i ^ 2 * inner ℝ (u i) (u j) ^ 2 =
        ∑ i : ι, ∑ j : ι, c j ^ 2 * inner ℝ (u i) (u j) ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        rw [real_inner_comm (u j) (u i)]
    have hsplit : ∑ i : ι, ∑ j : ι, ((c i ^ 2 + c j ^ 2) / 2) * inner ℝ (u i) (u j) ^ 2 =
        (∑ i : ι, ∑ j : ι, c i ^ 2 * inner ℝ (u i) (u j) ^ 2 +
          ∑ i : ι, ∑ j : ι, c j ^ 2 * inner ℝ (u i) (u j) ^ 2) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have htr_eval : ∑ i : ι, ∑ j : ι, c j ^ 2 * inner ℝ (u i) (u j) ^ 2 = (Fintype.card ι : ℝ) := by
    have hrow : ∀ i : ι, ∑ j : ι, c j ^ 2 * inner ℝ (u i) (u j) ^ 2 = 1 := fun i ↦ by
      have hterm : ∀ j : ι, c j ^ 2 * inner ℝ (u i) (u j) ^ 2 =
          (Matrix.vecMulVec (u i).ofLp (u i).ofLp *
            ((c j ^ 2) • Matrix.vecMulVec (u j).ofLp (u j).ofLp)).trace := fun j ↦ by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, smul_eq_mul, euclidean_inner_eq_sum, sq, Finset.sum_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hterm, ← Matrix.trace_sum, ← Finset.mul_sum, hframe, mul_one]
      have hnorm_sq : ∑ a : Fin r, (u i).ofLp a * (u i).ofLp a = 1 := by
        have h1 := real_inner_self_eq_norm_sq (u i)
        rwa [euclidean_inner_eq_sum, hu i, one_pow] at h1
      simpa [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply] using hnorm_sq
    simp [hrow]
  rw [hcombine]
  exact mul_le_mul_of_nonneg_left (hcs.trans_eq htr_eval) (by positivity)

/-! ### 3. Abstract Polynomial Majorant Bound -/

private theorem nonneg_of_majorant {r : ℕ} (hr : 2 ≤ r) {a b γ : ℝ}
    (hmaj : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |t| ≤ a + b * f2Kernel r t - γ * f4Kernel r t)
    (hγ : 0 ≤ γ) : 0 ≤ a := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (r : ℝ) ≠ 0 := by linarith
  have hrp2 : (0 : ℝ) < (r : ℝ) + 2 := by linarith
  have hrm1 : (0 : ℝ) ≤ (r : ℝ) - 1 := by linarith
  have h0 := hmaj 0 ⟨by norm_num, by norm_num⟩
  have h1 := hmaj 1 ⟨by norm_num, by norm_num⟩
  rw [abs_zero] at h0; rw [abs_one] at h1
  have hcomb : 1 ≤ ((r : ℝ) - 1) * (a + b * f2Kernel r 0 - γ * f4Kernel r 0) +
      (a + b * f2Kernel r 1 - γ * f4Kernel r 1) := by nlinarith
  have hid : ((r : ℝ) - 1) * (a + b * f2Kernel r 0 - γ * f4Kernel r 0) +
        (a + b * f2Kernel r 1 - γ * f4Kernel r 1) =
      (r : ℝ) * a - γ * ((r : ℝ) - 1) / ((r : ℝ) + 2) := by
    rw [f2Kernel_apply, f2Kernel_apply, f4Kernel_apply, f4Kernel_apply]; field_simp; ring
  rw [hid] at hcomb
  have hγ_term : 0 ≤ γ * ((r : ℝ) - 1) / ((r : ℝ) + 2) :=
    div_nonneg (mul_nonneg hγ hrm1) hrp2.le
  by_contra! ha
  linarith [mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ r by positivity) ha.le]

/-- If `|t| ≤ a + b f_2^r(t) - γ f_4^r(t)` for all `t ∈ [-1, 1]` with `γ ≥ 0`, `b ≤ r a`, and
`r ≥ 2`, then every rank-`r` orthogonal projection `Q ∈ ℝ^{ι × ι}` satisfies `‖Q‖₁ ≤ a r |ι|`. -/
theorem entrywiseL1Norm_le_of_majorant {ι : Type*} [Fintype ι] {r : ℕ} (hr : 2 ≤ r)
    {a b γ : ℝ}
    (hmaj : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |t| ≤ a + b * f2Kernel r t - γ * f4Kernel r t)
    (hγ : 0 ≤ γ) (hba : b ≤ (r : ℝ) * a)
    {Q : Matrix ι ι ℝ} (hQ : IsRankOrthogonalProjection r Q) :
    entrywiseL1Norm Q ≤ a * (r : ℝ) * (Fintype.card ι : ℝ) := by
  have ha : 0 ≤ a := nonneg_of_majorant hr hmaj hγ
  rcases hQ.exists_row_polar_model (by omega) with ⟨c, u, hc, hu, hframe, hQij⟩
  let C : ℝ := ∑ i : ι, c i
  let X : ℝ := ‖∑ i : ι, c i • phiMap r (u i)‖
  have hpt : ∀ i j : ι, |Q i j| ≤ c i * c j *
      (a + b * f2Kernel r (inner ℝ (u i) (u j)) - γ * f4Kernel r (inner ℝ (u i) (u j))) := by
    intro i j
    rw [hQij i j, abs_mul, abs_mul, abs_of_nonneg (hc i), abs_of_nonneg (hc j)]
    have hmem : inner ℝ (u i) (u j) ∈ Set.Icc (-1 : ℝ) 1 :=
      abs_le.mp <| (abs_real_inner_le_norm (u i) (u j)).trans_eq (by rw [hu i, hu j, mul_one])
    exact mul_le_mul_of_nonneg_left (hmaj _ hmem) (mul_nonneg (hc i) (hc j))
  have hsum_le : entrywiseL1Norm Q ≤ a * (∑ i : ι, ∑ j : ι, c i * c j) +
      b * (∑ i : ι, ∑ j : ι, c i * c j * f2Kernel r (inner ℝ (u i) (u j))) -
      γ * (∑ i : ι, ∑ j : ι, c i * c j * f4Kernel r (inner ℝ (u i) (u j))) := by
    rw [entrywiseL1Norm_def]
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j).trans_eq ?_
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hC2 : ∑ i : ι, ∑ j : ι, c i * c j = C ^ 2 := by
    symm; change (∑ i : ι, c i) ^ 2 = _; rw [sq, Finset.sum_mul]; simp only [Finset.mul_sum]
  have hX2 : ∑ i : ι, ∑ j : ι, c i * c j * f2Kernel r (inner ℝ (u i) (u j)) = X ^ 2 :=
    (frobenius_norm_sq_sum_smul_phiMap (by omega) hu c).symm
  have hf4_nonneg : 0 ≤ γ * (∑ i : ι, ∑ j : ι, c i * c j * f4Kernel r (inner ℝ (u i) (u j))) :=
    mul_nonneg hγ ((isSphericalPSD_f4Kernel hr).sum_mul_mul_nonneg hu c)
  rw [hC2, hX2] at hsum_le
  calc
    entrywiseL1Norm Q ≤ a * C ^ 2 + b * X ^ 2 := by linarith
    _ ≤ a * (C ^ 2 + (r : ℝ) * X ^ 2) := by nlinarith [sq_nonneg X]
    _ ≤ a * ((r : ℝ) * (Fintype.card ι : ℝ)) :=
      mul_le_mul_of_nonneg_left (sq_sum_add_mul_frobenius_sq_le hr hu c hframe) ha
    _ = a * (r : ℝ) * (Fintype.card ι : ℝ) := by ring

/-! ### 4. Explicit Quartic Scalar Majorant and Extremal Vanishing Conditions -/

/-- The quartic scalar majorant gap polynomial
`H(t) = a_r + b_r f_2^r(t) - γ_r f_4^r(t) - t`. -/
noncomputable def majorantGap (r : ℕ) (t : ℝ) : ℝ :=
  aCoeff r + bCoeff r * f2Kernel r t - gammaCoeff r * f4Kernel r t - t

theorem majorantGap_def (r : ℕ) (t : ℝ) :
    majorantGap r t = aCoeff r + bCoeff r * f2Kernel r t - gammaCoeff r * f4Kernel r t - t := by
  rfl

@[simp, grind =]
theorem majorantGap_apply (r : ℕ) (t : ℝ) :
    majorantGap r t = aCoeff r + bCoeff r * f2Kernel r t - gammaCoeff r * f4Kernel r t - t := by
  rfl

/-- For every `r ≥ 2` and `t ∈ ℝ`, the scalar majorant gap factors identically as
`H(t) = (1 - t) (s t - 1)^2 (s t + s + 2) / (2 (s + 1)^2)` with `s = √(r + 2)`. -/
theorem majorantGap_eq_factored {r : ℕ} (hr : 2 ≤ r) (t : ℝ) :
    majorantGap r t =
      (1 - t) * (sParam r * t - 1) ^ 2 * (sParam r * t + sParam r + 2) /
        (2 * (sParam r + 1) ^ 2) := by
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hr2 : (r : ℝ) + 2 ≠ 0 := by positivity
  have hs1 : sParam r + 1 ≠ 0 := by linarith [sParam_pos r]
  have hr_eq : (r : ℝ) = sParam r ^ 2 - 2 := by linarith [sParam_sq r]
  rw [majorantGap_apply, aCoeff_def, bCoeff_def, gammaCoeff_def, f2Kernel_apply, f4Kernel_apply]
  field_simp; rw [hr_eq]; ring

/-- The quartic kernel weight `γ_r = s^3 / (2 (s + 1)^2)` is nonnegative for all `r : ℕ`. -/
theorem gammaCoeff_nonneg (r : ℕ) : 0 ≤ gammaCoeff r := by
  rw [gammaCoeff_def]; have := sParam_pos r; positivity

/-- On `[0, 1]`, the scalar majorant gap `majorantGap r t` is nonnegative for every `r ≥ 2`. -/
theorem majorantGap_nonneg_of_mem_Icc {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ majorantGap r t := by
  rw [majorantGap_eq_factored hr t]
  have hs : 0 < sParam r := sParam_pos r
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hlin : 0 < sParam r * t + sParam r + 2 := by nlinarith
  positivity

/-- For `r ≥ 2` and every `t ∈ [-1, 1]`, `|t| ≤ a_r + b_r f_2^r(t) - γ_r f_4^r(t)`. -/
theorem abs_le_scalar_majorant {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |t| ≤ aCoeff r + bCoeff r * f2Kernel r t - gammaCoeff r * f4Kernel r t := by
  rcases le_total 0 t with ht0 | ht0
  · have hgap := majorantGap_nonneg_of_mem_Icc hr ⟨ht0, ht.2⟩
    rw [majorantGap_apply] at hgap; rw [abs_of_nonneg ht0]; linarith
  · have hneg_mem : -t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.1]⟩
    have hgap := majorantGap_nonneg_of_mem_Icc hr hneg_mem
    rw [majorantGap_apply, f2Kernel_neg, f4Kernel_neg] at hgap
    rw [abs_of_nonpos ht0]; linarith

/-- Factored algebraic identity for `r a_r - b_r` when `r ≥ 2`:
`r a_r - b_r = ((s - 2)(s + 1)(s + 3) + 2) / (2 (s + 1)^2)`. -/
theorem mul_aCoeff_sub_bCoeff_eq {r : ℕ} (hr : 2 ≤ r) :
    (r : ℝ) * aCoeff r - bCoeff r =
      ((sParam r - 2) * (sParam r + 1) * (sParam r + 3) + 2) / (2 * (sParam r + 1) ^ 2) := by
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hs1 : sParam r + 1 ≠ 0 := by linarith [sParam_pos r]
  rw [aCoeff_def, bCoeff_def]; field_simp; ring

/-- For every `r ≥ 2`, the majorant coefficients satisfy `b_r ≤ r a_r`. -/
theorem bCoeff_le_mul_aCoeff {r : ℕ} (hr : 2 ≤ r) :
    bCoeff r ≤ (r : ℝ) * aCoeff r := by
  suffices 0 ≤ (r : ℝ) * aCoeff r - bCoeff r by linarith
  rw [mul_aCoeff_sub_bCoeff_eq hr]
  have hs2 : 0 ≤ sParam r - 2 := sub_nonneg.mpr (two_le_sParam hr)
  have hs1 : 0 ≤ sParam r + 1 := by linarith
  have hs3 : 0 ≤ sParam r + 3 := by linarith
  positivity

/-- For `r ≥ 2`, `majorantGap r` vanishes at the right endpoint `t = 1`. -/
theorem majorantGap_one {r : ℕ} (hr : 2 ≤ r) : majorantGap r 1 = 0 := by
  rw [majorantGap_eq_factored hr 1]; ring

/-- For `r ≥ 2`, `majorantGap r` vanishes at the extremal equiangular inner product
`t = 1 / sParam r`. -/
theorem majorantGap_one_div_sParam {r : ℕ} (hr : 2 ≤ r) :
    majorantGap r (1 / sParam r) = 0 := by
  rw [majorantGap_eq_factored hr (1 / sParam r), mul_one_div_cancel (sParam_pos r).ne']; ring

private theorem hasDerivAt_majorantForm (r : ℕ) (a b γ t : ℝ) :
    HasDerivAt (fun x ↦ a + b * f2Kernel r x - γ * f4Kernel r x - x)
      (2 * b * t - 4 * γ * t ^ 3 - 1) t := by
  have hf2 : HasDerivAt (f2Kernel r) (2 * t) t := by
    rw [show f2Kernel r = fun x ↦ x ^ 2 - 1 / (r : ℝ) from funext (f2Kernel_apply r)]
    simpa using (hasDerivAt_pow 2 t).sub_const (1 / (r : ℝ))
  have hf4 : HasDerivAt (f4Kernel r) (4 * t ^ 3) t := by
    rw [show f4Kernel r = fun x ↦ x ^ 4 - 3 / ((r : ℝ) * ((r : ℝ) + 2)) from
      funext (f4Kernel_apply r)]
    simpa using (hasDerivAt_pow 4 t).sub_const (3 / ((r : ℝ) * ((r : ℝ) + 2)))
  convert (((hasDerivAt_const t a).add (hf2.const_mul b)).sub (hf4.const_mul γ)).sub
    (hasDerivAt_id t) using 1
  · ext x; simp
  · ring

/-- The derivative of `majorantGap r` vanishes at `t = 1 / sParam r`. -/
theorem deriv_majorantGap_one_div_sParam (r : ℕ) :
    deriv (majorantGap r) (1 / sParam r) = 0 := by
  have hmg : majorantGap r =
      fun x ↦ aCoeff r + bCoeff r * f2Kernel r x - gammaCoeff r * f4Kernel r x - x :=
    funext (majorantGap_apply r)
  rw [hmg, (hasDerivAt_majorantForm r (aCoeff r) (bCoeff r) (gammaCoeff r) (1 / sParam r)).deriv,
    bCoeff_def, gammaCoeff_def]
  have hs0 : sParam r ≠ 0 := (sParam_pos r).ne'
  have hs1 : sParam r + 1 ≠ 0 := by linarith [sParam_pos r]
  field_simp; ring

/-- For `r ≥ 2`, the three vanishing conditions `H(1) = 0`, `H(1 / s) = 0`, and `H'(1 / s) = 0`
uniquely determine the coefficients `(a, b, γ) = (a_r, b_r, γ_r)` among all polynomials of the
form `H(t) = a + b f_2^r(t) - γ f_4^r(t) - t`. -/
theorem eq_coeff_of_majorantGap_conditions {r : ℕ} (hr : 2 ≤ r) {a b γ : ℝ}
    (h1 : a + b * f2Kernel r 1 - γ * f4Kernel r 1 - 1 = 0)
    (hs : a + b * f2Kernel r (1 / sParam r) - γ * f4Kernel r (1 / sParam r) -
      1 / sParam r = 0)
    (hds : deriv (fun t ↦ a + b * f2Kernel r t - γ * f4Kernel r t - t) (1 / sParam r) = 0) :
    a = aCoeff r ∧ b = bCoeff r ∧ γ = gammaCoeff r := by
  have hs0 : sParam r ≠ 0 := (sParam_pos r).ne'
  have hs_two : 2 ≤ sParam r := two_le_sParam hr
  have hg1 := majorantGap_one hr
  have hgs := majorantGap_one_div_sParam hr
  have hgds := deriv_majorantGap_one_div_sParam r
  have hmg : majorantGap r =
      fun x ↦ aCoeff r + bCoeff r * f2Kernel r x - gammaCoeff r * f4Kernel r x - x :=
    funext (majorantGap_apply r)
  rw [majorantGap_apply] at hg1 hgs
  rw [(hasDerivAt_majorantForm r a b γ (1 / sParam r)).deriv] at hds
  rw [hmg, (hasDerivAt_majorantForm r (aCoeff r) (bCoeff r) (gammaCoeff r)
    (1 / sParam r)).deriv] at hgds
  set da : ℝ := a - aCoeff r; set db : ℝ := b - bCoeff r; set dγ : ℝ := γ - gammaCoeff r
  have eq3 : 2 * db * (1 / sParam r) - 4 * dγ * (1 / sParam r) ^ 3 = 0 := by
    simp only [db, dγ]; linarith
  have hdb : db = 2 * dγ / sParam r ^ 2 := by
    have h3 := congrArg (fun z ↦ z * sParam r ^ 3) eq3
    simp only [zero_mul] at h3
    have hmul : 2 * db * sParam r ^ 2 - 4 * dγ = 0 := by
      linear_combination (norm := (field_simp; ring)) h3
    field_simp; linarith
  have e1 : da + db * f2Kernel r 1 - dγ * f4Kernel r 1 = 0 := by simp only [da, db, dγ]; linarith
  have e2 : da + db * f2Kernel r (1 / sParam r) - dγ * f4Kernel r (1 / sParam r) = 0 := by
    simp only [da, db, dγ]; linarith
  have eq_diff : db * (f2Kernel r 1 - f2Kernel r (1 / sParam r)) -
      dγ * (f4Kernel r 1 - f4Kernel r (1 / sParam r)) = 0 := by linarith
  have hdγ_sq : dγ * (sParam r ^ 2 - 1) ^ 2 / sParam r ^ 4 = 0 := by
    rw [hdb, f2Kernel_apply, f2Kernel_apply, f4Kernel_apply, f4Kernel_apply] at eq_diff
    linear_combination (norm := (field_simp; ring)) -eq_diff
  have hs_sq_sub : sParam r ^ 2 - 1 ≠ 0 := by nlinarith
  have hdγ : dγ = 0 :=
    (mul_eq_zero.mp ((div_eq_zero_iff.mp hdγ_sq).resolve_right (pow_ne_zero 4 hs0))).resolve_right
      (pow_ne_zero 2 hs_sq_sub)
  have hdb0 : db = 0 := by simp [hdb, hdγ]
  have hda0 : da = 0 := by rw [hdb0, hdγ] at e1; linarith
  exact ⟨sub_eq_zero.mp hda0, sub_eq_zero.mp hdb0, sub_eq_zero.mp hdγ⟩

/-! ### 5. Main Rank-`r` Orthogonal Projection `ℓ₁` Bound and Sharp Witnesses -/

/-- Every rank-`r` orthogonal projection `Q ∈ ℝ^{ι × ι}` (`r ≥ 2`) satisfies
`‖Q‖₁ ≤ β_r |ι|`, where `β_r = (r + √(r + 2)) / (1 + √(r + 2))`. -/
theorem entrywiseL1Norm_le_betaConst_mul_card {ι : Type*} [Fintype ι] {r : ℕ} (hr : 2 ≤ r)
    {Q : Matrix ι ι ℝ} (hQ : IsRankOrthogonalProjection r Q) :
    entrywiseL1Norm Q ≤ betaConst r * (Fintype.card ι : ℝ) := by
  have hbound := entrywiseL1Norm_le_of_majorant hr
    (fun _ ht ↦ abs_le_scalar_majorant hr ht) (gammaCoeff_nonneg r) (bCoeff_le_mul_aCoeff hr) hQ
  rwa [aCoeff_mul_eq_betaConst (by omega)] at hbound

/-- Every rank-`r` orthogonal projection `Q ∈ ℝ^{n × n}` (`r ≥ 2`) satisfies `‖Q‖₁ ≤ β_r n`. -/
theorem entrywiseL1Norm_le_betaConst_mul {n r : ℕ} (hr : 2 ≤ r)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsRankOrthogonalProjection r Q) :
    entrywiseL1Norm Q ≤ betaConst r * (n : ℝ) := by
  simpa [Fintype.card_fin] using entrywiseL1Norm_le_betaConst_mul_card hr hQ

/-- Coordinate rank-`r` projection matrix on `Fin n` projecting onto the first `r` standard basis
coordinates (`r ≤ n`). -/
def coordProjectionFin (n r : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦ if i = j ∧ (i : ℕ) < r then 1 else 0

/-- For every `r ≤ n`, `coordProjectionFin n r` is a rank-`r` orthogonal projection on `Fin n`. -/
theorem isRankOrthogonalProjection_coordProjectionFin {n r : ℕ} (hrn : r ≤ n) :
    IsRankOrthogonalProjection r (coordProjectionFin n r) := by
  let B : Matrix (Fin n) (Fin r) ℝ :=
    Matrix.of fun (i : Fin n) (a : Fin r) ↦ if (i : ℕ) = (a : ℕ) then 1 else 0
  refine isRankOrthogonalProjection_of_orthonormal_factor B ?_ ?_
  · ext a b
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    let ia : Fin n := ⟨a.1, Nat.lt_of_lt_of_le a.2 hrn⟩
    rw [Finset.sum_eq_single ia]
    · by_cases hab : a = b
      · subst hab; simp [ia]
      · simp [ia, hab, show (a : ℕ) ≠ (b : ℕ) from fun h ↦ hab (Fin.ext h)]
    · exact fun i _ hne ↦ by simp [show (i : ℕ) ≠ (a : ℕ) from fun h ↦ hne (Fin.ext h)]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ ia))
  · ext i j
    simp only [B, coordProjectionFin, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hir : (i : ℕ) < r
      · let ai : Fin r := ⟨i.1, hir⟩
        rw [Finset.sum_eq_single ai]
        · simp [ai, hir]
        · exact fun a _ hne ↦ by simp [show (i : ℕ) ≠ (a : ℕ) from fun h ↦ hne (Fin.ext h.symm)]
        · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ ai))
      · simp only [hir, and_false, ↓reduceIte]
        exact Finset.sum_eq_zero fun a _ ↦ by simp [show (i : ℕ) ≠ (a : ℕ) by omega]
    · simp only [hij, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases hia : (i : ℕ) = (a : ℕ)
      · simp [hia, show (j : ℕ) ≠ (a : ℕ) from fun h ↦ hij (Fin.ext (hia.trans h.symm))]
      · simp [hia]

/-- Non-vacuity witness: for every `r ≤ n` (in particular every `2 ≤ r ≤ n`), the class of
rank-`r` orthogonal projections in `Matrix (Fin n) (Fin n) ℝ` is nonempty. -/
theorem exists_isRankOrthogonalProjection_fin {n r : ℕ} (hrn : r ≤ n) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, IsRankOrthogonalProjection r Q :=
  ⟨coordProjectionFin n r, isRankOrthogonalProjection_coordProjectionFin hrn⟩

/-- The `3 × 3` centered rank-`2` orthogonal projection `I_3 - (1 / 3) J_3`, corresponding to the
extremal dimension `n = binom(2 + 1, 2) = 3` at `r = 2`. -/
noncomputable def centeredProjection3 : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - (1 / 3 : ℝ) • Matrix.of fun _ _ : Fin 3 ↦ (1 : ℝ)

/-- `centeredProjection3 = I_3 - (1 / 3) J_3` is a rank-`2` orthogonal projection on `Fin 3`. -/
theorem isRankOrthogonalProjection_centeredProjection3 :
    IsRankOrthogonalProjection 2 centeredProjection3 := by
  let B : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun (i : Fin 3) (a : Fin 2) ↦
    match i, a with
    | ⟨0, _⟩, ⟨0, _⟩ => 1 / Real.sqrt 2 | ⟨0, _⟩, ⟨1, _⟩ => 1 / Real.sqrt 6
    | ⟨1, _⟩, ⟨0, _⟩ => -(1 / Real.sqrt 2) | ⟨1, _⟩, ⟨1, _⟩ => 1 / Real.sqrt 6
    | ⟨2, _⟩, ⟨0, _⟩ => 0 | ⟨2, _⟩, ⟨1, _⟩ => -(2 / Real.sqrt 6)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by positivity)
  refine isRankOrthogonalProjection_of_orthonormal_factor B ?_ ?_
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
        Fin.sum_univ_three, Fin.mk.injEq, zero_ne_one, one_ne_zero, ↓reduceIte] <;>
      ring_nf <;> simp only [inv_pow, hs2, hs6] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [B, centeredProjection3, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.mk.injEq,
        OfNat.ofNat_ne_zero, zero_ne_one, one_ne_zero, ↓reduceIte, smul_eq_mul] <;>
      ring_nf <;> simp only [inv_pow, hs2, hs6] <;> norm_num

/-- Exact evaluation `‖I_3 - (1 / 3) J_3‖₁ = 4`. -/
theorem entrywiseL1Norm_centeredProjection3 : entrywiseL1Norm centeredProjection3 = 4 := by
  rw [entrywiseL1Norm_def]
  simp only [centeredProjection3, Fin.sum_univ_three, Fin.isValue, Matrix.sub_apply,
    Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, Fin.reduceEq, ↓reduceIte, smul_eq_mul]
  norm_num

/-- At `r = 2` and `n = 3 = Nat.choose (2 + 1) 2`, the rank-`2` orthogonal projection
`I_3 - (1 / 3) J_3` achieves exact equality `‖Q‖₁ = β_2 · 3 = 4` in the `ℓ₁` projection bound. -/
theorem entrywiseL1Norm_centeredProjection3_eq_betaConst_mul :
    entrywiseL1Norm centeredProjection3 = betaConst 2 * (3 : ℝ) := by
  rw [entrywiseL1Norm_centeredProjection3, betaConst_def]; push_cast
  rw [show (2 : ℝ) + 2 = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]; norm_num

end Papers.arxiv_2603_28738
