module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ren-Cang Li, Li Wang, Mei Yang,
   "Convergence Analysis of Two Alternating Iterative Schemes for Tucker Decomposition",
   arXiv:2605.17793, https://arxiv.org/abs/2605.17793. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17793.IsolatedCluster
public import Papers.arxiv_2605_17793.TuckerModel

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Higher-Order Orthogonal Iteration (HOOI) and Convergence Analysis

Formalization of Higher-Order Orthogonal Iteration (HOOI) and its global convergence theory for
complex `m`-mode Tucker tensor approximation under standard Lean axioms (`arXiv:2605.17793`):
exact and sufficient-gain inexact Gauss–Seidel eigenspace iterations, single-mode variational and
singular-value characterizations, full-mode identity invariance and rank-one power-method
specialization, spectral gap estimates, monotone objective convergence, accumulation-point KKT
optimality, polar-aligned full-sequence convergence at isolated accumulation points, square-summable
subspace-angle and KKT-residual series, asymptotic KKT stationarity under eventual spectral gaps,
and a concrete 3-mode complex tensor witness.

## Main declarations

* `Papers.arxiv_2605_17793.IsHOOISeq`, `Papers.arxiv_2605_17793.exists_hooiSeq`,
  `Papers.arxiv_2605_17793.IsMonotoneGSStepSeq`, `Papers.arxiv_2605_17793.IsInexactHOOISeq`:
  exact HOOI iterate predicate, iterate existence from any Stiefel initialization, monotone
  Gauss–Seidel trace-step condition, and sufficient-gain inexact HOOI condition.
* `Papers.arxiv_2605_17793.isTopEigenspaceBasis_tuckerH_iff_isMax`,
  `Papers.arxiv_2605_17793.isTopEigenspaceBasis_of_dim_eq`,
  `Papers.arxiv_2605_17793.isTopEigenspaceBasis_rankOne_gsC`: single-mode maximization
  equivalence, full-mode (`k ℓ = n ℓ`) automatic optimality, and rank-one (`∀ ℓ, k ℓ = 1`)
  higher-order power-method specialization.
* `Papers.arxiv_2605_17793.eigGap`, `Papers.arxiv_2605_17793.hooiGap`,
  `Papers.arxiv_2605_17793.eigGap_le_norm`, `Papers.arxiv_2605_17793.norm_pos_of_eigGap_pos`:
  `k`-th Hermitian spectral gap and positive-semidefinite Frobenius-norm upper bound.
* `Papers.arxiv_2605_17793.hooi_monotone_convergent`,
  `Papers.arxiv_2605_17793.hooi_accumulation_hat_kkt`,
  `Papers.arxiv_2605_17793.hooi_accumulation_kkt_of_gap`,
  `Papers.arxiv_2605_17793.hooi_aligned_tendsto_of_isolated`,
  `Papers.arxiv_2605_17793.hooi_summable_sinTheta`,
  `Papers.arxiv_2605_17793.hooi_summable_residual`,
  `Papers.arxiv_2605_17793.hooi_tendsto_normalized_residual`: HOOI global convergence theorems
  (derived from their sufficient-gain inexact counterparts).

## Source correspondence

- Section `sec:HOOI` (`TDm.tex`, `arXiv:2605.17793`): `\label{ssec:HOOI}`, `\label{eq:NEPv-always}`.

## Formalization Notes

None in Section `sec:HOOI` beyond `\label{lm:isolatedconvg}` (documented in `IsolatedCluster.lean`
and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2605_17793

open Matrix
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. HOOI iteration, single-mode optimality, special cases, and inexact conditions -/

private lemma isTopEigenspaceBasis_congr {d r : ℕ} {H₁ H₂ : Matrix (Fin d) (Fin d) ℂ}
    {hH₁ : H₁.IsHermitian} {hH₂ : H₂.IsHermitian} (h : H₁ = H₂) {Q : Matrix (Fin d) (Fin r) ℂ} :
    IsTopEigenspaceBasis hH₁ Q ↔ IsTopEigenspaceBasis hH₂ Q := by
  subst h; rfl

private lemma traceMaxK_congr {d : ℕ} {H₁ H₂ : Matrix (Fin d) (Fin d) ℂ}
    {hH₁ : H₁.IsHermitian} {hH₂ : H₂.IsHermitian} (h : H₁ = H₂) (r : ℕ) :
    traceMaxK hH₁ r = traceMaxK hH₂ r := by
  subst h; rfl

private lemma sum_eigenvalues_eq_sum_eigenvalues₀ {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) :
    ∑ i : Fin d, hH.eigenvalues i =
      ∑ i : Fin d, hH.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm i) :=
  calc ∑ i : Fin d, hH.eigenvalues i
      = ∑ i : Fin (Fintype.card (Fin d)),
          hH.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))) i) :=
        (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))))
          _ _ fun _ ↦ rfl).symm
    _ = ∑ i : Fin (Fintype.card (Fin d)), hH.eigenvalues₀ i := by
        simp_rw [hH.eigenvalues_apply_equivOfCardEq]
    _ = ∑ i : Fin d, hH.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm i) :=
        Fintype.sum_equiv (finCongr (Fintype.card_fin d)) _ _ fun _ ↦ rfl

section SingleModeAndSpecialCases
variable {m : ℕ} {n k : Fin m → ℕ}

/-- Fixing all modes except `ℓ`, a Stiefel matrix `Q` maximizes
`tuckerObj B (Function.update P ℓ ·)` over `{R | R.IsUnitaryCols}` if and only if `Q` is an
orthonormal basis of the top-`k ℓ` eigenspace of `tuckerH B P ℓ`. -/
theorem isTopEigenspaceBasis_tuckerH_iff_isMax (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ)
    (P : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ) (ℓ : Fin m)
    {Q : Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ} (hQ : Q.IsUnitaryCols) :
    IsTopEigenspaceBasis (tuckerH_isHermitian B P ℓ) Q ↔
      ∀ R : Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ, R.IsUnitaryCols →
        tuckerObj B (Function.update P ℓ R) ≤ tuckerObj B (Function.update P ℓ Q) := by
  rw [isTopEigenspaceBasis_iff_re_trace_eq_traceMaxK (tuckerH_isHermitian B P ℓ) hQ]
  have hobj (R : Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ) :
      tuckerObj B (Function.update P ℓ R) = RCLike.re (Rᴴ * tuckerH B P ℓ * R).trace := by
    rw [tuckerObj_eq_re_trace_tuckerH B (Function.update P ℓ R) ℓ, Function.update_self,
      tuckerH_update_self]
  refine ⟨fun htr R hR ↦ ?_, fun hmax ↦ ?_⟩
  · rw [hobj R, hobj Q, htr]; exact re_trace_le_traceMaxK (tuckerH_isHermitian B P ℓ) hR
  · obtain ⟨QStar, hQStar⟩ := exists_isTopEigenspaceBasis (tuckerH_isHermitian B P ℓ)
      (le_dim_of_isUnitaryCols hQ)
    have hge := hmax QStar hQStar.isUnitaryCols
    rw [hobj QStar, hobj Q, (isTopEigenspaceBasis_iff_re_trace_eq_traceMaxK
      (tuckerH_isHermitian B P ℓ) hQStar.isUnitaryCols).mp hQStar] at hge
    exact le_antisymm (re_trace_le_traceMaxK (tuckerH_isHermitian B P ℓ) hQ) hge

/-- Eigenvalues of `C * Cᴴ` equal the squared singular values of `C`, connecting top-`k`
eigenvectors of `H_ℓ` with top-`k` left singular vectors of `C_ℓ`. -/
theorem eigenvalues₀_mul_conjTranspose_eq_sq_singularValues {d : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (C : Matrix (Fin d) ι ℂ) (i : Fin d) :
    (Matrix.posSemidef_self_mul_conjTranspose C).isHermitian.eigenvalues₀
        (Fin.cast (Fintype.card_fin d).symm i) =
      C.toEuclideanLin.singularValues i ^ 2 := by
  let H := C * Cᴴ
  have hH : H.IsHermitian := (Matrix.posSemidef_self_mul_conjTranspose C).isHermitian
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  let b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
    (hsymm.eigenvectorBasis finrank_euclideanSpace).reindex (finCongr (Fintype.card_fin d))
  have hlin : C.toEuclideanLin.adjoint.adjoint ∘ₗ C.toEuclideanLin.adjoint = H.toEuclideanLin := by
    rw [LinearMap.adjoint_adjoint, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same]
  have hsq : C.toEuclideanLin.adjoint.singularValues i ^ 2 =
      hH.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm i) :=
    C.toEuclideanLin.adjoint.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b
      (fun a b' hab ↦ hH.eigenvalues₀_antitone (by rw [Fin.le_iff_val_le_val] at hab ⊢; simpa))
      (fun j ↦ by
        rw [hlin]
        have hbj : b j = hsymm.eigenvectorBasis finrank_euclideanSpace
            (Fin.cast (Fintype.card_fin d).symm j) := by
          simp [b, OrthonormalBasis.reindex_apply, finCongr]
        rw [hbj, hsymm.apply_eigenvectorBasis finrank_euclideanSpace
          (Fin.cast (Fintype.card_fin d).symm j)]
        rfl) i
  rwa [LinearMap.singularValues_adjoint, eq_comm] at hsq

/-- Full-mode invariance: when `r = d`, every `d × r` matrix `Q` with unitary columns is
automatically a top-`r` eigenspace basis of any Hermitian `H : Matrix (Fin d) (Fin d) ℂ`. -/
theorem isTopEigenspaceBasis_of_dim_eq {d r : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (hr : r = d) {Q : Matrix (Fin d) (Fin r) ℂ} (hQ : Q.IsUnitaryCols) :
    IsTopEigenspaceBasis hH Q := by
  cases hr
  rw [isTopEigenspaceBasis_iff_re_trace_eq_traceMaxK hH hQ]
  have htr : (Qᴴ * H * Q).trace = H.trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
      mul_conjTranspose_eq_one_of_isUnitaryCols hQ, Matrix.mul_one]
  rw [htr, hH.trace_eq_sum_eigenvalues, map_sum, traceMaxK_def]
  simp_rw [RCLike.ofReal_re]
  rw [show Finset.univ.filter (fun i : Fin d ↦ i.val < d) = Finset.univ by ext; simp]
  exact sum_eigenvalues_eq_sum_eigenvalues₀ hH

/-- In particular, `1 : Matrix (Fin d) (Fin d) ℂ` is always a top-`d` eigenspace basis of `H`. -/
theorem isTopEigenspaceBasis_one {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    IsTopEigenspaceBasis hH (1 : Matrix (Fin d) (Fin d) ℂ) :=
  isTopEigenspaceBasis_of_dim_eq hH rfl Matrix.isUnitaryCols_one

/-- For any nonzero single-column matrix `c : Matrix (Fin d) (Fin 1) ℂ`, the normalized column
`(‖c‖⁻¹ : ℂ) • c` is a top-`1` eigenspace basis of `c * cᴴ`. -/
theorem isTopEigenspaceBasis_smul_inv_norm_of_col {d : ℕ} {c : Matrix (Fin d) (Fin 1) ℂ}
    (hc : c ≠ 0) :
    IsTopEigenspaceBasis (Matrix.posSemidef_self_mul_conjTranspose c).isHermitian
      ((‖c‖⁻¹ : ℂ) • c) := by
  have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let u : Matrix (Fin d) (Fin 1) ℂ := (‖c‖⁻¹ : ℂ) • c
  let hHpsd := Matrix.posSemidef_self_mul_conjTranspose c
  have hcc : cᴴ * c = ((‖c‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext a b; fin_cases a; fin_cases b
    simpa [Matrix.trace, Fin.sum_univ_one] using (frobenius_norm_sq_eq_trace c).symm
  have hstar_inv : star ((‖c‖⁻¹ : ℂ)) = (‖c‖⁻¹ : ℂ) := by
    rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal]
  have hu : u.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; dsimp [u]
    rw [Matrix.conjTranspose_smul, hstar_inv, Matrix.smul_mul, Matrix.mul_smul, hcc,
      smul_smul, smul_smul]
    have h1 : (‖c‖⁻¹ : ℂ) * (‖c‖⁻¹ : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ) = 1 := by
      norm_cast; field_simp [hpos.ne']
    rw [h1, one_smul]
  rw [isTopEigenspaceBasis_iff_re_trace_eq_traceMaxK hHpsd.isHermitian hu]
  have htr_u : RCLike.re (uᴴ * (c * cᴴ) * u).trace = ‖c‖ ^ 2 := by
    dsimp [u]
    rw [Matrix.conjTranspose_smul, hstar_inv, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_assoc cᴴ c, hcc]
    simp only [Matrix.smul_mul, Matrix.one_mul, hcc, smul_smul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, Nat.cast_one, smul_eq_mul, mul_one]
    have hval : (‖c‖⁻¹ : ℂ) * ((‖c‖⁻¹ : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ)) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) := by norm_cast; field_simp [hpos.ne']
    rw [hval]; exact Complex.ofReal_re (‖c‖ ^ 2)
  have hle₂ : traceMaxK hHpsd.isHermitian 1 ≤ ‖c‖ ^ 2 := by
    have htrH : RCLike.re (c * cᴴ).trace = ‖c‖ ^ 2 := by
      rw [Matrix.trace_mul_comm, ← frobenius_norm_sq_eq_trace]; exact Complex.ofReal_re (‖c‖ ^ 2)
    rw [← htrH, hHpsd.isHermitian.trace_eq_sum_eigenvalues, map_sum, traceMaxK_def]
    simp_rw [RCLike.ofReal_re]
    rw [sum_eigenvalues_eq_sum_eigenvalues₀ hHpsd.isHermitian]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ hHpsd.eigenvalues₀_nonneg _
  rw [htr_u]
  exact le_antisymm (htr_u ▸ re_trace_le_traceMaxK hHpsd.isHermitian hu) hle₂

/-- Column-vector view of `gsC B P j ℓ` in `Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ` when
`∀ i, k i = 1`. -/
noncomputable def gsRankOneCol (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ)
    (P : ℕ → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ) (j : ℕ) (ℓ : Fin m)
    (hk : ∀ i, k i = 1) : Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ :=
  (gsC B P j ℓ).submatrix id (fun _ i ↦ ⟨0, (hk i.1).symm ▸ zero_lt_one⟩)
/-- Definitional expansion of `gsRankOneCol`. -/
theorem gsRankOneCol_def (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ)
    (P : ℕ → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ) (j : ℕ) (ℓ : Fin m)
    (hk : ∀ i, k i = 1) : gsRankOneCol B P j ℓ hk =
      (gsC B P j ℓ).submatrix id (fun _ i ↦ ⟨0, (hk i.1).symm ▸ zero_lt_one⟩) := by rfl
/-- Entrywise evaluation of `gsRankOneCol`. -/
@[simp, grind =] theorem gsRankOneCol_apply (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ)
    (P : ℕ → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ) (j : ℕ) (ℓ : Fin m)
    (hk : ∀ i, k i = 1) (r : Fin (n ℓ)) (c : Fin (k ℓ)) :
    gsRankOneCol B P j ℓ hk r c =
      gsC B P j ℓ r (fun i ↦ ⟨0, (hk i.1).symm ▸ zero_lt_one⟩) := by rfl

/-- Rank-one power-method / ALS specialization: when `k i = 1` for every mode `i` and
`gsC B P j ℓ ≠ 0`, normalizing `gsRankOneCol B P j ℓ hk` by `‖gsC B P j ℓ‖⁻¹` yields a
top-`k ℓ` eigenspace basis of `gsH B P j ℓ`. -/
theorem isTopEigenspaceBasis_rankOne_gsC (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ)
    (P : ℕ → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ) (j : ℕ) (ℓ : Fin m)
    (hk : ∀ i, k i = 1) (hC : gsC B P j ℓ ≠ 0) :
    IsTopEigenspaceBasis (gsH_isHermitian B P j ℓ)
      ((‖gsC B P j ℓ‖⁻¹ : ℂ) • gsRankOneCol B P j ℓ hk) := by
  let c₀ : (i : {i : Fin m // i ≠ ℓ}) → Fin (k i.1) :=
    fun i ↦ ⟨0, (hk i.1).symm ▸ zero_lt_one⟩
  have hc₀_uniq : ∀ x : (i : {i : Fin m // i ≠ ℓ}) → Fin (k i.1), x = c₀ := fun x ↦ by
    funext i; apply Fin.ext; have hlt : (x i).val < 1 := (hk i.1) ▸ (x i).isLt; dsimp [c₀]; omega
  let e : Fin (k ℓ) ≃ Fin 1 := finCongr (hk ℓ)
  let c1 : Matrix (Fin (n ℓ)) (Fin 1) ℂ := (gsRankOneCol B P j ℓ hk).submatrix id e.symm
  have hH_eq : gsH B P j ℓ = c1 * c1ᴴ := by
    rw [gsH_eq_gsC_mul_conjTranspose]; ext r s
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_one, c1,
      Matrix.submatrix_apply, id_eq, gsRankOneCol_apply]
    exact Finset.sum_eq_single c₀ (fun b _ hb ↦ absurd (hc₀_uniq b) hb)
      (fun h ↦ (h (Finset.mem_univ c₀)).elim)
  have hnorm_eq : ‖gsC B P j ℓ‖ = ‖c1‖ := by
    rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]; congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Fin.sum_univ_one, Finset.sum_eq_single c₀ (fun b _ hb ↦ absurd (hc₀_uniq b) hb)
      (fun h ↦ (h (Finset.mem_univ c₀)).elim)]; rfl
  have htop1 := isTopEigenspaceBasis_smul_inv_norm_of_col (c := c1) fun h0 ↦
    hC (norm_eq_zero.mp (by rw [hnorm_eq, h0, norm_zero]))
  let u : Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ := (‖gsC B P j ℓ‖⁻¹ : ℂ) • gsRankOneCol B P j ℓ hk
  let u1 : Matrix (Fin (n ℓ)) (Fin 1) ℂ := (‖c1‖⁻¹ : ℂ) • c1
  have hu_sub : u.submatrix id e.symm = u1 := by dsimp only [u, u1]; rw [hnorm_eq]; ext; rfl
  have hst : u.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]
    have hu1 : u1ᴴ * u1 = 1 := Matrix.isUnitaryCols_iff.mp htop1.isUnitaryCols
    rw [← hu_sub] at hu1; ext a b
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
      Equiv.symm_apply_apply, Matrix.one_apply, e.injective.eq_iff] using
      congrArg (fun M ↦ M (e a) (e b)) hu1
  rw [isTopEigenspaceBasis_iff_re_trace_eq_traceMaxK (gsH_isHermitian B P j ℓ) hst]
  have hlhs_eq : (uᴴ * gsH B P j ℓ * u).trace = (u1ᴴ * (c1 * c1ᴴ) * u1).trace := by
    rw [← hu_sub, ← hH_eq, Matrix.trace, Matrix.trace]
    refine Fintype.sum_equiv e _ _ fun a ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply]
  rw [hlhs_eq, hk ℓ, traceMaxK_congr hH_eq 1]
  exact (isTopEigenspaceBasis_iff_re_trace_eq_traceMaxK
    (Matrix.posSemidef_self_mul_conjTranspose c1).isHermitian htop1.isUnitaryCols).mp htop1

/-- Rank bound `(gsC B P j ℓ).rank ≤ ∏_{i ≠ ℓ} k_i` for the Gauss–Seidel contracted unfolding. -/
theorem rank_gsC_le (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ)
    (P : ℕ → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ) (j : ℕ) (ℓ : Fin m) :
    (gsC B P j ℓ).rank ≤ ∏ i : {i : Fin m // i ≠ ℓ}, k i.1 :=
  gsC_def B P j ℓ ▸ rank_tuckerC_le B (gsTuple P j ℓ) ℓ
end SingleModeAndSpecialCases

section HOOIDefs
variable {m : ℕ} {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ)
  (P : ℕ → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ)

/-- `IsHOOISeq B P` states that `P` is generated by Higher-Order Orthogonal Iteration (HOOI):
`P 0 ℓ` has unitary columns for every `ℓ`, and each `P (j + 1) ℓ` is an orthonormal basis of the
top-`k ℓ` eigenspace of `gsH B P j ℓ`. -/
def IsHOOISeq : Prop :=
  (∀ ℓ, (P 0 ℓ).IsUnitaryCols) ∧
    ∀ j ℓ, IsTopEigenspaceBasis (gsH_isHermitian B P j ℓ) (P (j + 1) ℓ)
/-- Definitional expansion of `IsHOOISeq`. -/
theorem isHOOISeq_def : IsHOOISeq B P ↔ (∀ ℓ, (P 0 ℓ).IsUnitaryCols) ∧
    ∀ j ℓ, IsTopEigenspaceBasis (gsH_isHermitian B P j ℓ) (P (j + 1) ℓ) := Iff.rfl
/-- Characterization of `IsHOOISeq`. -/
@[simp, grind =] theorem isHOOISeq_iff : IsHOOISeq B P ↔ (∀ ℓ, (P 0 ℓ).IsUnitaryCols) ∧
    ∀ j ℓ, IsTopEigenspaceBasis (gsH_isHermitian B P j ℓ) (P (j + 1) ℓ) := Iff.rfl

/-- Monotone Gauss–Seidel trace-step condition: every iterate has unitary columns and each inner
mode update satisfies `re tr(Λ_ℓ^{(j)}) ≤ re tr((P_ℓ^{(j+1)})ᴴ * H_ℓ^{(j)} * P_ℓ^{(j+1)})`. -/
def IsMonotoneGSStepSeq : Prop :=
  (∀ j ℓ, (P j ℓ).IsUnitaryCols) ∧
    ∀ j ℓ, RCLike.re (gsLambda B P j ℓ).trace ≤
      RCLike.re ((P (j + 1) ℓ)ᴴ * gsH B P j ℓ * P (j + 1) ℓ).trace
/-- Definitional expansion of `IsMonotoneGSStepSeq`. -/
theorem isMonotoneGSStepSeq_def : IsMonotoneGSStepSeq B P ↔ (∀ j ℓ, (P j ℓ).IsUnitaryCols) ∧
    ∀ j ℓ, RCLike.re (gsLambda B P j ℓ).trace ≤
      RCLike.re ((P (j + 1) ℓ)ᴴ * gsH B P j ℓ * P (j + 1) ℓ).trace := Iff.rfl
/-- Characterization of `IsMonotoneGSStepSeq`. -/
@[simp, grind =] theorem isMonotoneGSStepSeq_iff : IsMonotoneGSStepSeq B P ↔
    (∀ j ℓ, (P j ℓ).IsUnitaryCols) ∧ ∀ j ℓ, RCLike.re (gsLambda B P j ℓ).trace ≤
      RCLike.re ((P (j + 1) ℓ)ᴴ * gsH B P j ℓ * P (j + 1) ℓ).trace := Iff.rfl

/-- Sufficient-gain inexact HOOI condition with constant `c`: every iterate has unitary columns and
each inner mode update captures at least a fraction `c` of the Ky Fan trace gap. -/
def IsInexactHOOISeq (c : ℝ) : Prop :=
  (∀ j ℓ, (P j ℓ).IsUnitaryCols) ∧
    ∀ j ℓ, c * (traceMaxK (gsH_isHermitian B P j ℓ) (k ℓ) - RCLike.re (gsLambda B P j ℓ).trace) ≤
      RCLike.re ((P (j + 1) ℓ)ᴴ * gsH B P j ℓ * P (j + 1) ℓ).trace -
        RCLike.re (gsLambda B P j ℓ).trace
/-- Definitional expansion of `IsInexactHOOISeq`. -/
theorem isInexactHOOISeq_def (c : ℝ) : IsInexactHOOISeq B P c ↔ (∀ j ℓ, (P j ℓ).IsUnitaryCols) ∧
    ∀ j ℓ, c * (traceMaxK (gsH_isHermitian B P j ℓ) (k ℓ) - RCLike.re (gsLambda B P j ℓ).trace) ≤
      RCLike.re ((P (j + 1) ℓ)ᴴ * gsH B P j ℓ * P (j + 1) ℓ).trace -
        RCLike.re (gsLambda B P j ℓ).trace := Iff.rfl
/-- Characterization of `IsInexactHOOISeq`. -/
@[simp, grind =] theorem isInexactHOOISeq_iff (c : ℝ) : IsInexactHOOISeq B P c ↔
    (∀ j ℓ, (P j ℓ).IsUnitaryCols) ∧ ∀ j ℓ,
      c * (traceMaxK (gsH_isHermitian B P j ℓ) (k ℓ) - RCLike.re (gsLambda B P j ℓ).trace) ≤
        RCLike.re ((P (j + 1) ℓ)ᴴ * gsH B P j ℓ * P (j + 1) ℓ).trace -
          RCLike.re (gsLambda B P j ℓ).trace := Iff.rfl
end HOOIDefs

section HOOIBasicProperties
variable {m : ℕ} {n k : Fin m → ℕ} {B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ}
  {P : ℕ → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ}

/-- Every iterate of an HOOI sequence has unitary columns in every mode. -/
theorem IsHOOISeq.isUnitaryCols (h : IsHOOISeq B P) (j : ℕ) (ℓ : Fin m) :
    (P j ℓ).IsUnitaryCols := by
  cases j with | zero => exact h.1 ℓ | succ j => exact (h.2 j ℓ).isUnitaryCols
/-- At step `j + 1`, `P (j + 1) ℓ` is a top-`k ℓ` eigenspace basis of `gsH B P j ℓ`. -/
theorem IsHOOISeq.isTopEigenspaceBasis (h : IsHOOISeq B P) (j : ℕ) (ℓ : Fin m) :
    IsTopEigenspaceBasis (gsH_isHermitian B P j ℓ) (P (j + 1) ℓ) := h.2 j ℓ
/-- Every exact HOOI sequence satisfies `IsInexactHOOISeq B P 1`. -/
theorem IsHOOISeq.isInexactHOOISeq_one (h : IsHOOISeq B P) : IsInexactHOOISeq B P 1 := by
  refine ⟨h.isUnitaryCols, fun j ℓ ↦ ?_⟩
  rw [one_mul, (isTopEigenspaceBasis_iff_re_trace_eq_traceMaxK (gsH_isHermitian B P j ℓ)
    (h.isUnitaryCols (j + 1) ℓ)).mp (h.2 j ℓ)]
/-- Every `IsInexactHOOISeq B P c` with `0 ≤ c` satisfies `IsMonotoneGSStepSeq B P`. -/
theorem IsInexactHOOISeq.isMonotoneGSStepSeq {c : ℝ} (hc : 0 ≤ c) (h : IsInexactHOOISeq B P c) :
    IsMonotoneGSStepSeq B P := by
  refine ⟨h.1, fun j ℓ ↦ ?_⟩
  have hgap : 0 ≤ traceMaxK (gsH_isHermitian B P j ℓ) (k ℓ) -
      RCLike.re (gsLambda B P j ℓ).trace := by
    rw [gsLambda_def]; linarith [re_trace_le_traceMaxK (gsH_isHermitian B P j ℓ) (h.1 j ℓ)]
  linarith [h.2 j ℓ, mul_nonneg hc hgap]
/-- Every exact HOOI sequence satisfies `IsMonotoneGSStepSeq B P`. -/
theorem IsHOOISeq.isMonotoneGSStepSeq (h : IsHOOISeq B P) : IsMonotoneGSStepSeq B P :=
  h.isInexactHOOISeq_one.isMonotoneGSStepSeq zero_le_one

/-- Right-multiplying each iterate `P j ℓ` by a square unitary matrix `Q j ℓ` leaves `gsH`
unchanged. -/
theorem gsH_mul_unitary (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ)
    (P : ℕ → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ)
    {Q : ℕ → (ℓ : Fin m) → Matrix (Fin (k ℓ)) (Fin (k ℓ)) ℂ}
    (hQ : ∀ j ℓ, (Q j ℓ).IsUnitaryCols) (j : ℕ) (ℓ : Fin m) :
    gsH B (fun t i ↦ P t i * Q t i) j ℓ = gsH B P j ℓ := by
  let U : (i : Fin m) → Matrix (Fin (k i)) (Fin (k i)) ℂ :=
    fun i ↦ if i.val < ℓ.val then Q (j + 1) i else Q j i
  have hU : ∀ i, (U i).IsUnitaryCols := fun i ↦ by
    dsimp [U]; split_ifs <;> [exact hQ (j + 1) i; exact hQ j i]
  have htuple : gsTuple (fun t i ↦ P t i * Q t i) j ℓ = fun i ↦ gsTuple P j ℓ i * U i := by
    funext i; dsimp [U]; split_ifs with hi <;> simp [gsTuple_apply, hi]
  rw [gsH_def, gsH_def, htuple, tuckerH_mul_unitary B (gsTuple P j ℓ) hU ℓ]

/-- Right-multiplying each iterate `P j ℓ` by a square unitary `Q j ℓ` preserves
`IsInexactHOOISeq B · c`. -/
theorem IsInexactHOOISeq.mul_unitary {c : ℝ} (h : IsInexactHOOISeq B P c)
    {Q : ℕ → (ℓ : Fin m) → Matrix (Fin (k ℓ)) (Fin (k ℓ)) ℂ}
    (hQ : ∀ j ℓ, (Q j ℓ).IsUnitaryCols) :
    IsInexactHOOISeq B (fun j ℓ ↦ P j ℓ * Q j ℓ) c := by
  let P' : ℕ → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ := fun j ℓ ↦ P j ℓ * Q j ℓ
  refine ⟨fun j ℓ ↦ (h.1 j ℓ).mul (hQ j ℓ), fun j ℓ ↦ ?_⟩
  have hH : gsH B P' j ℓ = gsH B P j ℓ := gsH_mul_unitary B P hQ j ℓ
  have htr_cyc {R : Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ} {U : Matrix (Fin (k ℓ)) (Fin (k ℓ)) ℂ}
      (hU : U.IsUnitaryCols) (H : Matrix (Fin (n ℓ)) (Fin (n ℓ)) ℂ) :
      ((R * U)ᴴ * H * (R * U)).trace = (Rᴴ * H * R).trace := by
    calc ((R * U)ᴴ * H * (R * U)).trace
        = (Uᴴ * (Rᴴ * H * R * U)).trace := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (Rᴴ * H * R * U * Uᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (Rᴴ * H * R).trace := by
          rw [Matrix.mul_assoc (Rᴴ * H * R), mul_conjTranspose_eq_one_of_isUnitaryCols hU,
            Matrix.mul_one]
  rw [traceMaxK_congr hH (k ℓ), show (gsLambda B P' j ℓ).trace = (gsLambda B P j ℓ).trace by
    rw [gsLambda_def, gsLambda_def, hH]; exact htr_cyc (hQ j ℓ) _,
    show ((P' (j + 1) ℓ)ᴴ * gsH B P' j ℓ * P' (j + 1) ℓ).trace =
      ((P (j + 1) ℓ)ᴴ * gsH B P j ℓ * P (j + 1) ℓ).trace by
      rw [hH]; exact htr_cyc (hQ (j + 1) ℓ) _]
  exact h.2 j ℓ

/-- Right-multiplying each iterate `P j ℓ` by a square unitary `Q j ℓ` preserves `IsHOOISeq B`. -/
theorem IsHOOISeq.mul_unitary (h : IsHOOISeq B P)
    {Q : ℕ → (ℓ : Fin m) → Matrix (Fin (k ℓ)) (Fin (k ℓ)) ℂ}
    (hQ : ∀ j ℓ, (Q j ℓ).IsUnitaryCols) : IsHOOISeq B (fun j ℓ ↦ P j ℓ * Q j ℓ) :=
  ⟨fun ℓ ↦ (h.1 ℓ).mul (hQ 0 ℓ), fun j ℓ ↦
    (isTopEigenspaceBasis_congr (gsH_mul_unitary B P hQ j ℓ)).mpr
      ((h.2 j ℓ).mul_unitary (hQ (j + 1) ℓ))⟩

private noncomputable def hooiInnerSweep (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ)
    (hk : ∀ ℓ, k ℓ ≤ n ℓ) (Pj : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ) :
    ℕ → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ
  | 0 => Pj
  | r + 1 =>
    let cur := hooiInnerSweep B hk Pj r
    if hr : r < m then
      Function.update cur ⟨r, hr⟩
        (Classical.choose
          (exists_isTopEigenspaceBasis (tuckerH_isHermitian B cur ⟨r, hr⟩) (hk ⟨r, hr⟩)))
    else cur

private lemma hooiInnerSweep_ge (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ) (hk : ∀ ℓ, k ℓ ≤ n ℓ)
    (Pj : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ) :
    ∀ (r : ℕ) (i : Fin m), r ≤ i.val → hooiInnerSweep B hk Pj r i = Pj i
  | 0, _, _ => rfl
  | r + 1, i, hle => by
    have hr : r < m := (Nat.lt_of_succ_le hle).trans i.isLt
    have hne : i ≠ ⟨r, hr⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    simp only [hooiInnerSweep, hr, ↓reduceDIte, Function.update_of_ne hne]
    exact hooiInnerSweep_ge B hk Pj r i (Nat.le_of_succ_le hle)

private lemma hooiInnerSweep_gt (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ) (hk : ∀ ℓ, k ℓ ≤ n ℓ)
    (Pj : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ) (i : Fin m) :
    ∀ r : ℕ, i.val < r → hooiInnerSweep B hk Pj r i = hooiInnerSweep B hk Pj (i.val + 1) i
  | 0, h => absurd h (Nat.not_lt_zero _)
  | r + 1, h => by
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | hlt
    · rfl
    · by_cases hr : r < m
      · have hne : i ≠ ⟨r, hr⟩ := fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega
        simp only [hooiInnerSweep, hr, ↓reduceDIte, Function.update_of_ne hne]
        exact hooiInnerSweep_gt B hk Pj i r hlt
      · simp only [hooiInnerSweep, hr, ↓reduceDIte]; exact hooiInnerSweep_gt B hk Pj i r hlt

/-- For any initial factor tuple `P₀` with unitary columns, there exists an exact HOOI sequence
`P` starting at `P 0 = P₀`. -/
theorem exists_hooiSeq (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ)
    (P₀ : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ) (hP₀ : ∀ ℓ, (P₀ ℓ).IsUnitaryCols) :
    ∃ P : ℕ → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ, P 0 = P₀ ∧ IsHOOISeq B P := by
  have hk : ∀ ℓ, k ℓ ≤ n ℓ := fun ℓ ↦ le_dim_of_isUnitaryCols (hP₀ ℓ)
  let P : ℕ → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ :=
    Nat.rec P₀ (fun _ Pj ↦ hooiInnerSweep B hk Pj m)
  refine ⟨P, rfl, hP₀, fun j ℓ ↦ ?_⟩
  have hnext (i : Fin m) : P (j + 1) i = hooiInnerSweep B hk (P j) (i.val + 1) i :=
    hooiInnerSweep_gt B hk (P j) i m i.isLt
  have htuple : hooiInnerSweep B hk (P j) ℓ.val = gsTuple P j ℓ := by
    funext i; rw [gsTuple_apply]; split_ifs with hi
    · rw [hnext i]; exact hooiInnerSweep_gt B hk (P j) i ℓ.val hi
    · exact hooiInnerSweep_ge B hk (P j) ℓ.val i (not_lt.mp hi)
  have hPℓ : P (j + 1) ℓ = Classical.choose (exists_isTopEigenspaceBasis
      (tuckerH_isHermitian B (hooiInnerSweep B hk (P j) ℓ.val) ℓ) (hk ℓ)) := by
    rw [hnext ℓ]; simp [hooiInnerSweep, ℓ.isLt]
  have hspec := Classical.choose_spec (exists_isTopEigenspaceBasis
    (tuckerH_isHermitian B (hooiInnerSweep B hk (P j) ℓ.val) ℓ) (hk ℓ))
  rw [← hPℓ] at hspec
  exact (isTopEigenspaceBasis_congr (by rw [htuple, gsH_def])).mp hspec
end HOOIBasicProperties

/-! ### 2. Spectral gap notation and positive-semidefinite norm bounds -/

section SpectralGap
/-- The `k`-th spectral gap `λ_{k-1}(H) - λ_k(H)` (in `0`-indexed nonincreasing order) of a
Hermitian matrix `H` for `1 ≤ k < d`. -/
noncomputable def eigGap {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < d) : ℝ :=
  hH.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm ⟨k - 1, by omega⟩) -
    hH.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm ⟨k, hk₂⟩)
/-- Definitional expansion of `eigGap`. -/
theorem eigGap_def {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < d) : eigGap hH hk₁ hk₂ =
      hH.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm ⟨k - 1, by omega⟩) -
        hH.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm ⟨k, hk₂⟩) := by rfl
/-- Nonnegativity of `eigGap`. -/
theorem eigGap_nonneg {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < d) : 0 ≤ eigGap hH hk₁ hk₂ := by
  rw [eigGap_def, sub_nonneg]
  exact hH.eigenvalues₀_antitone (by rw [Fin.le_iff_val_le_val]; dsimp; omega)

/-- For a positive-semidefinite matrix `H`, `eigGap hHpsd.isHermitian hk₁ hk₂ ≤ ‖H‖_F`. -/
theorem eigGap_le_norm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hHpsd : H.PosSemidef)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < d) : eigGap hHpsd.isHermitian hk₁ hk₂ ≤ ‖H‖ := by
  let hH := hHpsd.isHermitian
  let idx₁ := Fin.cast (Fintype.card_fin d).symm (⟨k - 1, by omega⟩ : Fin d)
  let idx₂ := Fin.cast (Fintype.card_fin d).symm (⟨k, hk₂⟩ : Fin d)
  have htr_c : ((‖H‖ ^ 2 : ℝ) : ℂ) = ∑ j : Fin d, ((hH.eigenvalues j : ℝ) : ℂ) ^ 2 := by
    rw [frobenius_norm_sq_eq_trace, hH.eq, ← sq]; exact hH.trace_pow_eq_sum_eigenvalues_pow 2
  have htr : ‖H‖ ^ 2 = ∑ j : Fin d, hH.eigenvalues j ^ 2 :=
    Complex.ofReal_injective (by simpa [Complex.ofReal_sum, Complex.ofReal_pow] using htr_c)
  let j₁ : Fin d := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))) idx₁
  have hsq : hH.eigenvalues₀ idx₁ ^ 2 ≤ ‖H‖ ^ 2 := by
    rw [htr, ← hH.eigenvalues_apply_equivOfCardEq idx₁]
    exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₁)
  have hle₁ : hH.eigenvalues₀ idx₁ ≤ ‖H‖ :=
    (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by simpa using hsq))
  rw [eigGap_def]; linarith [hHpsd.eigenvalues₀_nonneg idx₂]

/-- Strictly positive `eigGap` on a positive-semidefinite matrix `H` implies `0 < ‖H‖_F`. -/
theorem norm_pos_of_eigGap_pos {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hHpsd : H.PosSemidef)
    {k : ℕ} {hk₁ : 1 ≤ k} {hk₂ : k < d} (hgap : 0 < eigGap hHpsd.isHermitian hk₁ hk₂) :
    0 < ‖H‖ := lt_of_lt_of_le hgap (eigGap_le_norm hHpsd hk₁ hk₂)

variable {m : ℕ} {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ)
  (P : ℕ → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ)

/-- Mode-`ℓ` Gauss–Seidel spectral gap `δ_ℓ^{(j)} = eigGap (gsH_isHermitian B P j ℓ) hk₁ hk₂`. -/
noncomputable def hooiGap (j : ℕ) (ℓ : Fin m) (hk₁ : 1 ≤ k ℓ) (hk₂ : k ℓ < n ℓ) : ℝ :=
  eigGap (gsH_isHermitian B P j ℓ) hk₁ hk₂
/-- Definitional expansion of `hooiGap`. -/
theorem hooiGap_def (j : ℕ) (ℓ : Fin m) (hk₁ : 1 ≤ k ℓ) (hk₂ : k ℓ < n ℓ) :
    hooiGap B P j ℓ hk₁ hk₂ = eigGap (gsH_isHermitian B P j ℓ) hk₁ hk₂ := by rfl
/-- Nonnegativity of `hooiGap`. -/
theorem hooiGap_nonneg (j : ℕ) (ℓ : Fin m) (hk₁ : 1 ≤ k ℓ) (hk₂ : k ℓ < n ℓ) :
    0 ≤ hooiGap B P j ℓ hk₁ hk₂ := eigGap_nonneg (gsH_isHermitian B P j ℓ) hk₁ hk₂
/-- Upper bound `hooiGap B P j ℓ hk₁ hk₂ ≤ ‖gsH B P j ℓ‖_F`. -/
theorem hooiGap_le_norm (j : ℕ) (ℓ : Fin m) (hk₁ : 1 ≤ k ℓ) (hk₂ : k ℓ < n ℓ) :
    hooiGap B P j ℓ hk₁ hk₂ ≤ ‖gsH B P j ℓ‖ := eigGap_le_norm (gsH_posSemidef B P j ℓ) hk₁ hk₂
/-- Strictly positive `hooiGap` implies `0 < ‖gsH B P j ℓ‖_F`. -/
theorem norm_gsH_pos_of_hooiGap_pos (j : ℕ) (ℓ : Fin m) {hk₁ : 1 ≤ k ℓ} {hk₂ : k ℓ < n ℓ}
    (hgap : 0 < hooiGap B P j ℓ hk₁ hk₂) : 0 < ‖gsH B P j ℓ‖ :=
  norm_pos_of_eigGap_pos (gsH_posSemidef B P j ℓ) hgap
end SpectralGap

/-! ### 3. Global convergence of inexact and exact HOOI -/

section SubspaceHelpers
/-- Two matrices with unitary columns and equal column spaces differ by right multiplication by
the square unitary matrix `P₁ᴴ * P₂`. -/
theorem exists_unitary_mul_of_colSpace_eq {d r : ℕ} {P₁ P₂ : Matrix (Fin d) (Fin r) ℂ}
    (h₁ : P₁.IsUnitaryCols) (h₂ : P₂.IsUnitaryCols) (hcol : colSpace P₁ = colSpace P₂) :
    (P₁ᴴ * P₂).IsUnitaryCols ∧ P₂ = P₁ * (P₁ᴴ * P₂) := by
  have hmul : P₁ * (P₁ᴴ * P₂) = P₂ := by
    apply Matrix.toEuclideanLin.injective
    refine LinearMap.ext fun y ↦ ?_
    have hy : P₂.toEuclideanLin y ∈ colSpace P₁ :=
      hcol ▸ (colSpace_def P₂).symm ▸ LinearMap.mem_range_self _ y
    have hproj := Submodule.starProjection_eq_self_iff.mpr hy
    rw [starProjection_colSpace_eq h₁] at hproj
    change (P₁ * P₁ᴴ).toEuclideanLin (P₂.toEuclideanLin y) = _ at hproj
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.mul_assoc] using hproj
  refine ⟨?_, hmul.symm⟩
  rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc P₂ᴴ P₁ (P₁ᴴ * P₂), hmul, Matrix.isUnitaryCols_iff.mp h₂]

private lemma colSpace_eq_of_isTopEigenspaceBasis_of_le_or_gap {d r : ℕ} (hr₁ : 1 ≤ r)
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) {P₁ P₂ : Matrix (Fin d) (Fin r) ℂ}
    (h₁ : IsTopEigenspaceBasis hH P₁) (h₂ : IsTopEigenspaceBasis hH P₂)
    (hgap : ∀ hr₂ : r < d, 0 < eigGap hH hr₁ hr₂) : colSpace P₁ = colSpace P₂ := by
  rcases eq_or_lt_of_le (le_dim_of_isUnitaryCols h₁.isUnitaryCols) with rfl | hr₂
  · have htop₁ : colSpace P₁ = ⊤ := Submodule.eq_top_of_finrank_eq
      ((finrank_colSpace_of_isUnitaryCols h₁.isUnitaryCols).trans finrank_euclideanSpace_fin.symm)
    have htop₂ : colSpace P₂ = ⊤ := Submodule.eq_top_of_finrank_eq
      ((finrank_colSpace_of_isUnitaryCols h₂.isUnitaryCols).trans finrank_euclideanSpace_fin.symm)
    exact htop₁.trans htop₂.symm
  · exact colSpace_eq_of_isTopEigenspaceBasis_of_gap hr₁ hr₂ hH h₁ h₂ (hgap hr₂)

private lemma subseq_of_mapClusterPt {X : Type*} [PseudoMetricSpace X] {x : X} {u : ℕ → X}
    (h : MapClusterPt x Filter.atTop u) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Filter.Tendsto (u ∘ ψ) Filter.atTop (nhds x) := by
  let _ : FirstCountableTopology X :=
    ⟨fun _ ↦ Metric.nhds_basis_ball_inv_nat_succ.isCountablyGenerated⟩
  exact h.tendsto_subseq

private lemma subseq_of_isCompact {X : Type*} [PseudoMetricSpace X] {s : Set X} {u : ℕ → X}
    (hs : IsCompact s) (hu : ∀ n, u n ∈ s) :
    ∃ a ∈ s, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Filter.Tendsto (u ∘ ψ) Filter.atTop (nhds a) := by
  let _ : FirstCountableTopology X :=
    ⟨fun _ ↦ Metric.nhds_basis_ball_inv_nat_succ.isCountablyGenerated⟩
  exact hs.tendsto_subseq hu

private lemma tendsto_traceMaxK {α : Type*} {l : Filter α} {d r : ℕ} (hr : r ≤ d)
    {H : α → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ t, (H t).IsHermitian)
    {HLim : Matrix (Fin d) (Fin d) ℂ} (hHLim : HLim.IsHermitian)
    (htend : Filter.Tendsto H l (nhds HLim)) :
    Filter.Tendsto (fun t ↦ traceMaxK (hH t) r) l (nhds (traceMaxK hHLim r)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hnorm : Filter.Tendsto (fun t ↦ √(r : ℝ) * ‖H t - HLim‖) l (nhds 0) := by
    simpa using ((htend.sub (tendsto_const_nhds (x := HLim))).norm).const_mul √(r : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm
    (fun _ ↦ dist_nonneg) fun t ↦ ?_
  rw [Real.dist_eq]
  exact abs_traceMaxK_sub_le hr (hH t) hHLim

private lemma isTopEigenspaceBasis_of_tendsto_gap_zero {d r : ℕ}
    {H : ℕ → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ t, (H t).IsHermitian)
    {HLim : Matrix (Fin d) (Fin d) ℂ} (hHLim : HLim.IsHermitian)
    (hH_tend : Filter.Tendsto H Filter.atTop (nhds HLim))
    {u : ℕ → Matrix (Fin d) (Fin r) ℂ} {U : Matrix (Fin d) (Fin r) ℂ}
    (hu_st : ∀ t, (u t).IsUnitaryCols) (hu_tend : Filter.Tendsto u Filter.atTop (nhds U))
    (hgap0 : Filter.Tendsto
      (fun t ↦ traceMaxK (hH t) r - RCLike.re ((u t)ᴴ * H t * u t).trace)
      Filter.atTop (nhds 0)) :
    IsTopEigenspaceBasis hHLim U := by
  have hU_st : U.IsUnitaryCols :=
    (isClosed_isUnitaryCols r d).mem_of_tendsto hu_tend (Filter.Eventually.of_forall hu_st)
  have hmax := tendsto_traceMaxK (le_dim_of_isUnitaryCols hU_st) hH hHLim hH_tend
  have hcont : Continuous (fun p : Matrix (Fin d) (Fin r) ℂ × Matrix (Fin d) (Fin d) ℂ ↦
      RCLike.re (p.1ᴴ * p.2 * p.1).trace) :=
    RCLike.continuous_re.comp
      (((continuous_fst.matrix_conjTranspose.matrix_mul continuous_snd).matrix_mul
        continuous_fst).matrix_trace)
  have htr := (hcont.tendsto (U, HLim)).comp (hu_tend.prodMk_nhds hH_tend)
  exact (isTopEigenspaceBasis_iff_re_trace_eq_traceMaxK hHLim hU_st).mpr
    (by linarith [tendsto_nhds_unique (hmax.sub htr) hgap0])
end SubspaceHelpers

section ConvergenceTheorems
variable {m : ℕ} {n k : Fin m → ℕ} {B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ}
  {P : ℕ → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ}

/-- Under the monotone Gauss–Seidel trace-step condition, the Tucker objective sequence
`j ↦ tuckerObj B (P j)` is monotonically nondecreasing and convergent. -/
theorem monotone_gs_convergent (hGS : IsMonotoneGSStepSeq B P) :
    Monotone (fun j ↦ tuckerObj B (P j)) ∧
      ∃ fStar : ℝ, Filter.Tendsto (fun j ↦ tuckerObj B (P j)) Filter.atTop (nhds fStar) := by
  have hmono : Monotone (fun j ↦ tuckerObj B (P j)) := monotone_nat_of_le_succ fun j ↦ by
    have h := tuckerObj_succ_sub B P j
    have hnn : 0 ≤ ∑ ℓ : Fin m,
        (RCLike.re ((P (j + 1) ℓ)ᴴ * gsH B P j ℓ * P (j + 1) ℓ).trace -
          RCLike.re (gsLambda B P j ℓ).trace) :=
      Finset.sum_nonneg fun ℓ _ ↦ sub_nonneg.mpr (hGS.2 j ℓ)
    linarith
  have hbdd : BddAbove (Set.range fun j ↦ tuckerObj B (P j)) :=
    ⟨‖WithLp.toLp 2 B‖ ^ 2, by rintro _ ⟨j, rfl⟩; exact tuckerObj_le_norm_sq B (hGS.1 j)⟩
  exact ⟨hmono, _, tendsto_atTop_ciSup hmono hbdd⟩

/-- For any exact HOOI sequence `P`, the Tucker objective `j ↦ tuckerObj B (P j)` is
monotonically nondecreasing and convergent. -/
theorem hooi_monotone_convergent (hHOOI : IsHOOISeq B P) :
    Monotone (fun j ↦ tuckerObj B (P j)) ∧
      ∃ fStar : ℝ, Filter.Tendsto (fun j ↦ tuckerObj B (P j)) Filter.atTop (nhds fStar) :=
  monotone_gs_convergent hHOOI.isMonotoneGSStepSeq

/-- Under `IsInexactHOOISeq B P c` with `0 < c`, the mode-`ℓ` Ky Fan trace gap series
`∑_j (traceMaxK(H_ℓ^{(j)}) - re tr(Λ_ℓ^{(j)}))` is summable. -/
theorem inexact_hooi_summable_traceMaxK_sub {c : ℝ} (hc : 0 < c)
    (hinex : IsInexactHOOISeq B P c) (ℓ : Fin m) :
    Summable (fun j ↦ traceMaxK (gsH_isHermitian B P j ℓ) (k ℓ) -
      RCLike.re (gsLambda B P j ℓ).trace) := by
  have hGS := hinex.isMonotoneGSStepSeq hc.le
  let gain := fun j i ↦ RCLike.re ((P (j + 1) i)ᴴ * gsH B P j i * P (j + 1) i).trace -
    RCLike.re (gsLambda B P j i).trace
  have hgain_nn (j : ℕ) (i : Fin m) : 0 ≤ gain j i := sub_nonneg.mpr (hGS.2 j i)
  have hsum_all : Summable (fun j ↦ ∑ i : Fin m, gain j i) :=
    summable_of_sum_range_le (c := ‖WithLp.toLp 2 B‖ ^ 2 - tuckerObj B (P 0))
      (fun j ↦ Finset.sum_nonneg fun i _ ↦ hgain_nn j i) fun N ↦ by
        dsimp only [gain]
        rw [← tuckerObj_iter_sub_zero B P N]
        linarith [tuckerObj_le_norm_sq B (hGS.1 N)]
  have hsum_ℓ : Summable (fun j ↦ gain j ℓ) :=
    Summable.of_nonneg_of_le (fun j ↦ hgain_nn j ℓ)
      (fun j ↦ Finset.single_le_sum (fun i _ ↦ hgain_nn j i) (Finset.mem_univ ℓ)) hsum_all
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) (hsum_ℓ.mul_left c⁻¹)
  · rw [gsLambda_def]; linarith [re_trace_le_traceMaxK (gsH_isHermitian B P j ℓ) (hinex.1 j ℓ)]
  · exact (le_inv_mul_iff₀ hc).mpr (hinex.2 j ℓ)

private lemma inexact_hooi_tendsto_next_trace_gap {c : ℝ} (hc : 0 < c)
    (hinex : IsInexactHOOISeq B P c) (ℓ : Fin m) :
    Filter.Tendsto (fun j ↦ traceMaxK (gsH_isHermitian B P j ℓ) (k ℓ) -
      RCLike.re ((P (j + 1) ℓ)ᴴ * gsH B P j ℓ * P (j + 1) ℓ).trace) Filter.atTop (nhds 0) := by
  have hGS := hinex.isMonotoneGSStepSeq hc.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (inexact_hooi_summable_traceMaxK_sub hc hinex ℓ).tendsto_atTop_zero (fun j ↦ ?_) (fun j ↦ ?_)
  · linarith [re_trace_le_traceMaxK (gsH_isHermitian B P j ℓ) (hinex.1 (j + 1) ℓ)]
  · linarith [hGS.2 j ℓ]

private lemma inexact_hooi_subseq_limit_bases {c : ℝ} (hc : 0 < c)
    (hinex : IsInexactHOOISeq B P c) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {PStar : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ}
    (hPStar : Filter.Tendsto (fun t ↦ P (φ t)) Filter.atTop (nhds PStar))
    {Phat : (ℓ : {ℓ : Fin m // ℓ.val + 1 < m}) → Matrix (Fin (n ℓ.1)) (Fin (k ℓ.1)) ℂ}
    (hPhat : Filter.Tendsto (fun t (ℓ : {ℓ : Fin m // ℓ.val + 1 < m}) ↦ P (φ t + 1) ℓ.1)
      Filter.atTop (nhds Phat)) :
    (∀ ℓ : Fin m, IsTopEigenspaceBasis (limitHatH_isHermitian B PStar Phat ℓ) (PStar ℓ)) ∧
      ∀ ℓ : {ℓ : Fin m // ℓ.val + 1 < m},
        IsTopEigenspaceBasis (limitHatH_isHermitian B PStar Phat ℓ.1) (Phat ℓ) :=
  ⟨fun ℓ ↦ isTopEigenspaceBasis_of_tendsto_gap_zero
      (fun t ↦ gsH_isHermitian B P (φ t) ℓ) (limitHatH_isHermitian B PStar Phat ℓ)
      (tendsto_gsH_limitHatH B hPStar hPhat ℓ) (fun t ↦ hinex.1 (φ t) ℓ)
      ((tendsto_pi_nhds.mp hPStar) ℓ)
      (by
        simpa only [Function.comp_def, gsLambda_def] using
          (inexact_hooi_summable_traceMaxK_sub hc hinex ℓ).tendsto_atTop_zero.comp
            hφ.tendsto_atTop),
    fun ℓ ↦ isTopEigenspaceBasis_of_tendsto_gap_zero
      (fun t ↦ gsH_isHermitian B P (φ t) ℓ.1) (limitHatH_isHermitian B PStar Phat ℓ.1)
      (tendsto_gsH_limitHatH B hPStar hPhat ℓ.1) (fun t ↦ hinex.1 (φ t + 1) ℓ.1)
      ((tendsto_pi_nhds.mp hPhat) ℓ)
      ((inexact_hooi_tendsto_next_trace_gap hc hinex ℓ.1).comp hφ.tendsto_atTop)⟩

/-- Inexact HOOI accumulation-point mixed KKT optimality: if `P (φ t) → PStar` and `Phat` is a
cluster point of `t ↦ fun ℓ ↦ P (φ t + 1) ℓ.1`, then every `PStar ℓ` is a top-`k ℓ` eigenspace
basis of `limitHatH B PStar Phat ℓ`. -/
theorem inexact_hooi_accumulation_hat_kkt {c : ℝ} (hc : 0 < c) (hinex : IsInexactHOOISeq B P c)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {PStar : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ}
    (hPStar : Filter.Tendsto (fun t ↦ P (φ t)) Filter.atTop (nhds PStar))
    {Phat : (ℓ : {ℓ : Fin m // ℓ.val + 1 < m}) → Matrix (Fin (n ℓ.1)) (Fin (k ℓ.1)) ℂ}
    (hPhat : MapClusterPt Phat Filter.atTop
      (fun t (ℓ : {ℓ : Fin m // ℓ.val + 1 < m}) ↦ P (φ t + 1) ℓ.1)) :
    ∀ ℓ : Fin m, IsTopEigenspaceBasis (limitHatH_isHermitian B PStar Phat ℓ) (PStar ℓ) := by
  obtain ⟨ψ, hψ, hψ_tend⟩ := subseq_of_mapClusterPt hPhat
  exact (inexact_hooi_subseq_limit_bases hc hinex (hφ.comp hψ)
    (hPStar.comp hψ.tendsto_atTop) hψ_tend).1

/-- Exact HOOI accumulation-point mixed KKT optimality: every `PStar ℓ` is a top-`k ℓ` eigenspace
basis of `limitHatH B PStar Phat ℓ`. -/
theorem hooi_accumulation_hat_kkt (hHOOI : IsHOOISeq B P) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {PStar : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ}
    (hPStar : Filter.Tendsto (fun t ↦ P (φ t)) Filter.atTop (nhds PStar))
    {Phat : (ℓ : {ℓ : Fin m // ℓ.val + 1 < m}) → Matrix (Fin (n ℓ.1)) (Fin (k ℓ.1)) ℂ}
    (hPhat : MapClusterPt Phat Filter.atTop
      (fun t (ℓ : {ℓ : Fin m // ℓ.val + 1 < m}) ↦ P (φ t + 1) ℓ.1)) :
    ∀ ℓ : Fin m, IsTopEigenspaceBasis (limitHatH_isHermitian B PStar Phat ℓ) (PStar ℓ) :=
  inexact_hooi_accumulation_hat_kkt zero_lt_one hHOOI.isInexactHOOISeq_one hφ hPStar hPhat

/-- Inexact HOOI KKT stationarity under spectral gaps on the first `m - 1` modes: `Phat ℓ` aligns
with `PStar ℓ.1` up to square unitary factors, `IsTuckerKKT B PStar` holds, and every `PStar ℓ`
is a top-`k ℓ` eigenspace basis of `limitH B PStar ℓ`. -/
theorem inexact_hooi_accumulation_kkt_of_gap {c : ℝ} (hc : 0 < c)
    (hinex : IsInexactHOOISeq B P c) (hk₁ : ∀ ℓ, 1 ≤ k ℓ) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {PStar : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ}
    (hPStar : Filter.Tendsto (fun t ↦ P (φ t)) Filter.atTop (nhds PStar))
    {Phat : (ℓ : {ℓ : Fin m // ℓ.val + 1 < m}) → Matrix (Fin (n ℓ.1)) (Fin (k ℓ.1)) ℂ}
    (hPhat : MapClusterPt Phat Filter.atTop
      (fun t (ℓ : {ℓ : Fin m // ℓ.val + 1 < m}) ↦ P (φ t + 1) ℓ.1))
    (hgap : ∀ ℓ : {ℓ : Fin m // ℓ.val + 1 < m}, ∀ hk₂ : k ℓ.1 < n ℓ.1,
      0 < eigGap (limitH_isHermitian B PStar ℓ.1) (hk₁ ℓ.1) hk₂) :
    (∀ ℓ : {ℓ : Fin m // ℓ.val + 1 < m},
        ∃ Q : Matrix (Fin (k ℓ.1)) (Fin (k ℓ.1)) ℂ, Q.IsUnitaryCols ∧ Phat ℓ = PStar ℓ.1 * Q) ∧
      IsTuckerKKT B PStar ∧
      ∀ ℓ : Fin m, IsTopEigenspaceBasis (limitH_isHermitian B PStar ℓ) (PStar ℓ) := by
  obtain ⟨ψ, hψ, hψ_tend⟩ := subseq_of_mapClusterPt hPhat
  obtain ⟨hStar_hat, hHat_hat⟩ := inexact_hooi_subseq_limit_bases hc hinex (hφ.comp hψ)
    (hPStar.comp hψ.tendsto_atTop) hψ_tend
  have halign_nat : ∀ r : ℕ, ∀ ℓ : {ℓ : Fin m // ℓ.val + 1 < m}, ℓ.1.val = r →
      ∃ Q : Matrix (Fin (k ℓ.1)) (Fin (k ℓ.1)) ℂ, Q.IsUnitaryCols ∧ Phat ℓ = PStar ℓ.1 * Q := by
    intro r; refine Nat.strong_induction_on r fun r ih ℓ hℓr ↦ ?_
    have hH_eq : limitHatH B PStar Phat ℓ.1 = limitH B PStar ℓ.1 :=
      limitHatH_eq_limitH_of_eq_mul_unitary B PStar Phat ℓ.1 fun i hi ↦
        ih i.1.val (hℓr ▸ hi) i rfl
    have h₁ := (isTopEigenspaceBasis_congr (hH₂ := limitH_isHermitian B PStar ℓ.1) hH_eq).mp
      (hStar_hat ℓ.1)
    have h₂ := (isTopEigenspaceBasis_congr (hH₂ := limitH_isHermitian B PStar ℓ.1) hH_eq).mp
      (hHat_hat ℓ)
    have hcol := colSpace_eq_of_isTopEigenspaceBasis_of_le_or_gap (hk₁ ℓ.1)
      (limitH_isHermitian B PStar ℓ.1) h₁ h₂ (hgap ℓ)
    exact ⟨(PStar ℓ.1)ᴴ * Phat ℓ,
      exists_unitary_mul_of_colSpace_eq h₁.isUnitaryCols h₂.isUnitaryCols hcol⟩
  have halign : ∀ ℓ : {ℓ : Fin m // ℓ.val + 1 < m},
      ∃ Q : Matrix (Fin (k ℓ.1)) (Fin (k ℓ.1)) ℂ, Q.IsUnitaryCols ∧ Phat ℓ = PStar ℓ.1 * Q :=
    fun ℓ ↦ halign_nat ℓ.1.val ℓ rfl
  have htop : ∀ ℓ : Fin m, IsTopEigenspaceBasis (limitH_isHermitian B PStar ℓ) (PStar ℓ) :=
    fun ℓ ↦ (isTopEigenspaceBasis_congr (hH₂ := limitH_isHermitian B PStar ℓ)
      (limitHatH_eq_limitH_of_eq_mul_unitary B PStar Phat ℓ fun i _ ↦ halign i)).mp (hStar_hat ℓ)
  exact ⟨halign, (isTuckerKKT_iff B PStar).mpr ⟨fun ℓ ↦ (htop ℓ).isUnitaryCols, fun ℓ ↦ by
    simpa only [limitH_def] using (htop ℓ).invariant⟩, htop⟩

/-- Exact HOOI KKT stationarity under spectral gaps on the first `m - 1` modes. -/
theorem hooi_accumulation_kkt_of_gap (hHOOI : IsHOOISeq B P) (hk₁ : ∀ ℓ, 1 ≤ k ℓ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {PStar : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ}
    (hPStar : Filter.Tendsto (fun t ↦ P (φ t)) Filter.atTop (nhds PStar))
    {Phat : (ℓ : {ℓ : Fin m // ℓ.val + 1 < m}) → Matrix (Fin (n ℓ.1)) (Fin (k ℓ.1)) ℂ}
    (hPhat : MapClusterPt Phat Filter.atTop
      (fun t (ℓ : {ℓ : Fin m // ℓ.val + 1 < m}) ↦ P (φ t + 1) ℓ.1))
    (hgap : ∀ ℓ : {ℓ : Fin m // ℓ.val + 1 < m}, ∀ hk₂ : k ℓ.1 < n ℓ.1,
      0 < eigGap (limitH_isHermitian B PStar ℓ.1) (hk₁ ℓ.1) hk₂) :
    (∀ ℓ : {ℓ : Fin m // ℓ.val + 1 < m},
        ∃ Q : Matrix (Fin (k ℓ.1)) (Fin (k ℓ.1)) ℂ, Q.IsUnitaryCols ∧ Phat ℓ = PStar ℓ.1 * Q) ∧
      IsTuckerKKT B PStar ∧
      ∀ ℓ : Fin m, IsTopEigenspaceBasis (limitH_isHermitian B PStar ℓ) (PStar ℓ) :=
  inexact_hooi_accumulation_kkt_of_gap zero_lt_one hHOOI.isInexactHOOISeq_one hk₁ hφ hPStar hPhat
    hgap

/-- Existence of modewise orthonormal polar alignment factors `Q j ℓ` for `(P j ℓ)ᴴ * PStar ℓ`. -/
theorem exists_alignment_polarFactors
    (P : ℕ → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ)
    (PStar : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ) :
    ∃ Q : ℕ → (ℓ : Fin m) → Matrix (Fin (k ℓ)) (Fin (k ℓ)) ℂ,
      ∀ j ℓ, IsPolarFactor ((P j ℓ)ᴴ * PStar ℓ) (Q j ℓ) := by
  choose Q hQ using fun j ℓ ↦ exists_isPolarFactor le_rfl ((P j ℓ)ᴴ * PStar ℓ)
  exact ⟨Q, hQ⟩

/-- Full-sequence convergence of polar-aligned inexact HOOI iterates `P j ℓ * Q j ℓ` to an
isolated accumulation point `PStar` under positive spectral gaps on all `m` modes. -/
theorem inexact_hooi_aligned_tendsto_of_isolated {c : ℝ} (hc : 0 < c)
    (hinex : IsInexactHOOISeq B P c) (hk₁ : ∀ ℓ, 1 ≤ k ℓ)
    {PStar : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ}
    {Q : ℕ → (ℓ : Fin m) → Matrix (Fin (k ℓ)) (Fin (k ℓ)) ℂ}
    (hQ : ∀ j ℓ, IsPolarFactor ((P j ℓ)ᴴ * PStar ℓ) (Q j ℓ))
    (hcluster : MapClusterPt PStar Filter.atTop (fun j ℓ ↦ P j ℓ * Q j ℓ))
    (hisol : ∃ r > 0, ∀ Z ∈ Metric.closedBall PStar r,
      MapClusterPt Z Filter.atTop (fun j ℓ ↦ P j ℓ * Q j ℓ) → Z = PStar)
    (hgap : ∀ ℓ : Fin m, ∀ hk₂ : k ℓ < n ℓ,
      0 < eigGap (limitH_isHermitian B PStar ℓ) (hk₁ ℓ) hk₂) :
    Filter.Tendsto (fun j ℓ ↦ P j ℓ * Q j ℓ) Filter.atTop (nhds PStar) := by
  let P' : ℕ → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ := fun j ℓ ↦ P j ℓ * Q j ℓ
  have hQ_st : ∀ j ℓ, (Q j ℓ).IsUnitaryCols := fun j ℓ ↦ (hQ j ℓ).isUnitaryCols
  have hinex' : IsInexactHOOISeq B P' c := hinex.mul_unitary hQ_st
  refine tendsto_of_isolated_mapClusterPt_subseq_properSpace hcluster hisol fun φ hφ hφ_tend ↦ ?_
  obtain ⟨PhatFull, hPhatFull_st, ψ, hψ, hψ_tend⟩ :=
    subseq_of_isCompact (isCompact_pi_isUnitaryCols n k) fun t ↦ hinex'.1 (φ t + 1)
  let φ' := φ ∘ ψ
  have hφ'_mono : StrictMono φ' := hφ.comp hψ
  have hφ'_PStar : Filter.Tendsto (fun t ↦ P' (φ' t)) Filter.atTop (nhds PStar) :=
    hφ_tend.comp hψ.tendsto_atTop
  let Phat : (ℓ : {ℓ : Fin m // ℓ.val + 1 < m}) → Matrix (Fin (n ℓ.1)) (Fin (k ℓ.1)) ℂ :=
    fun ℓ ↦ PhatFull ℓ.1
  have hPhat_tend : Filter.Tendsto (fun t (ℓ : {ℓ : Fin m // ℓ.val + 1 < m}) ↦ P' (φ' t + 1) ℓ.1)
      Filter.atTop (nhds Phat) :=
    tendsto_pi_nhds.mpr fun ℓ ↦ (tendsto_pi_nhds.mp hψ_tend) ℓ.1
  obtain ⟨halign, -, hStar_top⟩ := inexact_hooi_accumulation_kkt_of_gap hc hinex' hk₁ hφ'_mono
    hφ'_PStar hPhat_tend.mapClusterPt (fun ℓ hk₂ ↦ hgap ℓ.1 hk₂)
  have hPhatFull_eq : PhatFull = PStar := by
    funext ℓ
    have hH_eq : limitHatH B PStar Phat ℓ = limitH B PStar ℓ :=
      limitHatH_eq_limitH_of_eq_mul_unitary B PStar Phat ℓ fun i _ ↦ halign i
    have hH_lim : Filter.Tendsto (fun t ↦ gsH B P' (φ' t) ℓ) Filter.atTop
        (nhds (limitH B PStar ℓ)) := hH_eq ▸ tendsto_gsH_limitHatH B hφ'_PStar hPhat_tend ℓ
    have hFull_top := isTopEigenspaceBasis_of_tendsto_gap_zero
      (fun t ↦ gsH_isHermitian B P' (φ' t) ℓ) (limitH_isHermitian B PStar ℓ) hH_lim
      (fun t ↦ hinex'.1 (φ' t + 1) ℓ) ((tendsto_pi_nhds.mp hψ_tend) ℓ)
      ((inexact_hooi_tendsto_next_trace_gap hc hinex' ℓ).comp hφ'_mono.tendsto_atTop)
    have hcol := colSpace_eq_of_isTopEigenspaceBasis_of_le_or_gap (hk₁ ℓ)
      (limitH_isHermitian B PStar ℓ) hFull_top (hStar_top ℓ) (hgap ℓ)
    have hsin0 : sinThetaFrob (PhatFull ℓ) (PStar ℓ) = 0 :=
      (sinThetaFrob_eq_zero_iff (hPhatFull_st ℓ) (hStar_top ℓ).isUnitaryCols).mpr hcol
    have hsin_tend : Filter.Tendsto (fun t ↦ sinThetaFrob (P' (φ' t + 1) ℓ) (PStar ℓ))
        Filter.atTop (nhds 0) := by
      have h0 : (1 / √2) * ‖PhatFull ℓ * (PhatFull ℓ)ᴴ - PStar ℓ * (PStar ℓ)ᴴ‖ = 0 := by
        rw [← sinThetaFrob_eq_inv_sqrt_two_mul_proj_sub (hPhatFull_st ℓ)
          (hStar_top ℓ).isUnitaryCols, hsin0]
      have hcont : Continuous (fun M : Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ ↦
          (1 / √2) * ‖M * Mᴴ - PStar ℓ * (PStar ℓ)ᴴ‖) :=
        continuous_const.mul
          (((continuous_id.matrix_mul continuous_id.matrix_conjTranspose).sub
            continuous_const).norm)
      have ht := h0 ▸ (hcont.tendsto (PhatFull ℓ)).comp ((tendsto_pi_nhds.mp hψ_tend) ℓ)
      exact ht.congr fun t ↦ (sinThetaFrob_eq_inv_sqrt_two_mul_proj_sub
        (hinex'.1 (φ' t + 1) ℓ) (hStar_top ℓ).isUnitaryCols).symm
    have hnorm0 : Filter.Tendsto (fun t ↦ ‖P' (φ' t + 1) ℓ - PStar ℓ‖) Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hsin_tend.const_mul √2) (fun _ ↦ norm_nonneg _) fun t ↦ ?_
      have hb := (basis_align_frob_bounds (hinex.1 (φ' t + 1) ℓ) (hStar_top ℓ).isUnitaryCols
        (hQ (φ' t + 1) ℓ)).2
      rwa [← sinThetaFrob_mul_unitary_left (P (φ' t + 1) ℓ) (PStar ℓ) (hQ_st (φ' t + 1) ℓ)] at hb
    exact tendsto_nhds_unique ((tendsto_pi_nhds.mp hψ_tend) ℓ)
      (tendsto_iff_norm_sub_tendsto_zero.mpr hnorm0)
  rw [hPhatFull_eq] at hψ_tend
  exact ⟨ψ, hψ, dist_self PStar ▸ hφ'_PStar.dist hψ_tend⟩

/-- Full-sequence convergence of polar-aligned exact HOOI iterates `P j ℓ * Q j ℓ` to an isolated
accumulation point `PStar` under positive spectral gaps on all `m` modes. -/
theorem hooi_aligned_tendsto_of_isolated (hHOOI : IsHOOISeq B P) (hk₁ : ∀ ℓ, 1 ≤ k ℓ)
    {PStar : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ}
    {Q : ℕ → (ℓ : Fin m) → Matrix (Fin (k ℓ)) (Fin (k ℓ)) ℂ}
    (hQ : ∀ j ℓ, IsPolarFactor ((P j ℓ)ᴴ * PStar ℓ) (Q j ℓ))
    (hcluster : MapClusterPt PStar Filter.atTop (fun j ℓ ↦ P j ℓ * Q j ℓ))
    (hisol : ∃ r > 0, ∀ Z ∈ Metric.closedBall PStar r,
      MapClusterPt Z Filter.atTop (fun j ℓ ↦ P j ℓ * Q j ℓ) → Z = PStar)
    (hgap : ∀ ℓ : Fin m, ∀ hk₂ : k ℓ < n ℓ,
      0 < eigGap (limitH_isHermitian B PStar ℓ) (hk₁ ℓ) hk₂) :
    Filter.Tendsto (fun j ℓ ↦ P j ℓ * Q j ℓ) Filter.atTop (nhds PStar) :=
  inexact_hooi_aligned_tendsto_of_isolated zero_lt_one hHOOI.isInexactHOOISeq_one hk₁ hQ hcluster
    hisol hgap

/-- Summability of `j ↦ hooiGap B P j ℓ hk₁ hk₂ * sinThetaFrob (P (j + 1) ℓ) (P j ℓ) ^ 2` for
any sufficient-gain inexact HOOI sequence (`0 < c`). -/
theorem inexact_hooi_summable_sinTheta {c : ℝ} (hc : 0 < c) (hinex : IsInexactHOOISeq B P c)
    (ℓ : Fin m) (hk₁ : 1 ≤ k ℓ) (hk₂ : k ℓ < n ℓ) :
    Summable (fun j ↦ hooiGap B P j ℓ hk₁ hk₂ * sinThetaFrob (P (j + 1) ℓ) (P j ℓ) ^ 2) := by
  have hGS := hinex.isMonotoneGSStepSeq hc.le
  refine Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (hooiGap_nonneg B P j ℓ hk₁ hk₂) (sq_nonneg _)) (fun j ↦ ?_)
    ((inexact_hooi_summable_traceMaxK_sub hc hinex ℓ).mul_left 4)
  obtain ⟨PStar_j, hPStar_j⟩ := exists_isTopEigenspaceBasis (gsH_isHermitian B P j ℓ) hk₂.le
  have htr_star := (isTopEigenspaceBasis_iff_re_trace_eq_traceMaxK (gsH_isHermitian B P j ℓ)
    hPStar_j.isUnitaryCols).mp hPStar_j
  have hub₁ := maxtrace_proj_upper hk₁ hk₂ (gsH_isHermitian B P j ℓ) hPStar_j (hinex.1 j ℓ)
  have hub₂ := maxtrace_proj_upper hk₁ hk₂ (gsH_isHermitian B P j ℓ) hPStar_j
    (hinex.1 (j + 1) ℓ)
  rw [htr_star, ← gsLambda_def, ← eigGap_def _ hk₁ hk₂, ← hooiGap_def] at hub₁
  rw [htr_star, ← eigGap_def _ hk₁ hk₂, ← hooiGap_def] at hub₂
  have htri : sinThetaFrob (P (j + 1) ℓ) (P j ℓ) ≤
      sinThetaFrob (P (j + 1) ℓ) PStar_j + sinThetaFrob (P j ℓ) PStar_j := by
    have ht := sinThetaFrob_triangle (hinex.1 (j + 1) ℓ) hPStar_j.isUnitaryCols (hinex.1 j ℓ)
    rwa [sinThetaFrob_comm hPStar_j.isUnitaryCols (hinex.1 j ℓ)] at ht
  have hsq : sinThetaFrob (P (j + 1) ℓ) (P j ℓ) ^ 2 ≤
      2 * (sinThetaFrob (P (j + 1) ℓ) PStar_j ^ 2 + sinThetaFrob (P j ℓ) PStar_j ^ 2) := by
    have hpow := pow_le_pow_left₀ (sinThetaFrob_nonneg _ _) htri 2
    nlinarith [sq_nonneg (sinThetaFrob (P (j + 1) ℓ) PStar_j - sinThetaFrob (P j ℓ) PStar_j)]
  have hmul : hooiGap B P j ℓ hk₁ hk₂ * sinThetaFrob (P (j + 1) ℓ) (P j ℓ) ^ 2 ≤
      2 * (hooiGap B P j ℓ hk₁ hk₂ * sinThetaFrob (P (j + 1) ℓ) PStar_j ^ 2 +
        hooiGap B P j ℓ hk₁ hk₂ * sinThetaFrob (P j ℓ) PStar_j ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left hsq (hooiGap_nonneg B P j ℓ hk₁ hk₂)]
  linarith [hGS.2 j ℓ]

/-- Summability of `j ↦ hooiGap B P j ℓ hk₁ hk₂ * sinThetaFrob (P (j + 1) ℓ) (P j ℓ) ^ 2` for
any exact HOOI sequence. -/
theorem hooi_summable_sinTheta (hHOOI : IsHOOISeq B P) (ℓ : Fin m) (hk₁ : 1 ≤ k ℓ)
    (hk₂ : k ℓ < n ℓ) :
    Summable (fun j ↦ hooiGap B P j ℓ hk₁ hk₂ * sinThetaFrob (P (j + 1) ℓ) (P j ℓ) ^ 2) :=
  inexact_hooi_summable_sinTheta zero_lt_one hHOOI.isInexactHOOISeq_one ℓ hk₁ hk₂

/-- Summability of the normalized KKT residual series
`j ↦ hooiGap B P j ℓ hk₁ hk₂ * (‖gsH B P j ℓ * P j ℓ - P j ℓ * gsLambda B P j ℓ‖_F² / ‖gsH‖_F²)`
for any sufficient-gain inexact HOOI sequence (`0 < c`). -/
theorem inexact_hooi_summable_residual {c : ℝ} (hc : 0 < c) (hinex : IsInexactHOOISeq B P c)
    (ℓ : Fin m) (hk₁ : 1 ≤ k ℓ) (hk₂ : k ℓ < n ℓ) :
    Summable (fun j ↦ hooiGap B P j ℓ hk₁ hk₂ *
      (‖gsH B P j ℓ * P j ℓ - P j ℓ * gsLambda B P j ℓ‖ ^ 2 / ‖gsH B P j ℓ‖ ^ 2)) := by
  refine Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (hooiGap_nonneg B P j ℓ hk₁ hk₂) (div_nonneg (sq_nonneg _) (sq_nonneg _)))
    (fun j ↦ ?_) ((inexact_hooi_summable_traceMaxK_sub hc hinex ℓ).mul_left 4)
  by_cases hH0 : ‖gsH B P j ℓ‖ = 0
  · have hgap0 : hooiGap B P j ℓ hk₁ hk₂ = 0 :=
      le_antisymm ((hooiGap_le_norm B P j ℓ hk₁ hk₂).trans_eq hH0)
        (hooiGap_nonneg B P j ℓ hk₁ hk₂)
    rw [hgap0, zero_mul]
    have hnn := re_trace_le_traceMaxK (gsH_isHermitian B P j ℓ) (hinex.1 j ℓ)
    rw [← gsLambda_def] at hnn; linarith
  · have hHpos : 0 < ‖gsH B P j ℓ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hH0)
    obtain ⟨PStar_j, hPStar_j⟩ := exists_isTopEigenspaceBasis (gsH_isHermitian B P j ℓ) hk₂.le
    have hn : 0 < n ℓ := lt_of_lt_of_le zero_lt_one (hk₁.trans hk₂.le)
    have hlow := maxtrace_proj_lower hn (gsH_isHermitian B P j ℓ) (hinex.1 j ℓ)
      hPStar_j.isUnitaryCols hPStar_j.invariant
    have hdiam := eigenvalue_max_sub_min_le_two_mul_norm hn (gsH_isHermitian B P j ℓ)
    have hres_le : ‖gsH B P j ℓ * P j ℓ - P j ℓ * gsLambda B P j ℓ‖ ≤
        2 * ‖gsH B P j ℓ‖ * sinThetaFrob (P j ℓ) PStar_j := by
      rw [gsLambda_def]
      exact hlow.trans (mul_le_mul_of_nonneg_right hdiam (sinThetaFrob_nonneg _ _))
    have hsq_le : ‖gsH B P j ℓ * P j ℓ - P j ℓ * gsLambda B P j ℓ‖ ^ 2 / ‖gsH B P j ℓ‖ ^ 2 ≤
        4 * sinThetaFrob (P j ℓ) PStar_j ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hHpos)]
      have hp := pow_le_pow_left₀ (norm_nonneg _) hres_le 2
      linarith [show (2 * ‖gsH B P j ℓ‖ * sinThetaFrob (P j ℓ) PStar_j) ^ 2 =
        4 * sinThetaFrob (P j ℓ) PStar_j ^ 2 * ‖gsH B P j ℓ‖ ^ 2 by ring]
    have hub := maxtrace_proj_upper hk₁ hk₂ (gsH_isHermitian B P j ℓ) hPStar_j (hinex.1 j ℓ)
    rw [(isTopEigenspaceBasis_iff_re_trace_eq_traceMaxK (gsH_isHermitian B P j ℓ)
      hPStar_j.isUnitaryCols).mp hPStar_j, ← gsLambda_def, ← eigGap_def _ hk₁ hk₂,
      ← hooiGap_def] at hub
    calc hooiGap B P j ℓ hk₁ hk₂ *
          (‖gsH B P j ℓ * P j ℓ - P j ℓ * gsLambda B P j ℓ‖ ^ 2 / ‖gsH B P j ℓ‖ ^ 2)
        ≤ hooiGap B P j ℓ hk₁ hk₂ * (4 * sinThetaFrob (P j ℓ) PStar_j ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_le (hooiGap_nonneg B P j ℓ hk₁ hk₂)
      _ = 4 * (hooiGap B P j ℓ hk₁ hk₂ * sinThetaFrob (P j ℓ) PStar_j ^ 2) := by ring
      _ ≤ 4 * (traceMaxK (gsH_isHermitian B P j ℓ) (k ℓ) - RCLike.re (gsLambda B P j ℓ).trace) :=
          mul_le_mul_of_nonneg_left hub (by norm_num)

/-- Summability of the normalized KKT residual series for any exact HOOI sequence. -/
theorem hooi_summable_residual (hHOOI : IsHOOISeq B P) (ℓ : Fin m) (hk₁ : 1 ≤ k ℓ)
    (hk₂ : k ℓ < n ℓ) :
    Summable (fun j ↦ hooiGap B P j ℓ hk₁ hk₂ *
      (‖gsH B P j ℓ * P j ℓ - P j ℓ * gsLambda B P j ℓ‖ ^ 2 / ‖gsH B P j ℓ‖ ^ 2)) :=
  inexact_hooi_summable_residual zero_lt_one hHOOI.isInexactHOOISeq_one ℓ hk₁ hk₂

/-- Full-mode (`k ℓ = n ℓ`) companion: both `sinThetaFrob (P (j + 1) ℓ) (P j ℓ)` and the mode-`ℓ`
KKT residual `gsH B P j ℓ * P j ℓ - P j ℓ * gsLambda B P j ℓ` vanish identically. -/
theorem hooi_full_mode_zero (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ)
    (P : ℕ → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ) (j : ℕ) (ℓ : Fin m)
    (hk : k ℓ = n ℓ) (hPj : (P j ℓ).IsUnitaryCols) (hPj1 : (P (j + 1) ℓ).IsUnitaryCols) :
    sinThetaFrob (P (j + 1) ℓ) (P j ℓ) = 0 ∧
      gsH B P j ℓ * P j ℓ - P j ℓ * gsLambda B P j ℓ = 0 := by
  have hcol : colSpace (P (j + 1) ℓ) = colSpace (P j ℓ) := by
    have h1 : colSpace (P (j + 1) ℓ) = ⊤ := Submodule.eq_top_of_finrank_eq
      ((finrank_colSpace_of_isUnitaryCols hPj1).trans (hk.trans finrank_euclideanSpace_fin.symm))
    have h2 : colSpace (P j ℓ) = ⊤ := Submodule.eq_top_of_finrank_eq
      ((finrank_colSpace_of_isUnitaryCols hPj).trans (hk.trans finrank_euclideanSpace_fin.symm))
    exact h1.trans h2.symm
  have hPP : P j ℓ * (P j ℓ)ᴴ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (finCongr hk)).mp (Matrix.isUnitaryCols_iff.mp hPj)
  refine ⟨(sinThetaFrob_eq_zero_iff hPj1 hPj).mpr hcol, ?_⟩
  rw [gsLambda_def, ← Matrix.mul_assoc (P j ℓ), ← Matrix.mul_assoc (P j ℓ) (P j ℓ)ᴴ, hPP,
    Matrix.one_mul, sub_self]
end ConvergenceTheorems

/-! ### 4. Asymptotic KKT stationarity under uniform eventual spectral gaps -/

section AsymptoticKKT
variable {m : ℕ} {n k : Fin m → ℕ} {B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ}
  {P : ℕ → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ}

/-- If `hooiGap B P j ℓ hk₁ hk₂` is eventually bounded below by `δ₀ > 0` along a sufficient-gain
inexact HOOI sequence (`0 < c`), then `0 < ‖gsH B P j ℓ‖_F` eventually and the normalized KKT
residual `‖gsH B P j ℓ * P j ℓ - P j ℓ * gsLambda B P j ℓ‖_F / ‖gsH B P j ℓ‖_F` tends to `0`. -/
theorem inexact_hooi_tendsto_normalized_residual {c : ℝ} (hc : 0 < c)
    (hinex : IsInexactHOOISeq B P c) (ℓ : Fin m) (hk₁ : 1 ≤ k ℓ) (hk₂ : k ℓ < n ℓ)
    (hgap : ∃ δ₀ > 0, ∀ᶠ j in Filter.atTop, δ₀ ≤ hooiGap B P j ℓ hk₁ hk₂) :
    (∀ᶠ j in Filter.atTop, 0 < ‖gsH B P j ℓ‖) ∧
      Filter.Tendsto
        (fun j ↦ ‖gsH B P j ℓ * P j ℓ - P j ℓ * gsLambda B P j ℓ‖ / ‖gsH B P j ℓ‖)
        Filter.atTop (nhds 0) := by
  obtain ⟨δ₀, hδ₀, hev⟩ := hgap
  have hpos : ∀ᶠ j in Filter.atTop, 0 < ‖gsH B P j ℓ‖ :=
    hev.mono fun j hj ↦ norm_gsH_pos_of_hooiGap_pos B P j ℓ (lt_of_lt_of_le hδ₀ hj)
  let r := fun j ↦ ‖gsH B P j ℓ * P j ℓ - P j ℓ * gsLambda B P j ℓ‖ / ‖gsH B P j ℓ‖
  have hterm0 := (inexact_hooi_summable_residual hc hinex ℓ hk₁ hk₂).tendsto_atTop_zero
  have hr_sq0 : Filter.Tendsto (fun j ↦ r j ^ 2) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hterm0.const_mul δ₀⁻¹) (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    refine hev.mono fun j hj ↦ (le_inv_mul_iff₀ hδ₀).mpr ?_
    simpa only [r, div_pow] using
      mul_le_mul_of_nonneg_right hj (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hr0 : Filter.Tendsto (fun j ↦ √(r j ^ 2)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hr_sq0
  refine ⟨hpos, hr0.congr fun j ↦ ?_⟩
  exact Real.sqrt_sq (div_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Asymptotic KKT residual convergence to `0` for an exact HOOI sequence under a uniform
eventual lower bound on `hooiGap B P j ℓ hk₁ hk₂`. -/
theorem hooi_tendsto_normalized_residual (hHOOI : IsHOOISeq B P) (ℓ : Fin m)
    (hk₁ : 1 ≤ k ℓ) (hk₂ : k ℓ < n ℓ)
    (hgap : ∃ δ₀ > 0, ∀ᶠ j in Filter.atTop, δ₀ ≤ hooiGap B P j ℓ hk₁ hk₂) :
    (∀ᶠ j in Filter.atTop, 0 < ‖gsH B P j ℓ‖) ∧
      Filter.Tendsto
        (fun j ↦ ‖gsH B P j ℓ * P j ℓ - P j ℓ * gsLambda B P j ℓ‖ / ‖gsH B P j ℓ‖)
        Filter.atTop (nhds 0) :=
  inexact_hooi_tendsto_normalized_residual zero_lt_one hHOOI.isInexactHOOISeq_one ℓ hk₁ hk₂ hgap
end AsymptoticKKT

end Papers.arxiv_2605_17793
