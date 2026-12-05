module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Aurèle Gilles, "Convergence rates for
   pivoted QR and LU", arXiv:2607.26863, https://arxiv.org/abs/2607.26863. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26863.FunctionalLU
public import Papers.arxiv_2607_26863.WeightedChebyshev
public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import Mathlib.Analysis.InnerProductSpace.PiL2
import PaperLib.LinearAlgebra.Matrix.Adjugate
import PaperLib.NumericalAnalysis.Approximation.PadeToeplitz
import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Analytic Determinant Bounds and Convergence Rates for Functional Pivoted LU

Formalization of Section 3.3 ("Analytic functions") and Appendix B ("Proof of the analytic
determinant bound") of Marc Aurèle Gilles, *Convergence rates for pivoted QR and LU*
(`arXiv:2607.26863`).

## Main declarations

* `Papers.arxiv_2607_26863.gram_det_le_prod_tail_sum_sq`,
  `Papers.arxiv_2607_26863.norm_det_mul_conjTranspose_le`: Cauchy–Binet / Hadamard Gram tail
  determinant bound and unitary SVD three-factor determinant inequality.
* `Papers.arxiv_2607_26863.analytic_determinant_bound_oneSided`,
  `Papers.arxiv_2607_26863.analytic_determinant_bound_mixed`: geometric determinant bounds for
  one-sided and jointly analytic kernels on Bernstein ellipses.
* `Papers.arxiv_2607_26863.func_lu_analytic_rate_oneSided`,
  `Papers.arxiv_2607_26863.func_lu_analytic_rate_mixed`: geometric convergence rates for
  approximate greedy functional pivoted LU on $[-1, 1]^2$.
* `Papers.arxiv_2607_26863.exists_analytic_determinant_witness`: concrete non-degenerate
  intended-domain witness on $[-1, 1]^2$ and `Complex.bernsteinEllipse 2`.

## Source correspondence

* `lu.tex`, Section 3.3
  and Appendix B:
  * Lemma B.2: `gram_det_le_prod_tail_sum_sq`,
    `norm_det_mul_conjTranspose_le`.
  * Theorem 3.3: `analytic_determinant_bound_oneSided`,
    `analytic_determinant_bound_mixed`.
  * Corollary 3.4: `func_lu_analytic_rate_oneSided`,
    `func_lu_analytic_rate_mixed`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Topology

namespace Papers.arxiv_2607_26863

section AnalyticFiniteVolume

private lemma strictMono_fin_le {a b : ℕ} (f : Fin a → Fin b) (hf : StrictMono f) :
    ∀ r : Fin a, r.val ≤ (f r).val := by
  rintro ⟨r, hr⟩
  induction r with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      exact Nat.lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hr))
        (hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))

private lemma norm_det_sq_le_prod_col_norm_sq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    ‖B.det‖ ^ 2 ≤ ∏ j : Fin n, ∑ i : Fin n, ‖B i j‖ ^ 2 := by
  let v : Fin n → EuclideanSpace ℂ (Fin n) := fun j ↦ WithLp.toLp 2 (fun i ↦ B i j)
  have hgram : Matrix.gram ℂ v = Bᴴ * B := by
    ext j k
    simp only [Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, v]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hdet_re : (Matrix.gram ℂ v).det.re = ‖B.det‖ ^ 2 := by
    rw [hgram, Matrix.det_mul, Matrix.det_conjTranspose, mul_comm,
      complex_mul_star_eq_norm_sq, Complex.ofReal_re]
  have hhad := Matrix.re_det_gram_le_prod_norm_sq (𝕜 := ℂ) v
  change (Matrix.gram ℂ v).det.re ≤ _ at hhad; rw [hdet_re] at hhad
  exact hhad.trans_eq (Finset.prod_congr rfl fun j _ ↦ EuclideanSpace.norm_sq_eq (v j))

/-- **Lemma B.2, Part 1** (`lem:analytic-finite-volume`): Cauchy–Binet / Hadamard tail-sum bound
for the Gram determinant $\det(U U^*)$ of $u_0, \ldots, u_N \in \mathbb{C}^n$. -/
theorem gram_det_le_prod_tail_sum_sq (n N : ℕ)
    (u : Fin (N + 1) → EuclideanSpace ℂ (Fin n)) :
    let U : Matrix (Fin n) (Fin (N + 1)) ℂ := Matrix.of fun i j ↦ u j i
    0 ≤ (U * Uᴴ).det.re ∧
      (U * Uᴴ).det.re ≤
        ∏ r : Fin n,
          ∑ m ∈ Finset.univ.filter (fun m : Fin (N + 1) ↦ r.val ≤ m.val), ‖u m‖ ^ 2 := by
  intro U
  have hdet_eq :
      (U * Uᴴ).det.re = ∑ e : Fin n ↪o Fin (N + 1), ‖(U.submatrix id e).det‖ ^ 2 := by
    rw [Matrix.det_mul_eq_sum_fin_orderEmb U Uᴴ, Complex.re_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hsub : Uᴴ.submatrix e id = (U.submatrix id e)ᴴ := rfl
    rw [hsub, Matrix.det_conjTranspose, complex_mul_star_eq_norm_sq, Complex.ofReal_re]
  refine ⟨hdet_eq ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, ?_⟩
  rw [hdet_eq]
  have hhad : ∑ e : Fin n ↪o Fin (N + 1), ‖(U.submatrix id e).det‖ ^ 2 ≤
        ∑ e : Fin n ↪o Fin (N + 1), ∏ r : Fin n, ‖u (e r)‖ ^ 2 :=
    Finset.sum_le_sum fun e _ ↦ (norm_det_sq_le_prod_col_norm_sq (U.submatrix id e)).trans_eq
      (Finset.prod_congr rfl fun r _ ↦ (EuclideanSpace.norm_sq_eq (u (e r))).symm)
  let S : Fin n → Finset (Fin (N + 1)) :=
    fun r ↦ Finset.univ.filter (fun m : Fin (N + 1) ↦ r.val ≤ m.val)
  let ι := (r : Fin n) → {m : Fin (N + 1) // m ∈ S r}
  let φ : (Fin n ↪o Fin (N + 1)) → ι := fun e r ↦
    ⟨e r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, strictMono_fin_le e e.strictMono r⟩⟩
  have hφ_inj : Function.Injective φ := fun e₁ e₂ h12 ↦
    DFunLike.ext e₁ e₂ fun r ↦ congrArg Subtype.val (congrFun h12 r)
  have hsum_le : ∑ e : Fin n ↪o Fin (N + 1), ∏ r : Fin n, ‖u (e r)‖ ^ 2 ≤
        ∑ f : ι, ∏ r : Fin n, ‖u (f r).1‖ ^ 2 := by
    rw [← Finset.sum_image (f := fun f : ι ↦ ∏ r : Fin n, ‖u (f r).1‖ ^ 2)
      (fun x _ y _ h ↦ hφ_inj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  have hprod_sum :
      (∏ r : Fin n, ∑ m ∈ S r, ‖u m‖ ^ 2) = ∑ f : ι, ∏ r : Fin n, ‖u (f r).1‖ ^ 2 := by
    have hcoe : (∏ r : Fin n, ∑ m ∈ S r, ‖u m‖ ^ 2) =
          ∏ r : Fin n, ∑ m : {x : Fin (N + 1) // x ∈ S r}, ‖u m.1‖ ^ 2 :=
      Finset.prod_congr rfl fun r _ ↦ (Finset.sum_coe_sort (S r) (fun m ↦ ‖u m‖ ^ 2)).symm
    change (∏ r : Fin n, ∑ m ∈ S r, ‖u m‖ ^ 2) = _
    rw [hcoe]; exact Fintype.prod_sum (fun r (m : {x : Fin (N + 1) // x ∈ S r}) ↦ ‖u m.1‖ ^ 2)
  exact hhad.trans (hsum_le.trans_eq hprod_sum.symm)

private lemma sum_norm_sq_eq_trace_re {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ) :
    ∑ i : Fin p, ∑ j : Fin q, ‖M i j‖ ^ 2 = (M * Mᴴ).trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply, Complex.re_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_apply, complex_mul_star_eq_norm_sq, Complex.ofReal_re]

private lemma sum_norm_sq_unitary_conj {p q : ℕ}
    (Z₁ : Matrix.unitaryGroup (Fin p) ℂ) (C : Matrix (Fin p) (Fin q) ℂ)
    (Z₂ : Matrix.unitaryGroup (Fin q) ℂ) :
    ∑ i : Fin p, ∑ j : Fin q,
        ‖((Z₁ : Matrix (Fin p) (Fin p) ℂ)ᴴ * C * (Z₂ : Matrix (Fin q) (Fin q) ℂ)) i j‖ ^ 2 =
      ∑ i : Fin p, ∑ j : Fin q, ‖C i j‖ ^ 2 := by
  have hZ₁ : (Z₁ : Matrix (Fin p) (Fin p) ℂ) * (Z₁ : Matrix (Fin p) (Fin p) ℂ)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp Z₁.2]
  have hZ₂ : (Z₂ : Matrix (Fin q) (Fin q) ℂ) * (Z₂ : Matrix (Fin q) (Fin q) ℂ)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp Z₂.2]
  let M : Matrix (Fin p) (Fin q) ℂ := C * (Z₂ : Matrix (Fin q) (Fin q) ℂ)
  have hM : ∑ i : Fin p, ∑ j : Fin q, ‖M i j‖ ^ 2 = ∑ i : Fin p, ∑ j : Fin q, ‖C i j‖ ^ 2 := by
    rw [sum_norm_sq_eq_trace_re, sum_norm_sq_eq_trace_re]
    have hmul : M * Mᴴ = C * Cᴴ := by
      simp only [M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Z₂ : Matrix (Fin q) (Fin q) ℂ), hZ₂, Matrix.one_mul]
    rw [hmul]
  have hconj_eq : ∀ {a b : ℕ} (N : Matrix (Fin a) (Fin b) ℂ),
      ∑ i : Fin b, ∑ j : Fin a, ‖Nᴴ i j‖ ^ 2 = ∑ i : Fin a, ∑ j : Fin b, ‖N i j‖ ^ 2 :=
    fun N ↦ by rw [Finset.sum_comm]; simp
  rw [Matrix.mul_assoc, ← hM, ← hconj_eq M, ← hconj_eq ((Z₁ : Matrix (Fin p) (Fin p) ℂ)ᴴ * M),
    sum_norm_sq_eq_trace_re, sum_norm_sq_eq_trace_re, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose]
  have hmul2 : ((Z₁ : Matrix (Fin p) (Fin p) ℂ)ᴴ * M)ᴴ * ((Z₁ : Matrix (Fin p) (Fin p) ℂ)ᴴ * M) =
        Mᴴ * M := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Z₁ : Matrix (Fin p) (Fin p) ℂ), hZ₁, Matrix.one_mul]
  rw [hmul2]

private lemma norm_det_unitary {n : ℕ} (W : Matrix.unitaryGroup (Fin n) ℂ) :
    ‖(W : Matrix (Fin n) (Fin n) ℂ).det‖ = 1 := by
  have hW : (W : Matrix (Fin n) (Fin n) ℂ) * (W : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp W.2]
  have hdet := congrArg Matrix.det hW
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one,
    complex_mul_star_eq_norm_sq, ← Complex.ofReal_one, Complex.ofReal_inj] at hdet
  exact (sq_eq_one_iff.mp hdet).resolve_right
    (by linarith [norm_nonneg (W : Matrix (Fin n) (Fin n) ℂ).det])

private lemma re_det_gram_of_isUnitaryFullSVD {n p : ℕ}
    {U : Matrix (Fin n) (Fin p) ℂ} {W : Matrix.unitaryGroup (Fin n) ℂ}
    {σ : Fin (min n p) → ℝ} {Z : Matrix.unitaryGroup (Fin p) ℂ}
    (hSVD : Matrix.IsUnitaryFullSVD U W σ Z) : (U * Uᴴ).det.re =
      (∏ i : Fin n, if h : (i : ℕ) < min n p then σ ⟨i, h⟩ else 0) ^ 2 := by
  let d : Fin n → ℝ := fun i ↦ if h : (i : ℕ) < min n p then σ ⟨i, h⟩ else 0
  have hgram := Matrix.mul_conjTranspose_mul_eq_of_isUnitaryFullSVD hSVD
  rw [Matrix.rectDiagMatrix_mul_conjTranspose] at hgram
  have hdiag_eq : (Matrix.diagonal fun i : Fin n ↦
          if h : (i : ℕ) < min n p then (σ ⟨i, h⟩ : ℂ) * star (σ ⟨i, h⟩ : ℂ) else 0) =
        Matrix.diagonal fun i : Fin n ↦ ((d i ^ 2 : ℝ) : ℂ) := by
    congr 1; funext i
    by_cases h : (i : ℕ) < min n p
    · simp only [d, h, ↓reduceDIte, sq, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    · simp only [d, h, ↓reduceDIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Complex.ofReal_zero]
  have hgram' := hgram.trans (congrArg (fun M ↦ (W : Matrix (Fin n) (Fin n) ℂ) * M) hdiag_eq)
  have hWne : (W : Matrix (Fin n) (Fin n) ℂ).det ≠ 0 :=
    norm_ne_zero_iff.mp (norm_det_unitary W ▸ one_ne_zero)
  have hdet_eq : (U * Uᴴ).det = (((∏ i : Fin n, d i) ^ 2 : ℝ) : ℂ) := by
    have hdet := congrArg Matrix.det hgram'
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm (W : Matrix (Fin n) (Fin n) ℂ).det] at hdet
    rw [mul_right_cancel₀ hWne hdet, Matrix.det_diagonal]; push_cast; rw [← Finset.prod_pow]
  rw [hdet_eq, Complex.ofReal_re]

/-- **Lemma B.2, Part 2** (`lem:analytic-finite-volume`): determinant inequality for a three-factor
matrix product $U C V^*$. -/
theorem norm_det_mul_conjTranspose_le (n p q : ℕ) (hn : 1 ≤ n)
    (U : Matrix (Fin n) (Fin p) ℂ) (C : Matrix (Fin p) (Fin q) ℂ)
    (V : Matrix (Fin n) (Fin q) ℂ) : ‖(U * C * Vᴴ).det‖ ≤
      ((Real.sqrt (∑ i : Fin p, ∑ j : Fin q, ‖C i j‖ ^ 2)) / Real.sqrt n) ^ n *
        Real.sqrt ((U * Uᴴ).det.re * (V * Vᴴ).det.re) := by
  obtain ⟨W_U, Z_U, σ_U, hSVD_U, _⟩ := Matrix.exists_unitary_full_svd U
  obtain ⟨W_V, Z_V, σ_V, hSVD_V, _⟩ := Matrix.exists_unitary_full_svd V
  obtain ⟨hσU, _, hU_eq⟩ := (Matrix.isUnitaryFullSVD_def U W_U σ_U Z_U).mp hSVD_U
  obtain ⟨hσV, _, hV_eq⟩ := (Matrix.isUnitaryFullSVD_def V W_V σ_V Z_V).mp hSVD_V
  let S_U : Matrix (Fin n) (Fin p) ℂ := Matrix.rectDiagMatrix fun i ↦ (σ_U i : ℂ)
  let S_V : Matrix (Fin n) (Fin q) ℂ := Matrix.rectDiagMatrix fun i ↦ (σ_V i : ℂ)
  let C' : Matrix (Fin p) (Fin q) ℂ :=
    (Z_U : Matrix (Fin p) (Fin p) ℂ)ᴴ * C * (Z_V : Matrix (Fin q) (Fin q) ℂ)
  have hUCV_eq : U * C * Vᴴ = (W_U : Matrix (Fin n) (Fin n) ℂ) * (S_U * C' * S_Vᴴ) *
      (W_V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    rw [hU_eq, hV_eq]; dsimp only [C', S_U, S_V]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]; rfl
  have hdet_norm : ‖(U * C * Vᴴ).det‖ = ‖(S_U * C' * S_Vᴴ).det‖ := by
    rw [hUCV_eq, Matrix.det_mul, Matrix.det_mul, norm_mul, norm_mul, norm_det_unitary W_U,
      one_mul, Matrix.det_conjTranspose, norm_star, norm_det_unitary W_V, mul_one]
  let d_U : Fin n → ℝ := fun i ↦ if h : (i : ℕ) < min n p then σ_U ⟨i, h⟩ else 0
  let d_V : Fin n → ℝ := fun j ↦ if h : (j : ℕ) < min n q then σ_V ⟨j, h⟩ else 0
  have hdU_nn : ∀ i : Fin n, 0 ≤ d_U i := fun i ↦ by dsimp [d_U]; split_ifs with h <;> simp [hσU]
  have hdV_nn : ∀ j : Fin n, 0 ≤ d_V j := fun j ↦ by dsimp [d_V]; split_ifs with h <;> simp [hσV]
  let H : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j ↦ if h : (i : ℕ) < p ∧ (j : ℕ) < q then C' ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
  have hS_eq : S_U * C' * S_Vᴴ = Matrix.diagonal (fun i : Fin n ↦ (d_U i : ℂ)) * H *
      Matrix.diagonal (fun j : Fin n ↦ (d_V j : ℂ)) := by
    ext i j; rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_apply]
    have hrow : ∀ k : Fin q,
        (S_U * C') i k = (d_U i : ℂ) * (if hp : (i : ℕ) < p then C' ⟨i, hp⟩ k else 0) := by
      intro k; rw [Matrix.mul_apply]
      by_cases hp : (i : ℕ) < p
      · rw [dite_eq_left hp, Finset.sum_eq_single ⟨i, hp⟩]
        · simp only [S_U, Matrix.rectDiagMatrix_apply, ↓reduceDIte, d_U, Nat.lt_min.2 ⟨i.2, hp⟩]
        · intro l _ hl; simp only [S_U, Matrix.rectDiagMatrix_apply]
          have hz : (if h : (i : ℕ) = (l : ℕ) then
              (σ_U ⟨i, Nat.lt_min.2 ⟨i.2, h ▸ l.2⟩⟩ : ℂ) else 0) = 0 :=
            dite_eq_right (fun h ↦ hl (Fin.ext h).symm)
          rw [hz, zero_mul]
        · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
      · rw [dite_eq_right hp, mul_zero]
        exact Finset.sum_eq_zero fun l _ ↦ by
          simp only [S_U, Matrix.rectDiagMatrix_apply]
          have hz : (if h : (i : ℕ) = (l : ℕ) then
              (σ_U ⟨i, Nat.lt_min.2 ⟨i.2, h ▸ l.2⟩⟩ : ℂ) else 0) = 0 :=
            dite_eq_right (fun h ↦ by omega)
          rw [hz, zero_mul]
    simp_rw [hrow, Matrix.conjTranspose_apply, S_V, Matrix.rectDiagMatrix_apply]
    by_cases hq : (j : ℕ) < q
    · rw [Finset.sum_eq_single ⟨j, hq⟩]
      · by_cases hp : (i : ℕ) < p
        · simp only [H, Matrix.of_apply, hp, hq, and_self, ↓reduceDIte, d_U,
            Nat.lt_min.2 ⟨i.2, hp⟩, d_V, Nat.lt_min.2 ⟨j.2, hq⟩, Complex.star_def,
            Complex.conj_ofReal]
        · simp [H, hp]
      · intro k _ hk
        have hz : (if h : (j : ℕ) = (k : ℕ) then
            (σ_V ⟨j, Nat.lt_min.2 ⟨j.2, h ▸ k.2⟩⟩ : ℂ) else 0) = 0 :=
          dite_eq_right (fun h ↦ hk (Fin.ext h).symm)
        rw [hz, star_zero, mul_zero]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    · have hdV0 : d_V j = 0 := dite_eq_right (fun h ↦ hq (Nat.lt_min.mp h).2)
      rw [hdV0, Complex.ofReal_zero, mul_zero]
      exact Finset.sum_eq_zero fun k _ ↦ by
        have hz : (if h : (j : ℕ) = (k : ℕ) then
            (σ_V ⟨j, Nat.lt_min.2 ⟨j.2, h ▸ k.2⟩⟩ : ℂ) else 0) = 0 :=
          dite_eq_right (fun h ↦ by omega)
        rw [hz, star_zero, mul_zero]
  have hS_norm : ‖(S_U * C' * S_Vᴴ).det‖ =
      (∏ i : Fin n, d_U i) * ‖H.det‖ * (∏ j : Fin n, d_V j) := by
    rw [hS_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
      norm_mul, norm_mul, norm_prod, norm_prod]
    congr 1
    · congr 1; exact Finset.prod_congr rfl fun i _ ↦ by simp [Real.norm_of_nonneg (hdU_nn i)]
    · exact Finset.prod_congr rfl fun j _ ↦ by simp [Real.norm_of_nonneg (hdV_nn j)]
  have hH_hs : ∑ i : Fin n, ∑ j : Fin n, ‖H i j‖ ^ 2 ≤ ∑ i : Fin p, ∑ j : Fin q, ‖C i j‖ ^ 2 := by
    rw [← sum_norm_sq_unitary_conj Z_U C Z_V]
    change ∑ i : Fin n, ∑ j : Fin n, ‖H i j‖ ^ 2 ≤ ∑ i : Fin p, ∑ j : Fin q, ‖C' i j‖ ^ 2
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    let S := Finset.univ.filter (fun x : Fin n × Fin n ↦ (x.1 : ℕ) < p ∧ (x.2 : ℕ) < q)
    let T := Finset.univ.filter (fun y : Fin p × Fin q ↦ (y.1 : ℕ) < n ∧ (y.2 : ℕ) < n)
    have hfilter : (∑ x : Fin n × Fin n, ‖H x.1 x.2‖ ^ 2) = ∑ x ∈ S, ‖H x.1 x.2‖ ^ 2 := by
      rw [Finset.sum_filter_of_ne]
      intro x _ hx_ne; by_contra hx; exact hx_ne (by dsimp [H]; rw [dite_eq_right hx]; simp)
    have hbij : (∑ x ∈ S, ‖H x.1 x.2‖ ^ 2) = ∑ y ∈ T, ‖C' y.1 y.2‖ ^ 2 := Finset.sum_bij
      (fun x hx ↦ (⟨x.1, (Finset.mem_filter.mp hx).2.1⟩, ⟨x.2, (Finset.mem_filter.mp hx).2.2⟩))
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1.2, x.2.2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (Fin.ext (congrArg (fun y : Fin p × Fin q ↦ (y.1 : ℕ)) h))
        (Fin.ext (congrArg (fun y : Fin p × Fin q ↦ (y.2 : ℕ)) h)))
      (fun y hy ↦ ⟨(⟨y.1, (Finset.mem_filter.mp hy).2.1⟩, ⟨y.2, (Finset.mem_filter.mp hy).2.2⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.1.2, y.2.2⟩, rfl⟩)
      (fun x hx ↦ by simp [H, (Finset.mem_filter.mp hx).2])
    exact (hfilter.trans hbij).trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun _ _ _ ↦ sq_nonneg _)
  have hH_det :
      ‖H.det‖ ≤ ((Real.sqrt (∑ i : Fin p, ∑ j : Fin q, ‖C i j‖ ^ 2)) / Real.sqrt n) ^ n := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← pow_mul, mul_comm n 2, pow_mul, div_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sq_sqrt hn_pos.le]
    exact (Matrix.norm_det_sq_le_hilbertSchmidt_div_pow hn H).trans
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hH_hs hn_pos.le) n)
  have hsqrt_gram : Real.sqrt ((U * Uᴴ).det.re * (V * Vᴴ).det.re) =
      (∏ i : Fin n, d_U i) * (∏ j : Fin n, d_V j) := by
    rw [re_det_gram_of_isUnitaryFullSVD hSVD_U, re_det_gram_of_isUnitaryFullSVD hSVD_V, ← mul_pow]
    exact Real.sqrt_sq (mul_nonneg (Finset.prod_nonneg fun i _ ↦ hdU_nn i)
      (Finset.prod_nonneg fun j _ ↦ hdV_nn j))
  rw [hdet_norm, hS_norm, hsqrt_gram]
  calc (∏ i : Fin n, d_U i) * ‖H.det‖ * (∏ j : Fin n, d_V j)
      = ‖H.det‖ * ((∏ i : Fin n, d_U i) * (∏ j : Fin n, d_V j)) := by ring
    _ ≤ ((Real.sqrt (∑ i : Fin p, ∑ j : Fin q, ‖C i j‖ ^ 2)) / Real.sqrt n) ^ n *
          ((∏ i : Fin n, d_U i) * (∏ j : Fin n, d_V j)) :=
        mul_le_mul_of_nonneg_right hH_det (mul_nonneg (Finset.prod_nonneg fun i _ ↦ hdU_nn i)
          (Finset.prod_nonneg fun j _ ↦ hdV_nn j))

end AnalyticFiniteVolume

section AnalyticDeterminantBounds

private lemma gram_chebyshev_det_le (n N : ℕ) {ρ : ℝ} (hρ : 1 < ρ)
    (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) :
    let u : Fin (N + 1) → EuclideanSpace ℂ (Fin n) := fun m ↦ WithLp.toLp 2 (fun i : Fin n ↦
      ((chebyshevWeight m * ρ ^ (-(m : ℤ)) * (Polynomial.Chebyshev.T ℝ m).eval (x i) : ℝ) : ℂ))
    let U : Matrix (Fin n) (Fin (N + 1)) ℂ := Matrix.of fun i j ↦ u j i
    (U * Uᴴ).det.re ≤ (4 * (n : ℝ) / (1 - ρ ^ (-2 : ℤ))) ^ n * (ρ ^ (-1 : ℤ)) ^ (n * (n - 1)) := by
  intro u U
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  let q2 : ℝ := ρ ^ (-2 : ℤ)
  have hq2_nn : 0 ≤ q2 := zpow_nonneg hρ0.le _
  have hq2_lt : q2 < 1 := by
    dsimp [q2]; rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, inv_lt_one_iff₀]
    exact Or.inr (one_lt_pow₀ hρ two_ne_zero)
  have hu_norm : ∀ m : Fin (N + 1), ‖u m‖ ^ 2 ≤ 4 * (n : ℝ) * q2 ^ m.val := fun m ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin n, ‖u m i‖ ^ 2 ≤ 4 * q2 ^ m.val := fun i ↦ by
      have hu_eq : u m i = ((chebyshevWeight m * ρ ^ (-(m.val : ℤ)) *
          (Polynomial.Chebyshev.T ℝ m).eval (x i) : ℝ) : ℂ) := rfl
      rw [hu_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hw : chebyshevWeight m ^ 2 ≤ 4 := by
        have hle := chebyshevWeight_le_two m; nlinarith [chebyshevWeight_nonneg m]
      have hT : (Polynomial.Chebyshev.T ℝ m).eval (x i) ^ 2 ≤ 1 := by
        have habs := abs_eval_T_real_le_one m (hx i)
        nlinarith [sq_abs ((Polynomial.Chebyshev.T ℝ m).eval (x i)),
          abs_nonneg ((Polynomial.Chebyshev.T ℝ m).eval (x i))]
      have hpow : (ρ ^ (-(m.val : ℤ))) ^ 2 = q2 ^ m.val := by
        dsimp [q2]; rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]; congr 1; ring
      rw [mul_pow, mul_pow, hpow]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hw (pow_nonneg hq2_nn _)) hT
        (sq_nonneg _) (by positivity)).trans_eq (mul_one _)
    exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  have htail_r : ∀ r : Fin n,
      (∑ m ∈ Finset.univ.filter (fun m : Fin (N + 1) ↦ r.val ≤ m.val), ‖u m‖ ^ 2) ≤
        (4 * (n : ℝ) / (1 - q2)) * q2 ^ r.val := fun r ↦ by
    let S := Finset.univ.filter (fun m : Fin (N + 1) ↦ r.val ≤ m.val)
    let ψ : {m : Fin (N + 1) // m ∈ S} → ℕ := fun m ↦ m.1.val - r.val
    have hψ_inj : Function.Injective ψ := fun m₁ m₂ h12 ↦ by
      have h₁ := (Finset.mem_filter.mp m₁.2).2; have h₂ := (Finset.mem_filter.mp m₂.2).2
      dsimp [ψ] at h12; exact Subtype.ext (Fin.ext (by omega))
    have hsum1 : ∑ m ∈ S, ‖u m‖ ^ 2 ≤
        ∑ m : {m : Fin (N + 1) // m ∈ S}, 4 * (n : ℝ) * q2 ^ (r.val + ψ m) := by
      rw [← Finset.sum_coe_sort S (fun m ↦ ‖u m‖ ^ 2)]; refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [Nat.add_sub_cancel' (Finset.mem_filter.mp m.2).2]; exact hu_norm m.1
    have hshift : (fun k : ℕ ↦ 4 * (n : ℝ) * q2 ^ (r.val + k)) =
        fun k : ℕ ↦ (4 * (n : ℝ) * q2 ^ r.val) * q2 ^ k := by ext k; rw [pow_add]; ring
    have hgeom_sum : Summable (fun k : ℕ ↦ 4 * (n : ℝ) * q2 ^ (r.val + k)) :=
      hshift ▸ (summable_geometric_of_lt_one hq2_nn hq2_lt).mul_left _
    have hsum2 : ∑ m : {m : Fin (N + 1) // m ∈ S}, 4 * (n : ℝ) * q2 ^ (r.val + ψ m) ≤
        ∑' k : ℕ, 4 * (n : ℝ) * q2 ^ (r.val + k) := by
      rw [← Finset.sum_image (f := fun k : ℕ ↦ 4 * (n : ℝ) * q2 ^ (r.val + k))
        (fun x _ y _ h ↦ hψ_inj h)]
      exact hgeom_sum.sum_le_tsum _ fun _ _ ↦ by positivity
    exact hsum1.trans (hsum2.trans_eq
      (by rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one hq2_nn hq2_lt]; ring))
  have hgram := (gram_det_le_prod_tail_sum_sq n N u).2
  have hprod_le : (∏ r : Fin n, ∑ m ∈ Finset.univ.filter (fun m : Fin (N + 1) ↦ r.val ≤ m.val),
      ‖u m‖ ^ 2) ≤ ∏ r : Fin n, (4 * (n : ℝ) / (1 - q2)) * q2 ^ r.val :=
    Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (fun r _ ↦ htail_r r)
  have hprod_eq : (∏ r : Fin n, (4 * (n : ℝ) / (1 - q2)) * q2 ^ r.val) =
      (4 * (n : ℝ) / (1 - q2)) ^ n * (ρ ^ (-1 : ℤ)) ^ (n * (n - 1)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have hsum_id : (∑ r : Fin n, r.val) = n * (n - 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) n, Finset.sum_range_id]
    rw [Finset.prod_pow_eq_pow_sum, hsum_id]
    rcases Nat.even_mul_pred_self n with ⟨k, hk⟩
    rw [show n * (n - 1) = 2 * k by omega, Nat.mul_div_right k two_pos, pow_mul]
    congr 1; dsimp [q2]; rw [← zpow_natCast (ρ ^ (-1 : ℤ)) 2, ← zpow_mul]; rfl
  exact hgram.trans (hprod_le.trans_eq hprod_eq)

private lemma rpow_neg_sub_one_div_two_pow {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 1 ≤ n) :
    (ρ ^ (-((n : ℝ) - 1) / 2)) ^ (2 * n) = (ρ ^ (-1 : ℤ)) ^ (n * (n - 1)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_pred hn
  have hexp : (-((n : ℝ) - 1) / 2) * ((2 * n : ℕ) : ℝ) =
      ((-1 : ℤ) : ℝ) * ((n * (n - 1) : ℕ) : ℝ) := by push_cast; rw [hcast]; ring
  rw [hexp, Real.rpow_mul hρ.le, Real.rpow_intCast, Real.rpow_natCast]

private lemma det_rpow_le_of_approx {n : ℕ} (hn : 1 ≤ n) (M_mat : Matrix (Fin n) (Fin n) ℝ)
    (A_N : ℕ → Matrix (Fin n) (Fin n) ℂ) {R : ℝ} (hR : 0 ≤ R)
    (htend : ∀ i j : Fin n, Filter.Tendsto (fun N ↦ A_N N i j) Filter.atTop
      (𝓝 ((M_mat.map Complex.ofReal) i j)))
    (hbound : ∀ N : ℕ, ‖(A_N N).det‖ ^ 2 ≤ (R ^ n) ^ 2) :
    |M_mat.det| ^ (1 / (n : ℝ)) ≤ R := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have htend_mat : Filter.Tendsto A_N Filter.atTop (𝓝 (M_mat.map Complex.ofReal)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ htend i j
  have htend_det : Filter.Tendsto (fun N ↦ ‖(A_N N).det‖) Filter.atTop
      (𝓝 ‖(M_mat.map Complex.ofReal).det‖) :=
    (Continuous.norm (Continuous.matrix_det continuous_id)).continuousAt.tendsto.comp htend_mat
  have hdet_le : ‖(M_mat.map Complex.ofReal).det‖ ≤ R ^ n := by
    refine le_of_tendsto htend_det ?_
    filter_upwards with N
    exact le_of_pow_le_pow_left₀ two_ne_zero (pow_nonneg hR n) (hbound N)
  have hAdet_eq : ‖(M_mat.map Complex.ofReal).det‖ = |M_mat.det| := by
    have hmap : (M_mat.map Complex.ofReal).det = (M_mat.det : ℂ) :=
      (RingHom.map_det Complex.ofRealHom M_mat).symm
    rw [hmap, Complex.norm_real, Real.norm_eq_abs]
  rw [← hAdet_eq]
  exact (Real.rpow_le_rpow (norm_nonneg _) hdet_le (by positivity : 0 ≤ 1 / (n : ℝ))).trans_eq
    (by rw [← Real.rpow_natCast, ← Real.rpow_mul hR, mul_one_div_cancel hn_pos.ne', Real.rpow_one])

/-- **Theorem 3.3, Part 1** (`thm:analytic-determinant`): determinant bound under one-sided
analyticity on `Complex.bernsteinEllipse ρ` ($\rho > 1$). -/
theorem analytic_determinant_bound_oneSided {n : ℕ} (hn : 1 ≤ n) {ρ M : ℝ} (hρ : 1 < ρ)
    (f : ℝ → ℝ → ℝ) (fTilde : ℝ → ℂ → ℂ) (hf : IsAnalyticBoundedX f fTilde ρ M)
    (x y : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1)
    (hy : ∀ j, y j ∈ Set.Icc (-1 : ℝ) 1) : |(sampleMatrix f x y).det| ^ (1 / (n : ℝ)) ≤
      (2 * M * Real.sqrt n / Real.sqrt (1 - ρ ^ (-2 : ℤ))) * ρ ^ (-((n : ℝ) - 1) / 2) := by
  obtain ⟨hf_diff, hf_ext, hf_bdd, hM⟩ := (isAnalyticBoundedX_def f fTilde ρ M).mp hf
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1q2_pos : 0 < 1 - ρ ^ (-2 : ℤ) := by
    rw [sub_pos, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, inv_lt_one_iff₀]
    exact Or.inr (one_lt_pow₀ hρ two_ne_zero)
  choose b hb_sum hb_tsum hb_hasSum _ _ using fun j : Fin n ↦
    weighted_chebyshev_univariate hρ (fun t ↦ (f t (y j) : ℂ)) (fTilde (y j))
      (hf_diff (y j) (hy j)) (fun t ht ↦ hf_ext t ht (y j) (hy j)) (hf_bdd (y j) (hy j))
  let u : ℕ → EuclideanSpace ℂ (Fin n) := fun m ↦ WithLp.toLp 2 (fun i : Fin n ↦
      ((chebyshevWeight m * ρ ^ (-(m : ℤ)) * (Polynomial.Chebyshev.T ℝ m).eval (x i) : ℝ) : ℂ))
  let A_N : ℕ → Matrix (Fin n) (Fin n) ℂ := fun N ↦ (Matrix.of fun i (m : Fin (N + 1)) ↦ u m i) *
      (Matrix.of fun (m : Fin (N + 1)) j ↦ b j m)
  let R₀ : ℝ := (2 * M * Real.sqrt n / Real.sqrt (1 - ρ ^ (-2 : ℤ))) * ρ ^ (-((n : ℝ) - 1) / 2)
  refine det_rpow_le_of_approx hn (sampleMatrix f x y) A_N (by positivity) (fun i j ↦ ?_)
    (fun N ↦ ?_)
  · refine ((hb_hasSum j (x i) (hx i)).tendsto_sum_nat.comp
      (Filter.tendsto_add_atTop_nat 1)).congr fun N ↦ ?_
    simp only [Function.comp_apply, A_N, Matrix.mul_apply, Matrix.of_apply,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hu_eq : u m i = ((chebyshevWeight m * ρ ^ (-(m : ℤ)) *
        (Polynomial.Chebyshev.T ℝ m).eval (x i) : ℝ) : ℂ) := rfl
    rw [hu_eq]; push_cast; ring
  · let U_N : Matrix (Fin n) (Fin (N + 1)) ℂ := Matrix.of fun i (m : Fin (N + 1)) ↦ u m i
    let B_N : Matrix (Fin (N + 1)) (Fin n) ℂ := Matrix.of fun (m : Fin (N + 1)) j ↦ b j m
    have hAN_eq : A_N N = U_N * B_N * (1 : Matrix (Fin n) (Fin n) ℂ)ᴴ := by simp [A_N, U_N, B_N]
    have hsvd := norm_det_mul_conjTranspose_le n (N + 1) n hn U_N B_N 1
    rw [← hAN_eq, show ((1 : Matrix (Fin n) (Fin n) ℂ) *
      (1 : Matrix (Fin n) (Fin n) ℂ)ᴴ).det.re = 1 by simp, mul_one] at hsvd
    have hB_hs : ∑ m : Fin (N + 1), ∑ j : Fin n, ‖B_N m j‖ ^ 2 ≤ (n : ℝ) * M ^ 2 := by
      rw [Finset.sum_comm]
      calc
        ∑ j : Fin n, ∑ m : Fin (N + 1), ‖b j m‖ ^ 2
          = ∑ j : Fin n, ∑ m ∈ Finset.range (N + 1), ‖b j m‖ ^ 2 :=
              Finset.sum_congr rfl fun j _ ↦
                Fin.sum_univ_eq_sum_range (fun m ↦ ‖b j m‖ ^ 2) (n := N + 1)
        _ ≤ ∑ j : Fin n, ∑' m : ℕ, ‖b j m‖ ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ (hb_sum j).sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)
        _ ≤ ∑ j : Fin n, M ^ 2 := Finset.sum_le_sum fun j _ ↦ hb_tsum j
        _ = (n : ℝ) * M ^ 2 := by simp
    have hB_factor :
        (Real.sqrt (∑ m : Fin (N + 1), ∑ j : Fin n, ‖B_N m j‖ ^ 2)) / Real.sqrt n ≤ M := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)]
      exact (Real.sqrt_le_sqrt hB_hs).trans_eq
        (by rw [Real.sqrt_mul hn_pos.le, Real.sqrt_sq hM, mul_comm])
    have hR₀_pow : (R₀ ^ n) ^ 2 = (M ^ n) ^ 2 * ((4 * (n : ℝ) / (1 - ρ ^ (-2 : ℤ))) ^ n *
        (ρ ^ (-1 : ℤ)) ^ (n * (n - 1))) := by
      rw [← pow_mul, mul_comm n 2, pow_mul]
      have hsq : R₀ ^ 2 =
          M ^ 2 * (4 * (n : ℝ) / (1 - ρ ^ (-2 : ℤ))) * (ρ ^ (-((n : ℝ) - 1) / 2)) ^ 2 := by
        dsimp [R₀]
        rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt h1q2_pos.le]
        ring
      rw [hsq, mul_pow, mul_pow, ← pow_mul (ρ ^ (-((n : ℝ) - 1) / 2)) 2 n,
        rpow_neg_sub_one_div_two_pow hρ0 hn, ← pow_mul M 2 n, mul_comm 2 n, pow_mul M n 2]; ring
    have h1 : ‖(A_N N).det‖ ^ 2 ≤
        (((Real.sqrt (∑ m : Fin (N + 1), ∑ j : Fin n, ‖B_N m j‖ ^ 2)) / Real.sqrt n) ^ n) ^ 2 *
          (U_N * U_Nᴴ).det.re := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hsvd 2
      rwa [mul_pow, Real.sq_sqrt (gram_det_le_prod_tail_sum_sq n N _).1] at hsq
    have hB_pow :
        (((Real.sqrt (∑ m : Fin (N + 1), ∑ j : Fin n, ‖B_N m j‖ ^ 2)) / Real.sqrt n) ^ n) ^ 2 ≤
          (M ^ n) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hB_factor n) 2
    exact (h1.trans (mul_le_mul hB_pow (gram_chebyshev_det_le n N hρ x hx)
      (gram_det_le_prod_tail_sum_sq n N _).1 (sq_nonneg _))).trans_eq hR₀_pow.symm

/-- **Theorem 3.3, Part 2** (`thm:analytic-determinant`): determinant bound under joint analyticity
on `Complex.bernsteinEllipse ρ_x ×ˢ Complex.bernsteinEllipse ρ_y` ($\rho_x, \rho_y > 1$). -/
theorem analytic_determinant_bound_mixed {n : ℕ} (hn : 1 ≤ n) {ρ_x ρ_y M : ℝ}
    (hρx : 1 < ρ_x) (hρy : 1 < ρ_y) (f : ℝ → ℝ → ℝ) (fTilde : ℂ → ℂ → ℂ)
    (hf : IsAnalyticBoundedXY f fTilde ρ_x ρ_y M)
    (x y : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1)
    (hy : ∀ j, y j ∈ Set.Icc (-1 : ℝ) 1) : |(sampleMatrix f x y).det| ^ (1 / (n : ℝ)) ≤
      (4 * M * Real.sqrt n / Real.sqrt ((1 - ρ_x ^ (-2 : ℤ)) * (1 - ρ_y ^ (-2 : ℤ)))) *
        (ρ_x * ρ_y) ^ (-((n : ℝ) - 1) / 2) := by
  obtain ⟨hf_diff, hf_ext, hf_bdd, hM⟩ := (isAnalyticBoundedXY_def f fTilde ρ_x ρ_y M).mp hf
  have hρx0 : 0 < ρ_x := zero_lt_one.trans hρx
  have hρy0 : 0 < ρ_y := zero_lt_one.trans hρy
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1qx_pos : 0 < 1 - ρ_x ^ (-2 : ℤ) := by
    rw [sub_pos, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, inv_lt_one_iff₀]
    exact Or.inr (one_lt_pow₀ hρx two_ne_zero)
  have h1qy_pos : 0 < 1 - ρ_y ^ (-2 : ℤ) := by
    rw [sub_pos, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, inv_lt_one_iff₀]
    exact Or.inr (one_lt_pow₀ hρy two_ne_zero)
  obtain ⟨c, hc_sum, hc_tsum, hc_hasSum, _, _⟩ :=
    weighted_chebyshev_bivariate hρx hρy (fun u v ↦ (f u v : ℂ)) fTilde hf_diff hf_ext hf_bdd
  let u : ℕ → EuclideanSpace ℂ (Fin n) := fun p ↦ WithLp.toLp 2 (fun i : Fin n ↦
      ((chebyshevWeight p * ρ_x ^ (-(p : ℤ)) * (Polynomial.Chebyshev.T ℝ p).eval (x i) : ℝ) : ℂ))
  let v : ℕ → EuclideanSpace ℂ (Fin n) := fun q ↦ WithLp.toLp 2 (fun j : Fin n ↦
      ((chebyshevWeight q * ρ_y ^ (-(q : ℤ)) * (Polynomial.Chebyshev.T ℝ q).eval (y j) : ℝ) : ℂ))
  let A_N : ℕ → Matrix (Fin n) (Fin n) ℂ := fun N ↦ (Matrix.of fun i (p : Fin (N + 1)) ↦ u p i) *
      (Matrix.of fun (p : Fin (N + 1)) (q : Fin (N + 1)) ↦ c p q) *
      (Matrix.of fun j (q : Fin (N + 1)) ↦ v q j)ᴴ
  let R₁ : ℝ :=
    (4 * M * Real.sqrt n / Real.sqrt ((1 - ρ_x ^ (-2 : ℤ)) * (1 - ρ_y ^ (-2 : ℤ)))) *
      (ρ_x * ρ_y) ^ (-((n : ℝ) - 1) / 2)
  refine det_rpow_le_of_approx hn (sampleMatrix f x y) A_N (by positivity) (fun i j ↦ ?_)
    (fun N ↦ ?_)
  · have htend_box :
        Filter.Tendsto (fun N : ℕ ↦ Finset.range (N + 1) ×ˢ Finset.range (N + 1))
          Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]; intro s₀
      refine ⟨s₀.sup (fun pq ↦ max pq.1 pq.2), fun N hN pq hpq ↦ ?_⟩
      have hle := Finset.le_sup (f := fun pq : ℕ × ℕ ↦ max pq.1 pq.2) hpq
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (((le_max_left _ _).trans hle).trans hN)),
         Finset.mem_range.mpr (Nat.lt_succ_of_le (((le_max_right _ _).trans hle).trans hN))⟩
    refine ((hc_hasSum (x i) (hx i) (y j) (hy j)).comp htend_box).congr fun N ↦ ?_
    dsimp only [Function.comp_apply]; rw [Finset.sum_product]
    simp only [A_N, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Complex.star_def, ← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    rw [show (u p).ofLp i = ((chebyshevWeight p * ρ_x ^ (-(p : ℤ)) *
        (Polynomial.Chebyshev.T ℝ p).eval (x i) : ℝ) : ℂ) from rfl,
      show (v q).ofLp j = ((chebyshevWeight q * ρ_y ^ (-(q : ℤ)) *
        (Polynomial.Chebyshev.T ℝ q).eval (y j) : ℝ) : ℂ) from rfl,
      Complex.conj_ofReal]
    push_cast; ring
  · let U_N : Matrix (Fin n) (Fin (N + 1)) ℂ := Matrix.of fun i (p : Fin (N + 1)) ↦ u p i
    let V_N : Matrix (Fin n) (Fin (N + 1)) ℂ := Matrix.of fun j (q : Fin (N + 1)) ↦ v q j
    let C_N : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
      Matrix.of fun (p : Fin (N + 1)) (q : Fin (N + 1)) ↦ c p q
    have hsvd := norm_det_mul_conjTranspose_le n (N + 1) (N + 1) hn U_N C_N V_N
    change ‖(A_N N).det‖ ≤ _ at hsvd
    have hC_hs : ∑ p : Fin (N + 1), ∑ q : Fin (N + 1), ‖C_N p q‖ ^ 2 ≤ M ^ 2 := by
      have hc_sum' : Summable (Function.uncurry fun p q ↦ ‖c p q‖ ^ 2) :=
        hc_sum.congr fun ⟨p, q⟩ ↦ rfl
      calc ∑ p : Fin (N + 1), ∑ q : Fin (N + 1), ‖c p q‖ ^ 2
          = ∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1), ‖c p q‖ ^ 2 := by
              rw [Fin.sum_univ_eq_sum_range (fun p ↦ ∑ q : Fin (N + 1), ‖c p q‖ ^ 2) (n := N + 1)]
              exact Finset.sum_congr rfl fun p _ ↦
                Fin.sum_univ_eq_sum_range (fun q ↦ ‖c p q‖ ^ 2) (n := N + 1)
        _ = ∑ pq ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), ‖c pq.1 pq.2‖ ^ 2 :=
              (Finset.sum_product' (Finset.range (N + 1)) (Finset.range (N + 1))
                fun p q ↦ ‖c p q‖ ^ 2).symm
        _ ≤ ∑' pq : ℕ × ℕ, ‖c pq.1 pq.2‖ ^ 2 := hc_sum.sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)
        _ = ∑' p : ℕ, ∑' q : ℕ, ‖c p q‖ ^ 2 := (tsum_congr fun ⟨p, q⟩ ↦ rfl).trans
              (hc_sum'.tsum_prod' fun p ↦ hc_sum.comp_injective fun q₁ q₂ h ↦ (Prod.ext_iff.mp h).2)
        _ ≤ M ^ 2 := hc_tsum
    have hC_factor :
        (Real.sqrt (∑ p : Fin (N + 1), ∑ q : Fin (N + 1), ‖C_N p q‖ ^ 2)) / Real.sqrt n ≤
          M / Real.sqrt n :=
      div_le_div_of_nonneg_right ((Real.sqrt_le_sqrt hC_hs).trans_eq (Real.sqrt_sq hM))
        (Real.sqrt_nonneg _)
    have hU_nn : 0 ≤ (U_N * U_Nᴴ).det.re := (gram_det_le_prod_tail_sum_sq n N _).1
    have hV_nn : 0 ≤ (V_N * V_Nᴴ).det.re := (gram_det_le_prod_tail_sum_sq n N _).1
    have hR₁_pow : (R₁ ^ n) ^ 2 = ((M / Real.sqrt n) ^ n) ^ 2 *
        (((4 * (n : ℝ) / (1 - ρ_x ^ (-2 : ℤ))) ^ n * (ρ_x ^ (-1 : ℤ)) ^ (n * (n - 1))) *
         ((4 * (n : ℝ) / (1 - ρ_y ^ (-2 : ℤ))) ^ n * (ρ_y ^ (-1 : ℤ)) ^ (n * (n - 1)))) := by
      rw [← pow_mul, mul_comm n 2, pow_mul]
      have hsq : R₁ ^ 2 = (M ^ 2 / n) *
          (4 * (n : ℝ) / (1 - ρ_x ^ (-2 : ℤ))) * (4 * (n : ℝ) / (1 - ρ_y ^ (-2 : ℤ))) *
          ((ρ_x * ρ_y) ^ (-((n : ℝ) - 1) / 2)) ^ 2 := by
        dsimp [R₁]
        rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le,
          Real.sq_sqrt (mul_pos h1qx_pos h1qy_pos).le]; field_simp
      have hrpow_xy : (((ρ_x * ρ_y) ^ (-((n : ℝ) - 1) / 2)) ^ 2) ^ n =
          (ρ_x ^ (-1 : ℤ)) ^ (n * (n - 1)) * (ρ_y ^ (-1 : ℤ)) ^ (n * (n - 1)) := by
        rw [← pow_mul, rpow_neg_sub_one_div_two_pow (mul_pos hρx0 hρy0) hn, mul_zpow, mul_pow]
      have hMn : (M ^ 2 / n) ^ n = ((M / Real.sqrt n) ^ n) ^ 2 := by
        calc (M ^ 2 / n) ^ n = (M ^ 2 / Real.sqrt n ^ 2) ^ n := by rw [Real.sq_sqrt hn_pos.le]
          _ = ((M / Real.sqrt n) ^ 2) ^ n := by rw [← div_pow]
          _ = ((M / Real.sqrt n) ^ n) ^ 2 := by rw [← pow_mul, mul_comm 2 n, pow_mul]
      rw [hsq, mul_pow, mul_pow, mul_pow, hrpow_xy, hMn]; ring
    have h1 : ‖(A_N N).det‖ ^ 2 ≤
        (((Real.sqrt (∑ p : Fin (N + 1), ∑ q : Fin (N + 1), ‖C_N p q‖ ^ 2)) /
            Real.sqrt n) ^ n) ^ 2 *
          ((U_N * U_Nᴴ).det.re * (V_N * V_Nᴴ).det.re) := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hsvd 2
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hU_nn hV_nn)] at hsq; exact hsq
    have hC_pow : (((Real.sqrt (∑ p : Fin (N + 1), ∑ q : Fin (N + 1), ‖C_N p q‖ ^ 2)) /
          Real.sqrt n) ^ n) ^ 2 ≤ ((M / Real.sqrt n) ^ n) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hC_factor n) 2
    have hUV_le := mul_le_mul (gram_chebyshev_det_le n N hρx x hx)
      (gram_chebyshev_det_le n N hρy y hy) hV_nn (by positivity)
    exact (h1.trans (mul_le_mul hC_pow hUV_le (mul_nonneg hU_nn hV_nn) (sq_nonneg _))).trans_eq
      hR₁_pow.symm

end AnalyticDeterminantBounds

section AnalyticConvergenceRates

/-- **Corollary 3.4, Part 1** (`cor:functional-analytic-rates`): geometric convergence rate for
approximate greedy functional pivoted LU on $[-1, 1]^2$ under one-sided analyticity on
`Complex.bernsteinEllipse ρ` ($\rho > 1$). -/
theorem func_lu_analytic_rate_oneSided {ρ M : ℝ} (hρ : 1 < ρ)
    (f : ℝ → ℝ → ℝ) (fTilde : ℝ → ℂ → ℂ)
    (hf : IsAnalyticBoundedX f fTilde ρ M) (x y : ℕ → Set.Icc (-1 : ℝ) 1) (γ : ℝ) (n : ℕ)
    (hn : 1 ≤ n)
    (hpiv : ∀ k < n, funcLUPivot (fun (u v : Set.Icc (-1 : ℝ) 1) ↦ f u.1 v.1) x y k ≠ 0)
    (hgreedy : IsApproxGreedyFuncLU (fun (u v : Set.Icc (-1 : ℝ) 1) ↦ f u.1 v.1) x y γ n) :
    Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun k : Fin n ↦
        funcSupNorm (funcLUResidual (fun (u v : Set.Icc (-1 : ℝ) 1) ↦ f u.1 v.1) x y k)) ≤
      (2 * γ⁻¹ * M * Real.sqrt n / Real.sqrt (1 - ρ ^ (-2 : ℤ))) * ρ ^ (-((n : ℝ) - 1) / 2) := by
  have hγ0 : 0 < γ := hgreedy.1
  have hlu := func_lu_min_norm_le_det (fun (u v : Set.Icc (-1 : ℝ) 1) ↦ f u.1 v.1)
    x y γ n hn hpiv hgreedy
  have hdet := analytic_determinant_bound_oneSided hn hρ f fTilde hf
    (fun k : Fin n ↦ (x k).1) (fun k : Fin n ↦ (y k).1) (fun k ↦ (x k).2) (fun k ↦ (y k).2)
  exact (hlu.trans (mul_le_mul_of_nonneg_left hdet (inv_pos.mpr hγ0).le)).trans_eq (by ring)

/-- **Corollary 3.4, Part 2** (`cor:functional-analytic-rates`): geometric convergence rate for
approximate greedy functional pivoted LU on $[-1, 1]^2$ under joint analyticity on
`Complex.bernsteinEllipse ρ_x ×ˢ Complex.bernsteinEllipse ρ_y` ($\rho_x, \rho_y > 1$). -/
theorem func_lu_analytic_rate_mixed {ρ_x ρ_y M : ℝ} (hρx : 1 < ρ_x) (hρy : 1 < ρ_y)
    (f : ℝ → ℝ → ℝ) (fTilde : ℂ → ℂ → ℂ) (hf : IsAnalyticBoundedXY f fTilde ρ_x ρ_y M)
    (x y : ℕ → Set.Icc (-1 : ℝ) 1) (γ : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hpiv : ∀ k < n, funcLUPivot (fun (u v : Set.Icc (-1 : ℝ) 1) ↦ f u.1 v.1) x y k ≠ 0)
    (hgreedy : IsApproxGreedyFuncLU (fun (u v : Set.Icc (-1 : ℝ) 1) ↦ f u.1 v.1) x y γ n) :
    Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun k : Fin n ↦
        funcSupNorm (funcLUResidual (fun (u v : Set.Icc (-1 : ℝ) 1) ↦ f u.1 v.1) x y k)) ≤
      (4 * γ⁻¹ * M * Real.sqrt n /
          Real.sqrt ((1 - ρ_x ^ (-2 : ℤ)) * (1 - ρ_y ^ (-2 : ℤ)))) *
        (ρ_x * ρ_y) ^ (-((n : ℝ) - 1) / 2) := by
  have hγ0 : 0 < γ := hgreedy.1
  have hlu := func_lu_min_norm_le_det (fun (u v : Set.Icc (-1 : ℝ) 1) ↦ f u.1 v.1)
    x y γ n hn hpiv hgreedy
  have hdet := analytic_determinant_bound_mixed hn hρx hρy f fTilde hf
    (fun k : Fin n ↦ (x k).1) (fun k : Fin n ↦ (y k).1) (fun k ↦ (x k).2) (fun k ↦ (y k).2)
  exact (hlu.trans (mul_le_mul_of_nonneg_left hdet (inv_pos.mpr hγ0).le)).trans_eq (by ring)

end AnalyticConvergenceRates

section NonVacuityWitness

private lemma norm_le_two_of_mem_bernsteinEllipse_two {z : ℂ}
    (hz : z ∈ Complex.bernsteinEllipse 2) : ‖z‖ ≤ 2 := by
  obtain ⟨ζ, ⟨hζ1, _⟩, rfl⟩ := (Complex.bernsteinEllipse_def 2) ▸ hz
  have hinv : ‖ζ⁻¹‖ ≤ 2 := by rw [norm_inv]; exact inv_le_of_inv_le₀ (by norm_num) hζ1.le
  rw [Complex.joukowsky_def, norm_div, Complex.norm_ofNat]; linarith [norm_add_le ζ ζ⁻¹]

/-- Concrete non-degenerate intended-domain witness on $[-1, 1]^2$ and
`Complex.bernsteinEllipse 2`: the rank-2 polynomial kernel $f(x, y) = (x + 2)(y + 2) + x y$
satisfies both `IsAnalyticBoundedX` and `IsAnalyticBoundedXY` with $\rho = \rho_x = \rho_y = 2$ and
$M = 20$, and has nonvanishing $2 \times 2$ sampled determinant $\det [f(x_i, y_j)] = 4$ at
$(x_0, x_1) = (y_0, y_1) = (0, 1)$. -/
theorem exists_analytic_determinant_witness :
    ∃ (f : ℝ → ℝ → ℝ) (fTildeX : ℝ → ℂ → ℂ) (fTildeXY : ℂ → ℂ → ℂ) (x y : Fin 2 → ℝ),
      IsAnalyticBoundedX f fTildeX 2 20 ∧ IsAnalyticBoundedXY f fTildeXY 2 2 20 ∧
      (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) ∧ (∀ j, y j ∈ Set.Icc (-1 : ℝ) 1) ∧
      (sampleMatrix f x y).det = 4 := by
  let f : ℝ → ℝ → ℝ := fun x y ↦ (x + 2) * (y + 2) + x * y
  let fTildeX : ℝ → ℂ → ℂ := fun y z ↦ (z + 2) * ((y : ℂ) + 2) + z * (y : ℂ)
  let fTildeXY : ℂ → ℂ → ℂ := fun z w ↦ (z + 2) * (w + 2) + z * w
  let x : Fin 2 → ℝ := ![0, 1]
  let y : Fin 2 → ℝ := ![0, 1]
  have hfX : IsAnalyticBoundedX f fTildeX 2 20 := by
    refine ⟨fun v _ ↦ (((differentiable_id.add_const 2).mul_const ((v : ℂ) + 2)).add
      (differentiable_id.mul_const (v : ℂ))).differentiableOn,
      fun u _ v _ ↦ by simp only [fTildeX, f]; push_cast; ring, fun v hv z hz ↦ ?_, by norm_num⟩
    have hz2 : ‖z‖ ≤ 2 := norm_le_two_of_mem_bernsteinEllipse_two hz
    have hv1 : ‖(v : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hv
    calc ‖fTildeX v z‖ ≤ ‖(z + 2) * ((v : ℂ) + 2)‖ + ‖z * (v : ℂ)‖ := norm_add_le _ _
      _ = ‖z + 2‖ * ‖(v : ℂ) + 2‖ + ‖z‖ * ‖(v : ℂ)‖ := by rw [norm_mul, norm_mul]
      _ ≤ (‖z‖ + ‖(2 : ℂ)‖) * (‖(v : ℂ)‖ + ‖(2 : ℂ)‖) + ‖z‖ * ‖(v : ℂ)‖ := by
          gcongr <;> exact norm_add_le _ _
      _ ≤ (2 + 2) * (1 + 2) + 2 * 1 := by gcongr <;> norm_num
      _ ≤ 20 := by norm_num
  have hfXY : IsAnalyticBoundedXY f fTildeXY 2 2 20 := by
    refine ⟨(((differentiable_fst.add_const 2).mul (differentiable_snd.add_const 2)).add
      (differentiable_fst.mul differentiable_snd)).differentiableOn,
      fun u _ v _ ↦ by simp only [fTildeXY, f]; push_cast; ring,
      fun z hz w hw ↦ ?_, by norm_num⟩
    have hz2 : ‖z‖ ≤ 2 := norm_le_two_of_mem_bernsteinEllipse_two hz
    have hw2 : ‖w‖ ≤ 2 := norm_le_two_of_mem_bernsteinEllipse_two hw
    calc ‖fTildeXY z w‖ ≤ ‖(z + 2) * (w + 2)‖ + ‖z * w‖ := norm_add_le _ _
      _ = ‖z + 2‖ * ‖w + 2‖ + ‖z‖ * ‖w‖ := by rw [norm_mul, norm_mul]
      _ ≤ (‖z‖ + ‖(2 : ℂ)‖) * (‖w‖ + ‖(2 : ℂ)‖) + ‖z‖ * ‖w‖ := by
          gcongr <;> exact norm_add_le _ _
      _ ≤ (2 + 2) * (2 + 2) + 2 * 2 := by gcongr <;> norm_num
      _ = 20 := by norm_num
  exact ⟨f, fTildeX, fTildeXY, x, y, hfX, hfXY,
    fun i ↦ by fin_cases i <;> norm_num [x], fun j ↦ by fin_cases j <;> norm_num [y],
    by rw [Matrix.det_fin_two]; simp [sampleMatrix_apply, f, x, y]; norm_num⟩

end NonVacuityWitness

end Papers.arxiv_2607_26863
