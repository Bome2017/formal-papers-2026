module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Harbuzova, Or Ordentlich, Yury
   Polyanskiy, "Price of metric universality in vector quantization is at most 0.11 bit",
   arXiv:2602.05790 (v2), https://arxiv.org/abs/2602.05790. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05790.GaussianFixedSigma
public import Papers.arxiv_2602_05790.Covering
public import Papers.arxiv_2602_05790.Perturbation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Distortion Perturbation Bound for the Covering Union Bound: Claim C.1

This module formalizes the matrix $\ell_2$ operator-norm perturbation estimates, expected
quadratic-distortion integrability for `universalCodebookReconstruct`, and Claim C.1 from
`arXiv:2602.05790v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_05790.orthogonalGroup_l2OpNorm_le_one`
* `Papers.arxiv_2602_05790.orthogonalGroup_transpose_l2OpNorm_le_one`
* `Papers.arxiv_2602_05790.l2OpNorm_orthogonal_diagonal_le`
* `Papers.arxiv_2602_05790.l2OpNorm_orthogonal_diagonal_sub_le`
* `Papers.arxiv_2602_05790.mulVec_transpose_sub_pi_norm_le`
* `Papers.arxiv_2602_05790.posSemidef_orthogonal_diagonal`
* `Papers.arxiv_2602_05790.trace_orthogonal_diagonal`
* `Papers.arxiv_2602_05790.integrable_quadDistortion_universalCodebookReconstruct`
* `Papers.arxiv_2602_05790.dist_perturb_union`
* `Papers.arxiv_2602_05790.dist_perturb_union_abs`

## Source correspondence

* `random_coding_gaussian.tex` (`\label{claim:dist_perturb_union}`,
  lines 231–242 and 261–337).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_05790

open MeasureTheory ProbabilityTheory Matrix Real BigOperators
open scoped RealInnerProductSpace NNReal ENNReal Matrix.Norms.L2Operator

/-! ### Private Asymptotic Helpers -/

private lemma exists_nat_mul_rpow_le_exp_rpow_ub {A p b q : ℝ} (hb : 0 < b) (hq : 0 < q) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → A * (n : ℝ) ^ p ≤ Real.exp (b * (n : ℝ) ^ q) := by
  have h0 : (fun x : ℝ ↦ A * x ^ p) =o[Filter.atTop] fun x ↦ Real.exp (b * x ^ q) := by
    refine (((isLittleO_rpow_exp_pos_mul_atTop (p / q) hb).comp_tendsto
      (tendsto_rpow_atTop hq)).const_mul_left A).congr' ?_ (.of_forall fun _ ↦ rfl)
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul (by linarith), mul_div_cancel₀ _ hq.ne']
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((h0.bound zero_lt_one).mono fun x hx ↦ by
    have h1 := (le_abs_self _).trans hx
    rwa [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le] at h1)
  exact ⟨max 1 (Nat.ceil N), fun n hn ↦
    hN (n : ℝ) ((Nat.le_ceil N).trans (by exact_mod_cast le_trans (le_max_right _ _) hn))⟩

private lemma exists_nat_mul_rpow_mul_exp_neg_le_ub {A p b q eps : ℝ} (hb : 0 < b) (hq : 0 < q)
    (heps : 0 < eps) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → A * (n : ℝ) ^ p * Real.exp (-(b * (n : ℝ) ^ q)) ≤ eps := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_mul_rpow_le_exp_rpow_ub (A := A / eps) (p := p) hb hq
  exact ⟨n₀, fun n hn ↦ ((mul_le_mul_of_nonneg_left ((div_le_one (Real.exp_pos _)).mpr (hn₀ n hn))
    heps.le).trans_eq' (by rw [Real.exp_neg]; field_simp [heps.ne'])).trans_eq (mul_one eps)⟩

private lemma exists_nat_rpow_ge_ub {A q : ℝ} (hq : 0 < q) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → A ≤ (n : ℝ) ^ q := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_rpow_atTop hq).eventually_ge_atTop A)
  exact ⟨Nat.ceil N, fun n hn ↦ hN (n : ℝ) ((Nat.le_ceil N).trans (by exact_mod_cast hn))⟩

private lemma rpow_two_mul_eq_sq_ub {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : x ^ (2 * y) = (x ^ y) ^ 2 := by
  rw [← Real.rpow_natCast (x ^ y) 2, ← Real.rpow_mul hx, mul_comm y (2 : ℕ)]; norm_cast

/-! ### Orthogonal Matrix Operator-Norm and Spectral Bounds -/

private lemma l2OpNorm_transpose_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A

private lemma l2OpNorm_diagonal_le_of_sum {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (hsum : ∑ j, lam j = (n : ℝ)) : ‖Matrix.diagonal lam‖ ≤ (n : ℝ) := by
  rw [Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).mpr fun j ↦ ?_
  rw [Real.norm_of_nonneg (hlam j)]
  exact hsum ▸ Finset.single_le_sum (fun i _ ↦ hlam i) (Finset.mem_univ j)

/-- Every orthogonal matrix $U \in \mathcal{O}_n$ has $\ell_2$ operator norm at most $1$. -/
theorem orthogonalGroup_l2OpNorm_le_one {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) : ‖U‖ ≤ 1 := by
  have hmul : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have h1 : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by rwa [← Matrix.l2_opNorm_conjTranspose_mul_self U, hmul]
  nlinarith [norm_nonneg U]

/-- The transpose $U^\top$ of an orthogonal matrix $U \in \mathcal{O}_n$ has $\ell_2$ operator
norm at most $1$. -/
theorem orthogonalGroup_transpose_l2OpNorm_le_one {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) : ‖Uᵀ‖ ≤ 1 :=
  (l2OpNorm_transpose_eq U).symm ▸ orthogonalGroup_l2OpNorm_le_one hU

/-- Every matrix $U \mathrm{diag}(\lambda) U^\top$ with $U \in \mathcal{O}_n$, $\lambda \ge 0$,
and $\sum_j \lambda_j = n$ has $\ell_2$ operator norm at most $n$. -/
theorem l2OpNorm_orthogonal_diagonal_le {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) {lam : Fin n → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (hsum : ∑ j, lam j = (n : ℝ)) : ‖U * Matrix.diagonal lam * Uᵀ‖ ≤ (n : ℝ) := by
  have hmul : ‖U * Matrix.diagonal lam‖ ≤ (n : ℝ) := ((Matrix.l2_opNorm_mul U _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (orthogonalGroup_l2OpNorm_le_one hU))).trans
    (l2OpNorm_diagonal_le_of_sum hlam hsum)
  exact ((Matrix.l2_opNorm_mul _ Uᵀ).trans (mul_le_of_le_one_right (norm_nonneg _)
    (orthogonalGroup_transpose_l2OpNorm_le_one hU))).trans hmul

private lemma l2OpNorm_orthogonal_diagonal_sub_aux {n : ℕ} (hn : 0 < n)
    {U Ut : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hUt : Ut ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ) {lamt : Fin n → ℝ}
    (hlamt : ∀ j, 0 ≤ lamt j) (hsumt : ∑ j, lamt j = (n : ℝ)) {γ : ℝ} (hγ_nn : 0 ≤ γ)
    (hdU : ‖U - Ut‖ ≤ γ) (hdlam : √(∑ j, (lam j - lamt j) ^ 2) ≤ γ * √(n : ℝ)) :
    ‖U * Matrix.diagonal lam * Uᵀ - Ut * Matrix.diagonal lamt * Utᵀ‖ ≤ 3 * γ * (n : ℝ) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_le_n : √(n : ℝ) ≤ (n : ℝ) := (Real.sqrt_le_sqrt
    (le_self_pow₀ (by exact_mod_cast hn) (by norm_num : 2 ≠ 0))).trans_eq (Real.sqrt_sq hn_pos.le)
  have hlamt_diag := l2OpNorm_diagonal_le_of_sum hlamt hsumt
  have hd_diag : ‖Matrix.diagonal (lam - lamt)‖ ≤ γ * (n : ℝ) := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ_nn hn_pos.le)).mpr fun j ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i : Fin n ↦ (lam i - lamt i) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))).trans
      (hdlam.trans (mul_le_mul_of_nonneg_left hsqrt_le_n hγ_nn))
  have hsplit : U * Matrix.diagonal lam * Uᵀ - Ut * Matrix.diagonal lamt * Utᵀ =
      U * Matrix.diagonal (lam - lamt) * Uᵀ + (U - Ut) * Matrix.diagonal lamt * Uᵀ +
        Ut * Matrix.diagonal lamt * (U - Ut)ᵀ := by
    rw [show Matrix.diagonal (lam - lamt) = Matrix.diagonal lam - Matrix.diagonal lamt by
      ext i j; by_cases hij : i = j <;> simp [hij]]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub]; abel
  have ht1 : ‖U * Matrix.diagonal (lam - lamt) * Uᵀ‖ ≤ γ * (n : ℝ) :=
    ((Matrix.l2_opNorm_mul _ Uᵀ).trans (mul_le_of_le_one_right (norm_nonneg _)
      (orthogonalGroup_transpose_l2OpNorm_le_one hU))).trans (((Matrix.l2_opNorm_mul U _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (orthogonalGroup_l2OpNorm_le_one hU))).trans hd_diag)
  have ht2 : ‖(U - Ut) * Matrix.diagonal lamt * Uᵀ‖ ≤ γ * (n : ℝ) :=
    ((Matrix.l2_opNorm_mul _ Uᵀ).trans (mul_le_of_le_one_right (norm_nonneg _)
      (orthogonalGroup_transpose_l2OpNorm_le_one hU))).trans
      ((Matrix.l2_opNorm_mul (U - Ut) _).trans (mul_le_mul hdU hlamt_diag (norm_nonneg _) hγ_nn))
  have ht3 : ‖Ut * Matrix.diagonal lamt * (U - Ut)ᵀ‖ ≤ γ * (n : ℝ) :=
    (Matrix.l2_opNorm_mul _ (U - Ut)ᵀ).trans ((mul_le_mul (((Matrix.l2_opNorm_mul Ut _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (orthogonalGroup_l2OpNorm_le_one hUt))).trans
      hlamt_diag) ((l2OpNorm_transpose_eq (U - Ut)).symm ▸ hdU) (norm_nonneg _)
      hn_pos.le).trans_eq (mul_comm _ _))
  rw [hsplit]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)

/-- Operator-norm perturbation of $\Sigma_X = U \mathrm{diag}(\lambda) U^\top$:
$\|U \Lambda U^\top - \widetilde{U} \widetilde{\Lambda} \widetilde{U}^\top\|_{\mathrm{op}}
\le 3 \gamma n$ when $\|U - \widetilde{U}\|_{\mathrm{op}} \le \gamma$ and
$\|\lambda - \tilde{\lambda}\|_2 \le \gamma \sqrt{n}$ (`random_coding_gaussian.tex`,
lines 309–314). -/
theorem l2OpNorm_orthogonal_diagonal_sub_le {n : ℕ} (hn : 0 < n)
    {U Ut : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hUt : Ut ∈ Matrix.orthogonalGroup (Fin n) ℝ) {lam lamt : Fin n → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) (hlamt : ∀ j, 0 ≤ lamt j)
    (hsum : ∑ j, lam j = (n : ℝ)) (hsumt : ∑ j, lamt j = (n : ℝ)) {γ : ℝ} (hγ_nn : 0 ≤ γ)
    (hdU : ‖U - Ut‖ ≤ γ) (hdlam : √(∑ j, (lam j - lamt j) ^ 2) ≤ γ * √(n : ℝ)) :
    ‖U * Matrix.diagonal lam * Uᵀ - Ut * Matrix.diagonal lamt * Utᵀ‖ ≤ 3 * γ * (n : ℝ) := by
  have h1 := l2OpNorm_orthogonal_diagonal_sub_aux hn hU hUt lam hlamt hsumt hγ_nn hdU hdlam
  have h2 := l2OpNorm_orthogonal_diagonal_sub_aux hn hUt hU lamt hlam hsum hγ_nn
    (by rwa [norm_sub_rev]) (by simpa only [sub_sq_comm] using hdlam)
  rw [norm_sub_rev] at h2; linarith only [h1, h2]

/-- Rotated coordinate $\ell_\infty$ perturbation bound:
$\|U^\top w - \widetilde{U}^\top w\|_\infty \le \gamma \|w\|_2$ whenever
$\|U - \widetilde{U}\|_{\mathrm{op}} \le \gamma$ (`random_coding_gaussian.tex`, line 305). -/
theorem mulVec_transpose_sub_pi_norm_le {n : ℕ} {U Ut : Matrix (Fin n) (Fin n) ℝ}
    {γ : ℝ} (hdU : ‖U - Ut‖ ≤ γ) (w : EuclideanSpace ℝ (Fin n)) :
    ‖Uᵀ *ᵥ w.ofLp - Utᵀ *ᵥ w.ofLp‖ ≤ γ * ‖w‖ := by
  have hγ : 0 ≤ γ := (norm_nonneg (U - Ut)).trans hdU
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ (norm_nonneg w))).mpr fun j ↦ ?_
  let v : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm ((U - Ut)ᵀ *ᵥ w.ofLp)
  have hj : ‖(Uᵀ *ᵥ w.ofLp - Utᵀ *ᵥ w.ofLp) j‖ = ‖v j‖ := by
    rw [show Uᵀ *ᵥ w.ofLp - Utᵀ *ᵥ w.ofLp = (U - Ut)ᵀ *ᵥ w.ofLp by
      rw [Matrix.transpose_sub, Matrix.sub_mulVec]]; rfl
  rw [hj]
  exact (PiLp.norm_apply_le v j).trans ((Matrix.l2_opNorm_mulVec (U - Ut)ᵀ w).trans
    (mul_le_mul_of_nonneg_right ((l2OpNorm_transpose_eq (U - Ut)).symm ▸ hdU) (norm_nonneg w)))

private lemma pi_norm_mulVec_transpose_le_norm {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    ‖Uᵀ *ᵥ w.ofLp‖ ≤ ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun j ↦ ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg w),
    ← sum_sq_mulVec_transpose_eq_norm_sq hU w]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))

/-- Positive semidefiniteness of $U \mathrm{diag}(\lambda) U^\top$ for $\lambda \ge 0$. -/
theorem posSemidef_orthogonal_diagonal {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    {lam : Fin n → ℝ} (hlam : ∀ j, 0 ≤ lam j) :
    (U * Matrix.diagonal lam * Uᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosSemidef.diagonal hlam).mul_mul_conjTranspose_same U

/-- Trace normalization $\mathrm{tr}(U \mathrm{diag}(\lambda) U^\top) = n$ when
$U \in \mathcal{O}_n$ and $\sum_j \lambda_j = n$. -/
theorem trace_orthogonal_diagonal {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) {lam : Fin n → ℝ}
    (hsum : ∑ j, lam j = (n : ℝ)) : (U * Matrix.diagonal lam * Uᵀ).trace = (n : ℝ) := by
  rw [Matrix.trace_mul_comm (U * Matrix.diagonal lam) Uᵀ, ← Matrix.mul_assoc,
    orthogonalGroup_transpose_mul hU, Matrix.one_mul, Matrix.trace_diagonal, hsum]

/-! ### Integrability and Claim C.1 -/

private lemma norm_smul_codebook_le {n M_code K : ℕ} (α : ℝ) {B : ℝ}
    {cbook : Fin M_code → EuclideanSpace ℝ (Fin n)}
    (hcEC : cbook ∈ codebookNormEvent n M_code B) (k : Fin (K + 1)) (i : Fin M_code) :
    ‖tauGridVal n α K k • cbook i‖ ≤ (n : ℝ) ^ α * (n : ℝ) ^ B := by
  rw [norm_smul, Real.norm_of_nonneg (tauGridVal_nonneg n α K k)]
  exact mul_le_mul (tauGridVal_le n α K k) ((codebookNormEvent_apply n M_code B cbook).mp hcEC i)
    (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) α)

/-- Integrability of the reconstructed quadratic distortion under $W \sim \mathcal{N}(0, I_n)$
whenever the codebook lies in `codebookNormEvent n M_code B`. -/
theorem integrable_quadDistortion_universalCodebookReconstruct {n M_code K : ℕ}
    (hM_pos : 0 < M_code) (hn : 0 < n) (α Rstar B : ℝ)
    {SigmaX : Matrix (Fin n) (Fin n) ℝ} (hSigma : SigmaX.PosSemidef)
    (htr : SigmaX.trace = (n : ℝ)) {cbook : Fin M_code → EuclideanSpace ℝ (Fin n)}
    (hcEC : cbook ∈ codebookNormEvent n M_code B) :
    Integrable (fun w ↦ quadDistortion SigmaX w
        (universalCodebookReconstruct n M_code K hM_pos α Rstar cbook w SigmaX))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  set recFn := fun w ↦ universalCodebookReconstruct n M_code K hM_pos α Rstar cbook w SigmaX
  have hpt_bd : ∀ w, quadDistortion SigmaX w (recFn w) ≤
      2 * (n : ℝ) * ‖w‖ ^ 2 + 2 * (n : ℝ) * (n : ℝ) ^ (2 * α + 2 * B) := fun w ↦ by
    have hrec_norm : ‖recFn w‖ ≤ (n : ℝ) ^ (α + B) := by
      simpa only [recFn, universalCodebookReconstruct_def, Real.rpow_add hn_pos] using
        norm_smul_codebook_le α hcEC _ _
    have hrec_sq : ‖recFn w‖ ^ 2 ≤ (n : ℝ) ^ (2 * α + 2 * B) := by
      simpa [← rpow_two_mul_eq_sq_ub hn_pos.le (α + B),
        show 2 * (α + B) = 2 * α + 2 * B by ring] using pow_le_pow_left₀ (norm_nonneg _) hrec_norm 2
    exact (quadDistortion_le_trace_mul_norm_sq hSigma htr w (recFn w)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrec_sq (by positivity)))
  have hdom_int : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦
      2 * (n : ℝ) * ‖w‖ ^ 2 + 2 * (n : ℝ) * (n : ℝ) ^ (2 * α + 2 * B))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (((memLp_two_norm_sq_stdGaussian n).integrable (by norm_num)).const_mul
      (2 * (n : ℝ))).add (integrable_const _)
  have hf_meas : Measurable fun w ↦ quadDistortion SigmaX w (recFn w) :=
    (continuous_quadDistortion_pair SigmaX).measurable.comp (measurable_id.prodMk
      ((measurable_universalCodebookReconstruct n M_code K hM_pos α Rstar SigmaX).comp
        (measurable_id.prodMk measurable_const)))
  exact hdom_int.mono' hf_meas.aestronglyMeasurable (.of_forall fun w ↦ by
    rw [Real.norm_of_nonneg (quadDistortion_nonneg hSigma _ _)]; exact hpt_bd w)

private lemma quadDistortion_sub_eq_inner {n : ℕ}
    (SigmaX Sigmat : Matrix (Fin n) (Fin n) ℝ) (w c ct : EuclideanSpace ℝ (Fin n)) :
    quadDistortion Sigmat w ct - quadDistortion SigmaX w c =
      ⟪(w - ct) - (w - c), Matrix.toEuclideanLin Sigmat (w - ct)⟫ +
        ⟪w - c, Matrix.toEuclideanLin Sigmat ((w - ct) - (w - c))⟫ +
        ⟪w - c, Matrix.toEuclideanLin (Sigmat - SigmaX) (w - c)⟫ := by
  rw [quadDistortion_apply, quadDistortion_apply]
  generalize w - ct = xt; generalize w - c = x
  rw [inner_sub_left, map_sub, inner_sub_right, map_sub, LinearMap.sub_apply, inner_sub_right]
  ring

private lemma abs_inner_toEuclideanLin_le {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : |⟪u, Matrix.toEuclideanLin S v⟫| ≤ ‖u‖ * ‖S‖ * ‖v‖ := by
  have hlin : ‖Matrix.toEuclideanLin S v‖ ≤ ‖S‖ * ‖v‖ := by
    rw [← Matrix.toEuclideanCLM_apply]
    exact (ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) S) v).trans_eq
      (by rw [Matrix.l2_opNorm_toEuclideanCLM])
  exact (abs_real_inner_le_norm u _).trans
    ((mul_le_mul_of_nonneg_left hlin (norm_nonneg u)).trans_eq (by ring))

private lemma abs_inner_lin_le_of_bounds {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    {u v : EuclideanSpace ℝ (Fin n)} {a b c : ℝ} (hu : ‖u‖ ≤ a) (hS : ‖S‖ ≤ b)
    (hv : ‖v‖ ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) : |⟪u, Matrix.toEuclideanLin S v⟫| ≤ a * b * c :=
  (abs_inner_toEuclideanLin_le S u v).trans
    (mul_le_mul (mul_le_mul hu hS (norm_nonneg _) ha) hv (norm_nonneg _) (mul_nonneg ha hb))

/-- **Claim C.1** (`\label{claim:dist_perturb_union}`, `random_coding_gaussian.tex`,
lines 231–242 and 261–337): expected-distortion perturbation under joint spectral and
orthogonal-basis perturbation of $\Sigma_X = U \mathrm{diag}(\lambda) U^\top$ for bounded-norm
codebooks in `codebookNormEvent n M_code B`. -/
theorem dist_perturb_union {α Rstar B A p : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 4)
    (hR : 0 < Rstar) (hB : 10 < B) (hp : 2 * α + 2 * B + A + 3 ≤ p) :
    ∃ (n₀ : ℕ) (C : ℝ), 0 < n₀ ∧ 0 < C ∧ ∀ n : ℕ, n₀ ≤ n →
      let K := Nat.ceil ((n : ℝ) ^ p) + 1
      ∀ {M_code : ℕ} (hM_pos : 0 < M_code) {γ : ℝ}, 0 ≤ γ →
        ∀ {U Ut : Matrix (Fin n) (Fin n) ℝ}, U ∈ Matrix.orthogonalGroup (Fin n) ℝ →
          Ut ∈ Matrix.orthogonalGroup (Fin n) ℝ → ∀ {lam lamt : Fin n → ℝ},
          (∀ j, 0 ≤ lam j) → (∀ j, 0 ≤ lamt j) →
          ∑ j, lam j = (n : ℝ) → ∑ j, lamt j = (n : ℝ) →
          ‖U - Ut‖ ≤ γ → √(∑ j, (lam j - lamt j) ^ 2) ≤ γ * √(n : ℝ) →
          ∀ {cbook : Fin M_code → EuclideanSpace ℝ (Fin n)},
          cbook ∈ codebookNormEvent n M_code B →
          let SigmaX := U * Matrix.diagonal lam * Uᵀ
          let Sigmat := Ut * Matrix.diagonal lamt * Utᵀ
          ∫ w, quadDistortion Sigmat w
              (universalCodebookReconstruct n M_code K hM_pos α Rstar cbook w Sigmat)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
            ∫ w, quadDistortion SigmaX w
                (universalCodebookReconstruct n M_code K hM_pos α Rstar cbook w SigmaX)
              ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) +
              (1 / 2 : ℝ) * (n : ℝ) ^ (-A) +
              C * γ * (n : ℝ) ^ (4 * B + 7) * (2 : ℝ) ^ (4 * (n : ℝ) * Rstar) := by
  obtain ⟨n₁, hn₁⟩ := exists_nat_rpow_ge_ub (A := 8 * Real.log 2) (q := 2 * B - 1) (by linarith)
  obtain ⟨n₂, hn₂⟩ := exists_nat_mul_rpow_mul_exp_neg_le_ub (A := 32) (p := 2 * α + 1 + A)
    (b := 1 / 16) (q := 2 * B) (eps := 1 / 4) (by norm_num) (by linarith) (by norm_num)
  set C : ℝ := 16 + 4 * tauPerturbConst Rstar
  have hC_pos : 0 < C := by have := tauPerturbConst_pos hR; positivity
  refine ⟨max 6 (max n₁ n₂), C, by omega, hC_pos, fun n hn ↦ ?_⟩
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_ge6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 6 ≤ n)
  intro K M_code hM_pos γ hγ_nn U Ut hU hUt lam lamt hlam hlamt hsum hsumt hdU hdlam cbook hcEC
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_ge : (n : ℝ) ^ p ≤ (K : ℝ) := by
    dsimp [K]; push_cast; linarith [Nat.le_ceil ((n : ℝ) ^ p)]
  set μW := stdGaussian (EuclideanSpace ℝ (Fin n))
  set SigmaX := U * Matrix.diagonal lam * Uᵀ
  set Sigmat := Ut * Matrix.diagonal lamt * Utᵀ
  have hSigma := posSemidef_orthogonal_diagonal U hlam
  have hSigmat := posSemidef_orthogonal_diagonal Ut hlamt
  have htr := trace_orthogonal_diagonal hU hsum
  have htrt := trace_orthogonal_diagonal hUt hsumt
  set fS : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦
    quadDistortion SigmaX w (universalCodebookReconstruct n M_code K hM_pos α Rstar cbook w SigmaX)
  set fSt : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦
    quadDistortion Sigmat w (universalCodebookReconstruct n M_code K hM_pos α Rstar cbook w Sigmat)
  have hfS_int := integrable_quadDistortion_universalCodebookReconstruct (K := K)
    hM_pos hn_pos_nat α Rstar B hSigma htr hcEC
  have hfSt_int := integrable_quadDistortion_universalCodebookReconstruct (K := K)
    hM_pos hn_pos_nat α Rstar B hSigmat htrt hcEC
  set E_W : Set (EuclideanSpace ℝ (Fin n)) := {w | ‖w‖ ≤ (n : ℝ) ^ B}
  have hEW_meas : MeasurableSet E_W := measurableSet_le continuous_norm.measurable measurable_const
  have hsplit : ∫ w, fSt w ∂μW = (∫ w in E_W, fSt w ∂μW) + ∫ w in E_Wᶜ, fSt w ∂μW :=
    (integral_add_compl hEW_meas hfSt_int).symm
  have htail_EWc : ∫ w in E_Wᶜ, fSt w ∂μW ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-A) := by
    have hpt_tail : ∀ w ∈ E_Wᶜ, fSt w ≤ 4 * (n : ℝ) ^ (2 * α + 1) * ‖w‖ ^ 2 := fun w hw ↦ by
      have hw_gt : (n : ℝ) ^ B < ‖w‖ := by simpa [E_W] using hw
      have hrec_sq : ‖universalCodebookReconstruct n M_code K hM_pos α Rstar cbook w Sigmat‖ ^ 2 ≤
          (n : ℝ) ^ (2 * α) * ‖w‖ ^ 2 := by
        have h1 : ‖universalCodebookReconstruct n M_code K hM_pos α Rstar cbook w Sigmat‖ ≤
            (n : ℝ) ^ α * ‖w‖ := by
          simpa only [universalCodebookReconstruct_def] using
            (norm_smul_codebook_le α hcEC _ _).trans
              (mul_le_mul_of_nonneg_left hw_gt.le (Real.rpow_nonneg hn_pos.le α))
        simpa [mul_pow, ← rpow_two_mul_eq_sq_ub hn_pos.le α] using
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hqd := (quadDistortion_le_trace_mul_norm_sq hSigmat htrt w _).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrec_sq (by positivity)))
      have hmul : (n : ℝ) ≤ (n : ℝ) ^ (2 * α + 1) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hα₀] : (1 : ℝ) ≤ 2 * α + 1)
      have hpow : 2 * (n : ℝ) * ((n : ℝ) ^ (2 * α) * ‖w‖ ^ 2) =
          2 * (n : ℝ) ^ (2 * α + 1) * ‖w‖ ^ 2 := by rw [Real.rpow_add hn_pos, Real.rpow_one]; ring
      nlinarith only [hqd, hmul, hpow, sq_nonneg ‖w‖]
    have hset := setIntegral_mono_on hfSt_int.integrableOn
      ((((memLp_two_norm_sq_stdGaussian n).integrable (by norm_num)).const_mul _).integrableOn)
      hEW_meas.compl hpt_tail
    have hind_eq : ∫ w in E_Wᶜ, 4 * (n : ℝ) ^ (2 * α + 1) * ‖w‖ ^ 2 ∂μW =
        4 * (n : ℝ) ^ (2 * α + 1) * ∫ w, Set.indicator {x : EuclideanSpace ℝ (Fin n) |
          (n : ℝ) ^ B < ‖x‖} (fun x ↦ ‖x‖ ^ 2) w ∂μW := by
      rw [integral_const_mul, ← integral_indicator hEW_meas.compl,
        show E_Wᶜ = {x : EuclideanSpace ℝ (Fin n) | (n : ℝ) ^ B < ‖x‖} by ext x; simp [E_W]]
    have hgauss_ind := integral_norm_sq_indicator_gt_stdGaussian_le (n := n)
      (Real.rpow_nonneg hn_pos.le B)
    rw [← rpow_two_mul_eq_sq_ub hn_pos.le B] at hgauss_ind
    have hexp_cmp : (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-(n : ℝ) ^ (2 * B) / 8) ≤
        Real.exp (-(1 / 16 * (n : ℝ) ^ (2 * B))) := by
      have h1 := mul_le_mul_of_nonneg_right (hn₁ n (by omega)) hn_pos.le
      rw [show (n : ℝ) ^ (2 * B - 1) * (n : ℝ) = (n : ℝ) ^ (2 * B) by
        conv_rhs => rw [show 2 * B = (2 * B - 1) + 1 by ring, Real.rpow_add hn_pos,
          Real.rpow_one]] at h1
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_; ring_nf at h1 ⊢; linarith only [h1]
    have hpowA : (n : ℝ) ^ (2 * α + 1 + A) * (n : ℝ) ^ (-A) = (n : ℝ) ^ (2 * α + 1) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have htail_num : 32 * (n : ℝ) ^ (2 * α + 1) * (2 : ℝ) ^ ((n : ℝ) / 2) *
        Real.exp (-(n : ℝ) ^ (2 * B) / 8) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-A) :=
      ((mul_le_mul_of_nonneg_left hexp_cmp
        (by positivity : 0 ≤ 32 * (n : ℝ) ^ (2 * α + 1))).trans_eq' (by ring)).trans
        ((mul_le_mul_of_nonneg_right (hn₂ n (by omega))
          (Real.rpow_nonneg hn_pos.le (-A))).trans_eq' (by rw [← hpowA]; ring))
    exact ((hset.trans_eq hind_eq).trans
      (mul_le_mul_of_nonneg_left hgauss_ind (by positivity))).trans (htail_num.trans_eq' (by ring))
  set err_EW : ℝ := (1 / 4 : ℝ) * (n : ℝ) ^ (-A) +
    C * γ * (n : ℝ) ^ (4 * B + 7) * (2 : ℝ) ^ (4 * (n : ℝ) * Rstar)
  have herr_EW_nn : 0 ≤ err_EW := by positivity
  have hEW_pt : ∀ w ∈ E_W, fSt w ≤ fS w + err_EW := fun w hw ↦ by
    have hw_norm : ‖w‖ ≤ (n : ℝ) ^ B := hw
    set q := tauGridVal n α K (tauGridIdx n α K (tauClamped α w SigmaX Rstar))
    set qt := tauGridVal n α K (tauGridIdx n α K (tauClamped α w Sigmat Rstar))
    set iStar : Fin M_code := finArgmin hM_pos (fun i ↦ quadDistortion SigmaX w (q • cbook i))
    have hfS_eq : fS w = quadDistortion SigmaX w (q • cbook iStar) := by
      dsimp only [fS]
      rw [universalCodebookReconstruct_def, tauClampedPSD_of_posSemidef α w hSigma Rstar]
    have hfSt_le : fSt w ≤ quadDistortion Sigmat w (qt • cbook iStar) := by
      dsimp only [fSt]
      rw [universalCodebookReconstruct_def, tauClampedPSD_of_posSemidef α w hSigmat Rstar]
      exact finArgmin_le hM_pos (fun i ↦ quadDistortion Sigmat w (qt • cbook i)) iStar
    have hgrid_sub : ∀ S : Matrix (Fin n) (Fin n) ℝ,
        |tauGridVal n α K (tauGridIdx n α K (tauClamped α w S Rstar)) -
          tauClamped α w S Rstar| ≤ (n : ℝ) ^ (α - p) := fun S ↦
      (tauGridVal_tauGridIdx_sub_le hn_pos_nat hK_pos α
        (tauClamped_nonneg α w S Rstar) (tauClamped_le α w S Rstar)).trans
        ((div_le_div_of_nonneg_left (Real.rpow_nonneg hn_pos.le α)
          (Real.rpow_pos_of_pos hn_pos p) hK_ge).trans_eq (Real.rpow_sub hn_pos α p).symm)
    have htau_mat : |tauMatrix w Sigmat Rstar - tauMatrix w SigmaX Rstar| ≤ γ * (n : ℝ) ^ B +
        tauPerturbConst Rstar * (n : ℝ) ^ B * γ * (n : ℝ) ^ 4 * (2 : ℝ) ^ (4 * (n : ℝ) * Rstar) :=
      abs_sub_comm (tauMatrix w Sigmat Rstar) (tauMatrix w SigmaX Rstar) ▸
        abs_tauMatrix_sub_le hn_pos_nat hR w hU hUt hlam hlamt hsum hsumt
          ((pi_norm_mulVec_transpose_le_norm hUt w).trans hw_norm)
          ((mulVec_transpose_sub_pi_norm_le hdU w).trans (mul_le_mul_of_nonneg_left hw_norm hγ_nn))
          hdlam
    have hqt_q : |qt - q| ≤ 2 * (n : ℝ) ^ (α - p) + γ * (n : ℝ) ^ B +
        tauPerturbConst Rstar * (n : ℝ) ^ B * γ * (n : ℝ) ^ 4 *
          (2 : ℝ) ^ (4 * (n : ℝ) * Rstar) := by
      have htri := (abs_sub_le qt (tauClamped α w Sigmat Rstar) q).trans (add_le_add le_rfl
        (abs_sub_le (tauClamped α w Sigmat Rstar) (tauClamped α w SigmaX Rstar) q))
      rw [abs_sub_comm (tauClamped α w SigmaX Rstar) q] at htri
      linarith only [htri, hgrid_sub Sigmat, hgrid_sub SigmaX,
        (abs_tauClamped_sub_le α w Sigmat SigmaX Rstar).trans htau_mat]
    set x := w - q • cbook iStar; set xt := w - qt • cbook iStar
    have hc_norm : ‖cbook iStar‖ ≤ (n : ℝ) ^ B :=
      (codebookNormEvent_apply n M_code B cbook).mp hcEC iStar
    have hB_le_αB : (n : ℝ) ^ B ≤ (n : ℝ) ^ (α + B) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hα₀] : B ≤ α + B)
    have hvec_bd : ∀ k : Fin (K + 1),
        ‖w - tauGridVal n α K k • cbook iStar‖ ≤ 2 * (n : ℝ) ^ (α + B) := fun k ↦ by
      have hbd : ‖tauGridVal n α K k • cbook iStar‖ ≤ (n : ℝ) ^ (α + B) := by
        simpa only [Real.rpow_add hn_pos] using norm_smul_codebook_le α hcEC k iStar
      exact (norm_sub_le _ _).trans (by linarith only [hw_norm, hB_le_αB, hbd])
    have hdx_norm : ‖xt - x‖ ≤ |qt - q| * (n : ℝ) ^ B := by
      rw [show xt - x = (q - qt) • cbook iStar by simp only [x, xt]; module,
        norm_smul, Real.norm_eq_abs, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hc_norm (abs_nonneg _)
    have hSigmat_op : ‖Sigmat‖ ≤ (n : ℝ) := l2OpNorm_orthogonal_diagonal_le hUt hlamt hsumt
    have hSig_sub_op : ‖Sigmat - SigmaX‖ ≤ 3 * γ * (n : ℝ) := norm_sub_rev SigmaX Sigmat ▸
      l2OpNorm_orthogonal_diagonal_sub_le hn_pos_nat hU hUt hlam hlamt hsum hsumt hγ_nn hdU hdlam
    have hpow_B1 : (n : ℝ) ^ B * (n : ℝ) * (n : ℝ) ^ (α + B) = (n : ℝ) ^ (α + 2 * B + 1) := by
      conv_rhs => rw [show (α + 2 * B + 1 : ℝ) = B + 1 + (α + B) by ring,
        Real.rpow_add hn_pos, Real.rpow_add hn_pos, Real.rpow_one]
    have hpow_2αB1 : (n : ℝ) ^ (α + B) * (n : ℝ) * (n : ℝ) ^ (α + B) =
        (n : ℝ) ^ (2 * α + 2 * B + 1) := by
      conv_rhs => rw [show (2 * α + 2 * B + 1 : ℝ) = (α + B) + 1 + (α + B) by ring,
        Real.rpow_add hn_pos, Real.rpow_add hn_pos, Real.rpow_one]
    have ht1 : |⟪xt - x, Matrix.toEuclideanLin Sigmat xt⟫| ≤
        2 * (n : ℝ) ^ (α + 2 * B + 1) * |qt - q| :=
      (abs_inner_lin_le_of_bounds hdx_norm hSigmat_op (hvec_bd _) (by positivity)
        hn_pos.le).trans_eq (by rw [← hpow_B1]; ring)
    have ht2 : |⟪x, Matrix.toEuclideanLin Sigmat (xt - x)⟫| ≤
        2 * (n : ℝ) ^ (α + 2 * B + 1) * |qt - q| :=
      (abs_inner_lin_le_of_bounds (hvec_bd _) hSigmat_op hdx_norm (by positivity)
        hn_pos.le).trans_eq (by rw [← hpow_B1]; ring)
    have ht3 : |⟪x, Matrix.toEuclideanLin (Sigmat - SigmaX) x⟫| ≤
        12 * γ * (n : ℝ) ^ (2 * α + 2 * B + 1) :=
      (abs_inner_lin_le_of_bounds (hvec_bd _) hSig_sub_op (hvec_bd _) (by positivity)
        (by positivity)).trans_eq (by rw [← hpow_2αB1]; ring)
    have hqd_diff : fSt w - fS w ≤
        4 * (n : ℝ) ^ (α + 2 * B + 1) * |qt - q| + 12 * γ * (n : ℝ) ^ (2 * α + 2 * B + 1) := by
      have hsub := quadDistortion_sub_eq_inner SigmaX Sigmat w (q • cbook iStar) (qt • cbook iStar)
      linarith only [hfSt_le, hfS_eq, hsub, ht1, ht2, ht3,
        le_abs_self ⟪xt - x, Matrix.toEuclideanLin Sigmat xt⟫,
        le_abs_self ⟪x, Matrix.toEuclideanLin Sigmat (xt - x)⟫,
        le_abs_self ⟪x, Matrix.toEuclideanLin (Sigmat - SigmaX) x⟫]
    have h2R_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * (n : ℝ) * Rstar) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hp1 : 4 * (n : ℝ) ^ (α + 2 * B + 1) * (2 * (n : ℝ) ^ (α - p)) ≤
        (1 / 4 : ℝ) * (n : ℝ) ^ (-A) := by
      have hexp : (n : ℝ) ^ (α + 2 * B + 1) * (n : ℝ) ^ (α - p) =
          (n : ℝ) ^ (2 * α + 2 * B + 1 - p) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hpow_le : (n : ℝ) ^ (2 * α + 2 * B + 1 - p) ≤ (n : ℝ) ^ (-A) / (n : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn_pos]
        exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_cast; linarith only [hp])
      have h8_le : 8 / (n : ℝ) ^ (2 : ℕ) ≤ (1 / 4 : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; nlinarith only [hn_ge6]
      exact (show 4 * (n : ℝ) ^ (α + 2 * B + 1) * (2 * (n : ℝ) ^ (α - p)) =
          8 * (n : ℝ) ^ (2 * α + 2 * B + 1 - p) by rw [← hexp]; ring).symm ▸
        ((mul_le_mul_of_nonneg_left hpow_le (by norm_num)).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right h8_le (Real.rpow_nonneg hn_pos.le (-A)))
    have hpow2 : (n : ℝ) ^ (α + 2 * B + 1) * (n : ℝ) ^ B ≤ (n : ℝ) ^ (4 * B + 7) := by
      rw [← Real.rpow_add hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hα₁, hB])
    have hpow3 : (n : ℝ) ^ (α + 2 * B + 1) * (n : ℝ) ^ B * (n : ℝ) ^ 4 ≤ (n : ℝ) ^ (4 * B + 7) := by
      rw [← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_cast; linarith only [hα₁, hB])
    have hp2 : 4 * (n : ℝ) ^ (α + 2 * B + 1) * (γ * (n : ℝ) ^ B) ≤
        4 * γ * (n : ℝ) ^ (4 * B + 7) * (2 : ℝ) ^ (4 * (n : ℝ) * Rstar) :=
      ((mul_le_mul_of_nonneg_left hpow2 (by positivity : 0 ≤ 4 * γ)).trans
        (le_mul_of_one_le_right (by positivity) h2R_ge1)).trans_eq' (by ring)
    have hp3 : 4 * (n : ℝ) ^ (α + 2 * B + 1) * (tauPerturbConst Rstar * (n : ℝ) ^ B * γ *
        (n : ℝ) ^ 4 * (2 : ℝ) ^ (4 * (n : ℝ) * Rstar)) ≤
        4 * tauPerturbConst Rstar * γ * (n : ℝ) ^ (4 * B + 7) * (2 : ℝ) ^ (4 * (n : ℝ) * Rstar) :=
      have := tauPerturbConst_pos hR
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow3
        (by positivity : 0 ≤ 4 * tauPerturbConst Rstar * γ)) (by positivity)).trans_eq' (by ring)
    have hp4 : 12 * γ * (n : ℝ) ^ (2 * α + 2 * B + 1) ≤
        12 * γ * (n : ℝ) ^ (4 * B + 7) * (2 : ℝ) ^ (4 * (n : ℝ) * Rstar) :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1
        (by linarith only [hα₁, hB] : 2 * α + 2 * B + 1 ≤ 4 * B + 7)) (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) h2R_ge1)
    have hqt_mul : 4 * (n : ℝ) ^ (α + 2 * B + 1) * |qt - q| ≤
        4 * (n : ℝ) ^ (α + 2 * B + 1) * (2 * (n : ℝ) ^ (α - p)) +
        4 * (n : ℝ) ^ (α + 2 * B + 1) * (γ * (n : ℝ) ^ B) +
        4 * (n : ℝ) ^ (α + 2 * B + 1) * (tauPerturbConst Rstar * (n : ℝ) ^ B * γ *
          (n : ℝ) ^ 4 * (2 : ℝ) ^ (4 * (n : ℝ) * Rstar)) :=
      (mul_le_mul_of_nonneg_left hqt_q (by positivity)).trans_eq (by ring)
    have hC_eq : err_EW = (1 / 4 : ℝ) * (n : ℝ) ^ (-A) +
        (4 + 4 * tauPerturbConst Rstar + 12) * γ * (n : ℝ) ^ (4 * B + 7) *
          (2 : ℝ) ^ (4 * (n : ℝ) * Rstar) := by simp only [err_EW, C]; ring
    linarith only [hqd_diff, hqt_mul, hp1, hp2, hp3, hp4, hC_eq]
  have hEW_int : ∫ w in E_W, fSt w ∂μW ≤ (∫ w, fS w ∂μW) + err_EW :=
    ((setIntegral_mono_on hfSt_int.integrableOn (hfS_int.integrableOn.add
      (integrableOn_const (measure_ne_top _ _))) hEW_meas hEW_pt).trans_eq (integral_add
      hfS_int.integrableOn (integrableOn_const (measure_ne_top _ _)))).trans (add_le_add
      (setIntegral_le_integral hfS_int (.of_forall fun w ↦ quadDistortion_nonneg hSigma _ _))
      (by rw [setIntegral_const, smul_eq_mul, mul_comm]
          exact mul_le_of_le_one_right herr_EW_nn measureReal_le_one))
  change ∫ w, fSt w ∂μW ≤ (∫ w, fS w ∂μW) + (1 / 2 : ℝ) * (n : ℝ) ^ (-A) +
    C * γ * (n : ℝ) ^ (4 * B + 7) * (2 : ℝ) ^ (4 * (n : ℝ) * Rstar)
  rw [hsplit]
  exact (add_le_add hEW_int htail_EWc).trans_eq (by simp only [err_EW]; ring)

/-- Symmetric two-sided perturbation bound corollary of `dist_perturb_union`. -/
theorem dist_perturb_union_abs {α Rstar B A p : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 4)
    (hR : 0 < Rstar) (hB : 10 < B) (hp : 2 * α + 2 * B + A + 3 ≤ p) :
    ∃ (n₀ : ℕ) (C : ℝ), 0 < n₀ ∧ 0 < C ∧ ∀ n : ℕ, n₀ ≤ n →
      let K := Nat.ceil ((n : ℝ) ^ p) + 1
      ∀ {M_code : ℕ} (hM_pos : 0 < M_code) {γ : ℝ}, 0 ≤ γ →
        ∀ {U Ut : Matrix (Fin n) (Fin n) ℝ}, U ∈ Matrix.orthogonalGroup (Fin n) ℝ →
          Ut ∈ Matrix.orthogonalGroup (Fin n) ℝ → ∀ {lam lamt : Fin n → ℝ},
          (∀ j, 0 ≤ lam j) → (∀ j, 0 ≤ lamt j) →
          ∑ j, lam j = (n : ℝ) → ∑ j, lamt j = (n : ℝ) →
          ‖U - Ut‖ ≤ γ → √(∑ j, (lam j - lamt j) ^ 2) ≤ γ * √(n : ℝ) →
          ∀ {cbook : Fin M_code → EuclideanSpace ℝ (Fin n)},
          cbook ∈ codebookNormEvent n M_code B →
          let SigmaX := U * Matrix.diagonal lam * Uᵀ
          let Sigmat := Ut * Matrix.diagonal lamt * Utᵀ
          |∫ w, quadDistortion Sigmat w
              (universalCodebookReconstruct n M_code K hM_pos α Rstar cbook w Sigmat)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) -
            ∫ w, quadDistortion SigmaX w
                (universalCodebookReconstruct n M_code K hM_pos α Rstar cbook w SigmaX)
              ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))| ≤
            (1 / 2 : ℝ) * (n : ℝ) ^ (-A) +
              C * γ * (n : ℝ) ^ (4 * B + 7) * (2 : ℝ) ^ (4 * (n : ℝ) * Rstar) := by
  obtain ⟨n₀, C, hn₀, hC, hmain⟩ := dist_perturb_union hα₀ hα₁ hR hB hp
  refine ⟨n₀, C, hn₀, hC, fun n hn ↦ ?_⟩
  intro K M_code hM_pos γ hγ_nn U Ut hU hUt lam lamt hlam hlamt hsum hsumt hdU hdlam cbook hcEC
  have h1 := hmain n hn hM_pos hγ_nn hU hUt hlam hlamt hsum hsumt hdU hdlam hcEC
  have h2 := hmain n hn hM_pos hγ_nn hUt hU hlamt hlam hsumt hsum (by rwa [norm_sub_rev])
    (by simpa only [sub_sq_comm] using hdlam) hcEC
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end Papers.arxiv_2602_05790
