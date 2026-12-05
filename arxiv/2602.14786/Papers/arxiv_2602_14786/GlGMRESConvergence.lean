module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Badahmane, Issa Ezzagouri, Xian-Ming
   GU, "A randomized global GMRES method for linear systems with multiple right-hand sides",
   arXiv:2602.14786v3, https://arxiv.org/abs/2602.14786. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_14786/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2602_14786.GlGMRES
public import Papers.arxiv_2602_14786.SpectralNorm
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Convergence Analysis of Global GMRES (Theorem 2.1)

Formalization of Section 2.2 (Theorem 2.1) of `arXiv:2602.14786v3`
(`main.tex`), covering the Bellalij–Jbilou–Sadok (2008) Vandermonde residual bounds for
diagonalizable coefficient matrices $A = Z \Lambda Z^{-1}$ using the true spectral norm $\|Z\|_2$
(`\eqref{eq:gamma_gl}`, `\eqref{eq:gl_bound_gamma}`). The condition-number min-max spectral bound
(`\eqref{eq:gl_minmax_bound}`) is proved in `Papers.arxiv_2602_14786.GlGMRESMinMax`.

## Source correspondence

- `main.tex` (`arXiv:2602.14786v3`), Section 2.2:
  - Theorem 2.1 (`\label{thm:gl_convergence}`, `\eqref{eq:gamma_gl}`, `\eqref{eq:gl_bound_gamma}`):
    `vandermondeMat`, `weightDiag`, `normalizedWeightDiag`, `sum_normalizedWeight_eq_one`,
    `glGMRES_residual_bound_of_isUnit`, `posDef_vandermonde_weight_of_injOn`,
    `glGMRES_residual_bound_of_injOn`, `glGMRES_residual_bound_real`,
    `glGMRES_normalized_residual_bound_of_isUnit`, `glGMRES_normalized_residual_bound_of_injOn`.
-/

public section

namespace Papers.arxiv_2602_14786

open Polynomial
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 4. Bellalij–Jbilou–Sadok Vandermonde Convergence Bound (Theorem 2.1) -/

section BellalijBound

/-- Complex rectangular Vandermonde matrix $V_{k+1} \in \mathbb{C}^{n \times (k+1)}$ with
$(r, j)$-entry $\lambda_r^j$ (`0 ≤ j ≤ k`). -/
def vandermondeMat {n : Type*} (lam : n → ℂ) (k : ℕ) : Matrix n (Fin (k + 1)) ℂ :=
  Matrix.rectVandermonde lam 1 (k + 1)

/-- Entrywise evaluation of `vandermondeMat`. -/
@[simp, grind =]
theorem vandermondeMat_apply {n : Type*} (lam : n → ℂ) (k : ℕ) (r : n) (j : Fin (k + 1)) :
    vandermondeMat lam k r j = lam r ^ (j : ℕ) := by
  simp [vandermondeMat, Matrix.rectVandermonde_apply]

/-- Diagonal weight matrix $D = \mathrm{diag}\!\left(\sum_{j=1}^s |\beta_{r,j}|^2\right)_{r \in n}
\in \mathbb{C}^{n \times n}$. -/
noncomputable def weightDiag {n s : Type*} [DecidableEq n] [Fintype s] (beta : Matrix n s ℂ) :
    Matrix n n ℂ :=
  Matrix.diagonal fun r ↦ ((∑ j : s, ‖beta r j‖ ^ 2 : ℝ) : ℂ)

/-- Definitional expansion of `weightDiag`. -/
theorem weightDiag_def {n s : Type*} [DecidableEq n] [Fintype s] (beta : Matrix n s ℂ) :
    weightDiag beta = Matrix.diagonal fun r ↦ ((∑ j : s, ‖beta r j‖ ^ 2 : ℝ) : ℂ) := by rfl

/-- Entrywise evaluation of `weightDiag`. -/
@[simp, grind =]
theorem weightDiag_apply {n s : Type*} [DecidableEq n] [Fintype s] (beta : Matrix n s ℂ)
    (r c : n) :
    weightDiag beta r c = if r = c then ((∑ j : s, ‖beta r j‖ ^ 2 : ℝ) : ℂ) else 0 := by
  simp [weightDiag, Matrix.diagonal_apply]

private lemma posSemidef_vandermonde_weight {n s : Type*} [Fintype n] [DecidableEq n] [Fintype s]
    (lam : n → ℂ) (beta : Matrix n s ℂ) (k : ℕ) :
    ((vandermondeMat lam k)ᴴ * weightDiag beta * vandermondeMat lam k).PosSemidef := by
  have hD : (weightDiag beta).PosSemidef := by
    rw [weightDiag, Matrix.posSemidef_diagonal_iff]
    exact fun r ↦ Complex.nonneg_iff.mpr ⟨Finset.sum_nonneg fun j _ ↦ sq_nonneg _, rfl⟩
  exact hD.conjTranspose_mul_mul_same (vandermondeMat lam k)

private lemma dotProduct_vandermonde_weight_eq {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] (lam : n → ℂ) (beta : Matrix n s ℂ) (k : ℕ) (w : Fin (k + 1) → ℂ) :
    star w ⬝ᵥ (((vandermondeMat lam k)ᴴ * weightDiag beta * vandermondeMat lam k) *ᵥ w) =
      ((∑ r : n, (∑ j : s, ‖beta r j‖ ^ 2) * ‖(vandermondeMat lam k *ᵥ w) r‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : star w ⬝ᵥ (((vandermondeMat lam k)ᴴ * weightDiag beta * vandermondeMat lam k) *ᵥ w) =
      star (vandermondeMat lam k *ᵥ w) ⬝ᵥ (weightDiag beta *ᵥ (vandermondeMat lam k *ᵥ w)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.star_mulVec]
  rw [h1, weightDiag, dotProduct, Complex.ofReal_sum]
  simp only [Matrix.mulVec_diagonal, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hnorm : star ((vandermondeMat lam k *ᵥ w) r) * (vandermondeMat lam k *ᵥ w) r =
      ((‖(vandermondeMat lam k *ᵥ w) r‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
  calc
    star ((vandermondeMat lam k *ᵥ w) r) *
        (((∑ j : s, ‖beta r j‖ ^ 2 : ℝ) : ℂ) * (vandermondeMat lam k *ᵥ w) r)
        = ((∑ j : s, ‖beta r j‖ ^ 2 : ℝ) : ℂ) *
            (star ((vandermondeMat lam k *ᵥ w) r) * (vandermondeMat lam k *ᵥ w) r) := by ring
    _ = ((∑ j : s, ‖beta r j‖ ^ 2 : ℝ) : ℂ) *
          ((‖(vandermondeMat lam k *ᵥ w) r‖ ^ 2 : ℝ) : ℂ) := by rw [hnorm]

/-- Any complex residual polynomial of degree at most $k$ with constant term $1$ upper-bounds
the real Gl-GMRES residual norm via taking its real-part polynomial. -/
theorem glGMRES_residual_le_complex_poly {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] {A : Matrix n n ℝ} {B X₀ Xk : Matrix n s ℝ} {k : ℕ}
    (hsol : IsGlGMRESSol A B X₀ k Xk) (w : Fin (k + 1) → ℂ) (hw0 : w 0 = 1) :
    ‖B - A * Xk‖ ≤ ‖aeval (A.map (algebraMap ℝ ℂ))
      (∑ m : Fin (k + 1), w m • (X : ℂ[X]) ^ (m : ℕ)) *
      (B - A * X₀).map (algebraMap ℝ ℂ)‖ := by
  let p : ℝ[X] := ∑ m : Fin (k + 1), (w m).re • X ^ (m : ℕ)
  let qC : ℂ[X] := ∑ m : Fin (k + 1), w m • X ^ (m : ℕ)
  have hp_mem : p ∈ Polynomial.residualPolySet ℝ k := by
    rw [Polynomial.mem_residualPolySet_iff]
    refine ⟨Polynomial.mem_degreeLE.mpr ((Polynomial.degree_sum_le _ _).trans
      (Finset.sup_le fun m _ ↦ (Polynomial.degree_smul_le _ _).trans
        ((Polynomial.degree_X_pow_le _).trans (WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp m.2))))),
      ?_⟩
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_smul, Polynomial.eval_pow,
      Polynomial.eval_X, smul_eq_mul]
    rw [Finset.sum_eq_single 0]
    · simp [hw0]
    · intro m _ hm0; simp [zero_pow (fun h ↦ hm0 (Fin.ext h))]
    · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
  obtain ⟨q, hq_deg, hp_eq⟩ := Polynomial.mem_residualPolySet_iff_exists_degreeLT.mp hp_mem
  set R₀ := B - A * X₀
  set Zkry := aeval A q * R₀
  have hres_poly : R₀ - A * Zkry = aeval A p * R₀ := by
    have hp_eval : aeval A p = 1 - A * aeval A q := by
      rw [hp_eq, map_sub, map_one, map_mul, aeval_X]
    rw [hp_eval, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hmin : ‖B - A * Xk‖ ≤ ‖aeval A p * R₀‖ := by
    rw [← hres_poly]
    exact hsol.2 Zkry ((mem_globalKrylovSubspace_iff_exists_poly A R₀ Zkry k).mpr
      ⟨q, Polynomial.mem_degreeLT.mp hq_deg, rfl⟩)
  set AC := A.map (algebraMap ℝ ℂ)
  set R₀C := R₀.map (algebraMap ℝ ℂ)
  have hreal_part : ∀ (r : n) (c : s), (aeval A p * R₀) r c = ((aeval AC qC * R₀C) r c).re := by
    intro r c
    have hpow : ∀ m : ℕ, (AC ^ m * R₀C) r c = (((A ^ m * R₀) r c : ℝ) : ℂ) := fun m ↦ by
      have hmap : ((A ^ m * R₀).map (algebraMap ℝ ℂ)) = AC ^ m * R₀C := by
        rw [Matrix.map_mul, Matrix.map_pow]
      exact (congr_fun (congr_fun hmap r) c).symm
    simp only [p, qC, map_sum, map_smul, aeval_X_pow, Matrix.sum_mul, Matrix.sum_apply,
      Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Complex.re_sum, hpow]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [Complex.mul_re]
  have hnorm_re : ‖aeval A p * R₀‖ ≤ ‖aeval AC qC * R₀C‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← frobeniusNorm_eq_norm, frobeniusNorm_sq, frobeniusInner_eq_sum,
      Matrix.frobenius_norm_sq_eq_sum_normSq]
    refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
    have hle := Complex.re_sq_le_normSq ((aeval AC qC * R₀C) r c)
    rwa [← hreal_part r c] at hle
  exact hmin.trans hnorm_re

/-- Bellalij–Jbilou–Sadok (2008) convergence bound for Global GMRES on a diagonalizable matrix
$A = Z \mathrm{diag}(\lambda) Z^{-1}$ with initial residual $R_0 = Z \beta$ (Theorem 2.1). -/
theorem glGMRES_residual_bound_of_isUnit {n s : Type*} [Fintype n] [DecidableEq n] [Fintype s]
    {A : Matrix n n ℝ} {B X₀ Xk : Matrix n s ℝ} {k : ℕ}
    {Z : Matrix n n ℂ} {lam : n → ℂ} {beta : Matrix n s ℂ}
    (hZ : IsUnit Z)
    (hA : A.map (algebraMap ℝ ℂ) = Z * Matrix.diagonal lam * Z⁻¹)
    (hR₀ : (B - A * X₀).map (algebraMap ℝ ℂ) = Z * beta)
    (hsol : IsGlGMRESSol A B X₀ k Xk)
    (hM : IsUnit ((vandermondeMat lam k)ᴴ * weightDiag beta * vandermondeMat lam k)) :
    0 < RCLike.re (star (Pi.single 0 1) ⬝ᵥ
      (((vandermondeMat lam k)ᴴ * weightDiag beta * vandermondeMat lam k)⁻¹ *ᵥ Pi.single 0 1)) ∧
    ‖B - A * Xk‖ ^ 2 ≤ (l2OperatorNorm Z) ^ 2 / RCLike.re (star (Pi.single 0 1) ⬝ᵥ
      (((vandermondeMat lam k)ᴴ * weightDiag beta * vandermondeMat lam k)⁻¹ *ᵥ Pi.single 0 1)) := by
  set M := (vandermondeMat lam k)ᴴ * weightDiag beta * vandermondeMat lam k
  set e₀ : Fin (k + 1) → ℂ := Pi.single 0 1
  have hM_pd : M.PosDef := (posSemidef_vandermonde_weight lam beta k).posDef_iff_isUnit.mpr hM
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by have h := congr_fun h0 0; simp [e₀] at h
  have hquad_pos : 0 < star e₀ ⬝ᵥ (M⁻¹ *ᵥ e₀) :=
    (Matrix.posDef_inv_iff.mpr hM_pd).dotProduct_mulVec_pos he₀_ne
  obtain ⟨hα_pos, hα_im⟩ := Complex.pos_iff.mp hquad_pos
  set α : ℝ := RCLike.re (star e₀ ⬝ᵥ (M⁻¹ *ᵥ e₀))
  refine ⟨hα_pos, ?_⟩
  have hquad_eq : star e₀ ⬝ᵥ (M⁻¹ *ᵥ e₀) = (α : ℂ) := Complex.ext rfl hα_im.symm
  set u : Fin (k + 1) → ℂ := M⁻¹ *ᵥ e₀
  set w : Fin (k + 1) → ℂ := (α : ℂ)⁻¹ • u
  have hu0 : u 0 = (α : ℂ) := by
    have hdot : star e₀ ⬝ᵥ u = u 0 := by
      simp only [e₀, dotProduct]; rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb0; simp [hb0]
      · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
    rw [← hdot, hquad_eq]
  have hw0 : w 0 = 1 := by
    simp only [w, Pi.smul_apply, hu0, smul_eq_mul]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hα_pos.ne')
  have hMu : M *ᵥ u = e₀ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (M.isUnit_iff_isUnit_det.mp hM),
      Matrix.one_mulVec]
  have hwMw : star w ⬝ᵥ (M *ᵥ w) = ((α⁻¹ : ℝ) : ℂ) := by
    have h1 : star u ⬝ᵥ e₀ = (α : ℂ) := by
      have hconj := congr_arg star hquad_eq
      have hstar : star (star e₀ ⬝ᵥ u) = star u ⬝ᵥ e₀ := by simp [dotProduct, mul_comm]
      rw [hstar] at hconj; simpa using hconj
    calc
      star w ⬝ᵥ (M *ᵥ w) = (α : ℂ)⁻¹ * (α : ℂ)⁻¹ * (star u ⬝ᵥ (M *ᵥ u)) := by
        simp only [w, Pi.star_apply, Pi.smul_apply, RCLike.star_def, smul_eq_mul,
          Matrix.mulVec_smul, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hconj : starRingEnd ℂ ((α : ℂ)⁻¹) = (α : ℂ)⁻¹ := by simp
        rw [map_mul, hconj]; ring
      _ = (α : ℂ)⁻¹ * (α : ℂ)⁻¹ * (α : ℂ) := by rw [hMu, h1]
      _ = ((α⁻¹ : ℝ) : ℂ) := by push_cast; field_simp [Complex.ofReal_ne_zero.mpr hα_pos.ne']
  let qC : ℂ[X] := ∑ m : Fin (k + 1), w m • X ^ (m : ℕ)
  set AC := A.map (algebraMap ℝ ℂ)
  set R₀C := (B - A * X₀).map (algebraMap ℝ ℂ)
  set Y : Matrix n s ℂ := Matrix.diagonal (fun r ↦ qC.eval (lam r)) * beta
  have hAC_eval : aeval AC qC * R₀C = Z * Y := by
    rw [Matrix.aeval_conj_diagonal hZ lam hA qC, hR₀, Matrix.mul_assoc,
      ← Matrix.mul_assoc Z⁻¹ Z, Matrix.nonsing_inv_mul Z (Z.isUnit_iff_isUnit_det.mp hZ),
      Matrix.one_mul, Matrix.mul_assoc]
  have hY_norm : ‖Y‖ ^ 2 = α⁻¹ := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    have hsum_eq : ∑ r : n, ∑ j : s, Complex.normSq (Y r j) =
        ∑ r : n, (∑ j : s, ‖beta r j‖ ^ 2) * ‖(vandermondeMat lam k *ᵥ w) r‖ ^ 2 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hq_eval : qC.eval (lam r) = (vandermondeMat lam k *ᵥ w) r := by
        simp only [qC, Polynomial.eval_finsetSum, Polynomial.eval_smul, Polynomial.eval_pow,
          Polynomial.eval_X, smul_eq_mul, Matrix.mulVec, dotProduct, vandermondeMat_apply]
        exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
      have hYrj : ∀ j : s, Complex.normSq (Y r j) =
          ‖(vandermondeMat lam k *ᵥ w) r‖ ^ 2 * ‖beta r j‖ ^ 2 := fun j ↦ by
        simp only [Y, Matrix.diagonal_mul, hq_eval, Complex.normSq_eq_norm_sq, norm_mul]; ring
      simp_rw [hYrj, ← Finset.mul_sum, mul_comm]
    rw [hsum_eq]
    have hre := congr_arg Complex.re (dotProduct_vandermonde_weight_eq lam beta k w)
    rw [hwMw] at hre; simpa only [Complex.ofReal_re] using hre.symm
  have hXk_sq : ‖B - A * Xk‖ ^ 2 ≤ l2OperatorNorm Z ^ 2 * α⁻¹ := by
    calc ‖B - A * Xk‖ ^ 2 ≤ ‖aeval AC qC * R₀C‖ ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
            (glGMRES_residual_le_complex_poly hsol w hw0)
      _ = ‖Z * Y‖ ^ 2 := by rw [hAC_eval]
      _ ≤ l2OperatorNorm Z ^ 2 * ‖Y‖ ^ 2 := frobenius_norm_sq_mul_le_l2OperatorNorm_sq Z Y
      _ = l2OperatorNorm Z ^ 2 * α⁻¹ := by rw [hY_norm]
  rwa [div_eq_mul_inv]

/-- Positive definiteness of $V_{k+1}^H D V_{k+1}$ whenever there exists a subset $S \subseteq n$
of cardinality at least $k + 1$ on which $\lambda$ is injective and the row weights
$\sum_{j=1}^s |\beta_{r,j}|^2$ are strictly positive. -/
theorem posDef_vandermonde_weight_of_injOn {n s : Type*} [Fintype n] [DecidableEq n] [Fintype s]
    {lam : n → ℂ} {beta : Matrix n s ℂ} {k : ℕ}
    (h : ∃ S : Finset n, k + 1 ≤ S.card ∧ Set.InjOn lam S ∧
      ∀ r ∈ S, 0 < ∑ j : s, ‖beta r j‖ ^ 2) :
    ((vandermondeMat lam k)ᴴ * weightDiag beta * vandermondeMat lam k).PosDef := by
  rw [(posSemidef_vandermonde_weight lam beta k).posDef_iff_mulVec_injective]
  suffices hker : ∀ x : Fin (k + 1) → ℂ,
      ((vandermondeMat lam k)ᴴ * weightDiag beta * vandermondeMat lam k) *ᵥ x = 0 → x = 0 by
    exact fun x y hxy ↦ sub_eq_zero.mp (hker (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self]))
  intro x hx
  have hsum_zero :
      ∑ r : n, (∑ j : s, ‖beta r j‖ ^ 2) * ‖(vandermondeMat lam k *ᵥ x) r‖ ^ 2 = 0 := by
    have hre := congr_arg Complex.re (dotProduct_vandermonde_weight_eq lam beta k x)
    rw [hx, dotProduct_zero, Complex.zero_re] at hre
    simpa only [Complex.ofReal_re] using hre.symm
  obtain ⟨S, hScard, hinjS, hwS⟩ := h
  have hvanish_S : ∀ r ∈ S, (vandermondeMat lam k *ᵥ x) r = 0 := fun r hr ↦ by
    have hterm_zero := Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg
      (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (sq_nonneg _)) |>.mp hsum_zero r
      (Finset.mem_univ r)
    rcases mul_eq_zero.mp hterm_zero with hw0 | hnorm0
    · exact absurd hw0 (hwS r hr).ne'
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hScard
  let e : Fin (k + 1) ≃ T := (T.equivFinOfCardEq hTcard).symm
  let ι : Fin (k + 1) → n := fun m ↦ (e m).1
  have hinj_lam : Function.Injective (lam ∘ ι) := fun a b hab ↦
    e.injective (Subtype.ext (hinjS (hTS (e a).2) (hTS (e b).2) hab))
  refine Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hinj_lam fun m ↦ ?_
  simpa [Function.comp_apply, Matrix.mulVec, dotProduct, vandermondeMat_apply] using
    hvanish_S (ι m) (hTS (e m).2)

/-- Bellalij–Jbilou–Sadok (2008) convergence bound under distinct active eigenvalues
($k + 1 \le |S|$, $\lambda|_S$ injective, and $\sum_j |\beta_{r,j}|^2 > 0$ on $S$). -/
theorem glGMRES_residual_bound_of_injOn {n s : Type*} [Fintype n] [DecidableEq n] [Fintype s]
    {A : Matrix n n ℝ} {B X₀ Xk : Matrix n s ℝ} {k : ℕ}
    {Z : Matrix n n ℂ} {lam : n → ℂ} {beta : Matrix n s ℂ}
    (hZ : IsUnit Z)
    (hA : A.map (algebraMap ℝ ℂ) = Z * Matrix.diagonal lam * Z⁻¹)
    (hR₀ : (B - A * X₀).map (algebraMap ℝ ℂ) = Z * beta)
    (hsol : IsGlGMRESSol A B X₀ k Xk)
    (h : ∃ S : Finset n, k + 1 ≤ S.card ∧ Set.InjOn lam S ∧
      ∀ r ∈ S, 0 < ∑ j : s, ‖beta r j‖ ^ 2) :
    0 < RCLike.re (star (Pi.single 0 1) ⬝ᵥ
      (((vandermondeMat lam k)ᴴ * weightDiag beta * vandermondeMat lam k)⁻¹ *ᵥ Pi.single 0 1)) ∧
    ‖B - A * Xk‖ ^ 2 ≤ (l2OperatorNorm Z) ^ 2 / RCLike.re (star (Pi.single 0 1) ⬝ᵥ
      (((vandermondeMat lam k)ᴴ * weightDiag beta * vandermondeMat lam k)⁻¹ *ᵥ Pi.single 0 1)) :=
  glGMRES_residual_bound_of_isUnit hZ hA hR₀ hsol (posDef_vandermonde_weight_of_injOn h).isUnit

/-- Complexification commutes with matrix inverse for invertible real matrices. -/
theorem map_inv_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℝ} (hZ : IsUnit Z) :
    Z⁻¹.map (algebraMap ℝ ℂ) = (Z.map (algebraMap ℝ ℂ))⁻¹ := by
  symm; apply Matrix.inv_eq_left_inv
  have h2 := congr_arg (Matrix.map · (algebraMap ℝ ℂ))
    (Matrix.nonsing_inv_mul Z (Z.isUnit_iff_isUnit_det.mp hZ))
  have hmap1 : (1 : Matrix n n ℝ).map (algebraMap ℝ ℂ) = 1 := by
    ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
  rwa [Matrix.map_mul, hmap1] at h2

/-- Complexification preserves a real diagonalization $A = Z \mathrm{diag}(\lambda) Z^{-1}$. -/
theorem map_conj_diagonal_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    {A Z : Matrix n n ℝ} {lam : n → ℝ}
    (hZ : IsUnit Z) (hA : A = Z * Matrix.diagonal lam * Z⁻¹) :
    A.map (algebraMap ℝ ℂ) =
      Z.map (algebraMap ℝ ℂ) * Matrix.diagonal (fun r ↦ (lam r : ℂ)) *
        (Z.map (algebraMap ℝ ℂ))⁻¹ := by
  have hmap := congr_arg (Matrix.map · (algebraMap ℝ ℂ)) hA
  have hdiag : (Matrix.diagonal lam).map (algebraMap ℝ ℂ) =
      Matrix.diagonal (fun r ↦ (lam r : ℂ)) := by
    ext i j; simp only [Matrix.map_apply, Matrix.diagonal_apply]; split_ifs <;> simp
  rwa [Matrix.map_mul, Matrix.map_mul, hdiag, map_inv_ofReal hZ] at hmap

/-- Real-diagonalizable specialization of Theorem 2.1 for $A = Z \mathrm{diag}(\lambda) Z^{-1}$
with real $Z, \lambda, \beta$. -/
theorem glGMRES_residual_bound_real {n s : Type*} [Fintype n] [DecidableEq n] [Fintype s]
    {A : Matrix n n ℝ} {B X₀ Xk : Matrix n s ℝ} {k : ℕ}
    {Z : Matrix n n ℝ} {lam : n → ℝ} {beta : Matrix n s ℝ}
    (hZ : IsUnit Z) (hA : A = Z * Matrix.diagonal lam * Z⁻¹) (hR₀ : B - A * X₀ = Z * beta)
    (hsol : IsGlGMRESSol A B X₀ k Xk)
    (h : ∃ S : Finset n, k + 1 ≤ S.card ∧ Set.InjOn lam S ∧
      ∀ r ∈ S, 0 < ∑ j : s, beta r j ^ 2) :
    let lamC : n → ℂ := fun r ↦ (lam r : ℂ)
    let betaC : Matrix n s ℂ := beta.map (algebraMap ℝ ℂ)
    0 < RCLike.re (star (Pi.single 0 1) ⬝ᵥ
      (((vandermondeMat lamC k)ᴴ * weightDiag betaC * vandermondeMat lamC k)⁻¹ *ᵥ Pi.single 0 1)) ∧
    ‖B - A * Xk‖ ^ 2 ≤ (l2OperatorNorm Z) ^ 2 / RCLike.re (star (Pi.single 0 1) ⬝ᵥ
      (((vandermondeMat lamC k)ᴴ * weightDiag betaC * vandermondeMat lamC k)⁻¹ *ᵥ
        Pi.single 0 1)) := by
  dsimp only
  set lamC : n → ℂ := fun r ↦ (lam r : ℂ)
  set betaC : Matrix n s ℂ := beta.map (algebraMap ℝ ℂ)
  have hZc : IsUnit (Z.map (algebraMap ℝ ℂ)) := hZ.map (RingHom.mapMatrix (algebraMap ℝ ℂ))
  have hAc := map_conj_diagonal_ofReal hZ hA
  have hR₀c : (B - A * X₀).map (algebraMap ℝ ℂ) = Z.map (algebraMap ℝ ℂ) * betaC := by
    have hmap := congr_arg (Matrix.map · (algebraMap ℝ ℂ)) hR₀; rwa [Matrix.map_mul] at hmap
  have hc : ∃ S : Finset n, k + 1 ≤ S.card ∧ Set.InjOn lamC S ∧
      ∀ r ∈ S, 0 < ∑ j : s, ‖betaC r j‖ ^ 2 := by
    obtain ⟨S, hScard, hinj, hw⟩ := h
    exact ⟨S, hScard, fun a ha b hb hab ↦ hinj ha hb (Complex.ofReal_injective hab),
      fun r hr ↦ by simpa [betaC, Real.norm_eq_abs, sq_abs] using hw r hr⟩
  have hres := glGMRES_residual_bound_of_injOn hZc hAc hR₀c hsol hc
  rwa [l2OperatorNorm_map_ofReal] at hres

/-- Normalized diagonal weight matrix
$D_\gamma = \mathrm{diag}\!\left(\frac{\sum_{j=1}^s |\beta_{r,j}|^2}{\|\beta\|_F^2}\right)_{r \in n}
\in \mathbb{C}^{n \times n}$ (`\eqref{eq:gamma_gl}`). -/
noncomputable def normalizedWeightDiag {n s : Type*} [Fintype n] [DecidableEq n] [Fintype s]
    (beta : Matrix n s ℂ) : Matrix n n ℂ :=
  Matrix.diagonal fun r ↦ (((∑ j : s, ‖beta r j‖ ^ 2) / ‖beta‖ ^ 2 : ℝ) : ℂ)

/-- Definitional expansion of `normalizedWeightDiag`. -/
theorem normalizedWeightDiag_def {n s : Type*} [Fintype n] [DecidableEq n] [Fintype s]
    (beta : Matrix n s ℂ) :
    normalizedWeightDiag beta =
      Matrix.diagonal fun r ↦ (((∑ j : s, ‖beta r j‖ ^ 2) / ‖beta‖ ^ 2 : ℝ) : ℂ) := by rfl

/-- Entrywise evaluation of `normalizedWeightDiag`. -/
@[simp, grind =]
theorem normalizedWeightDiag_apply {n s : Type*} [Fintype n] [DecidableEq n] [Fintype s]
    (beta : Matrix n s ℂ) (r c : n) :
    normalizedWeightDiag beta r c =
      if r = c then (((∑ j : s, ‖beta r j‖ ^ 2) / ‖beta‖ ^ 2 : ℝ) : ℂ) else 0 := by
  simp [normalizedWeightDiag, Matrix.diagonal_apply]

/-- For nonzero $\beta$, the normalized weights $\gamma_r = \sum_{j=1}^s |\beta_{r,j}|^2 /
\|\beta\|_F^2$ sum to $1$ (`\eqref{eq:gamma_gl}`). -/
theorem sum_normalizedWeight_eq_one {n s : Type*} [Fintype n] [Fintype s]
    {beta : Matrix n s ℂ} (hbeta : beta ≠ 0) :
    ∑ r : n, (∑ j : s, ‖beta r j‖ ^ 2) / ‖beta‖ ^ 2 = 1 := by
  rw [← Finset.sum_div]
  have hnorm_sq : ‖beta‖ ^ 2 = ∑ r : n, ∑ j : s, ‖beta r j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦
      Complex.normSq_eq_norm_sq (beta r j)
  rw [← hnorm_sq]
  exact div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hbeta))

private lemma normalizedWeightDiag_eq_smul_weightDiag {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] (beta : Matrix n s ℂ) :
    normalizedWeightDiag beta = (((‖beta‖ ^ 2 : ℝ) : ℂ)⁻¹) • weightDiag beta := by
  ext r c
  simp only [normalizedWeightDiag_apply, weightDiag_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · push_cast; ring
  · simp

/-- Normalized Bellalij–Jbilou–Sadok convergence bound (`\eqref{eq:gl_bound_gamma}`, Theorem 2.1):
when $\beta \ne 0$ and $\overline{V}_{k+1}^H D_\gamma \overline{V}_{k+1}$ is invertible,
$\|R_k\|_F^2 / \|\beta\|_F^2 \le \|Z\|_2^2 / (e_1^H (\overline{V}_{k+1}^H D_\gamma
\overline{V}_{k+1})^{-1} e_1)$. -/
theorem glGMRES_normalized_residual_bound_of_isUnit {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] {A : Matrix n n ℝ} {B X₀ Xk : Matrix n s ℝ} {k : ℕ}
    {Z : Matrix n n ℂ} {lam : n → ℂ} {beta : Matrix n s ℂ}
    (hZ : IsUnit Z)
    (hA : A.map (algebraMap ℝ ℂ) = Z * Matrix.diagonal lam * Z⁻¹)
    (hR₀ : (B - A * X₀).map (algebraMap ℝ ℂ) = Z * beta)
    (hsol : IsGlGMRESSol A B X₀ k Xk)
    (hbeta : beta ≠ 0)
    (hM : IsUnit ((vandermondeMat lam k)ᴴ * normalizedWeightDiag beta * vandermondeMat lam k)) :
    0 < RCLike.re (star (Pi.single 0 1) ⬝ᵥ
      (((vandermondeMat lam k)ᴴ * normalizedWeightDiag beta * vandermondeMat lam k)⁻¹ *ᵥ
        Pi.single 0 1)) ∧
    ‖B - A * Xk‖ ^ 2 / ‖beta‖ ^ 2 ≤ (l2OperatorNorm Z) ^ 2 / RCLike.re (star (Pi.single 0 1) ⬝ᵥ
      (((vandermondeMat lam k)ᴴ * normalizedWeightDiag beta * vandermondeMat lam k)⁻¹ *ᵥ
        Pi.single 0 1)) := by
  set cR : ℝ := ‖beta‖ ^ 2
  have hcR_pos : 0 < cR := sq_pos_of_pos (norm_pos_iff.mpr hbeta)
  set c : ℂ := (cR : ℂ)
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hcR_pos.ne'
  set M := (vandermondeMat lam k)ᴴ * weightDiag beta * vandermondeMat lam k
  set Mγ := (vandermondeMat lam k)ᴴ * normalizedWeightDiag beta * vandermondeMat lam k
  have hMγ_eq : Mγ = c⁻¹ • M := by
    simp only [Mγ, M, c, cR, normalizedWeightDiag_eq_smul_weightDiag, Matrix.mul_smul,
      Matrix.smul_mul]
  have hM_eq : M = c • Mγ := by
    rw [hMγ_eq, smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
  have hM_unit : IsUnit M := by
    refine ⟨⟨M, c⁻¹ • Mγ⁻¹, ?_, ?_⟩, rfl⟩
    · rw [hM_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc_ne, one_smul,
        Matrix.mul_nonsing_inv _ (Mγ.isUnit_iff_isUnit_det.mp hM)]
    · rw [hM_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc_ne, one_smul,
        Matrix.nonsing_inv_mul _ (Mγ.isUnit_iff_isUnit_det.mp hM)]
  have hMγ_inv : Mγ⁻¹ = c • M⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [hMγ_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc_ne, one_smul,
      Matrix.nonsing_inv_mul _ (M.isUnit_iff_isUnit_det.mp hM_unit)]
  have hquad_re : RCLike.re (star (Pi.single 0 1 : Fin (k + 1) → ℂ) ⬝ᵥ (Mγ⁻¹ *ᵥ Pi.single 0 1)) =
      cR * RCLike.re (star (Pi.single 0 1 : Fin (k + 1) → ℂ) ⬝ᵥ (M⁻¹ *ᵥ Pi.single 0 1)) := by
    rw [hMγ_inv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    simp [c]
  obtain ⟨hα_pos, hbound⟩ := glGMRES_residual_bound_of_isUnit hZ hA hR₀ hsol hM_unit
  rw [hquad_re]
  refine ⟨mul_pos hcR_pos hα_pos, ?_⟩
  rw [mul_comm cR, ← div_div]
  exact div_le_div_of_nonneg_right hbound hcR_pos.le

/-- Normalized Bellalij–Jbilou–Sadok convergence bound (`\eqref{eq:gl_bound_gamma}`, Theorem 2.1)
under distinct active eigenvalues ($k + 1 \le |S|$, $\lambda|_S$ injective, and
$\sum_j |\beta_{r,j}|^2 > 0$ on $S$). -/
theorem glGMRES_normalized_residual_bound_of_injOn {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] {A : Matrix n n ℝ} {B X₀ Xk : Matrix n s ℝ} {k : ℕ}
    {Z : Matrix n n ℂ} {lam : n → ℂ} {beta : Matrix n s ℂ}
    (hZ : IsUnit Z)
    (hA : A.map (algebraMap ℝ ℂ) = Z * Matrix.diagonal lam * Z⁻¹)
    (hR₀ : (B - A * X₀).map (algebraMap ℝ ℂ) = Z * beta)
    (hsol : IsGlGMRESSol A B X₀ k Xk)
    (h : ∃ S : Finset n, k + 1 ≤ S.card ∧ Set.InjOn lam S ∧
      ∀ r ∈ S, 0 < ∑ j : s, ‖beta r j‖ ^ 2) :
    0 < RCLike.re (star (Pi.single 0 1) ⬝ᵥ
      (((vandermondeMat lam k)ᴴ * normalizedWeightDiag beta * vandermondeMat lam k)⁻¹ *ᵥ
        Pi.single 0 1)) ∧
    ‖B - A * Xk‖ ^ 2 / ‖beta‖ ^ 2 ≤ (l2OperatorNorm Z) ^ 2 / RCLike.re (star (Pi.single 0 1) ⬝ᵥ
      (((vandermondeMat lam k)ᴴ * normalizedWeightDiag beta * vandermondeMat lam k)⁻¹ *ᵥ
        Pi.single 0 1)) := by
  have hbeta : beta ≠ 0 := by
    obtain ⟨S, hScard, _, hwS⟩ := h
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (Nat.succ_pos k) hScard)
    intro h0; have hpos := hwS r hr; simp [h0] at hpos
  have hM_unit : IsUnit ((vandermondeMat lam k)ᴴ * weightDiag beta * vandermondeMat lam k) :=
    (posDef_vandermonde_weight_of_injOn h).isUnit
  set c : ℂ := ((‖beta‖ ^ 2 : ℝ) : ℂ)
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hbeta))
  set M := (vandermondeMat lam k)ᴴ * weightDiag beta * vandermondeMat lam k
  set Mγ := (vandermondeMat lam k)ᴴ * normalizedWeightDiag beta * vandermondeMat lam k
  have hMγ_eq : Mγ = c⁻¹ • M := by
    simp only [Mγ, M, c, normalizedWeightDiag_eq_smul_weightDiag, Matrix.mul_smul, Matrix.smul_mul]
  have hMγ_unit : IsUnit Mγ := by
    refine ⟨⟨Mγ, c • M⁻¹, ?_, ?_⟩, rfl⟩
    · rw [hMγ_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc_ne, one_smul,
        Matrix.mul_nonsing_inv _ (M.isUnit_iff_isUnit_det.mp hM_unit)]
    · rw [hMγ_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc_ne, one_smul,
        Matrix.nonsing_inv_mul _ (M.isUnit_iff_isUnit_det.mp hM_unit)]
  exact glGMRES_normalized_residual_bound_of_isUnit hZ hA hR₀ hsol hbeta hMγ_unit

/-- Expansion of a residual polynomial of degree at most $k$ as a finite sum over `Fin (k + 1)`. -/
theorem eq_sum_fin_of_mem_residualPolySet {R : Type*} [Semiring R] {k : ℕ} {p : R[X]}
    (hp : p ∈ Polynomial.residualPolySet R k) :
    p = ∑ m : Fin (k + 1), p.coeff m • X ^ (m : ℕ) := by
  have hlt : p.natDegree < k + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le
      (Polynomial.mem_degreeLE.mp (Polynomial.mem_residualPolySet_iff.mp hp).1))
  conv_lhs => rw [Polynomial.as_sum_range' p (k + 1) hlt, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]

end BellalijBound

end Papers.arxiv_2602_14786
