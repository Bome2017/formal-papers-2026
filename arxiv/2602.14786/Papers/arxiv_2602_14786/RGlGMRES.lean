module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Badahmane, Issa Ezzagouri, Xian-Ming
   GU, "A randomized global GMRES method for linear systems with multiple right-hand sides",
   arXiv:2602.14786v3, https://arxiv.org/abs/2602.14786. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2602_14786.GlGMRESMinMax
public import Papers.arxiv_2602_14786.RGlArnoldi
public import Papers.arxiv_2602_14786.SubspaceEmbedding

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Papers.arxiv_2602_14786.KrylovHelpers

/-!
# RGl-GMRES Residual Comparison, Convergence Bounds, and Non-Vacuity Witnesses

Formalization of Proposition 3.3 and Theorem 3.1 (Eqs. (3.12), (3.13)) of `arXiv:2602.14786v3`
(`main.tex`), conditioned on the deterministic $\varepsilon$-subspace embedding event (the
probabilistic $(r, \varepsilon, \delta)$-oblivious subspace embedding counterparts live in
`Papers.arxiv_2602_14786.RGlGMRESOblivious`), together with concrete intended-domain non-vacuity
and sharpness witnesses on a $2 \times 2$ non-symmetric matrix system with $s = 2$ right-hand sides:
1. Column-wise Krylov containment and dimension bound: every matrix in $\mathcal{K}_k(A, R_0)$
   has all columns in the joint column Krylov subspace
   $\mathcal{W}_k(A, R_0) = \bigsqcup_{j=1}^s \mathcal{K}_k(A, (R_0)_{\bullet, j})$ of dimension
   at most $\min(n, s k)$, and every residual $B - A X$ for $X \in X_0 + \mathcal{K}_k(A, R_0)$
   lies in $\mathcal{K}_{k+1}(A, R_0)$.
2. **Proposition 3.3 (`rglGMRES_residual_sq_le_glGMRES`,
   `rglGMRES_residual_sq_le_glGMRES_of_matrixEmbedding`)**: for any $\varepsilon$-subspace
   embedding $\Theta$ of the $(k+1)$-st Krylov column subspace (or matrix subspace), the
   $k$-th RGl-GMRES residual $B - A X_k^r$ and Gl-GMRES residual $B - A X_k$ satisfy
   $\|B - A X_k^r\|_F^2 \le \frac{1 + \varepsilon}{1 - \varepsilon} \|B - A X_k\|_F^2$.
3. **Theorem 3.1**: combining Theorem 2.1 and Proposition 3.3 with
   $\Gamma_\varepsilon = \frac{1 + \varepsilon}{1 - \varepsilon} > 0$,
   - Unnormalized and normalized (Eq. (3.12)) Vandermonde bounds using the true spectral norm
     $\|Z\|_2$:
     $\|B - A X_k^r\|_F^2 / \|\beta\|_F^2 \le
       \Gamma_\varepsilon \|Z\|_2^2 / (e_1^H (\overline{V}_{k+1}^H D_\gamma
       \overline{V}_{k+1})^{-1} e_1)$.
   - Min-max polynomial spectral convergence bounds (Eq. (3.13)):
     $\|B - A X_k^r\|_F / \|B - A X_0\|_F \le
       \sqrt{\Gamma_\varepsilon} \, \kappa_2(Z) \min_{p \in \mathcal{P}_k, p(0) = 1}
       \max_{\lambda \in \mathrm{Sp}(A_{\mathbb{C}})} |p(\lambda)|$.
4. **Intended-domain non-vacuity and sharpness witnesses**: concrete $2 \times 2$ non-symmetric
   diagonalizable matrix with $s = 2$ right-hand sides and non-identity sketch
   $\Theta = \mathrm{diag}(1, 1/2)$ ($\varepsilon = 3/4 \in (0, 1)$) jointly satisfying all
   non-breakdown, subspace-embedding, spectral, and residual-bound hypotheses at $k = 1$, paired
   with a rank-deficient $\Theta = \mathrm{diag}(1, 0)$ sharpness witness.

## Main declarations

- `Papers.arxiv_2602_14786.krylovColSubspace`,
  `Papers.arxiv_2602_14786.finrank_krylovColSubspace_le`,
  `Papers.arxiv_2602_14786.colVec_mem_krylovColSubspace`,
  `Papers.arxiv_2602_14786.residual_mem_globalKrylovSubspace_succ`.
- `Papers.arxiv_2602_14786.rglGMRES_residual_sq_le_glGMRES`,
  `Papers.arxiv_2602_14786.rglGMRES_residual_sq_le_glGMRES_of_matrixEmbedding`.
- `Papers.arxiv_2602_14786.rglGMRES_residual_bound_of_isUnit`,
  `Papers.arxiv_2602_14786.rglGMRES_residual_bound_of_injOn`,
  `Papers.arxiv_2602_14786.rglGMRES_residual_bound_real`,
  `Papers.arxiv_2602_14786.rglGMRES_normalized_residual_bound_of_isUnit`,
  `Papers.arxiv_2602_14786.rglGMRES_normalized_residual_bound_of_injOn`.
- `Papers.arxiv_2602_14786.rglGMRES_residual_poly_bound`,
  `Papers.arxiv_2602_14786.rglGMRES_residual_minmax_bound`,
  `Papers.arxiv_2602_14786.rglGMRES_residual_minmax_bound_spectrum`,
  `Papers.arxiv_2602_14786.rglGMRES_residual_minmax_bound_real`.
- `Papers.arxiv_2602_14786.exists_rglGMRES_joint_witness_fin_two`,
  `Papers.arxiv_2602_14786.exists_rglGMRES_rankDeficient_sharpness_fin_two`.

## Source correspondence

- `main.tex` (`arXiv:2602.14786v3`), Section 3.2:
  - Proposition 3.3: `rglGMRES_residual_sq_le_glGMRES`,
    `rglGMRES_residual_sq_le_glGMRES_of_matrixEmbedding`.
  - Theorem 3.1 (Eqs. (3.12), (3.13)): `rglGMRES_residual_bound_of_isUnit`,
    `rglGMRES_residual_bound_of_injOn`, `rglGMRES_residual_bound_real`,
    `rglGMRES_normalized_residual_bound_of_isUnit`,
    `rglGMRES_normalized_residual_bound_of_injOn`, `rglGMRES_residual_poly_bound`,
    `rglGMRES_residual_minmax_bound`, `rglGMRES_residual_minmax_bound_spectrum`,
    `rglGMRES_residual_minmax_bound_real`.
-/

public section

namespace Papers.arxiv_2602_14786

open Polynomial
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Column-wise Krylov subspaces and residual containment -/

section KrylovColumns

variable {n s : Type*} [Fintype n] [DecidableEq n] [Fintype s]

/-- Joint column Krylov subspace
$\mathcal{W}_k(A, R_0) = \bigsqcup_{j \in s} \mathcal{K}_k(A, (R_0)_{\bullet, j})
\le \mathbb{R}^n$ spanned by all columns of $R_0, A R_0, \dots, A^{k-1} R_0$. -/
@[nolint defsWithUnderscore]
noncomputable def krylovColSubspace (A : Matrix n n ℝ) (R₀ : Matrix n s ℝ) (k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ n) :=
  ⨆ j : s, Module.End.krylovSubspace A.toEuclideanLin (colVec R₀ j) k

omit [Fintype s] in
/-- Definitional unfolding of `krylovColSubspace`. -/
theorem krylovColSubspace_def (A : Matrix n n ℝ) (R₀ : Matrix n s ℝ) (k : ℕ) :
    krylovColSubspace A R₀ k =
      ⨆ j : s, Module.End.krylovSubspace A.toEuclideanLin (colVec R₀ j) k := by rfl

omit [Fintype s] in
private lemma colVec_pow_mul (A : Matrix n n ℝ) (R₀ : Matrix n s ℝ) (j : s) :
    ∀ m : ℕ, colVec (A ^ m * R₀) j = (A.toEuclideanLin ^ m) (colVec R₀ j)
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ', Matrix.mul_assoc, colVec_mul, colVec_pow_mul A R₀ j m, pow_succ']
      rfl

private lemma colVec_add {n s : Type*} (X Y : Matrix n s ℝ) (j : s) :
    colVec (X + Y) j = colVec X j + colVec Y j := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [colVec_ofLp]

private lemma colVec_smul {n s : Type*} (c : ℝ) (X : Matrix n s ℝ) (j : s) :
    colVec (c • X) j = c • colVec X j := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [colVec_ofLp]

private lemma colVec_zero {n s : Type*} (j : s) :
    colVec (0 : Matrix n s ℝ) j = 0 := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [colVec_ofLp]

omit [Fintype s] in
/-- Every matrix $M \in \mathcal{K}_k(A, R_0)$ has every column $M_{\bullet, j}$ in
`krylovColSubspace A R₀ k`. -/
theorem colVec_mem_krylovColSubspace {A : Matrix n n ℝ} {R₀ M : Matrix n s ℝ} {k : ℕ}
    (hM : M ∈ globalKrylovSubspace A R₀ k) (j : s) :
    colVec M j ∈ krylovColSubspace A R₀ k := by
  rw [globalKrylovSubspace_def, Module.End.krylovSubspace_def] at hM
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
  · rintro _ ⟨m, hm, rfl⟩
    dsimp only
    rw [Matrix.mulLeftLinearMap_pow, Matrix.mulLeftLinearMap_apply, colVec_pow_mul]
    exact Submodule.mem_iSup_of_mem j (Module.End.pow_apply_mem_krylovSubspace _ _ hm)
  · rw [colVec_zero]
    exact Submodule.zero_mem _
  · intro U V _ _ hU hV
    rw [colVec_add]
    exact Submodule.add_mem _ hU hV
  · intro c U _ hU
    rw [colVec_smul]
    exact Submodule.smul_mem _ c hU

omit [DecidableEq n] [Fintype s] in
/-- For any $X$ with $X - X_0 \in \mathcal{K}_k(A, B - A X_0)$, the residual $B - A X$ lies in
$\mathcal{K}_{k+1}(A, B - A X_0)$. -/
theorem residual_mem_globalKrylovSubspace_succ {A : Matrix n n ℝ} {B X₀ X : Matrix n s ℝ} {k : ℕ}
    (hX : X - X₀ ∈ globalKrylovSubspace A (B - A * X₀) k) :
    B - A * X ∈ globalKrylovSubspace A (B - A * X₀) (k + 1) := by
  have hdecomp : B - A * X = (B - A * X₀) - A * (X - X₀) := by
    rw [Matrix.mul_sub]
    abel
  have hself : B - A * X₀ ∈ globalKrylovSubspace A (B - A * X₀) (k + 1) := by
    rw [globalKrylovSubspace_def]
    exact Module.End.mem_krylovSubspace_self (Nat.succ_pos k)
  rw [hdecomp]
  exact Submodule.sub_mem _ hself (mul_mem_globalKrylovSubspace_succ hX)

/-- Dimension bound for the joint column Krylov subspace:
$\dim \mathcal{W}_k(A, R_0) \le \min(n, s k)$. -/
theorem finrank_krylovColSubspace_le (A : Matrix n n ℝ) (R₀ : Matrix n s ℝ) (k : ℕ) :
    Module.finrank ℝ (krylovColSubspace A R₀ k) ≤ min (Fintype.card n) (Fintype.card s * k) := by
  refine le_min ?_ ?_
  · exact (Submodule.finrank_le (krylovColSubspace A R₀ k)).trans_eq
      (finrank_euclideanSpace (𝕜 := ℝ) (ι := n))
  · have hle_each : ∀ j : s,
        Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin (colVec R₀ j) k) ≤ k := by
      intro j
      rw [Module.End.krylovSubspace_def]
      have hset : (fun m : ℕ ↦ (A.toEuclideanLin ^ m) (colVec R₀ j)) '' Set.Iio k =
          Set.range (fun i : Fin k ↦ (A.toEuclideanLin ^ (i : ℕ)) (colVec R₀ j)) := by
        ext x
        simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
        exact ⟨fun ⟨m, hm, hx⟩ ↦ ⟨⟨m, hm⟩, hx⟩, fun ⟨i, hx⟩ ↦ ⟨i, i.isLt, hx⟩⟩
      rw [hset]
      exact (finrank_range_le_card (R := ℝ)
        (fun i : Fin k ↦ (A.toEuclideanLin ^ (i : ℕ)) (colVec R₀ j))).trans_eq
        (Fintype.card_fin k)
    have hsup_le : ∀ (t : Finset s) (f : s → Submodule ℝ (EuclideanSpace ℝ n)),
        Module.finrank ℝ ↥(t.sup f) ≤ ∑ j ∈ t, Module.finrank ℝ ↥(f j) := by
      classical
      intro t f
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sup_insert, Finset.sum_insert ha]
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq (f a) (t.sup f)
        omega
    have hiSup : krylovColSubspace A R₀ k =
        (Finset.univ : Finset s).sup
          (fun j ↦ Module.End.krylovSubspace A.toEuclideanLin (colVec R₀ j) k) := by
      rw [krylovColSubspace]
      refine le_antisymm (iSup_le fun j ↦ ?_) (Finset.sup_le fun j _ ↦ ?_)
      · exact Finset.le_sup (f := fun j ↦
          Module.End.krylovSubspace A.toEuclideanLin (colVec R₀ j) k) (Finset.mem_univ j)
      · exact le_iSup
          (fun j ↦ Module.End.krylovSubspace A.toEuclideanLin (colVec R₀ j) k) j
    rw [hiSup]
    refine (hsup_le Finset.univ _).trans ?_
    calc ∑ j : s, Module.finrank ℝ ↥(Module.End.krylovSubspace A.toEuclideanLin (colVec R₀ j) k)
        ≤ ∑ _j : s, k := Finset.sum_le_sum fun j _ ↦ hle_each j
      _ = Fintype.card s * k := by simp [Finset.sum_const, smul_eq_mul]

end KrylovColumns

/-! ### Proposition 3.3: RGl-GMRES versus Gl-GMRES residual bound -/

section Prop33

variable {ℓ n s : Type*} [Fintype ℓ] [Fintype n] [DecidableEq n] [Fintype s]

/-- **Proposition 3.3 (RGl-GMRES vs Gl-GMRES residual bound)**: if
$\Theta \in \mathbb{R}^{\ell \times n}$ is an $\varepsilon$-subspace embedding for the
$(k+1)$-st column Krylov subspace `krylovColSubspace A (B - A * X₀) (k + 1)`, $X_k$ is a Gl-GMRES
solution, and $X_k^r$ is an RGl-GMRES solution at step $k$, then
$\|B - A X_k^r\|_F^2 \le \frac{1 + \varepsilon}{1 - \varepsilon} \|B - A X_k\|_F^2$. -/
theorem rglGMRES_residual_sq_le_glGMRES {Θ : Matrix ℓ n ℝ} {A : Matrix n n ℝ}
    {B X₀ Xk Xkr : Matrix n s ℝ} {k : ℕ} {ε : ℝ}
    (hΘ : Θ.IsSubspaceEmbedding (krylovColSubspace A (B - A * X₀) (k + 1)) ε)
    (hXk : IsGlGMRESSol A B X₀ k Xk)
    (hXkr : IsRGlGMRESSol A B X₀ Θ k Xkr) :
    ‖B - A * Xkr‖ ^ 2 ≤ ((1 + ε) / (1 - ε)) * ‖B - A * Xk‖ ^ 2 := by
  let R₀ := B - A * X₀
  let Rk := B - A * Xk
  let Rkr := B - A * Xkr
  have hRk_mem : Rk ∈ globalKrylovSubspace A R₀ (k + 1) :=
    residual_mem_globalKrylovSubspace_succ hXk.1
  have hRkr_mem : Rkr ∈ globalKrylovSubspace A R₀ (k + 1) :=
    residual_mem_globalKrylovSubspace_succ hXkr.1
  have hlo : (1 - ε) * ‖Rkr‖ ^ 2 ≤ ‖Θ * Rkr‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_colVec Rkr, frobenius_norm_sq_eq_sum_colVec (Θ * Rkr),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [colVec_mul]
    exact hΘ.le_norm_sq (colVec_mem_krylovColSubspace hRkr_mem j)
  have hhi : ‖Θ * Rk‖ ^ 2 ≤ (1 + ε) * ‖Rk‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_colVec Rk, frobenius_norm_sq_eq_sum_colVec (Θ * Rk),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [colVec_mul]
    exact hΘ.norm_sq_le (colVec_mem_krylovColSubspace hRk_mem j)
  have hopt_eq : (B - A * X₀) - A * (Xk - X₀) = Rk := by
    dsimp only [Rk]
    rw [Matrix.mul_sub]
    abel
  have hopt : ‖Θ * Rkr‖ ^ 2 ≤ ‖Θ * Rk‖ ^ 2 := by
    have hmin := hXkr.2 (Xk - X₀) hXk.1
    rw [hopt_eq] at hmin
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hmin
  have h1m : 0 < 1 - ε := hΘ.one_sub_pos
  have hchain : (1 - ε) * ‖Rkr‖ ^ 2 ≤ (1 + ε) * ‖Rk‖ ^ 2 :=
    hlo.trans (hopt.trans hhi)
  rw [div_mul_eq_mul_div, le_div_iff₀ h1m]
  linarith

/-- Matrix-subspace-embedding formulation of Proposition 3.3 (matching Definition 3.2 in
`main.tex`): if $\Theta$ is a matrix $\varepsilon$-subspace embedding for
$\mathcal{U} = \{V X : X \in \mathbb{R}^{d \times s}\}$ and $\mathrm{range}(V)$ contains
`krylovColSubspace A (B - A * X₀) (k + 1)`, then
$\|B - A X_k^r\|_F^2 \le \frac{1 + \varepsilon}{1 - \varepsilon} \|B - A X_k\|_F^2$. -/
theorem rglGMRES_residual_sq_le_glGMRES_of_matrixEmbedding [Nonempty s]
    {d : Type*} [Fintype d] [DecidableEq d]
    {Θ : Matrix ℓ n ℝ} {V : Matrix n d ℝ} {A : Matrix n n ℝ}
    {B X₀ Xk Xkr : Matrix n s ℝ} {k : ℕ} {ε : ℝ}
    (hΘ : IsMatrixSubspaceEmbedding (s := s) Θ V ε)
    (hV : krylovColSubspace A (B - A * X₀) (k + 1) ≤ LinearMap.range V.toEuclideanLin)
    (hXk : IsGlGMRESSol A B X₀ k Xk)
    (hXkr : IsRGlGMRESSol A B X₀ Θ k Xkr) :
    ‖B - A * Xkr‖ ^ 2 ≤ ((1 + ε) / (1 - ε)) * ‖B - A * Xk‖ ^ 2 :=
  rglGMRES_residual_sq_le_glGMRES ((isSubspaceEmbedding_range_of_matrix hΘ).mono hV) hXk hXkr

end Prop33

/-! ### Theorem 3.1: RGl-GMRES convergence bounds -/

private lemma exists_isGlGMRESSol_unconditional {n s : Type*} [Fintype n] [Fintype s]
    (A : Matrix n n ℝ) (B X₀ : Matrix n s ℝ) (k : ℕ) :
    ∃ Xk : Matrix n s ℝ, IsGlGMRESSol A B X₀ k Xk := by
  let R₀ : Matrix n s ℝ := B - A * X₀
  let Φ : Matrix n s ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (s × n) := Matrix.vecEuclideanEquiv ℝ n s
  let K : Submodule ℝ (Matrix n s ℝ) :=
    (globalKrylovSubspace A R₀ k).map (Matrix.mulLeftLinearMap ℝ s A)
  let U : Submodule ℝ (EuclideanSpace ℝ (s × n)) := K.map Φ.toLinearMap
  obtain ⟨Y, hYK, hΦY⟩ := Submodule.mem_map.mp (U.starProjection_apply_mem (Φ R₀))
  obtain ⟨Z₀, hZ₀, hAZ₀⟩ := Submodule.mem_map.mp hYK
  rw [Matrix.mulLeftLinearMap_apply] at hAZ₀
  refine ⟨X₀ + Z₀, (isGlGMRESSol_iff_frobeniusInner_eq_zero A B X₀ k (X₀ + Z₀)).mpr
    ⟨by rwa [add_sub_cancel_left], fun Z hZ ↦ ?_⟩⟩
  have hres : B - A * (X₀ + Z₀) = R₀ - A * Z₀ := by
    rw [Matrix.mul_add, ← sub_sub]
  have hAZ_U : Φ (A * Z) ∈ U :=
    Submodule.mem_map.mpr
      ⟨A * Z, Submodule.mem_map.mpr ⟨Z, hZ, Matrix.mulLeftLinearMap_apply A Z⟩, rfl⟩
  have hY_eq : Φ Y = U.starProjection (Φ R₀) := hΦY
  rw [hres, frobeniusInner_eq_inner, real_inner_comm, ← Matrix.inner_vecEuclideanEquiv]
  change ⟪Φ (R₀ - A * Z₀), Φ (A * Z)⟫_ℝ = 0
  rw [Φ.map_sub, hAZ₀, hY_eq]
  exact Submodule.starProjection_inner_eq_zero (K := U) (Φ R₀) (Φ (A * Z)) hAZ_U

section Theorem31

variable {ℓ n s : Type*} [Fintype ℓ] [Fintype n] [DecidableEq n] [Fintype s]

/-- **Theorem 3.1 (unnormalized Vandermonde bound under invertible
Gram matrix)**: combining Theorem 2.1 and Proposition 3.3 with
$\Gamma_\varepsilon = \frac{1 + \varepsilon}{1 - \varepsilon} > 0$,
$\|B - A X_k^r\|_F^2 \le \Gamma_\varepsilon \frac{\|Z\|_2^2}{e_1^H (V_{k+1}^H D V_{k+1})^{-1} e_1}$.
-/
theorem rglGMRES_residual_bound_of_isUnit {Θ : Matrix ℓ n ℝ} {A : Matrix n n ℝ}
    {B X₀ Xkr : Matrix n s ℝ} {k : ℕ} {ε : ℝ}
    {Z : Matrix n n ℂ} {lam : n → ℂ} {beta : Matrix n s ℂ}
    (hΘ : Θ.IsSubspaceEmbedding (krylovColSubspace A (B - A * X₀) (k + 1)) ε)
    (hXkr : IsRGlGMRESSol A B X₀ Θ k Xkr)
    (hZ : IsUnit Z)
    (hA : A.map (algebraMap ℝ ℂ) = Z * Matrix.diagonal lam * Z⁻¹)
    (hR₀ : (B - A * X₀).map (algebraMap ℝ ℂ) = Z * beta)
    (hVDV : IsUnit ((vandermondeMat lam k)ᴴ * weightDiag beta * vandermondeMat lam k)) :
    let Γ := (1 + ε) / (1 - ε)
    let e₀ : Fin (k + 1) → ℂ := Pi.single 0 1
    0 < Γ ∧
      0 < (star e₀ ⬝ᵥ
        (((vandermondeMat lam k)ᴴ * weightDiag beta * vandermondeMat lam k)⁻¹ *ᵥ e₀)).re ∧
      ‖B - A * Xkr‖ ^ 2 ≤ Γ * ((l2OperatorNorm Z) ^ 2 / (star e₀ ⬝ᵥ
        (((vandermondeMat lam k)ᴴ * weightDiag beta * vandermondeMat lam k)⁻¹ *ᵥ e₀)).re) := by
  dsimp only
  have hΓ : 0 < (1 + ε) / (1 - ε) :=
    div_pos (by linarith [hΘ.nonneg]) hΘ.one_sub_pos
  obtain ⟨Xk, hXk⟩ := exists_isGlGMRESSol_unconditional A B X₀ k
  obtain ⟨hden, hgl⟩ := glGMRES_residual_bound_of_isUnit hZ hA hR₀ hXk hVDV
  have hrgl := rglGMRES_residual_sq_le_glGMRES hΘ hXk hXkr
  refine ⟨hΓ, hden, hrgl.trans ?_⟩
  exact mul_le_mul_of_nonneg_left hgl hΓ.le

/-- **Theorem 3.1 under distinct active eigenvalues**: when there
exists $S \subseteq n$ with $k + 1 \le |S|$, $\lambda|_S$ injective, and
$\sum_{j=1}^s |\beta_{r,j}|^2 > 0$ for all $r \in S$, $V_{k+1}^H D V_{k+1}$ is positive definite
and the RGl-GMRES residual bound holds with $\Gamma_\varepsilon =
  \frac{1 + \varepsilon}{1 - \varepsilon} > 0$. -/
theorem rglGMRES_residual_bound_of_injOn {Θ : Matrix ℓ n ℝ} {A : Matrix n n ℝ}
    {B X₀ Xkr : Matrix n s ℝ} {k : ℕ} {ε : ℝ}
    {Z : Matrix n n ℂ} {lam : n → ℂ} {beta : Matrix n s ℂ}
    (hΘ : Θ.IsSubspaceEmbedding (krylovColSubspace A (B - A * X₀) (k + 1)) ε)
    (hXkr : IsRGlGMRESSol A B X₀ Θ k Xkr)
    (hZ : IsUnit Z)
    (hA : A.map (algebraMap ℝ ℂ) = Z * Matrix.diagonal lam * Z⁻¹)
    (hR₀ : (B - A * X₀).map (algebraMap ℝ ℂ) = Z * beta)
    (h : ∃ S : Finset n, k + 1 ≤ S.card ∧ Set.InjOn lam S ∧
      ∀ r ∈ S, 0 < ∑ j : s, ‖beta r j‖ ^ 2) :
    let Γ := (1 + ε) / (1 - ε)
    let e₀ : Fin (k + 1) → ℂ := Pi.single 0 1
    0 < Γ ∧
      (0 : ℝ) < (star e₀ ⬝ᵥ
        (((vandermondeMat lam k)ᴴ * weightDiag beta * vandermondeMat lam k)⁻¹ *ᵥ e₀)).re ∧
      ‖B - A * Xkr‖ ^ 2 ≤ Γ * ((l2OperatorNorm Z) ^ 2 / (star e₀ ⬝ᵥ
        (((vandermondeMat lam k)ᴴ * weightDiag beta * vandermondeMat lam k)⁻¹ *ᵥ e₀)).re) :=
  rglGMRES_residual_bound_of_isUnit hΘ hXkr hZ hA hR₀
    (posDef_vandermonde_weight_of_injOn h).isUnit

/-- Real-diagonalizable specialization of Theorem 3.1 for
$A = Z \mathrm{diag}(\lambda) Z^{-1}$ with real $Z, \lambda, \beta$. -/
theorem rglGMRES_residual_bound_real {Θ : Matrix ℓ n ℝ} {A : Matrix n n ℝ}
    {B X₀ Xkr : Matrix n s ℝ} {k : ℕ} {ε : ℝ}
    {Z : Matrix n n ℝ} {lam : n → ℝ} {beta : Matrix n s ℝ}
    (hΘ : Θ.IsSubspaceEmbedding (krylovColSubspace A (B - A * X₀) (k + 1)) ε)
    (hXkr : IsRGlGMRESSol A B X₀ Θ k Xkr)
    (hZ : IsUnit Z) (hA : A = Z * Matrix.diagonal lam * Z⁻¹) (hR₀ : B - A * X₀ = Z * beta)
    (h : ∃ S : Finset n, k + 1 ≤ S.card ∧ Set.InjOn lam S ∧
      ∀ r ∈ S, 0 < ∑ j : s, beta r j ^ 2) :
    let Γ := (1 + ε) / (1 - ε)
    let lamC : n → ℂ := fun r ↦ (lam r : ℂ)
    let betaC : Matrix n s ℂ := beta.map (algebraMap ℝ ℂ)
    let e₀ : Fin (k + 1) → ℂ := Pi.single 0 1
    0 < Γ ∧
      (0 : ℝ) < (star e₀ ⬝ᵥ
        (((vandermondeMat lamC k)ᴴ * weightDiag betaC * vandermondeMat lamC k)⁻¹ *ᵥ e₀)).re ∧
      ‖B - A * Xkr‖ ^ 2 ≤ Γ * ((l2OperatorNorm Z) ^ 2 / (star e₀ ⬝ᵥ
        (((vandermondeMat lamC k)ᴴ * weightDiag betaC * vandermondeMat lamC k)⁻¹ *ᵥ e₀)).re) := by
  dsimp only
  have hΓ : 0 < (1 + ε) / (1 - ε) :=
    div_pos (by linarith [hΘ.nonneg]) hΘ.one_sub_pos
  obtain ⟨Xk, hXk⟩ := exists_isGlGMRESSol_unconditional A B X₀ k
  obtain ⟨hden, hgl⟩ := glGMRES_residual_bound_real hZ hA hR₀ hXk h
  have hrgl := rglGMRES_residual_sq_le_glGMRES hΘ hXk hXkr
  refine ⟨hΓ, hden, hrgl.trans ?_⟩
  exact mul_le_mul_of_nonneg_left hgl hΓ.le

/-- **Theorem 3.1 (Eq. (3.12))**: normalized
Vandermonde residual bound for RGl-GMRES when $\beta \ne 0$ and
$\overline{V}_{k+1}^H D_\gamma \overline{V}_{k+1}$ is invertible:
$\|B - A X_k^r\|_F^2 / \|\beta\|_F^2 \le \Gamma_\varepsilon \|Z\|_2^2 /
(e_1^H (\overline{V}_{k+1}^H D_\gamma \overline{V}_{k+1})^{-1} e_1)$. -/
theorem rglGMRES_normalized_residual_bound_of_isUnit {Θ : Matrix ℓ n ℝ} {A : Matrix n n ℝ}
    {B X₀ Xkr : Matrix n s ℝ} {k : ℕ} {ε : ℝ}
    {Z : Matrix n n ℂ} {lam : n → ℂ} {beta : Matrix n s ℂ}
    (hΘ : Θ.IsSubspaceEmbedding (krylovColSubspace A (B - A * X₀) (k + 1)) ε)
    (hXkr : IsRGlGMRESSol A B X₀ Θ k Xkr)
    (hZ : IsUnit Z)
    (hA : A.map (algebraMap ℝ ℂ) = Z * Matrix.diagonal lam * Z⁻¹)
    (hR₀ : (B - A * X₀).map (algebraMap ℝ ℂ) = Z * beta)
    (hbeta : beta ≠ 0)
    (hVDV : IsUnit ((vandermondeMat lam k)ᴴ * normalizedWeightDiag beta * vandermondeMat lam k)) :
    let Γ := (1 + ε) / (1 - ε)
    let e₀ : Fin (k + 1) → ℂ := Pi.single 0 1
    0 < Γ ∧
      0 < (star e₀ ⬝ᵥ (((vandermondeMat lam k)ᴴ * normalizedWeightDiag beta *
        vandermondeMat lam k)⁻¹ *ᵥ e₀)).re ∧
      ‖B - A * Xkr‖ ^ 2 / ‖beta‖ ^ 2 ≤ Γ * ((l2OperatorNorm Z) ^ 2 / (star e₀ ⬝ᵥ
        (((vandermondeMat lam k)ᴴ * normalizedWeightDiag beta *
          vandermondeMat lam k)⁻¹ *ᵥ e₀)).re) := by
  dsimp only
  have hΓ : 0 < (1 + ε) / (1 - ε) :=
    div_pos (by linarith [hΘ.nonneg]) hΘ.one_sub_pos
  obtain ⟨Xk, hXk⟩ := exists_isGlGMRESSol_unconditional A B X₀ k
  obtain ⟨hden, hgl⟩ :=
    glGMRES_normalized_residual_bound_of_isUnit hZ hA hR₀ hXk hbeta hVDV
  have hrgl := rglGMRES_residual_sq_le_glGMRES hΘ hXk hXkr
  have hrgl_div : ‖B - A * Xkr‖ ^ 2 / ‖beta‖ ^ 2 ≤
      ((1 + ε) / (1 - ε)) * (‖B - A * Xk‖ ^ 2 / ‖beta‖ ^ 2) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hrgl (sq_nonneg _)
  refine ⟨hΓ, hden, hrgl_div.trans ?_⟩
  exact mul_le_mul_of_nonneg_left hgl hΓ.le

/-- **Theorem 3.1 (Eq. (3.12)) under distinct
active eigenvalues**: normalized Vandermonde residual bound for RGl-GMRES whenever there exists
$S \subseteq n$ with $k + 1 \le |S|$, $\lambda|_S$ injective, and $\sum_j |\beta_{r,j}|^2 > 0$
on $S$. -/
theorem rglGMRES_normalized_residual_bound_of_injOn {Θ : Matrix ℓ n ℝ} {A : Matrix n n ℝ}
    {B X₀ Xkr : Matrix n s ℝ} {k : ℕ} {ε : ℝ}
    {Z : Matrix n n ℂ} {lam : n → ℂ} {beta : Matrix n s ℂ}
    (hΘ : Θ.IsSubspaceEmbedding (krylovColSubspace A (B - A * X₀) (k + 1)) ε)
    (hXkr : IsRGlGMRESSol A B X₀ Θ k Xkr)
    (hZ : IsUnit Z)
    (hA : A.map (algebraMap ℝ ℂ) = Z * Matrix.diagonal lam * Z⁻¹)
    (hR₀ : (B - A * X₀).map (algebraMap ℝ ℂ) = Z * beta)
    (h : ∃ S : Finset n, k + 1 ≤ S.card ∧ Set.InjOn lam S ∧
      ∀ r ∈ S, 0 < ∑ j : s, ‖beta r j‖ ^ 2) :
    let Γ := (1 + ε) / (1 - ε)
    let e₀ : Fin (k + 1) → ℂ := Pi.single 0 1
    0 < Γ ∧
      0 < (star e₀ ⬝ᵥ (((vandermondeMat lam k)ᴴ * normalizedWeightDiag beta *
        vandermondeMat lam k)⁻¹ *ᵥ e₀)).re ∧
      ‖B - A * Xkr‖ ^ 2 / ‖beta‖ ^ 2 ≤ Γ * ((l2OperatorNorm Z) ^ 2 / (star e₀ ⬝ᵥ
        (((vandermondeMat lam k)ᴴ * normalizedWeightDiag beta *
          vandermondeMat lam k)⁻¹ *ᵥ e₀)).re) := by
  dsimp only
  have hΓ : 0 < (1 + ε) / (1 - ε) :=
    div_pos (by linarith [hΘ.nonneg]) hΘ.one_sub_pos
  obtain ⟨Xk, hXk⟩ := exists_isGlGMRESSol_unconditional A B X₀ k
  obtain ⟨hden, hgl⟩ := glGMRES_normalized_residual_bound_of_injOn hZ hA hR₀ hXk h
  have hrgl := rglGMRES_residual_sq_le_glGMRES hΘ hXk hXkr
  have hrgl_div : ‖B - A * Xkr‖ ^ 2 / ‖beta‖ ^ 2 ≤
      ((1 + ε) / (1 - ε)) * (‖B - A * Xk‖ ^ 2 / ‖beta‖ ^ 2) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hrgl (sq_nonneg _)
  refine ⟨hΓ, hden, hrgl_div.trans ?_⟩
  exact mul_le_mul_of_nonneg_left hgl hΓ.le

private lemma rglGMRES_residual_le_sqrt_mul_glGMRES {Θ : Matrix ℓ n ℝ} {A : Matrix n n ℝ}
    {B X₀ Xk Xkr : Matrix n s ℝ} {k : ℕ} {ε : ℝ}
    (hΘ : Θ.IsSubspaceEmbedding (krylovColSubspace A (B - A * X₀) (k + 1)) ε)
    (hXk : IsGlGMRESSol A B X₀ k Xk)
    (hXkr : IsRGlGMRESSol A B X₀ Θ k Xkr) :
    ‖B - A * Xkr‖ ≤ Real.sqrt ((1 + ε) / (1 - ε)) * ‖B - A * Xk‖ := by
  have hΓ_nonneg : 0 ≤ (1 + ε) / (1 - ε) :=
    div_nonneg (by linarith [hΘ.nonneg]) hΘ.one_sub_pos.le
  have hsq := rglGMRES_residual_sq_le_glGMRES hΘ hXk hXkr
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt hΓ_nonneg]
  exact hsq

/-- **Theorem 3.1 (polynomial residual bound)**: for any residual
polynomial $p \in \mathcal{P}_k$ with $p(0) = 1$,
$\|B - A X_k^r\|_F \le \sqrt{\Gamma_\varepsilon} \, \kappa_2(Z)
\left(\max_r |p(\lambda_r)|\right) \|B - A X_0\|_F$. -/
theorem rglGMRES_residual_poly_bound [Nonempty n]
    {Θ : Matrix ℓ n ℝ} {A : Matrix n n ℝ}
    {B X₀ Xkr : Matrix n s ℝ} {k : ℕ} {ε : ℝ}
    {Z : Matrix n n ℂ} {lam : n → ℂ}
    (hΘ : Θ.IsSubspaceEmbedding (krylovColSubspace A (B - A * X₀) (k + 1)) ε)
    (hXkr : IsRGlGMRESSol A B X₀ Θ k Xkr)
    (hZ : IsUnit Z)
    (hA : A.map (algebraMap ℝ ℂ) = Z * Matrix.diagonal lam * Z⁻¹)
    {p : ℂ[X]} (hp : p ∈ Polynomial.residualPolySet ℂ k) :
    ‖B - A * Xkr‖ ≤ Real.sqrt ((1 + ε) / (1 - ε)) * Z.l2CondNumber *
      (Finset.univ.sup' Finset.univ_nonempty fun r ↦ ‖p.eval (lam r)‖) *
      ‖B - A * X₀‖ := by
  obtain ⟨Xk, hXk⟩ := exists_isGlGMRESSol_unconditional A B X₀ k
  have hrgl := rglGMRES_residual_le_sqrt_mul_glGMRES hΘ hXk hXkr
  have hgl := glGMRES_residual_poly_bound hZ hA hXk hp
  calc
    ‖B - A * Xkr‖ ≤ Real.sqrt ((1 + ε) / (1 - ε)) * ‖B - A * Xk‖ := hrgl
    _ ≤ Real.sqrt ((1 + ε) / (1 - ε)) *
          (Z.l2CondNumber *
            (Finset.univ.sup' Finset.univ_nonempty fun r ↦ ‖p.eval (lam r)‖) *
            ‖B - A * X₀‖) :=
      mul_le_mul_of_nonneg_left hgl (Real.sqrt_nonneg _)
    _ = Real.sqrt ((1 + ε) / (1 - ε)) * Z.l2CondNumber *
          (Finset.univ.sup' Finset.univ_nonempty fun r ↦ ‖p.eval (lam r)‖) *
          ‖B - A * X₀‖ := by ring

private lemma rglGMRES_rel_residual_le_of_glGMRES {Θ : Matrix ℓ n ℝ} {A : Matrix n n ℝ}
    {B X₀ Xk Xkr : Matrix n s ℝ} {k : ℕ} {ε c m : ℝ}
    (hΘ : Θ.IsSubspaceEmbedding (krylovColSubspace A (B - A * X₀) (k + 1)) ε)
    (hXk : IsGlGMRESSol A B X₀ k Xk)
    (hXkr : IsRGlGMRESSol A B X₀ Θ k Xkr)
    (hgl : ‖B - A * Xk‖ / ‖B - A * X₀‖ ≤ c * m) :
    ‖B - A * Xkr‖ / ‖B - A * X₀‖ ≤ Real.sqrt ((1 + ε) / (1 - ε)) * c * m := by
  have hrgl := rglGMRES_residual_le_sqrt_mul_glGMRES hΘ hXk hXkr
  have hrgl_div : ‖B - A * Xkr‖ / ‖B - A * X₀‖ ≤
      Real.sqrt ((1 + ε) / (1 - ε)) * (‖B - A * Xk‖ / ‖B - A * X₀‖) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hrgl (norm_nonneg _)
  calc
    ‖B - A * Xkr‖ / ‖B - A * X₀‖
        ≤ Real.sqrt ((1 + ε) / (1 - ε)) * (‖B - A * Xk‖ / ‖B - A * X₀‖) := hrgl_div
    _ ≤ Real.sqrt ((1 + ε) / (1 - ε)) * (c * m) :=
      mul_le_mul_of_nonneg_left hgl (Real.sqrt_nonneg _)
    _ = Real.sqrt ((1 + ε) / (1 - ε)) * c * m := by ring

/-- **Theorem 3.1 (Eq. (3.13))**: min-max
polynomial convergence bound for RGl-GMRES:
$\|B - A X_k^r\|_F / \|B - A X_0\|_F \le \sqrt{\Gamma_\varepsilon} \, \kappa_2(Z)
\min_{p \in \mathcal{P}_k, p(0) = 1} \max_r |p(\lambda_r)|$. -/
theorem rglGMRES_residual_minmax_bound [Nonempty n]
    {Θ : Matrix ℓ n ℝ} {A : Matrix n n ℝ}
    {B X₀ Xkr : Matrix n s ℝ} {k : ℕ} {ε : ℝ}
    {Z : Matrix n n ℂ} {lam : n → ℂ}
    (hΘ : Θ.IsSubspaceEmbedding (krylovColSubspace A (B - A * X₀) (k + 1)) ε)
    (hXkr : IsRGlGMRESSol A B X₀ Θ k Xkr)
    (hZ : IsUnit Z)
    (hA : A.map (algebraMap ℝ ℂ) = Z * Matrix.diagonal lam * Z⁻¹) :
    ‖B - A * Xkr‖ / ‖B - A * X₀‖ ≤ Real.sqrt ((1 + ε) / (1 - ε)) * Z.l2CondNumber *
      sInf ((fun p : ℂ[X] ↦
        Finset.univ.sup' Finset.univ_nonempty fun r ↦ ‖p.eval (lam r)‖) ''
          Polynomial.residualPolySet ℂ k) := by
  obtain ⟨Xk, hXk⟩ := exists_isGlGMRESSol_unconditional A B X₀ k
  exact rglGMRES_rel_residual_le_of_glGMRES hΘ hXk hXkr (glGMRES_residual_minmax_bound hZ hA hXk)

/-- **Theorem 3.1 (Eq. (3.13))**:
spectrum-formulated min-max convergence bound for RGl-GMRES:
$\|B - A X_k^r\|_F / \|B - A X_0\|_F \le \sqrt{\Gamma_\varepsilon} \, \kappa_2(Z)
\min_{p \in \mathcal{P}_k, p(0) = 1} \max_{\mu \in \mathrm{Sp}(A_{\mathbb{C}})} |p(\mu)|$. -/
theorem rglGMRES_residual_minmax_bound_spectrum [Nonempty n]
    {Θ : Matrix ℓ n ℝ} {A : Matrix n n ℝ}
    {B X₀ Xkr : Matrix n s ℝ} {k : ℕ} {ε : ℝ}
    {Z : Matrix n n ℂ} {lam : n → ℂ}
    (hΘ : Θ.IsSubspaceEmbedding (krylovColSubspace A (B - A * X₀) (k + 1)) ε)
    (hXkr : IsRGlGMRESSol A B X₀ Θ k Xkr)
    (hZ : IsUnit Z)
    (hA : A.map (algebraMap ℝ ℂ) = Z * Matrix.diagonal lam * Z⁻¹) :
    ‖B - A * Xkr‖ / ‖B - A * X₀‖ ≤ Real.sqrt ((1 + ε) / (1 - ε)) * Z.l2CondNumber *
      sInf ((fun p : ℂ[X] ↦
        sSup ((fun μ ↦ ‖p.eval μ‖) '' spectrum ℂ (A.map (algebraMap ℝ ℂ)))) ''
          Polynomial.residualPolySet ℂ k) := by
  obtain ⟨Xk, hXk⟩ := exists_isGlGMRESSol_unconditional A B X₀ k
  exact rglGMRES_rel_residual_le_of_glGMRES hΘ hXk hXkr
    (glGMRES_residual_minmax_bound_spectrum hZ hA hXk)

/-- Real-diagonalizable specialization of the min-max convergence bound
(Theorem 3.1, Eq. (3.13)) for
$A = Z \mathrm{diag}(\lambda) Z^{-1}$ with real $Z$ and $\lambda$. -/
theorem rglGMRES_residual_minmax_bound_real [Nonempty n]
    {Θ : Matrix ℓ n ℝ} {A : Matrix n n ℝ}
    {B X₀ Xkr : Matrix n s ℝ} {k : ℕ} {ε : ℝ}
    {Z : Matrix n n ℝ} {lam : n → ℝ}
    (hΘ : Θ.IsSubspaceEmbedding (krylovColSubspace A (B - A * X₀) (k + 1)) ε)
    (hXkr : IsRGlGMRESSol A B X₀ Θ k Xkr)
    (hZ : IsUnit Z) (hA : A = Z * Matrix.diagonal lam * Z⁻¹) :
    ‖B - A * Xkr‖ / ‖B - A * X₀‖ ≤ Real.sqrt ((1 + ε) / (1 - ε)) * Z.l2CondNumber *
      sInf ((fun p : ℂ[X] ↦
        Finset.univ.sup' Finset.univ_nonempty fun r ↦ ‖p.eval (lam r : ℂ)‖) ''
          Polynomial.residualPolySet ℂ k) := by
  obtain ⟨Xk, hXk⟩ := exists_isGlGMRESSol_unconditional A B X₀ k
  exact rglGMRES_rel_residual_le_of_glGMRES hΘ hXk hXkr
    (glGMRES_residual_minmax_bound_real hZ hA hXk)

end Theorem31

/-! ### Concrete $2 \times 2$ non-symmetric multi-RHS non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def witnessA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 1 then 3 else 0

private noncomputable def witnessZ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then 1 else if j = 1 then 1 else 0

private noncomputable def witnessZInv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then -1
    else if i = 1 ∧ j = 1 then 1 else 0

private def witnessLam : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 3

private noncomputable def witnessTheta : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, (2⁻¹ : ℝ)]

private lemma witnessZ_mul_inv : witnessZ * witnessZInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessZ, witnessZInv, Matrix.mul_apply]

private lemma witnessZInv_mul : witnessZInv * witnessZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessZ, witnessZInv, Matrix.mul_apply]

private lemma witnessA_diag :
    witnessA = witnessZ * Matrix.diagonal witnessLam * witnessZ⁻¹ := by
  have hinv : witnessZ⁻¹ = witnessZInv := Matrix.inv_eq_left_inv witnessZInv_mul
  rw [hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessA, witnessZ, witnessZInv, witnessLam, Matrix.mul_apply, Matrix.diagonal];
    norm_num

private lemma frobenius_smul_entry {n s : Type*} [Fintype n] [Fintype s]
    (c : ℝ) (X : Matrix n s ℝ) (i : n) (j : s) :
    (@HSMul.hSMul ℝ (Matrix n s ℝ) (Matrix n s ℝ)
      (@instHSMul ℝ (Matrix n s ℝ) Matrix.frobeniusInnerProductSpace.toModule.toSMul) c X) i j =
      c * X i j := by
  have h : @HSMul.hSMul ℝ (Matrix n s ℝ) (Matrix n s ℝ)
      (@instHSMul ℝ (Matrix n s ℝ) Matrix.frobeniusInnerProductSpace.toModule.toSMul) c X =
      c • X := by
    apply ext_inner_right ℝ; intro Y
    rw [inner_smul_left, RCLike.conj_to_real, ← frobeniusInner_eq_inner, ← frobeniusInner_eq_inner,
      frobeniusInner_smul_left]
  rw [h, Matrix.smul_apply, smul_eq_mul]

private lemma witness_glSubdiag_zero_ne :
    glArnoldiSubdiag witnessA (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ≠ 0 := by
  intro h0
  rw [glArnoldiSubdiag_def] at h0
  have hres0 : glArnoldiRes witnessA (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 = 0 :=
    norm_eq_zero.mp h0
  have hnorm1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = Real.sqrt 2 := by
    rw [← frobeniusNorm_eq_norm, frobeniusNorm_def, frobeniusInner_eq_sum, Fin.sum_univ_two,
      Fin.sum_univ_two]
    norm_num
  have hV0 : glArnoldiVec witnessA (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 =
      (Real.sqrt 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [glArnoldiVec_zero, hnorm1]
  have hAV0 : witnessA * glArnoldiVec witnessA (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 =
      (Real.sqrt 2)⁻¹ • witnessA := by
    rw [hV0, Matrix.mul_smul, Matrix.mul_one]
  have h1A : frobeniusInner (1 : Matrix (Fin 2) (Fin 2) ℝ) witnessA = 5 := by
    rw [frobeniusInner_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [witnessA]
    norm_num
  have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hcoeff : mgsCoeff ℝ
      (fun t : Fin 1 ↦ glArnoldiVec witnessA (1 : Matrix (Fin 2) (Fin 2) ℝ) t)
      (witnessA * glArnoldiVec witnessA (1 : Matrix (Fin 2) (Fin 2) ℝ) 0) 0 = 5 / 2 := by
    rw [mgsCoeff_def, Fin.castSucc_zero, mgsRes_zero,
      ← frobeniusInner_eq_inner, Fin.val_zero, hAV0, hV0, frobeniusInner_smul_left,
      frobeniusInner_smul_right, h1A, ← mul_assoc, hsq2]
    norm_num
  rw [glArnoldiRes_def] at hres0
  have h01 := congr_fun (congr_fun hres0 0) 1
  rw [mgsFinalRes_eq_sub_sum, Fin.sum_univ_one, hcoeff, Fin.val_zero, hAV0,
    hV0] at h01
  simp_rw [Matrix.sub_apply, frobenius_smul_entry] at h01
  simp [witnessA] at h01

private lemma witness_rglSubdiag_zero_ne :
    rglArnoldiSubdiag witnessA witnessTheta (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ≠ 0 := by
  intro h0
  rw [rglArnoldiSubdiag_def] at h0
  have hres0 : rglArnoldiSketchRes witnessA witnessTheta (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 = 0 :=
    norm_eq_zero.mp h0
  have hS0_norm : ‖witnessTheta * (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = Real.sqrt (5 / 4) := by
    rw [Matrix.mul_one, ← frobeniusNorm_eq_norm, frobeniusNorm_def, frobeniusInner_eq_sum,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [witnessTheta, Matrix.diagonal_apply]
    norm_num
  have hS0 : rglSketchVec witnessA witnessTheta (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 =
      (Real.sqrt (5 / 4))⁻¹ • witnessTheta := by
    rw [rglSketchVec_zero, hS0_norm, Matrix.mul_one]
  have hΘAQ0 : witnessTheta * (witnessA * rglArnoldiVec witnessA witnessTheta
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0) =
      (Real.sqrt (5 / 4))⁻¹ • (witnessTheta * witnessA) := by
    rw [rglArnoldiVec_zero, hS0_norm, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
  have hΘΘA : frobeniusInner witnessTheta (witnessTheta * witnessA) = 11 / 4 := by
    rw [frobeniusInner_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [witnessTheta, witnessA, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hsq54 : (Real.sqrt (5 / 4))⁻¹ * (Real.sqrt (5 / 4))⁻¹ = 4 / 5 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hcoeff : mgsCoeff ℝ
      (fun t : Fin 1 ↦ rglSketchVec witnessA witnessTheta (1 : Matrix (Fin 2) (Fin 2) ℝ) t)
      (witnessTheta * (witnessA * rglArnoldiVec witnessA witnessTheta
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 0)) 0 = 11 / 5 := by
    rw [mgsCoeff_def, Fin.castSucc_zero, mgsRes_zero,
      ← frobeniusInner_eq_inner, Fin.val_zero, hΘAQ0, hS0, frobeniusInner_smul_left,
      frobeniusInner_smul_right, hΘΘA, ← mul_assoc, hsq54]
    norm_num
  rw [rglArnoldiSketchRes_def] at hres0
  have h01 := congr_fun (congr_fun hres0 0) 1
  rw [mgsFinalRes_eq_sub_sum, Fin.sum_univ_one, hcoeff, Fin.val_zero, hΘAQ0,
    hS0] at h01
  simp_rw [Matrix.sub_apply, frobenius_smul_entry] at h01
  simp [witnessTheta, witnessA, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- **Intended-domain joint non-vacuity witness**: on the non-symmetric real-diagonalizable
$2 \times 2$ matrix $A = \begin{pmatrix} 2 & 1 \\ 0 & 3 \end{pmatrix}$ with $s = 2$ right-hand
sides ($B = I_2$, $X_0 = 0$) and non-identity sketch $\Theta = \mathrm{diag}(1, 1/2)$ with
distortion $\varepsilon = 3/4 \in (0, 1)$, all hypotheses of Gl-Arnoldi non-breakdown, RGl-Arnoldi
non-breakdown, subspace embedding, Proposition 3.3, and Theorem 3.1 hold simultaneously at $k =
1$. -/
theorem exists_rglGMRES_joint_witness_fin_two :
    ∃ (A B X₀ : Matrix (Fin 2) (Fin 2) ℝ) (Θ : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ)
      (Z : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ) (beta : Matrix (Fin 2) (Fin 2) ℝ),
      Aᵀ ≠ A ∧
      Θ ≠ 1 ∧
      0 < ε ∧ ε < 1 ∧
      IsGlArnoldiNonBreakdown A (B - A * X₀) 1 ∧
      IsRGlArnoldiNonBreakdown A Θ (B - A * X₀) 1 ∧
      Θ.IsSubspaceEmbedding (krylovColSubspace A (B - A * X₀) 2) ε ∧
      IsUnit Z ∧
      A = Z * Matrix.diagonal lam * Z⁻¹ ∧
      B - A * X₀ = Z * beta ∧
      (∃ S : Finset (Fin 2), 2 ≤ S.card ∧ Set.InjOn lam S ∧
        ∀ r ∈ S, 0 < ∑ j : Fin 2, beta r j ^ 2) := by
  refine ⟨witnessA, 1, 0, witnessTheta, 3 / 4, witnessZ, witnessLam, witnessZInv, ?_, ?_,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_, witnessA_diag, ?_, ?_⟩
  · intro hsym
    have h01 := congr_fun (congr_fun hsym 0) 1
    simp [witnessA] at h01
  · intro h1
    have h11 := congr_fun (congr_fun h1 1) 1
    simp [witnessTheta] at h11
  · simp only [Matrix.mul_zero, sub_zero]
    refine ⟨one_ne_zero, fun i ↦ ?_⟩
    fin_cases i
    exact witness_glSubdiag_zero_ne
  · simp only [Matrix.mul_zero, sub_zero]
    refine ⟨?_, fun i ↦ ?_⟩
    · intro h0
      have h00 := congr_fun (congr_fun h0 0) 0
      simp [witnessTheta] at h00
    · fin_cases i
      exact witness_rglSubdiag_zero_ne
  · exact (Matrix.isSubspaceEmbedding_fin_two_diagonal (𝕜 := ℝ)).2.mono le_top
  · exact ⟨⟨witnessZ, witnessZInv, witnessZ_mul_inv, witnessZInv_mul⟩, rfl⟩
  · simp only [Matrix.mul_zero, sub_zero]
    exact witnessZ_mul_inv.symm
  · refine ⟨Finset.univ, by simp, fun a _ b _ hab ↦ ?_, fun r _ ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;> simp [witnessLam] at hab ⊢
    · fin_cases r <;> simp [witnessZInv, Fin.sum_univ_two]

/-- **Sharpness witness**: for the nonzero rank-deficient sketch
$\Theta_{\mathrm{bad}} = \mathrm{diag}(1, 0)$, the residual $R = \mathrm{diag}(0, 1) \ne 0$
satisfies $\|\Theta_{\mathrm{bad}} R\|_F = 0$ while $\|R\|_F = 1 > 0$, showing that the lower
distortion inequality $(1 - \varepsilon)\|R\|_F^2 \le \|\Theta R\|_F^2$ in Proposition 3.3 and
Theorem 3.1 fails for every $\varepsilon < 1$.
-/
theorem exists_rglGMRES_rankDeficient_sharpness_fin_two :
    ∃ (Θ : Matrix (Fin 2) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ),
      Θ ≠ 0 ∧ R ≠ 0 ∧ ‖Θ * R‖ = 0 ∧ 0 < ‖R‖ ∧
      ∀ ε : ℝ, ε < 1 → ¬ ((1 - ε) * ‖R‖ ^ 2 ≤ ‖Θ * R‖ ^ 2) := by
  let Θ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
  have hΘ0 : Θ ≠ 0 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    simp [Θ] at h00
  have hR0 : R ≠ 0 := fun h ↦ by
    have h11 := congr_fun (congr_fun h 1) 1
    simp [R] at h11
  have hΘR : Θ * R = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Θ, R, Matrix.mul_apply]
  have hRnorm : ‖R‖ = 1 := by
    rw [← frobeniusNorm_eq_norm, frobeniusNorm_def, frobeniusInner_eq_sum, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp [R]
  refine ⟨Θ, R, hΘ0, hR0, by rw [hΘR, norm_zero], by rw [hRnorm]; norm_num, ?_⟩
  intro ε hε hle
  rw [hΘR, norm_zero, hRnorm] at hle
  nlinarith

end Witnesses

end Papers.arxiv_2602_14786
