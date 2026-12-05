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

public import Papers.arxiv_2602_14786.GlGMRESConvergence

/-!
# Min-Max Polynomial Convergence Bound for Global GMRES (Theorem 2.1)

Formalization of the Krylov–Vandermonde quadratic form bound (`main.tex:L1054`), spectrum
characterization, exact attainment of the discrete min-max residual polynomial problem, and the
second headline convergence bound (`\eqref{eq:gl_minmax_bound}`, Theorem 2.1) of
`arXiv:2602.14786v3` (`main.tex`).

## Main results

- `Papers.arxiv_2602_14786.inv_vandermonde_quad_le_max_eval_sq`
- `Papers.arxiv_2602_14786.spectrum_map_of_conj_diagonal`
- `Papers.arxiv_2602_14786.glGMRES_residual_poly_bound`
- `Papers.arxiv_2602_14786.exists_min_residualPoly_max_eval`
- `Papers.arxiv_2602_14786.glGMRES_residual_minmax_bound`
- `Papers.arxiv_2602_14786.glGMRES_residual_minmax_bound_spectrum`
- `Papers.arxiv_2602_14786.glGMRES_residual_minmax_bound_real`
-/

public section

namespace Papers.arxiv_2602_14786

open Polynomial
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

section BellalijMinMax

/-- Krylov–Vandermonde quadratic form inequality (`main.tex:L1054`): for any probability weights
$\gamma_r \ge 0$ with $\sum_r \gamma_r = 1$ such that
$\overline{V}_{k+1}^H D_\gamma \overline{V}_{k+1}$ is invertible, and any residual polynomial
$p \in \mathcal{P}_k$ with $p(0) = 1$,
$1 / (e_1^H (\overline{V}_{k+1}^H D_\gamma \overline{V}_{k+1})^{-1} e_1) \le
(\max_r |p(\lambda_r)|)^2$. -/
theorem inv_vandermonde_quad_le_max_eval_sq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {lam : n → ℂ} {γ : n → ℝ} {k : ℕ}
    (hγ_nonneg : ∀ r : n, 0 ≤ γ r)
    (hγ_sum : ∑ r : n, γ r = 1)
    (hM : IsUnit ((vandermondeMat lam k)ᴴ * Matrix.diagonal (fun r ↦ (γ r : ℂ)) *
      vandermondeMat lam k))
    {p : ℂ[X]} (hp : p ∈ Polynomial.residualPolySet ℂ k) :
    1 / RCLike.re (star (Pi.single 0 1) ⬝ᵥ
      (((vandermondeMat lam k)ᴴ * Matrix.diagonal (fun r ↦ (γ r : ℂ)) *
        vandermondeMat lam k)⁻¹ *ᵥ Pi.single 0 1)) ≤
      (Finset.univ.sup' Finset.univ_nonempty fun r ↦ ‖p.eval (lam r)‖) ^ 2 := by
  set D : Matrix n n ℂ := Matrix.diagonal (fun r ↦ (γ r : ℂ))
  set V := vandermondeMat lam k
  set M := Vᴴ * D * V
  set e₀ : Fin (k + 1) → ℂ := Pi.single 0 1
  have hD : D.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    exact fun r ↦ Complex.nonneg_iff.mpr ⟨hγ_nonneg r, rfl⟩
  have hM_psd : M.PosSemidef := hD.conjTranspose_mul_mul_same V
  have hM_pd : M.PosDef := hM_psd.posDef_iff_isUnit.mpr hM
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by have h := congr_fun h0 0; simp [e₀] at h
  have hquad_pos : 0 < star e₀ ⬝ᵥ (M⁻¹ *ᵥ e₀) :=
    (Matrix.posDef_inv_iff.mpr hM_pd).dotProduct_mulVec_pos he₀_ne
  obtain ⟨hα_pos, hα_im⟩ := Complex.pos_iff.mp hquad_pos
  set α : ℝ := RCLike.re (star e₀ ⬝ᵥ (M⁻¹ *ᵥ e₀))
  have hquad_eq : star e₀ ⬝ᵥ (M⁻¹ *ᵥ e₀) = (α : ℂ) := Complex.ext rfl hα_im.symm
  set u : Fin (k + 1) → ℂ := M⁻¹ *ᵥ e₀
  set c : Fin (k + 1) → ℂ := fun j ↦ p.coeff j
  have hc0 : c 0 = 1 := by
    simp only [c, Fin.val_zero, Polynomial.coeff_zero_eq_eval_zero,
      (Polynomial.mem_residualPolySet_iff.mp hp).2]
  have he₀c : star e₀ ⬝ᵥ c = 1 := by
    simp only [e₀, dotProduct]
    rw [Finset.sum_eq_single 0]
    · simp [hc0]
    · intro b _ hb0; simp [hb0]
    · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
  have hce₀ : star c ⬝ᵥ e₀ = 1 := by
    have hstar : star (star e₀ ⬝ᵥ c) = star c ⬝ᵥ e₀ := by simp [dotProduct, mul_comm]
    rw [← hstar, he₀c, star_one]
  have hMu : M *ᵥ u = e₀ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (M.isUnit_iff_isUnit_det.mp hM),
      Matrix.one_mulVec]
  have hue₀ : star u ⬝ᵥ e₀ = (α : ℂ) := by
    have hconj := congr_arg star hquad_eq
    have hstar : star (star e₀ ⬝ᵥ u) = star u ⬝ᵥ e₀ := by simp [dotProduct, mul_comm]
    rw [hstar] at hconj; simpa using hconj
  have huMc : star u ⬝ᵥ (M *ᵥ c) = 1 := by
    have hsym : star u ⬝ᵥ (M *ᵥ c) = star (M *ᵥ u) ⬝ᵥ c := by
      conv_rhs => rw [Matrix.star_mulVec, hM_pd.isHermitian.eq, ← Matrix.dotProduct_mulVec]
    rw [hsym, hMu, he₀c]
  set z : Fin (k + 1) → ℂ := c - (α : ℂ)⁻¹ • u
  have hz_nonneg : 0 ≤ (star z ⬝ᵥ (M *ᵥ z)).re :=
    (Complex.nonneg_iff.mp (hM_psd.dotProduct_mulVec_nonneg z)).1
  have hz_expand : star z ⬝ᵥ (M *ᵥ z) = star c ⬝ᵥ (M *ᵥ c) - ((α⁻¹ : ℝ) : ℂ) := by
    have hMz : M *ᵥ z = M *ᵥ c - (α : ℂ)⁻¹ • e₀ := by
      simp only [z, Matrix.mulVec_sub, Matrix.mulVec_smul, hMu]
    have hstar_z : star z = star c - (α : ℂ)⁻¹ • star u := by
      ext j
      simp only [z, Pi.star_apply, Pi.sub_apply, Pi.smul_apply, star_sub, star_smul,
        RCLike.star_def, map_inv₀, Complex.conj_ofReal]
    rw [hMz, hstar_z, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, hce₀, huMc, hue₀]
    have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
    push_cast
    field_simp [hα_ne]
    ring
  rw [hz_expand, Complex.sub_re, Complex.ofReal_re] at hz_nonneg
  have hinv_le : 1 / α ≤ (star c ⬝ᵥ (M *ᵥ c)).re := by
    rw [one_div]; linarith
  have hVc : ∀ r : n, (V *ᵥ c) r = p.eval (lam r) := fun r ↦ by
    have hp_sum := eq_sum_fin_of_mem_residualPolySet hp
    conv_rhs => rw [hp_sum]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, Polynomial.eval_pow,
      Polynomial.eval_X, smul_eq_mul, V, Matrix.mulVec, dotProduct, vandermondeMat_apply, c]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hcMc : (star c ⬝ᵥ (M *ᵥ c)).re = ∑ r : n, γ r * ‖p.eval (lam r)‖ ^ 2 := by
    have h1 : star c ⬝ᵥ (M *ᵥ c) = star (V *ᵥ c) ⬝ᵥ (D *ᵥ (V *ᵥ c)) := by
      simp only [M]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.star_mulVec]
    have h2 : star (V *ᵥ c) ⬝ᵥ (D *ᵥ (V *ᵥ c)) =
        ((∑ r : n, γ r * ‖(V *ᵥ c) r‖ ^ 2 : ℝ) : ℂ) := by
      rw [dotProduct, Complex.ofReal_sum]
      simp only [D, Matrix.mulVec_diagonal, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hnorm : star ((V *ᵥ c) r) * (V *ᵥ c) r = ((‖(V *ᵥ c) r‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
      calc
        star ((V *ᵥ c) r) * ((γ r : ℂ) * (V *ᵥ c) r)
            = (γ r : ℂ) * (star ((V *ᵥ c) r) * (V *ᵥ c) r) := by ring
        _ = (γ r : ℂ) * ((‖(V *ᵥ c) r‖ ^ 2 : ℝ) : ℂ) := by rw [hnorm]
    rw [h1, h2, Complex.ofReal_re]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hVc r]
  refine hinv_le.trans ?_
  rw [hcMc]
  set Mmax := Finset.univ.sup' Finset.univ_nonempty fun r ↦ ‖p.eval (lam r)‖
  have hMmax_nonneg : 0 ≤ Mmax :=
    le_trans (norm_nonneg _)
      (Finset.le_sup' (fun r ↦ ‖p.eval (lam r)‖) (Finset.mem_univ (Classical.arbitrary n)))
  calc
    ∑ r : n, γ r * ‖p.eval (lam r)‖ ^ 2
        ≤ ∑ r : n, γ r * Mmax ^ 2 := by
          refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (hγ_nonneg r)
          exact (sq_le_sq₀ (norm_nonneg _) hMmax_nonneg).mpr
            (Finset.le_sup' (fun r ↦ ‖p.eval (lam r)‖) (Finset.mem_univ r))
    _ = (∑ r : n, γ r) * Mmax ^ 2 := (Finset.sum_mul _ _ _).symm
    _ = Mmax ^ 2 := by rw [hγ_sum, one_mul]

/-- The complex spectrum of a diagonalizable matrix $A_{\mathbb{C}} = Z \mathrm{diag}(\lambda)
Z^{-1}$ equals the set of diagonal eigenvalues $\mathrm{range}(\lambda)$. -/
theorem spectrum_map_of_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {Z : Matrix n n ℂ} {lam : n → ℂ}
    (hZ : IsUnit Z)
    (hA : A.map (algebraMap ℝ ℂ) = Z * Matrix.diagonal lam * Z⁻¹) :
    spectrum ℂ (A.map (algebraMap ℝ ℂ)) = Set.range lam := by
  have hZZ : Z * Z⁻¹ = 1 := Matrix.mul_nonsing_inv Z (Z.isUnit_iff_isUnit_det.mp hZ)
  ext μ
  rw [spectrum.mem_iff, Set.mem_range]
  have hdiff : algebraMap ℂ (Matrix n n ℂ) μ - A.map (algebraMap ℝ ℂ) =
      Z * Matrix.diagonal (fun r ↦ μ - lam r) * Z⁻¹ := by
    have hμ : algebraMap ℂ (Matrix n n ℂ) μ = Z * Matrix.diagonal (fun _ ↦ μ) * Z⁻¹ := by
      have hdiag : Matrix.diagonal (fun _ : n ↦ μ) = μ • (1 : Matrix n n ℂ) := by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
      rw [Algebra.algebraMap_eq_smul_one, hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hZZ]
    rw [hμ, hA, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; simp only [Matrix.sub_apply, Matrix.diagonal_apply]; split_ifs <;> simp
  rw [hdiff, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
    ← Matrix.det_mul, hZZ, Matrix.det_one, one_mul, Matrix.det_diagonal, isUnit_iff_ne_zero,
    not_not, Finset.prod_eq_zero_iff]
  exact ⟨fun ⟨r, _, hr⟩ ↦ ⟨r, (sub_eq_zero.mp hr).symm⟩,
    fun ⟨r, hr⟩ ↦ ⟨r, Finset.mem_univ r, hr ▸ sub_self _⟩⟩

/-- Polynomial residual bound for Global GMRES on a diagonalizable matrix
$A_{\mathbb{C}} = Z \mathrm{diag}(\lambda) Z^{-1}$: for every residual polynomial
$p \in \mathcal{P}_k$ with $p(0) = 1$,
$\|B - A X_k\|_F \le \kappa_2(Z) \left(\max_r |p(\lambda_r)|\right) \|B - A X_0\|_F$. -/
theorem glGMRES_residual_poly_bound {n s : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype s] {A : Matrix n n ℝ} {B X₀ Xk : Matrix n s ℝ} {k : ℕ}
    {Z : Matrix n n ℂ} {lam : n → ℂ}
    (hZ : IsUnit Z)
    (hA : A.map (algebraMap ℝ ℂ) = Z * Matrix.diagonal lam * Z⁻¹)
    (hsol : IsGlGMRESSol A B X₀ k Xk)
    {p : ℂ[X]} (hp : p ∈ Polynomial.residualPolySet ℂ k) :
    ‖B - A * Xk‖ ≤ Z.l2CondNumber *
      (Finset.univ.sup' Finset.univ_nonempty fun r ↦ ‖p.eval (lam r)‖) * ‖B - A * X₀‖ := by
  have hp_sum : p = ∑ m : Fin (k + 1), p.coeff m • X ^ (m : ℕ) :=
    eq_sum_fin_of_mem_residualPolySet hp
  have hp0 : (fun m : Fin (k + 1) ↦ p.coeff m) 0 = 1 := by
    simp only [Fin.val_zero, Polynomial.coeff_zero_eq_eval_zero,
      (Polynomial.mem_residualPolySet_iff.mp hp).2]
  set R₀ := B - A * X₀
  set AC := A.map (algebraMap ℝ ℂ)
  set R₀C := R₀.map (algebraMap ℝ ℂ)
  have hstep1 : ‖B - A * Xk‖ ≤ ‖aeval AC p * R₀C‖ := by
    have h := glGMRES_residual_le_complex_poly hsol (fun m ↦ p.coeff m) hp0
    rwa [← hp_sum] at h
  set Mmax := Finset.univ.sup' Finset.univ_nonempty fun r ↦ ‖p.eval (lam r)‖
  have hMmax_nonneg : 0 ≤ Mmax :=
    le_trans (norm_nonneg _)
      (Finset.le_sup' (fun r ↦ ‖p.eval (lam r)‖) (Finset.mem_univ (Classical.arbitrary n)))
  set D : Matrix n n ℂ := Matrix.diagonal fun r ↦ p.eval (lam r)
  set W : Matrix n s ℂ := Z⁻¹ * R₀C
  have hAC_eval : aeval AC p * R₀C = Z * (D * W) := by
    rw [Matrix.aeval_conj_diagonal hZ lam hA p, Matrix.mul_assoc, Matrix.mul_assoc]
  have hDW : ‖D * W‖ ≤ Mmax * ‖W‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hMmax_nonneg (norm_nonneg _))).mp ?_
    rw [mul_pow, Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [D, Matrix.diagonal_mul, Complex.normSq_eq_norm_sq, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (norm_nonneg _) hMmax_nonneg).mpr
        (Finset.le_sup' (fun r ↦ ‖p.eval (lam r)‖) (Finset.mem_univ r)))
      (sq_nonneg _)
  have hR₀C_norm : ‖R₀C‖ = ‖R₀‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, ← frobeniusNorm_eq_norm, frobeniusNorm_sq,
      frobeniusInner_eq_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp [R₀C, Complex.normSq_apply]
  calc
    ‖B - A * Xk‖ ≤ ‖aeval AC p * R₀C‖ := hstep1
    _ = ‖Z * (D * W)‖ := by rw [hAC_eval]
    _ ≤ l2OperatorNorm Z * ‖D * W‖ := frobenius_norm_mul_le_l2OperatorNorm_mul Z (D * W)
    _ ≤ l2OperatorNorm Z * (Mmax * ‖W‖) :=
        mul_le_mul_of_nonneg_left hDW (l2OperatorNorm_nonneg Z)
    _ ≤ l2OperatorNorm Z * (Mmax * (l2OperatorNorm Z⁻¹ * ‖R₀C‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (frobenius_norm_mul_le_l2OperatorNorm_mul Z⁻¹ R₀C)
            hMmax_nonneg)
          (l2OperatorNorm_nonneg Z)
    _ = Z.l2CondNumber * Mmax * ‖R₀‖ := by
        rw [l2CondNumber_eq_l2OperatorNorm_mul_inv, hR₀C_norm]; ring

private lemma pi_norm_eq_sup' {n : Type*} [Fintype n] [Nonempty n] (v : n → ℂ) :
    ‖v‖ = Finset.univ.sup' Finset.univ_nonempty fun r ↦ ‖v r‖ :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _)
      (Finset.le_sup' (fun r ↦ ‖v r‖) (Finset.mem_univ (Classical.arbitrary n))))).mpr
      fun r ↦ Finset.le_sup' (fun r ↦ ‖v r‖) (Finset.mem_univ r))
    (Finset.sup'_le _ _ fun r _ ↦ norm_le_pi_norm v r)

/-- Exact attainment of the discrete min-max residual polynomial problem: for any finite nonempty
spectrum $(\lambda_r)_{r \in n}$ and degree bound $k$, there exists $p^* \in \mathcal{P}_k$ with
$p^*(0) = 1$ minimizing $\max_r |p(\lambda_r)|$. -/
theorem exists_min_residualPoly_max_eval {n : Type*} [Fintype n] [Nonempty n]
    (lam : n → ℂ) (k : ℕ) :
    ∃ pStar ∈ Polynomial.residualPolySet ℂ k, ∀ p ∈ Polynomial.residualPolySet ℂ k,
      (Finset.univ.sup' Finset.univ_nonempty fun r ↦ ‖pStar.eval (lam r)‖) ≤
        (Finset.univ.sup' Finset.univ_nonempty fun r ↦ ‖p.eval (lam r)‖) := by
  let v₀ : n → ℂ := fun _ ↦ 1
  let ev : (Fin k → ℂ) →ₗ[ℂ] (n → ℂ) :=
    { toFun := fun a r ↦ ∑ j : Fin k, a j * lam r ^ ((j : ℕ) + 1)
      map_add' := fun a b ↦ by
        ext r; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by
        ext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  let S : Set (n → ℂ) := {v | v - v₀ ∈ LinearMap.range ev}
  have hS_closed : IsClosed S :=
    (Submodule.isClosed_of_finiteDimensional (LinearMap.range ev)).preimage
      (continuous_sub_right v₀)
  have hv₀_mem : v₀ ∈ S := ⟨0, by simp⟩
  let K : Set (n → ℂ) := S ∩ Metric.closedBall (0 : n → ℂ) ‖v₀‖
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : n → ℂ) ‖v₀‖).inter_left hS_closed
  have hv₀_K : v₀ ∈ K := ⟨hv₀_mem, by simp [Metric.mem_closedBall, dist_zero_right]⟩
  obtain ⟨vStar, hvStar_K, hvStar_min⟩ :=
    hK_compact.exists_isMinOn ⟨v₀, hv₀_K⟩ continuous_norm.continuousOn
  obtain ⟨aStar, haStar⟩ := hvStar_K.1
  have hvStar_eq : vStar = v₀ + ev aStar := by rw [haStar]; abel
  let pStar : ℂ[X] := 1 + ∑ j : Fin k, aStar j • X ^ ((j : ℕ) + 1)
  have hpStar_mem : pStar ∈ Polynomial.residualPolySet ℂ k := by
    rw [Polynomial.mem_residualPolySet_iff]
    refine ⟨Polynomial.mem_degreeLE.mpr ((Polynomial.degree_add_le _ _).trans
      (max_le (Polynomial.degree_one_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le k)))
        ((Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j _ ↦
          (Polynomial.degree_smul_le _ _).trans
            ((Polynomial.degree_X_pow_le _).trans
              (WithBot.coe_le_coe.mpr (Nat.succ_le_of_lt j.2))))))),
      ?_⟩
    simp only [pStar, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_finsetSum,
      Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul,
      zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero, add_zero]
  have hpStar_eval : (fun r ↦ pStar.eval (lam r)) = vStar := by
    ext r; rw [hvStar_eq]; simp [pStar, v₀, ev, Polynomial.eval_finsetSum]
  refine ⟨pStar, hpStar_mem, fun p hp ↦ ?_⟩
  rw [← pi_norm_eq_sup', ← pi_norm_eq_sup', hpStar_eval]
  set v : n → ℂ := fun r ↦ p.eval (lam r)
  have hv_S : v ∈ S := by
    refine ⟨fun j : Fin k ↦ p.coeff ((j : ℕ) + 1), ?_⟩
    ext r
    have hp_sum := eq_sum_fin_of_mem_residualPolySet hp
    have hp0 : p.coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, (Polynomial.mem_residualPolySet_iff.mp hp).2]
    have hev : p.eval (lam r) =
        1 + ∑ j : Fin k, p.coeff ((j : ℕ) + 1) * lam r ^ ((j : ℕ) + 1) := by
      conv_lhs => rw [hp_sum]
      rw [Polynomial.eval_finsetSum, Fin.sum_univ_succ]; simp [hp0]
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, v, v₀, hev]; ring
  by_cases hle : ‖v‖ ≤ ‖v₀‖
  · exact hvStar_min ⟨hv_S, by simpa [Metric.mem_closedBall, dist_zero_right] using hle⟩
  · exact (hvStar_min hv₀_K).trans (le_of_not_ge hle)

/-- Min-max polynomial convergence bound for Global GMRES (`\eqref{eq:gl_minmax_bound}`,
Theorem 2.1):
$\|B - A X_k\|_F / \|B - A X_0\|_F \le \kappa_2(Z) \min_{p \in \mathcal{P}_k, p(0) = 1}
\max_r |p(\lambda_r)|$. -/
theorem glGMRES_residual_minmax_bound {n s : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype s] {A : Matrix n n ℝ} {B X₀ Xk : Matrix n s ℝ} {k : ℕ}
    {Z : Matrix n n ℂ} {lam : n → ℂ}
    (hZ : IsUnit Z)
    (hA : A.map (algebraMap ℝ ℂ) = Z * Matrix.diagonal lam * Z⁻¹)
    (hsol : IsGlGMRESSol A B X₀ k Xk) :
    ‖B - A * Xk‖ / ‖B - A * X₀‖ ≤ Z.l2CondNumber *
      sInf ((fun p : ℂ[X] ↦ Finset.univ.sup' Finset.univ_nonempty fun r ↦ ‖p.eval (lam r)‖) ''
        Polynomial.residualPolySet ℂ k) := by
  obtain ⟨pStar, hpStar_mem, hpStar_min⟩ := exists_min_residualPoly_max_eval lam k
  have hsup_nonneg : ∀ p : ℂ[X],
      0 ≤ Finset.univ.sup' Finset.univ_nonempty fun r ↦ ‖p.eval (lam r)‖ := fun p ↦
    le_trans (norm_nonneg _)
      (Finset.le_sup' (fun r ↦ ‖p.eval (lam r)‖) (Finset.mem_univ (Classical.arbitrary n)))
  have hsInf_eq :
      sInf ((fun p : ℂ[X] ↦ Finset.univ.sup' Finset.univ_nonempty fun r ↦ ‖p.eval (lam r)‖) ''
        Polynomial.residualPolySet ℂ k) =
      Finset.univ.sup' Finset.univ_nonempty fun r ↦ ‖pStar.eval (lam r)‖ :=
    le_antisymm
      (csInf_le ⟨0, by rintro _ ⟨p, _, rfl⟩; exact hsup_nonneg p⟩ ⟨pStar, hpStar_mem, rfl⟩)
      (le_csInf ⟨_, ⟨pStar, hpStar_mem, rfl⟩⟩ (by rintro _ ⟨p, hp, rfl⟩; exact hpStar_min p hp))
  rw [hsInf_eq]
  by_cases hR₀ : ‖B - A * X₀‖ = 0
  · rw [hR₀, div_zero]; exact mul_nonneg (Matrix.l2CondNumber_nonneg Z) (hsup_nonneg pStar)
  · exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hR₀))).mpr
      (glGMRES_residual_poly_bound hZ hA hsol hpStar_mem)

/-- Spectrum-formulated min-max convergence bound for Global GMRES (`\eqref{eq:gl_minmax_bound}`,
Theorem 2.1):
$\|B - A X_k\|_F / \|B - A X_0\|_F \le \kappa_2(Z) \min_{p \in \mathcal{P}_k, p(0) = 1}
\max_{\mu \in \mathrm{Sp}(A_{\mathbb{C}})} |p(\mu)|$. -/
theorem glGMRES_residual_minmax_bound_spectrum {n s : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [Fintype s] {A : Matrix n n ℝ} {B X₀ Xk : Matrix n s ℝ} {k : ℕ}
    {Z : Matrix n n ℂ} {lam : n → ℂ}
    (hZ : IsUnit Z)
    (hA : A.map (algebraMap ℝ ℂ) = Z * Matrix.diagonal lam * Z⁻¹)
    (hsol : IsGlGMRESSol A B X₀ k Xk) :
    ‖B - A * Xk‖ / ‖B - A * X₀‖ ≤ Z.l2CondNumber *
      sInf ((fun p : ℂ[X] ↦
        sSup ((fun μ ↦ ‖p.eval μ‖) '' spectrum ℂ (A.map (algebraMap ℝ ℂ)))) ''
          Polynomial.residualPolySet ℂ k) := by
  have hspec := spectrum_map_of_conj_diagonal hZ hA
  have hsup_eq : ∀ p : ℂ[X],
      sSup ((fun μ ↦ ‖p.eval μ‖) '' spectrum ℂ (A.map (algebraMap ℝ ℂ))) =
        Finset.univ.sup' Finset.univ_nonempty fun r ↦ ‖p.eval (lam r)‖ := fun p ↦ by
    rw [hspec]
    have hle : ∀ x ∈ (fun μ ↦ ‖p.eval μ‖) '' Set.range lam,
        x ≤ Finset.univ.sup' Finset.univ_nonempty fun r ↦ ‖p.eval (lam r)‖ := by
      rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
      exact Finset.le_sup' (fun r ↦ ‖p.eval (lam r)‖) (Finset.mem_univ r)
    exact le_antisymm
      (csSup_le ⟨_, ⟨lam (Classical.arbitrary n), ⟨Classical.arbitrary n, rfl⟩, rfl⟩⟩ hle)
      (Finset.sup'_le _ _ fun r _ ↦ le_csSup ⟨_, hle⟩ ⟨lam r, ⟨r, rfl⟩, rfl⟩)
  have himage :
      (fun p : ℂ[X] ↦ sSup ((fun μ ↦ ‖p.eval μ‖) '' spectrum ℂ (A.map (algebraMap ℝ ℂ)))) ''
        Polynomial.residualPolySet ℂ k =
      (fun p : ℂ[X] ↦ Finset.univ.sup' Finset.univ_nonempty fun r ↦ ‖p.eval (lam r)‖) ''
        Polynomial.residualPolySet ℂ k := by
    ext x; simp only [Set.mem_image, hsup_eq]
  rw [himage]
  exact glGMRES_residual_minmax_bound hZ hA hsol

/-- Real-diagonalizable specialization of the min-max convergence bound
(`\eqref{eq:gl_minmax_bound}`, Theorem 2.1) for $A = Z \mathrm{diag}(\lambda) Z^{-1}$ with real
$Z$ and $\lambda$. -/
theorem glGMRES_residual_minmax_bound_real {n s : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype s] {A : Matrix n n ℝ} {B X₀ Xk : Matrix n s ℝ} {k : ℕ}
    {Z : Matrix n n ℝ} {lam : n → ℝ}
    (hZ : IsUnit Z) (hA : A = Z * Matrix.diagonal lam * Z⁻¹)
    (hsol : IsGlGMRESSol A B X₀ k Xk) :
    ‖B - A * Xk‖ / ‖B - A * X₀‖ ≤ Z.l2CondNumber *
      sInf ((fun p : ℂ[X] ↦
        Finset.univ.sup' Finset.univ_nonempty fun r ↦ ‖p.eval (lam r : ℂ)‖) ''
          Polynomial.residualPolySet ℂ k) := by
  have hZc : IsUnit (Z.map (algebraMap ℝ ℂ)) := hZ.map (RingHom.mapMatrix (algebraMap ℝ ℂ))
  have hcond : (Z.map (algebraMap ℝ ℂ)).l2CondNumber = Z.l2CondNumber := by
    rw [l2CondNumber_eq_l2OperatorNorm_mul_inv, l2CondNumber_eq_l2OperatorNorm_mul_inv,
      ← map_inv_ofReal hZ, l2OperatorNorm_map_ofReal, l2OperatorNorm_map_ofReal]
  have hres := glGMRES_residual_minmax_bound hZc (map_conj_diagonal_ofReal hZ hA) hsol
  rwa [hcond] at hres

end BellalijMinMax

end Papers.arxiv_2602_14786
