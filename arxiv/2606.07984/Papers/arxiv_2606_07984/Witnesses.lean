module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takeshi Fukasawa, "Lagrange multipliers in
   Maximum likelihood estimations and Least squares problems with Constraints", arXiv:2606.07984
   (v1), https://arxiv.org/abs/2606.07984. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07984.MLE
public import Papers.arxiv_2606_07984.LeastSquares
public import Papers.arxiv_2606_07984.Implications

/-!
# Concrete Non-Vacuity Witnesses (`EuclideanSpace ℝ (Fin 2)`)

Non-degenerate `EuclideanSpace ℝ (Fin 2)` witnesses for `arXiv:2606.07984v1`:

1. **Jointly non-vacuous constrained Least Squares / KKT / LICQ witness**:
   - Concrete quadratic LS objective $Q(\theta) = \frac{1}{2}((\theta_0 - 1)^2 + \theta_1^2)$ with
     nonlinear unit-sphere constraint $\|\theta\|_2^2 = 1$ at $\widehat\theta = (1, 0)$
     satisfying `HasLICQ`, `IsKKTPoint` with vanishing multiplier $\widehat\mu = 0$, and an
     invertible $1 \times 1$ active constraint submatrix
     (`witness_constrained_ls_licq_kkt_fin2`).
2. **Concrete soft-constraint penalty gap witness**:
   - Explicit quadratic problem on `EuclideanSpace ℝ (Fin 2)` exhibiting a nonzero constrained
     multiplier $\widehat\mu = -1$ and the exact linearized gap
     $\|\widetilde\theta - \widehat\theta\| = (1 + 2\rho)^{-1}$
     (`witness_softConstraint_gap_eq_fin2`).
3. **Augmented Lagrangian Hessian positivity on an indefinite Lagrangian Hessian**:
   - Concrete `EuclideanSpace ℝ (Fin 2)` problem with indefinite Lagrangian Hessian
     $\mathrm{diag}(1, -1)$ that satisfies `HasSSOSC` on the active tangent space and becomes
     strictly positive definite for $\rho \ge \overline{\rho}$
     (`witness_augLagHessian_indefinite_ssosc_fin2`).

## Main declarations

- `witness_constrained_ls_licq_kkt_fin2`: non-degenerate `EuclideanSpace ℝ (Fin 2)` witness
  for LICQ, KKT optimality, zero-residual vanishing, and invertible active submatrix formula.
- `witness_softConstraint_gap_eq_fin2`: concrete `EuclideanSpace ℝ (Fin 2)` soft-constraint
  system verifying `softConstraint_solution_gap_eq`.
- `witness_augLagHessian_indefinite_ssosc_fin2`: concrete `EuclideanSpace ℝ (Fin 2)` witness
  for `exists_posDef_augLagHessian_of_ssosc` with an indefinite Lagrangian Hessian.

## Source correspondence

Anchored to `Lagrangian_letters.tex` (`arXiv:2606.07984v1`):
- Sections 2, 2.1.2, 3.1, and 3.3 (`\label{sec:Problem-setting}`, `\label{subsec:LS}`,
  `\label{sec:Implications}`).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators Gradient InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2606_07984

/-! ### 1. Non-Degenerate `EuclideanSpace ℝ (Fin 2)` Witnesses -/

private lemma hasFDerivAt_coord_fin2 (i : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i) θ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt

/-- Non-degenerate `EuclideanSpace ℝ (Fin 2)` constrained Least Squares / KKT witness:
minimizing $Q(\theta) = \frac{1}{2} ((\theta_0 - 1)^2 + \theta_1^2)$ subject to the nonlinear
unit-sphere constraint $g(\theta) = \theta_0^2 + \theta_1^2 - 1 = 0$ (matching Section 4.1's
benchmark constraint $\|\theta\|_2^2 = b$) at $\widehat\theta = (1, 0)$ satisfies `HasLICQ`,
`IsKKTPoint` with vanishing multiplier $\widehat\mu = 0$, and an invertible $1 \times 1$ active
constraint submatrix $\nabla_{\theta_2} g_{\mathcal{A}}(\widehat\theta) = [2]$. -/
theorem witness_constrained_ls_licq_kkt_fin2 :
    let Q : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ (1 / 2 : ℝ) * ((θ 0 - 1) ^ 2 + (θ 1) ^ 2)
    let g : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ θ ↦ (θ 0) ^ 2 + (θ 1) ^ 2 - 1
    let P : Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) Empty :=
      ⟨Q, g, Empty.elim⟩
    let θHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    P.HasLICQ θHat ∧
    P.IsKKTPoint θHat (fun _ ↦ 0) Empty.elim ∧
    (∃ σ : (Fin 1 ⊕ {j : Empty // P.ineqCon j θHat = 0}) ↪ Fin 2,
      IsUnit ((activeConstraintMatrix P θHat).submatrix id σ)) := by
  intro Q g P θHat
  have hQ_fderiv : HasFDerivAt Q (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) θHat := by
    have h0 := hasFDerivAt_coord_fin2 0 θHat
    have h1 := hasFDerivAt_coord_fin2 1 θHat
    have hsq0 := (h0.sub_const 1).fun_mul (h0.sub_const 1)
    have hsq1 := h1.fun_mul h1
    have hcomb := (hsq0.add hsq1).const_mul (1 / 2 : ℝ)
    have hQeq : Q = fun θ ↦ (1 / 2 : ℝ) * ((θ 0 - 1) * (θ 0 - 1) + θ 1 * θ 1) := by
      ext θ; simp only [Q]; ring
    rw [hQeq]
    refine hcomb.congr_fderiv ?_
    ext v
    have hθ0 : θHat 0 = 1 := rfl
    have hθ1 : θHat 1 = 0 := rfl
    simp [hθ0, hθ1]
  have hg_fderiv : HasFDerivAt (g 0)
      (2 • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)) θHat := by
    have h0 := hasFDerivAt_coord_fin2 0 θHat
    have h1 := hasFDerivAt_coord_fin2 1 θHat
    have hgeq : g 0 = fun θ ↦ θ 0 * θ 0 + θ 1 * θ 1 - 1 := by
      ext θ; simp only [g]; ring
    rw [hgeq]
    refine (((h0.fun_mul h0).add (h1.fun_mul h1)).sub_const 1).congr_fderiv ?_
    ext v
    have hθ0 : θHat 0 = 1 := rfl
    have hθ1 : θHat 1 = 0 := rfl
    simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply,
      hθ0, hθ1]
    ring
  have hlicq : P.HasLICQ θHat := by
    rw [P.hasLICQ_iff, Fintype.linearIndependent_iff]
    intro c hc k
    rcases k with i | j
    · have hi0 : i = 0 := Subsingleton.elim i 0
      rw [hi0]
      have hsum : (∑ m : Fin 1 ⊕ {j : Empty // P.ineqCon j θHat = 0},
          c m • Sum.elim (fun i' ↦ fderiv ℝ (P.eqCon i') θHat)
            (fun j' ↦ fderiv ℝ (P.ineqCon j'.1) θHat) m) =
          c (Sum.inl 0) • fderiv ℝ (P.eqCon 0) θHat := by
        rw [Fintype.sum_sum_type, Fin.sum_univ_one, Sum.elim_inl]
        have hempty : (∑ a : {j : Empty // P.ineqCon j θHat = 0},
            c (Sum.inr a) • Sum.elim (fun i' ↦ fderiv ℝ (P.eqCon i') θHat)
              (fun j' ↦ fderiv ℝ (P.ineqCon j'.1) θHat) (Sum.inr a)) = 0 :=
          Finset.sum_eq_zero fun a _ ↦ a.1.elim
        rw [hempty, add_zero]
      rw [hsum] at hc
      have hv := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦
        L (EuclideanSpace.single 0 (1 : ℝ))) hc
      simp only [smul_apply, smul_eq_mul, zero_apply] at hv
      have hg0 : fderiv ℝ (P.eqCon 0) θHat (EuclideanSpace.single 0 (1 : ℝ)) = 2 := by
        change fderiv ℝ (g 0) θHat (EuclideanSpace.single 0 (1 : ℝ)) = 2
        rw [hg_fderiv.fderiv]
        simp [EuclideanSpace.proj]
      rw [hg0] at hv
      linarith
    · exact j.1.elim
  have hkkt : P.IsKKTPoint θHat (fun _ ↦ 0) Empty.elim := by
    rw [P.isKKTPoint_iff]
    refine ⟨⟨fun i ↦ ?_, fun j ↦ j.elim⟩, fun j ↦ j.elim, fun j ↦ j.elim, ?_⟩
    · fin_cases i
      simp [P, g, θHat]
    · simp only [zero_smul, Finset.sum_const_zero, sub_zero, Fintype.sum_empty]
      exact hQ_fderiv.fderiv
  exact ⟨hlicq, hkkt, exists_isUnit_activeSubmatrix_of_hasLICQ P hlicq⟩

/-- Concrete `EuclideanSpace ℝ (Fin 2)` soft-constraint witness verifying exact multiplier and
solution gap $\widetilde\theta - \widehat\theta$:
for $Q(\theta) = \frac{1}{2} ((\theta_0 - 1)^2 + \theta_1^2)$ and $g(\theta) = \theta_0$,
the constrained minimizer is $\widehat\theta = (0, 0)$ with $\widehat\mu = -1$, while the
soft-penalty minimizer of $Q(\theta) + \rho \|g(\theta)\|^2$ ($\rho > 0$) is
$\widetilde\theta = \left(\frac{1}{1 + 2\rho}, 0\right)$, satisfying
`softConstraint_solution_gap_eq`. -/
theorem witness_softConstraint_gap_eq_fin2 {ρ : ℝ} (hρ : 0 < ρ) :
    let Q : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ (1 / 2 : ℝ) * ((θ 0 - 1) ^ 2 + (θ 1) ^ 2)
    let g : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ θ ↦ θ 0
    let θHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let θTilde : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 + 2 * ρ)⁻¹, 0]
    let μHat : Fin 1 → ℝ := fun _ ↦ -1
    Optimization.NonlinearProgram.IsKKTPoint
      (⟨Q, g, Empty.elim⟩ :
        Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) Empty)
      θHat μHat Empty.elim ∧
    ∇ (softPenaltyObj Q g ρ) θTilde = 0 ∧
    ‖θTilde - θHat‖ = (1 + 2 * ρ)⁻¹ := by
  intro Q g θHat θTilde μHat
  have hQ_grad : ∀ θ : EuclideanSpace ℝ (Fin 2),
      HasGradientAt Q (WithLp.toLp 2 ![θ 0 - 1, θ 1]) θ := fun θ ↦ by
    have h0 := hasFDerivAt_coord_fin2 0 θ
    have h1 := hasFDerivAt_coord_fin2 1 θ
    have hQeq : Q = fun x ↦ (1 / 2 : ℝ) * ((x 0 - 1) * (x 0 - 1) + x 1 * x 1) := by
      ext x; simp only [Q]; ring
    rw [hasGradientAt_iff_hasFDerivAt, hQeq]
    refine ((((h0.sub_const 1).fun_mul (h0.sub_const 1)).add (h1.fun_mul h1)).const_mul
      (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    change _ = ⟪WithLp.toLp 2 ![θ 0 - 1, θ 1], v⟫_ℝ
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_apply, add_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply]
    ring
  have hg_grad : ∀ θ : EuclideanSpace ℝ (Fin 2),
      HasGradientAt (g 0) (WithLp.toLp 2 ![1, 0]) θ := fun θ ↦ by
    have h0 := hasFDerivAt_coord_fin2 0 θ
    rw [hasGradientAt_iff_hasFDerivAt]
    refine h0.congr_fderiv ?_
    ext v
    change _ = ⟪WithLp.toLp 2 ![1, 0], v⟫_ℝ
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      EuclideanSpace.proj, PiLp.proj_apply]
    ring
  have hkkt : Optimization.NonlinearProgram.IsKKTPoint
      (⟨Q, g, Empty.elim⟩ :
        Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) Empty)
      θHat μHat Empty.elim := by
    rw [Optimization.NonlinearProgram.isKKTPoint_iff_gradient]
    refine ⟨⟨fun i ↦ ?_, fun j ↦ j.elim⟩, fun j ↦ j.elim, fun j ↦ j.elim, ?_⟩
    · fin_cases i; rfl
    · simp only [Fin.sum_univ_one, Fintype.sum_empty, sub_zero]
      change ∇ Q θHat - μHat 0 • ∇ (g 0) θHat = 0
      rw [(hQ_grad θHat).gradient, (hg_grad θHat).gradient]
      ext i; fin_cases i <;> simp [θHat, μHat]
  have hstat : ∇ (softPenaltyObj Q g ρ) θTilde = 0 := by
    rw [gradient_softPenaltyObj Q g ρ θTilde (hQ_grad θTilde).differentiableAt
      (fun i ↦ by fin_cases i; exact (hg_grad θTilde).differentiableAt)]
    rw [Fin.sum_univ_one, (hQ_grad θTilde).gradient, (hg_grad θTilde).gradient]
    have hpos : 0 < 1 + 2 * ρ := by linarith
    ext i
    fin_cases i
    · change (θTilde 0 - 1) + (2 * ρ) * (g 0 θTilde * 1) = 0
      have h0 : θTilde 0 = (1 + 2 * ρ)⁻¹ := rfl
      have hg0 : g 0 θTilde = (1 + 2 * ρ)⁻¹ := rfl
      rw [h0, hg0]
      field_simp [hpos.ne']
      ring
    · change θTilde 1 + (2 * ρ) * (g 0 θTilde * 0) = 0
      have h1 : θTilde 1 = 0 := rfl
      rw [h1]
      ring
  have hnorm : ‖θTilde - θHat‖ = (1 + 2 * ρ)⁻¹ := by
    have hpos : 0 < 1 + 2 * ρ := by linarith
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs]
    have h0 : θTilde 0 - θHat 0 = (1 + 2 * ρ)⁻¹ := by simp [θTilde, θHat]
    have h1 : θTilde 1 - θHat 1 = 0 := by simp [θTilde, θHat]
    rw [h0, h1, abs_of_pos (inv_pos.2 hpos), abs_zero, sq, zero_pow two_ne_zero, add_zero,
      ← sq, Real.sqrt_sq (inv_pos.2 hpos).le]
  exact ⟨hkkt, hstat, hnorm⟩

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness for `exists_posDef_augLagHessian_of_ssosc`
(`\label{subsec:ALM}` & Section 3.3, Nocedal & Wright Theorem 17.5):
minimizing $Q(\theta) = \frac{1}{2}(\theta_0^2 - \theta_1^2)$ subject to $g(\theta) = \theta_1 = 0$
at $\widehat\theta = (0, 0)$ with $\widehat\mu = 0$ has an indefinite Lagrangian Hessian
$\mathrm{diag}(1, -1)$ on $\mathbb{R}^2$, yet satisfies `HasSSOSC` on the active tangent space
$\{\theta_1 = 0\}$ and acquires a strictly positive definite augmented Lagrangian Hessian for
all sufficiently large penalty parameters $\rho \ge \overline{\rho}$. -/
theorem witness_augLagHessian_indefinite_ssosc_fin2 :
    let Q : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ (1 / 2 : ℝ) * ((θ 0) ^ 2 - (θ 1) ^ 2)
    let g : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ θ ↦ θ 1
    let P : Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) Empty :=
      ⟨Q, g, Empty.elim⟩
    let θHat : EuclideanSpace ℝ (Fin 2) := 0
    let μHat : Fin 1 → ℝ := 0
    P.HasLICQ θHat ∧
    P.IsKKTPoint θHat μHat Empty.elim ∧
    P.HasSSOSC θHat μHat Empty.elim ∧
    (∃ ρBar : ℝ, 0 < ρBar ∧ ∀ ρ : ℝ, ρBar ≤ ρ →
      (P.lagrangianHessianMatrix θHat μHat Empty.elim +
        ρ • ((Matrix.of fun (j : Fin 2) (i : Fin 1) ↦
          fderiv ℝ (P.eqCon i) θHat (EuclideanSpace.single j (1 : ℝ))) *
          (Matrix.of fun (j : Fin 2) (i : Fin 1) ↦
            fderiv ℝ (P.eqCon i) θHat (EuclideanSpace.single j (1 : ℝ)))ᵀ)).PosDef) := by
  intro Q g P θHat μHat
  have h0_c2 : ContDiff ℝ 2 (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have h1_c2 : ContDiff ℝ 2 (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  have hQ_c2 : ContDiff ℝ 2 Q :=
    contDiff_const.mul ((h0_c2.pow 2).sub (h1_c2.pow 2))
  have hg_c2 : ∀ i : Fin 1, ContDiff ℝ 2 (g i) := fun _ ↦ h1_c2
  have hg_fderiv : ∀ θ : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (g 0) θ = EuclideanSpace.proj 1 := fun θ ↦
    (hasFDerivAt_coord_fin2 1 θ).fderiv
  have hQ_fderiv : ∀ θ : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ Q θ =
        (θ 0) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) -
        (θ 1) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) := fun θ ↦ by
    have h0 := hasFDerivAt_coord_fin2 0 θ
    have h1 := hasFDerivAt_coord_fin2 1 θ
    have hQeq : Q = fun x ↦ (1 / 2 : ℝ) * (x 0 * x 0 - x 1 * x 1) := by
      ext x; simp only [Q]; ring
    rw [hQeq]
    have hd := (((h0.fun_mul h0).sub (h1.fun_mul h1)).const_mul (1 / 2 : ℝ))
    refine hd.fderiv.trans ?_
    ext v
    simp only [smul_apply, sub_apply, add_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply]
    ring
  have hlicq : P.HasLICQ θHat := by
    rw [P.hasLICQ_iff, Fintype.linearIndependent_iff]
    intro c hc k
    rcases k with i | j
    · have hi0 : i = 0 := Subsingleton.elim i 0
      rw [hi0]
      have hsum : (∑ m : Fin 1 ⊕ {j : Empty // P.ineqCon j θHat = 0},
          c m • Sum.elim (fun i' ↦ fderiv ℝ (P.eqCon i') θHat)
            (fun j' ↦ fderiv ℝ (P.ineqCon j'.1) θHat) m) =
          c (Sum.inl 0) • fderiv ℝ (P.eqCon 0) θHat := by
        rw [Fintype.sum_sum_type, Fin.sum_univ_one, Sum.elim_inl]
        have hempty : (∑ a : {j : Empty // P.ineqCon j θHat = 0},
            c (Sum.inr a) • Sum.elim (fun i' ↦ fderiv ℝ (P.eqCon i') θHat)
              (fun j' ↦ fderiv ℝ (P.ineqCon j'.1) θHat) (Sum.inr a)) = 0 :=
          Finset.sum_eq_zero fun a _ ↦ a.1.elim
        rw [hempty, add_zero]
      rw [hsum] at hc
      have hv := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦
        L (EuclideanSpace.single 1 (1 : ℝ))) hc
      simp only [smul_apply, smul_eq_mul, zero_apply] at hv
      have hg1 : fderiv ℝ (P.eqCon 0) θHat (EuclideanSpace.single 1 (1 : ℝ)) = 1 := by
        change fderiv ℝ (g 0) θHat (EuclideanSpace.single 1 (1 : ℝ)) = 1
        rw [hg_fderiv θHat]
        simp [EuclideanSpace.proj]
      rw [hg1, mul_one] at hv
      exact hv
    · exact j.1.elim
  have hkkt : P.IsKKTPoint θHat μHat Empty.elim := by
    rw [P.isKKTPoint_iff]
    refine ⟨⟨fun i ↦ ?_, fun j ↦ j.elim⟩, fun j ↦ j.elim, fun j ↦ j.elim, ?_⟩
    · fin_cases i; rfl
    · simp only [μHat, Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero,
        Fintype.sum_empty]
      change fderiv ℝ Q θHat = 0
      rw [hQ_fderiv θHat]
      have hθ0 : θHat 0 = 0 := rfl
      have hθ1 : θHat 1 = 0 := rfl
      simp [hθ0, hθ1]
  have hssosc : P.HasSSOSC θHat μHat Empty.elim := by
    intro d hd_ker hd_ne
    rw [P.mem_activeKernel_iff] at hd_ker
    have hd1 : d 1 = 0 := by
      have h := hd_ker.1 0
      change fderiv ℝ (g 0) θHat d = 0 at h
      rw [hg_fderiv θHat] at h
      exact h
    have hd0_ne : d 0 ≠ 0 := by
      intro hd0
      apply hd_ne
      ext i; fin_cases i
      · exact hd0
      · exact hd1
    have hlag_eq : (fun y ↦ P.lagrangian y μHat Empty.elim) = Q := by
      ext y
      rw [P.lagrangian_apply]
      simp [P, μHat]
    change 0 < fderiv ℝ (fderiv ℝ (fun y ↦ P.lagrangian y μHat Empty.elim)) θHat d d
    rw [hlag_eq]
    have hfd_eq : fderiv ℝ Q =
        fun θ ↦ (θ 0) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) -
          (θ 1) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) := by
      ext θ v; rw [hQ_fderiv θ]
    rw [hfd_eq]
    have h2 : HasFDerivAt
        (fun θ : EuclideanSpace ℝ (Fin 2) ↦
          (θ 0) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) -
            (θ 1) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1))
        (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)) -
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1))) θHat := by
      exact ((hasFDerivAt_coord_fin2 0 θHat).smul_const
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)).sub
        ((hasFDerivAt_coord_fin2 1 θHat).smul_const
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1))
    rw [h2.fderiv]
    simp only [sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      EuclideanSpace.proj, PiLp.proj_apply, hd1, mul_zero, sub_zero]
    exact mul_self_pos.2 hd0_ne
  exact ⟨hlicq, hkkt, hssosc,
    exists_posDef_augLagHessian_of_ssosc P hQ_c2.contDiffAt (fun i ↦ (hg_c2 i).contDiffAt) hssosc⟩

end Papers.arxiv_2606_07984
