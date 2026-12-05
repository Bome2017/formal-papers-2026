module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santosh Mohan Rajkumar, Dibyasri Barman,
   Kumar Vikram Singh, Debdipta Goswami, "On Data-Driven Koopman Representations of Nonlinear
   Delay Differential Equations", arXiv:2604.03086 (v2), https://arxiv.org/abs/2604.03086v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03086.KoopmanObservables
public import Papers.arxiv_2604_03086.LocalRegression
public import Papers.arxiv_2604_03086.WendlandKernel

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Data-Driven kEDMD Surrogate Residual and Deterministic Error Bounds (Theorem 1)

Formalization of Section III-B (Eqs. (16)–(22),
`main.tex:971–1027`) and Appendix V-B (`main.tex:1381–1510`) of `arXiv:2604.03086v2`.
Abstract bounds use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`);
`norm_surrogateResidualVec_wendlandKernel1_le` uses
`RadialBasis.isStrictlyPosDefKernel_wendlandC2Kernel`:

* **Kernel perturbation $\Delta_K$ (`main.tex:1478–1487`)**: `kernelPerturbationMatrix`,
  `norm_col_kernelPerturbationMatrix_le`, `frobeniusNorm_kernelPerturbationMatrix_le`,
  `l2_opNorm_kernelPerturbationMatrix_le_of_bound`,
  `l2_opNorm_kernelPerturbationMatrix_generalTraining_le`, `l2_opNorm_kernelPerturbationMatrix_le`.
* **Theorem 1 constants (Eqs. (22a)–(22e), `main.tex:1011–1020`)**:
  `discretizationErrorConstS`, `discretizationErrorConstE`, `totalDiscretizationErrorConst`,
  `interpolationCoeffConst`, `interpolationErrorConst`, `regressionErrorConst`.
* **Residual & component bounds (Eqs. (20), (26), (29), (39)–(40))**: `surrogateResidualVec`,
  `liftedFeatureVec_exactDiscretizedStep_eq_add_surrogateResidualVec`,
  `surrogateResidualVec_eq_three_term_sum`, `norm_exactSurrogate_sub_dataSurrogate_mulVec_le`,
  `norm_nodalProjectedKoopmanVec_sub_dataSurrogate_generalTraining_le`,
  `norm_nodalProjectedKoopmanVec_sub_dataSurrogate_le`,
  `norm_sampledLiftedFeatureVec_sub_comp_projectionCLM_le`.
* **Theorem 1**: `norm_surrogateResidualVec_le_of_mapsTo`,
  `norm_surrogateResidualVec_le`, `norm_surrogateResidualVec_exactInduced_le`,
  `norm_surrogateResidualVec_wendlandKernel1_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_03086

open Set Function Filter ContinuousMap ContinuousLinearMap InnerProductSpace
open scoped Topology InnerProductSpace Matrix Matrix.Norms.L2Operator
open scoped Papers.arxiv_2604_03086

/-! ### 1. Kernel Perturbation Matrix $\Delta_K$ (`main.tex:1478–1487`) -/

/-- Kernel perturbation matrix
$\Delta_K := K_{\tilde{F}(\mathds{X})}^\top - K_{\hat{F}(\mathds{X})}^\top$
(`main.tex:1478–1479`). -/
def kernelPerturbationMatrix {M n p : ℕ} (k : DiscretizedSpace M n → DiscretizedSpace M n → ℝ)
    (zCenter yExact Fhat : Fin p → DiscretizedSpace M n) : Matrix (Fin p) (Fin p) ℝ :=
  (crossKernelMatrix k zCenter yExact).transpose - (crossKernelMatrix k zCenter Fhat).transpose

theorem kernelPerturbationMatrix_def {M n p : ℕ}
    (k : DiscretizedSpace M n → DiscretizedSpace M n → ℝ)
    (zCenter yExact Fhat : Fin p → DiscretizedSpace M n) :
    kernelPerturbationMatrix k zCenter yExact Fhat =
      (crossKernelMatrix k zCenter yExact).transpose -
      (crossKernelMatrix k zCenter Fhat).transpose := by rfl

@[simp, grind =]
theorem kernelPerturbationMatrix_apply {M n p : ℕ}
    (k : DiscretizedSpace M n → DiscretizedSpace M n → ℝ)
    (zCenter yExact Fhat : Fin p → DiscretizedSpace M n) (m ℓ : Fin p) :
    kernelPerturbationMatrix k zCenter yExact Fhat m ℓ =
      k (zCenter m) (yExact ℓ) - k (zCenter m) (Fhat ℓ) := by
  rw [kernelPerturbationMatrix_def, Matrix.sub_apply, Matrix.transpose_apply,
    Matrix.transpose_apply, crossKernelMatrix_apply, crossKernelMatrix_apply]

/-- Column norm bound $\|\Delta_K(:, \ell)\| \le \sqrt{p}\,L_{\mathrm{k}}\,\varepsilon$
(`main.tex:1480–1482`). -/
theorem norm_col_kernelPerturbationMatrix_le {M n p : ℕ}
    {k : DiscretizedSpace M n → DiscretizedSpace M n → ℝ}
    {zCenter yExact Fhat : Fin p → DiscretizedSpace M n} {Lk ε : ℝ} (hLk : 0 ≤ Lk) (hε : 0 ≤ ε)
    (hkLip : ∀ m ℓ : Fin p,
      |k (zCenter m) (yExact ℓ) - k (zCenter m) (Fhat ℓ)| ≤ Lk * ‖yExact ℓ - Fhat ℓ‖)
    (hEst : ∀ ℓ : Fin p, ‖yExact ℓ - Fhat ℓ‖ ≤ ε) (ℓ : Fin p) :
    ‖(WithLp.toLp 2 fun m : Fin p ↦
        kernelPerturbationMatrix k zCenter yExact Fhat m ℓ : EuclideanSpace ℝ (Fin p))‖ ≤
      Real.sqrt p * Lk * ε := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ m : Fin p, ‖kernelPerturbationMatrix k zCenter yExact Fhat m ℓ‖ ^ 2
      ≤ ∑ _ : Fin p, (Lk * ε) ^ 2 := Finset.sum_le_sum fun m _ ↦ by
        rw [Real.norm_eq_abs, kernelPerturbationMatrix_apply]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hkLip m ℓ).trans
          (mul_le_mul_of_nonneg_left (hEst ℓ) hLk)) 2
    _ = (Real.sqrt p * Lk * ε) ^ 2 := by
        simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; ring

/-- Frobenius norm bound $\|\Delta_K\|_F \le p\,L_{\mathrm{k}}\,\varepsilon$
(`main.tex:1484–1487`). -/
theorem frobeniusNorm_kernelPerturbationMatrix_le {M n p : ℕ}
    {k : DiscretizedSpace M n → DiscretizedSpace M n → ℝ}
    {zCenter yExact Fhat : Fin p → DiscretizedSpace M n} {Lk ε : ℝ} (hLk : 0 ≤ Lk) (hε : 0 ≤ ε)
    (hkLip : ∀ m ℓ : Fin p,
      |k (zCenter m) (yExact ℓ) - k (zCenter m) (Fhat ℓ)| ≤ Lk * ‖yExact ℓ - Fhat ℓ‖)
    (hEst : ∀ ℓ : Fin p, ‖yExact ℓ - Fhat ℓ‖ ≤ ε) :
    frobeniusNorm (kernelPerturbationMatrix k zCenter yExact Fhat) ≤ (p : ℝ) * Lk * ε := by
  refine (sq_le_sq₀ (frobeniusNorm_nonneg _) (by positivity)).mp ?_
  rw [frobeniusNorm_sq_eq_sum_col_norm_sq]
  calc ∑ ℓ : Fin p, ‖(WithLp.toLp 2 fun m : Fin p ↦
          kernelPerturbationMatrix k zCenter yExact Fhat m ℓ : EuclideanSpace ℝ (Fin p))‖ ^ 2
      ≤ ∑ _ : Fin p, (Real.sqrt p * Lk * ε) ^ 2 := Finset.sum_le_sum fun ℓ _ ↦
        pow_le_pow_left₀ (norm_nonneg _)
          (norm_col_kernelPerturbationMatrix_le hLk hε hkLip hEst ℓ) 2
    _ = ((p : ℝ) * Lk * ε) ^ 2 := by
        simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; ring

/-- Spectral norm bound $\|\Delta_K\| \le p\,L_{\mathrm{k}}\,\varepsilon$ (`main.tex:1484–1487`). -/
theorem l2_opNorm_kernelPerturbationMatrix_le_of_bound {M n p : ℕ}
    {k : DiscretizedSpace M n → DiscretizedSpace M n → ℝ}
    {zCenter yExact Fhat : Fin p → DiscretizedSpace M n} {Lk ε : ℝ} (hLk : 0 ≤ Lk) (hε : 0 ≤ ε)
    (hkLip : ∀ m ℓ : Fin p,
      |k (zCenter m) (yExact ℓ) - k (zCenter m) (Fhat ℓ)| ≤ Lk * ‖yExact ℓ - Fhat ℓ‖)
    (hEst : ∀ ℓ : Fin p, ‖yExact ℓ - Fhat ℓ‖ ≤ ε) :
    ‖kernelPerturbationMatrix k zCenter yExact Fhat‖ ≤ (p : ℝ) * Lk * ε :=
  (l2_opNorm_le_frobeniusNorm _).trans (frobeniusNorm_kernelPerturbationMatrix_le hLk hε hkLip hEst)

/-- **Kernel perturbation spectral bound (Appendix V-B, `main.tex:1484–1487`)**:
$\|\Delta_K\| \le \sqrt{d}\,p\,L_{\mathrm{k}}\,\bar{Z}\,
(\frac{D_F}{2}\rho^2 + \sqrt{M}\,L_F\,L_\theta\,\delta(M))$. -/
theorem l2_opNorm_kernelPerturbationMatrix_generalTraining_le {τd : ℝ} {M n p d : ℕ}
    (hτ : 0 < τd) (hM : 2 ≤ M) {γ Lθ LF DbarF ρ Lk : ℝ} (hLθ : 0 ≤ Lθ) (hLk : 0 ≤ Lk)
    {F : HistorySpace τd n → HistorySpace τd n} (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F)
    {zCenter : Fin p → DiscretizedSpace M n} {φNbr : Fin p → Fin d → HistorySpace τd n}
    (hφNbr : ∀ ℓ : Fin p, ∀ j : Fin d, φNbr ℓ j ∈ operationalDomain τd n γ Lθ)
    (hDesign : HasValidLocalDesign τd M n p d γ Lθ ρ zCenter
      (fun ℓ j ↦ samplingCLM τd M n hτ hM (φNbr ℓ j)))
    {k : DiscretizedSpace M n → DiscretizedSpace M n → ℝ}
    (hkLip : ∀ ζ ∈ discretizedDomain τd M n γ Lθ, ∀ y₁ y₂ : DiscretizedSpace M n,
      |k ζ y₁ - k ζ y₂| ≤ Lk * ‖y₁ - y₂‖) :
    let zNbr := fun ℓ j ↦ samplingCLM τd M n hτ hM (φNbr ℓ j)
    let Fhat := fun ℓ ↦ estimatedLocalFlow (zCenter ℓ) (zNbr ℓ)
      (fun j ↦ exactDiscretizedStep τd M n hτ hM F (φNbr ℓ j))
    ‖kernelPerturbationMatrix k zCenter (fun ℓ ↦ inducedFlow τd M n hτ hM F (zCenter ℓ)) Fhat‖ ≤
      Real.sqrt d * (p : ℝ) * Lk * maxDesignPinvNorm zCenter zNbr *
        ((inducedFlowHessianBound M DbarF / 2) * ρ ^ 2 +
          Real.sqrt M * LF * Lθ * gridSpacing τd M) := by
  intro zNbr Fhat
  have hZbar0 := maxDesignPinvNorm_nonneg zCenter zNbr
  have hDF0 : 0 ≤ inducedFlowHessianBound M DbarF := by
    rw [inducedFlowHessianBound_def]; exact mul_nonneg (Real.sqrt_nonneg M) hF.DbarF_pos.le
  have hδ0 := (gridSpacing_pos hτ hM).le; have hLF0 := hF.LF_pos.le
  refine (l2_opNorm_kernelPerturbationMatrix_le_of_bound hLk (by positivity)
    (fun m ℓ ↦ hkLip _ (hDesign.centers_mem m) _ _)
    (norm_inducedFlow_sub_estimatedLocalFlow_generalTraining_le hτ hM hLθ hF hφNbr
      hDesign)).trans_eq ?_
  ring

/-- Exact-induced kernel perturbation bound (`main.tex:1484–1487`):
$\|\Delta_K\| \le \sqrt{d}\,p\,L_{\mathrm{k}}\,\bar{Z}\,\frac{D_F}{2}\,\rho^2$. -/
theorem l2_opNorm_kernelPerturbationMatrix_le {τd : ℝ} {M n p d : ℕ} (hτ : 0 < τd)
    (hM : 2 ≤ M) {γ Lθ LF DbarF ρ Lk : ℝ} (hLk : 0 ≤ Lk)
    {F : HistorySpace τd n → HistorySpace τd n} (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F)
    {zCenter : Fin p → DiscretizedSpace M n} {zNbr zSucc : Fin p → Fin d → DiscretizedSpace M n}
    (hDesign : HasValidLocalDesign τd M n p d γ Lθ ρ zCenter zNbr)
    (hSucc : ∀ ℓ : Fin p, ∀ j : Fin d, zSucc ℓ j = inducedFlow τd M n hτ hM F (zNbr ℓ j))
    {k : DiscretizedSpace M n → DiscretizedSpace M n → ℝ}
    (hkLip : ∀ ζ ∈ discretizedDomain τd M n γ Lθ, ∀ y₁ y₂ : DiscretizedSpace M n,
      |k ζ y₁ - k ζ y₂| ≤ Lk * ‖y₁ - y₂‖) :
    ‖kernelPerturbationMatrix k zCenter (fun ℓ ↦ inducedFlow τd M n hτ hM F (zCenter ℓ))
        (fun ℓ ↦ estimatedLocalFlow (zCenter ℓ) (zNbr ℓ) (zSucc ℓ))‖ ≤
      Real.sqrt d * (p : ℝ) * Lk * maxDesignPinvNorm zCenter zNbr *
        (inducedFlowHessianBound M DbarF / 2) * ρ ^ 2 := by
  have hZbar0 := maxDesignPinvNorm_nonneg zCenter zNbr
  have hDF0 : 0 ≤ inducedFlowHessianBound M DbarF := by
    rw [inducedFlowHessianBound_def]; exact mul_nonneg (Real.sqrt_nonneg M) hF.DbarF_pos.le
  refine (l2_opNorm_kernelPerturbationMatrix_le_of_bound hLk (by positivity)
    (fun m ℓ ↦ hkLip _ (hDesign.centers_mem m) _ _)
    (norm_inducedFlow_sub_estimatedLocalFlow_le hτ hM hF hDesign hSucc)).trans_eq ?_
  ring

/-! ### 2. Theorem 1 Error Constants (Eqs. (22a)–(22e), `main.tex:1011–1020`) -/

/-- State discretization error constant
$R_s := C_1\,L_F\,L_\theta\,\|\boldsymbol{\Psi}\|_{\mathcal{H}}$ (Eq. (22a), `main.tex:1014`). -/
noncomputable def discretizationErrorConstS {p : ℕ} {H : Type*} [NormedAddCommGroup H]
    (C₁ LF Lθ : ℝ) (Ψ : Fin p → H) : ℝ := C₁ * LF * Lθ * liftedFeatureRkhsNorm Ψ

theorem discretizationErrorConstS_def {p : ℕ} {H : Type*} [NormedAddCommGroup H] (C₁ LF Lθ : ℝ)
    (Ψ : Fin p → H) :
    discretizationErrorConstS C₁ LF Lθ Ψ = C₁ * LF * Lθ * liftedFeatureRkhsNorm Ψ := by rfl

/-- Training-pair discretization error constant
$R_e := C_0\,\sqrt{dM}\,p\,L_{\mathrm{k}}\,L_F\,L_\theta\,\bar{Z}\,
\|\boldsymbol{\Psi}\|_{\mathcal{H}}\,\|K_{\mathds{X}}^{-1}\|$ (Eq. (22e), `main.tex:1018`). -/
noncomputable def discretizationErrorConstE {H : Type*} [NormedAddCommGroup H] (C₀ : ℝ)
    (d M p : ℕ) (Lk LF Lθ Zbar : ℝ) (Ψ : Fin p → H) (Kinv : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  C₀ * Real.sqrt (d * M) * (p : ℝ) * Lk * LF * Lθ * Zbar * liftedFeatureRkhsNorm Ψ * ‖Kinv‖

theorem discretizationErrorConstE_def {H : Type*} [NormedAddCommGroup H] (C₀ : ℝ) (d M p : ℕ)
    (Lk LF Lθ Zbar : ℝ) (Ψ : Fin p → H) (Kinv : Matrix (Fin p) (Fin p) ℝ) :
    discretizationErrorConstE C₀ d M p Lk LF Lθ Zbar Ψ Kinv =
      C₀ * Real.sqrt (d * M) * (p : ℝ) * Lk * LF * Lθ * Zbar *
        liftedFeatureRkhsNorm Ψ * ‖Kinv‖ := by rfl

/-- Total discretization error constant $R_{\mathrm{se}} := R_s + R_e$ (`main.tex:1011`). -/
noncomputable def totalDiscretizationErrorConst {H : Type*} [NormedAddCommGroup H] (C₀ C₁ : ℝ)
    (d M p : ℕ) (Lk LF Lθ Zbar : ℝ) (Ψ : Fin p → H) (Kinv : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  discretizationErrorConstS C₁ LF Lθ Ψ + discretizationErrorConstE C₀ d M p Lk LF Lθ Zbar Ψ Kinv

theorem totalDiscretizationErrorConst_def {H : Type*} [NormedAddCommGroup H] (C₀ C₁ : ℝ)
    (d M p : ℕ) (Lk LF Lθ Zbar : ℝ) (Ψ : Fin p → H) (Kinv : Matrix (Fin p) (Fin p) ℝ) :
    totalDiscretizationErrorConst C₀ C₁ d M p Lk LF Lθ Zbar Ψ Kinv =
      discretizationErrorConstS C₁ LF Lθ Ψ +
        discretizationErrorConstE C₀ d M p Lk LF Lθ Zbar Ψ Kinv := by rfl

/-- Kernel interpolation Lipschitz coefficient
$B_{\mathds{X}} := C_1\,(L_F + \sqrt{p}\,C_0\,\|K_{\mathds{X}}^{-1}\|\,
\|\boldsymbol{\Psi}\|_{\mathcal{H}})$ (Eq. (22c), `main.tex:1016, 1405`). -/
noncomputable def interpolationCoeffConst {H : Type*} [NormedAddCommGroup H] (C₀ C₁ LF : ℝ)
    (p : ℕ) (Ψ : Fin p → H) (Kinv : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  C₁ * (LF + Real.sqrt p * C₀ * ‖Kinv‖ * liftedFeatureRkhsNorm Ψ)

theorem interpolationCoeffConst_def {H : Type*} [NormedAddCommGroup H] (C₀ C₁ LF : ℝ) (p : ℕ)
    (Ψ : Fin p → H) (Kinv : Matrix (Fin p) (Fin p) ℝ) :
    interpolationCoeffConst C₀ C₁ LF p Ψ Kinv =
      C₁ * (LF + Real.sqrt p * C₀ * ‖Kinv‖ * liftedFeatureRkhsNorm Ψ) := by rfl

/-- Kernel interpolation error constant
$R_i := B_{\mathds{X}}\,\|\boldsymbol{\Psi}\|_{\mathcal{H}}$ (Eq. (22b), `main.tex:1015`). -/
noncomputable def interpolationErrorConst {H : Type*} [NormedAddCommGroup H] (C₀ C₁ LF : ℝ)
    (p : ℕ) (Ψ : Fin p → H) (Kinv : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  interpolationCoeffConst C₀ C₁ LF p Ψ Kinv * liftedFeatureRkhsNorm Ψ

theorem interpolationErrorConst_def {H : Type*} [NormedAddCommGroup H] (C₀ C₁ LF : ℝ) (p : ℕ)
    (Ψ : Fin p → H) (Kinv : Matrix (Fin p) (Fin p) ℝ) :
    interpolationErrorConst C₀ C₁ LF p Ψ Kinv =
      interpolationCoeffConst C₀ C₁ LF p Ψ Kinv * liftedFeatureRkhsNorm Ψ := by rfl

/-- Local regression error constant
$R_d := C_0\,\sqrt{d}\,p\,L_{\mathrm{k}}\,\bar{Z}\,\frac{D_F}{2}\,
\|\boldsymbol{\Psi}\|_{\mathcal{H}}\,\|K_{\mathds{X}}^{-1}\|$ (Eq. (22d), `main.tex:1017`). -/
noncomputable def regressionErrorConst {H : Type*} [NormedAddCommGroup H] (C₀ : ℝ) (d p : ℕ)
    (Lk Zbar DF : ℝ) (Ψ : Fin p → H) (Kinv : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  C₀ * Real.sqrt d * (p : ℝ) * Lk * Zbar * (DF / 2) * liftedFeatureRkhsNorm Ψ * ‖Kinv‖

theorem regressionErrorConst_def {H : Type*} [NormedAddCommGroup H] (C₀ : ℝ) (d p : ℕ)
    (Lk Zbar DF : ℝ) (Ψ : Fin p → H) (Kinv : Matrix (Fin p) (Fin p) ℝ) :
    regressionErrorConst C₀ d p Lk Zbar DF Ψ Kinv =
      C₀ * Real.sqrt d * (p : ℝ) * Lk * Zbar * (DF / 2) *
        liftedFeatureRkhsNorm Ψ * ‖Kinv‖ := by rfl

/-! ### 3. Surrogate Residual Vector and Three-Term Decomposition (Eqs. (20) & (26)) -/

/-- Lifted surrogate residual vector
$\mathbf{r}_\phi := \boldsymbol{\Psi}(z^+) - \mathbf{A}\boldsymbol{\Psi}(z) \in \mathbb{R}^p$
(Eq. (20), `main.tex:1004`). -/
noncomputable def surrogateResidualVec (τd : ℝ) (M n : ℕ) {p : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    (F : HistorySpace τd n → HistorySpace τd n) (Ψ : Fin p → DiscretizedSpace M n → ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (φ : HistorySpace τd n) : EuclideanSpace ℝ (Fin p) :=
  liftedFeatureVec Ψ (exactDiscretizedStep τd M n hτ hM F φ) -
    WithLp.toLp 2 (A.mulVec (liftedFeatureVec Ψ (samplingCLM τd M n hτ hM φ)).ofLp)

theorem surrogateResidualVec_def (τd : ℝ) (M n : ℕ) {p : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    (F : HistorySpace τd n → HistorySpace τd n) (Ψ : Fin p → DiscretizedSpace M n → ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (φ : HistorySpace τd n) :
    surrogateResidualVec τd M n hτ hM F Ψ A φ =
      liftedFeatureVec Ψ (exactDiscretizedStep τd M n hτ hM F φ) -
        WithLp.toLp 2 (A.mulVec (liftedFeatureVec Ψ (samplingCLM τd M n hτ hM φ)).ofLp) := by
  rfl

/-- **Eq. (20) (`\label{eq:surr}`, `main.tex:1004`)**:
$\boldsymbol{\Psi}(z^+) = \mathbf{A}\boldsymbol{\Psi}(z) + \mathbf{r}_\phi$. -/
theorem liftedFeatureVec_exactDiscretizedStep_eq_add_surrogateResidualVec (τd : ℝ) (M n : ℕ)
    {p : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M) (F : HistorySpace τd n → HistorySpace τd n)
    (Ψ : Fin p → DiscretizedSpace M n → ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (φ : HistorySpace τd n) :
    liftedFeatureVec Ψ (exactDiscretizedStep τd M n hτ hM F φ) =
      WithLp.toLp 2 (A.mulVec (liftedFeatureVec Ψ (samplingCLM τd M n hτ hM φ)).ofLp) +
        surrogateResidualVec τd M n hτ hM F Ψ A φ := by
  rw [surrogateResidualVec_def]; exact (add_sub_cancel _ _).symm

/-- **Eq. (26) (`\label{eq:err_decomp}`, `main.tex:1383–1389`)**: Three-term decomposition of
$\mathbf{r}_\phi = \boldsymbol{\Psi}(z^+) - \mathbf{A}\boldsymbol{\Psi}(z)$. -/
theorem surrogateResidualVec_eq_three_term_sum (τd : ℝ) (M n : ℕ) {p : ℕ} (hτ : 0 < τd)
    (hM : 2 ≤ M) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ] (F : HistorySpace τd n → HistorySpace τd n)
    (zCenter : Fin p → DiscretizedSpace M n) (Kinv A : Matrix (Fin p) (Fin p) ℝ) (Ψ : Fin p → H)
    (φ : HistorySpace τd n) :
    let z := samplingCLM τd M n hτ hM φ
    surrogateResidualVec τd M n hτ hM F (fun ℓ ζ ↦ Ψ ℓ ζ) A φ =
      (sampledLiftedFeatureVec τd M n hτ hM (fun ℓ ζ ↦ Ψ ℓ ζ) (F φ) -
        sampledLiftedFeatureVec τd M n hτ hM (fun ℓ ζ ↦ Ψ ℓ ζ) (F (projectionCLM τd M n hτ hM φ))) +
      (liftedFeatureVec (fun ℓ ζ ↦ Ψ ℓ ζ) (inducedFlow τd M n hτ hM F z) -
        nodalProjectedKoopmanVec τd M n hτ hM H F zCenter Kinv Ψ z) +
      (nodalProjectedKoopmanVec τd M n hτ hM H F zCenter Kinv Ψ z -
        WithLp.toLp 2 (A.mulVec (liftedFeatureVec (fun ℓ ζ ↦ Ψ ℓ ζ) z).ofLp)) := by
  intro z
  have hleft : liftedFeatureVec (fun ℓ ζ ↦ Ψ ℓ ζ) (exactDiscretizedStep τd M n hτ hM F φ) =
      sampledLiftedFeatureVec τd M n hτ hM (fun ℓ ζ ↦ Ψ ℓ ζ) (F φ) := by
    ext ℓ; simp [exactDiscretizedStep_def]
  have hmid : sampledLiftedFeatureVec τd M n hτ hM (fun ℓ ζ ↦ Ψ ℓ ζ)
        (F (projectionCLM τd M n hτ hM φ)) =
      liftedFeatureVec (fun ℓ ζ ↦ Ψ ℓ ζ) (inducedFlow τd M n hτ hM F z) := by
    ext ℓ; simp only [sampledLiftedFeatureVec_apply, liftedFeatureVec_apply,
      inducedFlow_samplingCLM_apply, z]
  rw [surrogateResidualVec_def, hleft, hmid]; abel

private lemma norm_surrogateResidualVec_le_add_three {τd : ℝ} {M n p : ℕ} (hτ : 0 < τd)
    (hM : 2 ≤ M) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ] (F : HistorySpace τd n → HistorySpace τd n)
    (zCenter : Fin p → DiscretizedSpace M n) (Kinv A : Matrix (Fin p) (Fin p) ℝ) (Ψ : Fin p → H)
    (φ : HistorySpace τd n) {b₁ b₂ b₃ : ℝ}
    (h1 : ‖sampledLiftedFeatureVec τd M n hτ hM (fun ℓ ζ ↦ Ψ ℓ ζ) (F φ) -
      sampledLiftedFeatureVec τd M n hτ hM (fun ℓ ζ ↦ Ψ ℓ ζ)
        (F (projectionCLM τd M n hτ hM φ))‖ ≤ b₁)
    (h2 : ‖liftedFeatureVec (fun ℓ ζ ↦ Ψ ℓ ζ) (inducedFlow τd M n hτ hM F
        (samplingCLM τd M n hτ hM φ)) -
      nodalProjectedKoopmanVec τd M n hτ hM H F zCenter Kinv Ψ (samplingCLM τd M n hτ hM φ)‖ ≤ b₂)
    (h3 : ‖nodalProjectedKoopmanVec τd M n hτ hM H F zCenter Kinv Ψ (samplingCLM τd M n hτ hM φ) -
      WithLp.toLp 2 (A.mulVec (fun m ↦ Ψ m (samplingCLM τd M n hτ hM φ)))‖ ≤ b₃) :
    ‖surrogateResidualVec τd M n hτ hM F (fun ℓ ζ ↦ Ψ ℓ ζ) A φ‖ ≤ b₁ + b₂ + b₃ := by
  have hvec : (liftedFeatureVec (fun ℓ ζ ↦ Ψ ℓ ζ) (samplingCLM τd M n hτ hM φ)).ofLp =
      fun m ↦ Ψ m (samplingCLM τd M n hτ hM φ) := by ext m; simp [liftedFeatureVec_apply]
  rw [surrogateResidualVec_eq_three_term_sum τd M n hτ hM H F zCenter Kinv A Ψ φ, hvec]
  exact norm_add₃_le.trans (add_le_add (add_le_add h1 h2) h3)

/-! ### 4. Component Error Bounds (`main.tex:1426–1503`) -/

/-- **Eq. (29) (`\label{eq: fin_err}`, `main.tex:1426–1429`)**:
$\|(\mathbf{A}^\star - \mathbf{A})\boldsymbol{\Psi}(z)\| \le
C_0\,\|\boldsymbol{\Psi}\|_{\mathcal{H}}\,\|\Delta_K\|\,\|K_{\mathds{X}}^{-1}\|$. -/
theorem norm_exactSurrogate_sub_dataSurrogate_mulVec_le {τd : ℝ} {M n p : ℕ} {γ Lθ C₀ C₁ : ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ] (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H)
    (k : DiscretizedSpace M n → DiscretizedSpace M n → ℝ)
    (zCenter yExact Fhat : Fin p → DiscretizedSpace M n) (Kinv : Matrix (Fin p) (Fin p) ℝ)
    (Ψ : Fin p → H) {z : DiscretizedSpace M n} (hz : z ∈ discretizedDomain τd M n γ Lθ) :
    ‖(WithLp.toLp 2 ((exactSurrogateMatrix k zCenter yExact Kinv).mulVec (fun m ↦ Ψ m z)) :
          EuclideanSpace ℝ (Fin p)) -
        WithLp.toLp 2 ((dataSurrogateMatrix k zCenter Fhat Kinv).mulVec (fun m ↦ Ψ m z))‖ ≤
      C₀ * liftedFeatureRkhsNorm Ψ * ‖kernelPerturbationMatrix k zCenter yExact Fhat‖ * ‖Kinv‖ := by
  have hvec : (liftedFeatureVec (fun m ζ ↦ Ψ m ζ) z).ofLp = fun m ↦ Ψ m z := by
    ext m; simp [liftedFeatureVec_apply]
  have hsub : (WithLp.toLp 2 ((exactSurrogateMatrix k zCenter yExact Kinv).mulVec (fun m ↦ Ψ m z)) :
          EuclideanSpace ℝ (Fin p)) -
        WithLp.toLp 2 ((dataSurrogateMatrix k zCenter Fhat Kinv).mulVec (fun m ↦ Ψ m z)) =
      WithLp.toLp 2 (((kernelPerturbationMatrix k zCenter yExact Fhat * Kinv).mulVec
        (liftedFeatureVec (fun m ζ ↦ Ψ m ζ) z).ofLp)) := by
    ext ℓ; change (exactSurrogateMatrix k zCenter yExact Kinv).mulVec (fun m ↦ Ψ m z) ℓ -
        (dataSurrogateMatrix k zCenter Fhat Kinv).mulVec (fun m ↦ Ψ m z) ℓ =
      (kernelPerturbationMatrix k zCenter yExact Fhat * Kinv).mulVec
        (liftedFeatureVec (fun m ζ ↦ Ψ m ζ) z).ofLp ℓ
    rw [hvec, ← Pi.sub_apply, ← Matrix.sub_mulVec, exactSurrogateMatrix_sub_dataSurrogateMatrix,
      kernelPerturbationMatrix_def]
  rw [hsub]
  refine (norm_toLp_mulVec_le_l2_opNorm _ _).trans ?_
  refine (mul_le_mul (Matrix.l2_opNorm_mul _ _) (norm_liftedFeatureVec_le hK Ψ hz) (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq ?_; ring

private lemma norm_nodalProjectedKoopmanVec_sub_dataSurrogate_of_opNorm {τd : ℝ} {M n p : ℕ}
    (hτ : 0 < τd) (hM : 2 ≤ M) {γ Lθ C₀ C₁ ε : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (DiscretizedSpace M n) ℝ]
    (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H)
    (F : HistorySpace τd n → HistorySpace τd n) (zCenter Fhat : Fin p → DiscretizedSpace M n)
    (Kinv : Matrix (Fin p) (Fin p) ℝ) (hKsymm : Kinv.IsSymm) {z : DiscretizedSpace M n}
    (hz : z ∈ discretizedDomain τd M n γ Lθ)
    (hΔK : ‖kernelPerturbationMatrix (fun x y ↦ RKHS.kernel H y x 1) zCenter
      (fun r ↦ inducedFlow τd M n hτ hM F (zCenter r)) Fhat‖ ≤ ε) :
    let k := fun x y ↦ RKHS.kernel H y x 1; let Ψ := fun ℓ ↦ RKHS.kerFun H (zCenter ℓ) 1
    ‖nodalProjectedKoopmanVec τd M n hτ hM H F zCenter Kinv Ψ z -
        WithLp.toLp 2 ((dataSurrogateMatrix k zCenter Fhat Kinv).mulVec (fun m ↦ Ψ m z))‖ ≤
      C₀ * liftedFeatureRkhsNorm Ψ * ε * ‖Kinv‖ := by
  intro k Ψ
  rw [nodalProjection_inducedKoopman_eq_exactSurrogateMatrix_mulVec τd M n hτ hM H F zCenter
    Kinv hKsymm z]
  exact (norm_exactSurrogate_sub_dataSurrogate_mulVec_le hK k zCenter
    (fun ℓ ↦ inducedFlow τd M n hτ hM F (zCenter ℓ)) Fhat Kinv Ψ hz).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔK
      (mul_nonneg hK.C₀_pos.le (liftedFeatureRkhsNorm_nonneg Ψ))) (norm_nonneg Kinv))

/-- **Eq. (39) (`\label{eq:rd}`, `main.tex:1488–1492`)**:
$\|\mathcal{I}_{\mathds{X}} \tilde{\mathcal{K}}\boldsymbol{\Psi}(z) -
\mathbf{A}\boldsymbol{\Psi}(z)\| \le R_d\,\rho^2 + R_e\,\delta(M)$. -/
theorem norm_nodalProjectedKoopmanVec_sub_dataSurrogate_generalTraining_le {τd : ℝ} {M n p d : ℕ}
    (hτ : 0 < τd) (hM : 2 ≤ M) {γ Lθ LF DbarF ρ Lk C₀ C₁ : ℝ} (hLθ : 0 ≤ Lθ) (hLk : 0 ≤ Lk)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ] (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H)
    {F : HistorySpace τd n → HistorySpace τd n} (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F)
    {zCenter : Fin p → DiscretizedSpace M n} {φNbr : Fin p → Fin d → HistorySpace τd n}
    (hφNbr : ∀ ℓ : Fin p, ∀ j : Fin d, φNbr ℓ j ∈ operationalDomain τd n γ Lθ)
    (hDesign : HasValidLocalDesign τd M n p d γ Lθ ρ zCenter
      (fun ℓ j ↦ samplingCLM τd M n hτ hM (φNbr ℓ j)))
    (Kinv : Matrix (Fin p) (Fin p) ℝ) (hKsymm : Kinv.IsSymm)
    (hkLip : ∀ ζ ∈ discretizedDomain τd M n γ Lθ, ∀ y₁ y₂ : DiscretizedSpace M n,
      |RKHS.kernel H y₁ ζ 1 - RKHS.kernel H y₂ ζ 1| ≤ Lk * ‖y₁ - y₂‖)
    {z : DiscretizedSpace M n} (hz : z ∈ discretizedDomain τd M n γ Lθ) :
    let k := fun x y ↦ RKHS.kernel H y x 1; let Ψ := fun ℓ ↦ RKHS.kerFun H (zCenter ℓ) 1
    let zNbr := fun ℓ j ↦ samplingCLM τd M n hτ hM (φNbr ℓ j)
    let Fhat := fun ℓ ↦ estimatedLocalFlow (zCenter ℓ) (zNbr ℓ)
      (fun j ↦ exactDiscretizedStep τd M n hτ hM F (φNbr ℓ j))
    let Zbar := maxDesignPinvNorm zCenter zNbr
    ‖nodalProjectedKoopmanVec τd M n hτ hM H F zCenter Kinv Ψ z -
        WithLp.toLp 2 ((dataSurrogateMatrix k zCenter Fhat Kinv).mulVec (fun m ↦ Ψ m z))‖ ≤
      regressionErrorConst C₀ d p Lk Zbar (inducedFlowHessianBound M DbarF) Ψ Kinv * ρ ^ 2 +
        discretizationErrorConstE C₀ d M p Lk LF Lθ Zbar Ψ Kinv * gridSpacing τd M := by
  intro k Ψ zNbr Fhat Zbar
  refine (norm_nodalProjectedKoopmanVec_sub_dataSurrogate_of_opNorm hτ hM hK F zCenter Fhat Kinv
    hKsymm hz (l2_opNorm_kernelPerturbationMatrix_generalTraining_le (k := k) hτ hM hLθ hLk hF
      hφNbr hDesign hkLip)).trans_eq ?_
  rw [regressionErrorConst_def, discretizationErrorConstE_def, Real.sqrt_mul (Nat.cast_nonneg d)]
  ring

/-- Exact-induced specialization of `\label{eq:rd}` (`main.tex:1488–1492`):
$\|\mathcal{I}_{\mathds{X}} \tilde{\mathcal{K}}\boldsymbol{\Psi}(z) -
\mathbf{A}\boldsymbol{\Psi}(z)\| \le R_d\,\rho^2$. -/
theorem norm_nodalProjectedKoopmanVec_sub_dataSurrogate_le {τd : ℝ} {M n p d : ℕ}
    (hτ : 0 < τd) (hM : 2 ≤ M) {γ Lθ LF DbarF ρ Lk C₀ C₁ : ℝ} (hLk : 0 ≤ Lk)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ] (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H)
    {F : HistorySpace τd n → HistorySpace τd n} (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F)
    {zCenter : Fin p → DiscretizedSpace M n} {zNbr zSucc : Fin p → Fin d → DiscretizedSpace M n}
    (hDesign : HasValidLocalDesign τd M n p d γ Lθ ρ zCenter zNbr)
    (hSucc : ∀ ℓ : Fin p, ∀ j : Fin d, zSucc ℓ j = inducedFlow τd M n hτ hM F (zNbr ℓ j))
    (Kinv : Matrix (Fin p) (Fin p) ℝ) (hKsymm : Kinv.IsSymm)
    (hkLip : ∀ ζ ∈ discretizedDomain τd M n γ Lθ, ∀ y₁ y₂ : DiscretizedSpace M n,
      |RKHS.kernel H y₁ ζ 1 - RKHS.kernel H y₂ ζ 1| ≤ Lk * ‖y₁ - y₂‖)
    {z : DiscretizedSpace M n} (hz : z ∈ discretizedDomain τd M n γ Lθ) :
    let k := fun x y ↦ RKHS.kernel H y x 1; let Ψ := fun ℓ ↦ RKHS.kerFun H (zCenter ℓ) 1
    let Fhat := fun ℓ ↦ estimatedLocalFlow (zCenter ℓ) (zNbr ℓ) (zSucc ℓ)
    let Zbar := maxDesignPinvNorm zCenter zNbr
    ‖nodalProjectedKoopmanVec τd M n hτ hM H F zCenter Kinv Ψ z -
        WithLp.toLp 2 ((dataSurrogateMatrix k zCenter Fhat Kinv).mulVec (fun m ↦ Ψ m z))‖ ≤
      regressionErrorConst C₀ d p Lk Zbar (inducedFlowHessianBound M DbarF) Ψ Kinv * ρ ^ 2 := by
  intro k Ψ Fhat Zbar
  refine (norm_nodalProjectedKoopmanVec_sub_dataSurrogate_of_opNorm hτ hM hK F zCenter Fhat Kinv
    hKsymm hz (l2_opNorm_kernelPerturbationMatrix_le (k := k) hτ hM hLk hF hDesign hSucc
      hkLip)).trans_eq ?_
  rw [regressionErrorConst_def]; ring

/-- **Eq. (40) (`\label{eq:rs}`, `main.tex:1494–1503`)**: for any $\phi \in W$,
$\|\widehat{\boldsymbol{\Psi}}(F(\phi)) - \widehat{\boldsymbol{\Psi}}(F(\mathcal{P}(\phi)))\| \le
R_s\,\delta(M)$. -/
theorem norm_sampledLiftedFeatureVec_sub_comp_projectionCLM_le {τd : ℝ} {M n p : ℕ}
    (hτ : 0 < τd) (hM : 2 ≤ M) {γ Lθ LF DbarF C₀ C₁ : ℝ} (hLθ : 0 ≤ Lθ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ] (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H)
    {F : HistorySpace τd n → HistorySpace τd n} (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F)
    (Ψ : Fin p → H) {φ : HistorySpace τd n} (hφ : φ ∈ operationalDomain τd n γ Lθ) :
    ‖sampledLiftedFeatureVec τd M n hτ hM (fun ℓ ζ ↦ Ψ ℓ ζ) (F φ) -
        sampledLiftedFeatureVec τd M n hτ hM (fun ℓ ζ ↦ Ψ ℓ ζ)
          (F (projectionCLM τd M n hτ hM φ))‖ ≤
      discretizationErrorConstS C₁ LF Lθ Ψ * gridSpacing τd M := by
  have hPφ := projectionCLM_mem_operationalDomain hτ hM hφ
  have hQFφ := samplingCLM_mem_discretizedDomain hτ hM (hF.mapsTo hφ)
  have hQFPφ := samplingCLM_mem_discretizedDomain hτ hM (hF.mapsTo hPφ)
  have hδ0 := (gridSpacing_pos hτ hM).le; have hC₁ := hK.C₁_pos.le; have hLF := hF.LF_pos.le
  have hcomp : ∀ ℓ : Fin p,
      |(sampledLiftedFeatureVec τd M n hτ hM (fun ℓ ζ ↦ Ψ ℓ ζ) (F φ) -
          sampledLiftedFeatureVec τd M n hτ hM (fun ℓ ζ ↦ Ψ ℓ ζ)
            (F (projectionCLM τd M n hτ hM φ))) ℓ| ≤
        (C₁ * LF * Lθ * gridSpacing τd M) * ‖Ψ ℓ‖ := fun ℓ ↦ by
    rw [PiLp.sub_apply, sampledLiftedFeatureVec_apply, sampledLiftedFeatureVec_apply]
    calc |Ψ ℓ (samplingCLM τd M n hτ hM (F φ)) -
            Ψ ℓ (samplingCLM τd M n hτ hM (F (projectionCLM τd M n hτ hM φ)))|
        ≤ C₁ * ‖Ψ ℓ‖ * blockSupNorm (samplingCLM τd M n hτ hM (F φ) -
            samplingCLM τd M n hτ hM (F (projectionCLM τd M n hτ hM φ))) :=
          abs_rkhs_sub_le_C₁_mul_norm_mul_blockSupNorm hK (Ψ ℓ) hQFφ hQFPφ
      _ ≤ C₁ * ‖Ψ ℓ‖ * ‖F φ - F (projectionCLM τd M n hτ hM φ)‖ := by
          rw [← map_sub]; exact mul_le_mul_of_nonneg_left
            (blockSupNorm_samplingCLM_le τd M n hτ hM _) (mul_nonneg hC₁ (norm_nonneg (Ψ ℓ)))
      _ ≤ C₁ * ‖Ψ ℓ‖ * (LF * (Lθ * gridSpacing τd M)) := mul_le_mul_of_nonneg_left
            ((hF.lipschitzOn φ hφ (projectionCLM τd M n hτ hM φ) hPφ).trans
              (mul_le_mul_of_nonneg_left (norm_sub_projectionCLM_le hτ hM hLθ hφ) hLF))
            (mul_nonneg hC₁ (norm_nonneg (Ψ ℓ)))
      _ = _ := by ring
  refine (norm_vec_le_mul_liftedFeatureRkhsNorm Ψ (by positivity) hcomp).trans_eq ?_
  rw [discretizationErrorConstS_def]; ring

/-! ### 5. Theorem 1 (`\label{thm1}`, Eqs. (20)–(22)) -/

private lemma collocation_inv_spec {M n p : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (DiscretizedSpace M n) ℝ]
    {zCenter : Fin p → DiscretizedSpace M n}
    (hKunit : IsUnit (kernelMatrix (fun x y ↦ RKHS.kernel H y x 1) zCenter)) :
    let k := fun x y ↦ RKHS.kernel H y x 1; let Kinv := (kernelMatrix k zCenter)⁻¹
    kernelMatrix k zCenter * Kinv = 1 ∧ Kinv.IsSymm := by
  intro k Kinv
  refine ⟨Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hKunit), ?_⟩
  have hKeq : kernelMatrix k zCenter = RKHS.collocationMatrix H zCenter := by
    ext i j; rw [kernelMatrix_apply, RKHS.collocationMatrix_apply]
  change (kernelMatrix k zCenter)⁻¹.IsSymm; rw [hKeq]; exact isSymm_inv_collocationMatrix zCenter

private lemma norm_fillDistance_interp_le {τd : ℝ} {M n p : ℕ} [NeZero p] (hτ : 0 < τd)
    (hM : 2 ≤ M) {γ Lθ LF DbarF C₀ C₁ : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (DiscretizedSpace M n) ℝ]
    (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H)
    {F : HistorySpace τd n → HistorySpace τd n} (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F)
    {zCenter : Fin p → DiscretizedSpace M n} (hzC : ∀ ℓ, zCenter ℓ ∈ discretizedDomain τd M n γ Lθ)
    (Kinv : Matrix (Fin p) (Fin p) ℝ)
    (hKinv : kernelMatrix (fun x y ↦ RKHS.kernel H y x 1) zCenter * Kinv = 1)
    {z : DiscretizedSpace M n} (hz : z ∈ discretizedDomain τd M n γ Lθ) :
    let Ψ := fun ℓ ↦ RKHS.kerFun H (zCenter ℓ) 1
    ‖liftedFeatureVec (fun ℓ ζ ↦ Ψ ℓ ζ) (inducedFlow τd M n hτ hM F z) -
        nodalProjectedKoopmanVec τd M n hτ hM H F zCenter Kinv Ψ z‖ ≤
      interpolationErrorConst C₀ C₁ LF p Ψ Kinv * centerFillDistance τd M n p γ Lθ zCenter := by
  have h := norm_inducedKoopman_sub_nodalProjectedKoopmanVec_le_fillDistance hτ hM hK hF Kinv
    hzC hKinv hz
  dsimp only at h ⊢; rwa [← interpolationCoeffConst_def, ← interpolationErrorConst_def] at h

/-- **Theorem 1 (Core Form, Eqs. (20)–(22), `main.tex:1001–1027`)**:
$\|\mathbf{r}_\phi\| \le R_{\mathrm{se}}\,\delta(M) + R_i\,h_{\mathds{X}} + R_d\,\rho^2$. -/
theorem norm_surrogateResidualVec_le_of_mapsTo {τd : ℝ} {M n p d : ℕ} [NeZero p]
    (hτ : 0 < τd) (hM : 2 ≤ M) {γ Lθ LF DbarF ρ Lk C₀ C₁ : ℝ} (hLθ : 0 ≤ Lθ) (hLk : 0 ≤ Lk)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ] (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H)
    {F : HistorySpace τd n → HistorySpace τd n} (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F)
    {zCenter : Fin p → DiscretizedSpace M n} {φNbr : Fin p → Fin d → HistorySpace τd n}
    (hφNbr : ∀ ℓ : Fin p, ∀ j : Fin d, φNbr ℓ j ∈ operationalDomain τd n γ Lθ)
    (hDesign : HasValidLocalDesign τd M n p d γ Lθ ρ zCenter
      (fun ℓ j ↦ samplingCLM τd M n hτ hM (φNbr ℓ j)))
    (hKunit : IsUnit (kernelMatrix (fun x y ↦ RKHS.kernel H y x 1) zCenter))
    (hkLip : ∀ ζ ∈ discretizedDomain τd M n γ Lθ, ∀ y₁ y₂ : DiscretizedSpace M n,
      |RKHS.kernel H y₁ ζ 1 - RKHS.kernel H y₂ ζ 1| ≤ Lk * ‖y₁ - y₂‖)
    {φ : HistorySpace τd n} (hφ : φ ∈ operationalDomain τd n γ Lθ) :
    let k := fun x y ↦ RKHS.kernel H y x 1; let Ψ := fun ℓ ↦ RKHS.kerFun H (zCenter ℓ) 1
    let zNbr := fun ℓ j ↦ samplingCLM τd M n hτ hM (φNbr ℓ j)
    let Fhat := fun ℓ ↦ estimatedLocalFlow (zCenter ℓ) (zNbr ℓ)
      (fun j ↦ exactDiscretizedStep τd M n hτ hM F (φNbr ℓ j))
    let Kinv := (kernelMatrix k zCenter)⁻¹; let Zbar := maxDesignPinvNorm zCenter zNbr
    ‖surrogateResidualVec τd M n hτ hM F (fun ℓ ζ ↦ Ψ ℓ ζ)
        (dataSurrogateMatrix k zCenter Fhat Kinv) φ‖ ≤
      totalDiscretizationErrorConst C₀ C₁ d M p Lk LF Lθ Zbar Ψ Kinv * gridSpacing τd M +
        interpolationErrorConst C₀ C₁ LF p Ψ Kinv * centerFillDistance τd M n p γ Lθ zCenter +
        regressionErrorConst C₀ d p Lk Zbar (inducedFlowHessianBound M DbarF) Ψ Kinv * ρ ^ 2 := by
  intro k Ψ zNbr Fhat Kinv Zbar
  have hz := samplingCLM_mem_discretizedDomain hτ hM hφ
  obtain ⟨hKinv, hKsymm⟩ := collocation_inv_spec hKunit
  have h1 := norm_sampledLiftedFeatureVec_sub_comp_projectionCLM_le hτ hM hLθ hK hF Ψ hφ
  have h2 := norm_fillDistance_interp_le hτ hM hK hF hDesign.centers_mem Kinv hKinv hz
  have h3 := norm_nodalProjectedKoopmanVec_sub_dataSurrogate_generalTraining_le hτ hM hLθ hLk hK
    hF hφNbr hDesign Kinv hKsymm hkLip hz
  dsimp only at h2 h3
  refine (norm_surrogateResidualVec_le_add_three hτ hM F zCenter Kinv _ Ψ φ h1 h2 h3).trans ?_
  rw [totalDiscretizationErrorConst_def]; linarith

/-- **Theorem 1 (`\label{thm1}`, Eqs. (20)–(22), `main.tex:1001–1027`)**:
Under Assumptions 1, 2, and 3, for any $\phi \in W$,
$\|\mathbf{r}_\phi\| \le R_{\mathrm{se}}\,\delta(M) + R_i\,h_{\mathds{X}} + R_d\,\rho^2$
with $R_{\mathrm{se}} = R_s + R_e$. -/
theorem norm_surrogateResidualVec_le {τd : ℝ} {M n p d : ℕ} [NeZero p] (hM : 2 ≤ M)
    {Ω : Set (HistorySpace τd n)} {γ Lθ tf tW Δ LF DbarF ρ Lk C₀ C₁ : ℝ} (hLk : 0 ≤ Lk)
    {Φ : ℝ → HistorySpace τd n → HistorySpace τd n} (hΦ : IsForwardInvariantSemiflow Ω γ Lθ tf tW Φ)
    (hΔ : Δ ∈ Set.Ioc 0 tf) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (DiscretizedSpace M n) ℝ]
    (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H)
    {F : HistorySpace τd n → HistorySpace τd n} (hF_eq : F = Φ Δ)
    (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F)
    {zCenter : Fin p → DiscretizedSpace M n} {φNbr : Fin p → Fin d → HistorySpace τd n}
    (hφNbr : ∀ ℓ : Fin p, ∀ j : Fin d, φNbr ℓ j ∈ operationalDomain τd n γ Lθ)
    (hDesign : HasValidLocalDesign τd M n p d γ Lθ ρ zCenter
      (fun ℓ j ↦ samplingCLM τd M n hΦ.τd_pos hM (φNbr ℓ j)))
    (hKunit : IsUnit (kernelMatrix (fun x y ↦ RKHS.kernel H y x 1) zCenter))
    (hkLip : ∀ ζ ∈ discretizedDomain τd M n γ Lθ, ∀ y₁ y₂ : DiscretizedSpace M n,
      |RKHS.kernel H y₁ ζ 1 - RKHS.kernel H y₂ ζ 1| ≤ Lk * ‖y₁ - y₂‖)
    {φ : HistorySpace τd n} (hφ : φ ∈ operationalDomain τd n γ Lθ) :
    let k := fun x y ↦ RKHS.kernel H y x 1; let Ψ := fun ℓ ↦ RKHS.kerFun H (zCenter ℓ) 1
    let zNbr := fun ℓ j ↦ samplingCLM τd M n hΦ.τd_pos hM (φNbr ℓ j)
    let Fhat := fun ℓ ↦ estimatedLocalFlow (zCenter ℓ) (zNbr ℓ)
      (fun j ↦ exactDiscretizedStep τd M n hΦ.τd_pos hM F (φNbr ℓ j))
    let Kinv := (kernelMatrix k zCenter)⁻¹; let Zbar := maxDesignPinvNorm zCenter zNbr
    ‖surrogateResidualVec τd M n hΦ.τd_pos hM F (fun ℓ ζ ↦ Ψ ℓ ζ)
        (dataSurrogateMatrix k zCenter Fhat Kinv) φ‖ ≤
      totalDiscretizationErrorConst C₀ C₁ d M p Lk LF Lθ Zbar Ψ Kinv * gridSpacing τd M +
        interpolationErrorConst C₀ C₁ LF p Ψ Kinv * centerFillDistance τd M n p γ Lθ zCenter +
        regressionErrorConst C₀ d p Lk Zbar (inducedFlowHessianBound M DbarF) Ψ Kinv * ρ ^ 2 :=
  norm_surrogateResidualVec_le_of_mapsTo hΦ.τd_pos hM hΦ.Lθ_pos.le hLk hK
    { hF with mapsTo := hF_eq ▸ hΦ.mapsTo_step ⟨hΔ.1.le, hΔ.2⟩ } hφNbr hDesign hKunit hkLip hφ

/-- **Exact-induced special case of Theorem 1 (`\label{thm1}`, `main.tex:1001–1027`)**:
when $z_{\ell,j}^+ = \tilde{F}(z_{\ell,j})$ for all $\ell, j$ (so $R_e = 0$),
$\|\mathbf{r}_\phi\| \le R_s\,\delta(M) + R_i\,h_{\mathds{X}} + R_d\,\rho^2$. -/
theorem norm_surrogateResidualVec_exactInduced_le {τd : ℝ} {M n p d : ℕ} [NeZero p]
    (hτ : 0 < τd) (hM : 2 ≤ M) {γ Lθ LF DbarF ρ Lk C₀ C₁ : ℝ} (hLθ : 0 ≤ Lθ) (hLk : 0 ≤ Lk)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ] (hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H)
    {F : HistorySpace τd n → HistorySpace τd n} (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F)
    {zCenter : Fin p → DiscretizedSpace M n} {zNbr zSucc : Fin p → Fin d → DiscretizedSpace M n}
    (hDesign : HasValidLocalDesign τd M n p d γ Lθ ρ zCenter zNbr)
    (hSucc : ∀ ℓ : Fin p, ∀ j : Fin d, zSucc ℓ j = inducedFlow τd M n hτ hM F (zNbr ℓ j))
    (hKunit : IsUnit (kernelMatrix (fun x y ↦ RKHS.kernel H y x 1) zCenter))
    (hkLip : ∀ ζ ∈ discretizedDomain τd M n γ Lθ, ∀ y₁ y₂ : DiscretizedSpace M n,
      |RKHS.kernel H y₁ ζ 1 - RKHS.kernel H y₂ ζ 1| ≤ Lk * ‖y₁ - y₂‖)
    {φ : HistorySpace τd n} (hφ : φ ∈ operationalDomain τd n γ Lθ) :
    let k := fun x y ↦ RKHS.kernel H y x 1; let Ψ := fun ℓ ↦ RKHS.kerFun H (zCenter ℓ) 1
    let Fhat := fun ℓ ↦ estimatedLocalFlow (zCenter ℓ) (zNbr ℓ) (zSucc ℓ)
    let Kinv := (kernelMatrix k zCenter)⁻¹; let Zbar := maxDesignPinvNorm zCenter zNbr
    ‖surrogateResidualVec τd M n hτ hM F (fun ℓ ζ ↦ Ψ ℓ ζ)
        (dataSurrogateMatrix k zCenter Fhat Kinv) φ‖ ≤
      discretizationErrorConstS C₁ LF Lθ Ψ * gridSpacing τd M +
        interpolationErrorConst C₀ C₁ LF p Ψ Kinv * centerFillDistance τd M n p γ Lθ zCenter +
        regressionErrorConst C₀ d p Lk Zbar (inducedFlowHessianBound M DbarF) Ψ Kinv * ρ ^ 2 := by
  intro k Ψ Fhat Kinv Zbar
  have hz := samplingCLM_mem_discretizedDomain hτ hM hφ
  obtain ⟨hKinv, hKsymm⟩ := collocation_inv_spec hKunit
  have h1 := norm_sampledLiftedFeatureVec_sub_comp_projectionCLM_le hτ hM hLθ hK hF Ψ hφ
  have h2 := norm_fillDistance_interp_le hτ hM hK hF hDesign.centers_mem Kinv hKinv hz
  have h3 := norm_nodalProjectedKoopmanVec_sub_dataSurrogate_le hτ hM hLk hK hF hDesign hSucc
    Kinv hKsymm hkLip hz
  dsimp only at h2 h3
  exact norm_surrogateResidualVec_le_add_three hτ hM F zCenter Kinv _ Ψ φ h1 h2 h3

/-- **Theorem 1 specialized to `wendlandKernel1 M n` on `WendlandRKHS` (`\label{thm1}`,
`main.tex:621–627, 1001–1027`)**: explicit constants $C_0 = 1$,
$C_1 = \mathrm{wendlandLipConst}(M, n)$, and
$L_{\mathrm{k}} = \mathrm{wendlandKernelLipConst}(M, n)$. -/
theorem norm_surrogateResidualVec_wendlandKernel1_le {τd : ℝ} {M n p d : ℕ} [NeZero p]
    (hM : 2 ≤ M) (hn : 1 ≤ n) {Ω : Set (HistorySpace τd n)} {γ Lθ tf tW Δ LF DbarF ρ : ℝ}
    {Φ : ℝ → HistorySpace τd n → HistorySpace τd n} (hΦ : IsForwardInvariantSemiflow Ω γ Lθ tf tW Φ)
    (hΔ : Δ ∈ Set.Ioc 0 tf) {F : HistorySpace τd n → HistorySpace τd n} (hF_eq : F = Φ Δ)
    (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F) {zCenter : Fin p → DiscretizedSpace M n}
    {φNbr : Fin p → Fin d → HistorySpace τd n}
    (hφNbr : ∀ ℓ : Fin p, ∀ j : Fin d, φNbr ℓ j ∈ operationalDomain τd n γ Lθ)
    (hDesign : HasValidLocalDesign τd M n p d γ Lθ ρ zCenter
      (fun ℓ j ↦ samplingCLM τd M n hΦ.τd_pos hM (φNbr ℓ j)))
    {φ : HistorySpace τd n} (hφ : φ ∈ operationalDomain τd n γ Lθ) :
    let H := WendlandRKHS M n (Nat.le_of_succ_le hM) hn
    let Ψ : Fin p → H := fun ℓ ↦ RKHS.kerFun H (zCenter ℓ) 1
    let zNbr := fun ℓ j ↦ samplingCLM τd M n hΦ.τd_pos hM (φNbr ℓ j)
    let Fhat := fun ℓ ↦ estimatedLocalFlow (zCenter ℓ) (zNbr ℓ)
      (fun j ↦ exactDiscretizedStep τd M n hΦ.τd_pos hM F (φNbr ℓ j))
    let Kinv := (kernelMatrix (wendlandKernel1 M n) zCenter)⁻¹
    let Zbar := maxDesignPinvNorm zCenter zNbr
    ‖surrogateResidualVec τd M n hΦ.τd_pos hM F
        (fun ℓ ζ ↦ wendlandKernel1 M n (zCenter ℓ) ζ)
        (dataSurrogateMatrix (wendlandKernel1 M n) zCenter Fhat Kinv) φ‖ ≤
      totalDiscretizationErrorConst 1 (wendlandLipConst M n) d M p (wendlandKernelLipConst M n)
          LF Lθ Zbar Ψ Kinv * gridSpacing τd M +
        interpolationErrorConst 1 (wendlandLipConst M n) LF p Ψ Kinv *
          centerFillDistance τd M n p γ Lθ zCenter +
        regressionErrorConst 1 d p (wendlandKernelLipConst M n) Zbar
          (inducedFlowHessianBound M DbarF) Ψ Kinv * ρ ^ 2 := by
  intro H Ψ zNbr Fhat Kinv Zbar
  have hM₁ : 1 ≤ M := Nat.le_of_succ_le hM
  have hK : HasBoundedLipschitzKernelFeatures τd M n γ Lθ 1 (wendlandLipConst M n) H :=
    hasBoundedLipschitzKernelFeatures_wendlandKernel1 hM₁ (wendlandRKHS_kernel hM₁ hn)
  have hk_eq : (fun x y ↦ RKHS.kernel H y x 1) = wendlandKernel1 M n := by
    funext x y; rw [wendlandRKHS_kernel hM₁ hn, wendlandKernel1_comm]
  have hΨ_eq : (fun ℓ ζ ↦ Ψ ℓ ζ) = fun ℓ ζ ↦ wendlandKernel1 M n (zCenter ℓ) ζ := by
    funext ℓ ζ; dsimp [Ψ]; rw [RKHS.kerFun_apply, wendlandRKHS_kernel hM₁ hn, wendlandKernel1_comm]
  have hKunit : IsUnit (kernelMatrix (fun x y ↦ RKHS.kernel H y x 1) zCenter) := by
    rw [hk_eq]; exact isUnit_kernelMatrix_wendlandKernel1 hM₁ hn hDesign.centers_injective
  have hkLip : ∀ ζ ∈ discretizedDomain τd M n γ Lθ, ∀ y₁ y₂ : DiscretizedSpace M n,
      |RKHS.kernel H y₁ ζ 1 - RKHS.kernel H y₂ ζ 1| ≤ wendlandKernelLipConst M n * ‖y₁ - y₂‖ := by
    intro ζ _ y₁ y₂
    rw [wendlandRKHS_kernel hM₁ hn, wendlandRKHS_kernel hM₁ hn,
      wendlandKernel1_comm M n y₁ ζ, wendlandKernel1_comm M n y₂ ζ]
    exact abs_wendlandKernel1_sub_le_const M n ζ y₁ y₂
  have hmain := norm_surrogateResidualVec_le hM (wendlandKernelLipConst_pos M n).le hΦ hΔ hK
    hF_eq hF hφNbr hDesign hKunit hkLip hφ
  dsimp only at hmain; rwa [hk_eq, hΨ_eq] at hmain

end Papers.arxiv_2604_03086
