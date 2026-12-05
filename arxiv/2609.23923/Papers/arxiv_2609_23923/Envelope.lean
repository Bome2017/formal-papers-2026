module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.Spectral.DirichletMaxMin.FiniteMeasure
public import Papers.arxiv_2609_23923.Bathtub

/-!
# Fourier Spectral Density and Energy-Orthogonality Frequency Envelope

This module formalizes the zero-extended unitary Fourier transform on $H_0^1(\Omega)$, the
Plancherel mass and Dirichlet-energy second-moment identities for the $k$-mode Dirichlet Fourier
spectral density $F_k(\xi)$, weak integration by parts against plane waves, energy orthogonality of
normalized eigenfunction gradients, the radial frequency-envelope bound, and the nonradial
zero-mean refinement for Yifan Wang and Hehu Xie, *"Improved leading coefficient in the individual
Berezin–Li–Yau bound via energy orthogonality"* (`arXiv:2609.23923`).

## Main declarations

* **Zero extension and unitary Dirichlet Fourier transform**:
  * `Papers.arxiv_2609_23923.zeroExtendReal`, `Papers.arxiv_2609_23923.zeroExtendComplex`,
    `Papers.arxiv_2609_23923.integrable_zeroExtendComplex`,
    `Papers.arxiv_2609_23923.memLp_zeroExtendComplex_two`.
  * `Papers.arxiv_2609_23923.dirichletFourier`,
    `Papers.arxiv_2609_23923.dirichletFourier_eq_setIntegral`.
  * `Papers.arxiv_2609_23923.integrable_norm_sq_dirichletFourier`,
    `Papers.arxiv_2609_23923.integral_norm_sq_dirichletFourier`,
    `Papers.arxiv_2609_23923.integrable_mul_norm_sq_dirichletFourier`,
    `Papers.arxiv_2609_23923.integral_mul_norm_sq_dirichletFourier`.
* **Dirichlet eigenbasis and Fourier spectral density**:
  * `Papers.arxiv_2609_23923.IsDirichletEigenbasis`,
    `Papers.arxiv_2609_23923.isDirichletEigenbasis_iff`,
    `Papers.arxiv_2609_23923.exists_isDirichletEigenbasis`.
  * `Papers.arxiv_2609_23923.fourierSpectralDensity`,
    `Papers.arxiv_2609_23923.fourierSpectralDensity_nonneg`,
    `Papers.arxiv_2609_23923.integrable_fourierSpectralDensity`,
    `Papers.arxiv_2609_23923.integral_fourierSpectralDensity`,
    `Papers.arxiv_2609_23923.integrable_norm_sq_mul_fourierSpectralDensity`,
    `Papers.arxiv_2609_23923.integral_norm_sq_mul_fourierSpectralDensity_range`,
    `Papers.arxiv_2609_23923.integral_norm_sq_mul_fourierSpectralDensity`.
* **Energy orthogonality, weak integration by parts, and improved frequency envelopes**:
  * `Papers.arxiv_2609_23923.energyGradMode`, `Papers.arxiv_2609_23923.orthonormal_energyGradMode`.
  * `Papers.arxiv_2609_23923.setIntegral_gradient_eq_zero`,
    `Papers.arxiv_2609_23923.setIntegral_inner_gradient_mul_cos`,
    `Papers.arxiv_2609_23923.setIntegral_inner_gradient_mul_sin`,
    `Papers.arxiv_2609_23923.mul_dirichletFourier_eq_neg_div_norm_sq_gradient_integral`.
  * `Papers.arxiv_2609_23923.fourierSpectralDensity_le_const`,
    `Papers.arxiv_2609_23923.fourierSpectralDensity_le_energy_cap`,
    `Papers.arxiv_2609_23923.fourierSpectralDensity_le_radialFrequencyEnvelope`,
    `Papers.arxiv_2609_23923.ae_fourierSpectralDensity_le_radialFrequencyEnvelope`.
  * `Papers.arxiv_2609_23923.domainFourierFactor`,
    `Papers.arxiv_2609_23923.zeroMeanFrequencyEnvelope`,
    `Papers.arxiv_2609_23923.fourierSpectralDensity_le_zeroMeanFrequencyEnvelope`,
    `Papers.arxiv_2609_23923.zeroMeanFrequencyEnvelope_le_radialFrequencyEnvelope`.

## Source correspondence

Corresponds to `arXiv:2609.23923v1` (Sections 2–3):
* Eq. (2.2): `Papers.arxiv_2609_23923.zeroExtendReal`,
  `Papers.arxiv_2609_23923.zeroExtendComplex`, `Papers.arxiv_2609_23923.dirichletFourier`,
  `Papers.arxiv_2609_23923.dirichletFourier_eq_setIntegral`,
  `Papers.arxiv_2609_23923.integral_norm_sq_dirichletFourier`,
  `Papers.arxiv_2609_23923.integral_mul_norm_sq_dirichletFourier`.
* Eq. (2.1), Eq. (2.3), Eq. (2.4):
  `Papers.arxiv_2609_23923.IsDirichletEigenbasis`,
  `Papers.arxiv_2609_23923.exists_isDirichletEigenbasis`,
  `Papers.arxiv_2609_23923.fourierSpectralDensity`,
  `Papers.arxiv_2609_23923.integral_fourierSpectralDensity`,
  `Papers.arxiv_2609_23923.integral_norm_sq_mul_fourierSpectralDensity`.
* Eq. (3.2), Eq. (3.3), Proposition 3.1, and Eq. (3.1): `Papers.arxiv_2609_23923.energyGradMode`,
  `Papers.arxiv_2609_23923.orthonormal_energyGradMode`,
  `Papers.arxiv_2609_23923.fourierSpectralDensity_le_const`,
  `Papers.arxiv_2609_23923.fourierSpectralDensity_le_energy_cap`,
  `Papers.arxiv_2609_23923.fourierSpectralDensity_le_radialFrequencyEnvelope`,
  `Papers.arxiv_2609_23923.ae_fourierSpectralDensity_le_radialFrequencyEnvelope`.
* Remark 3.3 and Eq. (3.4):
  `Papers.arxiv_2609_23923.setIntegral_gradient_eq_zero`,
  `Papers.arxiv_2609_23923.domainFourierFactor`,
  `Papers.arxiv_2609_23923.zeroMeanFrequencyEnvelope`,
  `Papers.arxiv_2609_23923.fourierSpectralDensity_le_zeroMeanFrequencyEnvelope`,
  `Papers.arxiv_2609_23923.zeroMeanFrequencyEnvelope_le_radialFrequencyEnvelope`.
-/

@[expose] public section

noncomputable section

open Filter _root_.MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

namespace Papers.arxiv_2609_23923

/-! ### Zero Extension and Unitary Fourier Transform on `W^{1,2}_0(Ω)` -/

section ZeroExtendFourier

/-- Zero extension to $\mathbb{R}^n$ of a real zero-boundary Sobolev function
$u \in W^{1,2}_0(\Omega)$. -/
def zeroExtendReal {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p0 volume Omega 2) : EuclideanSpace ℝ (Fin n) → ℝ :=
  (Omega : Set (EuclideanSpace ℝ (Fin n))).indicator (W1p.value (u : W1p volume Omega 2))

/-- Definitional unfolding of `Papers.arxiv_2609_23923.zeroExtendReal`. -/
theorem zeroExtendReal_def {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p0 volume Omega 2) :
    zeroExtendReal u =
      (Omega : Set (EuclideanSpace ℝ (Fin n))).indicator
        (W1p.value (u : W1p volume Omega 2)) :=
  rfl

@[simp, grind =]
theorem zeroExtendReal_of_notMem {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p0 volume Omega 2) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ (Omega : Set (EuclideanSpace ℝ (Fin n)))) :
    zeroExtendReal u x = 0 := by
  rw [zeroExtendReal_def, Set.indicator_of_notMem hx]

@[simp, grind =]
theorem zeroExtendReal_of_mem {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p0 volume Omega 2) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n)))) :
    zeroExtendReal u x = W1p.value (u : W1p volume Omega 2) x := by
  rw [zeroExtendReal_def, Set.indicator_of_mem hx]

/-- Complex-valued zero extension to $\mathbb{R}^n$ of $u \in W^{1,2}_0(\Omega)$. -/
def zeroExtendComplex {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p0 volume Omega 2) : EuclideanSpace ℝ (Fin n) → ℂ :=
  fun x ↦ (zeroExtendReal u x : ℂ)

/-- Definitional unfolding of `Papers.arxiv_2609_23923.zeroExtendComplex`. -/
theorem zeroExtendComplex_def {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p0 volume Omega 2) :
    zeroExtendComplex u = fun x ↦ (zeroExtendReal u x : ℂ) :=
  rfl

@[simp, grind =]
theorem zeroExtendComplex_apply {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p0 volume Omega 2) (x : EuclideanSpace ℝ (Fin n)) :
    zeroExtendComplex u x = (zeroExtendReal u x : ℂ) :=
  rfl

/-- On an open set $\Omega \subseteq \mathbb{R}^n$ of finite Lebesgue measure, the zero extension
`zeroExtendComplex u` of any $u \in W^{1,2}_0(\Omega)$ is integrable on $\mathbb{R}^n$. -/
theorem integrable_zeroExtendComplex {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    (u : W1p0 volume Omega 2) :
    Integrable (zeroExtendComplex u) volume := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.2 hfin
  have hreal_on : IntegrableOn (W1p.value (u : W1p volume Omega 2))
      (Omega : Set (EuclideanSpace ℝ (Fin n))) volume :=
    (Lp.memLp (W1p.value (u : W1p volume Omega 2))).integrable one_le_two
  have hreal : Integrable (zeroExtendReal u) volume := by
    rw [zeroExtendReal_def]
    exact hreal_on.integrable_indicator Omega.isOpen.measurableSet
  rw [zeroExtendComplex_def]
  exact hreal.ofReal

/-- For every $u \in W^{1,2}_0(\Omega)$, the zero extension `zeroExtendComplex u` belongs to
$L^2(\mathbb{R}^n; \mathbb{C})$. -/
theorem memLp_zeroExtendComplex_two {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p0 volume Omega 2) :
    MemLp (zeroExtendComplex u) 2 volume := by
  have hreal : MemLp (zeroExtendReal u) 2 volume := by
    rw [zeroExtendReal_def,
      memLp_indicator_iff_restrict Omega.isOpen.measurableSet.nullMeasurableSet]
    exact Lp.memLp (W1p.value (u : W1p volume Omega 2))
  exact Complex.ofRealCLM.comp_memLp' hreal

/-- Unitary angular-frequency Fourier transform
$\widehat{u}(\xi) = (2\pi)^{-n/2} \int_{\mathbb{R}^n} u(x) e^{-i\langle x, \xi\rangle}\,\mathrm{d}x$
of a zero-extended Dirichlet Sobolev function $u \in W^{1,2}_0(\Omega)$. -/
def dirichletFourier {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p0 volume Omega 2) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  MeasureTheory.bochnerFourier (zeroExtendComplex u) ξ

/-- Definitional unfolding of `Papers.arxiv_2609_23923.dirichletFourier`. -/
theorem dirichletFourier_def {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p0 volume Omega 2) (ξ : EuclideanSpace ℝ (Fin n)) :
    dirichletFourier u ξ = MeasureTheory.bochnerFourier (zeroExtendComplex u) ξ :=
  rfl

/-- Domain-integral representation of `dirichletFourier` over $\Omega$:
$$\widehat{u}(\xi) = (2\pi)^{-n/2} \int_\Omega e^{-i\langle x, \xi\rangle} u(x)\,\mathrm{d}x.$$ -/
theorem dirichletFourier_eq_setIntegral {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p0 volume Omega 2) (ξ : EuclideanSpace ℝ (Fin n)) :
    dirichletFourier u ξ =
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) •
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
          Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) •
            (W1p.value (u : W1p volume Omega 2) x : ℂ) := by
  rw [dirichletFourier_def, MeasureTheory.bochnerFourier_def, finrank_euclideanSpace_fin,
    ← integral_indicator Omega.isOpen.measurableSet]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) <;> simp [hx]

private lemma exp_neg_mul_I_eq_cos_sub_sin (θ : ℝ) :
    Complex.exp (-(θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
  rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]
  ring

private lemma integrable_mul_trig_of_integrable {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Integrable f (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_bdd : ∀ t, |g t| ≤ 1)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x ↦ f x * g ⟪x, ξ⟫_ℝ)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
  hf.mono (hf.aestronglyMeasurable.mul
    (hg_cont.comp (continuous_id.inner continuous_const)).aestronglyMeasurable)
    (.of_forall fun x ↦ by
      rw [norm_mul, Real.norm_eq_abs (g _)]
      exact mul_le_of_le_one_right (norm_nonneg (f x)) (hg_bdd _))

private lemma integrable_mul_cos_of_integrable {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Integrable f (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x ↦ f x * Real.cos ⟪x, ξ⟫_ℝ)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
  integrable_mul_trig_of_integrable hf Real.continuous_cos Real.abs_cos_le_one ξ

private lemma integrable_mul_sin_of_integrable {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Integrable f (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x ↦ f x * Real.sin ⟪x, ξ⟫_ℝ)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
  integrable_mul_trig_of_integrable hf Real.continuous_sin Real.abs_sin_le_one ξ

private lemma setIntegral_mul_exp_neg_mul_I {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Integrable f (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        (f x : ℂ) * Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) =
      (((∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
          f x * Real.cos ⟪x, ξ⟫_ℝ) : ℝ) : ℂ) -
        Complex.I * (((∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
          f x * Real.sin ⟪x, ξ⟫_ℝ) : ℝ) : ℂ) := by
  have hc_real := integrable_mul_cos_of_integrable hf ξ
  have hs_real := integrable_mul_sin_of_integrable hf ξ
  have hc : Integrable (fun x ↦ ((f x * Real.cos ⟪x, ξ⟫_ℝ : ℝ) : ℂ))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) := hc_real.ofReal
  have hs : Integrable (fun x ↦ Complex.I * ((f x * Real.sin ⟪x, ξ⟫_ℝ : ℝ) : ℂ))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    (hs_real.ofReal (𝕜 := ℂ)).const_mul Complex.I
  have hcongr : (fun x : EuclideanSpace ℝ (Fin n) ↦
        (f x : ℂ) * Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) =
      fun x ↦ ((f x * Real.cos ⟪x, ξ⟫_ℝ : ℝ) : ℂ) -
        Complex.I * ((f x * Real.sin ⟪x, ξ⟫_ℝ : ℝ) : ℂ) := by
    ext x
    rw [exp_neg_mul_I_eq_cos_sub_sin]
    push_cast
    ring
  rw [hcongr, integral_sub hc hs, integral_const_mul]
  exact congrArg₂ (fun a b ↦ a - Complex.I * b)
    (Complex.ofRealCLM.integral_comp_comm hc_real)
    (Complex.ofRealCLM.integral_comp_comm hs_real)

/-- Weak directional integration by parts on $W^{1,2}_0(\Omega)$ against any bounded $C^1$ profile
$\psi : \mathbb{R}^n \to \mathbb{R}$ with bounded directional derivative when $|\Omega| < \infty$.
-/
private lemma setIntegral_inner_gradient_mul_eq_neg {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    (u : W1p0 volume Omega 2) (v : EuclideanSpace ℝ (Fin n))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {C₀ C₁ : ℝ} (hC₀ : ∀ x, ‖ψ x‖ ≤ C₀)
    (hC₁ : ∀ x, ‖fderiv ℝ ψ x v‖ ≤ C₁) :
    (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (u : W1p volume Omega 2) x, v⟫_ℝ * ψ x) =
      -∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        W1p.value (u : W1p volume Omega 2) x * fderiv ℝ ψ x v := by
  let E := EuclideanSpace ℝ (Fin n)
  have : IsFiniteMeasure (volume.restrict (Omega : Set E)) := isFiniteMeasure_restrict.2 hfin
  have hψ_cont : Continuous ψ := hψ.continuous
  have hdψ_cont : Continuous (fun x : E ↦ fderiv ℝ ψ x v) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgVec_mem : MemLp (fun x : E ↦ ψ x • v) 2 (volume.restrict (Omega : Set E)) :=
    MemLp.of_bound (hψ_cont.smul continuous_const).aestronglyMeasurable (max C₀ 0 * ‖v‖)
      (.of_forall fun x ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right ((hC₀ x).trans (le_max_left C₀ 0)) (norm_nonneg v))
  have hgVal_mem : MemLp (fun x : E ↦ fderiv ℝ ψ x v) 2 (volume.restrict (Omega : Set E)) :=
    MemLp.of_bound hdψ_cont.aestronglyMeasurable C₁ (.of_forall hC₁)
  let gVec : Lp E 2 (volume.restrict (Omega : Set E)) := hgVec_mem.toLp (fun x ↦ ψ x • v)
  let gVal : Lp ℝ 2 (volume.restrict (Omega : Set E)) := hgVal_mem.toLp (fun x ↦ fderiv ℝ ψ x v)
  let Φ : W1p volume Omega 2 →L[ℝ] ℝ :=
    (innerSL ℝ gVec).comp W1p.gradientL + (innerSL ℝ gVal).comp W1p.valueL
  have hΦ_eval (w : W1p volume Omega 2) :
      Φ w = (∫ x in (Omega : Set E), ⟪W1p.gradient w x, v⟫_ℝ * ψ x) +
        ∫ x in (Omega : Set E), W1p.value w x * fderiv ℝ ψ x v := by
    dsimp only [Φ]
    rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, innerSL_apply_apply, W1p.gradientL_apply, W1p.valueL_apply]
    congr 1
    · rw [L2.inner_def]
      refine integral_congr_ae (hgVec_mem.coeFn_toLp.mono fun x hx ↦ ?_)
      dsimp only at hx ⊢
      rw [hx, real_inner_smul_left, real_inner_comm v]
      ring
    · rw [L2.inner_def]
      refine integral_congr_ae (hgVal_mem.coeFn_toLp.mono fun x hx ↦ ?_)
      dsimp only at hx ⊢
      rw [hx, RCLike.inner_apply, conj_trivial]
  have hΦ_test (φ : 𝓓(Omega, ℝ)) : Φ (W1p.ofTestFunctionₗ volume Omega 2 φ) = 0 := by
    rw [hΦ_eval]
    have hout₁ : (∫ x in (Omega : Set E),
          ⟪W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 φ) x, v⟫_ℝ * ψ x) =
        ∫ x : E, fderiv ℝ (φ : E → ℝ) x v * ψ x := by
      have hae : (fun x : E ↦
            ⟪W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 φ) x, v⟫_ℝ * ψ x)
          =ᵐ[volume.restrict (Omega : Set E)] fun x : E ↦ fderiv ℝ (φ : E → ℝ) x v * ψ x := by
        rw [W1p.gradient_ofTestFunctionₗ]
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 φ]
          with x hx
        rw [hx, inner_gradient_left]
      rw [integral_congr_ae hae]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (φ.tsupport_subset h)), zero_apply, zero_mul]
    have hout₂ : (∫ x in (Omega : Set E),
          W1p.value (W1p.ofTestFunctionₗ volume Omega 2 φ) x * fderiv ℝ ψ x v) =
        ∫ x : E, (φ : E → ℝ) x * fderiv ℝ ψ x v := by
      have hae : (fun x : E ↦
            W1p.value (W1p.ofTestFunctionₗ volume Omega 2 φ) x * fderiv ℝ ψ x v)
          =ᵐ[volume.restrict (Omega : Set E)] fun x : E ↦ (φ : E → ℝ) x * fderiv ℝ ψ x v := by
        filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Omega) (p := 2) φ]
          with x hx
        rw [hx]
      rw [integral_congr_ae hae]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)), zero_mul]
    rw [hout₁, hout₂]
    have hφ1 : ContDiff ℝ 1 (φ : E → ℝ) := φ.contDiff.of_le (by simp)
    have hf'g : Integrable (fun x : E ↦ fderiv ℝ (φ : E → ℝ) x v * ψ x) volume :=
      (((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        hψ_cont).integrable_of_hasCompactSupport
        ((φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v).mul_right)
    have hfg' : Integrable (fun x : E ↦ (φ : E → ℝ) x * fderiv ℝ ψ x v) volume :=
      (φ.contDiff.continuous.mul hdψ_cont).integrable_of_hasCompactSupport
        (φ.hasCompactSupport.mul_right)
    have hfg : Integrable (fun x : E ↦ (φ : E → ℝ) x * ψ x) volume :=
      (φ.contDiff.continuous.mul hψ_cont).integrable_of_hasCompactSupport
        (φ.hasCompactSupport.mul_right)
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hf'g hfg' hfg
      (fun x _ ↦ (hφ1.differentiable one_ne_zero).differentiableAt)
      (fun x _ ↦ (hψ.differentiable one_ne_zero).differentiableAt)]
    ring
  have h0 : Φ (u : W1p volume Omega 2) = 0 :=
    w1p0Submodule_subset_of_isClosed (isClosed_eq Φ.continuous continuous_const) hΦ_test u.2
  rw [hΦ_eval] at h0
  linarith

private lemma setIntegral_inner_gradient_mul_cos_dir {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    (u : W1p0 volume Omega 2) (v ξ : EuclideanSpace ℝ (Fin n)) :
    (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (u : W1p volume Omega 2) x, v⟫_ℝ * Real.cos ⟪x, ξ⟫_ℝ) =
      ⟪v, ξ⟫_ℝ *
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
          W1p.value (u : W1p volume Omega 2) x * Real.sin ⟪x, ξ⟫_ℝ := by
  let E := EuclideanSpace ℝ (Fin n)
  let Lξ : E →L[ℝ] ℝ := innerSL ℝ ξ
  let ψ : E → ℝ := Real.cos ∘ ⇑Lξ
  have hψ_eq : ∀ x : E, ψ x = Real.cos ⟪x, ξ⟫_ℝ := fun x ↦ by dsimp [ψ, Lξ]; rw [real_inner_comm]
  have hψ_fderiv : ∀ x : E, fderiv ℝ ψ x v = -⟪v, ξ⟫_ℝ * Real.sin ⟪x, ξ⟫_ℝ := fun x ↦ by
    rw [((Real.hasDerivAt_cos (Lξ x)).comp_hasFDerivAt x Lξ.hasFDerivAt).fderiv]
    simp only [smul_apply, Lξ, innerSL_apply_apply, real_inner_comm ξ, smul_eq_mul]
    ring
  have hibp := setIntegral_inner_gradient_mul_eq_neg hfin u v (ψ := ψ)
    (Real.contDiff_cos.comp Lξ.contDiff) (C₀ := 1) (C₁ := ‖v‖ * ‖ξ‖)
    (fun x ↦ by rw [hψ_eq, Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    (fun x ↦ by
      rw [hψ_fderiv, Real.norm_eq_abs, abs_mul, abs_neg]
      exact (mul_le_mul (abs_real_inner_le_norm v ξ) (Real.abs_sin_le_one _)
        (abs_nonneg _) (by positivity)).trans_eq (mul_one _))
  simp_rw [hψ_eq, hψ_fderiv] at hibp
  calc (∫ x in (Omega : Set E), ⟪W1p.gradient (u : W1p volume Omega 2) x, v⟫_ℝ * Real.cos ⟪x, ξ⟫_ℝ)
      = -∫ x in (Omega : Set E),
          W1p.value (u : W1p volume Omega 2) x * (-⟪v, ξ⟫_ℝ * Real.sin ⟪x, ξ⟫_ℝ) := hibp
    _ = -((-⟪v, ξ⟫_ℝ) * ∫ x in (Omega : Set E),
          W1p.value (u : W1p volume Omega 2) x * Real.sin ⟪x, ξ⟫_ℝ) := by
        rw [← integral_const_mul]
        congr 1
        exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
    _ = ⟪v, ξ⟫_ℝ * ∫ x in (Omega : Set E),
          W1p.value (u : W1p volume Omega 2) x * Real.sin ⟪x, ξ⟫_ℝ := by ring

private lemma setIntegral_inner_gradient_mul_sin_dir {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    (u : W1p0 volume Omega 2) (v ξ : EuclideanSpace ℝ (Fin n)) :
    (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (u : W1p volume Omega 2) x, v⟫_ℝ * Real.sin ⟪x, ξ⟫_ℝ) =
      -⟪v, ξ⟫_ℝ *
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
          W1p.value (u : W1p volume Omega 2) x * Real.cos ⟪x, ξ⟫_ℝ := by
  let E := EuclideanSpace ℝ (Fin n)
  let Lξ : E →L[ℝ] ℝ := innerSL ℝ ξ
  let ψ : E → ℝ := Real.sin ∘ ⇑Lξ
  have hψ_eq : ∀ x : E, ψ x = Real.sin ⟪x, ξ⟫_ℝ := fun x ↦ by dsimp [ψ, Lξ]; rw [real_inner_comm]
  have hψ_fderiv : ∀ x : E, fderiv ℝ ψ x v = ⟪v, ξ⟫_ℝ * Real.cos ⟪x, ξ⟫_ℝ := fun x ↦ by
    rw [((Real.hasDerivAt_sin (Lξ x)).comp_hasFDerivAt x Lξ.hasFDerivAt).fderiv]
    simp only [smul_apply, Lξ, innerSL_apply_apply, real_inner_comm ξ, smul_eq_mul]
    ring
  have hibp := setIntegral_inner_gradient_mul_eq_neg hfin u v (ψ := ψ)
    (Real.contDiff_sin.comp Lξ.contDiff) (C₀ := 1) (C₁ := ‖v‖ * ‖ξ‖)
    (fun x ↦ by rw [hψ_eq, Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
    (fun x ↦ by
      rw [hψ_fderiv, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (abs_real_inner_le_norm v ξ) (Real.abs_cos_le_one _)
        (abs_nonneg _) (by positivity)).trans_eq (mul_one _))
  simp_rw [hψ_eq, hψ_fderiv] at hibp
  calc (∫ x in (Omega : Set E), ⟪W1p.gradient (u : W1p volume Omega 2) x, v⟫_ℝ * Real.sin ⟪x, ξ⟫_ℝ)
      = -∫ x in (Omega : Set E),
          W1p.value (u : W1p volume Omega 2) x * (⟪v, ξ⟫_ℝ * Real.cos ⟪x, ξ⟫_ℝ) := hibp
    _ = -(⟪v, ξ⟫_ℝ * ∫ x in (Omega : Set E),
          W1p.value (u : W1p volume Omega 2) x * Real.cos ⟪x, ξ⟫_ℝ) := by
        rw [← integral_const_mul]
        congr 1
        exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
    _ = -⟪v, ξ⟫_ℝ * ∫ x in (Omega : Set E),
          W1p.value (u : W1p volume Omega 2) x * Real.cos ⟪x, ξ⟫_ℝ := by ring

private lemma setIntegral_inner_gradient_mul_exp_dir {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    (u : W1p0 volume Omega 2) (v ξ : EuclideanSpace ℝ (Fin n)) :
    (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        (⟪W1p.gradient (u : W1p volume Omega 2) x, v⟫_ℝ : ℂ) *
          Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) =
      Complex.I * (⟪v, ξ⟫_ℝ : ℂ) *
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
          (W1p.value (u : W1p volume Omega 2) x : ℂ) *
            Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : IsFiniteMeasure (volume.restrict (Omega : Set E)) := isFiniteMeasure_restrict.2 hfin
  have hg_int : Integrable (fun x : E ↦ ⟪W1p.gradient (u : W1p volume Omega 2) x, v⟫_ℝ)
      (volume.restrict (Omega : Set E)) :=
    ((Lp.memLp (W1p.gradient (u : W1p volume Omega 2))).inner_const (𝕜 := ℝ) v).integrable
      one_le_two
  have hv_int : Integrable (W1p.value (u : W1p volume Omega 2))
      (volume.restrict (Omega : Set E)) :=
    (Lp.memLp (W1p.value (u : W1p volume Omega 2))).integrable one_le_two
  rw [setIntegral_mul_exp_neg_mul_I hg_int ξ, setIntegral_mul_exp_neg_mul_I hv_int ξ,
    setIntegral_inner_gradient_mul_cos_dir hfin u v ξ,
    setIntegral_inner_gradient_mul_sin_dir hfin u v ξ]
  push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination ((⟪v, ξ⟫_ℝ : ℂ) *
    ((∫ x in (Omega : Set E), W1p.value (u : W1p volume Omega 2) x * Real.sin ⟪x, ξ⟫_ℝ : ℝ) : ℂ)) *
    hI2

/-- On an open set $\Omega \subseteq \mathbb{R}^n$ of finite Lebesgue measure, the squared modulus
$\xi \mapsto \|\widehat{u}(\xi)\|^2$ of `dirichletFourier u` is integrable on $\mathbb{R}^n$. -/
theorem integrable_norm_sq_dirichletFourier {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    (u : W1p0 volume Omega 2) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖dirichletFourier u ξ‖ ^ 2) volume := by
  have hmem : MemLp (dirichletFourier u) 2 volume :=
    (integrable_zeroExtendComplex hfin u).memLp_bochnerFourier_two (memLp_zeroExtendComplex_two u)
  exact hmem.norm.integrable_sq

/-- **Plancherel identity on `W^{1,2}_0(Ω)`**: when $|\Omega| < \infty$,
$$\int_{\mathbb{R}^n} \|\widehat{u}(\xi)\|^2\,\mathrm{d}\xi = \|u\|_{L^2(\Omega)}^2.$$ -/
theorem integral_norm_sq_dirichletFourier {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    (u : W1p0 volume Omega 2) :
    (∫ ξ : EuclideanSpace ℝ (Fin n), ‖dirichletFourier u ξ‖ ^ 2) = dirichletL2NormSq u := by
  have hplanch := (integrable_zeroExtendComplex hfin u).integral_norm_sq_bochnerFourier_eq
    (memLp_zeroExtendComplex_two u)
  simp_rw [← dirichletFourier_def] at hplanch
  rw [hplanch, dirichletL2NormSq_eq_setIntegral, ← integral_indicator Omega.isOpen.measurableSet]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  by_cases hx : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n)))
  · simp [hx, Real.norm_eq_abs, sq_abs]
  · simp [hx]

private lemma bochnerFourier_indicator_inner_gradient {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    (u : W1p0 volume Omega 2) (v ξ : EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.bochnerFourier
        ((Omega : Set (EuclideanSpace ℝ (Fin n))).indicator
          (fun x ↦ (⟪W1p.gradient (u : W1p volume Omega 2) x, v⟫_ℝ : ℂ))) ξ =
      Complex.I * (⟪v, ξ⟫_ℝ : ℂ) * dirichletFourier u ξ := by
  rw [MeasureTheory.bochnerFourier_def, finrank_euclideanSpace_fin,
    dirichletFourier_eq_setIntegral]
  have hind : (∫ x : EuclideanSpace ℝ (Fin n),
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) •
          (Omega : Set (EuclideanSpace ℝ (Fin n))).indicator
            (fun x ↦ (⟪W1p.gradient (u : W1p volume Omega 2) x, v⟫_ℝ : ℂ)) x) =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        (⟪W1p.gradient (u : W1p volume Omega 2) x, v⟫_ℝ : ℂ) *
          Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) := by
    rw [← integral_indicator Omega.isOpen.measurableSet]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) <;> simp [hx, mul_comm]
  have hrhs_mul : (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) •
          (W1p.value (u : W1p volume Omega 2) x : ℂ)) =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value (u : W1p volume Omega 2) x : ℂ) *
          Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) :=
    integral_congr_ae (.of_forall fun _ ↦ by dsimp only; simp [mul_comm])
  rw [hind, hrhs_mul, setIntegral_inner_gradient_mul_exp_dir hfin u v ξ, Complex.real_smul,
    Complex.real_smul]
  ring

private lemma norm_sq_mul_dirichletFourier_decomp {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    (u : W1p0 volume Omega 2) :
    let e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
      EuclideanSpace.basisFun (Fin n) ℝ
    let g : Fin n → EuclideanSpace ℝ (Fin n) → ℂ := fun i x ↦
      (((Omega : Set (EuclideanSpace ℝ (Fin n))).indicator
        (fun y ↦ ⟪W1p.gradient (u : W1p volume Omega 2) y, e i⟫_ℝ) x : ℝ) : ℂ)
    (∀ i, Integrable (g i) volume) ∧ (∀ i, MemLp (g i) 2 volume) ∧
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        ‖ξ‖ ^ 2 * ‖dirichletFourier u ξ‖ ^ 2 =
          ∑ i : Fin n, ‖MeasureTheory.bochnerFourier (g i) ξ‖ ^ 2 := by
  intro e g
  let E := EuclideanSpace ℝ (Fin n)
  have : IsFiniteMeasure (volume.restrict (Omega : Set E)) := isFiniteMeasure_restrict.2 hfin
  have hg_eq (i : Fin n) : g i = (Omega : Set E).indicator
      (fun x ↦ (⟪W1p.gradient (u : W1p volume Omega 2) x, e i⟫_ℝ : ℂ)) := by
    ext x
    by_cases hx : x ∈ (Omega : Set E) <;> simp [g, hx]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun ξ ↦ ?_⟩
  · have hon : IntegrableOn
        (fun x : E ↦ ⟪W1p.gradient (u : W1p volume Omega 2) x, e i⟫_ℝ) (Omega : Set E) volume :=
      ((Lp.memLp (W1p.gradient (u : W1p volume Omega 2))).inner_const
        (𝕜 := ℝ) (e i)).integrable one_le_two
    exact (hon.integrable_indicator Omega.isOpen.measurableSet).ofReal
  · have hreal : MemLp ((Omega : Set E).indicator
        (fun x ↦ ⟪W1p.gradient (u : W1p volume Omega 2) x, e i⟫_ℝ)) 2 volume := by
      rw [memLp_indicator_iff_restrict Omega.isOpen.measurableSet.nullMeasurableSet]
      exact (Lp.memLp (W1p.gradient (u : W1p volume Omega 2))).inner_const (𝕜 := ℝ) (e i)
    exact Complex.ofRealCLM.comp_memLp' hreal
  · have hnorm : ‖ξ‖ ^ 2 = ∑ i : Fin n, ⟪e i, ξ⟫_ℝ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm ξ] using
        (e.sum_sq_norm_inner_right ξ).symm
    rw [hnorm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hg_eq i, bochnerFourier_indicator_inner_gradient hfin u (e i) ξ, norm_mul, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- On an open set $\Omega \subseteq \mathbb{R}^n$ of finite Lebesgue measure, the frequency second
moment $\xi \mapsto \|\xi\|^2 \|\widehat{u}(\xi)\|^2$ is integrable on $\mathbb{R}^n$ for every
$u \in W^{1,2}_0(\Omega)$. -/
theorem integrable_mul_norm_sq_dirichletFourier {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    (u : W1p0 volume Omega 2) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2 * ‖dirichletFourier u ξ‖ ^ 2)
      volume := by
  obtain ⟨hg_int, hg_l2, hsum_eq⟩ := norm_sq_mul_dirichletFourier_decomp hfin u
  simp_rw [hsum_eq]
  exact integrable_finsetSum _ fun i _ ↦
    ((hg_int i).memLp_bochnerFourier_two (hg_l2 i)).norm.integrable_sq

/-- **Dirichlet-energy Fourier identity on `W^{1,2}_0(Ω)`**: when $|\Omega| < \infty$,
$$\int_{\mathbb{R}^n} \|\xi\|^2 \|\widehat{u}(\xi)\|^2\,\mathrm{d}\xi
  = \int_\Omega \|\nabla u(x)\|^2\,\mathrm{d}x.$$ -/
theorem integral_mul_norm_sq_dirichletFourier {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    (u : W1p0 volume Omega 2) :
    (∫ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ ^ 2 * ‖dirichletFourier u ξ‖ ^ 2) =
      dirichletEnergy u := by
  let E := EuclideanSpace ℝ (Fin n)
  let e : OrthonormalBasis (Fin n) ℝ E := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨hg_int, hg_l2, hsum_eq⟩ := norm_sq_mul_dirichletFourier_decomp hfin u
  simp_rw [hsum_eq]
  rw [integral_finsetSum _ fun i _ ↦
    ((hg_int i).memLp_bochnerFourier_two (hg_l2 i)).norm.integrable_sq]
  have hcoord : ∑ i : Fin n, (∫ ξ : E, ‖MeasureTheory.bochnerFourier
        ((fun i x ↦ (((Omega : Set E).indicator
          (fun y ↦ ⟪W1p.gradient (u : W1p volume Omega 2) y,
            (EuclideanSpace.basisFun (Fin n) ℝ) i⟫_ℝ) x : ℝ) : ℂ)) i) ξ‖ ^ 2) =
      ∑ i : Fin n, ∫ x in (Omega : Set E),
        ⟪W1p.gradient (u : W1p volume Omega 2) x, e i⟫_ℝ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hg_int i).integral_norm_sq_bochnerFourier_eq (hg_l2 i),
      ← integral_indicator Omega.isOpen.measurableSet]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [e]
    by_cases hx : x ∈ (Omega : Set E)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Complex.ofReal_zero,
        norm_zero, zero_pow two_ne_zero]
  rw [hcoord]
  rw [← integral_finsetSum _ fun i _ ↦ by
    simpa only [Real.norm_eq_abs, sq_abs] using
      ((Lp.memLp (W1p.gradient (u : W1p volume Omega 2))).inner_const
        (𝕜 := ℝ) (e i)).norm.integrable_sq,
    dirichletEnergy_eq_setIntegral]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simpa only [Real.norm_eq_abs, sq_abs,
    real_inner_comm (W1p.gradient (u : W1p volume Omega 2) x)] using
    e.sum_sq_norm_inner_right (W1p.gradient (u : W1p volume Omega 2) x)

end ZeroExtendFourier

/-! ### Dirichlet Eigenbasis and Fourier Spectral Density -/

section EigenbasisSpectralDensity

/-- Predicate stating that $\varphi : \mathbb{N} \to W^{1,2}_0(\Omega)$ is a complete real-valued
$L^2(\Omega)$-orthonormal basis of weak Dirichlet eigenfunctions corresponding to the variational
max-min eigenvalues $\lambda_{j+1}(\Omega)$. -/
def IsDirichletEigenbasis {n : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    (φ : ℕ → W1p0 volume Omega 2) : Prop :=
  Orthonormal ℝ (fun j ↦ W1p.value (φ j : W1p volume Omega 2)) ∧
    Dense (Submodule.span ℝ
      (Set.range (fun j ↦ W1p.value (φ j : W1p volume Omega 2))) :
        Set (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))) ∧
    ∀ (j : ℕ) (v : W1p0 volume Omega 2),
      dirichletBilin (φ j) v =
        dirichletVariationalEigenvalue Omega (j + 1) * dirichletL2Inner (φ j) v

@[simp, grind =]
theorem isDirichletEigenbasis_iff {n : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    (φ : ℕ → W1p0 volume Omega 2) :
    IsDirichletEigenbasis Omega φ ↔
      Orthonormal ℝ (fun j ↦ W1p.value (φ j : W1p volume Omega 2)) ∧
        Dense (Submodule.span ℝ
          (Set.range (fun j ↦ W1p.value (φ j : W1p volume Omega 2))) :
            Set (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))) ∧
        ∀ (j : ℕ) (v : W1p0 volume Omega 2),
          dirichletBilin (φ j) v =
            dirichletVariationalEigenvalue Omega (j + 1) * dirichletL2Inner (φ j) v :=
  Iff.rfl

/-- Every nonempty open set $\Omega \subseteq \mathbb{R}^n$ ($n \ge 1$) of finite Lebesgue measure
admits an orthonormal Dirichlet eigenbasis realizing the variational eigenvalues
`dirichletVariationalEigenvalue Omega (j + 1)`. -/
theorem exists_isDirichletEigenbasis {n : ℕ} (hn : 1 ≤ n)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤) :
    ∃ φ : ℕ → W1p0 volume Omega 2, IsDirichletEigenbasis Omega φ := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨basis, φ, hval, heq, -⟩ := exists_hilbertBasis_dirichletVariationalEigenvalue hne hfin
  refine ⟨φ, ?_⟩
  rw [isDirichletEigenbasis_iff,
    show (fun j ↦ W1p.value (φ j : W1p volume Omega 2)) = ⇑basis from funext hval]
  exact ⟨basis.orthonormal, Submodule.dense_iff_topologicalClosure_eq_top.2 basis.dense_span, heq⟩

private lemma IsDirichletEigenbasis.dirichletL2NormSq_eq_one {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {φ : ℕ → W1p0 volume Omega 2}
    (hφ : IsDirichletEigenbasis Omega φ) (j : ℕ) :
    dirichletL2NormSq (φ j) = 1 := by
  rw [dirichletL2NormSq_def, (isDirichletEigenbasis_iff Omega φ).1 hφ |>.1.1 j, one_pow]

private lemma IsDirichletEigenbasis.dirichletEnergy_eq {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {φ : ℕ → W1p0 volume Omega 2}
    (hφ : IsDirichletEigenbasis Omega φ) (j : ℕ) :
    dirichletEnergy (φ j) = dirichletVariationalEigenvalue Omega (j + 1) := by
  obtain ⟨_, _, heq⟩ := (isDirichletEigenbasis_iff Omega φ).1 hφ
  rw [← dirichletBilin_self, heq j (φ j), dirichletL2Inner_self,
    hφ.dirichletL2NormSq_eq_one j, mul_one]

/-- The $k$-mode Dirichlet Fourier spectral density
$F_k(\xi) = \sum_{j=0}^{k-1} \|\widehat{\varphi_j}(\xi)\|^2$. -/
def fourierSpectralDensity {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : ℕ → W1p0 volume Omega 2) (k : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j ∈ Finset.range k, ‖dirichletFourier (φ j) ξ‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2609_23923.fourierSpectralDensity`. -/
theorem fourierSpectralDensity_def {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : ℕ → W1p0 volume Omega 2) (k : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    fourierSpectralDensity φ k ξ = ∑ j ∈ Finset.range k, ‖dirichletFourier (φ j) ξ‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem fourierSpectralDensity_zero {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : ℕ → W1p0 volume Omega 2) (ξ : EuclideanSpace ℝ (Fin n)) :
    fourierSpectralDensity φ 0 ξ = 0 := by
  simp [fourierSpectralDensity_def]

/-- Pointwise nonnegativity of the Fourier spectral density $F_k(\xi) \ge 0$. -/
theorem fourierSpectralDensity_nonneg {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : ℕ → W1p0 volume Omega 2) (k : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ fourierSpectralDensity φ k ξ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- On a finite-measure open set $\Omega \subseteq \mathbb{R}^n$, the $k$-mode Fourier spectral
density `fourierSpectralDensity φ k` is integrable on $\mathbb{R}^n$. -/
theorem integrable_fourierSpectralDensity {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    (φ : ℕ → W1p0 volume Omega 2) (k : ℕ) :
    Integrable (fourierSpectralDensity φ k) volume := by
  rw [show fourierSpectralDensity φ k =
      fun ξ ↦ ∑ j ∈ Finset.range k, ‖dirichletFourier (φ j) ξ‖ ^ 2 from
    funext (fourierSpectralDensity_def φ k)]
  exact integrable_finsetSum _ fun j _ ↦ integrable_norm_sq_dirichletFourier hfin (φ j)

/-- **Mass identity for the Fourier spectral density**: for any Dirichlet eigenbasis $\varphi$ on a
finite-measure open set $\Omega \subseteq \mathbb{R}^n$ and any $k \in \mathbb{N}$,
$$\int_{\mathbb{R}^n} F_k(\xi)\,\mathrm{d}\xi = k.$$ -/
theorem integral_fourierSpectralDensity {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    {φ : ℕ → W1p0 volume Omega 2} (hφ : IsDirichletEigenbasis Omega φ) (k : ℕ) :
    (∫ ξ : EuclideanSpace ℝ (Fin n), fourierSpectralDensity φ k ξ) = (k : ℝ) := by
  simp_rw [fourierSpectralDensity_def]
  rw [integral_finsetSum _ fun j _ ↦ integrable_norm_sq_dirichletFourier hfin (φ j)]
  simp_rw [integral_norm_sq_dirichletFourier hfin, hφ.dirichletL2NormSq_eq_one]
  simp

/-- On a finite-measure open set $\Omega \subseteq \mathbb{R}^n$, the second-moment integrand
$\xi \mapsto \|\xi\|^2 F_k(\xi)$ is integrable on $\mathbb{R}^n$. -/
theorem integrable_norm_sq_mul_fourierSpectralDensity {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    (φ : ℕ → W1p0 volume Omega 2) (k : ℕ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2 * fourierSpectralDensity φ k ξ)
      volume := by
  have heq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2 * fourierSpectralDensity φ k ξ) =
      fun ξ ↦ ∑ j ∈ Finset.range k, ‖ξ‖ ^ 2 * ‖dirichletFourier (φ j) ξ‖ ^ 2 := by
    ext ξ
    rw [fourierSpectralDensity_def, Finset.mul_sum]
  rw [heq]
  exact integrable_finsetSum _ fun j _ ↦ integrable_mul_norm_sq_dirichletFourier hfin (φ j)

/-- **Second-moment identity (`Finset.range` indexing)**: for any Dirichlet eigenbasis $\varphi$ on
a finite-measure open set $\Omega \subseteq \mathbb{R}^n$ and any $k \in \mathbb{N}$,
$$\int_{\mathbb{R}^n} \|\xi\|^2 F_k(\xi)\,\mathrm{d}\xi
  = \sum_{j=0}^{k-1} \lambda_{j+1}(\Omega).$$ -/
theorem integral_norm_sq_mul_fourierSpectralDensity_range {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    {φ : ℕ → W1p0 volume Omega 2} (hφ : IsDirichletEigenbasis Omega φ) (k : ℕ) :
    (∫ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ ^ 2 * fourierSpectralDensity φ k ξ) =
      ∑ j ∈ Finset.range k, dirichletVariationalEigenvalue Omega (j + 1) := by
  simp_rw [fourierSpectralDensity_def, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ ↦ integrable_mul_norm_sq_dirichletFourier hfin (φ j)]
  simp_rw [integral_mul_norm_sq_dirichletFourier hfin, hφ.dirichletEnergy_eq]

/-- **Second-moment identity (`Finset.Icc 1 k` indexing)**: for any Dirichlet eigenbasis $\varphi$
on a finite-measure open set $\Omega \subseteq \mathbb{R}^n$ and any $k \in \mathbb{N}$,
$$\int_{\mathbb{R}^n} \|\xi\|^2 F_k(\xi)\,\mathrm{d}\xi = \sum_{j=1}^k \lambda_j(\Omega).$$ -/
theorem integral_norm_sq_mul_fourierSpectralDensity {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    {φ : ℕ → W1p0 volume Omega 2} (hφ : IsDirichletEigenbasis Omega φ) (k : ℕ) :
    (∫ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ ^ 2 * fourierSpectralDensity φ k ξ) =
      ∑ j ∈ Finset.Icc 1 k, dirichletVariationalEigenvalue Omega j := by
  rw [integral_norm_sq_mul_fourierSpectralDensity_range hfin hφ k]
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]

end EigenbasisSpectralDensity

/-! ### Energy Orthogonality, Weak Integration by Parts, and Improved Frequency Envelopes -/

section FrequencyEnvelopes

/-- Energy-normalized gradient mode $e_j = \lambda_{j+1}(\Omega)^{-1/2} \nabla\varphi_j$ in
$L^2(\Omega; \mathbb{R}^n)$. -/
def energyGradMode {n : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    (φ : ℕ → W1p0 volume Omega 2) (j : ℕ) :
    Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
  (Real.sqrt (dirichletVariationalEigenvalue Omega (j + 1)))⁻¹ •
    W1p.gradient (φ j : W1p volume Omega 2)

/-- Definitional unfolding of `Papers.arxiv_2609_23923.energyGradMode`. -/
theorem energyGradMode_def {n : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    (φ : ℕ → W1p0 volume Omega 2) (j : ℕ) :
    energyGradMode Omega φ j =
      (Real.sqrt (dirichletVariationalEigenvalue Omega (j + 1)))⁻¹ •
        W1p.gradient (φ j : W1p volume Omega 2) :=
  rfl

/-- **Orthonormality of energy-normalized eigenfunction gradients**: for any nonempty open set
$\Omega \subseteq \mathbb{R}^n$ ($n \ge 1$) of finite Lebesgue measure and any Dirichlet eigenbasis
$\varphi$, the sequence `energyGradMode Omega φ` is orthonormal in $L^2(\Omega; \mathbb{R}^n)$. -/
theorem orthonormal_energyGradMode {n : ℕ} (hn : 1 ≤ n)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    {φ : ℕ → W1p0 volume Omega 2} (hφ : IsDirichletEigenbasis Omega φ) :
    Orthonormal ℝ (energyGradMode Omega φ) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨horth, _, heq⟩ := (isDirichletEigenbasis_iff Omega φ).1 hφ
  rw [orthonormal_iff_ite]
  intro i j
  rw [energyGradMode_def, energyGradMode_def, real_inner_smul_left, real_inner_smul_right,
    ← dirichletBilin_def, heq i (φ j), dirichletL2Inner_def]
  split_ifs with hij
  · subst hij
    have hpos : 0 < dirichletVariationalEigenvalue Omega (i + 1) :=
      dirichletVariationalEigenvalue_pos_of_measure_ne_top hne hfin (Nat.succ_pos i)
    rw [real_inner_self_eq_norm_sq, horth.1 i, one_pow, mul_one, ← mul_assoc, ← mul_inv_rev,
      ← sq, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [horth.2 hij, mul_zero, mul_zero, mul_zero]

/-- **Zero-mean gradient identity on `W^{1,2}_0(Ω)`**: when $|\Omega| < \infty$, every
$u \in W^{1,2}_0(\Omega)$ satisfies $\int_\Omega \nabla u(x)\,\mathrm{d}x = 0$. -/
theorem setIntegral_gradient_eq_zero {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    (u : W1p0 volume Omega 2) :
    (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
      W1p.gradient (u : W1p volume Omega 2) x) = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  have : IsFiniteMeasure (volume.restrict (Omega : Set E)) := isFiniteMeasure_restrict.2 hfin
  have hg_int : Integrable (W1p.gradient (u : W1p volume Omega 2))
      (volume.restrict (Omega : Set E)) :=
    (Lp.memLp (W1p.gradient (u : W1p volume Omega 2))).integrable one_le_two
  apply (inner_self_eq_zero (𝕜 := ℝ)).1
  set I : E := ∫ x in (Omega : Set E), W1p.gradient (u : W1p volume Omega 2) x
  have hinner : ⟪I, I⟫_ℝ =
      ∫ x in (Omega : Set E), ⟪W1p.gradient (u : W1p volume Omega 2) x, I⟫_ℝ := by
    simpa only [innerSL_apply_apply, real_inner_comm I] using
      ((innerSL ℝ I).integral_comp_comm hg_int).symm
  rw [hinner]
  have h1 := setIntegral_inner_gradient_mul_eq_neg hfin u I
    (ψ := fun _ ↦ (1 : ℝ)) contDiff_const (C₀ := 1) (C₁ := 0) (fun _ ↦ by simp) (fun _ ↦ by simp)
  simpa using h1

/-- Real cosine weak integration by parts against plane waves on $W^{1,2}_0(\Omega)$ when
$|\Omega| < \infty$:
$$\int_\Omega \langle \nabla u(x), \xi\rangle \cos\langle x, \xi\rangle\,\mathrm{d}x
  = \|\xi\|^2 \int_\Omega u(x) \sin\langle x, \xi\rangle\,\mathrm{d}x.$$ -/
theorem setIntegral_inner_gradient_mul_cos {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    (u : W1p0 volume Omega 2) (ξ : EuclideanSpace ℝ (Fin n)) :
    (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (u : W1p volume Omega 2) x, ξ⟫_ℝ * Real.cos ⟪x, ξ⟫_ℝ) =
      ‖ξ‖ ^ 2 *
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
          W1p.value (u : W1p volume Omega 2) x * Real.sin ⟪x, ξ⟫_ℝ := by
  simpa only [real_inner_self_eq_norm_sq] using
    setIntegral_inner_gradient_mul_cos_dir hfin u ξ ξ

/-- Real sine weak integration by parts against plane waves on $W^{1,2}_0(\Omega)$ when
$|\Omega| < \infty$:
$$\int_\Omega \langle \nabla u(x), \xi\rangle \sin\langle x, \xi\rangle\,\mathrm{d}x
  = -\|\xi\|^2 \int_\Omega u(x) \cos\langle x, \xi\rangle\,\mathrm{d}x.$$ -/
theorem setIntegral_inner_gradient_mul_sin {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    (u : W1p0 volume Omega 2) (ξ : EuclideanSpace ℝ (Fin n)) :
    (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (u : W1p volume Omega 2) x, ξ⟫_ℝ * Real.sin ⟪x, ξ⟫_ℝ) =
      -‖ξ‖ ^ 2 *
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
          W1p.value (u : W1p volume Omega 2) x * Real.cos ⟪x, ξ⟫_ℝ := by
  simpa only [real_inner_self_eq_norm_sq] using
    setIntegral_inner_gradient_mul_sin_dir hfin u ξ ξ

/-- Complex weak integration by parts representation of `dirichletFourier` for nonzero frequencies
$\xi \ne 0$ when $|\Omega| < \infty$:
$$(2\pi)^{n/2} \widehat{u}(\xi)
  = -\frac{i}{\|\xi\|^2} \int_\Omega \langle \nabla u(x), \xi\rangle
      e^{-i\langle x, \xi\rangle}\,\mathrm{d}x.$$ -/
theorem mul_dirichletFourier_eq_neg_div_norm_sq_gradient_integral {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    (u : W1p0 volume Omega 2) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * dirichletFourier u ξ =
      -(Complex.I / (‖ξ‖ ^ 2 : ℂ)) *
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
          (⟪W1p.gradient (u : W1p volume Omega 2) x, ξ⟫_ℝ : ℂ) *
            Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcancel : (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add h2pi_pos]
    have hexp : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero, Complex.ofReal_one]
  have hsmul : (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) •
          (W1p.value (u : W1p volume Omega 2) x : ℂ)) =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value (u : W1p volume Omega 2) x : ℂ) *
          Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) :=
    integral_congr_ae (.of_forall fun _ ↦ by dsimp only; simp [mul_comm])
  rw [dirichletFourier_eq_setIntegral, Complex.real_smul, ← mul_assoc, hcancel, one_mul, hsmul,
    setIntegral_inner_gradient_mul_exp_dir hfin u ξ ξ, real_inner_self_eq_norm_sq,
    Complex.ofReal_pow]
  set J : ℂ := ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
    (W1p.value (u : W1p volume Omega 2) x : ℂ) *
      Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I)
  have hξ_ne : (‖ξ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hξ
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  field_simp [hξ_ne]
  linear_combination J * hI2

private lemma norm_sq_lp_eq_setIntegral {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (g : Lp F 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))) :
    ‖g‖ ^ 2 = ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖g x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun x ↦ real_inner_self_eq_norm_sq (g x))

private lemma norm_sq_dirichletFourier_eq {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    (u : W1p0 volume Omega 2) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖dirichletFourier u ξ‖ ^ 2 =
      ((2 * Real.pi) ^ n)⁻¹ *
        ((∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
            W1p.value (u : W1p volume Omega 2) x * Real.cos ⟪x, ξ⟫_ℝ) ^ 2 +
          (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
            W1p.value (u : W1p volume Omega 2) x * Real.sin ⟪x, ξ⟫_ℝ) ^ 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : IsFiniteMeasure (volume.restrict (Omega : Set E)) := isFiniteMeasure_restrict.2 hfin
  have hv_int : Integrable (W1p.value (u : W1p volume Omega 2))
      (volume.restrict (Omega : Set E)) :=
    (Lp.memLp (W1p.value (u : W1p volume Omega 2))).integrable one_le_two
  have hint_eq : (∫ x in (Omega : Set E),
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) •
          (W1p.value (u : W1p volume Omega 2) x : ℂ)) =
      (((∫ x in (Omega : Set E),
          W1p.value (u : W1p volume Omega 2) x * Real.cos ⟪x, ξ⟫_ℝ) : ℝ) : ℂ) -
        Complex.I * (((∫ x in (Omega : Set E),
          W1p.value (u : W1p volume Omega 2) x * Real.sin ⟪x, ξ⟫_ℝ) : ℝ) : ℂ) := by
    have hcomm : (∫ x in (Omega : Set E),
          Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) •
            (W1p.value (u : W1p volume Omega 2) x : ℂ)) =
        ∫ x in (Omega : Set E),
          (W1p.value (u : W1p volume Omega 2) x : ℂ) *
            Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) :=
      integral_congr_ae (.of_forall fun _ ↦ by dsimp only; simp [mul_comm])
    rw [hcomm, setIntegral_mul_exp_neg_mul_I hv_int ξ]
  have hscale : ‖((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ)‖ ^ 2 = ((2 * Real.pi) ^ n)⁻¹ := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h2pi.le _),
      ← Real.rpow_natCast ((2 * Real.pi) ^ (-(n : ℝ) / 2)) 2, ← Real.rpow_mul h2pi.le]
    have hexp : -(n : ℝ) / 2 * ((2 : ℕ) : ℝ) = -(n : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg h2pi.le, Real.rpow_natCast]
  rw [dirichletFourier_eq_setIntegral, norm_smul, mul_pow, hscale, hint_eq, Complex.sq_norm,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_im, Complex.mul_im, one_mul,
    zero_add]
  ring

private lemma exists_cos_sin_lp {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ∃ cLp sLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))),
      (∀ v : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))),
        (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))), v x * Real.cos ⟪x, ξ⟫_ℝ) =
          ⟪v, cLp⟫_ℝ) ∧
      (∀ v : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))),
        (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))), v x * Real.sin ⟪x, ξ⟫_ℝ) =
          ⟪v, sLp⟫_ℝ) ∧
      ‖cLp‖ ^ 2 + ‖sLp‖ ^ 2 =
        (volume : Measure (EuclideanSpace ℝ (Fin n))).real
          (Omega : Set (EuclideanSpace ℝ (Fin n))) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : IsFiniteMeasure (volume.restrict (Omega : Set E)) := isFiniteMeasure_restrict.2 hfin
  have hc_mem : MemLp (fun x : E ↦ Real.cos ⟪x, ξ⟫_ℝ) 2 (volume.restrict (Omega : Set E)) :=
    MemLp.of_bound
      (Real.continuous_cos.comp (continuous_id.inner continuous_const)).aestronglyMeasurable
      1 (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hs_mem : MemLp (fun x : E ↦ Real.sin ⟪x, ξ⟫_ℝ) 2 (volume.restrict (Omega : Set E)) :=
    MemLp.of_bound
      (Real.continuous_sin.comp (continuous_id.inner continuous_const)).aestronglyMeasurable
      1 (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  refine ⟨hc_mem.toLp _, hs_mem.toLp _, fun v ↦ ?_, fun v ↦ ?_, ?_⟩
  · rw [L2.inner_def]
    exact integral_congr_ae (hc_mem.coeFn_toLp.mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [hx, RCLike.inner_apply, conj_trivial, mul_comm])
  · rw [L2.inner_def]
    exact integral_congr_ae (hs_mem.coeFn_toLp.mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [hx, RCLike.inner_apply, conj_trivial, mul_comm])
  · rw [norm_sq_lp_eq_setIntegral, norm_sq_lp_eq_setIntegral]
    have hc_sq : (∫ x in (Omega : Set E), ‖(hc_mem.toLp _) x‖ ^ 2) =
        ∫ x in (Omega : Set E), Real.cos ⟪x, ξ⟫_ℝ ^ 2 :=
      integral_congr_ae (hc_mem.coeFn_toLp.mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [hx, Real.norm_eq_abs, sq_abs])
    have hs_sq : (∫ x in (Omega : Set E), ‖(hs_mem.toLp _) x‖ ^ 2) =
        ∫ x in (Omega : Set E), Real.sin ⟪x, ξ⟫_ℝ ^ 2 :=
      integral_congr_ae (hs_mem.coeFn_toLp.mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [hx, Real.norm_eq_abs, sq_abs])
    rw [hc_sq, hs_sq, ← integral_add
      (by simpa only [Real.norm_eq_abs, sq_abs] using hc_mem.norm.integrable_sq)
      (by simpa only [Real.norm_eq_abs, sq_abs] using hs_mem.norm.integrable_sq)]
    simp_rw [Real.cos_sq_add_sin_sq]
    simp [Measure.real]

/-- **Constant $L^2$ Bessel cap**: for any Dirichlet eigenbasis $\varphi$ on a finite-measure open
set $\Omega \subseteq \mathbb{R}^n$, any $k \in \mathbb{N}$, and any $\xi \in \mathbb{R}^n$,
$$F_k(\xi) \le \frac{|\Omega|}{(2\pi)^n}.$$ -/
theorem fourierSpectralDensity_le_const {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    {φ : ℕ → W1p0 volume Omega 2} (hφ : IsDirichletEigenbasis Omega φ)
    (k : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    fourierSpectralDensity φ k ξ ≤
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (Omega : Set (EuclideanSpace ℝ (Fin n))) / (2 * Real.pi) ^ n := by
  obtain ⟨horth, -, -⟩ := (isDirichletEigenbasis_iff Omega φ).1 hφ
  obtain ⟨cLp, sLp, hc_inner, hs_inner, hnorm_sum⟩ := exists_cos_sin_lp hfin ξ
  have hsum_eq : fourierSpectralDensity φ k ξ =
      ((2 * Real.pi) ^ n)⁻¹ *
        ((∑ j ∈ Finset.range k, ‖⟪W1p.value (φ j : W1p volume Omega 2), cLp⟫_ℝ‖ ^ 2) +
          (∑ j ∈ Finset.range k, ‖⟪W1p.value (φ j : W1p volume Omega 2), sLp⟫_ℝ‖ ^ 2)) := by
    rw [fourierSpectralDensity_def, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_sq_dirichletFourier_eq hfin (φ j) ξ, hc_inner _, hs_inner _,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  rw [hsum_eq, div_eq_mul_inv, mul_comm _ (((2 * Real.pi) ^ n)⁻¹)]
  exact mul_le_mul_of_nonneg_left
    ((add_le_add (horth.sum_inner_products_le cLp) (horth.sum_inner_products_le sLp)).trans_eq
      hnorm_sum) (by positivity)

private lemma sqrt_mul_inner_energyGradMode_trig_sub {n : ℕ} [NeZero n]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    (φ : ℕ → W1p0 volume Omega 2) (j : ℕ)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_bdd : ∀ t, |g t| ≤ 1)
    (ξ W : EuclideanSpace ℝ (Fin n))
    (hmem : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ g ⟪x, ξ⟫_ℝ • ξ - W) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))) :
    Real.sqrt (dirichletVariationalEigenvalue Omega (j + 1)) *
        ⟪energyGradMode Omega φ j, hmem.toLp _⟫_ℝ =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (φ j : W1p volume Omega 2) x, ξ⟫_ℝ * g ⟪x, ξ⟫_ℝ := by
  let E := EuclideanSpace ℝ (Fin n)
  have : IsFiniteMeasure (volume.restrict (Omega : Set E)) := isFiniteMeasure_restrict.2 hfin
  have hlamj_pos : 0 < dirichletVariationalEigenvalue Omega (j + 1) :=
    dirichletVariationalEigenvalue_pos_of_measure_ne_top hne hfin (Nat.succ_pos j)
  have hsqrt_ne : Real.sqrt (dirichletVariationalEigenvalue Omega (j + 1)) ≠ 0 :=
    (Real.sqrt_pos.2 hlamj_pos).ne'
  have hg_int : Integrable (W1p.gradient (φ j : W1p volume Omega 2))
      (volume.restrict (Omega : Set E)) :=
    (Lp.memLp (W1p.gradient (φ j : W1p volume Omega 2))).integrable one_le_two
  have hgξg_int :=
    integrable_mul_trig_of_integrable (hg_int.inner_const (𝕜 := ℝ) ξ) hg_cont hg_bdd ξ
  have hgrad_W :
      (∫ x in (Omega : Set E), ⟪W1p.gradient (φ j : W1p volume Omega 2) x, W⟫_ℝ) = 0 := by
    have hcomm : ⟪∫ x in (Omega : Set E), W1p.gradient (φ j : W1p volume Omega 2) x, W⟫_ℝ =
        ∫ x in (Omega : Set E), ⟪W1p.gradient (φ j : W1p volume Omega 2) x, W⟫_ℝ := by
      simpa only [innerSL_apply_apply, real_inner_comm W] using
        ((innerSL ℝ W).integral_comp_comm hg_int).symm
    rw [← hcomm, setIntegral_gradient_eq_zero hfin (φ j), inner_zero_left]
  rw [energyGradMode_def, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne,
    one_mul, L2.inner_def]
  have hcongr : (∫ x in (Omega : Set E),
        ⟪W1p.gradient (φ j : W1p volume Omega 2) x, (hmem.toLp _) x⟫_ℝ) =
      ∫ x in (Omega : Set E),
        (⟪W1p.gradient (φ j : W1p volume Omega 2) x, ξ⟫_ℝ * g ⟪x, ξ⟫_ℝ -
          ⟪W1p.gradient (φ j : W1p volume Omega 2) x, W⟫_ℝ) :=
    integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ by
      dsimp only at hx ⊢
      rw [hx, inner_sub_right, real_inner_smul_right]
      ring)
  rw [hcongr, integral_sub hgξg_int (hg_int.inner_const (𝕜 := ℝ) W), hgrad_W, sub_zero]

private lemma memLp_trig_smul_sub {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_bdd : ∀ t, |g t| ≤ 1)
    (ξ W : EuclideanSpace ℝ (Fin n)) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ g ⟪x, ξ⟫_ℝ • ξ - W) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.2 hfin
  refine MemLp.of_bound
    (((hg_cont.comp (continuous_id.inner continuous_const)).smul continuous_const).sub
      continuous_const).aestronglyMeasurable
    (‖ξ‖ + ‖W‖) (.of_forall fun x ↦ ?_)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  linarith [mul_le_of_le_one_left (norm_nonneg ξ) (hg_bdd ⟪x, ξ⟫_ℝ)]

private lemma fourierSpectralDensity_le_grad_sub_const {n : ℕ} (hn : 1 ≤ n)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    {φ : ℕ → W1p0 volume Omega 2} (hφ : IsDirichletEigenbasis Omega φ)
    {k : ℕ} (hk : 1 ≤ k) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0)
    (C₀ S₀ : EuclideanSpace ℝ (Fin n)) :
    fourierSpectralDensity φ k ξ ≤
      ((2 * Real.pi) ^ n)⁻¹ *
        (dirichletVariationalEigenvalue Omega k / ‖ξ‖ ^ 4) *
        ((∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
            ‖Real.cos ⟪x, ξ⟫_ℝ • ξ - C₀‖ ^ 2) +
          (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
            ‖Real.sin ⟪x, ξ⟫_ℝ • ξ - S₀‖ ^ 2)) := by
  have : NeZero n := ⟨by omega⟩
  let E := EuclideanSpace ℝ (Fin n)
  have horth_e : Orthonormal ℝ (energyGradMode Omega φ) :=
    orthonormal_energyGradMode hn hne hfin hφ
  have hXc_mem := memLp_trig_smul_sub hfin Real.continuous_cos Real.abs_cos_le_one ξ C₀
  have hXs_mem := memLp_trig_smul_sub hfin Real.continuous_sin Real.abs_sin_le_one ξ S₀
  let XcLp : Lp E 2 (volume.restrict (Omega : Set E)) :=
    hXc_mem.toLp (fun x ↦ Real.cos ⟪x, ξ⟫_ℝ • ξ - C₀)
  let XsLp : Lp E 2 (volume.restrict (Omega : Set E)) :=
    hXs_mem.toLp (fun x ↦ Real.sin ⟪x, ξ⟫_ℝ • ξ - S₀)
  have hmode_sq (j : ℕ) (hj : j < k) :
      ‖dirichletFourier (φ j) ξ‖ ^ 2 ≤
        ((2 * Real.pi) ^ n)⁻¹ *
          (dirichletVariationalEigenvalue Omega k / ‖ξ‖ ^ 4) *
          (‖⟪energyGradMode Omega φ j, XcLp⟫_ℝ‖ ^ 2 +
            ‖⟪energyGradMode Omega φ j, XsLp⟫_ℝ‖ ^ 2) := by
    set lamj := dirichletVariationalEigenvalue Omega (j + 1)
    have hlamj_pos : 0 < lamj :=
      dirichletVariationalEigenvalue_pos_of_measure_ne_top hne hfin (Nat.succ_pos j)
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    have hXc_inner : Real.sqrt lamj * ⟪energyGradMode Omega φ j, XcLp⟫_ℝ =
        ‖ξ‖ ^ 2 * ∫ x in (Omega : Set E),
          W1p.value (φ j : W1p volume Omega 2) x * Real.sin ⟪x, ξ⟫_ℝ :=
      (sqrt_mul_inner_energyGradMode_trig_sub hne hfin φ j Real.continuous_cos
        Real.abs_cos_le_one ξ C₀ hXc_mem).trans (setIntegral_inner_gradient_mul_cos hfin (φ j) ξ)
    have hXs_inner : Real.sqrt lamj * ⟪energyGradMode Omega φ j, XsLp⟫_ℝ =
        -(‖ξ‖ ^ 2 * ∫ x in (Omega : Set E),
          W1p.value (φ j : W1p volume Omega 2) x * Real.cos ⟪x, ξ⟫_ℝ) :=
      (sqrt_mul_inner_energyGradMode_trig_sub hne hfin φ j Real.continuous_sin
        Real.abs_sin_le_one ξ S₀ hXs_mem).trans
        ((setIntegral_inner_gradient_mul_sin hfin (φ j) ξ).trans (neg_mul _ _))
    have hsq_sum :
        (∫ x in (Omega : Set E), W1p.value (φ j : W1p volume Omega 2) x * Real.cos ⟪x, ξ⟫_ℝ) ^ 2 +
          (∫ x in (Omega : Set E), W1p.value (φ j : W1p volume Omega 2) x * Real.sin ⟪x, ξ⟫_ℝ) ^ 2 =
        (lamj / ‖ξ‖ ^ 4) *
          (‖⟪energyGradMode Omega φ j, XcLp⟫_ℝ‖ ^ 2 +
            ‖⟪energyGradMode Omega φ j, XsLp⟫_ℝ‖ ^ 2) := by
      have h1 := congrArg (· ^ 2) hXc_inner
      have h2 := congrArg (· ^ 2) hXs_inner
      rw [mul_pow, Real.sq_sqrt hlamj_pos.le, mul_pow, ← pow_mul] at h1
      rw [mul_pow, Real.sq_sqrt hlamj_pos.le, neg_sq, mul_pow, ← pow_mul] at h2
      simp only [Real.norm_eq_abs, sq_abs]
      have hξ4_ne : ‖ξ‖ ^ 4 ≠ 0 := by positivity
      field_simp [hξ4_ne]
      linear_combination -h1 - h2
    have hlam_le : lamj ≤ dirichletVariationalEigenvalue Omega k :=
      dirichletVariationalEigenvalue_mono hne (by omega : j + 1 ≤ k)
    rw [norm_sq_dirichletFourier_eq hfin (φ j) ξ, hsq_sum, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hlam_le (by positivity)) (by positivity)
  calc fourierSpectralDensity φ k ξ
      = ∑ j ∈ Finset.range k, ‖dirichletFourier (φ j) ξ‖ ^ 2 :=
        fourierSpectralDensity_def φ k ξ
    _ ≤ ∑ j ∈ Finset.range k,
          ((2 * Real.pi) ^ n)⁻¹ *
            (dirichletVariationalEigenvalue Omega k / ‖ξ‖ ^ 4) *
            (‖⟪energyGradMode Omega φ j, XcLp⟫_ℝ‖ ^ 2 +
              ‖⟪energyGradMode Omega φ j, XsLp⟫_ℝ‖ ^ 2) :=
        Finset.sum_le_sum fun j hj ↦ hmode_sq j (Finset.mem_range.1 hj)
    _ = ((2 * Real.pi) ^ n)⁻¹ *
          (dirichletVariationalEigenvalue Omega k / ‖ξ‖ ^ 4) *
          ((∑ j ∈ Finset.range k, ‖⟪energyGradMode Omega φ j, XcLp⟫_ℝ‖ ^ 2) +
            (∑ j ∈ Finset.range k, ‖⟪energyGradMode Omega φ j, XsLp⟫_ℝ‖ ^ 2)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ ((2 * Real.pi) ^ n)⁻¹ *
          (dirichletVariationalEigenvalue Omega k / ‖ξ‖ ^ 4) *
          (‖XcLp‖ ^ 2 + ‖XsLp‖ ^ 2) := by
        have hlamk_nn : 0 ≤ dirichletVariationalEigenvalue Omega k :=
          (dirichletVariationalEigenvalue_pos_of_measure_ne_top hne hfin hk).le
        exact mul_le_mul_of_nonneg_left
          (add_le_add (horth_e.sum_inner_products_le XcLp) (horth_e.sum_inner_products_le XsLp))
          (by positivity)
    _ = ((2 * Real.pi) ^ n)⁻¹ *
          (dirichletVariationalEigenvalue Omega k / ‖ξ‖ ^ 4) *
          ((∫ x in (Omega : Set E), ‖Real.cos ⟪x, ξ⟫_ℝ • ξ - C₀‖ ^ 2) +
            (∫ x in (Omega : Set E), ‖Real.sin ⟪x, ξ⟫_ℝ • ξ - S₀‖ ^ 2)) := by
        congr 2
        · rw [norm_sq_lp_eq_setIntegral XcLp]
          exact integral_congr_ae
            (hXc_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
        · rw [norm_sq_lp_eq_setIntegral XsLp]
          exact integral_congr_ae
            (hXs_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])

private lemma integrable_norm_trig_smul_sub_sq {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_bdd : ∀ t, |g t| ≤ 1)
    (ξ : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖g ⟪x, ξ⟫_ℝ • ξ - c • ξ‖ ^ 2)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.2 hfin
  refine Integrable.of_bound
    (((hg_cont.comp (continuous_id.inner continuous_const)).smul continuous_const
      |>.sub continuous_const).norm.pow 2).aestronglyMeasurable
    ((1 + |c|) ^ 2 * ‖ξ‖ ^ 2) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sub_smul, norm_smul, Real.norm_eq_abs, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖ξ‖)
  have habs : |g ⟪x, ξ⟫_ℝ - c| ≤ 1 + |c| := by linarith [abs_sub (g ⟪x, ξ⟫_ℝ) c, hg_bdd ⟪x, ξ⟫_ℝ]
  nlinarith [abs_nonneg (g ⟪x, ξ⟫_ℝ - c)]

/-- **Energy-orthogonality $|\xi|^{-2}$ cap**: for $n \ge 1$, a nonempty open set
$\Omega \subseteq \mathbb{R}^n$ of finite Lebesgue measure, a Dirichlet eigenbasis $\varphi$,
$k \ge 1$, and $\xi \ne 0$,
$$F_k(\xi) \le \frac{|\Omega|}{(2\pi)^n} \frac{\lambda_k(\Omega)}{\|\xi\|^2}.$$ -/
theorem fourierSpectralDensity_le_energy_cap {n : ℕ} (hn : 1 ≤ n)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    {φ : ℕ → W1p0 volume Omega 2} (hφ : IsDirichletEigenbasis Omega φ)
    {k : ℕ} (hk : 1 ≤ k) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    fourierSpectralDensity φ k ξ ≤
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (Omega : Set (EuclideanSpace ℝ (Fin n))) / (2 * Real.pi) ^ n *
        (dirichletVariationalEigenvalue Omega k / ‖ξ‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hle := fourierSpectralDensity_le_grad_sub_const hn hne hfin hφ hk hξ 0 0
  have hnorm_sum :
      (∫ x in (Omega : Set E), ‖Real.cos ⟪x, ξ⟫_ℝ • ξ - 0‖ ^ 2) +
        (∫ x in (Omega : Set E), ‖Real.sin ⟪x, ξ⟫_ℝ • ξ - 0‖ ^ 2) =
      volume.real (Omega : Set E) * ‖ξ‖ ^ 2 := by
    have hc_int : Integrable (fun x : E ↦ ‖Real.cos ⟪x, ξ⟫_ℝ • ξ - 0‖ ^ 2)
        (volume.restrict (Omega : Set E)) := by
      simpa only [zero_smul] using
        integrable_norm_trig_smul_sub_sq hfin Real.continuous_cos Real.abs_cos_le_one ξ 0
    have hs_int : Integrable (fun x : E ↦ ‖Real.sin ⟪x, ξ⟫_ℝ • ξ - 0‖ ^ 2)
        (volume.restrict (Omega : Set E)) := by
      simpa only [zero_smul] using
        integrable_norm_trig_smul_sub_sq hfin Real.continuous_sin Real.abs_sin_le_one ξ 0
    rw [← integral_add hc_int hs_int]
    have hpw : ∀ x : E,
        ‖Real.cos ⟪x, ξ⟫_ℝ • ξ - 0‖ ^ 2 + ‖Real.sin ⟪x, ξ⟫_ℝ • ξ - 0‖ ^ 2 = ‖ξ‖ ^ 2 := fun x ↦ by
      rw [sub_zero, sub_zero, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, ← add_mul, Real.cos_sq_add_sin_sq, one_mul]
    simp_rw [hpw]
    simp [Measure.real]
  rw [hnorm_sum] at hle
  have hξ_ne : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
  have hpi_ne : (2 * Real.pi) ^ n ≠ 0 := by positivity
  refine hle.trans_eq ?_
  field_simp [hξ_ne, hpi_ne]

/-- **Improved radial Fourier projection estimate**: for $n \ge 1$, any nonempty open set
$\Omega \subseteq \mathbb{R}^n$ of finite Lebesgue measure, any Dirichlet eigenbasis $\varphi$,
every $k \ge 1$, and every $\xi \in \mathbb{R}^n$,
$$F_k(\xi) \le \frac{|\Omega|}{(2\pi)^n}
  \min\left\{1, \frac{\lambda_k(\Omega)}{\|\xi\|^2}\right\}$$
(taking the value $|\Omega| / (2\pi)^n$ at $\xi = 0$). -/
theorem fourierSpectralDensity_le_radialFrequencyEnvelope {n : ℕ} (hn : 1 ≤ n)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    {φ : ℕ → W1p0 volume Omega 2} (hφ : IsDirichletEigenbasis Omega φ)
    {k : ℕ} (hk : 1 ≤ k) (ξ : EuclideanSpace ℝ (Fin n)) :
    fourierSpectralDensity φ k ξ ≤
      radialFrequencyEnvelope n
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).real
          (Omega : Set (EuclideanSpace ℝ (Fin n))))
        (dirichletVariationalEigenvalue Omega k) ‖ξ‖ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [norm_zero, radialFrequencyEnvelope_zero]
    exact fourierSpectralDensity_le_const hfin hφ k 0
  · rw [radialFrequencyEnvelope_of_ne_zero (norm_ne_zero_iff.2 hξ),
      mul_min_of_nonneg _ _ (by positivity), mul_one]
    exact le_min (fourierSpectralDensity_le_const hfin hφ k ξ)
      (fourierSpectralDensity_le_energy_cap hn hne hfin hφ hk hξ)

/-- Almost-everywhere formulation of `fourierSpectralDensity_le_radialFrequencyEnvelope` matching
the Lebesgue-measure statement on $\mathbb{R}^n$. -/
theorem ae_fourierSpectralDensity_le_radialFrequencyEnvelope {n : ℕ} (hn : 1 ≤ n)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    {φ : ℕ → W1p0 volume Omega 2} (hφ : IsDirichletEigenbasis Omega φ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ξ : EuclideanSpace ℝ (Fin n) ∂volume,
      fourierSpectralDensity φ k ξ ≤
        radialFrequencyEnvelope n
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).real
            (Omega : Set (EuclideanSpace ℝ (Fin n))))
          (dirichletVariationalEigenvalue Omega k) ‖ξ‖ :=
  Eventually.of_forall (fourierSpectralDensity_le_radialFrequencyEnvelope hn hne hfin hφ hk)

/-- Unnormalized domain Fourier factor
$m_\Omega(\xi) = \int_\Omega e^{-i\langle x, \xi\rangle}\,\mathrm{d}x$. -/
def domainFourierFactor {n : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
    Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I)

/-- Definitional unfolding of `Papers.arxiv_2609_23923.domainFourierFactor`. -/
theorem domainFourierFactor_def {n : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    domainFourierFactor Omega ξ =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) :=
  rfl

@[simp, grind =]
theorem domainFourierFactor_zero {n : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin n))) :
    domainFourierFactor Omega 0 =
      (((volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (Omega : Set (EuclideanSpace ℝ (Fin n)))) : ℂ) := by
  simp [domainFourierFactor_def, Complex.real_smul]

/-- Nonradial zero-mean-refined frequency envelope
$$\frac{|\Omega|}{(2\pi)^n} \min\left\{1,
  \frac{L}{\|\xi\|^2} \left(1 - \frac{\|m_\Omega(\xi)\|^2}{|\Omega|^2}\right)\right\}$$
(taking the value $|\Omega| / (2\pi)^n$ at $\xi = 0$). -/
def zeroMeanFrequencyEnvelope {n : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    (L : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).real
    (Omega : Set (EuclideanSpace ℝ (Fin n))) / (2 * Real.pi) ^ n *
    if ξ = 0 then 1 else
      min 1 (L / ‖ξ‖ ^ 2 *
        (1 - ‖domainFourierFactor Omega ξ‖ ^ 2 /
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).real
            (Omega : Set (EuclideanSpace ℝ (Fin n)))) ^ 2))

/-- Definitional unfolding of `Papers.arxiv_2609_23923.zeroMeanFrequencyEnvelope`. -/
theorem zeroMeanFrequencyEnvelope_def {n : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    (L : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    zeroMeanFrequencyEnvelope Omega L ξ =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (Omega : Set (EuclideanSpace ℝ (Fin n))) / (2 * Real.pi) ^ n *
        if ξ = 0 then 1 else
          min 1 (L / ‖ξ‖ ^ 2 *
            (1 - ‖domainFourierFactor Omega ξ‖ ^ 2 /
              ((volume : Measure (EuclideanSpace ℝ (Fin n))).real
                (Omega : Set (EuclideanSpace ℝ (Fin n)))) ^ 2)) :=
  rfl

@[simp, grind =]
theorem zeroMeanFrequencyEnvelope_zero {n : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    (L : ℝ) :
    zeroMeanFrequencyEnvelope Omega L 0 =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (Omega : Set (EuclideanSpace ℝ (Fin n))) / (2 * Real.pi) ^ n := by
  simp [zeroMeanFrequencyEnvelope_def]

theorem zeroMeanFrequencyEnvelope_of_ne_zero {n : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    (L : ℝ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    zeroMeanFrequencyEnvelope Omega L ξ =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (Omega : Set (EuclideanSpace ℝ (Fin n))) / (2 * Real.pi) ^ n *
        min 1 (L / ‖ξ‖ ^ 2 *
          (1 - ‖domainFourierFactor Omega ξ‖ ^ 2 /
            ((volume : Measure (EuclideanSpace ℝ (Fin n))).real
              (Omega : Set (EuclideanSpace ℝ (Fin n)))) ^ 2)) := by
  simp [zeroMeanFrequencyEnvelope_def, hξ]

/-- **Zero-mean-refined Fourier projection estimate**: for $n \ge 1$, any open set
$\Omega \subseteq \mathbb{R}^n$ of finite positive Lebesgue measure, any Dirichlet eigenbasis
$\varphi$, every $k \ge 1$, and every $\xi \in \mathbb{R}^n$,
$$F_k(\xi) \le \text{zeroMeanFrequencyEnvelope }\Omega\ \lambda_k(\Omega)\ \xi.$$ -/
theorem fourierSpectralDensity_le_zeroMeanFrequencyEnvelope {n : ℕ} (hn : 1 ≤ n)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hpos : 0 < volume (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (hfin : volume (Omega : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤)
    {φ : ℕ → W1p0 volume Omega 2} (hφ : IsDirichletEigenbasis Omega φ)
    {k : ℕ} (hk : 1 ≤ k) (ξ : EuclideanSpace ℝ (Fin n)) :
    fourierSpectralDensity φ k ξ ≤
      zeroMeanFrequencyEnvelope Omega (dirichletVariationalEigenvalue Omega k) ξ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hne : (Omega : Set E).Nonempty := nonempty_of_measure_ne_zero hpos.ne'
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [zeroMeanFrequencyEnvelope_zero]
    exact fourierSpectralDensity_le_const hfin hφ k 0
  · rw [zeroMeanFrequencyEnvelope_of_ne_zero Omega _ hξ,
      mul_min_of_nonneg _ _ (by positivity), mul_one]
    refine le_min (fourierSpectralDensity_le_const hfin hφ k ξ) ?_
    have : IsFiniteMeasure (volume.restrict (Omega : Set E)) := isFiniteMeasure_restrict.2 hfin
    set V : ℝ := volume.real (Omega : Set E)
    have hV_pos : 0 < V := ENNReal.toReal_pos hpos.ne' hfin
    set mc : ℝ := ∫ x in (Omega : Set E), Real.cos ⟪x, ξ⟫_ℝ
    set ms : ℝ := ∫ x in (Omega : Set E), Real.sin ⟪x, ξ⟫_ℝ
    have h1_int : Integrable (fun _ : E ↦ (1 : ℝ)) (volume.restrict (Omega : Set E)) :=
      integrable_const 1
    have hc_int : Integrable (fun x : E ↦ Real.cos ⟪x, ξ⟫_ℝ)
        (volume.restrict (Omega : Set E)) := by
      simpa only [one_mul] using integrable_mul_cos_of_integrable h1_int ξ
    have hs_int : Integrable (fun x : E ↦ Real.sin ⟪x, ξ⟫_ℝ)
        (volume.restrict (Omega : Set E)) := by
      simpa only [one_mul] using integrable_mul_sin_of_integrable h1_int ξ
    have hm_norm : ‖domainFourierFactor Omega ξ‖ ^ 2 = mc ^ 2 + ms ^ 2 := by
      have heq : domainFourierFactor Omega ξ = (mc : ℂ) - Complex.I * (ms : ℂ) := by
        rw [domainFourierFactor_def]
        simpa only [Complex.ofReal_one, one_mul] using setIntegral_mul_exp_neg_mul_I h1_int ξ
      rw [heq, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_im, Complex.mul_im,
        one_mul, zero_add]
      ring
    have hle := fourierSpectralDensity_le_grad_sub_const hn hne hfin hφ hk hξ
      ((mc / V) • ξ) ((ms / V) • ξ)
    have hnorm_centered :
        (∫ x in (Omega : Set E), ‖Real.cos ⟪x, ξ⟫_ℝ • ξ - (mc / V) • ξ‖ ^ 2) +
          (∫ x in (Omega : Set E), ‖Real.sin ⟪x, ξ⟫_ℝ • ξ - (ms / V) • ξ‖ ^ 2) =
        V * (1 - ‖domainFourierFactor Omega ξ‖ ^ 2 / V ^ 2) * ‖ξ‖ ^ 2 := by
      have hc_cent_int :=
        integrable_norm_trig_smul_sub_sq hfin Real.continuous_cos Real.abs_cos_le_one ξ (mc / V)
      have hs_cent_int :=
        integrable_norm_trig_smul_sub_sq hfin Real.continuous_sin Real.abs_sin_le_one ξ (ms / V)
      rw [← integral_add hc_cent_int hs_cent_int]
      have hpw : (fun x : E ↦ ‖Real.cos ⟪x, ξ⟫_ℝ • ξ - (mc / V) • ξ‖ ^ 2 +
            ‖Real.sin ⟪x, ξ⟫_ℝ • ξ - (ms / V) • ξ‖ ^ 2) =
          fun x : E ↦ ((1 + (mc ^ 2 + ms ^ 2) / V ^ 2) -
            (2 * (mc / V) * Real.cos ⟪x, ξ⟫_ℝ +
              2 * (ms / V) * Real.sin ⟪x, ξ⟫_ℝ)) * ‖ξ‖ ^ 2 := by
        ext x
        rw [← sub_smul, ← sub_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs]
        have hcs := Real.cos_sq_add_sin_sq ⟪x, ξ⟫_ℝ
        have h1 : (Real.cos ⟪x, ξ⟫_ℝ - mc / V) ^ 2 * ‖ξ‖ ^ 2 +
            (Real.sin ⟪x, ξ⟫_ℝ - ms / V) ^ 2 * ‖ξ‖ ^ 2 =
            ((1 + (mc / V) ^ 2 + (ms / V) ^ 2) -
              (2 * (mc / V) * Real.cos ⟪x, ξ⟫_ℝ +
                2 * (ms / V) * Real.sin ⟪x, ξ⟫_ℝ)) * ‖ξ‖ ^ 2 := by
          linear_combination ‖ξ‖ ^ 2 * hcs
        rw [h1]
        congr 1
        ring
      have hlin_int : Integrable
          (fun x : E ↦ 2 * (mc / V) * Real.cos ⟪x, ξ⟫_ℝ + 2 * (ms / V) * Real.sin ⟪x, ξ⟫_ℝ)
          (volume.restrict (Omega : Set E)) :=
        (hc_int.const_mul (2 * (mc / V))).add (hs_int.const_mul (2 * (ms / V)))
      rw [hpw, integral_mul_const, integral_sub (integrable_const _) hlin_int,
        integral_add (hc_int.const_mul _) (hs_int.const_mul _),
        integral_const_mul, integral_const_mul]
      have hconst_int : (∫ _ in (Omega : Set E), (1 + (mc ^ 2 + ms ^ 2) / V ^ 2)) =
          V * (1 + (mc ^ 2 + ms ^ 2) / V ^ 2) := by
        simp [Measure.real, V]
      rw [hconst_int, hm_norm]
      have hV_ne : V ≠ 0 := hV_pos.ne'
      field_simp [hV_ne]
      ring
    rw [hnorm_centered] at hle
    have hξ_ne : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
    have hpi_ne : (2 * Real.pi) ^ n ≠ 0 := by positivity
    refine hle.trans_eq ?_
    field_simp [hξ_ne, hpi_ne]

/-- Pointwise dominance showing that the zero-mean-refined envelope is never larger than the radial
frequency envelope whenever $L \ge 0$. -/
theorem zeroMeanFrequencyEnvelope_le_radialFrequencyEnvelope {n : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin n))) {L : ℝ} (hL : 0 ≤ L)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    zeroMeanFrequencyEnvelope Omega L ξ ≤
      radialFrequencyEnvelope n
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).real
          (Omega : Set (EuclideanSpace ℝ (Fin n)))) L ‖ξ‖ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [norm_zero, zeroMeanFrequencyEnvelope_zero, radialFrequencyEnvelope_zero]
  · rw [zeroMeanFrequencyEnvelope_of_ne_zero Omega L hξ,
      radialFrequencyEnvelope_of_ne_zero (norm_ne_zero_iff.2 hξ)]
    refine mul_le_mul_of_nonneg_left (min_le_min_left 1 ?_) (by positivity)
    have hL_div_nn : 0 ≤ L / ‖ξ‖ ^ 2 := by positivity
    have hsub_le : 1 - ‖domainFourierFactor Omega ξ‖ ^ 2 /
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).real
          (Omega : Set (EuclideanSpace ℝ (Fin n)))) ^ 2 ≤ 1 :=
      sub_le_self 1 (by positivity)
    exact mul_le_of_le_one_right hL_div_nn hsub_le

end FrequencyEnvelopes

end Papers.arxiv_2609_23923

end
