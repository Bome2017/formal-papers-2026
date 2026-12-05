module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Federico Umbricht, Diana Rubio,
   "Regularization operators for identifying the unknown source in the time-fractional
   convection-diffusion-reaction equation", arXiv:2604.03055 (v1),
   https://arxiv.org/abs/2604.03055, DOI: https://doi.org/10.1016/j.jco.2025.102013. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
public import Mathlib.Analysis.Distribution.Sobolev

/-!
# Core Definitions for Time-Fractional Source Identification and Regularization

This module defines the shared mathematical objects, operators, frequency multipliers, error
constants, fractional Sobolev norms, and classical PDE solution predicate for the inverse source
identification problem in the linear time-fractional convection-diffusion-reaction equation studied
in `arXiv:2604.03055v1`.

All Fourier operators reuse `MeasureTheory.bochnerFourier`, `MeasureTheory.bochnerFourierInv`, and
`MeasureTheory.Lp.bochnerPlancherelEquivReal` on `Lp ℂ 2 (volume : Measure ℝ)`. The Caputo
time-fractional derivative of order $0 < \alpha \le 1$ reuses `MeasureTheory.caputoDeriv` anchored
at $0$ for $0 < \alpha < 1$ and coincides with `deriv` at $\alpha = 1$. The angular-frequency
Sobolev membership predicate `MemSobolevHp` is bridged to Mathlib's canonical
`TemperedDistribution.MemSobolev`.

## Main declarations

* `Papers.«arxiv-2604.03055».fourierIntegral`,
  `Papers.«arxiv-2604.03055».fourierAntitransformIntegral`,
  `Papers.«arxiv-2604.03055».fourierL2`, `Papers.«arxiv-2604.03055».fourierInvL2`,
  `Papers.«arxiv-2604.03055».realToComplexL2`: angular-frequency integral and unitary
  $L^2(\mathbb{R})$ Fourier transforms and isometric real-to-complex $L^2(\mathbb{R})$ embedding.
* `Papers.«arxiv-2604.03055».caputoTimeDeriv`: Caputo fractional derivative of order
  $0 < \alpha \le 1$ anchored at $0^+$, with integral representation for $\alpha < 1$, classical
  derivative value at $\alpha = 1$, and left-continuity as $\alpha \to 1^-$.
* `Papers.«arxiv-2604.03055».freqZ`, `Papers.«arxiv-2604.03055».charRootH`,
  `Papers.«arxiv-2604.03055».invSourceSymbol`, `Papers.«arxiv-2604.03055».regFilterDenom`,
  `Papers.«arxiv-2604.03055».regSymbol`: frequency multipliers $z(\xi)$, $h(\xi)$, $\Lambda(\xi)$,
  and $R_\mu^i(\xi)$ for the three regularization families ($i \in \{0, 1, 2\}$ corresponding to
  $R_\mu^1, R_\mu^2, R_\mu^3$).
* `Papers.«arxiv-2604.03055».auxConstN`, `Papers.«arxiv-2604.03055».spatialDecayN`,
  `Papers.«arxiv-2604.03055».regBoundM`, `Papers.«arxiv-2604.03055».errConstK`,
  `Papers.«arxiv-2604.03055».aprioriMu`: analytical error constants $n_i(\alpha)$, $N$, $M_i$,
  $K_i$, and the a priori regularization parameter rule $\mu(\delta)$.
* `Papers.«arxiv-2604.03055».MemSobolevHp`, `Papers.«arxiv-2604.03055».sobolevHpNorm`,
  `Papers.«arxiv-2604.03055».memSobolevHp_iff_memSobolev`: fractional Sobolev membership and norm on
  $H^p(\mathbb{R})$, together with equivalence to `TemperedDistribution.MemSobolev p 2`.
* `Papers.«arxiv-2604.03055».IsParabolicProblemSolution`: classical solution predicate for the
  initial-boundary value problem with interior observation at $x_0$.

## Source correspondence

* `Paper_GU_DR_17DIC2025.tex` (`arXiv:2604.03055v1`):
  * `\label{Ec_1_Mod}`, `\label{Ec.Fracc}`, `\label{Gamma}`, `\label{C_I}`, `\label{Cota_u}`,
    `\label{Med_Ruidosas}`, `\label{transpeqn}`: `caputoTimeDeriv`, `caputoTimeDeriv_of_lt_one`,
    `caputoTimeDeriv_one`, `gamma_eq_euler_integral`, `IsParabolicProblemSolution`.
  * `\label{DefTransf}`, `\label{defantitransfn}`, and following Note (lines 309--329):
    `fourierIntegral`, `fourierAntitransformIntegral`, `fourierL2`, `fourierInvL2`,
    `norm_fourierL2`, `fourierL2_bijective`, `coeFn_fourierL2_toLp`.
  * `\label{z}`, `\label{h}`, `\label{Lambda}`, `\label{familyR}`: `freqZ`, `charRootH`,
    `invSourceSymbol`, `regFilterDenom`, `regSymbol`.
  * `\label{n's}`, `\label{N}`, `\label{M's}`, `\label{mureg}`: `auxConstN`, `spatialDecayN`,
    `regBoundM`, `errConstK`, `aprioriMu`.
  * `\label{Boundf}` (lines 975--981): `MemSobolevHp`, `sobolevHpNorm`,
    `memSobolevHp_iff_memSobolev`.
-/

public section
noncomputable section

namespace Papers.arxiv_2604_03055

open MeasureTheory Real Set Filter Complex
open scoped ENNReal FourierTransform InnerProductSpace Topology SchwartzMap
  BoundedContinuousFunction

/-! ### Unitary Angular-Frequency Fourier Transform on $L^2(\mathbb{R})$ -/

/-- The angular-frequency Fourier integral on $\mathbb{R}$ with normalization $(2\pi)^{-1/2}$:
$\widehat{g}(\xi) = (2\pi)^{-1/2} \int_{-\infty}^{\infty} e^{-i \xi t} g(t)\,\mathrm{d}t$. -/
def fourierIntegral (g : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  MeasureTheory.bochnerFourier g ξ

theorem fourierIntegral_def (g : ℝ → ℂ) (ξ : ℝ) :
    fourierIntegral g ξ = MeasureTheory.bochnerFourier g ξ := by
  unfold fourierIntegral; rfl

/-- Explicit integral formula for `fourierIntegral` with prefactor $1 / \sqrt{2\pi}$. -/
theorem fourierIntegral_eq (g : ℝ → ℂ) (ξ : ℝ) :
    fourierIntegral g ξ =
      (1 / √(2 * Real.pi) : ℂ) * ∫ t : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * g t := by
  rw [fourierIntegral_def, MeasureTheory.bochnerFourier_def, Module.finrank_self]
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  have hrpow : ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) = (√(2 * Real.pi))⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hpi, ← Real.sqrt_eq_rpow]
  rw [Nat.cast_one, hrpow, Complex.real_smul, Complex.ofReal_inv, one_div]
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp [RCLike.inner_apply, smul_eq_mul, mul_comm, mul_left_comm]

/-- The angular-frequency inverse Fourier integral on $\mathbb{R}$ with normalization
$(2\pi)^{-1/2}$:
$g(t) = (2\pi)^{-1/2} \int_{-\infty}^{\infty} e^{i \xi t} \widehat{g}(\xi)\,\mathrm{d}\xi$. -/
def fourierAntitransformIntegral (gHat : ℝ → ℂ) (t : ℝ) : ℂ :=
  MeasureTheory.bochnerFourierInv gHat t

theorem fourierAntitransformIntegral_def (gHat : ℝ → ℂ) (t : ℝ) :
    fourierAntitransformIntegral gHat t = MeasureTheory.bochnerFourierInv gHat t := by
  unfold fourierAntitransformIntegral; rfl

/-- Explicit integral formula for `fourierAntitransformIntegral` with prefactor
$1 / \sqrt{2\pi}$. -/
theorem fourierAntitransformIntegral_eq (gHat : ℝ → ℂ) (t : ℝ) :
    fourierAntitransformIntegral gHat t =
      (1 / √(2 * Real.pi) : ℂ) *
        ∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * gHat ξ := by
  rw [fourierAntitransformIntegral_def, MeasureTheory.bochnerFourierInv_def, Module.finrank_self]
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  have hrpow : ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) = (√(2 * Real.pi))⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hpi, ← Real.sqrt_eq_rpow]
  rw [Nat.cast_one, hrpow, Complex.real_smul, Complex.ofReal_inv, one_div]
  congr 1
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp [RCLike.inner_apply, smul_eq_mul, mul_comm, mul_left_comm]

/-- The unitary Plancherel Fourier transform on $L^2(\mathbb{R}; \mathbb{C})$, extending
`fourierIntegral` continuously and isometrically from $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ to
$L^2(\mathbb{R})$. -/
def fourierL2 : Lp (α := ℝ) ℂ 2 volume ≃ₗᵢ[ℂ] Lp (α := ℝ) ℂ 2 volume :=
  MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ

theorem fourierL2_def : fourierL2 = MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ := by
  unfold fourierL2; rfl

/-- The unitary inverse Plancherel Fourier transform on $L^2(\mathbb{R}; \mathbb{C})$. -/
def fourierInvL2 : Lp (α := ℝ) ℂ 2 volume ≃ₗᵢ[ℂ] Lp (α := ℝ) ℂ 2 volume :=
  fourierL2.symm

theorem fourierInvL2_def : fourierInvL2 = fourierL2.symm := by
  unfold fourierInvL2; rfl

@[simp, grind =]
theorem fourierInvL2_fourierL2 (g : Lp (α := ℝ) ℂ 2 volume) :
    fourierInvL2 (fourierL2 g) = g := by
  rw [fourierInvL2_def]
  exact fourierL2.symm_apply_apply g

@[simp, grind =]
theorem fourierL2_fourierInvL2 (g : Lp (α := ℝ) ℂ 2 volume) :
    fourierL2 (fourierInvL2 g) = g := by
  rw [fourierInvL2_def]
  exact fourierL2.apply_symm_apply g

/-- Plancherel norm preservation on $L^2(\mathbb{R})$. -/
@[grind =]
theorem norm_fourierL2 (g : Lp (α := ℝ) ℂ 2 volume) : ‖fourierL2 g‖ = ‖g‖ :=
  fourierL2.norm_map g

/-- Plancherel norm preservation for the inverse transform on $L^2(\mathbb{R})$. -/
@[grind =]
theorem norm_fourierInvL2 (g : Lp (α := ℝ) ℂ 2 volume) : ‖fourierInvL2 g‖ = ‖g‖ :=
  fourierInvL2.norm_map g

/-- Parseval inner-product preservation on $L^2(\mathbb{R})$. -/
theorem inner_fourierL2 (f g : Lp (α := ℝ) ℂ 2 volume) :
    ⟪fourierL2 f, fourierL2 g⟫_ℂ = ⟪f, g⟫_ℂ :=
  fourierL2.inner_map_map f g

/-- The $L^2(\mathbb{R})$ Fourier transform is bijective. -/
theorem fourierL2_bijective : Function.Bijective fourierL2 :=
  fourierL2.bijective

/-- On $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, `fourierL2` agrees almost everywhere with the
integral transform `fourierIntegral`. -/
theorem coeFn_fourierL2_toLp {g : ℝ → ℂ} (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    (fourierL2 (hg₂.toLp g) : ℝ → ℂ) =ᵐ[volume] fourierIntegral g := by
  have hfun : fourierIntegral g = MeasureTheory.bochnerFourier g :=
    funext (fourierIntegral_def g)
  rw [fourierL2_def, hfun]
  exact hg₁.coeFn_bochnerPlancherelEquiv_toLp hg₂

/-- On $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, `fourierInvL2` agrees almost everywhere with the
inverse integral transform `fourierAntitransformIntegral`. -/
theorem coeFn_fourierInvL2_toLp {g : ℝ → ℂ} (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    (fourierInvL2 (hg₂.toLp g) : ℝ → ℂ) =ᵐ[volume] fourierAntitransformIntegral g := by
  have hfun : fourierAntitransformIntegral g = MeasureTheory.bochnerFourierInv g :=
    funext (fourierAntitransformIntegral_def g)
  rw [fourierInvL2_def, fourierL2_def, hfun]
  exact hg₁.coeFn_bochnerPlancherelEquiv_symm_toLp hg₂

private lemma norm_sq_Lp_two_rclike {𝕜 : Type*} [RCLike 𝕜] (g : Lp (α := ℝ) 𝕜 2 volume) :
    ‖g‖ ^ 2 = ∫ t : ℝ, ‖(g : ℝ → 𝕜) t‖ ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜) g, MeasureTheory.L2.inner_def,
    ← integral_re (MeasureTheory.L2.integrable_inner g g)]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜) ((g : ℝ → 𝕜) t)).symm

/-- Integral representation of the squared $L^2(\mathbb{R})$ norm. -/
theorem norm_sq_Lp_two_eq_integral (g : Lp (α := ℝ) ℂ 2 volume) :
    ‖g‖ ^ 2 = ∫ t : ℝ, ‖(g : ℝ → ℂ) t‖ ^ 2 :=
  norm_sq_Lp_two_rclike g

/-- Isometric $\mathbb{R}$-linear embedding of real-valued $L^2(\mathbb{R}; \mathbb{R})$ into
complex-valued $L^2(\mathbb{R}; \mathbb{C})$. -/
def realToComplexL2 : Lp (α := ℝ) ℝ 2 volume →ₗᵢ[ℝ] Lp (α := ℝ) ℂ 2 volume where
  toLinearMap := (Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ)).toLinearMap
  norm_map' g := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_Lp_two_rclike, norm_sq_Lp_two_rclike]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure ℝ)) g]
      with t ht
    change ‖(((Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ)) g : Lp ℂ 2 volume) : ℝ → ℂ) t‖ ^ 2
      = ‖(g : ℝ → ℝ) t‖ ^ 2
    rw [ht, Complex.ofRealCLM_apply, Complex.norm_real]

@[grind =]
theorem norm_realToComplexL2 (g : Lp (α := ℝ) ℝ 2 volume) : ‖realToComplexL2 g‖ = ‖g‖ :=
  realToComplexL2.norm_map g

theorem coeFn_realToComplexL2 (g : Lp (α := ℝ) ℝ 2 volume) :
    (realToComplexL2 g : ℝ → ℂ) =ᵐ[volume] fun t ↦ ((g : ℝ → ℝ) t : ℂ) := by
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure ℝ)) g]
    with t ht
  exact ht

theorem realToComplexL2_toLp {g : ℝ → ℝ} (hg : MemLp g 2 volume)
    (hm : MemLp (fun t ↦ (g t : ℂ)) 2 volume) :
    realToComplexL2 (hg.toLp g) = hm.toLp (fun t ↦ (g t : ℂ)) := by
  apply Lp.ext
  filter_upwards [coeFn_realToComplexL2 (hg.toLp g), hg.coeFn_toLp, hm.coeFn_toLp]
    with t h1 h2 h3
  rw [h1, h2, h3]

/-! ### Caputo Time-Fractional Derivative of Order $0 < \alpha \le 1$ -/

/-- The Caputo fractional derivative $\partial_{0^+}^\alpha g(t)$ of order $0 < \alpha \le 1$
anchored at $0$, defined as $\frac{1}{\Gamma(1 - \alpha)} \int_0^t g'(s) (t - s)^{-\alpha}\,ds$
for $\alpha \ne 1$ and $g'(t)$ for $\alpha = 1$. -/
def caputoTimeDeriv (α : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  if α = 1 then deriv g t else MeasureTheory.caputoDeriv α 0 g t

theorem caputoTimeDeriv_def (α : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    caputoTimeDeriv α g t = if α = 1 then deriv g t else MeasureTheory.caputoDeriv α 0 g t := by
  unfold caputoTimeDeriv; rfl

@[simp, grind =]
theorem caputoTimeDeriv_one (g : ℝ → ℝ) (t : ℝ) :
    caputoTimeDeriv 1 g t = deriv g t := by
  simp [caputoTimeDeriv]

theorem caputoTimeDeriv_of_ne_one {α : ℝ} (hα : α ≠ 1) (g : ℝ → ℝ) (t : ℝ) :
    caputoTimeDeriv α g t = MeasureTheory.caputoDeriv α 0 g t := by
  simp [caputoTimeDeriv, hα]

/-- Integral formula for `caputoTimeDeriv` when $\alpha < 1$, matching the Caputo integral
definition on $(0, t)$. -/
theorem caputoTimeDeriv_of_lt_one {α : ℝ} (hα : α < 1) (g : ℝ → ℝ) (t : ℝ) :
    caputoTimeDeriv α g t =
      1 / Real.Gamma (1 - α) * ∫ s in Ioo 0 t, deriv g s / (t - s) ^ α := by
  rw [caputoTimeDeriv_of_ne_one hα.ne, MeasureTheory.caputoDeriv_def,
    MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hts : 0 < t - s := sub_pos.mpr hs.2
  rw [smul_eq_mul, show 1 - α - 1 = -α by ring, Real.rpow_neg hts.le]
  ring

/-- Left-continuity of the Caputo fractional derivative as $\alpha \to 1^-$. -/
theorem tendsto_caputoTimeDeriv_nhdsLT_one {t : ℝ} {g : ℝ → ℝ} (ht : 0 < t)
    (hg : ContinuousOn (deriv g) (Icc 0 t)) :
    Tendsto (fun α ↦ caputoTimeDeriv α g t) (𝓝[<] 1) (𝓝 (caputoTimeDeriv 1 g t)) := by
  rw [caputoTimeDeriv_one]
  refine (MeasureTheory.tendsto_caputoDeriv_nhdsLT_one ht hg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : α < 1)
  exact (caputoTimeDeriv_of_ne_one hα.ne g t).symm

/-- Euler's integral representation of the complex Gamma function for $\mathrm{Re}(z) > 0$. -/
theorem gamma_eq_euler_integral {z : ℂ} (hz : 0 < z.re) :
    Complex.Gamma z = ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) * Complex.exp (-t) := by
  rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]

/-! ### Frequency Multipliers, Regularization Symbols, and Error Constants -/

/-- The reaction-frequency symbol $z(\xi) = \nu + (i \xi)^\alpha$. -/
def freqZ (ν α ξ : ℝ) : ℂ :=
  (ν : ℂ) + (Complex.I * (ξ : ℂ)) ^ (α : ℂ)

theorem freqZ_def (ν α ξ : ℝ) :
    freqZ ν α ξ = (ν : ℂ) + (Complex.I * (ξ : ℂ)) ^ (α : ℂ) := by
  unfold freqZ; rfl

@[simp, grind =]
theorem freqZ_apply (ν α ξ : ℝ) :
    freqZ ν α ξ = (ν : ℂ) + (Complex.I * (ξ : ℂ)) ^ (α : ℂ) := by
  unfold freqZ; rfl

/-- The spatial characteristic decay root
$h(\xi) = \frac{-\beta + \sqrt{\beta^2 + 4 \omega z(\xi)}}{2 \omega}$. -/
def charRootH (ω β ν α ξ : ℝ) : ℂ :=
  (-(β : ℂ) + ((β : ℂ) ^ 2 + 4 * (ω : ℂ) * freqZ ν α ξ) ^ (1 / 2 : ℂ)) / (2 * (ω : ℂ))

theorem charRootH_def (ω β ν α ξ : ℝ) :
    charRootH ω β ν α ξ =
      (-(β : ℂ) + ((β : ℂ) ^ 2 + 4 * (ω : ℂ) * freqZ ν α ξ) ^ (1 / 2 : ℂ)) / (2 * (ω : ℂ)) := by
  unfold charRootH; rfl

/-- The unbounded inverse source symbol $\Lambda(\xi) = \frac{z(\xi)}{1 - e^{-h(\xi) x_0}}$. -/
def invSourceSymbol (ω β ν x₀ α ξ : ℝ) : ℂ :=
  freqZ ν α ξ / (1 - Complex.exp (-charRootH ω β ν α ξ * (x₀ : ℂ)))

theorem invSourceSymbol_def (ω β ν x₀ α ξ : ℝ) :
    invSourceSymbol ω β ν x₀ α ξ =
      freqZ ν α ξ / (1 - Complex.exp (-charRootH ω β ν α ξ * (x₀ : ℂ))) := by
  unfold invSourceSymbol; rfl

/-- Real positive filter denominator for the three regularization families ($i \in \{0, 1, 2\}$
corresponding to $1 + \mu^2 \xi^2$, $1 + \mu^2 \xi^4$, and $e^{\mu^2 \xi^2 / 4}$). -/
def regFilterDenom (i : Fin 3) (μ ξ : ℝ) : ℝ :=
  match i with
  | ⟨0, _⟩ => 1 + μ ^ 2 * ξ ^ 2
  | ⟨1, _⟩ => 1 + μ ^ 2 * ξ ^ 4
  | ⟨2, _⟩ => Real.exp (μ ^ 2 * ξ ^ 2 / 4)

theorem regFilterDenom_def (i : Fin 3) (μ ξ : ℝ) :
    regFilterDenom i μ ξ =
      match i with
      | ⟨0, _⟩ => 1 + μ ^ 2 * ξ ^ 2
      | ⟨1, _⟩ => 1 + μ ^ 2 * ξ ^ 4
      | ⟨2, _⟩ => Real.exp (μ ^ 2 * ξ ^ 2 / 4) := by
  unfold regFilterDenom; rfl

@[simp, grind =]
theorem regFilterDenom_zero (μ ξ : ℝ) : regFilterDenom 0 μ ξ = 1 + μ ^ 2 * ξ ^ 2 := by
  unfold regFilterDenom; rfl

@[simp, grind =]
theorem regFilterDenom_one (μ ξ : ℝ) : regFilterDenom 1 μ ξ = 1 + μ ^ 2 * ξ ^ 4 := by
  unfold regFilterDenom; rfl

@[simp, grind =]
theorem regFilterDenom_two (μ ξ : ℝ) :
    regFilterDenom 2 μ ξ = Real.exp (μ ^ 2 * ξ ^ 2 / 4) := by
  unfold regFilterDenom; rfl

theorem one_le_regFilterDenom (i : Fin 3) (μ ξ : ℝ) : 1 ≤ regFilterDenom i μ ξ := by
  fin_cases i
  · simp only [Fin.zero_eta, regFilterDenom_zero]
    nlinarith [sq_nonneg (μ * ξ)]
  · simp only [Fin.mk_one, regFilterDenom_one]
    have h4 : 0 ≤ μ ^ 2 * ξ ^ 4 := by positivity
    linarith
  · simp only [Fin.reduceFinMk, regFilterDenom_two]
    exact Real.one_le_exp (by positivity)

theorem regFilterDenom_pos (i : Fin 3) (μ ξ : ℝ) : 0 < regFilterDenom i μ ξ :=
  lt_of_lt_of_le zero_lt_one (one_le_regFilterDenom i μ ξ)

/-- Frequency multiplier symbol $R_\mu^i(\xi) = \Lambda(\xi) / D_\mu^i(\xi)$ for the three
regularization families ($i \in \{0, 1, 2\}$ corresponding to $R_\mu^1, R_\mu^2, R_\mu^3$). -/
def regSymbol (i : Fin 3) (ω β ν x₀ α μ ξ : ℝ) : ℂ :=
  invSourceSymbol ω β ν x₀ α ξ / (regFilterDenom i μ ξ : ℂ)

theorem regSymbol_def (i : Fin 3) (ω β ν x₀ α μ ξ : ℝ) :
    regSymbol i ω β ν x₀ α μ ξ =
      invSourceSymbol ω β ν x₀ α ξ / (regFilterDenom i μ ξ : ℂ) := by
  unfold regSymbol; rfl

@[simp, grind =]
theorem regSymbol_zero (ω β ν x₀ α μ ξ : ℝ) :
    regSymbol 0 ω β ν x₀ α μ ξ =
      invSourceSymbol ω β ν x₀ α ξ / (1 + (μ : ℂ) ^ 2 * (ξ : ℂ) ^ 2) := by
  simp [regSymbol]

@[simp, grind =]
theorem regSymbol_one (ω β ν x₀ α μ ξ : ℝ) :
    regSymbol 1 ω β ν x₀ α μ ξ =
      invSourceSymbol ω β ν x₀ α ξ / (1 + (μ : ℂ) ^ 2 * (ξ : ℂ) ^ 4) := by
  simp [regSymbol]

@[simp, grind =]
theorem regSymbol_two (ω β ν x₀ α μ ξ : ℝ) :
    regSymbol 2 ω β ν x₀ α μ ξ =
      invSourceSymbol ω β ν x₀ α ξ / Complex.exp ((μ : ℂ) ^ 2 * (ξ : ℂ) ^ 2 / 4) := by
  simp [regSymbol, Complex.ofReal_exp]

/-- Auxiliary fractional-order constants $n_1(\alpha), n_2(\alpha), n_3(\alpha)$ controlling the
maxima of the regularized frequency multipliers ($i \in \{0, 1, 2\}$). -/
def auxConstN (i : Fin 3) (α : ℝ) : ℝ :=
  match i with
  | ⟨0, _⟩ => (2 - α) / 2 * (α / (2 - α)) ^ (α / 2)
  | ⟨1, _⟩ => (4 - α) / 4 * (α / (4 - α)) ^ (α / 4)
  | ⟨2, _⟩ => (2 * α) ^ (α / 2) / Real.exp (α / 2)

theorem auxConstN_def (i : Fin 3) (α : ℝ) :
    auxConstN i α =
      match i with
      | ⟨0, _⟩ => (2 - α) / 2 * (α / (2 - α)) ^ (α / 2)
      | ⟨1, _⟩ => (4 - α) / 4 * (α / (4 - α)) ^ (α / 4)
      | ⟨2, _⟩ => (2 * α) ^ (α / 2) / Real.exp (α / 2) := by
  unfold auxConstN; rfl

@[simp, grind =]
theorem auxConstN_zero (α : ℝ) :
    auxConstN 0 α = (2 - α) / 2 * (α / (2 - α)) ^ (α / 2) := by
  unfold auxConstN; rfl

@[simp, grind =]
theorem auxConstN_one (α : ℝ) :
    auxConstN 1 α = (4 - α) / 4 * (α / (4 - α)) ^ (α / 4) := by
  unfold auxConstN; rfl

@[simp, grind =]
theorem auxConstN_two (α : ℝ) :
    auxConstN 2 α = (2 * α) ^ (α / 2) / Real.exp (α / 2) := by
  unfold auxConstN; rfl

theorem auxConstN_pos (i : Fin 3) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    0 < auxConstN i α := by
  fin_cases i
  · simp only [Fin.zero_eta, auxConstN_zero]
    have h2 : 0 < 2 - α := by linarith
    positivity
  · simp only [Fin.mk_one, auxConstN_one]
    have h4 : 0 < 4 - α := by linarith
    positivity
  · simp only [Fin.reduceFinMk, auxConstN_two]
    positivity

/-- Dimensionless zero-frequency spatial decay parameter
$N(\omega, \beta, \nu, x_0) = \frac{x_0}{2\omega}\left(-\beta + \sqrt{\beta^2 + 4\omega\nu}\right)$.
-/
def spatialDecayN (ω β ν x₀ : ℝ) : ℝ :=
  x₀ / (2 * ω) * (-β + √(β ^ 2 + 4 * ω * ν))

theorem spatialDecayN_def (ω β ν x₀ : ℝ) :
    spatialDecayN ω β ν x₀ = x₀ / (2 * ω) * (-β + √(β ^ 2 + 4 * ω * ν)) := by
  unfold spatialDecayN; rfl

theorem spatialDecayN_pos {ω β ν x₀ : ℝ} (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) (hx₀ : 0 < x₀) :
    0 < spatialDecayN ω β ν x₀ := by
  rw [spatialDecayN_def]
  have hlt : β < √(β ^ 2 + 4 * ω * ν) := by
    have hsq : √(β ^ 2) < √(β ^ 2 + 4 * ω * ν) :=
      Real.sqrt_lt_sqrt (sq_nonneg β) (by nlinarith)
    rwa [Real.sqrt_sq hβ.le] at hsq
  exact mul_pos (div_pos hx₀ (by positivity)) (by linarith)

/-- Regularization operator norm constant
$M_i = 2 (\nu + n_i(\alpha)) \max\{1, 1 / N\}$. -/
def regBoundM (i : Fin 3) (ω β ν x₀ α : ℝ) : ℝ :=
  2 * (ν + auxConstN i α) * max 1 (1 / spatialDecayN ω β ν x₀)

theorem regBoundM_def (i : Fin 3) (ω β ν x₀ α : ℝ) :
    regBoundM i ω β ν x₀ α =
      2 * (ν + auxConstN i α) * max 1 (1 / spatialDecayN ω β ν x₀) := by
  unfold regBoundM; rfl

theorem regBoundM_pos (i : Fin 3) {ω β ν x₀ α : ℝ} (hν : 0 < ν) (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    0 < regBoundM i ω β ν x₀ α := by
  rw [regBoundM_def]
  have hn := auxConstN_pos i hα₀ hα₁
  have hmax : 0 < max (1 : ℝ) (1 / spatialDecayN ω β ν x₀) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  positivity

/-- Analytical estimation error constant $K_i = C + \delta_M M_i$ (independent of $\delta$). -/
def errConstK (i : Fin 3) (ω β ν x₀ α δM C : ℝ) : ℝ :=
  C + δM * regBoundM i ω β ν x₀ α

theorem errConstK_def (i : Fin 3) (ω β ν x₀ α δM C : ℝ) :
    errConstK i ω β ν x₀ α δM C = C + δM * regBoundM i ω β ν x₀ α := by
  unfold errConstK; rfl

theorem errConstK_pos (i : Fin 3) {ω β ν x₀ α δM C : ℝ} (hν : 0 < ν) (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (hδM : 0 < δM) (hC : 0 < C) :
    0 < errConstK i ω β ν x₀ α δM C := by
  rw [errConstK_def]
  have hM := regBoundM_pos (ω := ω) (β := β) (x₀ := x₀) i hν hα₀ hα₁
  positivity

/-- A priori regularization parameter selection rule
$\mu(\delta) = (\delta / \delta_M)^{1 / (p + 2)}$, satisfying
$\mu^2 = (\delta / \delta_M)^{2 / (p + 2)} < 1$ for $0 < \delta < \delta_M$ and $p > 0$. -/
def aprioriMu (p δ δM : ℝ) : ℝ :=
  (δ / δM) ^ (1 / (p + 2))

theorem aprioriMu_def (p δ δM : ℝ) :
    aprioriMu p δ δM = (δ / δM) ^ (1 / (p + 2)) := by
  unfold aprioriMu; rfl

theorem aprioriMu_pos {p δ δM : ℝ} (hδ : 0 < δ) (hδM : 0 < δM) :
    0 < aprioriMu p δ δM := by
  rw [aprioriMu_def]
  exact Real.rpow_pos_of_pos (div_pos hδ hδM) _

theorem aprioriMu_lt_one {p δ δM : ℝ} (hp : 0 < p) (hδ : 0 < δ) (hδlt : δ < δM) :
    aprioriMu p δ δM < 1 := by
  rw [aprioriMu_def]
  have hδM : 0 < δM := hδ.trans hδlt
  exact Real.rpow_lt_one (div_nonneg hδ.le hδM.le) ((div_lt_one hδM).mpr hδlt) (by positivity)

theorem aprioriMu_sq {p δ δM : ℝ} (hδ : 0 ≤ δ) (hδM : 0 ≤ δM) :
    aprioriMu p δ δM ^ 2 = (δ / δM) ^ (2 / (p + 2)) := by
  rw [aprioriMu_def, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hδ hδM)]
  congr 1
  norm_num
  ring

/-! ### Fractional Sobolev Space $H^p(\mathbb{R})$ and Equivalence to `MemSobolev` -/

/-- Membership of $f \in L^2(\mathbb{R}; \mathbb{C})$ in the fractional Sobolev space
$H^p(\mathbb{R})$ via integrability of $|\widehat{f}(\xi)|^2 (1 + \xi^2)^p$. -/
def MemSobolevHp (p : ℝ) (f : Lp (α := ℝ) ℂ 2 volume) : Prop :=
  Integrable (fun ξ : ℝ ↦ ‖(fourierL2 f : ℝ → ℂ) ξ‖ ^ 2 * (1 + ξ ^ 2) ^ p) volume

@[simp, grind =]
theorem memSobolevHp_iff (p : ℝ) (f : Lp (α := ℝ) ℂ 2 volume) :
    MemSobolevHp p f ↔
      Integrable (fun ξ : ℝ ↦ ‖(fourierL2 f : ℝ → ℂ) ξ‖ ^ 2 * (1 + ξ ^ 2) ^ p) volume := by
  unfold MemSobolevHp; rfl

/-- The fractional Sobolev norm $\|f\|_{H^p(\mathbb{R})} =
\left(\int_{-\infty}^{\infty} |\widehat{f}(\xi)|^2 (1 + \xi^2)^p\,\mathrm{d}\xi\right)^{1/2}$
for $f \in H^p(\mathbb{R})$. -/
def sobolevHpNorm (p : ℝ) (f : Lp (α := ℝ) ℂ 2 volume) : ℝ :=
  √(∫ ξ : ℝ, ‖(fourierL2 f : ℝ → ℂ) ξ‖ ^ 2 * (1 + ξ ^ 2) ^ p)

theorem sobolevHpNorm_def (p : ℝ) (f : Lp (α := ℝ) ℂ 2 volume) :
    sobolevHpNorm p f = √(∫ ξ : ℝ, ‖(fourierL2 f : ℝ → ℂ) ξ‖ ^ 2 * (1 + ξ ^ 2) ^ p) := by
  unfold sobolevHpNorm; rfl

theorem sobolevHpNorm_nonneg (p : ℝ) (f : Lp (α := ℝ) ℂ 2 volume) :
    0 ≤ sobolevHpNorm p f := by
  rw [sobolevHpNorm_def]
  exact Real.sqrt_nonneg _

theorem sobolevHpNorm_sq (p : ℝ) (f : Lp (α := ℝ) ℂ 2 volume) :
    sobolevHpNorm p f ^ 2 = ∫ ξ : ℝ, ‖(fourierL2 f : ℝ → ℂ) ξ‖ ^ 2 * (1 + ξ ^ 2) ^ p := by
  rw [sobolevHpNorm_def]
  exact Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity)

theorem memSobolevHp_zero_right (p : ℝ) : MemSobolevHp p 0 := by
  rw [memSobolevHp_iff]
  have hae : (fun ξ : ℝ ↦ ‖(fourierL2 0 : ℝ → ℂ) ξ‖ ^ 2 * (1 + ξ ^ 2) ^ p) =ᵐ[volume] 0 := by
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ hξ
    rw [hξ]
    simp
  exact (integrable_zero ℝ ℝ volume).congr hae.symm

@[simp]
theorem sobolevHpNorm_zero_right (p : ℝ) : sobolevHpNorm p 0 = 0 := by
  rw [sobolevHpNorm_def, map_zero]
  have hae : (fun ξ : ℝ ↦
      ‖((0 : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2 * (1 + ξ ^ 2) ^ p) =ᵐ[volume]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ hξ
    rw [hξ]
    simp
  rw [integral_congr_ae hae]
  simp

private lemma one_add_mul_two_pi_sq_bounds (η : ℝ) :
    1 + η ^ 2 ≤ 1 + (2 * Real.pi * η) ^ 2 ∧
      1 + (2 * Real.pi * η) ^ 2 ≤ (2 * Real.pi) ^ 2 * (1 + η ^ 2) := by
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hsq : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith
  constructor <;> nlinarith [sq_nonneg η]

/-- Equivalence between the angular-frequency $H^p(\mathbb{R})$ membership `MemSobolevHp p f` and
Mathlib's canonical distributional Bessel-potential Sobolev space
`TemperedDistribution.MemSobolev p 2 (f : 𝓢'(ℝ, ℂ))`. -/
theorem memSobolevHp_iff_memSobolev (p : ℝ) (f : Lp (α := ℝ) ℂ 2 volume) :
    MemSobolevHp p f ↔ TemperedDistribution.MemSobolev p 2 (f : 𝓢'(ℝ, ℂ)) := by
  rw [memSobolevHp_iff, TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier,
    Lp.fourier_toTemperedDistribution_eq]
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let g : Lp (α := ℝ) ℂ 2 volume := 𝓕 f
  change _ ↔ ∃ f' : Lp (α := ℝ) ℂ 2 volume,
    TemperedDistribution.smulLeftCLM ℂ (fun x ↦ ((1 + ‖x‖ ^ 2) ^ (p / 2) : ℝ))
      (g : 𝓢'(ℝ, ℂ)) = (f' : 𝓢'(ℝ, ℂ))
  have hdil : (fourierL2 f : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) • (g : ℝ → ℂ) ((2 * Real.pi)⁻¹ * ξ) := by
    have h := MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv (E := ℝ) (H := ℂ)
      (2 * Real.pi)⁻¹ hc g
    filter_upwards [h] with ξ hξ
    rw [fourierL2_def, MeasureTheory.Lp.bochnerPlancherelEquivReal_def,
      MeasureTheory.Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
    change (MeasureTheory.Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹ hc g : ℝ → ℂ) ξ = _
    rw [hξ, Module.finrank_self, Nat.cast_one]
    have hpos : 0 < 2 * Real.pi := by positivity
    rw [abs_of_pos (inv_pos.mpr hpos), Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le]
    simp [smul_eq_mul, neg_div]
  have hint_iff : Integrable (fun ξ : ℝ ↦ ‖(fourierL2 f : ℝ → ℂ) ξ‖ ^ 2 * (1 + ξ ^ 2) ^ p) volume ↔
      Integrable (fun η : ℝ ↦ ‖(g : ℝ → ℂ) η‖ ^ 2 * (1 + η ^ 2) ^ p) volume := by
    have hcongr : (fun ξ : ℝ ↦ ‖(fourierL2 f : ℝ → ℂ) ξ‖ ^ 2 * (1 + ξ ^ 2) ^ p) =ᵐ[volume]
        fun ξ : ℝ ↦ (2 * Real.pi)⁻¹ *
          (‖(g : ℝ → ℂ) ((2 * Real.pi)⁻¹ * ξ)‖ ^ 2 * (1 + ξ ^ 2) ^ p) := by
      filter_upwards [hdil] with ξ hξ
      rw [hξ, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      have hpos : 0 < 2 * Real.pi := by positivity
      have hr : (((2 * Real.pi) ^ (-(1 : ℝ) / 2)) ^ 2 : ℝ) = (2 * Real.pi)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
          show -(1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      rw [hr]
      ring
    rw [integrable_congr hcongr, integrable_const_mul_iff hc.isUnit]
    let φ : ℝ → ℝ := fun ξ ↦ ‖(g : ℝ → ℂ) ((2 * Real.pi)⁻¹ * ξ)‖ ^ 2 * (1 + ξ ^ 2) ^ p
    have hcomp : Integrable φ volume ↔ Integrable (fun η : ℝ ↦ φ (2 * Real.pi * η)) volume :=
      (integrable_comp_mul_left_iff φ h2pi).symm
    rw [hcomp]
    have hφ_eq : (fun η : ℝ ↦ φ (2 * Real.pi * η)) =
        fun η : ℝ ↦ ‖(g : ℝ → ℂ) η‖ ^ 2 * (1 + (2 * Real.pi * η) ^ 2) ^ p := by
      ext η
      dsimp [φ]
      rw [inv_mul_cancel_left₀ h2pi]
    rw [hφ_eq]
    have hmeas_w1 : AEStronglyMeasurable
        (fun η : ℝ ↦ ‖(g : ℝ → ℂ) η‖ ^ 2 * (1 + (2 * Real.pi * η) ^ 2) ^ p) volume :=
      ((Lp.aestronglyMeasurable g).norm.pow 2).mul
        ((Continuous.rpow_const (by fun_prop : Continuous fun η : ℝ ↦ 1 + (2 * Real.pi * η) ^ 2)
          fun η ↦ Or.inl (by positivity))).aestronglyMeasurable
    have hmeas_w0 : AEStronglyMeasurable
        (fun η : ℝ ↦ ‖(g : ℝ → ℂ) η‖ ^ 2 * (1 + η ^ 2) ^ p) volume :=
      ((Lp.aestronglyMeasurable g).norm.pow 2).mul
        ((Continuous.rpow_const (by fun_prop : Continuous fun η : ℝ ↦ 1 + η ^ 2)
          fun η ↦ Or.inl (by positivity))).aestronglyMeasurable
    rcases le_or_gt 0 p with hp | hp
    · constructor
      · intro h1
        refine h1.mono' hmeas_w0 (.of_forall fun η ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (one_add_mul_two_pi_sq_bounds η).1 hp) (sq_nonneg _)
      · intro h0
        refine (h0.const_mul (((2 * Real.pi) ^ 2) ^ p)).mono' hmeas_w1 (.of_forall fun η ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        calc ‖(g : ℝ → ℂ) η‖ ^ 2 * (1 + (2 * Real.pi * η) ^ 2) ^ p
          _ ≤ ‖(g : ℝ → ℂ) η‖ ^ 2 * ((2 * Real.pi) ^ 2 * (1 + η ^ 2)) ^ p :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) (one_add_mul_two_pi_sq_bounds η).2 hp)
                (sq_nonneg _)
          _ = ((2 * Real.pi) ^ 2) ^ p * (‖(g : ℝ → ℂ) η‖ ^ 2 * (1 + η ^ 2) ^ p) := by
              rw [Real.mul_rpow (by positivity) (by positivity)]; ring
    · constructor
      · intro h1
        refine (h1.const_mul (((2 * Real.pi) ^ 2) ^ (-p))).mono' hmeas_w0 (.of_forall fun η ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have hle : (1 + η ^ 2) ^ p ≤
            ((2 * Real.pi) ^ 2) ^ (-p) * (1 + (2 * Real.pi * η) ^ 2) ^ p := by
          have hb := (one_add_mul_two_pi_sq_bounds η).2
          have hneg : 0 ≤ -p := by linarith
          have hr1 := Real.rpow_le_rpow (by positivity) hb hneg
          rw [Real.mul_rpow (by positivity) (by positivity)] at hr1
          have hcancel : (1 + η ^ 2) ^ (-p) * (1 + η ^ 2) ^ p = 1 := by
            rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
          have hcancel2 :
              (1 + (2 * Real.pi * η) ^ 2) ^ (-p) * (1 + (2 * Real.pi * η) ^ 2) ^ p = 1 := by
            rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
          have hmul := mul_le_mul_of_nonneg_right hr1
            (by positivity : 0 ≤ (1 + η ^ 2) ^ p * (1 + (2 * Real.pi * η) ^ 2) ^ p)
          calc (1 + η ^ 2) ^ p
            _ = ((1 + (2 * Real.pi * η) ^ 2) ^ (-p) * (1 + (2 * Real.pi * η) ^ 2) ^ p) *
                  (1 + η ^ 2) ^ p := by rw [hcancel2, one_mul]
            _ = (1 + (2 * Real.pi * η) ^ 2) ^ (-p) *
                  ((1 + η ^ 2) ^ p * (1 + (2 * Real.pi * η) ^ 2) ^ p) := by ring
            _ ≤ (((2 * Real.pi) ^ 2) ^ (-p) * (1 + η ^ 2) ^ (-p)) *
                  ((1 + η ^ 2) ^ p * (1 + (2 * Real.pi * η) ^ 2) ^ p) := hmul
            _ = ((2 * Real.pi) ^ 2) ^ (-p) *
                  ((1 + η ^ 2) ^ (-p) * (1 + η ^ 2) ^ p) *
                  (1 + (2 * Real.pi * η) ^ 2) ^ p := by ring
            _ = ((2 * Real.pi) ^ 2) ^ (-p) * (1 + (2 * Real.pi * η) ^ 2) ^ p := by
                  rw [hcancel, mul_one]
        calc ‖(g : ℝ → ℂ) η‖ ^ 2 * (1 + η ^ 2) ^ p
          _ ≤ ‖(g : ℝ → ℂ) η‖ ^ 2 *
                (((2 * Real.pi) ^ 2) ^ (-p) * (1 + (2 * Real.pi * η) ^ 2) ^ p) :=
              mul_le_mul_of_nonneg_left hle (sq_nonneg _)
          _ = ((2 * Real.pi) ^ 2) ^ (-p) *
                (‖(g : ℝ → ℂ) η‖ ^ 2 * (1 + (2 * Real.pi * η) ^ 2) ^ p) := by ring
      · intro h0
        refine h0.mono' hmeas_w1 (.of_forall fun η ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have hle : (1 + (2 * Real.pi * η) ^ 2) ^ p ≤ (1 + η ^ 2) ^ p := by
          have hb := (one_add_mul_two_pi_sq_bounds η).1
          have hneg : 0 ≤ -p := by linarith
          have hr1 := Real.rpow_le_rpow (by positivity) hb hneg
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)] at hr1
          exact (inv_le_inv₀ (by positivity) (by positivity)).mp hr1
        exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  rw [hint_iff]
  let w : ℝ → ℂ := fun x ↦ ((1 + ‖x‖ ^ 2) ^ (p / 2) : ℝ)
  change _ ↔ ∃ f' : Lp (α := ℝ) ℂ 2 volume,
    TemperedDistribution.smulLeftCLM ℂ w (g : 𝓢'(ℝ, ℂ)) = (f' : 𝓢'(ℝ, ℂ))
  have hw_temp : w.HasTemperateGrowth := by dsimp [w]; fun_prop
  have hw_meas : AEStronglyMeasurable (fun η : ℝ ↦ w η • (g : ℝ → ℂ) η) volume :=
    hw_temp.1.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable g)
  have hnorm_sq : ∀ η : ℝ, ‖w η • (g : ℝ → ℂ) η‖ ^ 2 =
      ‖(g : ℝ → ℂ) η‖ ^ 2 * (1 + η ^ 2) ^ p := fun η ↦ by
    rw [smul_eq_mul, norm_mul]
    dsimp [w]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    ring
  rw [← (memLp_two_iff_integrable_sq_norm hw_meas).trans (integrable_congr (.of_forall hnorm_sq))]
  let q : ℝ := -(|p| / 2 + 1)
  let ψ₁ : ℝ → ℂ := fun x ↦ ((1 + ‖x‖ ^ 2) ^ q : ℝ)
  let ψ₁_inv : ℝ → ℂ := fun x ↦ ((1 + ‖x‖ ^ 2) ^ (-q) : ℝ)
  let ψ₂ : ℝ → ℂ := fun x ↦ ((1 + ‖x‖ ^ 2) ^ (q + p / 2) : ℝ)
  have hψ₁_temp : ψ₁.HasTemperateGrowth := by dsimp [ψ₁]; fun_prop
  have hψ₁_inv_temp : ψ₁_inv.HasTemperateGrowth := by dsimp [ψ₁_inv]; fun_prop
  have hψ₂_temp : ψ₂.HasTemperateGrowth := by dsimp [ψ₂]; fun_prop
  have hq_nonpos : q ≤ 0 := by dsimp [q]; linarith [abs_nonneg p]
  have hqp_nonpos : q + p / 2 ≤ 0 := by dsimp [q]; linarith [le_abs_self p]
  have hψ₁_le : ∀ x : ℝ, ‖ψ₁ x‖ ≤ 1 := fun x ↦ by
    dsimp [ψ₁]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg |x|]) hq_nonpos
  have hψ₂_le : ∀ x : ℝ, ‖ψ₂ x‖ ≤ 1 := fun x ↦ by
    dsimp [ψ₂]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg |x|]) hqp_nonpos
  set b₁ : ℝ →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup ψ₁ hψ₁_temp.1.continuous 1 hψ₁_le
  set b₂ : ℝ →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup ψ₂ hψ₂_temp.1.continuous 1 hψ₂_le
  have hb₁_eq : (b₁ : ℝ → ℂ) = ψ₁ := rfl
  have hb₂_eq : (b₂ : ℝ → ℂ) = ψ₂ := rfl
  have hψ_prod : w * ψ₁ = ψ₂ := by
    ext x
    change w x * ψ₁ x = ψ₂ x
    dsimp [ψ₁, ψ₂, w]
    norm_cast
    rw [← Real.rpow_add (by positivity)]
    congr 1
    ring
  have hψ_inv_prod : ψ₁ * ψ₁_inv = fun _ ↦ (1 : ℂ) := by
    ext x
    change ψ₁ x * ψ₁_inv x = 1
    dsimp [ψ₁_inv, ψ₁]
    norm_cast
    rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
  constructor
  · intro hmem
    let f' : Lp (α := ℝ) ℂ 2 volume := hmem.toLp (fun η ↦ w η • (g : ℝ → ℂ) η)
    refine ⟨f', ?_⟩
    have hlp_eq : ((b₂.memLp_top.toLp _ (μ := volume)) • g : Lp (α := ℝ) ℂ 2 volume) =
        ((b₁.memLp_top.toLp _ (μ := volume)) • f' : Lp (α := ℝ) ℂ 2 volume) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_lpSMul (r := 2) (b₂.memLp_top.toLp _ (μ := volume)) g,
        Lp.coeFn_lpSMul (r := 2) (b₁.memLp_top.toLp _ (μ := volume)) f',
        b₂.memLp_top.coeFn_toLp, b₁.memLp_top.coeFn_toLp, hmem.coeFn_toLp]
        with η hs₂ hs₁ hb₂ hb₁ hf'
      rw [hs₂, hs₁, Pi.smul_apply', Pi.smul_apply', hb₂, hb₁, hf', hb₂_eq, hb₁_eq]
      have hpx := congr_fun hψ_prod η
      simp only [Pi.mul_apply] at hpx
      rw [← hpx, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    have hd_eq : (((b₂.memLp_top.toLp _ (μ := volume)) • g : Lp (α := ℝ) ℂ 2 volume) : 𝓢'(ℝ, ℂ)) =
        (((b₁.memLp_top.toLp _ (μ := volume)) • f' : Lp (α := ℝ) ℂ 2 volume) : 𝓢'(ℝ, ℂ)) :=
      congrArg (fun u : Lp (α := ℝ) ℂ 2 volume ↦ (u : 𝓢'(ℝ, ℂ))) hlp_eq
    rw [MeasureTheory.Lp.toTemperedDistribution_smul_eq (by rw [hb₂_eq]; exact hψ₂_temp),
      MeasureTheory.Lp.toTemperedDistribution_smul_eq (by rw [hb₁_eq]; exact hψ₁_temp),
      hb₂_eq, hb₁_eq, ← hψ_prod,
      ← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hw_temp hψ₁_temp] at hd_eq
    have hd_inv := congrArg (TemperedDistribution.smulLeftCLM ℂ ψ₁_inv) hd_eq
    simpa only [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hψ₁_temp hψ₁_inv_temp,
      hψ_inv_prod, TemperedDistribution.smulLeftCLM_const 1, one_smul] using hd_inv
  · rintro ⟨f', hf'⟩
    have hd_eq : (((b₂.memLp_top.toLp _ (μ := volume)) • g : Lp (α := ℝ) ℂ 2 volume) : 𝓢'(ℝ, ℂ)) =
        (((b₁.memLp_top.toLp _ (μ := volume)) • f' : Lp (α := ℝ) ℂ 2 volume) : 𝓢'(ℝ, ℂ)) := by
      rw [MeasureTheory.Lp.toTemperedDistribution_smul_eq (by rw [hb₂_eq]; exact hψ₂_temp),
        MeasureTheory.Lp.toTemperedDistribution_smul_eq (by rw [hb₁_eq]; exact hψ₁_temp),
        hb₂_eq, hb₁_eq, ← hf',
        TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hw_temp hψ₁_temp, hψ_prod]
    have hlp_eq : ((b₂.memLp_top.toLp _ (μ := volume)) • g : Lp (α := ℝ) ℂ 2 volume) =
        ((b₁.memLp_top.toLp _ (μ := volume)) • f' : Lp (α := ℝ) ℂ 2 volume) :=
      (LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot) hd_eq
    have hae : (fun η : ℝ ↦ w η • (g : ℝ → ℂ) η) =ᵐ[volume] (f' : ℝ → ℂ) := by
      filter_upwards [Lp.coeFn_lpSMul (r := 2) (b₂.memLp_top.toLp _ (μ := volume)) g,
        Lp.coeFn_lpSMul (r := 2) (b₁.memLp_top.toLp _ (μ := volume)) f',
        b₂.memLp_top.coeFn_toLp, b₁.memLp_top.coeFn_toLp,
        Lp.ext_iff.mp hlp_eq] with η hsm₂ hsm₁ hb₂ hb₁ heq
      have hmul : ψ₂ η * (g : ℝ → ℂ) η = ψ₁ η * (f' : ℝ → ℂ) η := by
        have h1 := hsm₂.symm.trans (heq.trans hsm₁)
        rwa [Pi.smul_apply', Pi.smul_apply', hb₂, hb₁, hb₂_eq, hb₁_eq, smul_eq_mul,
          smul_eq_mul] at h1
      have hψ₁_ne : ψ₁ η ≠ 0 := by
        dsimp [ψ₁]
        exact Complex.ofReal_ne_zero.mpr (by positivity)
      have hquot : ψ₂ η / ψ₁ η = w η := by
        have hpx := congr_fun hψ_prod η
        simp only [Pi.mul_apply] at hpx
        rw [← hpx, mul_div_cancel_right₀ _ hψ₁_ne]
      rw [smul_eq_mul, ← hquot, div_mul_eq_mul_div, hmul, mul_div_cancel_left₀ _ hψ₁_ne]
    exact (Lp.memLp f').ae_eq hae.symm

/-! ### Classical Solution Predicate for the Time-Fractional Parabolic Problem -/

/-- Classical solution predicate for the linear time-fractional convection-diffusion-reaction
initial-boundary value problem on $(0, \infty) \times (0, \infty)$ with homogeneous initial and
Dirichlet boundary conditions, global boundedness on $[0, \infty) \times [0, \infty)$, causal
zero extension to $(-\infty, 0]$, $L^2(\mathbb{R})$ time integrability, and interior observation
$y(t) = u(x_0, t)$ at $x_0 > 0$. -/
structure IsParabolicProblemSolution (α ω β ν x₀ : ℝ)
    (u : ℝ → ℝ → ℝ) (f y : ℝ → ℝ) : Prop where
  /-- Zero initial condition at $t = 0$ and causal extension for $t \le 0$. -/
  zero_for_nonpos_time : ∀ x ≥ 0, ∀ t ≤ 0, u x t = 0
  /-- Causal source condition $f(t) = 0$ for $t \le 0$. -/
  source_causal : ∀ t ≤ 0, f t = 0
  /-- Causal observation condition $y(t) = 0$ for $t \le 0$. -/
  obs_causal : ∀ t ≤ 0, y t = 0
  /-- Homogeneous Dirichlet boundary condition $u(0, t) = 0$ for $t \ge 0$. -/
  zero_at_zero_space : ∀ t ≥ 0, u 0 t = 0
  /-- Global boundedness of $u(x, t)$ on $[0, \infty) \times [0, \infty)$. -/
  bounded_nonneg : ∃ B : ℝ, ∀ x ≥ 0, ∀ t ≥ 0, |u x t| ≤ B
  /-- Interior time-series measurement $u(x_0, t) = y(t)$ for $t \ge 0$. -/
  obs_eq : ∀ t ≥ 0, u x₀ t = y t
  /-- Time-fractional convection-diffusion-reaction PDE on $x > 0, t > 0$. -/
  pde_eq : ∀ x > 0, ∀ t > 0,
    caputoTimeDeriv α (u x) t =
      ω * iteratedDeriv 2 (fun x' ↦ u x' t) x - β * deriv (fun x' ↦ u x' t) x - ν * u x t + f t
  /-- Square-integrability of $t \mapsto u(x, t)$ on $\mathbb{R}$ for every $x \ge 0$. -/
  u_memLp : ∀ x ≥ 0, MemLp (u x) 2 volume
  /-- Square-integrability of the unknown source $f$ on $\mathbb{R}$. -/
  f_memLp : MemLp f 2 volume
  /-- Classical time differentiability of $t \mapsto u(x, t)$ for $x \ge 0$. -/
  time_diff : ∀ x ≥ 0, Differentiable ℝ (u x)
  /-- Square-integrability of $\partial_t u(x, \cdot)$ on $\mathbb{R}$ for $x \ge 0$. -/
  ut_memLp : ∀ x ≥ 0, MemLp (deriv (u x)) 2 volume
  /-- Spatial continuity up to the boundary $x = 0$ for $t \ge 0$. -/
  space_cont_zero : ∀ t ≥ 0, ContinuousWithinAt (fun x ↦ u x t) (Ici 0) 0
  /-- Classical twice-differentiability in space on $x > 0$ for $t > 0$. -/
  space_diff : ∀ t > 0, ∀ x > 0,
    DifferentiableAt ℝ (fun x' ↦ u x' t) x ∧ DifferentiableAt ℝ (deriv (fun x' ↦ u x' t)) x
  /-- Local uniform boundedness of $\partial_x u$ and $\partial_{xx} u$ on compact spatial
  subintervals of $(0, \infty)$ uniformly in $t > 0$. -/
  ux_locally_bounded : ∀ a b : ℝ, 0 < a → a < b →
    ∃ M₁ : ℝ, ∀ x ∈ Ioo a b, ∀ t > 0,
      |deriv (fun x' ↦ u x' t) x| ≤ M₁ ∧ |iteratedDeriv 2 (fun x' ↦ u x' t) x| ≤ M₁

theorem IsParabolicProblemSolution.obs_eq_all {α ω β ν x₀ : ℝ} {u : ℝ → ℝ → ℝ} {f y : ℝ → ℝ}
    (h : IsParabolicProblemSolution α ω β ν x₀ u f y) (hx₀ : 0 ≤ x₀) (t : ℝ) :
    u x₀ t = y t := by
  rcases le_total t 0 with ht | ht
  · rw [h.zero_for_nonpos_time x₀ hx₀ t ht, h.obs_causal t ht]
  · exact h.obs_eq t ht

theorem IsParabolicProblemSolution.y_memLp {α ω β ν x₀ : ℝ} {u : ℝ → ℝ → ℝ} {f y : ℝ → ℝ}
    (h : IsParabolicProblemSolution α ω β ν x₀ u f y) (hx₀ : 0 ≤ x₀) :
    MemLp y 2 volume := by
  have heq : u x₀ = y := funext (h.obs_eq_all hx₀)
  exact heq ▸ h.u_memLp x₀ hx₀

end Papers.arxiv_2604_03055
