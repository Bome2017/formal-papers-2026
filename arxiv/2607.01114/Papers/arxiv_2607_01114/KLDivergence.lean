module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong Min Roh, Chao Yang, Jonathan Engel,
   Matthew L. Dai, "Lanczos Method for QRPA Strength Functions in Atomic Nuclei",
   arXiv:2607.01114 (v1), https://arxiv.org/abs/2607.01114v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-!
# Regularization Kernels, Axial Gamow--Teller Sum, and KL Divergence

Formalization under standard Lean axioms of the spectral regularization kernels, axial symmetry
projection sum, and discrete Kullback--Leibler (KL) divergence accuracy metric from Roh, Yang,
Engel, and Dai, *Lanczos Method for QRPA Strength Functions in Atomic Nuclei*
(`arXiv:2607.01114v1`):

1. **Gaussian and Lorentzian regularization kernels**:
   - `gaussianKernel`: $g_\sigma(t) = (2\pi\sigma^2)^{-1/2} \exp(-t^2 / (2\sigma^2))$,
   - `lorentzianKernel`: $L_\gamma(t) = (\gamma / \pi) / (t^2 + \gamma^2)$,
   together with nonnegativity, strict positivity for positive width, evenness, center peak
   values for nonzero width, peak divergence as width $\to 0^+$, off-center decay for $t \neq 0$,
   and exact Lebesgue integral normalization $\int_{\mathbb{R}} g_\sigma(t)\,dt = 1$ and
   $\int_{\mathbb{R}} L_\gamma(t)\,dt = 1$.
2. **Axial Gamow--Teller intrinsic projection sum**:
   - `axialGamowTellerStrength`: sum over intrinsic projections $K \in \{0, +1, -1\}$ indexed by
     `Fin 3`, and `axialGamowTellerStrength_eq_zero_add_two_mul_one` reducing the sum to
     $S_0 + 2 S_1$ under degeneracy of the $K = \pm 1$ branches.
3. **Grid probability normalization and Kullback--Leibler divergence**:
   - `normalizeGridStrength`: probability normalization $p_j = S_j / \sum_\ell S_\ell$ on a finite
     energy grid, with positivity, unit sum, and nonzero-sum scalar invariance.
   - `klDivergence`: delegates to canonical `InformationTheory.discreteKLDiv`
     ($D_{\mathrm{KL}}(p \| q) = \sum_j p_j \log(p_j / q_j)$), bridging Gibbs' inequality
     (`klDivergence_nonneg`, `klDivergence_nonneg_of_nonneg`) from
     `InformationTheory.discreteKLDiv_nonneg`, proving the strict equality characterization
     $D_{\mathrm{KL}}(p \| q) = 0 \iff p = q$ (`klDivergence_eq_zero_iff`), and establishing the
     normalized strength profile characterization `klDivergence_normalizeGridStrength_eq_zero_iff`
     ($D_{\mathrm{KL}}(p \| q^{(m)}) = 0$ if and only if $S^{\mathrm{Lanczos}, m}$ is a positive
     scalar multiple of $S^{\mathrm{GMRES}}$).

## Main declarations

* `gaussianKernel`, `gaussianKernel_def`, `gaussianKernel_nonneg`, `gaussianKernel_pos`,
  `gaussianKernel_neg`, `gaussianKernel_zero`, `tendsto_gaussianKernel_zero_nhdsGT_zero`,
  `tendsto_gaussianKernel_nhdsGT_zero`, `integrable_gaussianKernel`,
  `integral_gaussianKernel_eq_one`, `integral_gaussianKernel_sub_eq_one`.
* `lorentzianKernel`, `lorentzianKernel_def`, `lorentzianKernel_nonneg`, `lorentzianKernel_pos`,
  `lorentzianKernel_neg`, `lorentzianKernel_zero`, `tendsto_lorentzianKernel_zero_nhdsGT_zero`,
  `tendsto_lorentzianKernel_nhdsGT_zero`, `integrable_lorentzianKernel`,
  `integral_lorentzianKernel_eq_one`, `integral_lorentzianKernel_sub_eq_one`.
* `axialGamowTellerStrength`, `axialGamowTellerStrength_def`, `axialGamowTellerStrength_eq_add`,
  `axialGamowTellerStrength_eq_zero_add_two_mul_one`,
  `axialGamowTellerStrength_apply_eq_zero_add_two_mul_one`,
  `axialGamowTellerStrength_nonneg`, `axialGamowTellerStrength_pos`.
* `normalizeGridStrength`, `normalizeGridStrength_def`, `normalizeGridStrength_nonneg`,
  `normalizeGridStrength_pos`, `sum_normalizeGridStrength_eq_one`, `normalizeGridStrength_smul`.
* `klDivergence`, `klDivergence_def`, `klDivergence_eq_sum`, `klDivergence_self`,
  `klDivergence_nonneg_of_nonneg`, `klDivergence_nonneg`, `klDivergence_eq_zero_iff_of_nonneg`,
  `klDivergence_eq_zero_iff`, `klDivergence_normalizeGridStrength_self`,
  `klDivergence_normalizeGridStrength_eq_zero_of_eq`,
  `klDivergence_normalizeGridStrength_eq_zero_iff`.

## Source correspondence

* `main.tex` (`arXiv:2607.01114v1`):
  - Section 4.1.1, Eqs. `\eqref{eq:Gaussian}`--`\eqref{eq:Lorentzian}`:
    `gaussianKernel`, `lorentzianKernel`, and their kernel/integral properties.
  - Section 4.2: `axialGamowTellerStrength`, `axialGamowTellerStrength_eq_zero_add_two_mul_one`.
  - Section 4.2.2, Eqs. `\eqref{eq:KL_normalization}`--`\eqref{eq:KL_divergence}`:
    `normalizeGridStrength`, `klDivergence`, `klDivergence_nonneg`,
    `klDivergence_eq_zero_iff`, and `klDivergence_normalizeGridStrength_eq_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_01114

open Filter MeasureTheory Real

/-! ### Section 4.1.1: Gaussian and Lorentzian Regularization Kernels -/

/-- Gaussian regularization kernel $g_\sigma(t) = (2\pi\sigma^2)^{-1/2} \exp(-t^2 / (2\sigma^2))$
of width parameter $\sigma$. -/
noncomputable def gaussianKernel (σ t : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(t ^ 2) / (2 * σ ^ 2))

/-- Definitional expansion of `gaussianKernel`. -/
theorem gaussianKernel_def (σ t : ℝ) :
    gaussianKernel σ t =
      (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(t ^ 2) / (2 * σ ^ 2)) :=
  rfl

/-- The Gaussian kernel is everywhere nonnegative. -/
theorem gaussianKernel_nonneg (σ t : ℝ) : 0 ≤ gaussianKernel σ t := by
  rw [gaussianKernel_def]
  exact mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_nonneg _)

/-- For strictly positive width $\sigma > 0$, the Gaussian kernel is everywhere positive. -/
theorem gaussianKernel_pos {σ : ℝ} (hσ : 0 < σ) (t : ℝ) : 0 < gaussianKernel σ t := by
  rw [gaussianKernel_def]
  have hden : 0 < Real.sqrt (2 * Real.pi * σ ^ 2) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) (sq_pos_of_pos hσ))
  exact mul_pos (one_div_pos.mpr hden) (Real.exp_pos _)

/-- The Gaussian kernel is an even function of $t$. -/
@[simp, grind =]
theorem gaussianKernel_neg (σ t : ℝ) : gaussianKernel σ (-t) = gaussianKernel σ t := by
  simp [gaussianKernel_def]

/-- Center peak value $g_\sigma(0) = (\sqrt{2\pi}\,\sigma)^{-1}$ for strictly positive width
$\sigma > 0$. -/
theorem gaussianKernel_zero {σ : ℝ} (hσ : 0 < σ) :
    gaussianKernel σ 0 = 1 / (Real.sqrt (2 * Real.pi) * σ) := by
  rw [gaussianKernel_def]
  simp [Real.sqrt_mul (mul_pos two_pos Real.pi_pos).le, Real.sqrt_sq hσ.le]

/-- As the width $\sigma \to 0^+$, the Gaussian peak height $g_\sigma(0)$ diverges to $+\infty$. -/
theorem tendsto_gaussianKernel_zero_nhdsGT_zero :
    Tendsto (fun σ => gaussianKernel σ 0) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hc : 0 < (Real.sqrt (2 * Real.pi))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos))
  refine (tendsto_inv_nhdsGT_zero.const_mul_atTop hc).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  rw [gaussianKernel_zero hσ]
  ring

/-- For any off-center point $t \neq 0$, $g_\sigma(t) \to 0$ as $\sigma \to 0^+$. -/
theorem tendsto_gaussianKernel_nhdsGT_zero {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun σ => gaussianKernel σ t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hlim :
      Tendsto (fun σ : ℝ => (2 / (Real.sqrt (2 * Real.pi) * t ^ 2)) * σ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont :
        ContinuousAt (fun σ : ℝ => (2 / (Real.sqrt (2 * Real.pi) * t ^ 2)) * σ) 0 :=
      (continuous_const.mul continuous_id).continuousAt
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun σ => gaussianKernel_nonneg σ t) ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  rw [gaussianKernel_def]
  have hu_pos : 0 < t ^ 2 / (2 * σ ^ 2) :=
    div_pos (sq_pos_of_ne_zero ht) (mul_pos two_pos (sq_pos_of_pos hσ))
  have hexp_le : Real.exp (-(t ^ 2) / (2 * σ ^ 2)) ≤ 2 * σ ^ 2 / t ^ 2 := by
    have h1 : t ^ 2 / (2 * σ ^ 2) ≤ Real.exp (t ^ 2 / (2 * σ ^ 2)) := by
      linarith [Real.add_one_le_exp (t ^ 2 / (2 * σ ^ 2))]
    have h2 : (Real.exp (t ^ 2 / (2 * σ ^ 2)))⁻¹ ≤ (t ^ 2 / (2 * σ ^ 2))⁻¹ :=
      inv_anti₀ hu_pos h1
    rwa [← Real.exp_neg, ← neg_div, inv_div] at h2
  have hpre : 1 / Real.sqrt (2 * Real.pi * σ ^ 2) = 1 / (Real.sqrt (2 * Real.pi) * σ) := by
    rw [Real.sqrt_mul (mul_pos two_pos Real.pi_pos).le, Real.sqrt_sq hσ.le]
  have hpre_pos : 0 ≤ 1 / (Real.sqrt (2 * Real.pi) * σ) :=
    one_div_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) hσ.le)
  calc
    (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(t ^ 2) / (2 * σ ^ 2))
      = (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-(t ^ 2) / (2 * σ ^ 2)) := by rw [hpre]
    _ ≤ (1 / (Real.sqrt (2 * Real.pi) * σ)) * (2 * σ ^ 2 / t ^ 2) :=
      mul_le_mul_of_nonneg_left hexp_le hpre_pos
    _ = (2 / (Real.sqrt (2 * Real.pi) * t ^ 2)) * σ := by
      have hσ_ne : σ ≠ 0 := hσ.ne'
      field_simp

/-- The Gaussian kernel is Lebesgue integrable on $\mathbb{R}$ for $\sigma > 0$. -/
theorem integrable_gaussianKernel {σ : ℝ} (hσ : 0 < σ) :
    Integrable (gaussianKernel σ) := by
  have hb : 0 < (2 * σ ^ 2)⁻¹ := inv_pos.mpr (mul_pos two_pos (sq_pos_of_pos hσ))
  have h_eq :
      gaussianKernel σ =
        fun t => (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(2 * σ ^ 2)⁻¹ * t ^ 2) := by
    ext t
    rw [gaussianKernel_def]
    ring_nf
  rw [h_eq]
  exact (integrable_exp_neg_mul_sq hb).const_mul _

/-- Exact Lebesgue integral normalization $\int_{\mathbb{R}} g_\sigma(t)\,dt = 1$ for
$\sigma > 0$. -/
theorem integral_gaussianKernel_eq_one {σ : ℝ} (hσ : 0 < σ) :
    ∫ t : ℝ, gaussianKernel σ t = 1 := by
  have h_eq :
      gaussianKernel σ =
        fun t => (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(2 * σ ^ 2)⁻¹ * t ^ 2) := by
    ext t
    rw [gaussianKernel_def]
    ring_nf
  rw [h_eq, integral_const_mul, integral_gaussian]
  have hvar : 0 < 2 * Real.pi * σ ^ 2 :=
    mul_pos (mul_pos two_pos Real.pi_pos) (sq_pos_of_pos hσ)
  have hdiv : Real.pi / (2 * σ ^ 2)⁻¹ = 2 * Real.pi * σ ^ 2 := by
    rw [div_inv_eq_mul]
    ring
  rw [hdiv]
  exact one_div_mul_cancel (Real.sqrt_pos.mpr hvar).ne'

/-- Translation-invariant Lebesgue integral normalization
$\int_{\mathbb{R}} g_\sigma(\omega - \Omega)\,d\omega = 1$ for $\sigma > 0$. -/
theorem integral_gaussianKernel_sub_eq_one {σ : ℝ} (hσ : 0 < σ) (Ω : ℝ) :
    ∫ ω : ℝ, gaussianKernel σ (ω - Ω) = 1 := by
  rw [MeasureTheory.integral_sub_right_eq_self (gaussianKernel σ) Ω]
  exact integral_gaussianKernel_eq_one hσ

/-- Lorentzian regularization kernel $L_\gamma(t) = (\gamma / \pi) / (t^2 + \gamma^2)$ of
half-width parameter $\gamma$. -/
noncomputable def lorentzianKernel (γ t : ℝ) : ℝ :=
  (γ / Real.pi) / (t ^ 2 + γ ^ 2)

/-- Definitional expansion of `lorentzianKernel`. -/
theorem lorentzianKernel_def (γ t : ℝ) :
    lorentzianKernel γ t = (γ / Real.pi) / (t ^ 2 + γ ^ 2) :=
  rfl

/-- The Lorentzian kernel is everywhere nonnegative when $\gamma \ge 0$. -/
theorem lorentzianKernel_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (t : ℝ) :
    0 ≤ lorentzianKernel γ t := by
  rw [lorentzianKernel_def]
  exact div_nonneg (div_nonneg hγ Real.pi_pos.le) (add_nonneg (sq_nonneg t) (sq_nonneg γ))

/-- For strictly positive width $\gamma > 0$, the Lorentzian kernel is everywhere positive. -/
theorem lorentzianKernel_pos {γ : ℝ} (hγ : 0 < γ) (t : ℝ) :
    0 < lorentzianKernel γ t := by
  rw [lorentzianKernel_def]
  exact div_pos (div_pos hγ Real.pi_pos) (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_pos hγ))

/-- The Lorentzian kernel is an even function of $t$. -/
@[simp, grind =]
theorem lorentzianKernel_neg (γ t : ℝ) :
    lorentzianKernel γ (-t) = lorentzianKernel γ t := by
  simp [lorentzianKernel_def]

/-- Center peak value $L_\gamma(0) = (\pi \gamma)^{-1}$ for nonzero half-width $\gamma \neq 0$. -/
theorem lorentzianKernel_zero {γ : ℝ} (hγ : γ ≠ 0) :
    lorentzianKernel γ 0 = 1 / (Real.pi * γ) := by
  rw [lorentzianKernel_def]
  field_simp
  ring

/-- As the width $\gamma \to 0^+$, the Lorentzian peak height $L_\gamma(0)$ diverges to
$+\infty$. -/
theorem tendsto_lorentzianKernel_zero_nhdsGT_zero :
    Tendsto (fun γ => lorentzianKernel γ 0) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hc : 0 < Real.pi⁻¹ := inv_pos.mpr Real.pi_pos
  refine (tendsto_inv_nhdsGT_zero.const_mul_atTop hc).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  rw [lorentzianKernel_zero hγ.ne']
  ring

/-- For any off-center point $t \neq 0$, $L_\gamma(t) \to 0$ as $\gamma \to 0^+$. -/
theorem tendsto_lorentzianKernel_nhdsGT_zero {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun γ => lorentzianKernel γ t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hcont : ContinuousAt (fun γ => lorentzianKernel γ t) 0 := by
    simp only [lorentzianKernel_def]
    refine ContinuousAt.div (continuousAt_id.div_const _)
      (continuousAt_const.add (continuousAt_id.pow 2)) ?_
    simpa using (sq_pos_of_ne_zero ht).ne'
  have hzero : lorentzianKernel 0 t = 0 := by
    simp [lorentzianKernel_def]
  exact (hzero ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds

private theorem lorentzianKernel_eq_mul_inv (γ t : ℝ) (hγ : γ ≠ 0) :
    lorentzianKernel γ t = (γ * Real.pi)⁻¹ * (1 + (γ⁻¹ * t) ^ 2)⁻¹ := by
  rw [lorentzianKernel_def]
  have hsum : t ^ 2 + γ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The Lorentzian kernel is Lebesgue integrable on $\mathbb{R}$ for $\gamma > 0$. -/
theorem integrable_lorentzianKernel {γ : ℝ} (hγ : 0 < γ) :
    Integrable (lorentzianKernel γ) := by
  have h_eq :
      lorentzianKernel γ = fun t => (γ * Real.pi)⁻¹ * (1 + (γ⁻¹ * t) ^ 2)⁻¹ :=
    funext fun t => lorentzianKernel_eq_mul_inv γ t hγ.ne'
  rw [h_eq]
  exact (integrable_inv_one_add_mul_sq (inv_ne_zero hγ.ne')).const_mul _

/-- Exact Lebesgue integral normalization $\int_{\mathbb{R}} L_\gamma(t)\,dt = 1$ for
$\gamma > 0$. -/
theorem integral_lorentzianKernel_eq_one {γ : ℝ} (hγ : 0 < γ) :
    ∫ t : ℝ, lorentzianKernel γ t = 1 := by
  have h_eq :
      lorentzianKernel γ = fun t => (γ * Real.pi)⁻¹ * (1 + (γ⁻¹ * t) ^ 2)⁻¹ :=
    funext fun t => lorentzianKernel_eq_mul_inv γ t hγ.ne'
  rw [h_eq, integral_const_mul, integral_univ_inv_one_add_mul_sq,
    abs_of_pos (inv_pos.mpr hγ)]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hγ_ne : γ ≠ 0 := hγ.ne'
  field_simp

/-- Translation-invariant Lebesgue integral normalization
$\int_{\mathbb{R}} L_\gamma(\omega - \Omega)\,d\omega = 1$ for $\gamma > 0$. -/
theorem integral_lorentzianKernel_sub_eq_one {γ : ℝ} (hγ : 0 < γ) (Ω : ℝ) :
    ∫ ω : ℝ, lorentzianKernel γ (ω - Ω) = 1 := by
  rw [MeasureTheory.integral_sub_right_eq_self (lorentzianKernel γ) Ω]
  exact integral_lorentzianKernel_eq_one hγ

/-! ### Section 4.2: Axial Gamow--Teller Intrinsic Projection Sum -/

/-- Total Gamow--Teller strength obtained by summing over the intrinsic projection quantum
numbers $K \in \{0, +1, -1\}$, represented by `K : Fin 3` where `0`, `1`, and `-1` (`2`)
correspond to $K = 0$, $K = +1$, and $K = -1$. -/
def axialGamowTellerStrength (S : Fin 3 → ℝ) : ℝ :=
  ∑ K : Fin 3, S K

/-- Definitional expansion of `axialGamowTellerStrength`. -/
theorem axialGamowTellerStrength_def (S : Fin 3 → ℝ) :
    axialGamowTellerStrength S = ∑ K : Fin 3, S K :=
  rfl

/-- Explicit three-term expansion of `axialGamowTellerStrength` over $K = 0, +1, -1$. -/
@[simp, grind =]
theorem axialGamowTellerStrength_eq_add (S : Fin 3 → ℝ) :
    axialGamowTellerStrength S = S 0 + S 1 + S (-1) := by
  rw [axialGamowTellerStrength_def, Fin.sum_univ_three]
  rfl

/-- In an axially symmetric nucleus where the $K = -1$ and $K = +1$ branches are degenerate
($S_{-1} = S_1$), the total Gamow--Teller strength equals $S_0 + 2 S_1$. -/
theorem axialGamowTellerStrength_eq_zero_add_two_mul_one {S : Fin 3 → ℝ}
    (hdeg : S (-1) = S 1) :
    axialGamowTellerStrength S = S 0 + 2 * S 1 := by
  rw [axialGamowTellerStrength_eq_add, hdeg]
  ring

/-- Pointwise frequency-dependent axial Gamow--Teller strength reduction under $K = \pm 1$
degeneracy. -/
theorem axialGamowTellerStrength_apply_eq_zero_add_two_mul_one {S : Fin 3 → ℝ → ℝ}
    (hdeg : ∀ ω, S (-1) ω = S 1 ω) (ω : ℝ) :
    axialGamowTellerStrength (fun K => S K ω) = S 0 ω + 2 * S 1 ω :=
  axialGamowTellerStrength_eq_zero_add_two_mul_one (hdeg ω)

/-- Nonnegativity of the total axial Gamow--Teller strength when each intrinsic projection
component is nonnegative. -/
theorem axialGamowTellerStrength_nonneg {S : Fin 3 → ℝ} (hS : ∀ K, 0 ≤ S K) :
    0 ≤ axialGamowTellerStrength S :=
  Finset.sum_nonneg fun K _ => hS K

/-- Positivity of the total axial Gamow--Teller strength when each intrinsic projection
component is positive. -/
theorem axialGamowTellerStrength_pos {S : Fin 3 → ℝ} (hS : ∀ K, 0 < S K) :
    0 < axialGamowTellerStrength S :=
  Finset.sum_pos (fun K _ => hS K) Finset.univ_nonempty

/-! ### Section 4.2.2: Grid Normalization and Kullback--Leibler Divergence -/

/-- Discrete probability normalization $p_j = S_j / \sum_\ell S_\ell$ of a strength profile $S$
evaluated on a finite energy grid `ι`. -/
noncomputable def normalizeGridStrength {ι : Type*} [Fintype ι] (S : ι → ℝ) (j : ι) : ℝ :=
  S j / ∑ l : ι, S l

/-- Definitional expansion of `normalizeGridStrength`. -/
theorem normalizeGridStrength_def {ι : Type*} [Fintype ι] (S : ι → ℝ) (j : ι) :
    normalizeGridStrength S j = S j / ∑ l : ι, S l :=
  rfl

/-- Normalized grid strengths are nonnegative whenever the raw strength values are
nonnegative. -/
theorem normalizeGridStrength_nonneg {ι : Type*} [Fintype ι]
    {S : ι → ℝ} (hS : ∀ j, 0 ≤ S j) (j : ι) :
    0 ≤ normalizeGridStrength S j :=
  div_nonneg (hS j) (Finset.sum_nonneg fun l _ => hS l)

/-- Normalized grid strengths are strictly positive when the raw strength values are strictly
positive. -/
theorem normalizeGridStrength_pos {ι : Type*} [Fintype ι]
    {S : ι → ℝ} (hS : ∀ j, 0 < S j) (j : ι) :
    0 < normalizeGridStrength S j :=
  div_pos (hS j) (Finset.sum_pos (fun l _ => hS l) ⟨j, Finset.mem_univ j⟩)

/-- A positive strength profile on a nonempty finite energy grid normalizes to unit total
probability mass $\sum_j p_j = 1$. -/
theorem sum_normalizeGridStrength_eq_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : ι → ℝ} (hS : ∀ j, 0 < S j) :
    ∑ j : ι, normalizeGridStrength S j = 1 := by
  have hsum : ∑ l : ι, S l ≠ 0 :=
    (Finset.sum_pos (fun l _ => hS l) Finset.univ_nonempty).ne'
  simp_rw [normalizeGridStrength_def, ← Finset.sum_div, div_self hsum]

/-- Grid normalization is invariant under scaling a strength profile with nonzero total sum by
any nonzero scalar. -/
theorem normalizeGridStrength_smul {ι : Type*} [Fintype ι] {c : ℝ} (hc : c ≠ 0)
    {S : ι → ℝ} (hsum : ∑ l : ι, S l ≠ 0) :
    normalizeGridStrength (c • S) = normalizeGridStrength S := by
  ext j
  simp only [normalizeGridStrength_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  field_simp

/-- Discrete Kullback--Leibler divergence $D_{\mathrm{KL}}(p \| q) = \sum_j p_j \log(p_j / q_j)$
between two discrete distributions $p$ and $q$ on a finite energy grid `ι`, defined via
canonical `InformationTheory.discreteKLDiv`. -/
noncomputable def klDivergence {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  InformationTheory.discreteKLDiv p q

/-- Identification of `klDivergence` with canonical `InformationTheory.discreteKLDiv`. -/
theorem klDivergence_def {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    klDivergence p q = InformationTheory.discreteKLDiv p q :=
  rfl

/-- Sum formula `klDivergence p q = ∑ j, p j * Real.log (p j / q j)`. -/
theorem klDivergence_eq_sum {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    klDivergence p q = ∑ j : ι, p j * Real.log (p j / q j) :=
  InformationTheory.discreteKLDiv_eq_sum p q

/-- The Kullback--Leibler divergence between identical distributions vanishes. -/
@[simp, grind =]
theorem klDivergence_self {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    klDivergence p p = 0 :=
  InformationTheory.discreteKLDiv_self p

private theorem klDivergence_eq_sum_klFun {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hq : ∀ j, q j ≠ 0) (hp_sum : ∑ j : ι, p j = 1) (hq_sum : ∑ j : ι, q j = 1) :
    klDivergence p q = ∑ j : ι, q j * InformationTheory.klFun (p j / q j) := by
  have hterm :
      ∀ j : ι,
        q j * InformationTheory.klFun (p j / q j) =
          p j * Real.log (p j / q j) + (q j - p j) := by
    intro j
    rw [InformationTheory.klFun_apply]
    have hqj : q j ≠ 0 := hq j
    field_simp
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self,
    add_zero, klDivergence_eq_sum]

/-- **Gibbs' inequality** for nonnegative normalized distributions with positive reference $q$:
$D_{\mathrm{KL}}(p \| q) \ge 0$ (delegating to `InformationTheory.discreteKLDiv_nonneg`). -/
theorem klDivergence_nonneg_of_nonneg {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 < q j)
    (hp_sum : ∑ j : ι, p j = 1) (hq_sum : ∑ j : ι, q j = 1) :
    0 ≤ klDivergence p q :=
  InformationTheory.discreteKLDiv_nonneg hp (fun j => (hq j).le) hp_sum hq_sum
    fun j hqj => absurd hqj (hq j).ne'

/-- **Gibbs' inequality**: the Kullback--Leibler divergence $D_{\mathrm{KL}}(p \| q)$ is
nonnegative for positive normalized discrete distributions $p$ and $q$. -/
theorem klDivergence_nonneg {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j)
    (hp_sum : ∑ j : ι, p j = 1) (hq_sum : ∑ j : ι, q j = 1) :
    0 ≤ klDivergence p q :=
  klDivergence_nonneg_of_nonneg (fun j => (hp j).le) hq hp_sum hq_sum

/-- For nonnegative normalized distributions with positive $q$, $D_{\mathrm{KL}}(p \| q) = 0$ if
and only if $p = q$. -/
theorem klDivergence_eq_zero_iff_of_nonneg {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 < q j)
    (hp_sum : ∑ j : ι, p j = 1) (hq_sum : ∑ j : ι, q j = 1) :
    klDivergence p q = 0 ↔ p = q := by
  rw [klDivergence_eq_sum_klFun (fun j => (hq j).ne') hp_sum hq_sum]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (hq j).le (InformationTheory.klFun_nonneg (div_nonneg (hp j) (hq j).le))]
  simp only [Finset.mem_univ, forall_true_left, mul_eq_zero, (hq _).ne', false_or]
  constructor
  · intro h
    ext j
    have hdiv : p j / q j = 1 :=
      (InformationTheory.klFun_eq_zero_iff (div_nonneg (hp j) (hq j).le)).mp (h j)
    exact (div_eq_one_iff_eq (hq j).ne').mp hdiv
  · rintro rfl j
    rw [div_self (hq j).ne', InformationTheory.klFun_one]

/-- For positive normalized discrete distributions $p$ and $q$, $D_{\mathrm{KL}}(p \| q) = 0$
if and only if $p = q$. -/
theorem klDivergence_eq_zero_iff {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j)
    (hp_sum : ∑ j : ι, p j = 1) (hq_sum : ∑ j : ι, q j = 1) :
    klDivergence p q = 0 ↔ p = q :=
  klDivergence_eq_zero_iff_of_nonneg (fun j => (hp j).le) hq hp_sum hq_sum

/-- When a grid strength profile has nonzero total sum, its normalized distribution has unit sum
and zero KL divergence against itself. -/
theorem klDivergence_normalizeGridStrength_self {ι : Type*} [Fintype ι] {S : ι → ℝ}
    (hsum : ∑ l : ι, S l ≠ 0) :
    (∑ j : ι, normalizeGridStrength S j = 1) ∧
    klDivergence (normalizeGridStrength S) (normalizeGridStrength S) = 0 := by
  refine ⟨?_, klDivergence_self _⟩
  simp_rw [normalizeGridStrength_def, ← Finset.sum_div, div_self hsum]

/-- When two grid strength profiles with nonzero total sum coincide on the energy grid, both
normalized distributions have unit sum and zero KL divergence. -/
theorem klDivergence_normalizeGridStrength_eq_zero_of_eq
    {ι : Type*} [Fintype ι] {S_gmres S_lanczos : ι → ℝ}
    (hsum : ∑ l : ι, S_gmres l ≠ 0) (h_eq : S_lanczos = S_gmres) :
    (∑ j : ι, normalizeGridStrength S_gmres j = 1) ∧
    (∑ j : ι, normalizeGridStrength S_lanczos j = 1) ∧
    klDivergence (normalizeGridStrength S_gmres) (normalizeGridStrength S_lanczos) = 0 := by
  have h1 := (klDivergence_normalizeGridStrength_self hsum).1
  refine ⟨h1, h_eq ▸ h1, ?_⟩
  rw [h_eq, klDivergence_self]

/-- For positive grid strength profiles $S^{\mathrm{GMRES}}$ and $S^{\mathrm{Lanczos}, m}$ on a
finite energy grid, $D_{\mathrm{KL}}(p \| q^{(m)}) = 0$ if and only if $S^{\mathrm{Lanczos}, m}$
is a positive scalar multiple of $S^{\mathrm{GMRES}}$. -/
theorem klDivergence_normalizeGridStrength_eq_zero_iff
    {ι : Type*} [Fintype ι]
    {S_gmres S_lanczos : ι → ℝ}
    (hG : ∀ j, 0 < S_gmres j) (hL : ∀ j, 0 < S_lanczos j) :
    klDivergence (normalizeGridStrength S_gmres) (normalizeGridStrength S_lanczos) = 0 ↔
      ∃ c : ℝ, 0 < c ∧ S_lanczos = c • S_gmres := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · constructor
    · intro _
      refine ⟨1, one_pos, ?_⟩
      ext j
      exact (IsEmpty.false j).elim
    · rintro ⟨c, -, rfl⟩
      rw [show normalizeGridStrength (c • S_gmres) = normalizeGridStrength S_gmres from
        funext fun j => (IsEmpty.false j).elim, klDivergence_self]
  · rw [klDivergence_eq_zero_iff (normalizeGridStrength_pos hG) (normalizeGridStrength_pos hL)
      (sum_normalizeGridStrength_eq_one hG) (sum_normalizeGridStrength_eq_one hL)]
    have hG_sum : 0 < ∑ l : ι, S_gmres l :=
      Finset.sum_pos (fun l _ => hG l) Finset.univ_nonempty
    have hL_sum : 0 < ∑ l : ι, S_lanczos l :=
      Finset.sum_pos (fun l _ => hL l) Finset.univ_nonempty
    constructor
    · intro heq
      refine ⟨(∑ l : ι, S_lanczos l) / (∑ l : ι, S_gmres l), div_pos hL_sum hG_sum, ?_⟩
      ext j
      have hj := congr_fun heq j
      rw [normalizeGridStrength_def, normalizeGridStrength_def] at hj
      simp only [Pi.smul_apply, smul_eq_mul]
      have hG_ne : ∑ l : ι, S_gmres l ≠ 0 := hG_sum.ne'
      have hL_ne : ∑ l : ι, S_lanczos l ≠ 0 := hL_sum.ne'
      field_simp at hj ⊢
      linarith
    · rintro ⟨c, hc, rfl⟩
      rw [normalizeGridStrength_smul hc.ne' hG_sum.ne']

end Papers.arxiv_2607_01114

end
