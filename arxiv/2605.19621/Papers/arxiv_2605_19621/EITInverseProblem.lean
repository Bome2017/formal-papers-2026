module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni S. Alberti, Damiana Lazzaro,
   Serena Morigi, Matteo Santacesaria, Shibo Wang, "Diffusion Graph Posterior Sampling for
   Nonlinear Inverse Problems with Application to Electrical Impedance Tomography",
   arXiv:2605.19621 (v1), https://arxiv.org/abs/2605.19621v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.NeumannSemigroup.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Continuum EIT Weak Formulation, Evaluation Metrics, and Adaptive Regularization

This module formalizes the continuum Electrical Impedance Tomography (EIT) / Calderón model
from Section 6, the quantitative reconstruction metrics (`MSE`, `RMSE`, `RelErr`, `SSIM`) from
Section 7.2, and the measurement-noise levels and clipped adaptive regularization schedule
$\lambda_t$ from Section 7.4 of Alberti, Lazzaro, Morigi, Santacesaria, and Wang
(`arXiv:2605.19621v1`).

## Main declarations

- `Papers.arxiv_2605_19621.IsAdmissibleConductivity`: uniform positivity and upper boundedness
  $0 < \sigma_{\min} \le \sigma(x) \le \sigma_{\max}$ almost everywhere on a bounded domain
  $\Omega \subset \mathbb{R}^d$.
- `Papers.arxiv_2605_19621.eitConductivityForm`,
  `Papers.arxiv_2605_19621.eitConductivityForm_symm`,
  `Papers.arxiv_2605_19621.eitConductivityForm_self_nonneg`,
  `Papers.arxiv_2605_19621.eit_alessandrini_energy_identity`: weighted elliptic bilinear form
  $a_\sigma(u, v) = \int_\Omega \sigma(x)\langle \nabla u(x), \nabla v(x)\rangle\,\mathrm{d}x$ on
  $W^{1,2}(\Omega)$, energy nonnegativity, and Alessandrini's nonlinear sensitivity identity.
- `Papers.arxiv_2605_19621.eitMSE`, `Papers.arxiv_2605_19621.eitRMSE`,
  `Papers.arxiv_2605_19621.eitRelErr`, `Papers.arxiv_2605_19621.eitLocalSSIM`,
  `Papers.arxiv_2605_19621.eitSSIM`: discrete mesh error metrics and structural similarity
  index with exact identity recovery and Cauchy–Schwarz upper bound $|\mathrm{SSIM}_k| \le 1$.
- `Papers.arxiv_2605_19621.noiseLevelLow`, `Papers.arxiv_2605_19621.noiseLevelHigh`,
  `Papers.arxiv_2605_19621.laplaceScaleOfStd`, `Papers.arxiv_2605_19621.adaptiveRegWeight`:
  noise levels $\sigma_1, \sigma_2$, equal-variance Laplace scale $b = \sigma_y / \sqrt{2}$, and
  clipped adaptive regularization schedule $\lambda_t$.

## Source correspondence

From `arxiv.tex`:

- `\label{sec:eit}` (`arxiv.tex:712-731`): `IsAdmissibleConductivity`, `eitConductivityForm`,
  `eitConductivityForm_symm`, `eitConductivityForm_self_nonneg`,
  `eit_alessandrini_energy_identity`.
- `\label{sec:fm}` / `\label{eq:relerr}` (`arxiv.tex:792-831`): `eitMSE`, `eitRMSE`, `eitRelErr`,
  `eitLocalSSIM`, `eitSSIM`, `eitLocalSSIM_self`, `abs_eitLocalSSIM_le_one`.
- `\label{sub:ex2}` / `\label{eq:nl}` (`arxiv.tex:987-1008`): `noiseLevelLow`, `noiseLevelHigh`,
  `laplaceScaleOfStd`, `theoreticalRegWeight`, `adaptiveRegWeight`, `adaptiveRegWeight_mem_Icc`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2605_19621

/-! ### 1. Continuum EIT Elliptic Conductivity Form and Alessandrini Identity -/

section ContinuumEIT

variable {d : ℕ}

/-- Admissible conductivity $\sigma : \mathbb{R}^d \to \mathbb{R}$ on an open domain
$\Omega \subset \mathbb{R}^d$: measurable and bounded below and above by positive constants
$0 < c_{\min} \le \sigma(x) \le c_{\max}$ almost everywhere in $\Omega$. -/
def IsAdmissibleConductivity (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  AEStronglyMeasurable σ (volume.restrict (Ω : Set _)) ∧
    ∃ cMin cMax : ℝ, 0 < cMin ∧ ∀ᵐ x ∂volume.restrict (Ω : Set _), σ x ∈ Icc cMin cMax

lemma isAdmissibleConductivity_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    IsAdmissibleConductivity Ω = fun σ ↦
      AEStronglyMeasurable σ (volume.restrict (Ω : Set _)) ∧
        ∃ cMin cMax : ℝ, 0 < cMin ∧ ∀ᵐ x ∂volume.restrict (Ω : Set _), σ x ∈ Icc cMin cMax := rfl

@[simp, grind =]
lemma isAdmissibleConductivity_iff (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAdmissibleConductivity Ω σ ↔
      AEStronglyMeasurable σ (volume.restrict (Ω : Set _)) ∧
        ∃ cMin cMax : ℝ, 0 < cMin ∧ ∀ᵐ x ∂volume.restrict (Ω : Set _), σ x ∈ Icc cMin cMax :=
  Iff.rfl

/-- Constant unit background conductivity $\sigma \equiv 1$ on $\Omega$, witnessing non-vacuity
of `IsAdmissibleConductivity`. -/
lemma isAdmissibleConductivity_one (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    IsAdmissibleConductivity Ω (fun _ ↦ 1) :=
  ⟨aestronglyMeasurable_const, 1, 1, zero_lt_one, ae_of_all _ fun _ ↦ ⟨le_rfl, le_rfl⟩⟩

/-- Weak elliptic EIT conductivity bilinear form
$a_\sigma(u, v) = \int_\Omega \sigma(x)\,\langle \nabla u(x), \nabla v(x)\rangle\,\mathrm{d}x$
for potentials $u, v \in W^{1,2}(\Omega)$. -/
noncomputable def eitConductivityForm (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u v : W1p volume Ω 2) : ℝ :=
  ∫ x in (Ω : Set _), σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ

lemma eitConductivityForm_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) :
    eitConductivityForm Ω σ =
      fun u v ↦ ∫ x in (Ω : Set _), σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ := rfl

@[simp, grind =]
lemma eitConductivityForm_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) (u v : W1p volume Ω 2) :
    eitConductivityForm Ω σ u v =
      ∫ x in (Ω : Set _), σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ := rfl

private lemma integrable_eit_weighted_inner {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsAdmissibleConductivity Ω σ)
    (u v : W1p volume Ω 2) :
    Integrable (fun x ↦ σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ)
      (volume.restrict (Ω : Set _)) := by
  rcases hσ with ⟨hmeas, cMin, cMax, hcMin, hbound⟩
  have hint := L2.integrable_inner (𝕜 := ℝ) (W1p.gradient u) (W1p.gradient v)
  refine (hint.norm.const_mul cMax).mono' (hmeas.mul hint.aestronglyMeasurable) ?_
  filter_upwards [hbound] with x hx
  have hσ_nonneg : 0 ≤ σ x := le_trans hcMin.le hx.1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hσ_nonneg]
  exact mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)

/-- Symmetry $a_\sigma(u, v) = a_\sigma(v, u)$ of the EIT elliptic conductivity form. -/
theorem eitConductivityForm_symm (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) (u v : W1p volume Ω 2) :
    eitConductivityForm Ω σ u v = eitConductivityForm Ω σ v u := by
  simp only [eitConductivityForm_apply, real_inner_comm]

/-- Nonnegativity of the Dirichlet energy $a_\sigma(u, u) \ge 0$ (representing the quadratic
form $\langle \Lambda_\sigma g, g \rangle \ge 0$ of the Neumann-to-Dirichlet operator). -/
theorem eitConductivityForm_self_nonneg {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsAdmissibleConductivity Ω σ)
    (u : W1p volume Ω 2) :
    0 ≤ eitConductivityForm Ω σ u u := by
  rcases hσ with ⟨_, cMin, _, hcMin, hbound⟩
  rw [eitConductivityForm_apply]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hbound] with x hx
  exact mul_nonneg (le_trans hcMin.le hx.1) real_inner_self_nonneg

/-- Uniform upper coercivity bound
$a_\sigma(u, u) \le c_{\max} \int_\Omega \lVert \nabla u(x)\rVert^2\,\mathrm{d}x$. -/
theorem eitConductivityForm_self_le {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsAdmissibleConductivity Ω σ)
    {cMin cMax : ℝ} (hbound : ∀ᵐ x ∂volume.restrict (Ω : Set _), σ x ∈ Icc cMin cMax)
    (u : W1p volume Ω 2) :
    eitConductivityForm Ω σ u u ≤
      cMax * ∫ x in (Ω : Set _), ⟪W1p.gradient u x, W1p.gradient u x⟫_ℝ := by
  rw [eitConductivityForm_apply, ← integral_const_mul]
  refine integral_mono_ae (integrable_eit_weighted_inner hσ u u)
    ((L2.integrable_inner (𝕜 := ℝ) (W1p.gradient u) (W1p.gradient u)).const_mul cMax) ?_
  filter_upwards [hbound] with x hx
  exact mul_le_mul_of_nonneg_right hx.2 real_inner_self_nonneg

/-- Uniform lower Dirichlet energy bound
$c_{\min} \int_\Omega \lVert \nabla u(x)\rVert^2\,\mathrm{d}x \le a_\sigma(u, u)$. -/
theorem lowerBound_mul_dirichletEnergy_le {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsAdmissibleConductivity Ω σ)
    {cMin cMax : ℝ} (hbound : ∀ᵐ x ∂volume.restrict (Ω : Set _), σ x ∈ Icc cMin cMax)
    (u : W1p volume Ω 2) :
    cMin * ∫ x in (Ω : Set _), ⟪W1p.gradient u x, W1p.gradient u x⟫_ℝ ≤
      eitConductivityForm Ω σ u u := by
  rw [eitConductivityForm_apply, ← integral_const_mul]
  refine integral_mono_ae
    ((L2.integrable_inner (𝕜 := ℝ) (W1p.gradient u) (W1p.gradient u)).const_mul cMin)
    (integrable_eit_weighted_inner hσ u u) ?_
  filter_upwards [hbound] with x hx
  exact mul_le_mul_of_nonneg_right hx.1 real_inner_self_nonneg

/-- **Alessandrini's energy identity** for EIT: if $u_1, u_2 \in W^{1,2}(\Omega)$ solve the weak
Neumann problems $a_{\sigma_1}(u_1, v) = L(v)$ and $a_{\sigma_2}(u_2, v) = L(v)$ for the same
boundary current functional $L$, then
$a_{\sigma_1}(u_1, u_1) - a_{\sigma_2}(u_2, u_2) =
\int_\Omega (\sigma_2 - \sigma_1)\lVert \nabla u_2\rVert^2\,\mathrm{d}x +
a_{\sigma_1}(u_1 - u_2, u_1 - u_2)$.
In particular, $\sigma_2 \ge \sigma_1$ yields
$a_{\sigma_1}(u_1, u_1) \ge a_{\sigma_2}(u_2, u_2)$. -/
theorem eit_alessandrini_energy_identity {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hσ₁ : IsAdmissibleConductivity Ω σ₁) (hσ₂ : IsAdmissibleConductivity Ω σ₂)
    {u₁ u₂ : W1p volume Ω 2}
    (hweak : eitConductivityForm Ω σ₁ u₁ u₂ = eitConductivityForm Ω σ₂ u₂ u₂) :
    eitConductivityForm Ω σ₁ u₁ u₁ - eitConductivityForm Ω σ₂ u₂ u₂ =
      (∫ x in (Ω : Set _), (σ₂ x - σ₁ x) * ⟪W1p.gradient u₂ x, W1p.gradient u₂ x⟫_ℝ) +
        eitConductivityForm Ω σ₁ (u₁ - u₂) (u₁ - u₂) := by
  have hi11 := integrable_eit_weighted_inner hσ₁ u₁ u₁
  have hi12 := integrable_eit_weighted_inner hσ₁ u₁ u₂
  have hi21 := integrable_eit_weighted_inner hσ₁ u₂ u₁
  have hi22_1 := integrable_eit_weighted_inner hσ₁ u₂ u₂
  have hi22_2 := integrable_eit_weighted_inner hσ₂ u₂ u₂
  have hsub : eitConductivityForm Ω σ₁ (u₁ - u₂) (u₁ - u₂) =
      eitConductivityForm Ω σ₁ u₁ u₁ - 2 * eitConductivityForm Ω σ₁ u₁ u₂ +
        eitConductivityForm Ω σ₁ u₂ u₂ := by
    simp only [eitConductivityForm_apply, W1p.gradient_sub]
    have hae : (fun x ↦ σ₁ x * ⟪(W1p.gradient u₁ - W1p.gradient u₂) x,
          (W1p.gradient u₁ - W1p.gradient u₂) x⟫_ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ (σ₁ x * ⟪W1p.gradient u₁ x, W1p.gradient u₁ x⟫_ℝ -
          (σ₁ x * ⟪W1p.gradient u₁ x, W1p.gradient u₂ x⟫_ℝ +
            σ₁ x * ⟪W1p.gradient u₂ x, W1p.gradient u₁ x⟫_ℝ)) +
          σ₁ x * ⟪W1p.gradient u₂ x, W1p.gradient u₂ x⟫_ℝ := by
      filter_upwards [Lp.coeFn_sub (W1p.gradient u₁) (W1p.gradient u₂)] with x hx
      rw [hx, Pi.sub_apply, inner_sub_left, inner_sub_right, inner_sub_right]
      ring
    calc
      ∫ x in (Ω : Set _), σ₁ x * ⟪(W1p.gradient u₁ - W1p.gradient u₂) x,
            (W1p.gradient u₁ - W1p.gradient u₂) x⟫_ℝ
        = ∫ x in (Ω : Set _),
            ((σ₁ x * ⟪W1p.gradient u₁ x, W1p.gradient u₁ x⟫_ℝ -
              (σ₁ x * ⟪W1p.gradient u₁ x, W1p.gradient u₂ x⟫_ℝ +
                σ₁ x * ⟪W1p.gradient u₂ x, W1p.gradient u₁ x⟫_ℝ)) +
              σ₁ x * ⟪W1p.gradient u₂ x, W1p.gradient u₂ x⟫_ℝ) := integral_congr_ae hae
      _ = (∫ x in (Ω : Set _),
            (σ₁ x * ⟪W1p.gradient u₁ x, W1p.gradient u₁ x⟫_ℝ -
              (σ₁ x * ⟪W1p.gradient u₁ x, W1p.gradient u₂ x⟫_ℝ +
                σ₁ x * ⟪W1p.gradient u₂ x, W1p.gradient u₁ x⟫_ℝ))) +
            ∫ x in (Ω : Set _), σ₁ x * ⟪W1p.gradient u₂ x, W1p.gradient u₂ x⟫_ℝ :=
          integral_add (hi11.sub (hi12.add hi21)) hi22_1
      _ = ((∫ x in (Ω : Set _), σ₁ x * ⟪W1p.gradient u₁ x, W1p.gradient u₁ x⟫_ℝ) -
            ((∫ x in (Ω : Set _), σ₁ x * ⟪W1p.gradient u₁ x, W1p.gradient u₂ x⟫_ℝ) +
              ∫ x in (Ω : Set _), σ₁ x * ⟪W1p.gradient u₂ x, W1p.gradient u₁ x⟫_ℝ)) +
            ∫ x in (Ω : Set _), σ₁ x * ⟪W1p.gradient u₂ x, W1p.gradient u₂ x⟫_ℝ :=
          congrArg (· + ∫ x in (Ω : Set _), σ₁ x * ⟪W1p.gradient u₂ x, W1p.gradient u₂ x⟫_ℝ)
            ((integral_sub hi11 (hi12.add hi21)).trans
              (congrArg ((∫ x in (Ω : Set _), σ₁ x * ⟪W1p.gradient u₁ x, W1p.gradient u₁ x⟫_ℝ) - ·)
                (integral_add hi12 hi21)))
      _ = eitConductivityForm Ω σ₁ u₁ u₁ - 2 * eitConductivityForm Ω σ₁ u₁ u₂ +
            eitConductivityForm Ω σ₁ u₂ u₂ := by
          have hsym : ∫ x in (Ω : Set _), σ₁ x * ⟪W1p.gradient u₂ x, W1p.gradient u₁ x⟫_ℝ =
              ∫ x in (Ω : Set _), σ₁ x * ⟪W1p.gradient u₁ x, W1p.gradient u₂ x⟫_ℝ := by
            simp only [real_inner_comm]
          rw [hsym, eitConductivityForm_apply, eitConductivityForm_apply, eitConductivityForm_apply]
          ring
  have hdiff : eitConductivityForm Ω σ₂ u₂ u₂ - eitConductivityForm Ω σ₁ u₂ u₂ =
      ∫ x in (Ω : Set _), (σ₂ x - σ₁ x) * ⟪W1p.gradient u₂ x, W1p.gradient u₂ x⟫_ℝ := by
    rw [eitConductivityForm_apply, eitConductivityForm_apply, ← integral_sub hi22_2 hi22_1]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    ring
  calc
    eitConductivityForm Ω σ₁ u₁ u₁ - eitConductivityForm Ω σ₂ u₂ u₂
      = (eitConductivityForm Ω σ₂ u₂ u₂ - eitConductivityForm Ω σ₁ u₂ u₂) +
          (eitConductivityForm Ω σ₁ u₁ u₁ - 2 * eitConductivityForm Ω σ₁ u₁ u₂ +
            eitConductivityForm Ω σ₁ u₂ u₂) := by
          rw [hweak]; ring
    _ = (∫ x in (Ω : Set _), (σ₂ x - σ₁ x) * ⟪W1p.gradient u₂ x, W1p.gradient u₂ x⟫_ℝ) +
          eitConductivityForm Ω σ₁ (u₁ - u₂) (u₁ - u₂) := by
          rw [hdiff, hsub]

end ContinuumEIT

/-! ### 2. Quantitative Reconstruction Metrics (`MSE`, `RMSE`, `RelErr`, `SSIM`) -/

section PerformanceMetrics

/-- Mean squared error $\mathrm{MSE}(x^{GT}, x^*) := \frac{1}{N} \sum_{i=1}^N (x^{GT}_i - x^*_i)^2$
on a mesh of $N$ vertices. -/
noncomputable def eitMSE {N : ℕ} (xGT xRec : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, (xGT i - xRec i) ^ 2

/-- Root mean squared error $\mathrm{RMSE}(x^{GT}, x^*) := \sqrt{\mathrm{MSE}(x^{GT}, x^*)}$. -/
noncomputable def eitRMSE {N : ℕ} (xGT xRec : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.sqrt (eitMSE xGT xRec)

/-- Relative $L^2$ error
$\mathrm{RelErr}(x^{GT}, x^*) := \lVert x^{GT} - x^*\rVert_2 / \lVert x^{GT}\rVert_2$. -/
noncomputable def eitRelErr {N : ℕ} (xGT xRec : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ‖xGT - xRec‖ / ‖xGT‖

lemma eitMSE_nonneg {N : ℕ} (xGT xRec : EuclideanSpace ℝ (Fin N)) :
    0 ≤ eitMSE xGT xRec := by
  rw [eitMSE]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

@[simp]
lemma eitMSE_self {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : eitMSE x x = 0 := by
  simp [eitMSE]

@[simp]
lemma eitRMSE_self {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : eitRMSE x x = 0 := by
  simp [eitRMSE]

@[simp]
lemma eitRelErr_self {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : eitRelErr x x = 0 := by
  simp [eitRelErr]

/-- Local window structural similarity index
$\mathrm{SSIM}_k = \frac{(2\mu^{GT}_k\mu^*_k + C_1)(2\sigma^{GT,*}_k + C_2)}
{((\mu^{GT}_k)^2 + (\mu^*_k)^2 + C_1)((\sigma^{GT}_k)^2 + (\sigma^*_k)^2 + C_2)}$. -/
noncomputable def eitLocalSSIM (C₁ C₂ μGT μRec varGT varRec cov : ℝ) : ℝ :=
  ((2 * μGT * μRec + C₁) * (2 * cov + C₂)) /
    (((μGT ^ 2 + μRec ^ 2) + C₁) * ((varGT + varRec) + C₂))

/-- Global structural similarity index $\mathrm{SSIM} := \frac{1}{K} \sum_{k=1}^K \mathrm{SSIM}_k$
averaged over $K$ local windows. -/
noncomputable def eitSSIM {K : ℕ} (localScores : Fin K → ℝ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, localScores k

/-- Exact recovery yields $\mathrm{SSIM}_k = 1$ whenever $C_1, C_2 > 0$ and $\sigma^2 \ge 0$. -/
theorem eitLocalSSIM_self {C₁ C₂ μ var : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hvar : 0 ≤ var) :
    eitLocalSSIM C₁ C₂ μ μ var var var = 1 := by
  rw [eitLocalSSIM]
  have hd1 : 0 < (μ ^ 2 + μ ^ 2) + C₁ := by positivity
  have hd2 : 0 < (var + var) + C₂ := by linarith
  have hnum : (2 * μ * μ + C₁) * (2 * var + C₂) =
      ((μ ^ 2 + μ ^ 2) + C₁) * ((var + var) + C₂) := by ring
  rw [hnum, div_self (mul_pos hd1 hd2).ne']

/-- Cauchy–Schwarz upper bound $|\mathrm{SSIM}_k| \le 1$ whenever
$|\sigma^{GT,*}_k| \le \sqrt{(\sigma^{GT}_k)^2 (\sigma^*_k)^2}$ and $C_1, C_2 > 0$. -/
theorem abs_eitLocalSSIM_le_one {C₁ C₂ μGT μRec varGT varRec cov : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hvarGT : 0 ≤ varGT) (hvarRec : 0 ≤ varRec)
    (hcov : |cov| ≤ Real.sqrt (varGT * varRec)) :
    |eitLocalSSIM C₁ C₂ μGT μRec varGT varRec cov| ≤ 1 := by
  have hd1 : 0 < (μGT ^ 2 + μRec ^ 2) + C₁ := by positivity
  have hd2 : 0 < (varGT + varRec) + C₂ := by linarith
  have hden_pos : 0 < ((μGT ^ 2 + μRec ^ 2) + C₁) * ((varGT + varRec) + C₂) :=
    mul_pos hd1 hd2
  have h1 : |2 * μGT * μRec + C₁| ≤ (μGT ^ 2 + μRec ^ 2) + C₁ := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (μGT - μRec), sq_nonneg (μGT + μRec)]
  have h2cov : -(varGT + varRec) ≤ 2 * cov ∧ 2 * cov ≤ varGT + varRec := by
    have hgm : 2 * Real.sqrt (varGT * varRec) ≤ varGT + varRec := by
      have hsq : Real.sqrt (varGT * varRec) ^ 2 = varGT * varRec :=
        Real.sq_sqrt (mul_nonneg hvarGT hvarRec)
      nlinarith [sq_nonneg (Real.sqrt (varGT * varRec)),
        sq_nonneg (Real.sqrt varGT - Real.sqrt varRec),
        Real.sq_sqrt hvarGT, Real.sq_sqrt hvarRec,
        Real.sqrt_mul hvarGT varRec]
    have hcov_bounds := abs_le.mp hcov
    constructor <;> linarith [hcov_bounds.1, hcov_bounds.2, hgm]
  have h2 : |2 * cov + C₂| ≤ (varGT + varRec) + C₂ := by
    rw [abs_le]
    constructor <;> linarith [h2cov.1, h2cov.2, hC₂]
  rw [eitLocalSSIM, abs_div, abs_of_pos hden_pos, div_le_one hden_pos, abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) hd1.le

end PerformanceMetrics

/-! ### 3. Measurement Noise Regimes and Clipped Adaptive Regularization -/

section AdaptiveRegularization

/-- Low measurement noise standard deviation
$\sigma_1 := 2 \times 10^{-3} \max_i |y^{\mathrm{GT}}_i|$. -/
noncomputable def noiseLevelLow {M : ℕ} [NeZero M] (yGT : Fin M → ℝ) : ℝ :=
  (2 : ℝ) / 1000 * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |yGT i|)

/-- High measurement noise standard deviation
$\sigma_2 := 10^{-2} \max_i |y^{\mathrm{GT}}_i|$. -/
noncomputable def noiseLevelHigh {M : ℕ} [NeZero M] (yGT : Fin M → ℝ) : ℝ :=
  (1 : ℝ) / 100 * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |yGT i|)

/-- Laplace scale parameter $b = \sigma_y / \sqrt{2}$ matching the variance $\sigma_y^2 = 2 b^2$
of Gaussian noise $\mathcal{N}(0, \sigma_y^2 I)$. -/
noncomputable def laplaceScaleOfStd (σy : ℝ) : ℝ :=
  σy / Real.sqrt 2

theorem two_mul_laplaceScaleOfStd_sq (σy : ℝ) :
    2 * (laplaceScaleOfStd σy) ^ 2 = σy ^ 2 := by
  rw [laplaceScaleOfStd, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Theoretical time-varying regularization weight
$\lambda_t^{\mathrm{theory}} = c \cdot \sigma_y^2 \sqrt{\bar{\alpha}_t} / (1 - \bar{\alpha}_t)$. -/
noncomputable def theoreticalRegWeight (c σy alphaBar : ℝ) : ℝ :=
  c * (σy ^ 2 / ((1 - alphaBar) / Real.sqrt alphaBar))

/-- Clipped adaptive regularization schedule
$\lambda_t = \mathrm{clip}(\lambda_t^{\mathrm{theory}}, \lambda_{\min}, \lambda_{\max})$. -/
noncomputable def adaptiveRegWeight (c σy alphaBar lamMin lamMax : ℝ) : ℝ :=
  max lamMin (min lamMax (theoreticalRegWeight c σy alphaBar))

theorem adaptiveRegWeight_mem_Icc {lamMin lamMax : ℝ} (hle : lamMin ≤ lamMax)
    (c σy alphaBar : ℝ) :
    adaptiveRegWeight c σy alphaBar lamMin lamMax ∈ Icc lamMin lamMax := by
  rw [adaptiveRegWeight, mem_Icc]
  exact ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩

end AdaptiveRegularization

end Papers.arxiv_2605_19621
