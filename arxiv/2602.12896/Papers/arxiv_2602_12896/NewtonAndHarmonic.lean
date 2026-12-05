module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Albach, Jean-François Barraud,
   Misha Bialy, Johanna Bimmermann, Ana Chávez Cáliz, Mihai Damian, Lina Deschamps, Umberto
   Hryniewicz, Vincent Humilière, Boris Khesin, Levin Maier, Agustin Moreno, Alexandru Oancea,
   Olga Paris-Romaskevich, Alfonso Sorrentino, Serge Tabachnikov, "Open problems in billiards
   and quantitative symplectic geometry", arXiv:2602.12896, https://arxiv.org/abs/2602.12896v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# 1.5-DOF Newton Equations and Harmonic Hyperplanes (`Bialy.tex`)

Lean 4 formalization of the mathematical statements in Misha Bialy's contribution
(`Contributions/Bialy.tex`, lines 39–49) to
*Open problems in billiards and quantitative symplectic geometry* (`arXiv:2602.12896v1`):

1. **1.5-DOF Newton equations `u'' = -V'_u(u, t)` with periodic potential**:
   - When the potential `V` is independent of `u`, solutions move with constant velocity
     `u t = v 0 * t + u 0` (`linear_motion_of_hasDerivAt_zero`).
   - For traveling-wave potentials `V(u, t) = W(n u + m t)` (`m ≠ 0`, `n ∈ ℤ`), the
     quadratic-in-momentum quantity `travelingWaveIntegral W n m u p t = (1 / 2) (n p + m)^2 +
     n^2 W(n u + m t)` is a conserved integral of motion along solutions
     (`hasDerivAt_travelingWaveIntegral_eq_zero`, `travelingWaveIntegral_const`,
     `normalizedTravelingWaveIntegral_const`), and at sufficiently large momentum `|p| > c`
     every orbit remains bounded away from `n p + m = 0` (`abs_momentum_shift_pos_of_large_init`).
2. **Elliptic PDE `Δ u = -V'_u(u, x₁, …, xₙ)` on `𝕋^{n+1}`**:
   - When `V` is independent of `u`, the PDE reduces to Laplace's equation `Δ u = 0`, and for
     every rotation vector `α ∈ ℝⁿ` and phase `c ∈ ℝ`, the affine hyperplane
     `affineHyperplaneFun α c x = inner ℝ α x + c` has constant gradient `α`, vanishing Hessian,
     and vanishing Laplacian (`gradient_affineHyperplaneFun`, `laplacian_affineHyperplaneFun`).
   - On any finite-measure domain `Ω`, affine hyperplanes strictly minimize the Dirichlet energy
     among perturbations with zero mean gradient (`dirichletEnergy_add_eq_of_integral_eq_zero`,
     `dirichletEnergy_le_add_of_integral_eq_zero`), and on `[0, 1]` every `1`-periodic `C¹`
     perturbation has zero mean derivative (`integral_deriv_unitInterval_eq_zero_of_periodic`).

## Main declarations

- `Papers.arxiv_2602_12896.travelingWaveIntegral`,
  `Papers.arxiv_2602_12896.travelingWaveIntegral_def`,
  `Papers.arxiv_2602_12896.hasDerivAt_travelingWaveIntegral_eq_zero`,
  `Papers.arxiv_2602_12896.travelingWaveIntegral_const`,
  `Papers.arxiv_2602_12896.normalizedTravelingWaveIntegral_const`,
  `Papers.arxiv_2602_12896.abs_momentum_shift_pos_of_large_init`,
  `Papers.arxiv_2602_12896.linear_motion_of_hasDerivAt_zero`.
- `Papers.arxiv_2602_12896.affineHyperplaneFun`,
  `Papers.arxiv_2602_12896.affineHyperplaneFun_def`,
  `Papers.arxiv_2602_12896.hasGradientAt_affineHyperplaneFun`,
  `Papers.arxiv_2602_12896.gradient_affineHyperplaneFun`,
  `Papers.arxiv_2602_12896.iteratedFDeriv_two_affineHyperplaneFun`,
  `Papers.arxiv_2602_12896.laplacian_affineHyperplaneFun`,
  `Papers.arxiv_2602_12896.dirichletEnergy_add_eq_of_integral_eq_zero`,
  `Papers.arxiv_2602_12896.dirichletEnergy_le_add_of_integral_eq_zero`,
  `Papers.arxiv_2602_12896.integral_deriv_unitInterval_eq_zero_of_periodic`.

## Source correspondence

- `Contributions/Bialy.tex` (lines 39–49).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Gradient Laplacian

namespace Papers.arxiv_2602_12896

/-! ### 1.5-DOF Newton equations with periodic potential -/

private lemma eq_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ s, HasDerivAt f 0 s) (t : ℝ) :
    f t = f 0 := by
  have hint : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 t := intervalIntegrable_const
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hf x) hint
  rw [intervalIntegral.integral_zero] at hsub
  linarith

/-- Quadratic-in-momentum integral of motion for the 1.5-DOF Newton equation with traveling-wave
potential `V(u, t) = W(n u + m t)`: `(1 / 2) * (n p + m)^2 + n^2 * W(n u + m t)`. -/
def travelingWaveIntegral (W : ℝ → ℝ) (n m : ℤ) (u p t : ℝ) : ℝ :=
  (1 / 2) * ((n : ℝ) * p + (m : ℝ)) ^ 2 + (n : ℝ) ^ 2 * W ((n : ℝ) * u + (m : ℝ) * t)

/-- Unfolding lemma for `travelingWaveIntegral`. -/
theorem travelingWaveIntegral_def (W : ℝ → ℝ) (n m : ℤ) (u p t : ℝ) :
    travelingWaveIntegral W n m u p t =
      (1 / 2) * ((n : ℝ) * p + (m : ℝ)) ^ 2 + (n : ℝ) ^ 2 * W ((n : ℝ) * u + (m : ℝ) * t) :=
  rfl

/-- Along any solution `(u, v)` of Newton's equation `u' = v`, `v' = -n W'(n u + m t)` with
differentiable `W`, the traveling-wave integral has zero time derivative at `t`. -/
theorem hasDerivAt_travelingWaveIntegral_eq_zero {W u v : ℝ → ℝ} {n m : ℤ} {t : ℝ}
    (hW : Differentiable ℝ W) (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v (-(n : ℝ) * deriv W ((n : ℝ) * u t + (m : ℝ) * t)) t) :
    HasDerivAt (fun s ↦ travelingWaveIntegral W n m (u s) (v s) s) 0 t := by
  have h1 : HasDerivAt (fun s ↦ (n : ℝ) * v s + (m : ℝ))
      ((n : ℝ) * (-(n : ℝ) * deriv W ((n : ℝ) * u t + (m : ℝ) * t))) t :=
    (hv.const_mul (n : ℝ)).add_const (m : ℝ)
  have h2 : HasDerivAt (fun s ↦ (1 / 2) * ((n : ℝ) * v s + (m : ℝ)) ^ 2)
      ((1 / 2) * (2 * ((n : ℝ) * v t + (m : ℝ)) ^ 1 *
        ((n : ℝ) * (-(n : ℝ) * deriv W ((n : ℝ) * u t + (m : ℝ) * t))))) t :=
    (h1.pow 2).const_mul (1 / 2)
  have harg : HasDerivAt (fun s ↦ (n : ℝ) * u s + (m : ℝ) * s)
      ((n : ℝ) * v t + (m : ℝ)) t := by
    convert (hu.const_mul (n : ℝ)).add ((hasDerivAt_id t).const_mul (m : ℝ)) using 1
    · ext s; simp
    · ring
  have h3 : HasDerivAt (fun s ↦ (n : ℝ) ^ 2 * W ((n : ℝ) * u s + (m : ℝ) * s))
      ((n : ℝ) ^ 2 * (deriv W ((n : ℝ) * u t + (m : ℝ) * t) * ((n : ℝ) * v t + (m : ℝ)))) t :=
    ((hW.differentiableAt.hasDerivAt).comp t harg).const_mul ((n : ℝ) ^ 2)
  have hsum : HasDerivAt (fun s ↦ travelingWaveIntegral W n m (u s) (v s) s)
      ((1 / 2) * (2 * ((n : ℝ) * v t + (m : ℝ)) ^ 1 *
        ((n : ℝ) * (-(n : ℝ) * deriv W ((n : ℝ) * u t + (m : ℝ) * t)))) +
        (n : ℝ) ^ 2 * (deriv W ((n : ℝ) * u t + (m : ℝ) * t) * ((n : ℝ) * v t + (m : ℝ)))) t := by
    convert h2.add h3 using 1
    ext s; simp [travelingWaveIntegral]
  convert hsum using 1
  ring

/-- Along any global solution `(u, v)` on `ℝ` of Newton's equation with traveling-wave potential
`W(n u + m t)`, `travelingWaveIntegral` is constant in `t`. -/
theorem travelingWaveIntegral_const {W u v : ℝ → ℝ} {n m : ℤ}
    (hW : Differentiable ℝ W) (hu : ∀ t, HasDerivAt u (v t) t)
    (hv : ∀ t, HasDerivAt v (-(n : ℝ) * deriv W ((n : ℝ) * u t + (m : ℝ) * t)) t) (t : ℝ) :
    travelingWaveIntegral W n m (u t) (v t) t = travelingWaveIntegral W n m (u 0) (v 0) 0 :=
  eq_of_hasDerivAt_zero (fun s ↦ hasDerivAt_travelingWaveIntegral_eq_zero hW (hu s) (hv s)) t

/-- For `n ≠ 0`, the normalized quadratic integral
`(1 / 2) * (v t + m / n)^2 + W(n u t + m t)` is constant along global solutions. -/
theorem normalizedTravelingWaveIntegral_const {W u v : ℝ → ℝ} {n m : ℤ} (hn : n ≠ 0)
    (hW : Differentiable ℝ W) (hu : ∀ t, HasDerivAt u (v t) t)
    (hv : ∀ t, HasDerivAt v (-(n : ℝ) * deriv W ((n : ℝ) * u t + (m : ℝ) * t)) t) (t : ℝ) :
    (1 / 2) * (v t + (m : ℝ) / (n : ℝ)) ^ 2 + W ((n : ℝ) * u t + (m : ℝ) * t) =
      (1 / 2) * (v 0 + (m : ℝ) / (n : ℝ)) ^ 2 + W ((n : ℝ) * u 0 + (m : ℝ) * 0) := by
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
  have h := travelingWaveIntegral_const hW hu hv t
  have hdiv := congrArg (· / (n : ℝ) ^ 2) h
  rw [travelingWaveIntegral_def, travelingWaveIntegral_def] at hdiv
  have hL : ((1 / 2) * ((n : ℝ) * v t + (m : ℝ)) ^ 2 +
        (n : ℝ) ^ 2 * W ((n : ℝ) * u t + (m : ℝ) * t)) / (n : ℝ) ^ 2 =
      (1 / 2) * (v t + (m : ℝ) / (n : ℝ)) ^ 2 + W ((n : ℝ) * u t + (m : ℝ) * t) := by
    field_simp [hn']
  have hR : ((1 / 2) * ((n : ℝ) * v 0 + (m : ℝ)) ^ 2 +
        (n : ℝ) ^ 2 * W ((n : ℝ) * u 0 + (m : ℝ) * 0)) / (n : ℝ) ^ 2 =
      (1 / 2) * (v 0 + (m : ℝ) / (n : ℝ)) ^ 2 + W ((n : ℝ) * u 0 + (m : ℝ) * 0) := by
    field_simp [hn']
  linarith [hdiv, hL, hR]

/-- **High-momentum trapping**: if `|W| ≤ M_W` and the initial momentum satisfies
`4 * n^2 * M_W < (n * v 0 + m)^2`, then `n * v t + m ≠ 0` for all `t ∈ ℝ`, so the energy level
defines a global invariant graph in the neighborhood of infinity. -/
theorem abs_momentum_shift_pos_of_large_init {W u v : ℝ → ℝ} {n m : ℤ} {M_W : ℝ}
    (hW : Differentiable ℝ W) (hW_bound : ∀ s, |W s| ≤ M_W)
    (hu : ∀ t, HasDerivAt u (v t) t)
    (hv : ∀ t, HasDerivAt v (-(n : ℝ) * deriv W ((n : ℝ) * u t + (m : ℝ) * t)) t)
    (hinit : 4 * (n : ℝ) ^ 2 * M_W < ((n : ℝ) * v 0 + (m : ℝ)) ^ 2) (t : ℝ) :
    0 < |(n : ℝ) * v t + (m : ℝ)| := by
  have hconst := travelingWaveIntegral_const hW hu hv t
  rw [travelingWaveIntegral_def, travelingWaveIntegral_def] at hconst
  have hWt : W ((n : ℝ) * u t + (m : ℝ) * t) ≤ M_W := (abs_le.1 (hW_bound _)).2
  have hW0 : -M_W ≤ W ((n : ℝ) * u 0 + (m : ℝ) * 0) := (abs_le.1 (hW_bound _)).1
  have hn2 : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
  have h1 : 2 * ((n : ℝ) ^ 2 * W ((n : ℝ) * u t + (m : ℝ) * t)) ≤
      2 * ((n : ℝ) ^ 2 * M_W) := by
    have := mul_le_mul_of_nonneg_left hWt hn2
    linarith
  have h2 : -(2 * ((n : ℝ) ^ 2 * M_W)) ≤
      2 * ((n : ℝ) ^ 2 * W ((n : ℝ) * u 0)) := by
    have := mul_le_mul_of_nonneg_left hW0 hn2
    simp only [mul_zero, add_zero, mul_neg] at this
    linarith
  have hconst2 : ((n : ℝ) * v t + (m : ℝ)) ^ 2 +
      2 * ((n : ℝ) ^ 2 * W ((n : ℝ) * u t + (m : ℝ) * t)) =
      ((n : ℝ) * v 0 + (m : ℝ)) ^ 2 + 2 * ((n : ℝ) ^ 2 * W ((n : ℝ) * u 0)) := by
    have hmul2 := congrArg (2 * ·) hconst
    simp only [mul_add, ← mul_assoc] at hmul2
    norm_num at hmul2
    rw [mul_assoc (2 : ℝ), mul_assoc (2 : ℝ)] at hmul2
    exact hmul2
  have hsq : 0 < ((n : ℝ) * v t + (m : ℝ)) ^ 2 := by
    rw [mul_assoc (4 : ℝ)] at hinit
    linarith
  exact abs_pos.2 (sq_pos_iff.1 hsq)

/-- When the potential does not depend on `u` (`v' = 0`), solutions move linearly with constant
velocity `v 0`. -/
theorem linear_motion_of_hasDerivAt_zero {u v : ℝ → ℝ}
    (hu : ∀ t, HasDerivAt u (v t) t) (hv : ∀ t, HasDerivAt v 0 t) (t : ℝ) :
    u t = v 0 * t + u 0 := by
  have hv_const : ∀ s, v s = v 0 := fun s ↦ eq_of_hasDerivAt_zero hv s
  have hlin : ∀ s, HasDerivAt (fun r ↦ u r - v 0 * r) 0 s := fun s ↦ by
    convert (hu s).sub ((hasDerivAt_id s).const_mul (v 0)) using 1
    · ext r; rfl
    · simp [hv_const s]
  have heq := eq_of_hasDerivAt_zero hlin t
  linarith

/-! ### Elliptic PDE `Δ u = -V'_u(u, x₁, …, xₙ)` and harmonic hyperplanes -/

section HarmonicHyperplane

variable {n : ℕ}

/-- Affine hyperplane function `x ↦ inner ℝ α x + c` on `EuclideanSpace ℝ (Fin n)`. -/
def affineHyperplaneFun (α : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ α x + c

/-- Unfolding lemma for `affineHyperplaneFun`. -/
theorem affineHyperplaneFun_def (α : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    affineHyperplaneFun α c x = inner ℝ α x + c :=
  rfl

/-- The affine hyperplane `x ↦ inner ℝ α x + c` has gradient `α` at every point `x`. -/
theorem hasGradientAt_affineHyperplaneFun (α : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (affineHyperplaneFun α c) α x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) α).hasFDerivAt).add_const c

/-- The gradient of the affine hyperplane `x ↦ inner ℝ α x + c` is identically `α`. -/
@[simp]
theorem gradient_affineHyperplaneFun (α : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (affineHyperplaneFun α c) x = α :=
  (hasGradientAt_affineHyperplaneFun α c x).gradient

/-- The second Fréchet derivative (hence all second partial derivatives) of an affine hyperplane
vanishes identically. -/
@[simp]
theorem iteratedFDeriv_two_affineHyperplaneFun (α : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ 2 (affineHyperplaneFun α c) x = 0 := by
  have hf : fderiv ℝ (affineHyperplaneFun α c) =
      fun _ ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) α := by
    ext y v
    simp [(hasGradientAt_affineHyperplaneFun α c y).hasFDerivAt.fderiv]
  ext v
  simp [iteratedFDeriv_two_apply, hf]

/-- An affine hyperplane is harmonic: `Δ (affineHyperplaneFun α c) = 0`. -/
@[simp]
theorem laplacian_affineHyperplaneFun (α : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    Δ (affineHyperplaneFun α c) = 0 := by
  ext x
  simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]

/-- Orthogonal decomposition of the Dirichlet energy on a finite-measure set `Ω` for a mean-zero
perturbation `g` of a constant slope `α`. -/
theorem dirichletEnergy_add_eq_of_integral_eq_zero [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμΩ : μ Ω < ⊤)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (α : EuclideanSpace ℝ (Fin n))
    (hg : IntegrableOn g Ω μ) (hg0 : ∫ x in Ω, g x ∂μ = 0)
    (hg2 : IntegrableOn (fun x ↦ ‖g x‖ ^ 2) Ω μ) :
    ∫ x in Ω, (1 / 2) * ‖α + g x‖ ^ 2 ∂μ =
      ∫ _ in Ω, (1 / 2) * ‖α‖ ^ 2 ∂μ + ∫ x in Ω, (1 / 2) * ‖g x‖ ^ 2 ∂μ := by
  have h1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 / 2) * ‖α‖ ^ 2) Ω μ :=
    integrableOn_const (hs := hμΩ.ne)
  have h2 : IntegrableOn (fun x ↦ inner ℝ α (g x)) Ω μ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) α).integrable_comp hg
  have h12 : IntegrableOn (fun x ↦ (1 / 2) * ‖α‖ ^ 2 + inner ℝ α (g x)) Ω μ := h1.add h2
  have h3 : IntegrableOn (fun x ↦ (1 / 2) * ‖g x‖ ^ 2) Ω μ := hg2.const_mul (1 / 2)
  have hcross : ∫ x in Ω, inner ℝ α (g x) ∂μ = 0 := by
    have heq := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) α).integral_comp_comm hg
    change ∫ x in Ω, inner ℝ α (g x) ∂μ = inner ℝ α (∫ x in Ω, g x ∂μ) at heq
    rw [heq, hg0, inner_zero_right]
  have hfun : (fun x ↦ (1 / 2) * ‖α + g x‖ ^ 2) =
      fun x ↦ ((1 / 2) * ‖α‖ ^ 2 + inner ℝ α (g x)) + (1 / 2) * ‖g x‖ ^ 2 := by
    ext x
    rw [norm_add_sq_real]
    ring
  rw [hfun, integral_add h12 h3, integral_add h1 h2, hcross, add_zero]

/-- Dirichlet energy minimality of affine hyperplanes: any mean-zero perturbation `g` increases (or
preserves) the Dirichlet energy of constant slope `α` on `Ω`. -/
theorem dirichletEnergy_le_add_of_integral_eq_zero [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμΩ : μ Ω < ⊤)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (α : EuclideanSpace ℝ (Fin n))
    (hg : IntegrableOn g Ω μ) (hg0 : ∫ x in Ω, g x ∂μ = 0)
    (hg2 : IntegrableOn (fun x ↦ ‖g x‖ ^ 2) Ω μ) :
    ∫ _ in Ω, (1 / 2) * ‖α‖ ^ 2 ∂μ ≤ ∫ x in Ω, (1 / 2) * ‖α + g x‖ ^ 2 ∂μ := by
  rw [dirichletEnergy_add_eq_of_integral_eq_zero hμΩ α hg hg0 hg2]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ by positivity)

/-- On `[0, 1]`, the derivative of any `1`-periodic `C¹` function has zero integral. -/
theorem integral_deriv_unitInterval_eq_zero_of_periodic {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hper : φ 1 = φ 0) :
    ∫ x in (0 : ℝ)..(1 : ℝ), deriv φ x = 0 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (deriv φ x) x := fun x _ ↦
    (hφ.differentiable (by decide)).differentiableAt.hasDerivAt
  have hint : IntervalIntegrable (deriv φ) volume 0 1 :=
    (hφ.continuous_deriv (by decide)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, hper, sub_self]

end HarmonicHyperplane

end Papers.arxiv_2602_12896
