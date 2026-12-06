/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeongbin Jo, "Fourier-Diagonalized Natural
   Gradients and Sobolev Mirror Descent", arXiv:2607.01634, https://arxiv.org/abs/2607.01634.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NaturalGradient.EuclideanSobolevDuality
public import PaperLib.Optimization.NaturalGradient.PeriodicSobolevDuality

/-!
# Section 2: Fourier-Diagonalized Natural-Gradient Geometry

Formalization of Section 2 ("Fourier-Diagonalized Geometry and Sobolev Mirror Descent") of
Jeongbin Jo, *Fourier-Diagonalized Natural Gradients and Sobolev Mirror Descent*
(`arXiv:2607.01634`), covering positive self-adjoint translation-invariant operators $F$ on the
torus $\mathbb{T}^d$ and whole space $\mathbb{R}^d$ (or general finite-dimensional inner product
space $E$), the modewise inverse natural-gradient direction $\widehat{d}(\omega) =
\widehat{g}(\omega) / \lambda(\omega)$, exactness when $\lambda(\omega) = (1 + |\omega|^2)^s$,
and Sobolev spectral preconditioning bounds.

## Main declarations

- `Papers.arxiv_2607_01634.periodicSpectralMetric`,
  `Papers.arxiv_2607_01634.periodicSpectralMetric_def`,
  `Papers.arxiv_2607_01634.periodicNaturalGradDir_complexCoeff`,
  `Papers.arxiv_2607_01634.periodicSpectralMetric_apply_eq_iff`,
  `Papers.arxiv_2607_01634.periodicSpectralMetric_selfAdjoint`,
  `Papers.arxiv_2607_01634.periodicSpectralMetric_pos`,
  `Papers.arxiv_2607_01634.periodicDualMetric_selfAdjoint`,
  `Papers.arxiv_2607_01634.periodicDualMetric_coercive`,
  `Papers.arxiv_2607_01634.periodicSpectralMetric_bessel_eq`,
  `Papers.arxiv_2607_01634.periodicSpectralPreconditioner_bounds`,
  `Papers.arxiv_2607_01634.periodicMultiplierDomain`,
  `Papers.arxiv_2607_01634.periodicUnboundedSpectralMetric`,
  `Papers.arxiv_2607_01634.periodicUnboundedSpectralMetric_dense`,
  `Papers.arxiv_2607_01634.periodicUnboundedSpectralMetric_selfAdjoint`,
  `Papers.arxiv_2607_01634.periodicUnboundedSpectralMetric_pos`,
  `Papers.arxiv_2607_01634.periodicUnboundedSpectralMetric_apply_eq_iff`,
  `Papers.arxiv_2607_01634.periodicUnboundedNaturalGradDir_exists`,
  `Papers.arxiv_2607_01634.periodicSpectralGeometry_witness`:
  torus $\mathbb{T}^d$ translation-invariant natural-gradient direction, self-adjointness,
  positivity/coercivity, Bessel exactness, preconditioning, and general unbounded symbols.
- `Papers.arxiv_2607_01634.angularSpectralMetric`,
  `Papers.arxiv_2607_01634.angularSpectralMetric_def`,
  `Papers.arxiv_2607_01634.angularNaturalGradDir_fourier_ae`,
  `Papers.arxiv_2607_01634.angularSpectralMetric_apply_eq_iff`,
  `Papers.arxiv_2607_01634.angularSpectralMetric_selfAdjoint`,
  `Papers.arxiv_2607_01634.angularSpectralMetric_pos`,
  `Papers.arxiv_2607_01634.angularDualMetric_selfAdjoint`,
  `Papers.arxiv_2607_01634.angularDualMetric_coercive`,
  `Papers.arxiv_2607_01634.angularSpectralMetric_bessel_eq`,
  `Papers.arxiv_2607_01634.angularSpectralPreconditioner_bounds`,
  `Papers.arxiv_2607_01634.angularMultiplierDomain`,
  `Papers.arxiv_2607_01634.angularUnboundedSpectralMetric`,
  `Papers.arxiv_2607_01634.angularUnboundedSpectralMetric_dense`,
  `Papers.arxiv_2607_01634.angularUnboundedSpectralMetric_selfAdjoint`,
  `Papers.arxiv_2607_01634.angularUnboundedSpectralMetric_pos`,
  `Papers.arxiv_2607_01634.angularUnboundedSpectralMetric_apply_eq_iff`,
  `Papers.arxiv_2607_01634.angularUnboundedNaturalGradDir_exists`,
  `Papers.arxiv_2607_01634.euclideanNaturalGradDir_fourier_ae`,
  `Papers.arxiv_2607_01634.spectralGeometry_gaussian_witness`:
  whole-space $\mathbb{R}^d$ / $E$ translation-invariant natural-gradient direction,
  self-adjointness, positivity/coercivity, Bessel preconditioning, and general unbounded symbols.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Optimization Real
open scoped ComplexConjugate InnerProductSpace Topology

namespace Papers.arxiv_2607_01634

section TorusGeometry

open UnitAddTorus

variable (d : ℕ) (L : ℝ) [hL : Fact (0 < L)]

/-- Positive self-adjoint translation-invariant Fourier-multiplier metric operator
`F : H^{s₁}_per([0, L]^d) ≃L[ℝ] H^{s₂}_per([0, L]^d)` with positive even symbol `lam`. -/
@[expose, nolint defsWithUnderscore]
def periodicSpectralMetric (s₁ s₂ : ℝ) (lam : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, lam (-k) = lam k) {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ k, c * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2) ≤ lam k)
    (hUpper : ∀ k, lam k ≤ C * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2)) :
    PeriodicRealSobolev d L s₁ ≃L[ℝ] PeriodicRealSobolev d L s₂ :=
  periodicRealMultiplierCLE d L s₁ s₂ lam hEven hc hLower hUpper

variable {d L}

/-- Definitional unfolding of `periodicSpectralMetric`. -/
theorem periodicSpectralMetric_def (s₁ s₂ : ℝ) (lam : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, lam (-k) = lam k) {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ k, c * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2) ≤ lam k)
    (hUpper : ∀ k, lam k ≤ C * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2)) :
    periodicSpectralMetric d L s₁ s₂ lam hEven hc hLower hUpper =
      periodicRealMultiplierCLE d L s₁ s₂ lam hEven hc hLower hUpper :=
  rfl

/-- Forward Fourier action of a translation-invariant metric operator on $\mathbb{T}^d$:
`(F d)̂(k) = lam k * d̂(k)`. -/
theorem periodicSpectralMetric_complexCoeff {s₁ s₂ : ℝ} (lam : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, lam (-k) = lam k) {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ k, c * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2) ≤ lam k)
    (hUpper : ∀ k, lam k ≤ C * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2))
    (u : PeriodicRealSobolev d L s₁) (k : Fin d → ℤ) :
    (periodicSpectralMetric d L s₁ s₂ lam hEven hc hLower hUpper u).complexCoeff k =
      (lam k : ℂ) * u.complexCoeff k := by
  simp [periodicSpectralMetric_def, PeriodicRealSobolev.complexCoeff_def, Complex.ofReal_mul]
  ring

/-- Modewise natural-gradient direction `d = F⁻¹ g` on $\mathbb{T}^d$:
`d̂(k) = ĝ(k) / lam k`. -/
theorem periodicNaturalGradDir_complexCoeff {s₁ s₂ : ℝ} (lam : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, lam (-k) = lam k) {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ k, c * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2) ≤ lam k)
    (hUpper : ∀ k, lam k ≤ C * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2))
    (g : PeriodicRealSobolev d L s₂) (k : Fin d → ℤ) :
    ((periodicSpectralMetric d L s₁ s₂ lam hEven hc hLower hUpper).symm g).complexCoeff k =
      g.complexCoeff k / (lam k : ℂ) :=
  periodicRealMultiplierCLE_symm_complexCoeff lam hEven hc hLower hUpper g k

/-- Solving `F d = g` on $\mathbb{T}^d$ is equivalent to modewise scalar division
`d̂(k) = ĝ(k) / lam k`. -/
theorem periodicSpectralMetric_apply_eq_iff {s₁ s₂ : ℝ} (lam : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, lam (-k) = lam k) {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ k, c * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2) ≤ lam k)
    (hUpper : ∀ k, lam k ≤ C * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2))
    (u : PeriodicRealSobolev d L s₁) (g : PeriodicRealSobolev d L s₂) :
    periodicSpectralMetric d L s₁ s₂ lam hEven hc hLower hUpper u = g ↔
      ∀ k : Fin d → ℤ, u.complexCoeff k = g.complexCoeff k / (lam k : ℂ) := by
  let F := periodicSpectralMetric d L s₁ s₂ lam hEven hc hLower hUpper
  have hlam : ∀ k : Fin d → ℤ, (lam k : ℂ) ≠ 0 := fun k ↦ by
    have hpos : 0 < lam k :=
      lt_of_lt_of_le (mul_pos hc (one_add_periodicFreqSq_rpow_pos L _ k)) (hLower k)
    exact_mod_cast hpos.ne'
  constructor
  · intro h k
    subst h
    rw [← periodicNaturalGradDir_complexCoeff lam hEven hc hLower hUpper (F u) k,
      F.symm_apply_apply]
  · intro h
    apply F.symm.injective
    rw [F.symm_apply_apply]
    ext k
    · have hk := congrArg Complex.re (h k)
      have hsymm := congrArg Complex.re
        (periodicNaturalGradDir_complexCoeff lam hEven hc hLower hUpper g k)
      simp [PeriodicRealSobolev.complexCoeff_def] at hk hsymm
      exact hk.trans hsymm.symm
    · have hk := congrArg Complex.im (h k)
      have hsymm := congrArg Complex.im
        (periodicNaturalGradDir_complexCoeff lam hEven hc hLower hUpper g k)
      simp [PeriodicRealSobolev.complexCoeff_def] at hk hsymm
      exact neg_inj.mp (hk.trans hsymm.symm)

/-- Symmetry (self-adjointness with respect to the $H^s_{\mathrm{per}} \times H^{-s}_{\mathrm{per}}$
duality pairing) of `periodicSpectralMetric d L s (-s) lam`. -/
theorem periodicDualMetric_selfAdjoint (s : ℝ) (lam : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, lam (-k) = lam k) {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ k, c * (1 + periodicFreqSq L k) ^ ((s - (-s)) / 2) ≤ lam k)
    (hUpper : ∀ k, lam k ≤ C * (1 + periodicFreqSq L k) ^ ((s - (-s)) / 2))
    (u v : PeriodicRealSobolev d L s) :
    let F := periodicSpectralMetric d L s (-s) lam hEven hc hLower hUpper
    periodicRealDualPairing d L s u (F v) = periodicRealDualPairing d L s v (F u) := by
  intro F
  rw [periodicRealDualPairing_eq_tsum, periodicRealDualPairing_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  simp only [F, periodicSpectralMetric_def, periodicRealMultiplierCLE_cosCoeff,
    periodicRealMultiplierCLE_sinCoeff]
  ring

/-- Coercivity (strict positivity in $H^s_{\mathrm{per}} \times H^{-s}_{\mathrm{per}}$) of
`periodicSpectralMetric d L s (-s) lam`: `c * ‖u‖_{H^s}² ≤ ⟨u, F u⟩_{H^s × H^{-s}}`. -/
theorem periodicDualMetric_coercive (s : ℝ) (lam : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, lam (-k) = lam k) {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ k, c * (1 + periodicFreqSq L k) ^ ((s - (-s)) / 2) ≤ lam k)
    (hUpper : ∀ k, lam k ≤ C * (1 + periodicFreqSq L k) ^ ((s - (-s)) / 2))
    (u : PeriodicRealSobolev d L s) :
    let F := periodicSpectralMetric d L s (-s) lam hEven hc hLower hUpper
    c * ‖u‖ ^ 2 ≤ periodicRealDualPairing d L s u (F u) := by
  intro F
  refine hasSum_le (fun k ↦ ?_) ((PeriodicRealSobolev.hasSum_norm_sq u).mul_left c)
    (hasSum_periodicRealDualPairing s u (F u))
  have hlow : c * (1 + periodicFreqSq L k) ^ s ≤ lam k := by
    simpa [show (s - (-s)) / 2 = s by ring] using hLower k
  have hcoeff : 0 ≤ u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2 := by positivity
  have hLd : 0 ≤ L ^ d := pow_nonneg hL.out.le d
  simp only [F, periodicSpectralMetric_def, periodicRealMultiplierCLE_cosCoeff,
    periodicRealMultiplierCLE_sinCoeff]
  calc
    c * (L ^ d * (1 + periodicFreqSq L k) ^ s * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2))
        = L ^ d * (c * (1 + periodicFreqSq L k) ^ s) *
            (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := by ring
    _ ≤ L ^ d * lam k * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow hLd) hcoeff
    _ = L ^ d * (u.cosCoeff k * (lam k * u.cosCoeff k) +
          u.sinCoeff k * (lam k * u.sinCoeff k)) := by ring

/-- Self-adjointness of the $L^2_{\mathrm{per}}([0, L]^d)$ Fourier-multiplier operator
`periodicSpectralMetric d L 0 0 lam`: `⟪F u, v⟫_ℝ = ⟪u, F v⟫_ℝ`. -/
theorem periodicSpectralMetric_selfAdjoint (lam : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, lam (-k) = lam k) {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ k, c * (1 + periodicFreqSq L k) ^ ((0 - 0 : ℝ) / 2) ≤ lam k)
    (hUpper : ∀ k, lam k ≤ C * (1 + periodicFreqSq L k) ^ ((0 - 0 : ℝ) / 2))
    (u v : PeriodicRealSobolev d L 0) :
    let F := periodicSpectralMetric d L 0 0 lam hEven hc hLower hUpper
    ⟪F u, v⟫_ℝ = ⟪u, F v⟫_ℝ := by
  intro F
  rw [PeriodicRealSobolev.inner_eq_tsum (F u) v, PeriodicRealSobolev.inner_eq_tsum u (F v)]
  refine tsum_congr fun k ↦ ?_
  simp only [F, periodicSpectralMetric_def, periodicRealMultiplierCLE_cosCoeff,
    periodicRealMultiplierCLE_sinCoeff]
  ring

/-- Strict positivity of `periodicSpectralMetric d L 0 0 lam` on $L^2_{\mathrm{per}}([0, L]^d)$:
`0 < ⟪F u, u⟫_ℝ` for every nonzero `u : PeriodicRealSobolev d L 0`. -/
theorem periodicSpectralMetric_pos (lam : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, lam (-k) = lam k) {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ k, c * (1 + periodicFreqSq L k) ^ ((0 - 0 : ℝ) / 2) ≤ lam k)
    (hUpper : ∀ k, lam k ≤ C * (1 + periodicFreqSq L k) ^ ((0 - 0 : ℝ) / 2))
    {u : PeriodicRealSobolev d L 0} (hu : u ≠ 0) :
    0 < ⟪periodicSpectralMetric d L 0 0 lam hEven hc hLower hUpper u, u⟫_ℝ := by
  set F := periodicSpectralMetric d L 0 0 lam hEven hc hLower hUpper
  have hcoerc := periodicDualMetric_coercive 0 lam hEven hc (by simpa using hLower)
    (by simpa using hUpper) u
  have hinner : periodicRealDualPairing d L 0 u
      (periodicSpectralMetric d L 0 (-0) lam hEven hc (by simpa using hLower)
        (by simpa using hUpper) u) = ⟪F u, u⟫_ℝ := by
    rw [periodicRealDualPairing_eq_tsum, PeriodicRealSobolev.inner_eq_tsum (F u) u]
    refine tsum_congr fun k ↦ ?_
    simp only [F, periodicSpectralMetric_def, periodicRealMultiplierCLE_cosCoeff,
      periodicRealMultiplierCLE_sinCoeff, Real.rpow_zero, mul_one]
    ring
  dsimp only at hcoerc
  rw [hinner] at hcoerc
  exact lt_of_lt_of_le (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hu))) hcoerc

/-- When the Fourier symbol equals `lam k = (1 + |ω_k|²)^s`, the translation-invariant natural
gradient coincides identically with the Bessel inverse operator `(I - Δ)^{-s}`. -/
theorem periodicSpectralMetric_bessel_eq (s : ℝ) :
    let lam : (Fin d → ℤ) → ℝ := fun k ↦ (1 + periodicFreqSq L k) ^ s
    have hEven : ∀ k, lam (-k) = lam k := fun k ↦ by simp [lam, periodicFreqSq_neg]
    have hLow : ∀ k, 1 * (1 + periodicFreqSq L k) ^ ((s - (-s)) / 2) ≤ lam k := fun k ↦ by
      simp [lam]
    have hUp : ∀ k, lam k ≤ 1 * (1 + periodicFreqSq L k) ^ ((s - (-s)) / 2) := fun k ↦ by
      simp [lam]
    ∀ g : PeriodicRealSobolev d L (-s),
      (periodicSpectralMetric d L s (-s) lam hEven zero_lt_one hLow hUp).symm g =
        (periodicBesselDualEquiv d L s).symm g := by
  intro lam hEven hLow hUp g
  ext k
  · have hpos : (0 : ℝ) < 1 + periodicFreqSq L k :=
      lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
    simp [periodicSpectralMetric_def, Real.rpow_neg hpos.le, div_eq_inv_mul, lam]
  · have hpos : (0 : ℝ) < 1 + periodicFreqSq L k :=
      lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
    simp [periodicSpectralMetric_def, Real.rpow_neg hpos.le, div_eq_inv_mul, lam]

/-- Canonical Sobolev preconditioning on $\mathbb{T}^d$: preconditioning `F` by
`(I - Δ)^{-(s₁ - s₂)/2}` yields operator norm bounds `‖P u‖ ≤ C * ‖u‖` and
`‖P⁻¹ u‖ ≤ c⁻¹ * ‖u‖` (condition number `≤ C / c`). -/
theorem periodicSpectralPreconditioner_bounds {s₁ s₂ : ℝ} (lam : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, lam (-k) = lam k) {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ k, c * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2) ≤ lam k)
    (hUpper : ∀ k, lam k ≤ C * (1 + periodicFreqSq L k) ^ ((s₁ - s₂) / 2))
    (u : PeriodicRealSobolev d L s₁) :
    let F := periodicSpectralMetric d L s₁ s₂ lam hEven hc hLower hUpper
    let Binv := periodicBesselEquiv d L s₂ (-(s₁ - s₂) / 2)
    ‖(Binv (F u)).copy (by ring : s₂ - 2 * (-(s₁ - s₂) / 2) = s₁)‖ ≤ C * ‖u‖ ∧
      ‖F.symm (Binv.symm (u.copy (by ring : s₁ = s₂ - 2 * (-(s₁ - s₂) / 2))))‖ ≤ c⁻¹ * ‖u‖ :=
  periodicRealPreconditioned_norm_le lam hEven hc hLower hUpper u

/-- Non-degenerate intended-domain witness on the torus $[0, 2\pi]^d$: verifies joint
satisfiability of `periodicConstant d (2 * Real.pi) (-s) 1 ≠ 0`, `periodicFreqSq_two_pi`,
and Bessel natural-gradient inversion on $\mathbb{T}^d$. -/
theorem periodicSpectralGeometry_witness (d : ℕ) (s : ℝ) :
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    let g := periodicConstant d (2 * Real.pi) (-s) 1
    g ≠ 0 ∧
      ((periodicBesselDualEquiv d (2 * Real.pi) s).symm g).cosCoeff 0 = 1 := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  intro g
  refine ⟨periodicConstant_ne_zero d (2 * Real.pi) (-s) one_ne_zero, ?_⟩
  simp

section

variable (d L)

/-- Maximal $L^2(\mathbb{T}^d)$ domain of the unbounded Fourier-multiplier operator with symbol
`lam : (Fin d → ℤ) → ℝ` (no Bessel growth or lower-bound assumptions). -/
@[nolint defsWithUnderscore]
def periodicMultiplierDomain (lam : (Fin d → ℤ) → ℝ) :
    Submodule ℝ (PeriodicRealSobolev d L 0) where
  carrier :=
    {u : PeriodicRealSobolev d L 0 |
      Summable fun k : Fin d → ℤ ↦ lam k ^ 2 * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2)}
  zero_mem' := by
    simp [PeriodicRealSobolev.zero_cosCoeff, PeriodicRealSobolev.zero_sinCoeff]
  add_mem' {u v} hu hv := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      ((hu.mul_left 2).add (hv.mul_left 2))
    have hcos : (u.cosCoeff k + v.cosCoeff k) ^ 2 ≤
        2 * u.cosCoeff k ^ 2 + 2 * v.cosCoeff k ^ 2 := by
      nlinarith [sq_nonneg (u.cosCoeff k - v.cosCoeff k)]
    have hsin : (u.sinCoeff k + v.sinCoeff k) ^ 2 ≤
        2 * u.sinCoeff k ^ 2 + 2 * v.sinCoeff k ^ 2 := by
      nlinarith [sq_nonneg (u.sinCoeff k - v.sinCoeff k)]
    simp only [PeriodicRealSobolev.add_cosCoeff, PeriodicRealSobolev.add_sinCoeff]
    nlinarith [sq_nonneg (lam k)]
  smul_mem' c {u} hu := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      (hu.mul_left (c ^ 2))
    simp only [PeriodicRealSobolev.smul_cosCoeff, PeriodicRealSobolev.smul_sinCoeff]
    nlinarith [sq_nonneg (lam k)]

/-- Densely defined positive self-adjoint translation-invariant Fourier-multiplier operator
`F : L²(𝕋ᵈ) →ₗ.[ℝ] L²(𝕋ᵈ)` for an **arbitrary** positive even symbol `lam` (without requiring
two-sided Bessel bounds). -/
@[nolint defsWithUnderscore]
def periodicUnboundedSpectralMetric (lam : (Fin d → ℤ) → ℝ) (hEven : ∀ k, lam (-k) = lam k) :
    PeriodicRealSobolev d L 0 →ₗ.[ℝ] PeriodicRealSobolev d L 0 where
  domain := periodicMultiplierDomain d L lam
  toFun :=
    { toFun := fun u ↦
        ⟨fun k ↦ lam k * u.val.cosCoeff k, fun k ↦ lam k * u.val.sinCoeff k, by
          refine (memPeriodicRealSobolev_iff L 0 _ _).2 ⟨?_, ?_, ?_⟩
          · intro k; rw [hEven k, u.val.cosCoeff_neg]
          · intro k; rw [hEven k, u.val.sinCoeff_neg, mul_neg]
          · refine u.property.congr fun k ↦ ?_
            simp only [Real.rpow_zero, one_mul]
            ring⟩
      map_add' := fun u v ↦ by
        apply PeriodicRealSobolev.ext <;> ext k
        · change lam k * (u.val + v.val).cosCoeff k =
            lam k * u.val.cosCoeff k + lam k * v.val.cosCoeff k
          rw [PeriodicRealSobolev.add_cosCoeff, mul_add]
        · change lam k * (u.val + v.val).sinCoeff k =
            lam k * u.val.sinCoeff k + lam k * v.val.sinCoeff k
          rw [PeriodicRealSobolev.add_sinCoeff, mul_add]
      map_smul' := fun c u ↦ by
        apply PeriodicRealSobolev.ext <;> ext k
        · change lam k * (c • u.val).cosCoeff k = c * (lam k * u.val.cosCoeff k)
          rw [PeriodicRealSobolev.smul_cosCoeff]; ring
        · change lam k * (c • u.val).sinCoeff k = c * (lam k * u.val.sinCoeff k)
          rw [PeriodicRealSobolev.smul_sinCoeff]; ring }

end

omit hL in
/-- Complex Fourier coefficient action of `periodicUnboundedSpectralMetric`:
`(F u)̂(k) = lam k * û(k)` for every `u` in the domain. -/
theorem periodicUnboundedSpectralMetric_complexCoeff
    (lam : (Fin d → ℤ) → ℝ) (hEven : ∀ k, lam (-k) = lam k)
    (u : (periodicUnboundedSpectralMetric d L lam hEven).domain) (k : Fin d → ℤ) :
    (periodicUnboundedSpectralMetric d L lam hEven u).complexCoeff k =
      (lam k : ℂ) * u.val.complexCoeff k := by
  change ((lam k * u.val.cosCoeff k : ℝ) : ℂ) -
      Complex.I * ((lam k * u.val.sinCoeff k : ℝ) : ℂ) =
    (lam k : ℂ) * ((u.val.cosCoeff k : ℂ) - Complex.I * (u.val.sinCoeff k : ℂ))
  push_cast
  ring

section

variable (d L)

/-- Density of the domain of `periodicUnboundedSpectralMetric` in $L^2(\mathbb{T}^d)$ for any
symbol `lam`. -/
theorem periodicUnboundedSpectralMetric_dense
    (lam : (Fin d → ℤ) → ℝ) (hEven : ∀ k, lam (-k) = lam k) :
    Dense ((periodicUnboundedSpectralMetric d L lam hEven).domain :
      Set (PeriodicRealSobolev d L 0)) := by
  classical
  rw [Metric.dense_iff]
  intro u ε hε
  have hhas : Tendsto
      (fun s : Finset (Fin d → ℤ) ↦
        ∑ k ∈ s, L ^ d * (1 + periodicFreqSq L k) ^ (0 : ℝ) *
          (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2))
      atTop (𝓝 (‖u‖ ^ 2)) :=
    PeriodicRealSobolev.hasSum_norm_sq u
  rw [tendsto_atTop_nhds] at hhas
  obtain ⟨S₀, hS₀⟩ := hhas (Set.Ioo (‖u‖ ^ 2 - ε ^ 2) (‖u‖ ^ 2 + ε ^ 2))
    ⟨by linarith [sq_pos_of_pos hε], by linarith [sq_pos_of_pos hε]⟩
    isOpen_Ioo
  let S : Finset (Fin d → ℤ) := S₀ ∪ S₀.image (fun k ↦ -k)
  have hS_sub : S₀ ⊆ S := Finset.subset_union_left
  have hS_neg : ∀ k : Fin d → ℤ, (-k ∈ S ↔ k ∈ S) := by
    intro k
    simp only [S, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (hk | ⟨m, hm, hmk⟩)
      · exact Or.inr ⟨-k, hk, neg_neg k⟩
      · have : m = k := neg_inj.mp hmk
        exact Or.inl (this ▸ hm)
    · rintro (hk | ⟨m, hm, hmk⟩)
      · exact Or.inr ⟨k, hk, rfl⟩
      · have : -k = m := by rw [← hmk, neg_neg]
        exact Or.inl (this ▸ hm)
  have hmem_uS : MemPeriodicRealSobolev L 0
      (fun k ↦ if k ∈ S then u.cosCoeff k else 0)
      (fun k ↦ if k ∈ S then u.sinCoeff k else 0) := by
    refine (memPeriodicRealSobolev_iff L 0 _ _).2 ⟨?_, ?_, ?_⟩
    · intro k
      by_cases hk : k ∈ S
      · have hnk : -k ∈ S := (hS_neg k).2 hk
        simp [hk, hnk, u.cosCoeff_neg]
      · have hnk : -k ∉ S := fun h ↦ hk ((hS_neg k).1 h)
        simp [hk, hnk]
    · intro k
      by_cases hk : k ∈ S
      · have hnk : -k ∈ S := (hS_neg k).2 hk
        simp [hk, hnk, u.sinCoeff_neg]
      · have hnk : -k ∉ S := fun h ↦ hk ((hS_neg k).1 h)
        simp [hk, hnk]
    · refine summable_of_ne_finset_zero (s := S) fun k hk ↦ ?_
      simp [hk]
  let uS : PeriodicRealSobolev d L 0 :=
    ⟨fun k ↦ if k ∈ S then u.cosCoeff k else 0,
     fun k ↦ if k ∈ S then u.sinCoeff k else 0, hmem_uS⟩
  have huS_dom : uS ∈ (periodicUnboundedSpectralMetric d L lam hEven).domain := by
    change Summable fun k : Fin d → ℤ ↦ lam k ^ 2 * (uS.cosCoeff k ^ 2 + uS.sinCoeff k ^ 2)
    refine summable_of_ne_finset_zero (s := S) fun k hk ↦ ?_
    simp [uS, hk]
  have hS_bound := hS₀ S hS_sub
  have hdiff_sq : ‖u - uS‖ ^ 2 =
      ‖u‖ ^ 2 - ∑ k ∈ S, L ^ d * (1 + periodicFreqSq L k) ^ (0 : ℝ) *
        (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := by
    have hnorm := PeriodicRealSobolev.hasSum_norm_sq (u - uS)
    have hterm : ∀ k : Fin d → ℤ,
        L ^ d * (1 + periodicFreqSq L k) ^ (0 : ℝ) *
          ((u - uS).cosCoeff k ^ 2 + (u - uS).sinCoeff k ^ 2) =
        L ^ d * (1 + periodicFreqSq L k) ^ (0 : ℝ) *
          (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) -
        if k ∈ S then L ^ d * (1 + periodicFreqSq L k) ^ (0 : ℝ) *
          (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) else 0 := by
      intro k
      by_cases hk : k ∈ S <;>
        simp [uS, hk, PeriodicRealSobolev.sub_cosCoeff, PeriodicRealSobolev.sub_sinCoeff]
    have hhasS : HasSum (fun k : Fin d → ℤ ↦
        if k ∈ S then L ^ d * (1 + periodicFreqSq L k) ^ (0 : ℝ) *
          (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) else 0)
        (∑ k ∈ S, L ^ d * (1 + periodicFreqSq L k) ^ (0 : ℝ) *
          (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2)) := by
      change Tendsto _ atTop _
      refine tendsto_const_nhds.congr'
        (Filter.eventually_atTop.mpr ⟨S, fun s hs ↦ ?_⟩)
      simp [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hs]
    have hsub := (PeriodicRealSobolev.hasSum_norm_sq u).sub hhasS
    simp_rw [← hterm] at hsub
    exact hnorm.unique hsub
  have hdist : dist uS u < ε := by
    rw [dist_comm, dist_eq_norm]
    have hlt : ‖u - uS‖ ^ 2 < ε ^ 2 := by
      rw [hdiff_sq]
      linarith [hS_bound.1]
    nlinarith [norm_nonneg (u - uS), sq_nonneg (‖u - uS‖ - ε)]
  exact ⟨uS, hdist, huS_dom⟩

end

/-- Symmetry `⟪F u, v⟫_ℝ = ⟪u, F v⟫_ℝ` of `periodicUnboundedSpectralMetric` on its domain, for any
even real symbol `lam`. -/
theorem periodicUnboundedSpectralMetric_selfAdjoint
    (lam : (Fin d → ℤ) → ℝ) (hEven : ∀ k, lam (-k) = lam k)
    (u v : (periodicUnboundedSpectralMetric d L lam hEven).domain) :
    ⟪periodicUnboundedSpectralMetric d L lam hEven u, v.val⟫_ℝ =
      ⟪u.val, periodicUnboundedSpectralMetric d L lam hEven v⟫_ℝ := by
  rw [PeriodicRealSobolev.inner_eq_tsum, PeriodicRealSobolev.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  change L ^ d * (1 + periodicFreqSq L k) ^ (0 : ℝ) *
      (lam k * u.val.cosCoeff k * v.val.cosCoeff k +
        lam k * u.val.sinCoeff k * v.val.sinCoeff k) =
    L ^ d * (1 + periodicFreqSq L k) ^ (0 : ℝ) *
      (u.val.cosCoeff k * (lam k * v.val.cosCoeff k) +
        u.val.sinCoeff k * (lam k * v.val.sinCoeff k))
  ring

/-- Strict positivity `0 < ⟪F u, u⟫_ℝ` of `periodicUnboundedSpectralMetric` on its domain for any
positive even symbol `lam` (`∀ k, 0 < lam k`). -/
theorem periodicUnboundedSpectralMetric_pos
    (lam : (Fin d → ℤ) → ℝ) (hEven : ∀ k, lam (-k) = lam k)
    (hPos : ∀ k : Fin d → ℤ, 0 < lam k)
    {u : (periodicUnboundedSpectralMetric d L lam hEven).domain} (hu : u.val ≠ 0) :
    0 < ⟪periodicUnboundedSpectralMetric d L lam hEven u, u.val⟫_ℝ := by
  have hF : ⟪periodicUnboundedSpectralMetric d L lam hEven u, u.val⟫_ℝ =
      ∑' k : Fin d → ℤ, L ^ d * lam k * (u.val.cosCoeff k ^ 2 + u.val.sinCoeff k ^ 2) := by
    rw [PeriodicRealSobolev.inner_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    change L ^ d * (1 + periodicFreqSq L k) ^ (0 : ℝ) *
        (lam k * u.val.cosCoeff k * u.val.cosCoeff k +
          lam k * u.val.sinCoeff k * u.val.sinCoeff k) = _
    rw [Real.rpow_zero, mul_one]
    ring
  have hsumm : Summable fun k : Fin d → ℤ ↦
      L ^ d * lam k * (u.val.cosCoeff k ^ 2 + u.val.sinCoeff k ^ 2) := by
    have hinner := PeriodicRealSobolev.hasSum_inner
      (periodicUnboundedSpectralMetric d L lam hEven u) u.val
    refine (hinner.summable).congr fun k ↦ ?_
    change L ^ d * (1 + periodicFreqSq L k) ^ (0 : ℝ) *
        (lam k * u.val.cosCoeff k * u.val.cosCoeff k +
          lam k * u.val.sinCoeff k * u.val.sinCoeff k) = _
    rw [Real.rpow_zero, mul_one]
    ring
  have hne : ∃ k : Fin d → ℤ,
      0 < L ^ d * lam k * (u.val.cosCoeff k ^ 2 + u.val.sinCoeff k ^ 2) := by
    by_contra hall
    push Not at hall
    apply hu
    apply PeriodicRealSobolev.ext <;> ext k
    · have hk := hall k
      have hLd : 0 < L ^ d := pow_pos hL.out d
      have hsq : u.val.cosCoeff k ^ 2 + u.val.sinCoeff k ^ 2 ≤ 0 := by
        nlinarith [mul_pos hLd (hPos k), sq_nonneg (u.val.cosCoeff k), sq_nonneg (u.val.sinCoeff k)]
      have hcos0 : u.val.cosCoeff k = 0 := by
        nlinarith [sq_nonneg (u.val.cosCoeff k), sq_nonneg (u.val.sinCoeff k)]
      simp [PeriodicRealSobolev.zero_cosCoeff, hcos0]
    · have hk := hall k
      have hLd : 0 < L ^ d := pow_pos hL.out d
      have hsq : u.val.cosCoeff k ^ 2 + u.val.sinCoeff k ^ 2 ≤ 0 := by
        nlinarith [mul_pos hLd (hPos k), sq_nonneg (u.val.cosCoeff k), sq_nonneg (u.val.sinCoeff k)]
      have hsin0 : u.val.sinCoeff k = 0 := by
        nlinarith [sq_nonneg (u.val.cosCoeff k), sq_nonneg (u.val.sinCoeff k)]
      simp [PeriodicRealSobolev.zero_sinCoeff, hsin0]
  obtain ⟨k₀, hk₀⟩ := hne
  rw [hF]
  exact hsumm.tsum_pos (fun k ↦ by positivity [hL.out.le, (hPos k).le]) k₀ hk₀

omit hL in
/-- Equation (1) on $\mathbb{T}^d$ for an arbitrary positive even symbol `lam`:
solving `F d = g` is equivalent to modewise scalar division `d̂(k) = ĝ(k) / lam k`. -/
theorem periodicUnboundedSpectralMetric_apply_eq_iff
    (lam : (Fin d → ℤ) → ℝ) (hEven : ∀ k, lam (-k) = lam k)
    (hPos : ∀ k : Fin d → ℤ, 0 < lam k)
    (u : (periodicUnboundedSpectralMetric d L lam hEven).domain)
    (g : PeriodicRealSobolev d L 0) :
    periodicUnboundedSpectralMetric d L lam hEven u = g ↔
      ∀ k : Fin d → ℤ, u.val.complexCoeff k = g.complexCoeff k / (lam k : ℂ) := by
  have hlam : ∀ k : Fin d → ℤ, (lam k : ℂ) ≠ 0 := fun k ↦
    Complex.ofReal_ne_zero.mpr (hPos k).ne'
  constructor
  · intro h k
    have hk := congrArg (fun w : PeriodicRealSobolev d L 0 ↦ w.complexCoeff k) h
    rw [periodicUnboundedSpectralMetric_complexCoeff] at hk
    exact eq_div_of_mul_eq (hlam k) (by rw [mul_comm, hk])
  · intro h
    apply PeriodicRealSobolev.ext <;> ext k
    · have hk := congrArg Complex.re (h k)
      simp only [PeriodicRealSobolev.complexCoeff_def, Complex.sub_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero,
        sub_self, sub_zero] at hk
      have hdiv : ((g.cosCoeff k : ℂ) - Complex.I * (g.sinCoeff k : ℂ)) / (lam k : ℂ) =
          ((g.cosCoeff k / lam k : ℝ) : ℂ) - Complex.I * ((g.sinCoeff k / lam k : ℝ) : ℂ) := by
        push_cast; ring
      rw [hdiv, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero] at hk
      change lam k * u.val.cosCoeff k = g.cosCoeff k
      rw [hk, mul_div_cancel₀ _ (hPos k).ne']
    · have hk := congrArg Complex.im (h k)
      have hdiv : ((g.cosCoeff k : ℂ) - Complex.I * (g.sinCoeff k : ℂ)) / (lam k : ℂ) =
          ((g.cosCoeff k / lam k : ℝ) : ℂ) - Complex.I * ((g.sinCoeff k / lam k : ℝ) : ℂ) := by
        push_cast; ring
      simp only [PeriodicRealSobolev.complexCoeff_def, hdiv, Complex.sub_im, Complex.ofReal_im,
        Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_re, one_mul,
        zero_sub, zero_add] at hk
      have hsin : u.val.sinCoeff k = g.sinCoeff k / lam k := by linarith
      change lam k * u.val.sinCoeff k = g.sinCoeff k
      rw [hsin, mul_div_cancel₀ _ (hPos k).ne']

omit hL in
/-- Unique existence of the natural-gradient direction `d = F⁻¹ g` on $\mathbb{T}^d$ for an
arbitrary positive even symbol `lam` whenever `g` lies in the range
`∑_k lam(k)⁻² (c_k(g)² + s_k(g)²) < ∞`, with modewise spectrum `d̂(k) = ĝ(k) / lam(k)`. -/
theorem periodicUnboundedNaturalGradDir_exists
    (lam : (Fin d → ℤ) → ℝ) (hEven : ∀ k, lam (-k) = lam k)
    (hPos : ∀ k : Fin d → ℤ, 0 < lam k) (g : PeriodicRealSobolev d L 0)
    (hg : Summable fun k : Fin d → ℤ ↦ (lam k)⁻¹ ^ 2 * (g.cosCoeff k ^ 2 + g.sinCoeff k ^ 2)) :
    ∃! u : (periodicUnboundedSpectralMetric d L lam hEven).domain,
      periodicUnboundedSpectralMetric d L lam hEven u = g ∧
        ∀ k : Fin d → ℤ, u.val.complexCoeff k = g.complexCoeff k / (lam k : ℂ) := by
  have hmem : MemPeriodicRealSobolev L 0
      (fun k ↦ (lam k)⁻¹ * g.cosCoeff k) (fun k ↦ (lam k)⁻¹ * g.sinCoeff k) := by
    refine (memPeriodicRealSobolev_iff L 0 _ _).2 ⟨?_, ?_, ?_⟩
    · intro k; rw [hEven k, g.cosCoeff_neg]
    · intro k; rw [hEven k, g.sinCoeff_neg, mul_neg]
    · simpa [Real.rpow_zero, one_mul, mul_pow, mul_add] using hg
  let u₀ : PeriodicRealSobolev d L 0 :=
    ⟨fun k ↦ (lam k)⁻¹ * g.cosCoeff k, fun k ↦ (lam k)⁻¹ * g.sinCoeff k, hmem⟩
  have hu₀_dom : u₀ ∈ (periodicUnboundedSpectralMetric d L lam hEven).domain := by
    change Summable fun k : Fin d → ℤ ↦ lam k ^ 2 * (u₀.cosCoeff k ^ 2 + u₀.sinCoeff k ^ 2)
    refine (g.summable_weighted_sq).congr fun k ↦ ?_
    have hlam : lam k ≠ 0 := (hPos k).ne'
    simp only [u₀, Real.rpow_zero, one_mul]
    field_simp [hlam]
  let u : (periodicUnboundedSpectralMetric d L lam hEven).domain := ⟨u₀, hu₀_dom⟩
  have hcoeff : ∀ k : Fin d → ℤ, u.val.complexCoeff k = g.complexCoeff k / (lam k : ℂ) := by
    intro k
    simp only [u, u₀, PeriodicRealSobolev.complexCoeff_def]
    push_cast
    ring
  refine ⟨u, ⟨(periodicUnboundedSpectralMetric_apply_eq_iff lam hEven hPos u g).2 hcoeff, hcoeff⟩,
    fun v ⟨hv, _⟩ ↦ ?_⟩
  have hvc := (periodicUnboundedSpectralMetric_apply_eq_iff lam hEven hPos v g).1 hv
  apply Subtype.ext
  apply PeriodicRealSobolev.ext <;> ext k
  · have := congrArg Complex.re ((hvc k).trans (hcoeff k).symm)
    simpa [PeriodicRealSobolev.complexCoeff_def] using this
  · have := congrArg Complex.im ((hvc k).trans (hcoeff k).symm)
    simpa [PeriodicRealSobolev.complexCoeff_def] using this

end TorusGeometry

section WholeSpaceGeometry

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Positive self-adjoint translation-invariant Fourier-multiplier metric operator
`F : RealAngularSobolev E s₁ ≃L[ℝ] RealAngularSobolev E s₂` on whole space `E`. -/
@[expose, nolint defsWithUnderscore]
def angularSpectralMetric (s₁ s₂ : ℝ) (lam : E → ℝ)
    (hMeas : AEStronglyMeasurable lam volume) (hEven : ∀ᵐ ξ ∂volume, lam (-ξ) = lam ξ)
    {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ᵐ ξ ∂volume, c * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2) ≤ lam ξ)
    (hUpper : ∀ᵐ ξ ∂volume, lam ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2)) :
    RealAngularSobolev E s₁ ≃L[ℝ] RealAngularSobolev E s₂ :=
  RealAngularSobolev.angularMultiplierCLE E s₁ s₂ lam hMeas hEven hc hLower hUpper

variable {E}

/-- Definitional unfolding of `angularSpectralMetric`. -/
theorem angularSpectralMetric_def (s₁ s₂ : ℝ) (lam : E → ℝ)
    (hMeas : AEStronglyMeasurable lam volume) (hEven : ∀ᵐ ξ ∂volume, lam (-ξ) = lam ξ)
    {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ᵐ ξ ∂volume, c * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2) ≤ lam ξ)
    (hUpper : ∀ᵐ ξ ∂volume, lam ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2)) :
    angularSpectralMetric E s₁ s₂ lam hMeas hEven hc hLower hUpper =
      RealAngularSobolev.angularMultiplierCLE E s₁ s₂ lam hMeas hEven hc hLower hUpper :=
  rfl

/-- Almost-everywhere forward Fourier action on whole space `E`:
`(F d)̂(ξ) = lam ξ • d̂(ξ)`. -/
theorem angularSpectralMetric_fourier_ae {s₁ s₂ : ℝ} (lam : E → ℝ)
    (hMeas : AEStronglyMeasurable lam volume) (hEven : ∀ᵐ ξ ∂volume, lam (-ξ) = lam ξ)
    {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ᵐ ξ ∂volume, c * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2) ≤ lam ξ)
    (hUpper : ∀ᵐ ξ ∂volume, lam ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2))
    (u : RealAngularSobolev E s₁) :
    ((angularSpectralMetric E s₁ s₂ lam hMeas hEven hc hLower hUpper u).fourier : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ lam ξ • u.fourier ξ :=
  RealAngularSobolev.angularMultiplierCLE_fourier_ae lam hMeas hEven hc hLower hUpper u

/-- Almost-everywhere natural-gradient direction `d = F⁻¹ g` on whole space `E`:
`d̂(ξ) = ĝ(ξ) / lam ξ`. -/
theorem angularNaturalGradDir_fourier_ae {s₁ s₂ : ℝ} (lam : E → ℝ)
    (hMeas : AEStronglyMeasurable lam volume) (hEven : ∀ᵐ ξ ∂volume, lam (-ξ) = lam ξ)
    {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ᵐ ξ ∂volume, c * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2) ≤ lam ξ)
    (hUpper : ∀ᵐ ξ ∂volume, lam ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2))
    (g : RealAngularSobolev E s₂) :
    (((angularSpectralMetric E s₁ s₂ lam hMeas hEven hc hLower hUpper).symm g).fourier :
        E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ g.fourier ξ / (lam ξ : ℂ) := by
  filter_upwards [RealAngularSobolev.angularMultiplierCLE_symm_fourier_ae
      lam hMeas hEven hc hLower hUpper g] with ξ hξ
  change ((RealAngularSobolev.angularMultiplierCLE
    E s₁ s₂ lam hMeas hEven hc hLower hUpper).symm g).fourier ξ = _
  rw [hξ, Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]

/-- Solving `F d = g` on whole space `E` is equivalent to almost-everywhere scalar division
`d̂(ξ) = ĝ(ξ) / lam ξ`. -/
theorem angularSpectralMetric_apply_eq_iff {s₁ s₂ : ℝ} (lam : E → ℝ)
    (hMeas : AEStronglyMeasurable lam volume) (hEven : ∀ᵐ ξ ∂volume, lam (-ξ) = lam ξ)
    {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ᵐ ξ ∂volume, c * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2) ≤ lam ξ)
    (hUpper : ∀ᵐ ξ ∂volume, lam ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2))
    (u : RealAngularSobolev E s₁) (g : RealAngularSobolev E s₂) :
    angularSpectralMetric E s₁ s₂ lam hMeas hEven hc hLower hUpper u = g ↔
      ((u.fourier : E → ℂ) =ᵐ[volume] fun ξ : E ↦ g.fourier ξ / (lam ξ : ℂ)) := by
  let F := angularSpectralMetric E s₁ s₂ lam hMeas hEven hc hLower hUpper
  constructor
  · intro h
    subst h
    have h1 := angularNaturalGradDir_fourier_ae lam hMeas hEven hc hLower hUpper (F u)
    rwa [F.symm_apply_apply] at h1
  · intro h
    apply F.symm.injective
    rw [F.symm_apply_apply]
    exact RealAngularSobolev.eq_of_fourier_ae_eq
      (h.trans (angularNaturalGradDir_fourier_ae lam hMeas hEven hc hLower hUpper g).symm)

/-- Symmetry (self-adjointness with respect to `angularDualPairing E s`) of
`angularSpectralMetric E s (-s) lam` on whole space `E`. -/
theorem angularDualMetric_selfAdjoint (s : ℝ) (lam : E → ℝ)
    (hMeas : AEStronglyMeasurable lam volume) (hEven : ∀ᵐ ξ ∂volume, lam (-ξ) = lam ξ)
    {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ᵐ ξ ∂volume, c * (1 + ‖ξ‖ ^ 2) ^ ((s - (-s)) / 2) ≤ lam ξ)
    (hUpper : ∀ᵐ ξ ∂volume, lam ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((s - (-s)) / 2))
    (u v : RealAngularSobolev E s) :
    let F := angularSpectralMetric E s (-s) lam hMeas hEven hc hLower hUpper
    RealAngularSobolev.angularDualPairing E s u (F v) =
      RealAngularSobolev.angularDualPairing E s v (F u) := by
  intro F
  apply Complex.ofReal_inj.mp
  have h1 := RealAngularSobolev.integral_fourier_eq_angularDualPairing s u (F v)
  have h2 := RealAngularSobolev.integral_fourier_eq_angularDualPairing s v (F u)
  rw [← h1, ← h2]
  have hconj : star (∫ ξ : E, ⟪u.fourier ξ, (F v).fourier ξ⟫_ℂ) =
      ∫ ξ : E, ⟪u.fourier ξ, (F v).fourier ξ⟫_ℂ := by
    rw [h1]
    exact Complex.conj_ofReal _
  rw [← hconj]
  change starRingEnd ℂ (∫ ξ : E, ⟪u.fourier ξ, (F v).fourier ξ⟫_ℂ) = _
  rw [← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [angularSpectralMetric_fourier_ae lam hMeas hEven hc hLower hUpper v,
    angularSpectralMetric_fourier_ae lam hMeas hEven hc hLower hUpper u] with ξ hFv hFu
  change starRingEnd ℂ ⟪u.fourier ξ, (F v).fourier ξ⟫_ℂ = ⟪v.fourier ξ, (F u).fourier ξ⟫_ℂ
  rw [inner_conj_symm, hFv, hFu]
  have hsmul : ∀ (r : ℝ) (z : ℂ), (r : ℝ) • z = (r : ℂ) • z := fun _ _ ↦ rfl
  rw [hsmul, hsmul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-- Coercivity (strict positivity in $H^s(E) \times H^{-s}(E)$) of
`angularSpectralMetric E s (-s) lam`: `c * ‖u‖_{H^s}² ≤ ⟨u, F u⟩_{H^s × H^{-s}}`. -/
theorem angularDualMetric_coercive (s : ℝ) (lam : E → ℝ)
    (hMeas : AEStronglyMeasurable lam volume) (hEven : ∀ᵐ ξ ∂volume, lam (-ξ) = lam ξ)
    {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ᵐ ξ ∂volume, c * (1 + ‖ξ‖ ^ 2) ^ ((s - (-s)) / 2) ≤ lam ξ)
    (hUpper : ∀ᵐ ξ ∂volume, lam ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((s - (-s)) / 2))
    (u : RealAngularSobolev E s) :
    let F := angularSpectralMetric E s (-s) lam hMeas hEven hc hLower hUpper
    c * ‖u‖ ^ 2 ≤ RealAngularSobolev.angularDualPairing E s u (F u) := by
  intro F
  have hint_c : Integrable (fun ξ : E ↦ c * ((1 + ‖ξ‖ ^ 2) ^ s * ‖u.fourier ξ‖ ^ 2)) :=
    u.integrable_weighted_norm_sq_fourier.const_mul c
  have hL2_ae : (fun ξ : E ↦ ⟪((RealAngularSobolev.toL2Half E s u).halfFourier : E → ℂ) ξ,
      ((RealAngularSobolev.toL2Half E (-s) (F u)).halfFourier : E → ℂ) ξ⟫_ℂ) =ᵐ[volume]
      fun ξ : E ↦ ⟪u.fourier ξ, (F u).fourier ξ⟫_ℂ := by
    filter_upwards [u.fourier_ae_eq, (F u).fourier_ae_eq] with ξ hu hFu
    have h1 : (RealAngularSobolev.toL2Half E s u).halfFourier = u.halfFourier := rfl
    have h2 : (RealAngularSobolev.toL2Half E (-s) (F u)).halfFourier = (F u).halfFourier := rfl
    rw [h1, h2, hu, hFu]
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    have hsmul : ∀ (r : ℝ) (z : ℂ), (r : ℝ) • z = (r : ℂ) • z := fun _ _ ↦ rfl
    rw [hsmul, hsmul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hpos,
      show -s / 2 + - -s / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]
  have hint_cpx : Integrable (fun ξ : E ↦ ⟪u.fourier ξ, (F u).fourier ξ⟫_ℂ) volume :=
    (L2.integrable_inner (RealAngularSobolev.toL2Half E s u).halfFourier
      (RealAngularSobolev.toL2Half E (-s) (F u)).halfFourier).congr hL2_ae
  have hint_inner : Integrable (fun ξ : E ↦ (⟪u.fourier ξ, (F u).fourier ξ⟫_ℂ).re) :=
    hint_cpx.re
  have hpair_eq : RealAngularSobolev.angularDualPairing E s u (F u) =
      ∫ ξ : E, (⟪u.fourier ξ, (F u).fourier ξ⟫_ℂ).re := by
    have hc_eq := RealAngularSobolev.integral_fourier_eq_angularDualPairing s u (F u)
    have hre := congrArg Complex.re hc_eq
    rw [Complex.ofReal_re] at hre
    exact hre.symm.trans (integral_re hint_cpx).symm
  rw [← u.integral_weighted_norm_sq_fourier, ← integral_const_mul, hpair_eq]
  refine integral_mono_ae hint_c hint_inner ?_
  filter_upwards [hLower,
    angularSpectralMetric_fourier_ae lam hMeas hEven hc hLower hUpper u] with ξ hlow hFu
  have hlow' : c * (1 + ‖ξ‖ ^ 2) ^ s ≤ lam ξ := by
    simpa [show (s - (-s)) / 2 = s by ring] using hlow
  change c * ((1 + ‖ξ‖ ^ 2) ^ s * ‖u.fourier ξ‖ ^ 2) ≤ (⟪u.fourier ξ, (F u).fourier ξ⟫_ℂ).re
  rw [hFu]
  have hsmul : (lam ξ : ℝ) • u.fourier ξ = (lam ξ : ℂ) • u.fourier ξ := rfl
  have hre_norm : (⟪u.fourier ξ, u.fourier ξ⟫_ℂ).re = ‖u.fourier ξ‖ ^ 2 := by
    rw [RCLike.inner_apply, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hsmul, inner_smul_right, Complex.re_ofReal_mul, hre_norm]
  calc
    c * ((1 + ‖ξ‖ ^ 2) ^ s * ‖u.fourier ξ‖ ^ 2)
        = (c * (1 + ‖ξ‖ ^ 2) ^ s) * ‖u.fourier ξ‖ ^ 2 := by ring
    _ ≤ lam ξ * ‖u.fourier ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hlow' (sq_nonneg _)

/-- Self-adjointness of `angularSpectralMetric E 0 0 lam` on $H^0(E) \cong L^2(E)$:
`⟪F u, v⟫_ℝ = ⟪u, F v⟫_ℝ`. -/
theorem angularSpectralMetric_selfAdjoint (lam : E → ℝ)
    (hMeas : AEStronglyMeasurable lam volume) (hEven : ∀ᵐ ξ ∂volume, lam (-ξ) = lam ξ)
    {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ᵐ ξ ∂volume, c * (1 + ‖ξ‖ ^ 2) ^ ((0 - 0 : ℝ) / 2) ≤ lam ξ)
    (hUpper : ∀ᵐ ξ ∂volume, lam ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((0 - 0 : ℝ) / 2))
    (u v : RealAngularSobolev E 0) :
    let F := angularSpectralMetric E 0 0 lam hMeas hEven hc hLower hUpper
    ⟪F u, v⟫_ℝ = ⟪u, F v⟫_ℝ := by
  intro F
  let F' := angularSpectralMetric E 0 (-0) lam hMeas hEven hc (by simpa using hLower)
    (by simpa using hUpper)
  have hFv : (F v).copy neg_zero.symm = F' v := by
    apply RealAngularSobolev.eq_of_fourier_ae_eq
    rw [RealAngularSobolev.copy_fourier]
    exact (angularSpectralMetric_fourier_ae lam hMeas hEven hc hLower hUpper v).trans
      (angularSpectralMetric_fourier_ae lam hMeas hEven hc (by simpa using hLower)
        (by simpa using hUpper) v).symm
  have hFu : (F u).copy neg_zero.symm = F' u := by
    apply RealAngularSobolev.eq_of_fourier_ae_eq
    rw [RealAngularSobolev.copy_fourier]
    exact (angularSpectralMetric_fourier_ae lam hMeas hEven hc hLower hUpper u).trans
      (angularSpectralMetric_fourier_ae lam hMeas hEven hc (by simpa using hLower)
        (by simpa using hUpper) u).symm
  have hp1 : ⟪u, F v⟫_ℝ = RealAngularSobolev.angularDualPairing E 0 u (F' v) := by
    rw [← hFv]
    rfl
  have hp2 : ⟪F u, v⟫_ℝ = RealAngularSobolev.angularDualPairing E 0 v (F' u) := by
    rw [real_inner_comm, ← hFu]
    rfl
  rw [hp1, hp2]
  exact (angularDualMetric_selfAdjoint 0 lam hMeas hEven hc (by simpa using hLower)
    (by simpa using hUpper) u v).symm

/-- Strict positivity of `angularSpectralMetric E 0 0 lam` on $H^0(E) \cong L^2(E)$:
`0 < ⟪F u, u⟫_ℝ` for every nonzero `u : RealAngularSobolev E 0`. -/
theorem angularSpectralMetric_pos (lam : E → ℝ)
    (hMeas : AEStronglyMeasurable lam volume) (hEven : ∀ᵐ ξ ∂volume, lam (-ξ) = lam ξ)
    {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ᵐ ξ ∂volume, c * (1 + ‖ξ‖ ^ 2) ^ ((0 - 0 : ℝ) / 2) ≤ lam ξ)
    (hUpper : ∀ᵐ ξ ∂volume, lam ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((0 - 0 : ℝ) / 2))
    {u : RealAngularSobolev E 0} (hu : u ≠ 0) :
    0 < ⟪angularSpectralMetric E 0 0 lam hMeas hEven hc hLower hUpper u, u⟫_ℝ := by
  set F := angularSpectralMetric E 0 0 lam hMeas hEven hc hLower hUpper
  let F' := angularSpectralMetric E 0 (-0) lam hMeas hEven hc (by simpa using hLower)
    (by simpa using hUpper)
  have hFu : (F u).copy neg_zero.symm = F' u := by
    apply RealAngularSobolev.eq_of_fourier_ae_eq
    rw [RealAngularSobolev.copy_fourier]
    exact (angularSpectralMetric_fourier_ae lam hMeas hEven hc hLower hUpper u).trans
      (angularSpectralMetric_fourier_ae lam hMeas hEven hc (by simpa using hLower)
        (by simpa using hUpper) u).symm
  have hinner : RealAngularSobolev.angularDualPairing E 0 u (F' u) = ⟪F u, u⟫_ℝ := by
    rw [real_inner_comm, ← hFu]
    rfl
  have hcoerc := angularDualMetric_coercive 0 lam hMeas hEven hc (by simpa using hLower)
    (by simpa using hUpper) u
  dsimp only at hcoerc
  rw [hinner] at hcoerc
  exact lt_of_lt_of_le (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hu))) hcoerc

/-- When `lam ξ = (1 + ‖ξ‖²)^s`, the whole-space translation-invariant natural gradient agrees
identically with `(I - Δ)^{-s}`. -/
theorem angularSpectralMetric_bessel_eq (s : ℝ) :
    let lam : E → ℝ := fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ s
    have hMeas : AEStronglyMeasurable lam volume :=
      ((by fun_prop : Continuous fun ξ : E ↦ 1 + ‖ξ‖ ^ 2).rpow_const fun ξ ↦
        Or.inl (by positivity)).aestronglyMeasurable
    have hEven : ∀ᵐ ξ ∂volume, lam (-ξ) = lam ξ := .of_forall fun ξ ↦ by simp [lam]
    have hLow : ∀ᵐ ξ ∂volume, 1 * (1 + ‖ξ‖ ^ 2) ^ ((s - (-s)) / 2) ≤ lam ξ :=
      .of_forall fun ξ ↦ by simp [lam]
    have hUp : ∀ᵐ ξ ∂volume, lam ξ ≤ 1 * (1 + ‖ξ‖ ^ 2) ^ ((s - (-s)) / 2) :=
      .of_forall fun ξ ↦ by simp [lam]
    ∀ g : RealAngularSobolev E (-s),
      (angularSpectralMetric E s (-s) lam hMeas hEven zero_lt_one hLow hUp).symm g =
        (RealAngularSobolev.angularBesselDualEquiv E s).symm g := by
  intro lam hMeas hEven hLow hUp g
  apply RealAngularSobolev.eq_of_fourier_ae_eq
  filter_upwards [angularNaturalGradDir_fourier_ae lam hMeas hEven zero_lt_one hLow hUp g,
    RealAngularSobolev.angularBesselDualEquiv_symm_fourier_ae s g] with ξ h1 h2
  rw [h1, h2]
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  simp only [lam, Complex.real_smul, Complex.ofReal_inv, Real.rpow_neg hpos.le,
    inv_mul_eq_div]

/-- Whole-space Sobolev preconditioning bounds `‖P u‖ ≤ C * ‖u‖` and
`‖P⁻¹ u‖ ≤ c⁻¹ * ‖u‖`. -/
theorem angularSpectralPreconditioner_bounds {s₁ s₂ : ℝ} (lam : E → ℝ)
    (hMeas : AEStronglyMeasurable lam volume) (hEven : ∀ᵐ ξ ∂volume, lam (-ξ) = lam ξ)
    {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ᵐ ξ ∂volume, c * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2) ≤ lam ξ)
    (hUpper : ∀ᵐ ξ ∂volume, lam ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2))
    (u : RealAngularSobolev E s₁) :
    let F := angularSpectralMetric E s₁ s₂ lam hMeas hEven hc hLower hUpper
    let Binv := RealAngularSobolev.angularBesselEquiv E s₂ (-(s₁ - s₂) / 2)
    ‖(Binv (F u)).copy (by ring : s₂ - 2 * (-(s₁ - s₂) / 2) = s₁)‖ ≤ C * ‖u‖ ∧
      ‖F.symm (Binv.symm (u.copy (by ring : s₁ = s₂ - 2 * (-(s₁ - s₂) / 2))))‖ ≤ c⁻¹ * ‖u‖ := by
  simpa only [angularSpectralMetric_def] using
    RealAngularSobolev.angularPreconditioned_norm_le lam hMeas hEven hc hLower hUpper u

/-- Concrete $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) specialization of the spectral
natural-gradient direction formula $\widehat{d}(\omega) = \widehat{g}(\omega) / \lambda(\omega)$. -/
theorem euclideanNaturalGradDir_fourier_ae (d : ℕ) {s₁ s₂ : ℝ}
    (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (hMeas : AEStronglyMeasurable lam volume)
    (hEven : ∀ᵐ ω ∂volume, lam (-ω) = lam ω)
    {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ᵐ ω ∂volume, c * (1 + ‖ω‖ ^ 2) ^ ((s₁ - s₂) / 2) ≤ lam ω)
    (hUpper : ∀ᵐ ω ∂volume, lam ω ≤ C * (1 + ‖ω‖ ^ 2) ^ ((s₁ - s₂) / 2))
    (g : RealAngularSobolev (EuclideanSpace ℝ (Fin d)) s₂) :
    (((angularSpectralMetric (EuclideanSpace ℝ (Fin d)) s₁ s₂ lam hMeas hEven
        hc hLower hUpper).symm g).fourier : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ω ↦ g.fourier ω / (lam ω : ℂ) :=
  angularNaturalGradDir_fourier_ae lam hMeas hEven hc hLower hUpper g

/-- Non-degenerate intended-domain witness in $H^{-s}(\mathbb{R})$ verifying that
`angularSpectralMetric` acts nontrivially on `angularGaussian (-s) ≠ 0`. -/
theorem spectralGeometry_gaussian_witness (s : ℝ) :
    let g := angularGaussian (-s)
    g ≠ 0 ∧
      (((RealAngularSobolev.angularBesselDualEquiv ℝ s).symm g).fourier : ℝ → ℂ) =ᵐ[volume]
        fun ω : ℝ ↦ (Real.exp (-ω ^ 2 / 2) : ℂ) / (((1 + ω ^ 2) ^ s : ℝ) : ℂ) := by
  intro g
  refine ⟨angularGaussian_ne_zero (-s), ?_⟩
  filter_upwards [RealAngularSobolev.angularBesselDualEquiv_symm_fourier_ae s g,
    angularGaussian_fourier_ae (-s)] with ω hB hg
  rw [hB, hg]
  have hpos : (0 : ℝ) < 1 + ω ^ 2 := by positivity
  simp only [Real.norm_eq_abs, sq_abs, Complex.real_smul, Complex.ofReal_inv,
    Real.rpow_neg hpos.le, inv_mul_eq_div]

variable (E) in
/-- Maximal $L^2(E)$ domain of the unbounded Fourier-multiplier operator with measurable symbol
`lam : E → ℝ` (no Bessel growth or lower-bound assumptions). -/
@[nolint defsWithUnderscore]
def angularMultiplierDomain (lam : E → ℝ) : Submodule ℝ (RealAngularSobolev E 0) where
  carrier := {u : RealAngularSobolev E 0 | MemLp (fun ξ : E ↦ (lam ξ : ℝ) • u.fourier ξ) 2 volume}
  zero_mem' := by
    have hz : (fun ξ : E ↦ (lam ξ : ℝ) • (0 : RealAngularSobolev E 0).fourier ξ) =ᵐ[volume] 0 := by
      filter_upwards [AEEqFun.coeFn_zero (α := E) (β := ℂ) (μ := volume)] with ξ hξ
      have h0 : (0 : RealAngularSobolev E 0).fourier = 0 := RealAngularSobolev.fourier_zero
      rw [h0, hξ, Pi.zero_apply, smul_zero]
    exact (MemLp.zero (p := 2) (μ := volume)).ae_eq hz.symm
  add_mem' {u v} hu hv := by
    have hadd : (fun ξ : E ↦ (lam ξ : ℝ) • (u + v).fourier ξ) =ᵐ[volume]
        fun ξ : E ↦ (lam ξ : ℝ) • u.fourier ξ + (lam ξ : ℝ) • v.fourier ξ := by
      filter_upwards [AEEqFun.coeFn_add u.fourier v.fourier] with ξ hξ
      have hfu : (u + v).fourier = u.fourier + v.fourier := RealAngularSobolev.fourier_add u v
      rw [hfu, hξ, Pi.add_apply, smul_add]
    exact (hu.add hv).ae_eq hadd.symm
  smul_mem' c {u} hu := by
    have hsm : (fun ξ : E ↦ (lam ξ : ℝ) • (c • u).fourier ξ) =ᵐ[volume]
        fun ξ : E ↦ c • ((lam ξ : ℝ) • u.fourier ξ) := by
      filter_upwards [AEEqFun.coeFn_smul c u.fourier] with ξ hξ
      have hfu : (c • u).fourier = c • u.fourier := RealAngularSobolev.fourier_smul c u
      rw [hfu, hξ, Pi.smul_apply, smul_comm]
    exact (hu.const_smul c).ae_eq hsm.symm

lemma memLp_fourier_smul_exists
    (lam : E → ℝ) (hEven : ∀ᵐ ξ ∂volume, lam (-ξ) = lam ξ)
    (u : RealAngularSobolev E 0) (hu : MemLp (fun ξ : E ↦ (lam ξ : ℝ) • u.fourier ξ) 2 volume) :
    ∃ v : RealAngularSobolev E 0,
      (v.fourier : E → ℂ) =ᵐ[volume] fun ξ : E ↦ (lam ξ : ℝ) • u.fourier ξ := by
  let g : Lp ℂ 2 (volume : Measure E) := hu.toLp (fun ξ : E ↦ (lam ξ : ℝ) • u.fourier ξ)
  have hg_ae : (g : E → ℂ) =ᵐ[volume] fun ξ : E ↦ (lam ξ : ℝ) • (u.halfFourier : E → ℂ) ξ := by
    filter_upwards [hu.coeFn_toLp, u.fourier_ae_eq] with ξ h1 h2
    have h2' : u.fourier ξ = (u.halfFourier : E → ℂ) ξ := by
      simpa using h2
    rw [h1, h2']
  have hg_symm := RealAngularSobolev.conj_reflection_realSmul_ae lam hEven u.halfFourier g
    u.conj_reflection_halfFourier hg_ae
  obtain ⟨v₀, hv₀⟩ := exists_ofRealLp_of_conj_reflection hg_symm
  refine ⟨⟨v₀⟩, ?_⟩
  have hvh : (⟨v₀⟩ : RealAngularSobolev E 0).halfFourier = g := by
    rw [RealAngularSobolev.halfFourier_def, hv₀, (Lp.bochnerPlancherelEquiv E ℂ).apply_symm_apply]
  have hg2 : (g : E → ℂ) =ᵐ[volume] fun ξ : E ↦ (lam ξ : ℝ) • u.fourier ξ := hu.coeFn_toLp
  filter_upwards [(⟨v₀⟩ : RealAngularSobolev E 0).fourier_ae_eq, hg2] with ξ h1 h2
  have h1' : (⟨v₀⟩ : RealAngularSobolev E 0).fourier ξ =
      ((⟨v₀⟩ : RealAngularSobolev E 0).halfFourier : E → ℂ) ξ := by
    simpa using h1
  rw [hvh] at h1'
  exact h1'.trans h2

variable (E) in
/-- Densely defined positive self-adjoint translation-invariant Fourier-multiplier operator
`F : L²(E) →ₗ.[ℝ] L²(E)` for an **arbitrary** measurable positive even symbol `lam` (without
requiring two-sided Bessel bounds). -/
@[nolint defsWithUnderscore]
def angularUnboundedSpectralMetric (lam : E → ℝ)
    (hEven : ∀ᵐ ξ ∂volume, lam (-ξ) = lam ξ) :
    RealAngularSobolev E 0 →ₗ.[ℝ] RealAngularSobolev E 0 where
  domain := angularMultiplierDomain E lam
  toFun :=
    { toFun := fun u ↦ Classical.choose (memLp_fourier_smul_exists lam hEven u.val u.property)
      map_add' := fun u v ↦ by
        apply RealAngularSobolev.eq_of_fourier_ae_eq
        have huv := Classical.choose_spec
          (memLp_fourier_smul_exists lam hEven (u + v).val (u + v).property)
        have hu := Classical.choose_spec (memLp_fourier_smul_exists lam hEven u.val u.property)
        have hv := Classical.choose_spec (memLp_fourier_smul_exists lam hEven v.val v.property)
        have hadd_v :
            (Classical.choose (memLp_fourier_smul_exists lam hEven u.val u.property) +
              Classical.choose (memLp_fourier_smul_exists lam hEven v.val v.property)).fourier =
            (Classical.choose (memLp_fourier_smul_exists lam hEven u.val u.property)).fourier +
              (Classical.choose (memLp_fourier_smul_exists lam hEven v.val v.property)).fourier :=
          RealAngularSobolev.fourier_add _ _
        filter_upwards [huv, hu, hv, AEEqFun.coeFn_add u.val.fourier v.val.fourier,
          AEEqFun.coeFn_add
            (Classical.choose (memLp_fourier_smul_exists lam hEven u.val u.property)).fourier
            (Classical.choose (memLp_fourier_smul_exists lam hEven v.val v.property)).fourier]
          with ξ h1 h2 h3 hadd1 hadd2
        have huvf : (u.val + v.val).fourier = u.val.fourier + v.val.fourier :=
          RealAngularSobolev.fourier_add u.val v.val
        rw [h1, hadd_v, hadd2, Pi.add_apply, h2, h3]
        change (lam ξ : ℝ) • (u.val + v.val).fourier ξ = _
        rw [huvf, hadd1, Pi.add_apply, smul_add]
      map_smul' := fun c u ↦ by
        apply RealAngularSobolev.eq_of_fourier_ae_eq
        have hcu := Classical.choose_spec
          (memLp_fourier_smul_exists lam hEven (c • u).val (c • u).property)
        have hu := Classical.choose_spec (memLp_fourier_smul_exists lam hEven u.val u.property)
        let w : RealAngularSobolev E 0 :=
          Classical.choose (memLp_fourier_smul_exists lam hEven u.val u.property)
        have hsm_v : (c • w).fourier = c • w.fourier :=
          RealAngularSobolev.fourier_smul c w
        filter_upwards [hcu, hu, AEEqFun.coeFn_smul c u.val.fourier,
          AEEqFun.coeFn_smul c w.fourier] with ξ h1 h2 hsm1 hsm2
        have huf : ((↑(c • u) : RealAngularSobolev E 0).fourier) = c • u.val.fourier :=
          RealAngularSobolev.fourier_smul c u.val
        change ((Classical.choose
            (memLp_fourier_smul_exists lam hEven (c • u).val (c • u).property)).fourier :
            E → ℂ) ξ =
          (((RingHom.id ℝ c • w).fourier : E → ℂ) ξ)
        rw [RingHom.id_apply, hsm_v, hsm2, Pi.smul_apply]
        have hw : (w.fourier : E → ℂ) ξ = lam ξ • u.val.fourier ξ := h2
        rw [hw, h1, huf, hsm1, Pi.smul_apply, smul_comm] }

/-- Almost-everywhere Fourier action of `angularUnboundedSpectralMetric`:
`(F u)̂(ξ) = lam ξ • û(ξ)` a.e. for every `u` in the domain. -/
theorem angularUnboundedSpectralMetric_fourier_ae {lam : E → ℝ}
    (hEven : ∀ᵐ ξ ∂volume, lam (-ξ) = lam ξ)
    (u : (angularUnboundedSpectralMetric E lam hEven).domain) :
    ((angularUnboundedSpectralMetric E lam hEven u).fourier : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ lam ξ • u.val.fourier ξ :=
  Classical.choose_spec (memLp_fourier_smul_exists lam hEven u.val u.property)

/-- Density of the domain of `angularUnboundedSpectralMetric` in $L^2(E)$ for any measurable even
symbol `lam`. -/
theorem angularUnboundedSpectralMetric_dense (lam : E → ℝ)
    (hMeas : AEStronglyMeasurable lam volume) (hEven : ∀ᵐ ξ ∂volume, lam (-ξ) = lam ξ) :
    Dense ((angularUnboundedSpectralMetric E lam hEven).domain :
      Set (RealAngularSobolev E 0)) := by
  rw [Metric.dense_iff]
  intro u ε hε
  let lam₀ : E → ℝ := hMeas.mk lam
  have hlam_ae : lam =ᵐ[volume] lam₀ := hMeas.ae_eq_mk
  have hlam₀_meas : Measurable lam₀ := hMeas.stronglyMeasurable_mk.measurable
  let cut : ℕ → E → ℝ := fun n ξ ↦ if |lam₀ ξ| ≤ n ∧ |lam₀ (-ξ)| ≤ n then 1 else 0
  have hcut_meas : ∀ n : ℕ, AEStronglyMeasurable (cut n) volume := fun n ↦
    (Measurable.ite
      ((measurableSet_le (continuous_abs.measurable.comp hlam₀_meas) measurable_const).inter
        (measurableSet_le
          (continuous_abs.measurable.comp (hlam₀_meas.comp measurable_neg)) measurable_const))
      measurable_const measurable_const).aestronglyMeasurable
  have hcut_even : ∀ n : ℕ, ∀ᵐ ξ ∂volume, cut n (-ξ) = cut n ξ := fun n ↦ .of_forall fun ξ ↦ by
    simp only [cut, neg_neg, and_comm]
  have hcut_bound : ∀ n : ℕ, ∀ᵐ ξ ∂volume,
      (1 + ‖ξ‖ ^ 2) ^ (0 : ℝ) * cut n ξ ^ 2 ≤ (1 : ℝ) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (0 : ℝ) :=
    fun n ↦ .of_forall fun ξ ↦ by
      simp only [cut, Real.rpow_zero, one_mul, mul_one]
      split_ifs <;> norm_num
  let uCut : ℕ → RealAngularSobolev E 0 := fun n ↦
    RealAngularSobolev.mkAngularMultiplierCLM E 0 0 (cut n) (hcut_meas n) (hcut_even n) 1
      zero_le_one (hcut_bound n) u
  have huCut_dom : ∀ n : ℕ, uCut n ∈ (angularUnboundedSpectralMetric E lam hEven).domain := by
    intro n
    change MemLp (fun ξ : E ↦ (lam ξ : ℝ) • (uCut n).fourier ξ) 2 volume
    have hbd : ∀ᵐ ξ ∂volume, ‖(lam ξ : ℝ) • (uCut n).fourier ξ‖ ≤ (n : ℝ) * ‖u.fourier ξ‖ := by
      filter_upwards [RealAngularSobolev.mkAngularMultiplierCLM_fourier_ae 0 0 (cut n)
        (hcut_meas n) (hcut_even n) 1 zero_le_one (hcut_bound n) u, hlam_ae] with ξ hξ hlamξ
      rw [hξ]
      by_cases hcond : |lam₀ ξ| ≤ n ∧ |lam₀ (-ξ)| ≤ n
      · have hc1 : cut n ξ = 1 := by simp only [cut, hcond, and_self, ↓reduceIte]
        rw [hc1, one_smul, norm_smul, Real.norm_eq_abs, hlamξ]
        exact mul_le_mul_of_nonneg_right hcond.1 (norm_nonneg _)
      · have hc0 : cut n ξ = 0 := by simp only [cut, hcond, ↓reduceIte]
        rw [hc0, zero_smul, smul_zero, norm_zero]
        positivity
    have hae_meas : AEStronglyMeasurable (fun ξ : E ↦ (lam ξ : ℝ) • (uCut n).fourier ξ) volume :=
      (hMeas.smul (uCut n).fourier.aestronglyMeasurable)
    have hmem_u : MemLp (fun ξ : E ↦ (n : ℝ) * ‖u.fourier ξ‖) 2 volume := by
      have hu2 : MemLp (fun ξ : E ↦ (u.fourier : E → ℂ) ξ) 2 volume := by
        refine (Lp.memLp u.halfFourier).ae_eq ?_
        filter_upwards [u.fourier_ae_eq] with ξ hξ
        simp only [neg_zero, zero_div, Real.rpow_zero, one_smul] at hξ
        exact hξ.symm
      exact hu2.norm.const_mul (n : ℝ)
    exact hmem_u.mono' hae_meas hbd
  have hsq_tendsto : Tendsto (fun n : ℕ ↦ ‖u - uCut n‖ ^ 2) atTop (𝓝 0) := by
    have hnorm_eq : ∀ n : ℕ, ‖u - uCut n‖ ^ 2 =
        ∫ ξ : E, (1 - cut n ξ) ^ 2 * ‖u.fourier ξ‖ ^ 2 := by
      intro n
      rw [← (u - uCut n).integral_weighted_norm_sq_fourier]
      refine integral_congr_ae ?_
      filter_upwards [RealAngularSobolev.mkAngularMultiplierCLM_fourier_ae 0 0 (cut n)
        (hcut_meas n) (hcut_even n) 1 zero_le_one (hcut_bound n) u,
        AEEqFun.coeFn_sub u.fourier (uCut n).fourier] with ξ hcutξ hsubξ
      have hsub' : (u - uCut n).fourier = u.fourier - (uCut n).fourier :=
        RealAngularSobolev.fourier_sub u (uCut n)
      have hfac : u.fourier ξ - cut n ξ • u.fourier ξ = (1 - cut n ξ) • u.fourier ξ := by
        rw [sub_smul, one_smul]
      rw [Real.rpow_zero, one_mul, hsub', hsubξ, Pi.sub_apply, hcutξ, hfac, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [hnorm_eq]
    have hint_u : Integrable (fun ξ : E ↦ ‖u.fourier ξ‖ ^ 2) volume := by
      simpa using u.integrable_weighted_norm_sq_fourier
    have hmeas_seq : ∀ n : ℕ, AEStronglyMeasurable
        (fun ξ : E ↦ (1 - cut n ξ) ^ 2 * ‖u.fourier ξ‖ ^ 2) volume := fun n ↦
      (((aestronglyMeasurable_const.sub (hcut_meas n)).pow 2).mul
        (u.fourier.aestronglyMeasurable.norm.pow 2))
    have hbound_seq : ∀ n : ℕ, ∀ᵐ ξ ∂volume,
        ‖(1 - cut n ξ) ^ 2 * ‖u.fourier ξ‖ ^ 2‖ ≤ ‖u.fourier ξ‖ ^ 2 := fun n ↦
      .of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        have hc : (1 - cut n ξ) ^ 2 ≤ 1 := by
          dsimp only [cut]
          split_ifs <;> norm_num
        exact mul_le_of_le_one_left (sq_nonneg _) hc
    have hlim_seq : ∀ᵐ ξ ∂volume,
        Tendsto (fun n : ℕ ↦ (1 - cut n ξ) ^ 2 * ‖u.fourier ξ‖ ^ 2) atTop (𝓝 0) := by
      filter_upwards with ξ
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max |lam₀ ξ| |lam₀ (-ξ)|)
      have hev : ∀ n ≥ N₀, (1 - cut n ξ) ^ 2 * ‖u.fourier ξ‖ ^ 2 = 0 := by
        intro n hn
        have hle : |lam₀ ξ| ≤ n ∧ |lam₀ (-ξ)| ≤ n := by
          have h1 : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          exact ⟨(le_max_left _ _).trans (hN₀.trans h1),
            (le_max_right _ _).trans (hN₀.trans h1)⟩
        simp [cut, hle]
      exact tendsto_const_nhds.congr'
        (Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ (hev n hn).symm⟩)
    simpa using tendsto_integral_of_dominated_convergence
      (fun ξ : E ↦ ‖u.fourier ξ‖ ^ 2) hmeas_seq hint_u hbound_seq hlim_seq
  rw [Metric.tendsto_nhds] at hsq_tendsto
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hsq_tendsto (ε ^ 2) (sq_pos_of_pos hε))
  have hdist : dist (uCut N₀) u < ε := by
    rw [dist_comm, dist_eq_norm]
    have hlt : ‖u - uCut N₀‖ ^ 2 < ε ^ 2 := by
      have h1 := hN₀ N₀ le_rfl
      rw [Real.dist_eq, sub_zero] at h1
      exact lt_of_abs_lt h1
    nlinarith [norm_nonneg (u - uCut N₀), sq_nonneg (‖u - uCut N₀‖ - ε)]
  exact ⟨uCut N₀, hdist, huCut_dom N₀⟩

/-- Symmetry `⟪F u, v⟫_ℝ = ⟪u, F v⟫_ℝ` of `angularUnboundedSpectralMetric` on its domain, for any
even measurable real symbol `lam`. -/
theorem angularUnboundedSpectralMetric_selfAdjoint {lam : E → ℝ}
    (hEven : ∀ᵐ ξ ∂volume, lam (-ξ) = lam ξ)
    (u v : (angularUnboundedSpectralMetric E lam hEven).domain) :
    ⟪angularUnboundedSpectralMetric E lam hEven u, v.val⟫_ℝ =
      ⟪u.val, angularUnboundedSpectralMetric E lam hEven v⟫_ℝ := by
  let F := angularUnboundedSpectralMetric E lam hEven
  apply Complex.ofReal_inj.mp
  have h1 := RealAngularSobolev.integral_fourier_eq_angularDualPairing
    0 u.val ((F v).copy neg_zero.symm)
  have h2 := RealAngularSobolev.integral_fourier_eq_angularDualPairing
    0 v.val ((F u).copy neg_zero.symm)
  have hp1 : ⟪u.val, F v⟫_ℝ =
      RealAngularSobolev.angularDualPairing E 0 u.val ((F v).copy neg_zero.symm) := rfl
  have hp2 : ⟪F u, v.val⟫_ℝ =
      RealAngularSobolev.angularDualPairing E 0 v.val ((F u).copy neg_zero.symm) := by
    rw [real_inner_comm]; rfl
  rw [hp1, hp2, ← h1, ← h2]
  have hconj : star (∫ ξ : E, ⟪u.val.fourier ξ, ((F v).copy neg_zero.symm).fourier ξ⟫_ℂ) =
      ∫ ξ : E, ⟪u.val.fourier ξ, ((F v).copy neg_zero.symm).fourier ξ⟫_ℂ := by
    rw [h1]; exact Complex.conj_ofReal _
  conv_rhs =>
    rw [← hconj]
    change starRingEnd ℂ
      (∫ ξ : E, ⟪u.val.fourier ξ, ((F v).copy neg_zero.symm).fourier ξ⟫_ℂ)
    rw [← integral_conj]
  symm
  refine integral_congr_ae ?_
  filter_upwards [angularUnboundedSpectralMetric_fourier_ae hEven v,
    angularUnboundedSpectralMetric_fourier_ae hEven u] with ξ hFv hFu
  rw [RealAngularSobolev.copy_fourier, RealAngularSobolev.copy_fourier]
  change starRingEnd ℂ ⟪u.val.fourier ξ, (F v).fourier ξ⟫_ℂ = ⟪v.val.fourier ξ, (F u).fourier ξ⟫_ℂ
  rw [inner_conj_symm, hFv, hFu]
  have hsmul : ∀ (r : ℝ) (z : ℂ), (r : ℝ) • z = (r : ℂ) • z := fun _ _ ↦ rfl
  rw [hsmul, hsmul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-- Strict positivity `0 < ⟪F u, u⟫_ℝ` of `angularUnboundedSpectralMetric` on its domain for any
almost-everywhere positive measurable even symbol `lam`. -/
theorem angularUnboundedSpectralMetric_pos {lam : E → ℝ}
    (hEven : ∀ᵐ ξ ∂volume, lam (-ξ) = lam ξ)
    (hPos : ∀ᵐ ξ ∂volume, 0 < lam ξ)
    {u : (angularUnboundedSpectralMetric E lam hEven).domain} (hu : u.val ≠ 0) :
    0 < ⟪angularUnboundedSpectralMetric E lam hEven u, u.val⟫_ℝ := by
  let F := angularUnboundedSpectralMetric E lam hEven
  have hp : ⟪F u, u.val⟫_ℝ =
      RealAngularSobolev.angularDualPairing E 0 u.val ((F u).copy neg_zero.symm) := by
    rw [real_inner_comm]; rfl
  have hint_cpx :
      Integrable (fun ξ : E ↦ ⟪u.val.fourier ξ, ((F u).copy neg_zero.symm).fourier ξ⟫_ℂ)
        volume := by
    have hL2 :
        (fun ξ : E ↦ ⟪((RealAngularSobolev.toL2Half E 0 u.val).halfFourier : E → ℂ) ξ,
          ((RealAngularSobolev.toL2Half E (-0)
            ((F u).copy neg_zero.symm)).halfFourier : E → ℂ) ξ⟫_ℂ) =ᵐ[volume]
        fun ξ : E ↦ ⟪u.val.fourier ξ, ((F u).copy neg_zero.symm).fourier ξ⟫_ℂ := by
      filter_upwards [u.val.fourier_ae_eq, ((F u).copy neg_zero.symm).fourier_ae_eq] with ξ h1 h2
      have h1' : (RealAngularSobolev.toL2Half E 0 u.val).halfFourier = u.val.halfFourier := rfl
      have h2' : (RealAngularSobolev.toL2Half E (-0) ((F u).copy neg_zero.symm)).halfFourier =
          ((F u).copy neg_zero.symm).halfFourier := rfl
      rw [h1', h2', h1, h2]
      simp
    exact (L2.integrable_inner _ _).congr hL2
  have hpair_eq : ⟪F u, u.val⟫_ℝ =
      ∫ ξ : E, (⟪u.val.fourier ξ, ((F u).copy neg_zero.symm).fourier ξ⟫_ℂ).re := by
    rw [hp]
    have hc_eq := RealAngularSobolev.integral_fourier_eq_angularDualPairing
      0 u.val ((F u).copy neg_zero.symm)
    have hre := congrArg Complex.re hc_eq
    rw [Complex.ofReal_re] at hre
    exact hre.symm.trans (integral_re hint_cpx).symm
  have hae_pos : ∀ᵐ ξ ∂volume,
      (⟪u.val.fourier ξ, ((F u).copy neg_zero.symm).fourier ξ⟫_ℂ).re =
        lam ξ * ‖u.val.fourier ξ‖ ^ 2 := by
    filter_upwards [angularUnboundedSpectralMetric_fourier_ae hEven u] with ξ hFu
    rw [RealAngularSobolev.copy_fourier, hFu]
    have hsmul : (lam ξ : ℝ) • u.val.fourier ξ = (lam ξ : ℂ) • u.val.fourier ξ := rfl
    have hre_norm : (⟪u.val.fourier ξ, u.val.fourier ξ⟫_ℂ).re = ‖u.val.fourier ξ‖ ^ 2 := by
      rw [RCLike.inner_apply, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hsmul, inner_smul_right, Complex.re_ofReal_mul, hre_norm]
  have hint_real : Integrable (fun ξ : E ↦ lam ξ * ‖u.val.fourier ξ‖ ^ 2) volume :=
    hint_cpx.re.congr hae_pos
  have hval_eq : ⟪F u, u.val⟫_ℝ = ∫ ξ : E, lam ξ * ‖u.val.fourier ξ‖ ^ 2 :=
    hpair_eq.trans (integral_congr_ae hae_pos)
  rw [hval_eq]
  have hnonneg : 0 ≤ᵐ[volume] fun ξ : E ↦ lam ξ * ‖u.val.fourier ξ‖ ^ 2 := by
    filter_upwards [hPos] with ξ hξ
    positivity
  by_contra hle
  push Not at hle
  have hzero : ∫ ξ : E, lam ξ * ‖u.val.fourier ξ‖ ^ 2 = 0 :=
    le_antisymm hle (integral_nonneg_of_ae hnonneg)
  have hae_zero : (fun ξ : E ↦ lam ξ * ‖u.val.fourier ξ‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hint_real).mp hzero
  apply hu
  apply RealAngularSobolev.eq_of_fourier_ae_eq
  filter_upwards [hae_zero, hPos, AEEqFun.coeFn_zero (α := E) (β := ℂ) (μ := volume)]
    with ξ hz hξ h0
  have hmul : lam ξ * ‖u.val.fourier ξ‖ ^ 2 = 0 := hz
  rcases mul_eq_zero.mp hmul with hlam0 | hnorm0
  · exact absurd hlam0 hξ.ne'
  · have hn0 : u.val.fourier ξ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    rw [RealAngularSobolev.fourier_zero]
    exact hn0.trans h0.symm

/-- Equation (1) on whole space `E` for an arbitrary positive even measurable symbol `lam`:
solving `F d = g` is equivalent to almost-everywhere scalar division `d̂(ξ) = ĝ(ξ) / lam(ξ)`. -/
theorem angularUnboundedSpectralMetric_apply_eq_iff {lam : E → ℝ}
    (hEven : ∀ᵐ ξ ∂volume, lam (-ξ) = lam ξ) (hPos : ∀ᵐ ξ ∂volume, 0 < lam ξ)
    (u : (angularUnboundedSpectralMetric E lam hEven).domain)
    (g : RealAngularSobolev E 0) :
    angularUnboundedSpectralMetric E lam hEven u = g ↔
      ((u.val.fourier : E → ℂ) =ᵐ[volume] fun ξ : E ↦ g.fourier ξ / (lam ξ : ℂ)) := by
  constructor
  · intro h
    subst h
    filter_upwards [angularUnboundedSpectralMetric_fourier_ae hEven u, hPos] with ξ hFu hξ
    rw [hFu, Complex.real_smul, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hξ.ne')]
  · intro h
    apply RealAngularSobolev.eq_of_fourier_ae_eq
    filter_upwards [angularUnboundedSpectralMetric_fourier_ae hEven u, h, hPos] with ξ hFu huξ hξ
    rw [hFu, huξ, Complex.real_smul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hξ.ne')]

/-- Unique existence of the natural-gradient direction `d = F⁻¹ g` on whole space `E` for an
arbitrary positive even measurable symbol `lam` whenever `ĝ / lam ∈ L²(E)`. -/
theorem angularUnboundedNaturalGradDir_exists {lam : E → ℝ}
    (hEven : ∀ᵐ ξ ∂volume, lam (-ξ) = lam ξ) (hPos : ∀ᵐ ξ ∂volume, 0 < lam ξ)
    (g : RealAngularSobolev E 0)
    (hg : MemLp (fun ξ : E ↦ (lam ξ)⁻¹ • g.fourier ξ) 2 volume) :
    ∃! d : (angularUnboundedSpectralMetric E lam hEven).domain,
      angularUnboundedSpectralMetric E lam hEven d = g ∧
        ((d.val.fourier : E → ℂ) =ᵐ[volume] fun ξ : E ↦ g.fourier ξ / (lam ξ : ℂ)) := by
  have hEven_inv' : ∀ᵐ ξ ∂volume, (lam (-ξ))⁻¹ = (lam ξ)⁻¹ := by
    filter_upwards [hEven] with ξ hξ; rw [hξ]
  obtain ⟨d₀, hd₀⟩ := memLp_fourier_smul_exists (fun ξ ↦ (lam ξ)⁻¹) hEven_inv' g hg
  have hd₀_dom : d₀ ∈ (angularUnboundedSpectralMetric E lam hEven).domain := by
    change MemLp (fun ξ : E ↦ (lam ξ : ℝ) • d₀.fourier ξ) 2 volume
    have hae : (fun ξ : E ↦ (lam ξ : ℝ) • d₀.fourier ξ) =ᵐ[volume] g.fourier := by
      filter_upwards [hd₀, hPos] with ξ h1 hξ
      rw [h1, smul_smul, mul_inv_cancel₀ hξ.ne', one_smul]
    have hg2 : MemLp (fun ξ : E ↦ (g.fourier : E → ℂ) ξ) 2 volume := by
      refine (Lp.memLp g.halfFourier).ae_eq ?_
      filter_upwards [g.fourier_ae_eq] with ξ hξ
      simp only [neg_zero, zero_div, Real.rpow_zero, one_smul] at hξ
      exact hξ.symm
    exact hg2.ae_eq hae.symm
  let d : (angularUnboundedSpectralMetric E lam hEven).domain := ⟨d₀, hd₀_dom⟩
  have hdiv : ((d.val.fourier : E → ℂ) =ᵐ[volume] fun ξ : E ↦ g.fourier ξ / (lam ξ : ℂ)) := by
    filter_upwards [hd₀] with ξ hξ
    rw [hξ, Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
  refine ⟨d, ⟨(angularUnboundedSpectralMetric_apply_eq_iff hEven hPos d g).2 hdiv, hdiv⟩,
    fun d' ⟨hd', _⟩ ↦ ?_⟩
  have hd'div := (angularUnboundedSpectralMetric_apply_eq_iff hEven hPos d' g).1 hd'
  apply Subtype.ext
  exact RealAngularSobolev.eq_of_fourier_ae_eq (hd'div.trans hdiv.symm)

end WholeSpaceGeometry

end Papers.arxiv_2607_01634
