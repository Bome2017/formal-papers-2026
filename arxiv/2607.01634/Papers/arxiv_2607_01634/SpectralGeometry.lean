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
  `Papers.arxiv_2607_01634.periodicSpectralGeometry_witness`:
  torus $\mathbb{T}^d$ translation-invariant natural-gradient direction, self-adjointness,
  positivity/coercivity, Bessel exactness, and preconditioning.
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
  `Papers.arxiv_2607_01634.euclideanNaturalGradDir_fourier_ae`,
  `Papers.arxiv_2607_01634.spectralGeometry_gaussian_witness`:
  whole-space $\mathbb{R}^d$ / $E$ translation-invariant natural-gradient direction,
  self-adjointness, positivity/coercivity, and Bessel preconditioning.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Optimization Real
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2607_01634

section TorusGeometry

open UnitAddTorus

variable (d : ℕ) (L : ℝ) [hL : Fact (0 < L)]

/-- Positive self-adjoint translation-invariant Fourier-multiplier metric operator
`F : H^{s₁}_per([0, L]^d) ≃L[ℝ] H^{s₂}_per([0, L]^d)` with positive even symbol `lam`. -/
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

end TorusGeometry

section WholeSpaceGeometry

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Positive self-adjoint translation-invariant Fourier-multiplier metric operator
`F : RealAngularSobolev E s₁ ≃L[ℝ] RealAngularSobolev E s₂` on whole space `E`. -/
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

end WholeSpaceGeometry

end Papers.arxiv_2607_01634
