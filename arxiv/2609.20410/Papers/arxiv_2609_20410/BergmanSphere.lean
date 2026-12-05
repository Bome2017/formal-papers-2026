module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Jacimovic, "Maximum Entropy
   Probability Distributions on Spheres with Fixed Mean Busemann Function and
   Holomorphic-Information-Geometric Model of Cognition", arXiv:2609.20410 (v1),
   https://arxiv.org/abs/2609.20410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20410.BergmanIntegral

/-!
# Bergman Balls, Cauchy-Bergman MaxEnt Distributions, and Berezin Kernels

This module formalizes the complex Bergman ball geometry, Busemann exponential-family MaxEnt
distributions on complex unit spheres, Cauchy-Bergman canonical subfamily, Busemann free-energy
minimization at inverse temperature `λ = m`, and Berezin / Szegő / normalized Bergman kernels from
Sections 2.3 and 3.1-3.2 of Vladimir Jacimovic's preprint *Maximum Entropy Probability
Distributions on Spheres with Fixed Mean Busemann Function and
Holomorphic-Information-Geometric Model of Cognition* (`arXiv:2609.20410v1`).

## Main declarations

* `Papers.arxiv_2609_20410.bergmanKernel` and `Papers.arxiv_2609_20410.bergmanMetricForm`:
  the Bergman reproducing kernel `((m + 1) * (1 - ⟪w, z⟫_ℂ) ^ (m + 1))⁻¹` and Bergman metric
  sesquilinear form on `EuclideanSpace ℂ (Fin m)`.
* `Papers.arxiv_2609_20410.bergmanProj`, `Papers.arxiv_2609_20410.bergmanOrthProj`,
  `Papers.arxiv_2609_20410.bergmanMobius`, and `Papers.arxiv_2609_20410.bergmanDist`:
  orthogonal projections onto `ℂ a`, involutive Möbius automorphisms `m_a` of the complex unit
  ball `Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1`, Rudin's inner-product identity
  `one_sub_inner_bergmanMobius`, and Möbius/unitary invariance of `bergmanDist`.
* `Papers.arxiv_2609_20410.complexSphereProbMeasure`: normalized spherical probability measure
  on `Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1`.
* `Papers.arxiv_2609_20410.bergmanBusemann`, `Papers.arxiv_2609_20410.bergmanNormConst`,
  `Papers.arxiv_2609_20410.integral_exp_bergmanBusemann`,
  `Papers.arxiv_2609_20410.bergmanNormConst_pos`, and
  `Papers.arxiv_2609_20410.bergmanMaxEntDensity`: the Busemann energy on the Bergman ball,
  hypergeometric normalizing integral `Z(λ, ‖z‖²)`, and unconditional MaxEnt theorem
  `bergmanMaxEnt_maximizes_entropy`.
* `Papers.arxiv_2609_20410.cauchyBergmanDensity`,
  `Papers.arxiv_2609_20410.integral_cauchyBergmanDensity`,
  `Papers.arxiv_2609_20410.bergmanCanonicalEnergyLevel`,
  `Papers.arxiv_2609_20410.busemannFreeEnergy_cauchyBergman_eq_zero`, and
  `Papers.arxiv_2609_20410.busemannFreeEnergy_cauchyBergman_unnorm_eq_log`: the Cauchy-Bergman
  subfamily at `λ = m`, unit probability mass, Möbius and unitary covariance, and equilibrium free
  energy at `λ = m`.
* `Papers.arxiv_2609_20410.berezinKernel`, `Papers.arxiv_2609_20410.bhattacharyyaCoeffCB`,
  `Papers.arxiv_2609_20410.szegoOverlap`,
  `Papers.arxiv_2609_20410.normalizedBergmanKernel`, and
  `Papers.arxiv_2609_20410.coherentStateCoeff`: the Berezin kernel, Bhattacharyya overlap,
  Szegő overlap, normalized Bergman kernel, and `SU(m, 1)` coherent-state basis coefficients.

## Source correspondence

* `Manuscript.tex`, Section 2.3.1, equations `\label{Bergman_kernel}`, and `\label{phia}` (lines
  447-491).
* `Manuscript.tex`, Section 2.3.2-2.3.3, equations `\label{Busemann_Bergman}` through
  `\label{energy_level_Bergman}`, Propositions 4-5, and Remarks 5-6 (lines 493-586).
* `Manuscript.tex`, Section 3.1-3.2, Corollary 2, equations `\label{Poisson_Szego}`,
  and Remark 7 (lines 595-685).

## Formalization Notes

* `Manuscript.tex`, Section 2.3.1 (line 463): `P_a(z)` is written with `(z† a) a / ‖a‖²` instead
  of `(a† z) a / ‖a‖²`; orthogonal projection onto `ℂ a` requires `@inner ℂ _ _ a z = a† z`, which
  also matches equation `\label{phia}` (`|1 - a† z|²`).
* `Manuscript.tex`, Section 3.1 (lines 618-622): `Z(m, ‖z‖²)` is written as `(1 - ‖z‖²)^{-m}`
  (omitting the prefactor `(1 - ‖z‖²)^m` from `\label{normalizing_constant_Bergman}`), and
  `ℱ_min = log(1 - ‖z‖²)` is equated to `-K(z, z̄)` rather than `- (m + 1)⁻¹ log ((m + 1) K(z, z))`.
* `Manuscript.tex`, Section 3.2, equation `\label{Bhatt_coef_Poisson_Szego}` (line 660): the
  Bhattacharyya coefficient `BhattC(z₁, z₂)` has exponent `m / 2` and therefore equals
  `Real.sqrt (berezinKernel m z₁ z₂)` rather than `berezinKernel m z₁ z₂`.
* `Manuscript.tex`, Section 3.2, Remark 7, equation `\label{normal_Bergman_kernel}` (line 670):
  `K(z, ζ) / (√K(z, z) √K(ζ, ζ))` has exponent `m + 1` and numerator
  `((1 - ‖z‖²)(1 - ‖ζ‖²))^{(m+1)/2}`, consistent with the coherent-state coefficients in
  line 679.
-/

@[expose] public section

open MeasureTheory Complex
open scoped ENNReal NNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2609_20410

/-! ### MaxEnt Busemann family, Cauchy-Bergman subfamily, and free energy -/

section MaxEntBergman

/-- MaxEnt Busemann exponential-family density on the Bergman sphere
(equation `\label{MaxEnt_Busemann_constraint_Bergman}`, eq. (531)):
`p(ξ | λ, z) = (₂F₁ λ λ m (‖z‖²) * Complex.normSq (1 - ⟪z, ξ⟫_ℂ) ^ λ)⁻¹`. -/
noncomputable def bergmanMaxEntDensity (m : ℕ) (lam : ℝ)
    (z xi : EuclideanSpace ℂ (Fin m)) : ℝ :=
  (₂F₁ lam lam (m : ℝ) (‖z‖ ^ 2) * Complex.normSq (1 - @inner ℂ _ _ z xi) ^ lam)⁻¹

/-- Pointwise identification of `gibbsExpDensity` on `complexSphereProbMeasure m` with
`bergmanMaxEntDensity m lam z` for `1 ≤ m` and `‖z‖ < 1`. -/
theorem gibbsExpDensity_bergmanBusemann_eq {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    {z : EuclideanSpace ℂ (Fin m)} (hz : ‖z‖ < 1)
    (xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1) :
    gibbsExpDensity (complexSphereProbMeasure m)
        (fun y : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦ bergmanBusemann y.1 z)
        lam xi =
      bergmanMaxEntDensity m lam z xi.1 := by
  have hxi : ‖xi.1‖ = 1 := by simp
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hd : 0 < Complex.normSq (1 - @inner ℂ _ _ z xi.1) :=
    Complex.normSq_pos.mpr (one_sub_inner_ne_zero hz hxi.le)
  rw [gibbsExpDensity_def, integral_exp_bergmanBusemann hm lam hz, bergmanNormConst_def,
    exp_mul_bergmanBusemann lam hz hxi, Real.div_rpow h1z.le hd.le, bergmanMaxEntDensity]
  have hpow_ne : (1 - ‖z‖ ^ 2) ^ lam ≠ 0 := (Real.rpow_pos_of_pos h1z lam).ne'
  field_simp [hpow_ne]

/-- **Proposition 4** (line 527): on `complexSphereProbMeasure m`, `bergmanMaxEntDensity m lam z`
globally maximizes Shannon differential entropy `shannonEntropy (complexSphereProbMeasure m)`
among all probability densities `p` having the same expected Busemann energy. -/
theorem bergmanMaxEnt_maximizes_entropy {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    {z : EuclideanSpace ℂ (Fin m)} (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1)
    {p : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 → ℝ}
    (hp : IsProbDensity (complexSphereProbMeasure m) p)
    (hp_log : Integrable (fun xi ↦ p xi * Real.log (p xi)) (complexSphereProbMeasure m))
    (hp_beta : Integrable (fun xi ↦ bergmanBusemann xi.1 z * p xi) (complexSphereProbMeasure m))
    (h_moment :
      ∫ xi, bergmanBusemann xi.1 z * p xi ∂(complexSphereProbMeasure m) =
        ∫ xi, bergmanBusemann xi.1 z * bergmanMaxEntDensity m lam z xi.1
          ∂(complexSphereProbMeasure m)) :
    shannonEntropy (complexSphereProbMeasure m) p ≤
      shannonEntropy (complexSphereProbMeasure m) (fun xi ↦ bergmanMaxEntDensity m lam z xi.1) := by
  have : NeZero m := ⟨by omega⟩
  have hz_norm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hZ_pos : 0 < ∫ y : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1,
      Real.exp (lam * bergmanBusemann y.1 z) ∂(complexSphereProbMeasure m) := by
    rw [integral_exp_bergmanBusemann hm lam hz_norm]
    exact bergmanNormConst_pos hm lam hz_norm
  have hgibbs_eq :
      gibbsExpDensity (complexSphereProbMeasure m)
          (fun y : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦ bergmanBusemann y.1 z) lam =
        fun xi ↦ bergmanMaxEntDensity m lam z xi.1 := by
    ext xi
    exact gibbsExpDensity_bergmanBusemann_eq hm hz_norm xi
  have hq_beta :
      Integrable
        (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦
          bergmanBusemann xi.1 z *
            gibbsExpDensity (complexSphereProbMeasure m)
              (fun y ↦ bergmanBusemann y.1 z) lam xi)
        (complexSphereProbMeasure m) := by
    have hcont : Continuous
        (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦
          bergmanBusemann xi.1 z *
            gibbsExpDensity (complexSphereProbMeasure m)
              (fun y ↦ bergmanBusemann y.1 z) lam xi) :=
      (continuous_bergmanBusemann hz).mul
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_bergmanBusemann hz))).div_const
          _)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← hgibbs_eq]
  refine shannonEntropy_le_gibbsExpDensity hZ_pos hp hp_log hp_beta hq_beta ?_
  simpa only [hgibbs_eq] using h_moment

/-- At the canonical inverse temperature `λ = m` (`1 ≤ m`, `‖z‖ < 1`), `bergmanMaxEntDensity`
specializes identically to `cauchyBergmanDensity`. -/
theorem bergmanMaxEntDensity_canonical_eq_cauchyBergman {m : ℕ} (hm : 1 ≤ m)
    {z : EuclideanSpace ℂ (Fin m)} (hz : ‖z‖ < 1) (xi : EuclideanSpace ℂ (Fin m)) :
    bergmanMaxEntDensity m (m : ℝ) z xi = cauchyBergmanDensity m z xi := by
  have habs : |‖z‖ ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg z]
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [bergmanMaxEntDensity, twoF1_bergman_canonical m hm (‖z‖ ^ 2) habs,
    Real.rpow_neg h1z.le, Real.rpow_natCast, Real.rpow_natCast, cauchyBergmanDensity_def,
    div_pow, inv_mul_eq_div, inv_div]

/-- Uniform limit at the center `z = 0` (Remark 6, line 584): `cauchyBergmanDensity m 0 xi = 1`. -/
@[simp]
theorem cauchyBergmanDensity_zero_left (m : ℕ) (xi : EuclideanSpace ℂ (Fin m)) :
    cauchyBergmanDensity m 0 xi = 1 := by
  simp [cauchyBergmanDensity_def]

/-- Nonnegativity of `cauchyBergmanDensity` for `‖z‖ ≤ 1`. -/
theorem cauchyBergmanDensity_nonneg (m : ℕ) {z : EuclideanSpace ℂ (Fin m)} (hz : ‖z‖ ≤ 1)
    (xi : EuclideanSpace ℂ (Fin m)) :
    0 ≤ cauchyBergmanDensity m z xi := by
  rw [cauchyBergmanDensity_def]
  have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  exact pow_nonneg (div_nonneg h1 (Complex.normSq_nonneg _)) m

/-- Strict positivity of `cauchyBergmanDensity` for `z ∈ Metric.ball 0 1` and
`xi ∈ Metric.sphere 0 1`. -/
theorem cauchyBergmanDensity_pos (m : ℕ) {z xi : EuclideanSpace ℂ (Fin m)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1)
    (hxi : xi ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1) :
    0 < cauchyBergmanDensity m z xi := by
  rw [cauchyBergmanDensity_def]
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [Metric.mem_sphere, dist_zero_right] at hxi
  exact pow_pos (div_pos (by nlinarith [norm_nonneg z])
    (Complex.normSq_pos.mpr (one_sub_inner_ne_zero hz hxi.le))) m

/-- Automorphism covariance of the Cauchy-Bergman family under Bergman Möbius maps (line 549):
`cauchyBergmanDensity m (m_a(z)) (m_a(ξ)) * ((1 - ‖a‖²) / Complex.normSq (1 - ⟪a, ξ⟫_ℂ)) ^ m =
  cauchyBergmanDensity m z ξ`. -/
theorem cauchyBergmanDensity_bergmanMobius (m : ℕ) {a z xi : EuclideanSpace ℂ (Fin m)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1)
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1)
    (hxi : xi ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1) :
    cauchyBergmanDensity m (bergmanMobius a z) (bergmanMobius a xi) *
        ((1 - ‖a‖ ^ 2) / Complex.normSq (1 - @inner ℂ _ _ a xi)) ^ m =
      cauchyBergmanDensity m z xi := by
  have haz_mem := bergmanMobius_mem_ball ha hz
  have haxi_mem := bergmanMobius_mem_sphere ha hxi
  rw [Metric.mem_ball, dist_zero_right] at ha hz haz_mem
  rw [Metric.mem_sphere, dist_zero_right] at hxi haxi_mem
  have ha_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have haxi_pos : 0 < Complex.normSq (1 - @inner ℂ _ _ a xi) :=
    Complex.normSq_pos.mpr (one_sub_inner_ne_zero ha hxi.le)
  have haz_pos : 0 < Complex.normSq (1 - @inner ℂ _ _ a z) :=
    Complex.normSq_pos.mpr (one_sub_inner_ne_zero ha hz.le)
  have hnum_pos :
      0 < Complex.normSq (1 - @inner ℂ _ _ (bergmanMobius a z) (bergmanMobius a xi)) :=
    Complex.normSq_pos.mpr (one_sub_inner_ne_zero haz_mem haxi_mem.le)
  simp only [cauchyBergmanDensity_def, ← mul_pow]
  congr 1
  rw [one_sub_norm_sq_bergmanMobius ha hz.le,
    normSq_one_sub_inner_bergmanMobius ha hz.le hxi.le]
  field_simp [ha_pos.ne', haxi_pos.ne', haz_pos.ne', hnum_pos.ne']

/-- Unitary invariance of the Cauchy-Bergman density (line 549). -/
theorem cauchyBergmanDensity_linearIsometryEquiv (m : ℕ)
    (U : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m))
    (z xi : EuclideanSpace ℂ (Fin m)) :
    cauchyBergmanDensity m (U z) (U xi) = cauchyBergmanDensity m z xi := by
  simp [cauchyBergmanDensity_def, U.inner_map_map, U.norm_map]

/-- **Proposition 5** algebraic identity (`\label{energy_level_Bergman}`, eq. (564)):
at `λ = m`, `- Real.log (1 - r²) - (-2 * Real.log (1 - r²) / (1 - r²) ^ m) / ₂F₁ m m m (r²) =
  Real.log (1 - r²)`. -/
theorem bergmanCanonicalEnergyLevel (m : ℕ) (hm : 1 ≤ m) (r : ℝ) (hr : r ^ 2 < 1) :
    -Real.log (1 - r ^ 2) -
        (-2 * Real.log (1 - r ^ 2) / (1 - r ^ 2) ^ m) / ₂F₁ (m : ℝ) m m (r ^ 2) =
      Real.log (1 - r ^ 2) := by
  have habs : |r ^ 2| < 1 := by rw [abs_of_nonneg (sq_nonneg r)]; exact hr
  have h1r : 0 < 1 - r ^ 2 := by linarith
  rw [twoF1_bergman_canonical m hm (r ^ 2) habs, Real.rpow_neg h1r.le, Real.rpow_natCast,
    div_inv_eq_mul, div_mul_cancel₀ _ (pow_pos h1r m).ne']
  ring

/-- Derivative of the log-partition function `λ ↦ Real.log (bergmanNormConst m λ (r²))` at
`λ = m` (eq. `\label{energy_level_Bergman}` via `hasDerivAt_twoF1_diag`). -/
theorem hasDerivAt_log_bergmanNormConst (m : ℕ) (hm : 1 ≤ m) (r : ℝ) (hr : r ^ 2 < 1) :
    HasDerivAt (fun lam : ℝ ↦ Real.log (bergmanNormConst m lam (r ^ 2)))
      (-Real.log (1 - r ^ 2)) (m : ℝ) := by
  have habs : |r ^ 2| < 1 := by rw [abs_of_nonneg (sq_nonneg r)]; exact hr
  have h1r : 0 < 1 - r ^ 2 := by linarith
  have hpow : HasDerivAt (fun lam : ℝ ↦ (1 - r ^ 2) ^ lam)
      (Real.log (1 - r ^ 2) * (1 - r ^ 2) ^ (m : ℝ)) (m : ℝ) := by
    simpa [mul_comm] using (hasDerivAt_id (m : ℝ)).const_rpow h1r
  have h2f1 := hasDerivAt_twoF1_diag m hm r hr
  have hprod : HasDerivAt (fun lam : ℝ ↦ bergmanNormConst m lam (r ^ 2))
      ((Real.log (1 - r ^ 2) * (1 - r ^ 2) ^ (m : ℝ)) * ₂F₁ (m : ℝ) m m (r ^ 2) +
        (1 - r ^ 2) ^ (m : ℝ) * (-2 * Real.log (1 - r ^ 2) / (1 - r ^ 2) ^ m)) (m : ℝ) :=
    hpow.mul h2f1
  have hval : bergmanNormConst m (m : ℝ) (r ^ 2) = 1 :=
    bergmanNormConst_canonical_eq_one hm (sq_nonneg r) hr
  have hderiv_val :
      (Real.log (1 - r ^ 2) * (1 - r ^ 2) ^ (m : ℝ)) * ₂F₁ (m : ℝ) m m (r ^ 2) +
        (1 - r ^ 2) ^ (m : ℝ) * (-2 * Real.log (1 - r ^ 2) / (1 - r ^ 2) ^ m) =
      -Real.log (1 - r ^ 2) := by
    rw [twoF1_bergman_canonical m hm (r ^ 2) habs, Real.rpow_neg h1r.le, Real.rpow_natCast,
      mul_assoc, mul_inv_cancel₀ (pow_pos h1r m).ne', mul_one,
      mul_div_cancel₀ _ (pow_pos h1r m).ne']
    ring
  convert hprod.log (by rw [hval]; exact one_ne_zero) using 1
  rw [hval, hderiv_val, div_one]

/-- **Corollary 2** (line 628): at the canonical inverse temperature `λ = m`, the unnormalized
free-energy potential `- (m : ℝ)⁻¹ * Real.log (₂F₁ m m m (‖z‖²))` equals `Real.log (1 - ‖z‖²)`. -/
theorem canonicalFreeEnergy_potential_eq_log (m : ℕ) (hm : 1 ≤ m)
    {z : EuclideanSpace ℂ (Fin m)} (hz : ‖z‖ < 1) :
    -(m : ℝ)⁻¹ * Real.log (₂F₁ (m : ℝ) m m (‖z‖ ^ 2)) = Real.log (1 - ‖z‖ ^ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have habs : |‖z‖ ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg z]
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [twoF1_bergman_canonical m hm (‖z‖ ^ 2) habs, Real.log_rpow h1z,
    neg_mul, neg_mul, mul_neg, neg_neg, inv_mul_cancel_left₀ hm_pos.ne']

/-- Equilibrium value of `busemannFreeEnergy` for `bergmanBusemann` and `cauchyBergmanDensity`
at the canonical inverse temperature `λ = m` (`Z(m, ‖z‖²) = 1`). -/
theorem busemannFreeEnergy_cauchyBergman_eq_zero {m : ℕ} (hm : 1 ≤ m)
    {z : EuclideanSpace ℂ (Fin m)} (hz : ‖z‖ < 1) :
    busemannFreeEnergy (complexSphereProbMeasure m)
        (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦ bergmanBusemann xi.1 z)
        (m : ℝ)
        (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦
          cauchyBergmanDensity m z xi.1) = 0 := by
  have : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hz_mem : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1 := by
    rwa [Metric.mem_ball, dist_zero_right]
  have hZ : ∫ y : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1,
      Real.exp ((m : ℝ) * bergmanBusemann y.1 z) ∂(complexSphereProbMeasure m) = 1 := by
    rw [integral_exp_bergmanBusemann hm (m : ℝ) hz,
      bergmanNormConst_canonical_eq_one hm (sq_nonneg _) (by nlinarith [norm_nonneg z])]
  have h_dens :
      (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦
        cauchyBergmanDensity m z xi.1) =
      gibbsExpDensity (complexSphereProbMeasure m)
        (fun y : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦ bergmanBusemann y.1 z)
        (m : ℝ) := by
    ext xi
    rw [gibbsExpDensity_bergmanBusemann_eq hm hz,
      bergmanMaxEntDensity_canonical_eq_cauchyBergman hm hz]
  have hbeta_int :
      Integrable
        (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦
          bergmanBusemann xi.1 z *
            gibbsExpDensity (complexSphereProbMeasure m)
              (fun y ↦ bergmanBusemann y.1 z) (m : ℝ) xi)
        (complexSphereProbMeasure m) := by
    have hcont : Continuous
        (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦
          bergmanBusemann xi.1 z *
            gibbsExpDensity (complexSphereProbMeasure m)
              (fun y ↦ bergmanBusemann y.1 z) (m : ℝ) xi) :=
      (continuous_bergmanBusemann hz_mem).mul
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_bergmanBusemann hz_mem))).div_const _)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [h_dens,
    busemannFreeEnergy_gibbsExpDensity hm_pos.ne' (by rw [hZ]; exact zero_lt_one) hbeta_int,
    hZ, Real.log_one, mul_zero]

/-- **Corollary 2** (line 622): equilibrium value of `busemannFreeEnergy` for the unnormalized
potential `ξ ↦ -Real.log (Complex.normSq (1 - ⟪z, ξ⟫_ℂ))` and `cauchyBergmanDensity` at
`λ = m` equals `Real.log (1 - ‖z‖²)`. -/
theorem busemannFreeEnergy_cauchyBergman_unnorm_eq_log {m : ℕ} (hm : 1 ≤ m)
    {z : EuclideanSpace ℂ (Fin m)} (hz : ‖z‖ < 1) :
    busemannFreeEnergy (complexSphereProbMeasure m)
        (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦
          -Real.log (Complex.normSq (1 - @inner ℂ _ _ z xi.1)))
        (m : ℝ)
        (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦
          cauchyBergmanDensity m z xi.1) =
      Real.log (1 - ‖z‖ ^ 2) := by
  have : NeZero m := ⟨by omega⟩
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  let p : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 → ℝ :=
    fun xi ↦ cauchyBergmanDensity m z xi.1
  let u : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 → ℝ :=
    fun xi ↦ -Real.log (Complex.normSq (1 - @inner ℂ _ _ z xi.1))
  have hp_cont : Continuous p := by
    have hden : Continuous
        (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦
          Complex.normSq (1 - @inner ℂ _ _ z xi.1)) :=
      Complex.continuous_normSq.comp
        (continuous_const.sub (Continuous.inner continuous_const continuous_subtype_val))
    exact ((continuous_const.div hden fun xi ↦ by
      have hxi : ‖xi.1‖ = 1 := by simp
      exact (Complex.normSq_pos.mpr (one_sub_inner_ne_zero hz hxi.le)).ne').pow m)
  have hu_cont : Continuous u := by
    have hden : Continuous
        (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦
          Complex.normSq (1 - @inner ℂ _ _ z xi.1)) :=
      Complex.continuous_normSq.comp
        (continuous_const.sub (Continuous.inner continuous_const continuous_subtype_val))
    exact (hden.log fun xi ↦ by
      have hxi : ‖xi.1‖ = 1 := by simp
      exact (Complex.normSq_pos.mpr (one_sub_inner_ne_zero hz hxi.le)).ne').neg
  have hp_int : Integrable p (complexSphereProbMeasure m) :=
    hp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hup_int : Integrable (fun xi ↦ u xi * p xi) (complexSphereProbMeasure m) :=
    (hu_cont.mul hp_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_pt :
      (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦
        bergmanBusemann xi.1 z * p xi) =
      fun xi ↦ Real.log (1 - ‖z‖ ^ 2) * p xi + u xi * p xi := by
    ext xi
    have hxi : ‖xi.1‖ = 1 := by simp
    have hd : 0 < Complex.normSq (1 - @inner ℂ _ _ z xi.1) :=
      Complex.normSq_pos.mpr (one_sub_inner_ne_zero hz hxi.le)
    simp only [bergmanBusemann_def, u, Real.log_div h1z.ne' hd.ne']
    ring
  have h_int_eq :
      (∫ xi, bergmanBusemann xi.1 z * p xi ∂(complexSphereProbMeasure m)) =
        Real.log (1 - ‖z‖ ^ 2) + ∫ xi, u xi * p xi ∂(complexSphereProbMeasure m) := by
    rw [h_pt, integral_add (hp_int.const_mul _) hup_int, integral_const_mul,
      integral_cauchyBergmanDensity hm hz, mul_one]
  have h0 := busemannFreeEnergy_cauchyBergman_eq_zero hm hz
  rw [busemannFreeEnergy_def, h_int_eq] at h0
  rw [busemannFreeEnergy_def]
  change -∫ xi, u xi * p xi ∂(complexSphereProbMeasure m) -
      (m : ℝ)⁻¹ * shannonEntropy (complexSphereProbMeasure m) p = Real.log (1 - ‖z‖ ^ 2)
  linarith

end MaxEntBergman

/-! ### Berezin kernel, Bhattacharyya overlap, and normalized Bergman kernel -/

section BerezinKernel

/-- The real-valued Berezin (Poisson-Bergman) reproducing kernel on `𝔹_ℂ^m`
(equation `\label{Poisson_Szego}`, eq. (639)):
`B(z, ζ) = ((1 - ‖z‖²) * (1 - ‖ζ‖²) / Complex.normSq (1 - ⟪z, ζ⟫_ℂ)) ^ m`. -/
noncomputable def berezinKernel (m : ℕ) (z zeta : EuclideanSpace ℂ (Fin m)) : ℝ :=
  ((1 - ‖z‖ ^ 2) * (1 - ‖zeta‖ ^ 2) / Complex.normSq (1 - @inner ℂ _ _ z zeta)) ^ m

/-- Unfolding lemma for `berezinKernel`. -/
theorem berezinKernel_def (m : ℕ) (z zeta : EuclideanSpace ℂ (Fin m)) :
    berezinKernel m z zeta =
      ((1 - ‖z‖ ^ 2) * (1 - ‖zeta‖ ^ 2) / Complex.normSq (1 - @inner ℂ _ _ z zeta)) ^ m :=
  rfl

/-- Symmetry of the Berezin kernel: `berezinKernel m z zeta = berezinKernel m zeta z`. -/
theorem berezinKernel_symm (m : ℕ) (z zeta : EuclideanSpace ℂ (Fin m)) :
    berezinKernel m z zeta = berezinKernel m zeta z := by
  have hconj : Complex.normSq (1 - @inner ℂ _ _ z zeta) =
      Complex.normSq (1 - @inner ℂ _ _ zeta z) := by
    have hc : starRingEnd ℂ (1 - @inner ℂ _ _ z zeta) = 1 - @inner ℂ _ _ zeta z := by
      simp [inner_conj_symm]
    rw [← hc, Complex.normSq_conj]
  simp only [berezinKernel, mul_comm (1 - ‖z‖ ^ 2), hconj]

/-- Diagonal evaluation of the Berezin kernel: `berezinKernel m z z = 1` for `‖z‖ < 1`. -/
theorem berezinKernel_self (m : ℕ) {z : EuclideanSpace ℂ (Fin m)} (hz : ‖z‖ < 1) :
    berezinKernel m z z = 1 := by
  have h1z : 1 - ‖z‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg z]
  have hdenom : Complex.normSq (1 - @inner ℂ _ _ z z) = (1 - ‖z‖ ^ 2) ^ 2 := by
    have hzz : (1 - @inner ℂ _ _ z z : ℂ) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    rw [hzz, Complex.normSq_ofReal]
    ring
  simp only [berezinKernel, hdenom, ← sq, div_self (pow_ne_zero 2 h1z), one_pow]

/-- Strict positivity of the Berezin kernel on `Metric.ball 0 1`. -/
theorem berezinKernel_pos (m : ℕ) {z zeta : EuclideanSpace ℂ (Fin m)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1)
    (hzeta : zeta ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1) :
    0 < berezinKernel m z zeta := by
  rw [Metric.mem_ball, dist_zero_right] at hz hzeta
  exact pow_pos (div_pos
    (mul_pos (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg zeta]))
    (Complex.normSq_pos.mpr (one_sub_inner_ne_zero hz hzeta.le))) m

/-- Upper bound `berezinKernel m z zeta ≤ 1` on `Metric.ball 0 1`. -/
theorem berezinKernel_le_one (m : ℕ) {z zeta : EuclideanSpace ℂ (Fin m)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1)
    (hzeta : zeta ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1) :
    berezinKernel m z zeta ≤ 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hz hzeta
  have hcs : ‖@inner ℂ _ _ z zeta‖ ≤ ‖z‖ * ‖zeta‖ := norm_inner_le_norm z zeta
  have h1 : 1 - ‖z‖ * ‖zeta‖ ≤ ‖1 - @inner ℂ _ _ z zeta‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (@inner ℂ _ _ z zeta)
    rw [norm_one] at htri
    linarith
  have h1_nonneg : 0 ≤ 1 - ‖z‖ * ‖zeta‖ := by nlinarith [norm_nonneg z, norm_nonneg zeta]
  have hsq : (1 - ‖z‖ ^ 2) * (1 - ‖zeta‖ ^ 2) ≤ Complex.normSq (1 - @inner ℂ _ _ z zeta) := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖z‖ - ‖zeta‖), norm_nonneg (1 - @inner ℂ _ _ z zeta)]
  have hdenom_pos : 0 < Complex.normSq (1 - @inner ℂ _ _ z zeta) :=
    Complex.normSq_pos.mpr (one_sub_inner_ne_zero hz hzeta.le)
  have hnum_nonneg : 0 ≤ (1 - ‖z‖ ^ 2) * (1 - ‖zeta‖ ^ 2) :=
    mul_nonneg (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg zeta])
  exact pow_le_one₀ (div_nonneg hnum_nonneg hdenom_pos.le) ((div_le_one hdenom_pos).mpr hsq)

/-- Möbius automorphism invariance of the Berezin kernel on `Metric.ball 0 1`:
`berezinKernel m (m_a(z)) (m_a(ζ)) = berezinKernel m z ζ`. -/
theorem berezinKernel_bergmanMobius (m : ℕ) {a z zeta : EuclideanSpace ℂ (Fin m)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1)
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1)
    (hzeta : zeta ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1) :
    berezinKernel m (bergmanMobius a z) (bergmanMobius a zeta) = berezinKernel m z zeta := by
  have haz : bergmanMobius a z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1 :=
    bergmanMobius_mem_ball ha hz
  have hazeta : bergmanMobius a zeta ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1 :=
    bergmanMobius_mem_ball ha hzeta
  rw [Metric.mem_ball, dist_zero_right] at ha hz hzeta haz hazeta
  have ha_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have haz_pos : 0 < Complex.normSq (1 - @inner ℂ _ _ a z) :=
    Complex.normSq_pos.mpr (one_sub_inner_ne_zero ha hz.le)
  have hazeta_pos : 0 < Complex.normSq (1 - @inner ℂ _ _ a zeta) :=
    Complex.normSq_pos.mpr (one_sub_inner_ne_zero ha hzeta.le)
  have hnum_pos :
      0 < Complex.normSq (1 - @inner ℂ _ _ (bergmanMobius a z) (bergmanMobius a zeta)) :=
    Complex.normSq_pos.mpr (one_sub_inner_ne_zero haz hazeta.le)
  simp only [berezinKernel]
  congr 1
  rw [one_sub_norm_sq_bergmanMobius ha hz.le, one_sub_norm_sq_bergmanMobius ha hzeta.le,
    normSq_one_sub_inner_bergmanMobius ha hz.le hzeta.le]
  field_simp [ha_pos.ne', haz_pos.ne', hazeta_pos.ne', hnum_pos.ne']

/-- Unitary invariance of the Berezin kernel. -/
theorem berezinKernel_linearIsometryEquiv (m : ℕ)
    (U : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m))
    (z zeta : EuclideanSpace ℂ (Fin m)) :
    berezinKernel m (U z) (U zeta) = berezinKernel m z zeta := by
  simp [berezinKernel, U.inner_map_map, U.norm_map]

/-- Bhattacharyya overlap coefficient between two Cauchy-Bergman distributions
(equation `\label{Bhatt_coef}`, eq. (647)):
`BhattC(z₁, z₂) = ∫ ξ, √(p(ξ | z₁) p(ξ | z₂)) dσ(ξ)`. -/
noncomputable def bhattacharyyaCoeffCB (m : ℕ)
    (z₁ z₂ : EuclideanSpace ℂ (Fin m)) : ℝ :=
  ∫ xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1,
    Real.sqrt (cauchyBergmanDensity m z₁ xi.1 * cauchyBergmanDensity m z₂ xi.1)
      ∂(complexSphereProbMeasure m)

/-- Symmetry of the Cauchy-Bergman Bhattacharyya coefficient. -/
theorem bhattacharyyaCoeffCB_symm (m : ℕ)
    (z₁ z₂ : EuclideanSpace ℂ (Fin m)) :
    bhattacharyyaCoeffCB m z₁ z₂ = bhattacharyyaCoeffCB m z₂ z₁ := by
  simp only [bhattacharyyaCoeffCB, mul_comm (cauchyBergmanDensity m z₁ _)]

/-- Nonnegativity of `bhattacharyyaCoeffCB`. -/
theorem bhattacharyyaCoeffCB_nonneg (m : ℕ)
    (z₁ z₂ : EuclideanSpace ℂ (Fin m)) :
    0 ≤ bhattacharyyaCoeffCB m z₁ z₂ :=
  integral_nonneg fun _ ↦ Real.sqrt_nonneg _

/-- Upper bound `bhattacharyyaCoeffCB m z₁ z₂ ≤ 1` for `1 ≤ m` and `‖z₁‖, ‖z₂‖ < 1`. -/
theorem bhattacharyyaCoeffCB_le_one {m : ℕ} (hm : 1 ≤ m)
    {z₁ z₂ : EuclideanSpace ℂ (Fin m)} (hz₁ : ‖z₁‖ < 1) (hz₂ : ‖z₂‖ < 1) :
    bhattacharyyaCoeffCB m z₁ z₂ ≤ 1 := by
  have : NeZero m := ⟨by omega⟩
  let p₁ : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 → ℝ :=
    fun xi ↦ cauchyBergmanDensity m z₁ xi.1
  let p₂ : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 → ℝ :=
    fun xi ↦ cauchyBergmanDensity m z₂ xi.1
  have hp₁_cont : Continuous p₁ := by
    have hden : Continuous
        (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦
          Complex.normSq (1 - @inner ℂ _ _ z₁ xi.1)) :=
      Complex.continuous_normSq.comp
        (continuous_const.sub (Continuous.inner continuous_const continuous_subtype_val))
    exact ((continuous_const.div hden fun xi ↦ by
      have hxi : ‖xi.1‖ = 1 := by simp
      exact (Complex.normSq_pos.mpr (one_sub_inner_ne_zero hz₁ hxi.le)).ne').pow m)
  have hp₂_cont : Continuous p₂ := by
    have hden : Continuous
        (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦
          Complex.normSq (1 - @inner ℂ _ _ z₂ xi.1)) :=
      Complex.continuous_normSq.comp
        (continuous_const.sub (Continuous.inner continuous_const continuous_subtype_val))
    exact ((continuous_const.div hden fun xi ↦ by
      have hxi : ‖xi.1‖ = 1 := by simp
      exact (Complex.normSq_pos.mpr (one_sub_inner_ne_zero hz₂ hxi.le)).ne').pow m)
  have hp₁_int : Integrable p₁ (complexSphereProbMeasure m) :=
    hp₁_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp₂_int : Integrable p₂ (complexSphereProbMeasure m) :=
    hp₂_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsqrt_int :
      Integrable (fun xi ↦ Real.sqrt (p₁ xi * p₂ xi)) (complexSphereProbMeasure m) :=
    ((hp₁_cont.mul hp₂_cont).sqrt).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h_amgm : ∀ xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1,
      Real.sqrt (p₁ xi * p₂ xi) ≤ (p₁ xi + p₂ xi) / 2 := by
    intro xi
    have h1 := cauchyBergmanDensity_nonneg m hz₁.le xi.1
    have h2 := cauchyBergmanDensity_nonneg m hz₂.le xi.1
    have hsq : 0 ≤ (Real.sqrt (p₁ xi) - Real.sqrt (p₂ xi)) ^ 2 := sq_nonneg _
    rw [Real.sqrt_mul h1]
    nlinarith [Real.sq_sqrt h1, Real.sq_sqrt h2]
  calc
    bhattacharyyaCoeffCB m z₁ z₂
      = ∫ xi, Real.sqrt (p₁ xi * p₂ xi) ∂(complexSphereProbMeasure m) := rfl
    _ ≤ ∫ xi, (p₁ xi + p₂ xi) / 2 ∂(complexSphereProbMeasure m) :=
        integral_mono hsqrt_int ((hp₁_int.add hp₂_int).div_const 2) h_amgm
    _ = ((∫ xi, p₁ xi ∂(complexSphereProbMeasure m)) +
          ∫ xi, p₂ xi ∂(complexSphereProbMeasure m)) / 2 := by
        rw [integral_div, integral_add hp₁_int hp₂_int]
    _ = 1 := by
        rw [integral_cauchyBergmanDensity hm hz₁, integral_cauchyBergmanDensity hm hz₂]
        norm_num

/-- Diagonal evaluation of the Bhattacharyya coefficient: `bhattacharyyaCoeffCB m z z = 1`
(and equals `berezinKernel m z z`) for `1 ≤ m` and `‖z‖ < 1`. -/
theorem bhattacharyyaCoeffCB_self_eq_one {m : ℕ} (hm : 1 ≤ m)
    {z : EuclideanSpace ℂ (Fin m)} (hz : ‖z‖ < 1) :
    bhattacharyyaCoeffCB m z z = 1 := by
  have h_pt :
      (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦
        Real.sqrt (cauchyBergmanDensity m z xi.1 * cauchyBergmanDensity m z xi.1)) =
      fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦
        cauchyBergmanDensity m z xi.1 := by
    ext xi
    exact Real.sqrt_mul_self (cauchyBergmanDensity_nonneg m hz.le xi.1)
  rw [bhattacharyyaCoeffCB, h_pt, integral_cauchyBergmanDensity hm hz]

/-- Radial evaluation of `bhattacharyyaCoeffCB` at `z₁ = 0` (`1 ≤ m`, `‖z₂‖ < 1`):
`BhattC(0, z₂) = (1 - ‖z₂‖²) ^ (m / 2) * ₂F₁ (m / 2) (m / 2) m (‖z₂‖²)`. -/
theorem bhattacharyyaCoeffCB_zero_left {m : ℕ} (hm : 1 ≤ m)
    {z₂ : EuclideanSpace ℂ (Fin m)} (hz₂ : ‖z₂‖ < 1) :
    bhattacharyyaCoeffCB m 0 z₂ =
      (1 - ‖z₂‖ ^ 2) ^ ((m : ℝ) / 2) * ₂F₁ ((m : ℝ) / 2) ((m : ℝ) / 2) (m : ℝ) (‖z₂‖ ^ 2) := by
  have h1z₂ : 0 ≤ 1 - ‖z₂‖ ^ 2 := by nlinarith [norm_nonneg z₂]
  have h_pt :
      (fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦
        Real.sqrt (cauchyBergmanDensity m 0 xi.1 * cauchyBergmanDensity m z₂ xi.1)) =
      fun xi : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦
        Real.exp (((m : ℝ) / 2) * bergmanBusemann xi.1 z₂) := by
    ext xi
    have hxi : ‖xi.1‖ = 1 := by simp
    have hq : 0 ≤ (1 - ‖z₂‖ ^ 2) / Complex.normSq (1 - @inner ℂ _ _ z₂ xi.1) :=
      div_nonneg h1z₂ (Complex.normSq_nonneg _)
    rw [cauchyBergmanDensity_zero_left, one_mul, cauchyBergmanDensity_def, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast _ m, ← Real.rpow_mul hq, exp_mul_bergmanBusemann ((m : ℝ) / 2) hz₂ hxi]
    congr 1
    ring
  rw [bhattacharyyaCoeffCB, h_pt, integral_exp_bergmanBusemann hm ((m : ℝ) / 2) hz₂,
    bergmanNormConst_def]

/-- Complex Szegő reproducing overlap kernel on `𝔹_ℂ^m` (Section 3.2, eq. `\label{Poisson_Szego}`):
`S(z₁, z₂) = ((1 - ‖z₁‖²)(1 - ‖z₂‖²)) ^ (m / 2) / (1 - ⟪z₁, z₂⟫_ℂ) ^ m`. -/
noncomputable def szegoOverlap (m : ℕ) (z₁ z₂ : EuclideanSpace ℂ (Fin m)) : ℂ :=
  (((1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2)) ^ ((m : ℝ) / 2) : ℝ) / (1 - @inner ℂ _ _ z₁ z₂) ^ m

/-- Squared modulus of the complex Szegő overlap equals the real Berezin kernel:
`Complex.normSq (szegoOverlap m z₁ z₂) = berezinKernel m z₁ z₂` for `‖z₁‖ ≤ 1` and `‖z₂‖ ≤ 1`. -/
theorem normSq_szegoOverlap_eq_berezinKernel (m : ℕ) {z₁ z₂ : EuclideanSpace ℂ (Fin m)}
    (hz₁ : ‖z₁‖ ≤ 1) (hz₂ : ‖z₂‖ ≤ 1) :
    Complex.normSq (szegoOverlap m z₁ z₂) = berezinKernel m z₁ z₂ := by
  have ha : 0 ≤ (1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2) :=
    mul_nonneg (by nlinarith [norm_nonneg z₁]) (by nlinarith [norm_nonneg z₂])
  rw [szegoOverlap, Complex.normSq_div, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
    norm_pow, ← pow_mul, mul_comm m 2, pow_mul, ← Complex.normSq_eq_norm_sq, ← sq,
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul ha, Nat.cast_ofNat,
    div_mul_cancel₀ (m : ℝ) two_ne_zero, Real.rpow_natCast, berezinKernel, div_pow]

/-- Complex-valued normalized Bergman kernel (Remark 7, equation `\label{normal_Bergman_kernel}`,
eq. (670)): `K_{nB}(z, ζ) = K(z, ζ) / (√K(z, z) * √K(ζ, ζ))`. -/
noncomputable def normalizedBergmanKernel (m : ℕ) (z zeta : EuclideanSpace ℂ (Fin m)) : ℂ :=
  bergmanKernel m z zeta /
    (((Real.sqrt (((m + 1 : ℝ) * (1 - ‖z‖ ^ 2) ^ (m + 1))⁻¹) : ℝ) : ℂ) *
      ((Real.sqrt (((m + 1 : ℝ) * (1 - ‖zeta‖ ^ 2) ^ (m + 1))⁻¹) : ℝ) : ℂ))

/-- Closed-form power expression for `normalizedBergmanKernel` on `Metric.ball 0 1`:
`K_{nB}(z, ζ) = (√((1 - ‖z‖²) * (1 - ‖ζ‖²)) / (1 - ⟪ζ, z⟫_ℂ)) ^ (m + 1)`. -/
theorem normalizedBergmanKernel_eq_pow (m : ℕ) {z zeta : EuclideanSpace ℂ (Fin m)}
    (hz : ‖z‖ < 1) (hzeta : ‖zeta‖ < 1) :
    normalizedBergmanKernel m z zeta =
      (((Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖zeta‖ ^ 2)) : ℝ) : ℂ) /
        (1 - @inner ℂ _ _ zeta z)) ^ (m + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1zeta : 0 < 1 - ‖zeta‖ ^ 2 := by nlinarith [norm_nonneg zeta]
  have hz_den : 0 < (m + 1 : ℝ) * (1 - ‖z‖ ^ 2) ^ (m + 1) := by positivity
  have h_real :
      Real.sqrt (((m + 1 : ℝ) * (1 - ‖z‖ ^ 2) ^ (m + 1))⁻¹) *
        Real.sqrt (((m + 1 : ℝ) * (1 - ‖zeta‖ ^ 2) ^ (m + 1))⁻¹) =
      ((m + 1 : ℝ) * Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖zeta‖ ^ 2)) ^ (m + 1))⁻¹ := by
    rw [← Real.sqrt_mul (inv_nonneg.mpr hz_den.le), ← mul_inv, Real.sqrt_inv]
    congr 1
    have hprod :
        ((m + 1 : ℝ) * (1 - ‖z‖ ^ 2) ^ (m + 1)) *
            ((m + 1 : ℝ) * (1 - ‖zeta‖ ^ 2) ^ (m + 1)) =
          ((m + 1 : ℝ) * Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖zeta‖ ^ 2)) ^ (m + 1)) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm (m + 1) 2, pow_mul,
        Real.sq_sqrt (mul_nonneg h1z.le h1zeta.le), mul_pow]
      ring
    rw [hprod, Real.sqrt_sq (by positivity)]
  have h_cast :
      (((Real.sqrt (((m + 1 : ℝ) * (1 - ‖z‖ ^ 2) ^ (m + 1))⁻¹) : ℝ) : ℂ) *
        ((Real.sqrt (((m + 1 : ℝ) * (1 - ‖zeta‖ ^ 2) ^ (m + 1))⁻¹) : ℝ) : ℂ)) =
      (((m + 1 : ℝ) * Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖zeta‖ ^ 2)) ^ (m + 1) : ℝ) : ℂ)⁻¹ := by
    rw [← ofReal_mul, h_real, ofReal_inv]
  have hm_ne : ((m + 1 : ℂ)) ≠ 0 := by exact_mod_cast hm_pos.ne'
  rw [normalizedBergmanKernel, h_cast, bergmanKernel_def, div_inv_eq_mul, inv_mul_eq_div, div_pow]
  push_cast
  field_simp [hm_ne]

/-- Squared modulus of the normalized Bergman kernel (Remark 7, line 683):
`‖K_{nB}(z, ζ)‖² = ((1 - ‖z‖²)(1 - ‖ζ‖²) / Complex.normSq (1 - ⟪z, ζ⟫_ℂ)) ^ (m + 1)`. -/
theorem norm_sq_normalizedBergmanKernel (m : ℕ) {z zeta : EuclideanSpace ℂ (Fin m)}
    (hz : ‖z‖ < 1) (hzeta : ‖zeta‖ < 1) :
    ‖normalizedBergmanKernel m z zeta‖ ^ 2 =
      ((1 - ‖z‖ ^ 2) * (1 - ‖zeta‖ ^ 2) / Complex.normSq (1 - @inner ℂ _ _ z zeta)) ^ (m + 1) := by
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1zeta : 0 < 1 - ‖zeta‖ ^ 2 := by nlinarith [norm_nonneg zeta]
  have hconj : Complex.normSq (1 - @inner ℂ _ _ zeta z) =
      Complex.normSq (1 - @inner ℂ _ _ z zeta) := by
    have hc : starRingEnd ℂ (1 - @inner ℂ _ _ zeta z) = 1 - @inner ℂ _ _ z zeta := by
      simp [inner_conj_symm]
    rw [← hc, Complex.normSq_conj]
  rw [normalizedBergmanKernel_eq_pow m hz hzeta, norm_pow, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, div_pow,
    ← pow_mul (Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖zeta‖ ^ 2))), mul_comm (m + 1) 2, pow_mul,
    Real.sq_sqrt (mul_nonneg h1z.le h1zeta.le),
    ← pow_mul ‖1 - @inner ℂ _ _ zeta z‖, mul_comm (m + 1) 2, pow_mul,
    ← Complex.normSq_eq_norm_sq, hconj, ← div_pow]

/-- Coherent-state basis coefficient `φ^{(α)}(z)` for multi-index `α : Fin m → ℕ`
(Remark 7, eq. (679)):
`φ^{(α)}(z) = (1 - ‖z‖²) ^ ((m + 1) / 2) * √((|α| + m)! / (α! * m!)) * ∏ i, z_i ^ α_i`. -/
noncomputable def coherentStateCoeff (m : ℕ) (alpha : Fin m → ℕ)
    (z : EuclideanSpace ℂ (Fin m)) : ℂ :=
  (((1 - ‖z‖ ^ 2) ^ (((m + 1 : ℝ)) / 2) *
    Real.sqrt (((∑ i, alpha i) + m).factorial /
      ((∏ i, (alpha i).factorial) * m.factorial)) : ℝ) : ℂ) *
    ∏ i, z i ^ alpha i

/-- Vacuum coherent-state evaluation at `z = 0` for `α = 0`: `φ^{(0)}(0) = 1`. -/
@[simp]
theorem coherentStateCoeff_zero_zero (m : ℕ) :
    coherentStateCoeff m 0 (0 : EuclideanSpace ℂ (Fin m)) = 1 := by
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  simp [coherentStateCoeff, div_self hm_ne]

/-- Excited coherent-state coefficients vanish at the origin `z = 0` whenever `α ≠ 0`. -/
theorem coherentStateCoeff_zero_of_ne_zero {m : ℕ} {alpha : Fin m → ℕ} (halpha : alpha ≠ 0) :
    coherentStateCoeff m alpha (0 : EuclideanSpace ℂ (Fin m)) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp halpha
  simp only [Pi.zero_apply] at hi
  have hprod : (∏ j : Fin m, (0 : EuclideanSpace ℂ (Fin m)) j ^ alpha j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  rw [coherentStateCoeff, hprod, mul_zero]

end BerezinKernel

end Papers.arxiv_2609_20410
