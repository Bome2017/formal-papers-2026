module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianxi Ji, "Bridging Differential Privacy
   and Random Triangles", arXiv:2608.01412 (v1), https://arxiv.org/abs/2608.01412. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01412.Basic

import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.ChiSquared.Basic

/-!
# Chebyshev Concentration for Orthogonal Gaussian Noise Coordinates

This module establishes non-asymptotic dimension-uniform Chebyshev tail bounds for the parallel
noise projection $n_\parallel \sim \mathcal{N}(0, \sigma^2)$ and squared orthogonal noise norm
$\|\mathbf{n}_\perp\|_2^2 \sim \sigma^2 \chi^2_{M-1}$ under isotropic Gaussian noise
$\mathbf{n} \sim \mathcal{N}(\mathbf{0}, \sigma^2 \mathbf{I}_M)$ for $M \ge 2$.

## Main declarations

- `prob_abs_noiseParallel_gt_le`: Chebyshev tail inequality for $|n_\parallel|$.
- `prob_abs_noiseOrthNormSq_sub_le`: Chebyshev tail inequality for
  $|\|\mathbf{n}_\perp\|_2^2 - \sigma^2 (M - 1)|$.
- `exists_highProb_noise_bounds`: dimension-uniform high-probability simultaneous bounds
  $|n_\parallel| \le B$ and $|\|\mathbf{n}_\perp\|_2^2 - \sigma^2 (M - 1)| \le C\sqrt{M}$ for all
  $M \ge 2$ and $\bm{v} \ne \mathbf{0}$.

## Source correspondence

Supports the high-dimensional asymptotic proofs in `arXiv:2608.01412v1`
(`arXiv:2608.01412`):

- Appendix `\label{app:proof-phase_transition}` & Proposition `\label{prop:phase_transition}`
  (`sections/3_tasks_t1.tex`, `sections/appendix.tex`).
- Appendix `\label{app:hemisphere-force}` & Proposition `\label{prop:hemisphere-force}`
  (`sections/insights.tex`, `sections/appendix.tex`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2608_01412

section NoiseConcentration

private lemma ofReal_one_sub_le_of_compl_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : Set Ω} {η : ℝ} (hη : 0 < η)
    (hGc : μ Gᶜ ≤ ENNReal.ofReal η) :
    ENNReal.ofReal (1 - η) ≤ μ G := by
  have h1 : (1 : ℝ≥0∞) ≤ μ G + μ Gᶜ := by
    calc
      (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ = μ (G ∪ Gᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ G + μ Gᶜ := measure_union_le G Gᶜ
  have hadd : ENNReal.ofReal (1 - η) + ENNReal.ofReal η ≤ μ G + ENNReal.ofReal η := by
    by_cases hη1 : 1 ≤ η
    · rw [ENNReal.ofReal_of_nonpos (by linarith), zero_add]
      exact le_add_self
    · push Not at hη1
      rw [← ENNReal.ofReal_add (by linarith) hη.le, sub_add_cancel, ENNReal.ofReal_one]
      exact h1.trans (add_le_add_right hGc (μ G))
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hadd

/-- Chebyshev tail bound for the parallel noise projection
$n_\parallel \sim \mathcal{N}(0, \sigma^2)$: for $M \ge 2$, $\bm{v} \ne \mathbf{0}$, $\sigma > 0$,
and $B > 0$, $\mathbb{P}(|n_\parallel| \ge B) \le \sigma^2 / B^2$. -/
theorem prob_abs_noiseParallel_gt_le {M : ℕ} (hM : 2 ≤ M)
    {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0) {σ B : ℝ} (hσ : 0 < σ) (hB : 0 < B) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin M)) ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))
      {n | B ≤ |noiseParallel v n|} ≤ ENNReal.ofReal (σ ^ 2 / B ^ 2) := by
  let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin M))
    ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))
  let μpar := gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  have hlaw : HasLaw (noiseParallel v) μpar P := (hasLaw_noiseParallel_and_orthNormSq hM hv hσ).1
  have hset : MeasurableSet {x : ℝ | B ≤ |x|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have hmap : P {n | B ≤ |noiseParallel v n|} = μpar {x : ℝ | B ≤ |x|} := by
    rw [← hlaw.map_eq, Measure.map_apply (measurable_noiseParallel v) hset]
    rfl
  rw [hmap]
  have hcheb := meas_ge_le_variance_div_sq (μ := μpar) (memLp_id_gaussianReal 2) hB
  dsimp only [μpar, id_eq] at hcheb
  rw [integral_id_gaussianReal, variance_id_gaussianReal] at hcheb
  simpa using hcheb

/-- Chebyshev tail bound for the squared orthogonal noise norm
$\|\mathbf{n}_\perp\|_2^2 \sim \sigma^2 \chi^2_{M-1}$: for $M \ge 2$, $\bm{v} \ne \mathbf{0}$,
$\sigma > 0$, and $t > 0$,
$\mathbb{P}\bigl(|\|\mathbf{n}_\perp\|_2^2 - \sigma^2(M - 1)| \ge t\bigr) \le
2\sigma^4(M - 1) / t^2$. -/
theorem prob_abs_noiseOrthNormSq_sub_le {M : ℕ} (hM : 2 ≤ M)
    {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin M)) ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))
      {n | t ≤ |noiseOrthNormSq v n - σ ^ 2 * ((M : ℝ) - 1)|} ≤
      ENNReal.ofReal (2 * σ ^ 4 * ((M : ℝ) - 1) / t ^ 2) := by
  let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin M))
    ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))
  let k : ℝ := (M : ℝ) - 1
  have hk : 0 < k := by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
    dsimp only [k]
    linarith
  let χ := TauCeti.Probability.chiSquaredMeasure k
  have : IsProbabilityMeasure χ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk.le
  have hlaw : HasLaw (noiseOrthNormSq v) (χ.map fun u ↦ σ ^ 2 * u) P :=
    (hasLaw_noiseParallel_and_orthNormSq hM hv hσ).2.1
  have hset₁ : MeasurableSet {y : ℝ | t ≤ |y - σ ^ 2 * k|} :=
    (isClosed_le continuous_const
      (continuous_abs.comp (continuous_id.sub continuous_const))).measurableSet
  have hmap : P {n | t ≤ |noiseOrthNormSq v n - σ ^ 2 * k|} =
      χ {u : ℝ | t / σ ^ 2 ≤ |u - k|} := by
    have hp : P {n | t ≤ |noiseOrthNormSq v n - σ ^ 2 * k|} =
        (P.map (noiseOrthNormSq v)) {y : ℝ | t ≤ |y - σ ^ 2 * k|} :=
      (Measure.map_apply (measurable_noiseOrthNormSq v) hset₁).symm
    rw [hp, hlaw.map_eq, Measure.map_apply (by fun_prop : Measurable fun u : ℝ ↦ σ ^ 2 * u) hset₁]
    congr 1
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
    have habs : |σ ^ 2 * u - σ ^ 2 * k| = σ ^ 2 * |u - k| := by
      rw [← mul_sub, abs_mul, abs_of_pos hσ2]
    rw [habs, div_le_iff₀' hσ2]
  rw [hmap]
  have hmem : MemLp id 2 χ := by
    dsimp only [χ]
    rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hk]
    exact TauCeti.Probability.memLp_id_gammaMeasure (by positivity) (by positivity)
  have hcheb := meas_ge_le_variance_div_sq (μ := χ) hmem (div_pos ht (sq_pos_of_pos hσ))
  dsimp only [χ, id_eq] at hcheb
  rw [TauCeti.Probability.integral_id_chiSquaredMeasure hk.le,
    TauCeti.Probability.variance_id_chiSquaredMeasure hk.le] at hcheb
  have heq : 2 * k / (t / σ ^ 2) ^ 2 = 2 * σ ^ 4 * k / t ^ 2 := by
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have ht_ne : t ≠ 0 := ht.ne'
    field_simp [hσ_ne, ht_ne]
  rwa [heq] at hcheb

/-- Dimension-uniform simultaneous high-probability bounds for $n_\parallel$ and
$\|\mathbf{n}_\perp\|_2^2$: for every $\sigma > 0$ and $\eta > 0$, there exist $B > 0$ and $C > 0$
independent of $M \ge 2$ and $\bm{v} \ne \mathbf{0}$ such that with probability at least $1 - \eta$,
both $|n_\parallel| \le B$ and $|\|\mathbf{n}_\perp\|_2^2 - \sigma^2(M - 1)| \le C\sqrt{M}$. -/
theorem exists_highProb_noise_bounds {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
      ∀ {M : ℕ}, 2 ≤ M → ∀ {v : EuclideanSpace ℝ (Fin M)}, v ≠ 0 →
        ENNReal.ofReal (1 - η) ≤
          multivariateGaussian (0 : EuclideanSpace ℝ (Fin M))
            ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))
            {n | |noiseParallel v n| ≤ B ∧
              |noiseOrthNormSq v n - σ ^ 2 * ((M : ℝ) - 1)| ≤ C * Real.sqrt M} := by
  refine ⟨Real.sqrt (2 * σ ^ 2 / η), Real.sqrt (4 * σ ^ 4 / η), by positivity, by positivity, ?_⟩
  intro M hM v hv
  let B := Real.sqrt (2 * σ ^ 2 / η)
  let C := Real.sqrt (4 * σ ^ 4 / η)
  have hB : 0 < B := by positivity
  have hC : 0 < C := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
    linarith
  let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin M))
    ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))
  let E₁ := {n | B ≤ |noiseParallel v n|}
  let E₂ := {n | C * Real.sqrt M ≤ |noiseOrthNormSq v n - σ ^ 2 * ((M : ℝ) - 1)|}
  let G := {n | |noiseParallel v n| ≤ B ∧
    |noiseOrthNormSq v n - σ ^ 2 * ((M : ℝ) - 1)| ≤ C * Real.sqrt M}
  have hE₁ : P E₁ ≤ ENNReal.ofReal (η / 2) := by
    have h1 := prob_abs_noiseParallel_gt_le hM hv hσ hB
    have hB2 : B ^ 2 = 2 * σ ^ 2 / η := Real.sq_sqrt (by positivity)
    have hval : σ ^ 2 / B ^ 2 = η / 2 := by
      rw [hB2]
      have hσ_ne : σ ≠ 0 := hσ.ne'
      have hη_ne : η ≠ 0 := hη.ne'
      field_simp [hσ_ne, hη_ne]
    rwa [hval] at h1
  have hE₂ : P E₂ ≤ ENNReal.ofReal (η / 2) := by
    have h2 := prob_abs_noiseOrthNormSq_sub_le hM hv hσ (mul_pos hC (Real.sqrt_pos.mpr hM_pos))
    have hC2 : C ^ 2 = 4 * σ ^ 4 / η := Real.sq_sqrt (by positivity)
    have hMsub : (M : ℝ) - 1 ≤ (M : ℝ) := by linarith
    have hsqM : (C * Real.sqrt M) ^ 2 = C ^ 2 * (M : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hM_pos.le]
    have hle : 2 * σ ^ 4 * ((M : ℝ) - 1) / (C * Real.sqrt M) ^ 2 ≤ η / 2 := by
      rw [hsqM, hC2]
      have hσ_ne : σ ≠ 0 := hσ.ne'
      have hη_ne : η ≠ 0 := hη.ne'
      have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
      calc
        2 * σ ^ 4 * ((M : ℝ) - 1) / (4 * σ ^ 4 / η * (M : ℝ))
            ≤ 2 * σ ^ 4 * (M : ℝ) / (4 * σ ^ 4 / η * (M : ℝ)) := by gcongr
        _ = η / 2 := by field_simp [hσ_ne, hη_ne, hM_ne]; ring
    exact h2.trans (ENNReal.ofReal_le_ofReal hle)
  have hsub : Gᶜ ⊆ E₁ ∪ E₂ := by
    intro n hn
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le, G] at hn
    rcases hn with h1 | h2
    · exact Or.inl h1.le
    · exact Or.inr h2.le
  have hGc : P Gᶜ ≤ ENNReal.ofReal η := by
    calc
      P Gᶜ ≤ P (E₁ ∪ E₂) := measure_mono hsub
      _ ≤ P E₁ + P E₂ := measure_union_le E₁ E₂
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hE₁ hE₂
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
  exact ofReal_one_sub_le_of_compl_le hη hGc

end NoiseConcentration

end Papers.arxiv_2608_01412
