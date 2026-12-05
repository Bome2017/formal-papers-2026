module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chika Hayashida, Joe Kamimoto, "Unbounded
   Reinhardt domains with finite-dimensional Bergman spaces in $\C^n$", arXiv:2602.13732,
   https://arxiv.org/abs/2602.13732, DOI: https://doi.org/10.1007/s12220-025-02297-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13732.Domain
public import Papers.arxiv_2602_13732.ReinhardtBergman

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Bergman Space Dimensions and Explicit Bergman Kernels of Unbounded Reinhardt Domains

This module formalizes under standard Lean axioms the Bergman space dimension formulas and
explicit affine-diagonal Bergman kernel formulas for the unbounded Reinhardt domains
$D(a) \subset \mathbb{C}^n$ and their smooth-boundary counterparts $\Omega(a)$ introduced by
Hayashida and Kamimoto.

## Main declarations

* `Papers.arxiv_2602_13732.radialSliceSet`,
  `Papers.arxiv_2602_13732.radialSliceIntegral`,
  `Papers.arxiv_2602_13732.radialSliceIntegral_eq_of_one_le`,
  `Papers.arxiv_2602_13732.lintegral_enorm_monomialFn_sq_reinhardtDomain`,
  `Papers.arxiv_2602_13732.memLp_monomialFn_reinhardtDomain_iff_integrableOn_radialSlice`,
  `Papers.arxiv_2602_13732.integral_norm_monomialFn_sq_reinhardtDomain`:
  radial slice intervals $I(\rho)$, slice integrals $f_q(\rho)$, and exact polar-radial reduction
  of monomial $L^2$ norms on $D(a)$.
* `Papers.arxiv_2602_13732.integrableOn_Ioi_rpow_monomial_iff`,
  `Papers.arxiv_2602_13732.memLp_monomialFn_reinhardtDomain_iff_integrableOn_Ioi_rpow`,
  `Papers.arxiv_2602_13732.memLp_monomialFn_reinhardtDomain_iff`,
  `Papers.arxiv_2602_13732.memLp_monomialFn_fattenedReinhardtDomain_iff`,
  `Papers.arxiv_2602_13732.memLp_monomialFn_smoothReinhardtDomain_iff`,
  `Papers.arxiv_2602_13732.measure_reinhardtDomain_lt_top`,
  `Papers.arxiv_2602_13732.measureReal_reinhardtDomain_pos`:
  asymptotic $L^2$ integrability criteria $|p| < (n - 1)a - 1$ for monomials on $D(a)$,
  $\tilde{D}(a)$, and $\Omega(a)$, together with finite positive Lebesgue volume for
  $a > 1 / (n - 1)$.
* `Papers.arxiv_2602_13732.bergmanSpace_reinhardtDomain_eq_span`,
  `Papers.arxiv_2602_13732.bergmanSpace_reinhardtDomain_eq_bot`,
  `Papers.arxiv_2602_13732.finrank_bergmanSpace_reinhardtDomain_eq_zero`,
  `Papers.arxiv_2602_13732.finiteDimensional_bergmanSpace_reinhardtDomain`,
  `Papers.arxiv_2602_13732.finrank_bergmanSpace_reinhardtDomain_eq_choose`,
  `Papers.arxiv_2602_13732.bergmanSpace_smoothReinhardtDomain_eq_span`,
  `Papers.arxiv_2602_13732.bergmanSpace_smoothReinhardtDomain_eq_bot`,
  `Papers.arxiv_2602_13732.finrank_bergmanSpace_smoothReinhardtDomain_eq_zero`,
  `Papers.arxiv_2602_13732.finiteDimensional_bergmanSpace_smoothReinhardtDomain`,
  `Papers.arxiv_2602_13732.finrank_bergmanSpace_smoothReinhardtDomain_eq_choose`:
  monomial span characterization, finite-dimensionality, and exact dimension formula
  $\binom{n + k}{k}$ for $A^2(D(a))$ and $A^2(\Omega(a))$.
* `Papers.arxiv_2602_13732.memLp_monomialFn_reinhardtDomain_iff_le_one`,
  `Papers.arxiv_2602_13732.memLp_const_reinhardtDomain`,
  `Papers.arxiv_2602_13732.memLp_coord_reinhardtDomain`,
  `Papers.arxiv_2602_13732.bergmanSpace_reinhardtDomain_eq_linear_span`,
  `Papers.arxiv_2602_13732.finrank_bergmanSpace_reinhardtDomain_eq_succ`,
  `Papers.arxiv_2602_13732.bergmanConstCoeff`,
  `Papers.arxiv_2602_13732.bergmanCoordCoeff`,
  `Papers.arxiv_2602_13732.bergmanConstCoeff_pos`,
  `Papers.arxiv_2602_13732.bergmanCoordCoeff_pos`,
  `Papers.arxiv_2602_13732.bergmanKernel_reinhardtDomain_eq`,
  `Papers.arxiv_2602_13732.bergmanKernel_reinhardtDomain_self_eq`,
  `Papers.arxiv_2602_13732.re_bergmanKernel_reinhardtDomain_self_eq`,
  `Papers.arxiv_2602_13732.re_bergmanKernel_reinhardtDomain_self_pos`:
  linear polynomial spanning $A^2(D(a)) = \mathrm{Span}\{1, z_1, \dots, z_n\}$ and explicit
  Bergman kernel formula $K_{D(a)}(z, w) = c_0 + \sum_{k=1}^n c_k z_k \overline{w_k}$ in the
  parameter regime $2 / (n - 1) < a \le 3 / (n - 1)$.

## Source correspondence

In `hsc251010.tex` (`arXiv:2602.13732`):

* Section 2, `\label{eqn:2.4}` (lines 378--413): `radialSliceSet`, `radialSliceIntegral`,
  `radialSliceIntegral_eq_of_one_le`, `lintegral_enorm_monomialFn_sq_reinhardtDomain`,
  `memLp_monomialFn_reinhardtDomain_iff_integrableOn_radialSlice`,
  `integral_norm_monomialFn_sq_reinhardtDomain`.
* Section 2, `\label{eqn:2.5}` (lines 445--455): `integrableOn_Ioi_rpow_monomial_iff`,
  `memLp_monomialFn_reinhardtDomain_iff_integrableOn_Ioi_rpow`,
  `memLp_monomialFn_reinhardtDomain_iff`, `memLp_monomialFn_fattenedReinhardtDomain_iff`,
  `memLp_monomialFn_smoothReinhardtDomain_iff`, `measure_reinhardtDomain_lt_top`,
  `measureReal_reinhardtDomain_pos`.
* Section 2, Theorem 2.1 and `\label{eqn:2.2}` (lines 326--348):
  `bergmanSpace_reinhardtDomain_eq_span`, `bergmanSpace_reinhardtDomain_eq_bot`,
  `finrank_bergmanSpace_reinhardtDomain_eq_zero`,
  `finiteDimensional_bergmanSpace_reinhardtDomain`,
  `finrank_bergmanSpace_reinhardtDomain_eq_choose`.
* Section 2, Remark (i) (lines 479--505): `measure_smoothReinhardtDomain_lt_top`,
  `measureReal_smoothReinhardtDomain_pos`, `bergmanSpace_smoothReinhardtDomain_eq_span`,
  `bergmanSpace_smoothReinhardtDomain_eq_bot`,
  `finrank_bergmanSpace_smoothReinhardtDomain_eq_zero`,
  `finiteDimensional_bergmanSpace_smoothReinhardtDomain`,
  `finrank_bergmanSpace_smoothReinhardtDomain_eq_choose`.
* Section 3, Theorem 3.1(i) and `\label{eqn:3.1}` (lines 567--605):
  `memLp_monomialFn_reinhardtDomain_iff_le_one`, `memLp_const_reinhardtDomain`,
  `memLp_coord_reinhardtDomain`, `bergmanSpace_reinhardtDomain_eq_linear_span`,
  `finrank_bergmanSpace_reinhardtDomain_eq_succ`, `bergmanConstCoeff`, `bergmanCoordCoeff`,
  `bergmanConstCoeff_pos`, `bergmanCoordCoeff_pos`, `bergmanKernel_reinhardtDomain_eq`,
  `bergmanKernel_reinhardtDomain_self_eq`, `re_bergmanKernel_reinhardtDomain_self_eq`,
  `re_bergmanKernel_reinhardtDomain_self_pos`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Topology

namespace Papers.arxiv_2602_13732

/-! ### Part 1: Polar-Radial Pushforward and Radial Slice Integrals -/

private noncomputable def μ_rad : Measure ℝ :=
  ENNReal.ofReal Real.pi • (volume : Measure ℝ).restrict (Ioi (0 : ℝ))

private instance instSigmaFinite_μ_rad : SigmaFinite μ_rad :=
  ⟨⟨{ set := ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).toFiniteSpanningSetsIn.set
      set_mem := fun _ ↦ trivial
      finite := fun m ↦ by
        rw [μ_rad, smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).toFiniteSpanningSetsIn.finite m)
      spanning :=
        ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).toFiniteSpanningSetsIn.spanning }⟩⟩

private lemma sq_image_Ioi_zero : (fun r : ℝ ↦ r ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext u
  simp only [mem_image, mem_Ioi]
  refine ⟨fun ⟨r, hr, hru⟩ ↦ hru ▸ sq_pos_of_pos hr, fun hu ↦ ?_⟩
  exact ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, Real.sq_sqrt hu.le⟩

private lemma lintegral_complex_norm_sq {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z : ℂ, g (‖z‖ ^ 2) ∂(volume : Measure ℂ) =
      ENNReal.ofReal Real.pi * ∫⁻ u in Ioi (0 : ℝ), g u ∂volume := by
  rw [← Complex.lintegral_comp_polarCoord_symm (fun z : ℂ ↦ g (‖z‖ ^ 2)), polarCoord_target]
  have hcongr : ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • g (‖Complex.polarCoord.symm p‖ ^ 2) ∂(volume : Measure (ℝ × ℝ)) =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (ENNReal.ofReal p.1 * g (p.1 ^ 2)) * 1 ∂(volume : Measure (ℝ × ℝ)) := by
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
    rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1, smul_eq_mul, mul_one]
  rw [hcongr]
  change ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      (ENNReal.ofReal p.1 * g (p.1 ^ 2)) * 1 ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) = _
  rw [← Measure.prod_restrict,
    lintegral_prod_mul (f := fun r : ℝ ↦ ENNReal.ofReal r * g (r ^ 2))
      (g := fun _ : ℝ ↦ (1 : ℝ≥0∞))
      (Measurable.aemeasurable (by fun_prop)) aemeasurable_const,
    setLIntegral_one, Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
  have hcov : ∫⁻ u in Ioi (0 : ℝ), g u ∂volume =
      ENNReal.ofReal 2 * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g (r ^ 2) ∂volume := by
    conv_lhs => rw [← sq_image_Ioi_zero]
    rw [MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun r : ℝ ↦ 2 * r)
      measurableSet_Ioi
      (fun r _ ↦ ((hasDerivAt_pow 2 r).congr_deriv (by push_cast; ring)).hasDerivWithinAt)
      (fun r₁ hr₁ r₂ hr₂ heq ↦ (sq_eq_sq₀ (le_of_lt hr₁) (le_of_lt hr₂)).mp heq)]
    have hr_congr : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal |2 * r| * g (r ^ 2) ∂volume =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal 2 * (ENNReal.ofReal r * g (r ^ 2)) ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr_pos : 0 < r := hr
      rw [abs_of_pos (by linarith), ENNReal.ofReal_mul zero_le_two, mul_assoc]
    rw [hr_congr, lintegral_const_mul _ (by fun_prop)]
  rw [hcov, ← mul_assoc, ← ENNReal.ofReal_mul Real.pi_nonneg, mul_comm Real.pi 2, mul_comm]

private lemma measurePreserving_norm_sq :
    MeasurePreserving (fun z : ℂ ↦ ‖z‖ ^ 2) (volume : Measure ℂ) μ_rad := by
  have hmeas : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2) := (continuous_norm.pow 2).measurable
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, ← lintegral_indicator_one (hmeas hs)]
  have hind : (fun z : ℂ ↦ ((fun w : ℂ ↦ ‖w‖ ^ 2) ⁻¹' s).indicator (1 : ℂ → ℝ≥0∞) z) =
      fun z ↦ s.indicator (1 : ℝ → ℝ≥0∞) (‖z‖ ^ 2) := rfl
  rw [hind, lintegral_complex_norm_sq (measurable_one.indicator hs),
    lintegral_indicator_one hs, μ_rad, smul_apply, smul_eq_mul]

private lemma measurePreserving_normSqVec (n : ℕ) :
    MeasurePreserving (fun z : EuclideanSpace ℂ (Fin n) ↦ fun i : Fin n ↦ ‖z i‖ ^ 2)
      (complexVolume n) (Measure.pi fun _ : Fin n ↦ μ_rad) := by
  have : SigmaFinite ((volume : Measure ℂ).map (fun z : ℂ ↦ ‖z‖ ^ 2)) := by
    rw [measurePreserving_norm_sq.map_eq]
    infer_instance
  have hpi : MeasurePreserving (fun w : Fin n → ℂ ↦ fun i : Fin n ↦ ‖w i‖ ^ 2)
      (volume : Measure (Fin n → ℂ)) (Measure.pi fun _ : Fin n ↦ μ_rad) := by
    refine ⟨measurable_pi_iff.mpr fun i ↦ (continuous_norm.pow 2).measurable.comp
      (measurable_pi_apply i), ?_⟩
    change (Measure.pi fun _ : Fin n ↦ (volume : Measure ℂ)).map
        (fun w : Fin n → ℂ ↦ fun i : Fin n ↦ ‖w i‖ ^ 2) = _
    rw [Measure.pi_map_pi fun _ ↦ measurePreserving_norm_sq.measurable.aemeasurable]
    simp_rw [measurePreserving_norm_sq.map_eq]
  exact hpi.comp (measurePreserving_ofLp n)

private lemma lintegral_fin_prod_eq_prod {m : ℕ} {μ : Fin m → Measure ℝ}
    [∀ i, SigmaFinite (μ i)] {f : Fin m → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ v : Fin m → ℝ, (∏ i : Fin m, f i (v i)) ∂(Measure.pi μ) =
      ∏ i : Fin m, ∫⁻ r, f i r ∂(μ i) := by
  induction m with
  | zero =>
      simp [Finset.univ_eq_empty]
  | succ m ih =>
      have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
      have hmeas : Measurable (fun v : Fin (m + 1) → ℝ ↦ ∏ i : Fin (m + 1), f i (v i)) :=
        Finset.measurable_prod Finset.univ fun i _ ↦ (hf i).comp (measurable_pi_apply i)
      rw [← hmp.lintegral_comp hmeas]
      simp only [Fin.zero_succAbove]
      have hcongr : (fun q : ℝ × (Fin m → ℝ) ↦
          ∏ i : Fin (m + 1), f i ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm q i)) =
          fun q ↦ f 0 q.1 * ∏ i : Fin m, f i.succ (q.2 i) := by
        ext q
        rw [Fin.prod_univ_succ]
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hprod_meas : Measurable (fun v : Fin m → ℝ ↦ ∏ i : Fin m, f i.succ (v i)) :=
        Finset.measurable_prod Finset.univ fun (i : Fin m) _ ↦
          (hf i.succ).comp (measurable_pi_apply i)
      rw [hcongr,
        lintegral_prod_mul (f := f 0) (g := fun v : Fin m → ℝ ↦ ∏ i : Fin m, f i.succ (v i))
          (hf 0).aemeasurable hprod_meas.aemeasurable,
        ih (fun (i : Fin m) ↦ hf i.succ),
        ← Fin.prod_univ_succ (fun i : Fin (m + 1) ↦ ∫⁻ r, f i r ∂(μ i))]

private lemma continuousOn_prod_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} {t : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Positive radial slice interval
$I(\rho) = \{r \in \mathbb{R} : 0 < r \text{ and } |r - \rho| < (\rho + 1)^{-a}\}$. -/
def radialSliceSet (a ρ : ℝ) : Set ℝ :=
  {r : ℝ | 0 < r ∧ |r - ρ| < (ρ + 1) ^ (-a)}

/-- Explicit unfolding of `radialSliceSet`. -/
theorem radialSliceSet_def (a ρ : ℝ) :
    radialSliceSet a ρ = {r : ℝ | 0 < r ∧ |r - ρ| < (ρ + 1) ^ (-a)} := by
  rfl

@[simp, grind =]
theorem mem_radialSliceSet_iff {a ρ r : ℝ} :
    r ∈ radialSliceSet a ρ ↔ 0 < r ∧ |r - ρ| < (ρ + 1) ^ (-a) := by
  rfl

/-- Radial slice moment integral $f_q(\rho) = \int_{I(\rho)} r^q \, dr$. -/
noncomputable def radialSliceIntegral (a : ℝ) (q : ℕ) (ρ : ℝ) : ℝ :=
  ∫ r in radialSliceSet a ρ, r ^ q

/-- Explicit unfolding of `radialSliceIntegral`. -/
theorem radialSliceIntegral_def (a : ℝ) (q : ℕ) (ρ : ℝ) :
    radialSliceIntegral a q ρ = ∫ r in radialSliceSet a ρ, r ^ q := by
  rfl

private def widthReinhardtDomain (n : ℕ) (a c : ℝ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z | ∀ (k j : Fin n), k.val + 1 < n → j.val + 1 = n →
    |‖z k‖ ^ 2 - ‖z j‖ ^ 2| < c / (‖z j‖ ^ 2 + 1) ^ a}

private def widthSliceSet (a c ρ : ℝ) : Set ℝ :=
  {r : ℝ | 0 < r ∧ |r - ρ| < c / (ρ + 1) ^ a}

private noncomputable def widthSliceIntegral (a c : ℝ) (q : ℕ) (ρ : ℝ) : ℝ :=
  ∫ r in widthSliceSet a c ρ, r ^ q

private lemma widthSliceSet_one_eq_radialSliceSet {a ρ : ℝ} (hρ : -1 < ρ) :
    widthSliceSet a 1 ρ = radialSliceSet a ρ := by
  ext r
  simp only [widthSliceSet, radialSliceSet, mem_ofPred_eq, one_div]
  rw [Real.rpow_neg (by linarith)]

private lemma widthSliceIntegral_one_eq_radialSliceIntegral {a ρ : ℝ} (hρ : -1 < ρ) (q : ℕ) :
    widthSliceIntegral a 1 q ρ = radialSliceIntegral a q ρ := by
  rw [widthSliceIntegral, radialSliceIntegral, widthSliceSet_one_eq_radialSliceSet hρ]

private lemma measurableSet_widthSliceSet (a c ρ : ℝ) : MeasurableSet (widthSliceSet a c ρ) := by
  change MeasurableSet (Ioi (0 : ℝ) ∩ {r : ℝ | |r - ρ| < c / (ρ + 1) ^ a})
  exact measurableSet_Ioi.inter
    (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet

private lemma widthSliceSet_subset_Icc (a c ρ : ℝ) :
    widthSliceSet a c ρ ⊆ Icc 0 (max 0 (ρ + c / (ρ + 1) ^ a)) := by
  rintro r ⟨hr0, habs⟩
  refine ⟨hr0.le, ?_⟩
  have h1 : r - ρ < c / (ρ + 1) ^ a := (le_abs_self (r - ρ)).trans_lt habs
  exact (by linarith : r ≤ ρ + c / (ρ + 1) ^ a).trans (le_max_right _ _)

private lemma integrableOn_pow_widthSliceSet (a c : ℝ) (q : ℕ) (ρ : ℝ) :
    IntegrableOn (fun r : ℝ ↦ r ^ q) (widthSliceSet a c ρ) volume :=
  ((continuous_pow q).continuousOn.integrableOn_compact isCompact_Icc).mono_set
    (widthSliceSet_subset_Icc a c ρ)

private lemma widthSliceIntegral_nonneg (a c : ℝ) (q : ℕ) (ρ : ℝ) :
    0 ≤ widthSliceIntegral a c q ρ :=
  setIntegral_nonneg (measurableSet_widthSliceSet a c ρ) fun _ hr ↦ pow_nonneg hr.1.le q

/-- The radial slice integral `radialSliceIntegral a q ρ` is nonnegative for all `a, ρ : ℝ` and
`q : ℕ`. -/
theorem radialSliceIntegral_nonneg (a : ℝ) (q : ℕ) (ρ : ℝ) :
    0 ≤ radialSliceIntegral a q ρ := by
  have hmeas : MeasurableSet (radialSliceSet a ρ) := by
    change MeasurableSet (Ioi (0 : ℝ) ∩ {r : ℝ | |r - ρ| < (ρ + 1) ^ (-a)})
    exact measurableSet_Ioi.inter
      (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
  exact setIntegral_nonneg hmeas fun _ hr ↦ pow_nonneg hr.1.le q

private lemma ofReal_widthSliceIntegral (a c : ℝ) (q : ℕ) (ρ : ℝ) :
    ENNReal.ofReal (widthSliceIntegral a c q ρ) =
      ∫⁻ r in widthSliceSet a c ρ, ENNReal.ofReal (r ^ q) ∂volume :=
  ofReal_integral_eq_lintegral_ofReal (integrableOn_pow_widthSliceSet a c q ρ)
    (ae_restrict_of_forall_mem (measurableSet_widthSliceSet a c ρ) fun _ hr ↦ pow_nonneg hr.1.le q)

private lemma widthSliceSet_eq_Ioo {a c ρ : ℝ} {δ : ℝ}
    (hδ_eq : δ = c / (ρ + 1) ^ a) :
    widthSliceSet a c ρ = Ioo (max 0 (ρ - δ)) (ρ + δ) := by
  subst hδ_eq
  ext r
  simp only [widthSliceSet, mem_ofPred_eq, mem_Ioo, max_lt_iff, abs_sub_lt_iff]
  constructor
  · rintro ⟨hr0, h1, h2⟩
    exact ⟨⟨hr0, by linarith⟩, by linarith⟩
  · rintro ⟨⟨hr0, h1⟩, h2⟩
    exact ⟨hr0, by linarith, by linarith⟩

private lemma widthSliceIntegral_eq_of_nonneg {a c ρ : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) (q : ℕ) :
    widthSliceIntegral a c q ρ =
      ((ρ + c / (ρ + 1) ^ a) ^ (q + 1) - (max 0 (ρ - c / (ρ + 1) ^ a)) ^ (q + 1)) /
        ((q : ℝ) + 1) := by
  let δ : ℝ := c / (ρ + 1) ^ a
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hle : max 0 (ρ - δ) ≤ ρ + δ := max_le (by linarith) (by linarith)
  rw [widthSliceIntegral, widthSliceSet_eq_Ioo (δ := δ) rfl,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
    integral_pow]

/-- Closed-form evaluation of `radialSliceIntegral a q ρ` when `0 < a` and `1 ≤ ρ`, where the
entire interval $(\rho - (\rho + 1)^{-a}, \rho + (\rho + 1)^{-a})$ lies inside $(0, \infty)$. -/
theorem radialSliceIntegral_eq_of_one_le {a ρ : ℝ} (ha : 0 < a) (hρ : 1 ≤ ρ) (q : ℕ) :
    radialSliceIntegral a q ρ =
      ((ρ + (ρ + 1) ^ (-a)) ^ (q + 1) - (ρ - (ρ + 1) ^ (-a)) ^ (q + 1)) / ((q : ℝ) + 1) := by
  rw [← widthSliceIntegral_one_eq_radialSliceIntegral (by linarith),
    widthSliceIntegral_eq_of_nonneg zero_lt_one (by linarith)]
  have h1 : (1 : ℝ) < (ρ + 1) ^ a := Real.one_lt_rpow (by linarith) ha
  have hdiv : 1 / (ρ + 1) ^ a < 1 := (div_lt_one (by positivity)).mpr h1
  have hnonneg : 0 ≤ ρ - 1 / (ρ + 1) ^ a := by linarith
  rw [max_eq_right hnonneg, one_div, Real.rpow_neg (by linarith)]

private lemma continuousOn_widthSliceIntegral {a c : ℝ} (hc : 0 < c) (q : ℕ) :
    ContinuousOn (widthSliceIntegral a c q) (Ici 0) := by
  have hbase : ContinuousOn (fun ρ : ℝ ↦ (ρ + 1) ^ a) (Ici 0) :=
    (continuousOn_id.add continuousOn_const).rpow_const fun ρ hρ ↦ by
      have : 0 ≤ ρ := hρ
      dsimp
      left
      linarith
  have hδ : ContinuousOn (fun ρ : ℝ ↦ c / (ρ + 1) ^ a) (Ici 0) :=
    continuousOn_const.div hbase fun ρ hρ ↦ by
      have : 0 ≤ ρ := hρ
      exact (Real.rpow_pos_of_pos (by linarith) a).ne'
  have htop : ContinuousOn (fun ρ : ℝ ↦ (ρ + c / (ρ + 1) ^ a) ^ (q + 1)) (Ici 0) :=
    (continuousOn_id.add hδ).pow (q + 1)
  have hbot : ContinuousOn (fun ρ : ℝ ↦ (max 0 (ρ - c / (ρ + 1) ^ a)) ^ (q + 1)) (Ici 0) :=
    (continuousOn_const.sup (continuousOn_id.sub hδ)).pow (q + 1)
  refine ((htop.sub hbot).div_const ((q : ℝ) + 1)).congr fun ρ hρ ↦ ?_
  exact widthSliceIntegral_eq_of_nonneg hc hρ q

private lemma lintegral_monomialFn_sq_widthReinhardt_succ (m : ℕ) (a c : ℝ)
    (p : Fin (m + 1) → ℕ) :
    ∫⁻ z in widthReinhardtDomain (m + 1) a c,
      ENNReal.ofReal (‖monomialFn p z‖ ^ 2) ∂(complexVolume (m + 1)) =
      ENNReal.ofReal (Real.pi ^ (m + 1)) *
        ∫⁻ ρ in Ioi (0 : ℝ),
          ENNReal.ofReal
            ((∏ k : Fin m, widthSliceIntegral a c (p k.castSucc) ρ) *
              ρ ^ p (Fin.last m)) := by
  let S_u : Set (Fin (m + 1) → ℝ) :=
    ⋂ k : Fin m, {u | |u k.castSucc - u (Fin.last m)| < c / (u (Fin.last m) + 1) ^ a}
  have hSu_meas : MeasurableSet S_u :=
    MeasurableSet.iInter fun k ↦ measurableSet_lt
      (((measurable_pi_apply k.castSucc).sub (measurable_pi_apply (Fin.last m))).norm)
      (measurable_const.div
        (Measurable.pow_const ((measurable_pi_apply (Fin.last m)).add measurable_const) a))
  let H : (Fin (m + 1) → ℝ) → ℝ≥0∞ :=
    S_u.indicator fun u ↦ ∏ i : Fin (m + 1), ENNReal.ofReal (u i ^ p i)
  have hH_meas : Measurable H :=
    (Finset.measurable_prod Finset.univ fun i _ ↦
      ENNReal.measurable_ofReal.comp ((measurable_pi_apply i).pow_const (p i))).indicator hSu_meas
  have hmem_iff : ∀ z : EuclideanSpace ℂ (Fin (m + 1)),
      z ∈ widthReinhardtDomain (m + 1) a c ↔ (fun i ↦ ‖z i‖ ^ 2) ∈ S_u := by
    intro z
    simp only [widthReinhardtDomain, S_u, mem_ofPred_eq, mem_iInter]
    constructor
    · exact fun hz k ↦ hz k.castSucc (Fin.last m)
        (by rw [Fin.val_castSucc]; exact Nat.add_lt_add_right k.isLt 1)
        (by simp [Fin.last])
    · intro hz k j hk hj
      have hj_eq : j = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
      subst hj_eq
      exact hz ⟨k.val, by omega⟩
  have hlhs : ∫⁻ z in widthReinhardtDomain (m + 1) a c,
      ENNReal.ofReal (‖monomialFn p z‖ ^ 2) ∂(complexVolume (m + 1)) =
      ∫⁻ u, H u ∂(Measure.pi fun _ : Fin (m + 1) ↦ μ_rad) := by
    have hmeas_W : MeasurableSet (widthReinhardtDomain (m + 1) a c) := by
      have hpre : widthReinhardtDomain (m + 1) a c =
          (fun z : EuclideanSpace ℂ (Fin (m + 1)) ↦ fun i ↦ ‖z i‖ ^ 2) ⁻¹' S_u :=
        Set.ext hmem_iff
      rw [hpre]
      exact (measurePreserving_normSqVec (m + 1)).measurable hSu_meas
    rw [← lintegral_indicator hmeas_W,
      ← (measurePreserving_normSqVec (m + 1)).lintegral_comp hH_meas]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ widthReinhardtDomain (m + 1) a c
    · have hzu : (fun i ↦ ‖z i‖ ^ 2) ∈ S_u := (hmem_iff z).mp hz
      simp only [H, indicator_of_mem hz, indicator_of_mem hzu]
      rw [monomialFn_def, norm_prod, ← Finset.prod_pow,
        ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by positivity]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [norm_pow, pow_right_comm]
    · have hzu : (fun i ↦ ‖z i‖ ^ 2) ∉ S_u := fun h ↦ hz ((hmem_iff z).mpr h)
      simp [H, indicator_of_notMem hz, indicator_of_notMem hzu]
  rw [hlhs]
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ_rad) (Fin.last m)).symm
  rw [← hmp.lintegral_comp hH_meas]
  let g : ℝ → Fin m → ℝ → ℝ≥0∞ := fun ρ k r ↦
    {t : ℝ | |t - ρ| < c / (ρ + 1) ^ a}.indicator (fun t ↦ ENNReal.ofReal (t ^ p k.castSucc)) r
  have hHe : ∀ q : ℝ × (Fin m → ℝ),
      H (e q) = ENNReal.ofReal (q.1 ^ p (Fin.last m)) * ∏ k : Fin m, g q.1 k (q.2 k) := by
    rintro ⟨ρ, v⟩
    have he_last : e (ρ, v) (Fin.last m) = ρ := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have he_cast : ∀ k : Fin m, e (ρ, v) k.castSucc = v k := fun k ↦ by
      have hk : k.castSucc = (Fin.last m).succAbove k := (congr_fun Fin.succAbove_last k).symm
      rw [hk]
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    by_cases hv : ∀ k : Fin m, |v k - ρ| < c / (ρ + 1) ^ a
    · have hmem : e (ρ, v) ∈ S_u := by
        rw [mem_iInter]
        intro k
        simpa only [mem_ofPred_eq, he_cast k, he_last] using hv k
      simp only [H, indicator_of_mem hmem]
      rw [Fin.prod_univ_castSucc, he_last, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [he_cast k]
      have hvk : v k ∈ {t : ℝ | |t - ρ| < c / (ρ + 1) ^ a} := hv k
      exact (indicator_of_mem hvk fun t ↦ ENNReal.ofReal (t ^ p k.castSucc)).symm
    · have hnot : e (ρ, v) ∉ S_u := by
        rw [mem_iInter]
        intro hall
        exact hv fun k ↦ by simpa only [mem_ofPred_eq, he_cast k, he_last] using hall k
      push Not at hv
      obtain ⟨k₀, hk₀⟩ := hv
      have hnot_k₀ : v k₀ ∉ {t : ℝ | |t - ρ| < c / (ρ + 1) ^ a} := by
        simpa only [mem_ofPred_eq, not_lt] using hk₀
      have hprod0 : ∏ k : Fin m, g ρ k (v k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k₀)
          (indicator_of_notMem hnot_k₀ fun t ↦ ENNReal.ofReal (t ^ p k₀.castSucc))
      simp [H, indicator_of_notMem hnot, hprod0]
  have hcomp_meas : Measurable fun q : ℝ × (Fin m → ℝ) ↦ H (e q) := hH_meas.comp e.measurable
  rw [lintegral_prod (fun q ↦ H (e q)) hcomp_meas.aemeasurable]
  have hinner : ∀ ρ : ℝ,
      (∫⁻ v : Fin m → ℝ, H (e (ρ, v)) ∂(Measure.pi fun _ ↦ μ_rad)) =
        ENNReal.ofReal (Real.pi ^ m) *
          (ENNReal.ofReal (ρ ^ p (Fin.last m)) *
            ∏ k : Fin m, ENNReal.ofReal (widthSliceIntegral a c (p k.castSucc) ρ)) := by
    intro ρ
    simp_rw [hHe]
    have hg_meas : ∀ k : Fin m, Measurable (g ρ k) := fun k ↦
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).indicator
        (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const))
          continuous_const).measurableSet
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_fin_prod_eq_prod hg_meas]
    have hslice : ∀ k : Fin m,
        ∫⁻ r, g ρ k r ∂μ_rad =
          ENNReal.ofReal Real.pi * ENNReal.ofReal (widthSliceIntegral a c (p k.castSucc) ρ) := by
      intro k
      have hset_meas : MeasurableSet {t : ℝ | |t - ρ| < c / (ρ + 1) ^ a} :=
        (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const))
          continuous_const).measurableSet
      dsimp only [g, μ_rad]
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_indicator hset_meas,
        Measure.restrict_restrict hset_meas]
      have hinter : {t : ℝ | |t - ρ| < c / (ρ + 1) ^ a} ∩ Ioi 0 = widthSliceSet a c ρ := by
        ext t; simp [widthSliceSet, and_comm]
      rw [hinter, ← ofReal_widthSliceIntegral]
    simp_rw [hslice, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow Real.pi_nonneg]
    ring
  simp_rw [hinner]
  rw [μ_rad, lintegral_smul_measure, smul_eq_mul,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← mul_assoc, ← ENNReal.ofReal_mul Real.pi_nonneg, ← pow_succ']
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun k _ ↦ widthSliceIntegral_nonneg a c _ ρ),
    ENNReal.ofReal_prod_of_nonneg fun k _ ↦ widthSliceIntegral_nonneg a c _ ρ, mul_comm]

private lemma filter_lt_succ_eq_image_castSucc (m : ℕ) :
    Finset.univ.filter (fun k : Fin (m + 1) ↦ k.val + 1 < m + 1) =
      Finset.univ.image Fin.castSucc := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  refine ⟨fun hk ↦ ⟨⟨k.val, by omega⟩, rfl⟩, ?_⟩
  rintro ⟨i, rfl⟩
  rw [Fin.val_castSucc]
  exact Nat.add_lt_add_right i.isLt 1

/-- Polar-radial reduction in `ℝ≥0∞` of the squared $L^2$ seminorm of a monomial `monomialFn p`
over `reinhardtDomain n a`. -/
theorem lintegral_enorm_monomialFn_sq_reinhardtDomain {n : ℕ} (hn : 1 ≤ n) (a : ℝ)
    (p : Fin n → ℕ) :
    ∫⁻ z in reinhardtDomain n a, ‖monomialFn p z‖ₑ ^ 2 ∂(complexVolume n) =
      ENNReal.ofReal (Real.pi ^ n) *
        ∫⁻ ρ in Ioi (0 : ℝ),
          ENNReal.ofReal
            ((∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val + 1 < n),
              radialSliceIntegral a (p k) ρ) *
              ρ ^ p ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have henorm : ∀ z : EuclideanSpace ℂ (Fin (m + 1)),
      ‖monomialFn p z‖ₑ ^ 2 = ENNReal.ofReal (‖monomialFn p z‖ ^ 2) := fun z ↦ by
    rw [← Real.eNorm_eq_ofReal (sq_nonneg _), eNorm_pow, eNorm_norm]
  simp_rw [henorm]
  change ∫⁻ z in widthReinhardtDomain (m + 1) a 1,
      ENNReal.ofReal (‖monomialFn p z‖ ^ 2) ∂(complexVolume (m + 1)) = _
  rw [lintegral_monomialFn_sq_widthReinhardt_succ]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
  have hρ_pos : 0 < ρ := hρ
  rw [filter_lt_succ_eq_image_castSucc,
    Finset.prod_image fun _ _ _ _ h ↦ Fin.castSucc_injective m h]
  have hlast : (⟨m + 1 - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin (m + 1)) = Fin.last m :=
    Fin.ext (by simp [Fin.last])
  rw [hlast]
  congr 2
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  exact widthSliceIntegral_one_eq_radialSliceIntegral (by linarith) (p k.castSucc)

private lemma memLp_monomialFn_widthReinhardt_succ_iff {m : ℕ} {a c : ℝ} (hc : 0 < c)
    (p : Fin (m + 1) → ℕ) :
    MemLp (monomialFn p) 2 ((complexVolume (m + 1)).restrict (widthReinhardtDomain (m + 1) a c)) ↔
      IntegrableOn
        (fun ρ : ℝ ↦
          (∏ k : Fin m, widthSliceIntegral a c (p k.castSucc) ρ) * ρ ^ p (Fin.last m))
        (Ioi (0 : ℝ)) volume := by
  let μW := (complexVolume (m + 1)).restrict (widthReinhardtDomain (m + 1) a c)
  let G : ℝ → ℝ := fun ρ ↦
    (∏ k : Fin m, widthSliceIntegral a c (p k.castSucc) ρ) * ρ ^ p (Fin.last m)
  change MemLp (monomialFn p) 2 μW ↔ IntegrableOn G (Ioi (0 : ℝ)) volume
  have hG_cont : ContinuousOn G (Ici 0) :=
    (continuousOn_prod_finset Finset.univ fun k _ ↦
      continuousOn_widthSliceIntegral hc (p k.castSucc)).mul
      (continuousOn_id.pow (p (Fin.last m)))
  have hG_meas : AEStronglyMeasurable G (volume.restrict (Ioi (0 : ℝ))) :=
    (hG_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hG_nn : ∀ ρ ∈ Ioi (0 : ℝ), 0 ≤ G ρ := fun ρ hρ ↦
    mul_nonneg (Finset.prod_nonneg fun k _ ↦ widthSliceIntegral_nonneg a c _ ρ)
      (pow_nonneg (le_of_lt hρ) _)
  have hm_meas : AEStronglyMeasurable (monomialFn p) μW :=
    (differentiable_monomialFn p).continuous.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm_meas]
  have hf_meas : AEStronglyMeasurable (fun z ↦ ‖monomialFn p z‖ ^ 2) μW :=
    (hm_meas.norm).pow 2
  rw [Integrable, IntegrableOn, Integrable]
  simp only [hf_meas, hG_meas, true_and, hasFiniteIntegral_iff_eNorm]
  have hlhs : ∫⁻ z, ‖‖monomialFn p z‖ ^ 2‖ₑ ∂μW =
      ENNReal.ofReal (Real.pi ^ (m + 1)) *
        ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (G ρ) ∂volume := by
    have h1 : ∀ z, ‖‖monomialFn p z‖ ^ 2‖ₑ = ENNReal.ofReal (‖monomialFn p z‖ ^ 2) :=
      fun z ↦ Real.eNorm_eq_ofReal (sq_nonneg _)
    simp_rw [h1]
    exact lintegral_monomialFn_sq_widthReinhardt_succ m a c p
  have hrhs : ∫⁻ ρ in Ioi (0 : ℝ), ‖G ρ‖ₑ ∂volume =
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (G ρ) ∂volume :=
    setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ Real.eNorm_eq_ofReal (hG_nn ρ hρ)
  rw [hlhs, hrhs]
  have hpi_pos : 0 < ENNReal.ofReal (Real.pi ^ (m + 1)) :=
    ENNReal.ofReal_pos.mpr (pow_pos Real.pi_pos _)
  constructor
  · intro hlt
    by_contra hge
    rw [not_lt, top_le_iff] at hge
    rw [hge, ENNReal.mul_top hpi_pos.ne'] at hlt
    exact lt_irrefl ⊤ hlt
  · intro hlt
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt

/-- Square-integrability of `monomialFn p` on `reinhardtDomain n a` is equivalent to Lebesgue
integrability of the radial slice integrand on `(0, ∞)`. -/
theorem memLp_monomialFn_reinhardtDomain_iff_integrableOn_radialSlice {n : ℕ} (hn : 1 ≤ n)
    (a : ℝ) (p : Fin n → ℕ) :
    MemLp (monomialFn p) 2 ((complexVolume n).restrict (reinhardtDomain n a)) ↔
      IntegrableOn
        (fun ρ : ℝ ↦
          (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val + 1 < n),
            radialSliceIntegral a (p k) ρ) *
            ρ ^ p ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
        (Ioi (0 : ℝ)) volume := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  change MemLp (monomialFn p) 2
      ((complexVolume (m + 1)).restrict (widthReinhardtDomain (m + 1) a 1)) ↔ _
  rw [memLp_monomialFn_widthReinhardt_succ_iff zero_lt_one p]
  refine integrableOn_congr_fun (fun ρ hρ ↦ ?_) measurableSet_Ioi
  have hρ_pos : 0 < ρ := hρ
  rw [filter_lt_succ_eq_image_castSucc,
    Finset.prod_image fun _ _ _ _ h ↦ Fin.castSucc_injective m h]
  have hlast : (⟨m + 1 - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin (m + 1)) = Fin.last m :=
    Fin.ext (by simp [Fin.last])
  rw [hlast]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  exact widthSliceIntegral_one_eq_radialSliceIntegral (by linarith) (p k.castSucc)

/-- Polar-radial reduction in `ℝ` of the squared $L^2$ norm of a monomial `monomialFn p` over
`reinhardtDomain n a`. -/
theorem integral_norm_monomialFn_sq_reinhardtDomain {n : ℕ} (hn : 1 ≤ n) (a : ℝ)
    (p : Fin n → ℕ) :
    ∫ z in reinhardtDomain n a, ‖monomialFn p z‖ ^ 2 ∂(complexVolume n) =
      Real.pi ^ n *
        ∫ ρ in Ioi (0 : ℝ),
          (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val + 1 < n),
            radialSliceIntegral a (p k) ρ) *
            ρ ^ p ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  let G : ℝ → ℝ := fun ρ ↦
    (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val + 1 < n),
      radialSliceIntegral a (p k) ρ) *
      ρ ^ p ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hG_nn : ∀ᵐ ρ ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ G ρ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    exact mul_nonneg (Finset.prod_nonneg fun k _ ↦ radialSliceIntegral_nonneg a (p k) ρ)
      (pow_nonneg (le_of_lt hρ) _)
  have hG_meas : AEStronglyMeasurable G (volume.restrict (Ioi (0 : ℝ))) := by
    have hcont : ContinuousOn G (Ici 0) :=
      (continuousOn_prod_finset _ fun k _ ↦
        (continuousOn_widthSliceIntegral zero_lt_one (p k)).congr fun ρ hρ ↦ by
          have : 0 ≤ ρ := hρ
          exact (widthSliceIntegral_one_eq_radialSliceIntegral (by linarith) (p k)).symm).mul
        (continuousOn_id.pow _)
    exact (hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hf_meas : AEStronglyMeasurable (fun z ↦ ‖monomialFn p z‖ ^ 2)
      ((complexVolume n).restrict (reinhardtDomain n a)) :=
    (((differentiable_monomialFn p).continuous.norm).pow 2).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hf_meas,
    integral_eq_lintegral_of_nonneg_ae hG_nn hG_meas]
  have hlin := lintegral_enorm_monomialFn_sq_reinhardtDomain hn a p
  have henorm : ∫⁻ z in reinhardtDomain n a, ENNReal.ofReal (‖monomialFn p z‖ ^ 2)
      ∂(complexVolume n) =
      ∫⁻ z in reinhardtDomain n a, ‖monomialFn p z‖ₑ ^ 2 ∂(complexVolume n) := by
    refine lintegral_congr fun z ↦ ?_
    rw [← Real.eNorm_eq_ofReal (sq_nonneg _), eNorm_pow, eNorm_norm]
  rw [henorm, hlin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg Real.pi_nonneg n)]

/-! ### Part 2: Asymptotic Comparison and Monomial $L^2$ Integrability Criteria -/

/-- Power-law integrability threshold on `(1, ∞)` for the monomial radial exponent
`|p| - (n - 1)a`. -/
theorem integrableOn_Ioi_rpow_monomial_iff (n : ℕ) (a : ℝ) (p : Fin n → ℕ) :
    IntegrableOn (fun ρ : ℝ ↦ ρ ^ ((multiIndexNorm p : ℝ) - ((n : ℝ) - 1) * a)) (Ioi 1) volume ↔
      (multiIndexNorm p : ℝ) < ((n : ℝ) - 1) * a - 1 := by
  rw [integrableOn_Ioi_rpow_iff zero_lt_one]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma widthSliceIntegral_bounds_of_large {a c ρ : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hρ1 : 1 ≤ ρ) (hρc : 2 * c ≤ ρ) (q : ℕ) :
    (2 * c / ((2 : ℝ) ^ a * (2 : ℝ) ^ q)) * ρ ^ ((q : ℝ) - a) ≤ widthSliceIntegral a c q ρ ∧
      widthSliceIntegral a c q ρ ≤ (2 * c * (3 / 2 : ℝ) ^ q) * ρ ^ ((q : ℝ) - a) := by
  let δ : ℝ := c / (ρ + 1) ^ a
  have hρ_pos : 0 < ρ := by linarith
  have h1_lt : (1 : ℝ) < (ρ + 1) ^ a := Real.one_lt_rpow (by linarith) ha
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt_c : δ < c := by
    dsimp [δ]
    exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  have hδ_lt_half : δ < ρ / 2 := by linarith
  have hlow_pos : ρ / 2 < ρ - δ := by linarith
  have hhigh_lt : ρ + δ < 3 * ρ / 2 := by linarith
  have hset : widthSliceSet a c ρ = Ioo (ρ - δ) (ρ + δ) := by
    rw [widthSliceSet_eq_Ioo (δ := δ) rfl, max_eq_right (by linarith)]
  have hint_Ioo : IntegrableOn (fun r : ℝ ↦ r ^ q) (Ioo (ρ - δ) (ρ + δ)) volume := by
    rw [← hset]
    exact integrableOn_pow_widthSliceSet a c q ρ
  have hvol_Ioo : volume.real (Ioo (ρ - δ) (ρ + δ)) = 2 * δ := by
    rw [Real.volume_real_Ioo_of_le (by linarith)]
    ring
  have hpow_low : ∫ r in Ioo (ρ - δ) (ρ + δ), (ρ / 2) ^ q ≤ widthSliceIntegral a c q ρ := by
    rw [widthSliceIntegral, hset]
    exact setIntegral_mono_on (integrableOn_const (by simp)) hint_Ioo measurableSet_Ioo
      fun r hr ↦ pow_le_pow_left₀ (by positivity) (hlow_pos.trans hr.1).le q
  have hpow_high : widthSliceIntegral a c q ρ ≤
      ∫ r in Ioo (ρ - δ) (ρ + δ), (3 * ρ / 2) ^ q := by
    rw [widthSliceIntegral, hset]
    exact setIntegral_mono_on hint_Ioo (integrableOn_const (by simp)) measurableSet_Ioo
      fun r hr ↦ pow_le_pow_left₀ (by linarith [hr.1]) (hr.2.trans hhigh_lt).le q
  rw [setIntegral_const, smul_eq_mul, hvol_Ioo] at hpow_low hpow_high
  have hrpow_upper : (ρ + 1) ^ a ≤ (2 : ℝ) ^ a * ρ ^ a := by
    calc (ρ + 1) ^ a ≤ (2 * ρ) ^ a := Real.rpow_le_rpow (by positivity) (by linarith) ha.le
      _ = (2 : ℝ) ^ a * ρ ^ a := Real.mul_rpow zero_le_two hρ_pos.le
  have hrpow_lower : ρ ^ a ≤ (ρ + 1) ^ a :=
    Real.rpow_le_rpow hρ_pos.le (by linarith) ha.le
  have hδ_ge : (c / (2 : ℝ) ^ a) * ρ ^ (-a) ≤ δ := by
    dsimp [δ]
    have hl : (c / (2 : ℝ) ^ a) * ρ ^ (-a) = c / ((2 : ℝ) ^ a * ρ ^ a) := by
      rw [Real.rpow_neg hρ_pos.le]
      ring
    rw [hl]
    exact div_le_div_of_nonneg_left hc.le (by positivity) hrpow_upper
  have hδ_le : δ ≤ c * ρ ^ (-a) := by
    dsimp [δ]
    rw [Real.rpow_neg hρ_pos.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hc.le (by positivity) hrpow_lower
  have hρ_split : ρ ^ (-a) * ρ ^ (q : ℝ) = ρ ^ ((q : ℝ) - a) := by
    rw [← Real.rpow_add hρ_pos]
    ring_nf
  constructor
  · calc (2 * c / ((2 : ℝ) ^ a * (2 : ℝ) ^ q)) * ρ ^ ((q : ℝ) - a)
        = 2 * ((c / (2 : ℝ) ^ a) * ρ ^ (-a)) * ((ρ / 2) ^ q) := by
            rw [div_pow, ← Real.rpow_natCast ρ q, ← hρ_split]
            ring
      _ ≤ 2 * δ * (ρ / 2) ^ q := by
            gcongr
      _ ≤ widthSliceIntegral a c q ρ := hpow_low
  · calc widthSliceIntegral a c q ρ
        ≤ 2 * δ * (3 * ρ / 2) ^ q := hpow_high
      _ ≤ 2 * (c * ρ ^ (-a)) * ((3 / 2 : ℝ) ^ q * ρ ^ (q : ℝ)) := by
            have h32 : (3 * ρ / 2) ^ q = (3 / 2 : ℝ) ^ q * ρ ^ (q : ℝ) := by
              rw [Real.rpow_natCast, ← mul_pow]
              ring_nf
            rw [h32]
            gcongr
      _ = (2 * c * (3 / 2 : ℝ) ^ q) * ρ ^ ((q : ℝ) - a) := by
            rw [← hρ_split]
            ring

private lemma prod_rpow_eq_rpow_sum {ι : Type*} (s : Finset ι) {ρ : ℝ} (hρ : 0 < ρ)
    (f : ι → ℝ) :
    (∏ i ∈ s, ρ ^ f i) = ρ ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Real.rpow_add hρ, ih]

private lemma integrableOn_widthSlice_prod_iff {m : ℕ} {a c : ℝ} (ha : 0 < a)
    (hc : 0 < c) (p : Fin (m + 1) → ℕ) :
    IntegrableOn
        (fun ρ : ℝ ↦
          (∏ k : Fin m, widthSliceIntegral a c (p k.castSucc) ρ) * ρ ^ p (Fin.last m))
        (Ioi (0 : ℝ)) volume ↔
      (multiIndexNorm p : ℝ) < ((m : ℝ)) * a - 1 := by
  let G : ℝ → ℝ := fun ρ ↦
    (∏ k : Fin m, widthSliceIntegral a c (p k.castSucc) ρ) * ρ ^ p (Fin.last m)
  let M : ℝ := max 1 (2 * c)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hunion : Ioi (0 : ℝ) = Ioc 0 M ∪ Ioi M := (Ioc_union_Ioi_eq_Ioi hM_pos.le).symm
  have hG_cont : ContinuousOn G (Ici 0) :=
    (continuousOn_prod_finset Finset.univ fun k _ ↦
      continuousOn_widthSliceIntegral hc (p k.castSucc)).mul
      (continuousOn_id.pow (p (Fin.last m)))
  have hint_bdd : IntegrableOn G (Ioc 0 M) volume :=
    ((hG_cont.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  change IntegrableOn G (Ioi (0 : ℝ)) volume ↔ _
  rw [hunion, integrableOn_union, and_iff_right hint_bdd]
  let s_exp : ℝ := (multiIndexNorm p : ℝ) - (m : ℝ) * a
  let C_low : ℝ := ∏ k : Fin m, (2 * c / ((2 : ℝ) ^ a * (2 : ℝ) ^ (p k.castSucc)))
  let C_high : ℝ := ∏ k : Fin m, (2 * c * (3 / 2 : ℝ) ^ (p k.castSucc))
  have hC_low_pos : 0 < C_low :=
    Finset.prod_pos fun k _ ↦ by positivity
  have hexp_ident : ∀ {ρ : ℝ}, 0 < ρ →
      (∏ k : Fin m, ρ ^ ((p k.castSucc : ℝ) - a)) * ρ ^ p (Fin.last m) = ρ ^ s_exp := by
    intro ρ hρ
    rw [prod_rpow_eq_rpow_sum Finset.univ hρ, ← Real.rpow_natCast ρ (p (Fin.last m)),
      ← Real.rpow_add hρ]
    congr 1
    have hp_sum : (multiIndexNorm p : ℝ) =
        (∑ k : Fin m, (p k.castSucc : ℝ)) + (p (Fin.last m) : ℝ) := by
      rw [multiIndexNorm_def, Fin.sum_univ_castSucc]
      push_cast
      rfl
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [s_exp]
    linarith
  have hG_bounds : ∀ ρ ∈ Ioi M,
      C_low * ρ ^ s_exp ≤ G ρ ∧ G ρ ≤ C_high * ρ ^ s_exp := by
    intro ρ hρ
    have hρ1 : 1 ≤ ρ := (le_max_left 1 (2 * c)).trans (le_of_lt hρ)
    have hρc : 2 * c ≤ ρ := (le_max_right 1 (2 * c)).trans (le_of_lt hρ)
    have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ1
    have hb := fun k : Fin m ↦ widthSliceIntegral_bounds_of_large ha hc hρ1 hρc (p k.castSucc)
    have hprod_low :
        (∏ k : Fin m, (2 * c / ((2 : ℝ) ^ a * (2 : ℝ) ^ (p k.castSucc))) *
          ρ ^ ((p k.castSucc : ℝ) - a)) ≤
          ∏ k : Fin m, widthSliceIntegral a c (p k.castSucc) ρ :=
      Finset.prod_le_prod₀ (fun k _ ↦ by positivity) fun k _ ↦ (hb k).1
    have hprod_high :
        (∏ k : Fin m, widthSliceIntegral a c (p k.castSucc) ρ) ≤
          ∏ k : Fin m, (2 * c * (3 / 2 : ℝ) ^ (p k.castSucc)) *
            ρ ^ ((p k.castSucc : ℝ) - a) :=
      Finset.prod_le_prod₀ (fun k _ ↦ widthSliceIntegral_nonneg a c _ ρ) fun k _ ↦ (hb k).2
    rw [Finset.prod_mul_distrib] at hprod_low hprod_high
    constructor
    · calc C_low * ρ ^ s_exp
          = (C_low * ∏ k : Fin m, ρ ^ ((p k.castSucc : ℝ) - a)) * ρ ^ p (Fin.last m) := by
              rw [mul_assoc, hexp_ident hρ_pos]
        _ ≤ G ρ := mul_le_mul_of_nonneg_right hprod_low (pow_nonneg hρ_pos.le _)
    · calc G ρ
          ≤ (C_high * ∏ k : Fin m, ρ ^ ((p k.castSucc : ℝ) - a)) * ρ ^ p (Fin.last m) :=
              mul_le_mul_of_nonneg_right hprod_high (pow_nonneg hρ_pos.le _)
        _ = C_high * ρ ^ s_exp := by
              rw [mul_assoc, hexp_ident hρ_pos]
  rw [show ((multiIndexNorm p : ℝ) < (m : ℝ) * a - 1) ↔ s_exp < -1 by
    dsimp [s_exp]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    ← integrableOn_Ioi_rpow_iff hM_pos]
  constructor
  · intro hG_int
    have hlow_int : IntegrableOn (fun ρ : ℝ ↦ C_low * ρ ^ s_exp) (Ioi M) volume := by
      refine hG_int.mono' ?_ ?_
      · exact ((continuousOn_id.rpow_const fun ρ hρ ↦ Or.inl (hM_pos.trans hρ).ne').const_smul
          C_low).aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
        have hρ_pos : 0 < ρ := hM_pos.trans hρ
        rw [Real.norm_of_nonneg (by positivity)]
        exact (hG_bounds ρ hρ).1
    exact (hlow_int.const_mul C_low⁻¹).congr
      (Eventually.of_forall fun ρ ↦ inv_mul_cancel_left₀ hC_low_pos.ne' (ρ ^ s_exp))
  · intro hrpow_int
    refine (hrpow_int.const_mul C_high).mono' ?_ ?_
    · exact (hG_cont.mono (Ioi_subset_Ici hM_pos.le)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
      have hG_nn : 0 ≤ G ρ := mul_nonneg
        (Finset.prod_nonneg fun k _ ↦ widthSliceIntegral_nonneg a c _ ρ)
        (pow_nonneg (hM_pos.trans hρ).le _)
      rw [Real.norm_of_nonneg hG_nn]
      exact (hG_bounds ρ hρ).2

private lemma memLp_monomialFn_widthReinhardt_iff {n : ℕ} (hn : 2 ≤ n) {a c : ℝ} (ha : 0 < a)
    (hc : 0 < c) (p : Fin n → ℕ) :
    MemLp (monomialFn p) 2 ((complexVolume n).restrict (widthReinhardtDomain n a c)) ↔
      (multiIndexNorm p : ℝ) < ((n : ℝ) - 1) * a - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (Nat.one_le_of_lt hn)).symm⟩
  rw [memLp_monomialFn_widthReinhardt_succ_iff hc p, integrableOn_widthSlice_prod_iff ha hc p]
  have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  rw [hcast]

/-- Square-integrability of `monomialFn p` on `reinhardtDomain n a` (`2 ≤ n`, `0 < a`) is
equivalent to integrability of `ρ ↦ ρ ^ (|p| - (n - 1)a)` on `(1, ∞)`. -/
theorem memLp_monomialFn_reinhardtDomain_iff_integrableOn_Ioi_rpow {n : ℕ} (hn : 2 ≤ n)
    {a : ℝ} (ha : 0 < a) (p : Fin n → ℕ) :
    MemLp (monomialFn p) 2 ((complexVolume n).restrict (reinhardtDomain n a)) ↔
      IntegrableOn (fun ρ : ℝ ↦ ρ ^ ((multiIndexNorm p : ℝ) - ((n : ℝ) - 1) * a)) (Ioi 1)
        volume := by
  rw [integrableOn_Ioi_rpow_monomial_iff]
  exact memLp_monomialFn_widthReinhardt_iff hn ha zero_lt_one p

/-- Monomial $L^2$ criterion on `reinhardtDomain n a`: for `2 ≤ n` and `0 < a`, `monomialFn p`
belongs to $L^2(D(a))$ if and only if $|p| < (n - 1)a - 1$. -/
theorem memLp_monomialFn_reinhardtDomain_iff {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a)
    (p : Fin n → ℕ) :
    MemLp (monomialFn p) 2 ((complexVolume n).restrict (reinhardtDomain n a)) ↔
      (multiIndexNorm p : ℝ) < ((n : ℝ) - 1) * a - 1 := by
  exact memLp_monomialFn_widthReinhardt_iff hn ha zero_lt_one p

/-- Monomial $L^2$ criterion on `fattenedReinhardtDomain n a`: for `2 ≤ n` and `0 < a`,
`monomialFn p` belongs to $L^2(\tilde{D}(a))$ if and only if $|p| < (n - 1)a - 1$. -/
theorem memLp_monomialFn_fattenedReinhardtDomain_iff {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a)
    (p : Fin n → ℕ) :
    MemLp (monomialFn p) 2 ((complexVolume n).restrict (fattenedReinhardtDomain n a)) ↔
      (multiIndexNorm p : ℝ) < ((n : ℝ) - 1) * a - 1 := by
  exact memLp_monomialFn_widthReinhardt_iff hn ha zero_lt_two p

/-- Monomial $L^2$ criterion on `smoothReinhardtDomain n a`: for `2 ≤ n` and `0 < a`,
`monomialFn p` belongs to $L^2(\Omega(a))$ if and only if $|p| < (n - 1)a - 1$. -/
theorem memLp_monomialFn_smoothReinhardtDomain_iff {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a)
    (p : Fin n → ℕ) :
    MemLp (monomialFn p) 2 ((complexVolume n).restrict (smoothReinhardtDomain n a)) ↔
      (multiIndexNorm p : ℝ) < ((n : ℝ) - 1) * a - 1 := by
  constructor
  · intro hm
    exact (memLp_monomialFn_reinhardtDomain_iff hn ha p).mp
      (hm.mono_measure (Measure.restrict_mono
        (reinhardtDomain_subset_smoothReinhardtDomain n a) le_rfl))
  · intro hp
    exact ((memLp_monomialFn_fattenedReinhardtDomain_iff hn ha p).mpr hp).mono_measure
      (Measure.restrict_mono (smoothReinhardtDomain_subset_fattenedReinhardtDomain n a) le_rfl)

private lemma pos_of_one_div_lt {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 1 / ((n : ℝ) - 1) < a) :
    0 < a ∧ 0 < ((n : ℝ) - 1) * a - 1 := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have ha0 : 0 < a := (one_div_pos.mpr hn1).trans ha
  have hmul : 1 < ((n : ℝ) - 1) * a := by
    have := (div_lt_iff₀ hn1).mp ha
    linarith
  exact ⟨ha0, by linarith⟩

private lemma measure_lt_top_of_memLp_monomialFn_zero {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hm : MemLp (monomialFn 0) 2 ((complexVolume n).restrict Ω)) :
    complexVolume n Ω < ⊤ := by
  have hint : Integrable (fun z ↦ ‖monomialFn 0 z‖ ^ 2) ((complexVolume n).restrict Ω) :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hfin := hasFiniteIntegral_iff_eNorm.mp hint.hasFiniteIntegral
  simp only [monomialFn_zero, norm_one, one_pow, eNorm_one, lintegral_one,
    Measure.restrict_apply_univ] at hfin
  exact hfin

/-- For `2 ≤ n` and `1 / ((n : ℝ) - 1) < a`, `reinhardtDomain n a` has finite Lebesgue measure. -/
theorem measure_reinhardtDomain_lt_top {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : 1 / ((n : ℝ) - 1) < a) :
    complexVolume n (reinhardtDomain n a) < ⊤ := by
  obtain ⟨ha0, hgt⟩ := pos_of_one_div_lt hn ha
  refine measure_lt_top_of_memLp_monomialFn_zero ?_
  rw [memLp_monomialFn_reinhardtDomain_iff hn ha0 0, multiIndexNorm_zero, Nat.cast_zero]
  exact hgt

/-- For `2 ≤ n` and `1 / ((n : ℝ) - 1) < a`, `reinhardtDomain n a` has strictly positive real
Lebesgue volume. -/
theorem measureReal_reinhardtDomain_pos {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : 1 / ((n : ℝ) - 1) < a) :
    0 < (complexVolume n).real (reinhardtDomain n a) := by
  exact ENNReal.toReal_pos
    ((isOpen_reinhardtDomain n a).measure_pos (complexVolume n)
      ⟨0, zero_mem_reinhardtDomain n a⟩).ne'
    (measure_reinhardtDomain_lt_top hn ha).ne

/-- For `2 ≤ n` and `1 / ((n : ℝ) - 1) < a`, `smoothReinhardtDomain n a` has finite Lebesgue
measure. -/
theorem measure_smoothReinhardtDomain_lt_top {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : 1 / ((n : ℝ) - 1) < a) :
    complexVolume n (smoothReinhardtDomain n a) < ⊤ := by
  obtain ⟨ha0, hgt⟩ := pos_of_one_div_lt hn ha
  refine measure_lt_top_of_memLp_monomialFn_zero ?_
  rw [memLp_monomialFn_smoothReinhardtDomain_iff hn ha0 0, multiIndexNorm_zero, Nat.cast_zero]
  exact hgt

/-- For `2 ≤ n` and `1 / ((n : ℝ) - 1) < a`, `smoothReinhardtDomain n a` has strictly positive real
Lebesgue volume. -/
theorem measureReal_smoothReinhardtDomain_pos {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : 1 / ((n : ℝ) - 1) < a) :
    0 < (complexVolume n).real (smoothReinhardtDomain n a) := by
  exact ENNReal.toReal_pos
    ((isOpen_smoothReinhardtDomain n a).measure_pos (complexVolume n)
      ⟨0, zero_mem_smoothReinhardtDomain n a⟩).ne'
    (measure_smoothReinhardtDomain_lt_top hn ha).ne

/-! ### Part 3: Bergman Space Spanning and Exact Dimension Formulas -/

private lemma coe_bergmanSpace_of_eq_toLp {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hm : MemLp f 2 ((complexVolume n).restrict Ω)) :
    (Complex.BergmanSpace.of f hf hm : Lp ℂ 2 ((complexVolume n).restrict Ω)) = hm.toLp f :=
  Lp.ext_iff.mpr ((Complex.BergmanSpace.coeFn_of f hf hm).trans hm.coeFn_toLp.symm)

private lemma exists_finset_memLp_monomialFn {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {b : ℝ}
    (hiff : ∀ p : Fin n → ℕ,
      MemLp (monomialFn p) 2 ((complexVolume n).restrict Ω) ↔ (multiIndexNorm p : ℝ) < b) :
    ∃ S : Finset (Fin n → ℕ),
      (∀ p : Fin n → ℕ, p ∈ S ↔ (multiIndexNorm p : ℝ) < b) ∧
      (∀ p : Fin n → ℕ, MemLp (monomialFn p) 2 ((complexVolume n).restrict Ω) ↔ p ∈ S) := by
  classical
  let S : Finset (Fin n → ℕ) :=
    (multiIndicesLe n ⌈b⌉₊).filter fun p ↦ (multiIndexNorm p : ℝ) < b
  have hS_lt : ∀ p : Fin n → ℕ, p ∈ S ↔ (multiIndexNorm p : ℝ) < b := by
    intro p
    simp only [S, Finset.mem_filter, mem_multiIndicesLe_iff]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    exact Nat.cast_le.mp (h.le.trans (Nat.le_ceil b))
  exact ⟨S, hS_lt, fun p ↦ (hiff p).trans (hS_lt p).symm⟩

private lemma bergmanSpace_eq_span_of_threshold {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω) (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω)
    (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω)) {b : ℝ}
    (hiff : ∀ p : Fin n → ℕ,
      MemLp (monomialFn p) 2 ((complexVolume n).restrict Ω) ↔ (multiIndexNorm p : ℝ) < b) :
    Complex.bergmanSpace (complexVolume n) Ω =
      Submodule.span ℂ
        {u : Lp ℂ 2 ((complexVolume n).restrict Ω) |
          ∃ (p : Fin n → ℕ) (hm : MemLp (monomialFn p) 2 ((complexVolume n).restrict Ω)),
            (multiIndexNorm p : ℝ) < b ∧ u = hm.toLp (monomialFn p)} := by
  obtain ⟨S, hS_lt, hS⟩ := exists_finset_memLp_monomialFn hiff
  rw [bergmanSpace_eq_span_of_memLp_iff hΩ hconn h0 hR hS]
  congr 1
  ext u
  simp only [mem_image, mem_univ, true_and, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨p, hpS⟩, rfl⟩
    refine ⟨p, (hS p).mpr hpS, (hS_lt p).mp hpS, ?_⟩
    exact coe_bergmanSpace_of_eq_toLp (differentiable_monomialFn p).differentiableOn
      ((hS p).mpr hpS)
  · rintro ⟨p, hm, hp_lt, rfl⟩
    have hpS : p ∈ S := (hS_lt p).mpr hp_lt
    refine ⟨⟨p, hpS⟩, ?_⟩
    exact coe_bergmanSpace_of_eq_toLp (differentiable_monomialFn p).differentiableOn hm

/-- For `2 ≤ n` and `1 / ((n : ℝ) - 1) < a`, the Bergman space of `reinhardtDomain n a` equals the
`ℂ`-linear span of the monomials `monomialFn p` with `|p| < (n - 1)a - 1`. -/
theorem bergmanSpace_reinhardtDomain_eq_span {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : 1 / ((n : ℝ) - 1) < a) :
    Complex.bergmanSpace (complexVolume n) (reinhardtDomain n a) =
      Submodule.span ℂ
        {u : Lp ℂ 2 ((complexVolume n).restrict (reinhardtDomain n a)) |
          ∃ (p : Fin n → ℕ)
            (hm : MemLp (monomialFn p) 2 ((complexVolume n).restrict (reinhardtDomain n a))),
            (multiIndexNorm p : ℝ) < ((n : ℝ) - 1) * a - 1 ∧
              u = hm.toLp (monomialFn p)} := by
  obtain ⟨ha0, _⟩ := pos_of_one_div_lt hn ha
  exact bergmanSpace_eq_span_of_threshold (isOpen_reinhardtDomain n a)
    (isConnected_reinhardtDomain n a) (zero_mem_reinhardtDomain n a)
    (isReinhardt_preimage_reinhardtDomain n a)
    (memLp_monomialFn_reinhardtDomain_iff hn ha0)

/-- For `2 ≤ n` and `1 / ((n : ℝ) - 1) < a`, the Bergman space of `smoothReinhardtDomain n a`
equals the `ℂ`-linear span of the monomials `monomialFn p` with `|p| < (n - 1)a - 1`. -/
theorem bergmanSpace_smoothReinhardtDomain_eq_span {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : 1 / ((n : ℝ) - 1) < a) :
    Complex.bergmanSpace (complexVolume n) (smoothReinhardtDomain n a) =
      Submodule.span ℂ
        {u : Lp ℂ 2 ((complexVolume n).restrict (smoothReinhardtDomain n a)) |
          ∃ (p : Fin n → ℕ)
            (hm : MemLp (monomialFn p) 2 ((complexVolume n).restrict (smoothReinhardtDomain n a))),
            (multiIndexNorm p : ℝ) < ((n : ℝ) - 1) * a - 1 ∧
              u = hm.toLp (monomialFn p)} := by
  obtain ⟨ha0, _⟩ := pos_of_one_div_lt hn ha
  exact bergmanSpace_eq_span_of_threshold (isOpen_smoothReinhardtDomain n a)
    (isConnected_smoothReinhardtDomain n a) (zero_mem_smoothReinhardtDomain n a)
    (isReinhardt_preimage_smoothReinhardtDomain n a)
    (memLp_monomialFn_smoothReinhardtDomain_iff hn ha0)

private lemma not_lt_threshold_of_le_one_div {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_le : a ≤ 1 / ((n : ℝ) - 1)) (p : Fin n → ℕ) :
    ¬ ((multiIndexNorm p : ℝ) < ((n : ℝ) - 1) * a - 1) := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hmul : ((n : ℝ) - 1) * a ≤ 1 := by
    have := (le_div_iff₀ hn1).mp ha_le
    linarith
  have hp0 : (0 : ℝ) ≤ multiIndexNorm p := Nat.cast_nonneg _
  linarith

/-- In the subcritical regime `0 < a ≤ 1 / (n - 1)` (`2 ≤ n`), the Bergman space of
`reinhardtDomain n a` is trivial (`⊥`). -/
theorem bergmanSpace_reinhardtDomain_eq_bot {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a)
    (ha_le : a ≤ 1 / ((n : ℝ) - 1)) :
    Complex.bergmanSpace (complexVolume n) (reinhardtDomain n a) = ⊥ := by
  exact bergmanSpace_eq_bot_of_not_memLp (isOpen_reinhardtDomain n a)
    (isConnected_reinhardtDomain n a) (zero_mem_reinhardtDomain n a)
    (isReinhardt_preimage_reinhardtDomain n a) fun p hm ↦
      not_lt_threshold_of_le_one_div hn ha_le p
        ((memLp_monomialFn_reinhardtDomain_iff hn ha p).mp hm)

/-- In the subcritical regime `0 < a ≤ 1 / (n - 1)` (`2 ≤ n`), the Bergman space of
`reinhardtDomain n a` has `ℂ`-dimension `0`. -/
theorem finrank_bergmanSpace_reinhardtDomain_eq_zero {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a)
    (ha_le : a ≤ 1 / ((n : ℝ) - 1)) :
    Module.finrank ℂ (Complex.bergmanSpace (complexVolume n) (reinhardtDomain n a)) = 0 := by
  exact finrank_bergmanSpace_eq_zero_of_not_memLp (isOpen_reinhardtDomain n a)
    (isConnected_reinhardtDomain n a) (zero_mem_reinhardtDomain n a)
    (isReinhardt_preimage_reinhardtDomain n a) fun p hm ↦
      not_lt_threshold_of_le_one_div hn ha_le p
        ((memLp_monomialFn_reinhardtDomain_iff hn ha p).mp hm)

/-- In the subcritical regime `0 < a ≤ 1 / (n - 1)` (`2 ≤ n`), the Bergman space of
`smoothReinhardtDomain n a` is trivial (`⊥`). -/
theorem bergmanSpace_smoothReinhardtDomain_eq_bot {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a)
    (ha_le : a ≤ 1 / ((n : ℝ) - 1)) :
    Complex.bergmanSpace (complexVolume n) (smoothReinhardtDomain n a) = ⊥ := by
  exact bergmanSpace_eq_bot_of_not_memLp (isOpen_smoothReinhardtDomain n a)
    (isConnected_smoothReinhardtDomain n a) (zero_mem_smoothReinhardtDomain n a)
    (isReinhardt_preimage_smoothReinhardtDomain n a) fun p hm ↦
      not_lt_threshold_of_le_one_div hn ha_le p
        ((memLp_monomialFn_smoothReinhardtDomain_iff hn ha p).mp hm)

/-- In the subcritical regime `0 < a ≤ 1 / (n - 1)` (`2 ≤ n`), the Bergman space of
`smoothReinhardtDomain n a` has `ℂ`-dimension `0`. -/
theorem finrank_bergmanSpace_smoothReinhardtDomain_eq_zero {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : 0 < a) (ha_le : a ≤ 1 / ((n : ℝ) - 1)) :
    Module.finrank ℂ (Complex.bergmanSpace (complexVolume n) (smoothReinhardtDomain n a)) = 0 := by
  exact finrank_bergmanSpace_eq_zero_of_not_memLp (isOpen_smoothReinhardtDomain n a)
    (isConnected_smoothReinhardtDomain n a) (zero_mem_smoothReinhardtDomain n a)
    (isReinhardt_preimage_smoothReinhardtDomain n a) fun p hm ↦
      not_lt_threshold_of_le_one_div hn ha_le p
        ((memLp_monomialFn_smoothReinhardtDomain_iff hn ha p).mp hm)

/-- For every `2 ≤ n` and `0 < a`, `Complex.bergmanSpace (complexVolume n) (reinhardtDomain n a)`
is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_bergmanSpace_reinhardtDomain {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : 0 < a) :
    FiniteDimensional ℂ (Complex.bergmanSpace (complexVolume n) (reinhardtDomain n a)) := by
  obtain ⟨S, _, hS⟩ :=
    exists_finset_memLp_monomialFn (memLp_monomialFn_reinhardtDomain_iff hn ha)
  exact finiteDimensional_bergmanSpace_of_memLp_iff (isOpen_reinhardtDomain n a)
    (isConnected_reinhardtDomain n a) (zero_mem_reinhardtDomain n a)
    (isReinhardt_preimage_reinhardtDomain n a) hS

/-- For every `2 ≤ n` and `0 < a`,
`Complex.bergmanSpace (complexVolume n) (smoothReinhardtDomain n a)` is finite-dimensional over
`ℂ`. -/
theorem finiteDimensional_bergmanSpace_smoothReinhardtDomain {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : 0 < a) :
    FiniteDimensional ℂ (Complex.bergmanSpace (complexVolume n) (smoothReinhardtDomain n a)) := by
  obtain ⟨S, _, hS⟩ :=
    exists_finset_memLp_monomialFn (memLp_monomialFn_smoothReinhardtDomain_iff hn ha)
  exact finiteDimensional_bergmanSpace_of_memLp_iff (isOpen_smoothReinhardtDomain n a)
    (isConnected_smoothReinhardtDomain n a) (zero_mem_smoothReinhardtDomain n a)
    (isReinhardt_preimage_smoothReinhardtDomain n a) hS

private lemma multiIndexNorm_lt_iff_le_of_band {n k : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : ((k : ℝ) + 1) / ((n : ℝ) - 1) < a)
    (ha_high : a ≤ ((k : ℝ) + 2) / ((n : ℝ) - 1)) :
    0 < a ∧ ∀ p : Fin n → ℕ,
      ((multiIndexNorm p : ℝ) < ((n : ℝ) - 1) * a - 1 ↔ multiIndexNorm p ≤ k) := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hk_pos : 0 < ((k : ℝ) + 1) / ((n : ℝ) - 1) := by positivity
  have ha0 : 0 < a := hk_pos.trans ha_low
  have hmul_low : (k : ℝ) + 1 < ((n : ℝ) - 1) * a := by
    have := (div_lt_iff₀ hn1).mp ha_low
    linarith
  have hmul_high : ((n : ℝ) - 1) * a ≤ (k : ℝ) + 2 := by
    have := (le_div_iff₀ hn1).mp ha_high
    linarith
  refine ⟨ha0, fun p ↦ ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩⟩
  · have hlt_succ : (multiIndexNorm p : ℝ) < ((k + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt_succ)
  · have hle_real : (multiIndexNorm p : ℝ) ≤ k := Nat.cast_le.mpr hle
    linarith

/-- For `2 ≤ n` and `(k + 1) / (n - 1) < a ≤ (k + 2) / (n - 1)`, the Bergman space of
`reinhardtDomain n a` has exact `ℂ`-dimension `Nat.choose (n + k) k`. -/
theorem finrank_bergmanSpace_reinhardtDomain_eq_choose {n k : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : ((k : ℝ) + 1) / ((n : ℝ) - 1) < a)
    (ha_high : a ≤ ((k : ℝ) + 2) / ((n : ℝ) - 1)) :
    Module.finrank ℂ (Complex.bergmanSpace (complexVolume n) (reinhardtDomain n a)) =
      Nat.choose (n + k) k := by
  obtain ⟨ha0, hband⟩ := multiIndexNorm_lt_iff_le_of_band hn ha_low ha_high
  have hS : ∀ p : Fin n → ℕ,
      MemLp (monomialFn p) 2 ((complexVolume n).restrict (reinhardtDomain n a)) ↔
        p ∈ multiIndicesLe n k :=
    fun p ↦ (memLp_monomialFn_reinhardtDomain_iff hn ha0 p).trans
      ((hband p).trans mem_multiIndicesLe_iff.symm)
  rw [finrank_bergmanSpace_of_memLp_iff (isOpen_reinhardtDomain n a)
    (isConnected_reinhardtDomain n a) (zero_mem_reinhardtDomain n a)
    (isReinhardt_preimage_reinhardtDomain n a) hS, card_multiIndices_le]

/-- For `2 ≤ n` and `(k + 1) / (n - 1) < a ≤ (k + 2) / (n - 1)`, the Bergman space of
`smoothReinhardtDomain n a` has exact `ℂ`-dimension `Nat.choose (n + k) k`. -/
theorem finrank_bergmanSpace_smoothReinhardtDomain_eq_choose {n k : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : ((k : ℝ) + 1) / ((n : ℝ) - 1) < a)
    (ha_high : a ≤ ((k : ℝ) + 2) / ((n : ℝ) - 1)) :
    Module.finrank ℂ (Complex.bergmanSpace (complexVolume n) (smoothReinhardtDomain n a)) =
      Nat.choose (n + k) k := by
  obtain ⟨ha0, hband⟩ := multiIndexNorm_lt_iff_le_of_band hn ha_low ha_high
  have hS : ∀ p : Fin n → ℕ,
      MemLp (monomialFn p) 2 ((complexVolume n).restrict (smoothReinhardtDomain n a)) ↔
        p ∈ multiIndicesLe n k :=
    fun p ↦ (memLp_monomialFn_smoothReinhardtDomain_iff hn ha0 p).trans
      ((hband p).trans mem_multiIndicesLe_iff.symm)
  rw [finrank_bergmanSpace_of_memLp_iff (isOpen_smoothReinhardtDomain n a)
    (isConnected_smoothReinhardtDomain n a) (zero_mem_smoothReinhardtDomain n a)
    (isReinhardt_preimage_smoothReinhardtDomain n a) hS, card_multiIndices_le]

/-! ### Part 4: Linear Polynomial Regime and Explicit Bergman Kernel Formula -/

private lemma one_div_lt_of_two_div_lt {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : 2 / ((n : ℝ) - 1) < a) :
    1 / ((n : ℝ) - 1) < a := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  exact (div_lt_div_of_pos_right one_lt_two hn1).trans ha

/-- For `2 ≤ n` and `2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`, `monomialFn p` belongs to
$L^2(D(a))$ if and only if `multiIndexNorm p ≤ 1`. -/
theorem memLp_monomialFn_reinhardtDomain_iff_le_one {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) (p : Fin n → ℕ) :
    MemLp (monomialFn p) 2 ((complexVolume n).restrict (reinhardtDomain n a)) ↔
      multiIndexNorm p ≤ 1 := by
  have hlow1 : ((1 : ℕ) + 1 : ℝ) / ((n : ℝ) - 1) < a := by norm_num; exact ha_low
  have hhigh1 : a ≤ ((1 : ℕ) + 2 : ℝ) / ((n : ℝ) - 1) := by norm_num; exact ha_high
  obtain ⟨ha0, hband⟩ := multiIndexNorm_lt_iff_le_of_band hn hlow1 hhigh1
  exact (memLp_monomialFn_reinhardtDomain_iff hn ha0 p).trans (hband p)

/-- Every constant function `z ↦ c` belongs to $L^2(D(a))$ when `2 ≤ n` and
`1 / ((n : ℝ) - 1) < a`. -/
theorem memLp_const_reinhardtDomain {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : 1 / ((n : ℝ) - 1) < a) (c : ℂ) :
    MemLp (fun _ : EuclideanSpace ℂ (Fin n) ↦ c) 2
      ((complexVolume n).restrict (reinhardtDomain n a)) := by
  have : IsFiniteMeasure ((complexVolume n).restrict (reinhardtDomain n a)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_reinhardtDomain_lt_top hn ha⟩
  exact memLp_const c

/-- Every coordinate projection `z ↦ z j` belongs to $L^2(D(a))$ when `2 ≤ n` and
`2 / ((n : ℝ) - 1) < a`. -/
theorem memLp_coord_reinhardtDomain {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : 2 / ((n : ℝ) - 1) < a) (j : Fin n) :
    MemLp (fun z : EuclideanSpace ℂ (Fin n) ↦ z j) 2
      ((complexVolume n).restrict (reinhardtDomain n a)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have ha0 : 0 < a := (by positivity : 0 < 2 / ((n : ℝ) - 1)).trans ha
  have hmul : 2 < ((n : ℝ) - 1) * a := by
    have := (div_lt_iff₀ hn1).mp ha
    linarith
  have hm : MemLp (monomialFn (Pi.single j 1)) 2
      ((complexVolume n).restrict (reinhardtDomain n a)) := by
    rw [memLp_monomialFn_reinhardtDomain_iff hn ha0 (Pi.single j 1), multiIndexNorm_single,
      Nat.cast_one]
    linarith
  refine hm.ae_eq (Eventually.of_forall fun z ↦ ?_)
  rw [monomialFn_single, pow_one]

/-- When `2 ≤ n` and `2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`, the Bergman space of
`reinhardtDomain n a` equals the `ℂ`-linear span of `{1, z_1, \dots, z_n}` in $L^2(D(a))$. -/
theorem bergmanSpace_reinhardtDomain_eq_linear_span {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) :
    Complex.bergmanSpace (complexVolume n) (reinhardtDomain n a) =
      Submodule.span ℂ
        ({u : Lp ℂ 2 ((complexVolume n).restrict (reinhardtDomain n a)) |
            ∃ hm : MemLp (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ)) 2
              ((complexVolume n).restrict (reinhardtDomain n a)),
              u = hm.toLp (fun _ ↦ 1)} ∪
          {u : Lp ℂ 2 ((complexVolume n).restrict (reinhardtDomain n a)) |
            ∃ (j : Fin n) (hm : MemLp (fun z : EuclideanSpace ℂ (Fin n) ↦ z j) 2
              ((complexVolume n).restrict (reinhardtDomain n a))),
              u = hm.toLp (fun z ↦ z j)}) := by
  let μΩ := (complexVolume n).restrict (reinhardtDomain n a)
  have hS : ∀ p : Fin n → ℕ, MemLp (monomialFn p) 2 μΩ ↔ p ∈ multiIndicesLe n 1 :=
    fun p ↦ (memLp_monomialFn_reinhardtDomain_iff_le_one hn ha_low ha_high p).trans
      mem_multiIndicesLe_iff.symm
  rw [bergmanSpace_eq_span_of_memLp_iff (isOpen_reinhardtDomain n a)
    (isConnected_reinhardtDomain n a) (zero_mem_reinhardtDomain n a)
    (isReinhardt_preimage_reinhardtDomain n a) hS]
  congr 1
  ext u
  simp only [mem_image, mem_univ, true_and, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨p, hpS⟩, rfl⟩
    rw [coe_bergmanSpace_of_eq_toLp]
    rcases multiIndexNorm_le_one_iff.mp (mem_multiIndicesLe_iff.mp hpS) with rfl | ⟨j, rfl⟩
    · left
      have hm1 : MemLp (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ)) 2 μΩ :=
        memLp_const_reinhardtDomain hn (one_div_lt_of_two_div_lt hn ha_low) 1
      refine ⟨hm1, Lp.ext_iff.mpr ?_⟩
      filter_upwards [((hS 0).mpr hpS).coeFn_toLp, hm1.coeFn_toLp] with z hz1 hz2
      rw [hz1, hz2, monomialFn_zero]
    · right
      have hmj : MemLp (fun z : EuclideanSpace ℂ (Fin n) ↦ z j) 2 μΩ :=
        memLp_coord_reinhardtDomain hn ha_low j
      refine ⟨j, hmj, Lp.ext_iff.mpr ?_⟩
      filter_upwards [((hS (Pi.single j 1)).mpr hpS).coeFn_toLp, hmj.coeFn_toLp] with z hz1 hz2
      rw [hz1, hz2, monomialFn_single, pow_one]
  · rintro (⟨hm1, rfl⟩ | ⟨j, hmj, rfl⟩)
    · have hp0 : (0 : Fin n → ℕ) ∈ multiIndicesLe n 1 := by simp
      refine ⟨⟨0, hp0⟩, ?_⟩
      rw [coe_bergmanSpace_of_eq_toLp]
      refine Lp.ext_iff.mpr ?_
      filter_upwards [((hS 0).mpr hp0).coeFn_toLp, hm1.coeFn_toLp] with z hz1 hz2
      rw [hz1, hz2, monomialFn_zero]
    · have hpj : (Pi.single j 1 : Fin n → ℕ) ∈ multiIndicesLe n 1 := by simp
      refine ⟨⟨Pi.single j 1, hpj⟩, ?_⟩
      rw [coe_bergmanSpace_of_eq_toLp]
      refine Lp.ext_iff.mpr ?_
      filter_upwards [((hS (Pi.single j 1)).mpr hpj).coeFn_toLp, hmj.coeFn_toLp] with z hz1 hz2
      rw [hz1, hz2, monomialFn_single, pow_one]

/-- When `2 ≤ n` and `2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`, the Bergman space of
`reinhardtDomain n a` has exact `ℂ`-dimension `n + 1`. -/
theorem finrank_bergmanSpace_reinhardtDomain_eq_succ {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) :
    Module.finrank ℂ (Complex.bergmanSpace (complexVolume n) (reinhardtDomain n a)) = n + 1 := by
  have hlow1 : ((1 : ℕ) + 1 : ℝ) / ((n : ℝ) - 1) < a := by norm_num; exact ha_low
  have hhigh1 : a ≤ ((1 : ℕ) + 2 : ℝ) / ((n : ℝ) - 1) := by norm_num; exact ha_high
  rw [finrank_bergmanSpace_reinhardtDomain_eq_choose hn hlow1 hhigh1, Nat.choose_one_right]

/-- Constant-term Bergman kernel coefficient $c_0 = \mathrm{vol}(D(a))^{-1}$ of
`reinhardtDomain n a`. -/
noncomputable def bergmanConstCoeff (n : ℕ) (a : ℝ) : ℝ :=
  ((complexVolume n).real (reinhardtDomain n a))⁻¹

/-- Explicit unfolding of `bergmanConstCoeff`. -/
theorem bergmanConstCoeff_def (n : ℕ) (a : ℝ) :
    bergmanConstCoeff n a = ((complexVolume n).real (reinhardtDomain n a))⁻¹ := by
  rfl

/-- Coordinate Bergman kernel coefficient $c_k = (\int_{D(a)} |z_k|^2 \, dV(z))^{-1}$ of
`reinhardtDomain n a`. -/
noncomputable def bergmanCoordCoeff (n : ℕ) (a : ℝ) (k : Fin n) : ℝ :=
  (∫ z in reinhardtDomain n a, ‖z k‖ ^ 2 ∂(complexVolume n))⁻¹

/-- Explicit unfolding of `bergmanCoordCoeff`. -/
theorem bergmanCoordCoeff_def (n : ℕ) (a : ℝ) (k : Fin n) :
    bergmanCoordCoeff n a k = (∫ z in reinhardtDomain n a, ‖z k‖ ^ 2 ∂(complexVolume n))⁻¹ := by
  rfl

/-- Strict positivity `0 < bergmanConstCoeff n a` for `2 ≤ n` and `2 / ((n : ℝ) - 1) < a`. -/
theorem bergmanConstCoeff_pos {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 2 / ((n : ℝ) - 1) < a) :
    0 < bergmanConstCoeff n a := by
  rw [bergmanConstCoeff_def]
  exact inv_pos.mpr (measureReal_reinhardtDomain_pos hn (one_div_lt_of_two_div_lt hn ha))

/-- Strict positivity `0 < bergmanCoordCoeff n a k` for `2 ≤ n`, `2 / ((n : ℝ) - 1) < a`, and
`k : Fin n`. -/
theorem bergmanCoordCoeff_pos {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 2 / ((n : ℝ) - 1) < a)
    (k : Fin n) :
    0 < bergmanCoordCoeff n a k := by
  rw [bergmanCoordCoeff_def, inv_pos]
  have hm : MemLp (monomialFn (Pi.single k 1)) 2
      ((complexVolume n).restrict (reinhardtDomain n a)) :=
    (memLp_coord_reinhardtDomain hn ha k).ae_eq (Eventually.of_forall fun z ↦ by
      rw [monomialFn_single, pow_one])
  have hpos := integral_norm_monomialFn_sq_pos (isOpen_reinhardtDomain n a)
    ⟨0, zero_mem_reinhardtDomain n a⟩ hm
  have heq : (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖monomialFn (Pi.single k 1) z‖ ^ 2) =
      fun z ↦ ‖z k‖ ^ 2 := by
    ext z
    rw [monomialFn_single, pow_one]
  rwa [heq] at hpos

/-- Explicit off-diagonal Bergman kernel formula
$K_{D(a)}(z, w) = c_0 + \sum_{k=1}^n c_k z_k \overline{w_k}$ on `reinhardtDomain n a` when
`2 ≤ n` and `2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`. -/
theorem bergmanKernel_reinhardtDomain_eq {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    {z w : EuclideanSpace ℂ (Fin n)} (hz : z ∈ reinhardtDomain n a)
    (hw : w ∈ reinhardtDomain n a) :
    Complex.bergmanKernel (complexVolume n) (reinhardtDomain n a) z w =
      (bergmanConstCoeff n a : ℂ) +
        ∑ k : Fin n, (bergmanCoordCoeff n a k : ℂ) * z k * conj (w k) := by
  simp_rw [bergmanConstCoeff_def, bergmanCoordCoeff_def, Complex.ofReal_inv]
  exact bergmanKernel_of_memLp_iff_le_one (isOpen_reinhardtDomain n a)
    (isConnected_reinhardtDomain n a) (zero_mem_reinhardtDomain n a)
    (isReinhardt_preimage_reinhardtDomain n a)
    (memLp_monomialFn_reinhardtDomain_iff_le_one hn ha_low ha_high) hz hw

/-- Explicit diagonal Bergman kernel formula
$K_{D(a)}(z, z) = c_0 + \sum_{k=1}^n c_k |z_k|^2$ on `reinhardtDomain n a` when `2 ≤ n` and
`2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`. -/
theorem bergmanKernel_reinhardtDomain_self_eq {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ reinhardtDomain n a) :
    Complex.bergmanKernel (complexVolume n) (reinhardtDomain n a) z z =
      ((bergmanConstCoeff n a + ∑ k : Fin n, bergmanCoordCoeff n a k * ‖z k‖ ^ 2 : ℝ) : ℂ) := by
  rw [bergmanKernel_reinhardtDomain_eq hn ha_low ha_high hz hz]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- Real part of the diagonal Bergman kernel
$\mathrm{Re}\, K_{D(a)}(z, z) = c_0 + \sum_{k=1}^n c_k |z_k|^2$ on `reinhardtDomain n a` when
`2 ≤ n` and `2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`. -/
theorem re_bergmanKernel_reinhardtDomain_self_eq {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ reinhardtDomain n a) :
    (Complex.bergmanKernel (complexVolume n) (reinhardtDomain n a) z z).re =
      bergmanConstCoeff n a + ∑ k : Fin n, bergmanCoordCoeff n a k * ‖z k‖ ^ 2 := by
  rw [bergmanKernel_reinhardtDomain_self_eq hn ha_low ha_high hz, Complex.ofReal_re]

/-- Strict positivity $\mathrm{Re}\, K_{D(a)}(z, z) > 0$ on `reinhardtDomain n a` when `2 ≤ n` and
`2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`. -/
theorem re_bergmanKernel_reinhardtDomain_self_pos {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ reinhardtDomain n a) :
    0 < (Complex.bergmanKernel (complexVolume n) (reinhardtDomain n a) z z).re := by
  rw [re_bergmanKernel_reinhardtDomain_self_eq hn ha_low ha_high hz]
  have hc0 : 0 < bergmanConstCoeff n a := bergmanConstCoeff_pos hn ha_low
  have hsum : 0 ≤ ∑ k : Fin n, bergmanCoordCoeff n a k * ‖z k‖ ^ 2 :=
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg (bergmanCoordCoeff_pos hn ha_low k).le (sq_nonneg ‖z k‖)
  linarith

end Papers.arxiv_2602_13732
