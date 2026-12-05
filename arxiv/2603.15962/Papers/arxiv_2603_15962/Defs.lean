module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana Čolović, Xinyu Gao, "Boundedness of
   Bilinear Bessel Potentials", arXiv:2603.15962, https://arxiv.org/abs/2603.15962. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.BesselKernelBounds

import Mathlib.Analysis.LConvolution
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Bilinear Bessel Potentials, Domination Estimates, and Exponent Geometry

Core operator definitions, pointwise domination bounds, shear change-of-variables and
measurability properties, and Section 1 exponent-region predicates from Ana Čolović and Xinyu Gao,
*Notes on Bilinear Bessel Potentials* (`arXiv:2603.15962v1`):

1. **Linear and bilinear Bessel and Riesz potentials**:
   upstream `ProbabilityTheory.besselPotentialOp` (`J_s f = G_s * f`),
   `bilinearBesselPotential` (`𝒥_s(f, g)(x) = ∫ G_s(y) f(x - y) g(x + y) dy`),
   `bilinearRieszPotential` (`ℐ_s(f, g)(x) = ∫ ‖y‖^{s - d} f(x - y) g(x + y) dy`), and their
   extended `ℝ≥0∞`-valued versions (`eLinearBesselPotential`, `eBilinearBesselPotential`,
   `eBilinearRieszPotential`).
2. **Symmetry, shear Jacobian, a.e. congruence, and measurability**:
   input symmetry of `𝒥_s` and `ℐ_s`, exact shear change-of-variables formula
   `lintegral_sub_add_prod`, `congr_ae` invariance, and `AEMeasurable` / `AEStronglyMeasurable`
   preservation.
3. **Pointwise domination properties**: domination of `𝒥_s` by `C ℐ_s`
   (`\eqref{eq:riesz-dominates}`) and domination by `‖g‖_{L^∞} J_s |f|`.
4. **Exponent geometry predicates** (Section 1): admissible strip
   `1/p + 1/q - s/d ≤ 1/r ≤ 1/p + 1/q`, Lebesgue hyperplane `1/r = 1/p + 1/q`, fractional
   hyperplane `1/r = 1/p + 1/q - s/d`, subcritical `L^∞` triangle `0 ≤ 1/p + 1/q < s/d`, and
   critical `L^∞` line `1/p + 1/q = s/d`.

## Main declarations

* `Papers.arxiv_2603_15962.eLinearBesselPotential`,
  `Papers.arxiv_2603_15962.enorm_besselPotentialOp_le_eLinearBesselPotential`,
  `Papers.arxiv_2603_15962.aestronglyMeasurable_besselPotentialOp`.
* `Papers.arxiv_2603_15962.bilinearBesselPotential`,
  `Papers.arxiv_2603_15962.eBilinearBesselPotential`,
  `Papers.arxiv_2603_15962.bilinearBesselPotential_swap`,
  `Papers.arxiv_2603_15962.eBilinearBesselPotential_swap`.
* `Papers.arxiv_2603_15962.bilinearRieszPotential`,
  `Papers.arxiv_2603_15962.eBilinearRieszPotential`,
  `Papers.arxiv_2603_15962.exists_eBilinearBesselPotential_le_const_mul_eBilinearRieszPotential`,
  `Papers.arxiv_2603_15962.eBilinearBesselPotential_le_eLpNorm_top_mul_eLinearBesselPotential`.
* `Papers.arxiv_2603_15962.lintegral_sub_add_prod`,
  `Papers.arxiv_2603_15962.aestronglyMeasurable_bilinearBesselPotential`,
  `Papers.arxiv_2603_15962.aestronglyMeasurable_bilinearRieszPotential`.
* `Papers.arxiv_2603_15962.IsAdmissibleExponentStrip`,
  `Papers.arxiv_2603_15962.IsLebesgueExponent`,
  `Papers.arxiv_2603_15962.IsFractionalExponent`,
  `Papers.arxiv_2603_15962.IsSubcriticalLinftyExponent`,
  `Papers.arxiv_2603_15962.IsCriticalLinftyExponent`.

## Source correspondence

* `arxiv-version_1_.tex` (`arXiv:2603.15962v1`):
  * Section 1 (pp. 1–2): `ProbabilityTheory.besselPotentialOp` (upstream),
    `bilinearBesselPotential`, `IsAdmissibleExponentStrip`, `IsLebesgueExponent`,
    `IsFractionalExponent`, `IsSubcriticalLinftyExponent`, `IsCriticalLinftyExponent`.
  * Section 5.1, `\label{eq:riesz-dominates}`:
    `exists_eBilinearBesselPotential_le_const_mul_eBilinearRieszPotential`.
  * Section 6.1 (p. 7): `eBilinearBesselPotential_le_eLpNorm_top_mul_eLinearBesselPotential`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15962

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Convolution ENNReal NNReal Real

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The extended `ℝ≥0∞`-valued **linear Bessel potential**
`J_s^+ f(x) = ∫⁻_E ofReal (G_s(x - y)) * f(y) dy` on a real inner product space `E`. -/
def eLinearBesselPotential (s : ℝ) (f : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ∫⁻ y : E, ENNReal.ofReal (besselKernel s (x - y)) * f y

/-- Definitional formula for `eLinearBesselPotential`. -/
theorem eLinearBesselPotential_def (s : ℝ) (f : E → ℝ≥0∞) (x : E) :
    eLinearBesselPotential s f x = ∫⁻ y : E, ENNReal.ofReal (besselKernel s (x - y)) * f y := by
  rfl

/-- The **bilinear Bessel potential**
`𝒥_s(f, g)(x) = ∫_E G_s(y) f(x - y) g(x + y) dy` of order `s` on a real inner product space `E`. -/
def bilinearBesselPotential (s : ℝ) (f g : E → ℝ) (x : E) : ℝ :=
  ∫ y : E, besselKernel s y * f (x - y) * g (x + y)

/-- Definitional formula for `bilinearBesselPotential`. -/
theorem bilinearBesselPotential_def (s : ℝ) (f g : E → ℝ) (x : E) :
    bilinearBesselPotential s f g x = ∫ y : E, besselKernel s y * f (x - y) * g (x + y) := by
  rfl

/-- The extended `ℝ≥0∞`-valued **bilinear Bessel potential**
`𝒥_s^+(f, g)(x) = ∫⁻_E ofReal (G_s(y)) * f(x - y) * g(x + y) dy` on a real inner product space
`E`. -/
def eBilinearBesselPotential (s : ℝ) (f g : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ∫⁻ y : E, ENNReal.ofReal (besselKernel s y) * f (x - y) * g (x + y)

/-- Definitional formula for `eBilinearBesselPotential`. -/
theorem eBilinearBesselPotential_def (s : ℝ) (f g : E → ℝ≥0∞) (x : E) :
    eBilinearBesselPotential s f g x =
      ∫⁻ y : E, ENNReal.ofReal (besselKernel s y) * f (x - y) * g (x + y) := by rfl

/-- The **bilinear Riesz potential**
`ℐ_s(f, g)(x) = ∫_E ‖y‖^{s - dim E} f(x - y) g(x + y) dy` of order `s` on a real inner product
space `E`. -/
def bilinearRieszPotential (s : ℝ) (f g : E → ℝ) (x : E) : ℝ :=
  ∫ y : E, ‖y‖ ^ (s - (Module.finrank ℝ E : ℝ)) * f (x - y) * g (x + y)

/-- Definitional formula for `bilinearRieszPotential`. -/
theorem bilinearRieszPotential_def (s : ℝ) (f g : E → ℝ) (x : E) :
    bilinearRieszPotential s f g x =
      ∫ y : E, ‖y‖ ^ (s - (Module.finrank ℝ E : ℝ)) * f (x - y) * g (x + y) := by rfl

/-- The extended `ℝ≥0∞`-valued **bilinear Riesz potential**
`ℐ_s^+(f, g)(x) = ∫⁻_E ‖y‖ₑ^{s - dim E} * f(x - y) * g(x + y) dy` on a real inner product space
`E`. -/
def eBilinearRieszPotential (s : ℝ) (f g : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ∫⁻ y : E, ‖y‖ₑ ^ (s - (Module.finrank ℝ E : ℝ)) * f (x - y) * g (x + y)

/-- Definitional formula for `eBilinearRieszPotential`. -/
theorem eBilinearRieszPotential_def (s : ℝ) (f g : E → ℝ≥0∞) (x : E) :
    eBilinearRieszPotential s f g x =
      ∫⁻ y : E, ‖y‖ₑ ^ (s - (Module.finrank ℝ E : ℝ)) * f (x - y) * g (x + y) := by rfl

/-- Extended norm domination `‖besselPotentialOp s f x‖ₑ ≤ J_s^+(‖f ·‖ₑ)(x)` for `s > 0`. -/
theorem enorm_besselPotentialOp_le_eLinearBesselPotential {s : ℝ} (hs : 0 < s)
    (f : E → ℝ) (x : E) :
    ‖besselPotentialOp s f x‖ₑ ≤ eLinearBesselPotential s (fun z ↦ ‖f z‖ₑ) x := by
  rw [besselPotentialOp_def, eLinearBesselPotential_def]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
  rw [eNorm_mul, Real.eNorm_eq_ofReal (besselKernel_nonneg hs (x - y))]

/-- Pointwise nonnegativity of `bilinearBesselPotential` when `s > 0` and `f, g ≥ 0`. -/
theorem bilinearBesselPotential_nonneg {s : ℝ} (hs : 0 < s) {f g : E → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : E) :
    0 ≤ bilinearBesselPotential s f g x := by
  rw [bilinearBesselPotential_def]
  exact integral_nonneg fun y ↦
    mul_nonneg (mul_nonneg (besselKernel_nonneg hs y) (hf (x - y))) (hg (x + y))

/-- Extended norm domination `‖𝒥_s(f, g)(x)‖ₑ ≤ 𝒥_s^+(‖f ·‖ₑ, ‖g ·‖ₑ)(x)` for `s > 0`. -/
theorem enorm_bilinearBesselPotential_le_eBilinearBesselPotential {s : ℝ} (hs : 0 < s)
    (f g : E → ℝ) (x : E) :
    ‖bilinearBesselPotential s f g x‖ₑ ≤
      eBilinearBesselPotential s (fun z ↦ ‖f z‖ₑ) (fun z ↦ ‖g z‖ₑ) x := by
  rw [bilinearBesselPotential_def, eBilinearBesselPotential_def]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
  rw [eNorm_mul, eNorm_mul, Real.eNorm_eq_ofReal (besselKernel_nonneg hs y)]

/-- Pointwise nonnegativity of `bilinearRieszPotential` when `f, g ≥ 0`. -/
theorem bilinearRieszPotential_nonneg (s : ℝ) {f g : E → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : E) :
    0 ≤ bilinearRieszPotential s f g x := by
  rw [bilinearRieszPotential_def]
  exact integral_nonneg fun y ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg y) _) (hf (x - y))) (hg (x + y))

/-- Extended norm domination `‖ℐ_s(f, g)(x)‖ₑ ≤ ℐ_s^+(‖f ·‖ₑ, ‖g ·‖ₑ)(x)` on nontrivial `E`. -/
theorem enorm_bilinearRieszPotential_le_eBilinearRieszPotential [Nontrivial E]
    (s : ℝ) (f g : E → ℝ) (x : E) :
    ‖bilinearRieszPotential s f g x‖ₑ ≤
      eBilinearRieszPotential s (fun z ↦ ‖f z‖ₑ) (fun z ↦ ‖g z‖ₑ) x := by
  rw [bilinearRieszPotential_def, eBilinearRieszPotential_def]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with y hy
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [eNorm_mul, eNorm_mul, Real.eNorm_eq_ofReal (Real.rpow_nonneg hy_pos.le _),
    ← ENNReal.ofReal_rpow_of_pos hy_pos, ofReal_norm]

/-- Exact identification between `ENNReal.ofReal (bilinearBesselPotential s f g x)` and
`eBilinearBesselPotential` for nonnegative integrable inputs when `s > 0`. -/
theorem ofReal_bilinearBesselPotential_eq_eBilinearBesselPotential {s : ℝ} (hs : 0 < s)
    {f g : E → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : E)
    (hint : Integrable (fun y : E ↦ besselKernel s y * f (x - y) * g (x + y)) volume) :
    ENNReal.ofReal (bilinearBesselPotential s f g x) =
      eBilinearBesselPotential s
        (fun z ↦ ENNReal.ofReal (f z)) (fun z ↦ ENNReal.ofReal (g z)) x := by
  rw [bilinearBesselPotential_def, eBilinearBesselPotential_def,
    ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun y ↦ mul_nonneg (mul_nonneg (besselKernel_nonneg hs y) (hf _)) (hg _))]
  refine lintegral_congr fun y ↦ ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (besselKernel_nonneg hs y) (hf _)),
    ENNReal.ofReal_mul (besselKernel_nonneg hs y)]

/-- `eLinearBesselPotential s f` agrees with the Lebesgue convolution
`((fun y ↦ ENNReal.ofReal (besselKernel s y)) ⋆ₗ[volume] f)`. -/
theorem eLinearBesselPotential_eq_lconvolution (s : ℝ) (f : E → ℝ≥0∞) (x : E) :
    eLinearBesselPotential s f x =
      ((fun y : E ↦ ENNReal.ofReal (besselKernel s y)) ⋆ₗ[volume] f) x := by
  rw [eLinearBesselPotential_def, lconvolution_def]
  have hmp : MeasurePreserving (fun t : E ↦ x - t) volume volume := by
    simpa [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
  rw [← hmp.lintegral_comp_emb (Homeomorph.subLeft x).measurableEmbedding]
  refine lintegral_congr fun t ↦ ?_
  simp [sub_eq_add_neg, add_comm]

/-- Input symmetry of `bilinearBesselPotential`: `𝒥_s(f, g)(x) = 𝒥_s(g, f)(x)`. -/
theorem bilinearBesselPotential_swap (s : ℝ) (f g : E → ℝ) (x : E) :
    bilinearBesselPotential s f g x = bilinearBesselPotential s g f x := by
  rw [bilinearBesselPotential_def, bilinearBesselPotential_def, ← integral_neg_eq_self]
  congr 1 with y
  rw [besselKernel_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

/-- Input symmetry of `eBilinearBesselPotential`: `𝒥_s^+(f, g)(x) = 𝒥_s^+(g, f)(x)`. -/
theorem eBilinearBesselPotential_swap (s : ℝ) (f g : E → ℝ≥0∞) (x : E) :
    eBilinearBesselPotential s f g x = eBilinearBesselPotential s g f x := by
  rw [eBilinearBesselPotential_def, eBilinearBesselPotential_def]
  have hmp : MeasurePreserving (Neg.neg : E → E) volume volume :=
    Measure.measurePreserving_neg volume
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.neg E).measurableEmbedding]
  refine lintegral_congr fun y ↦ ?_
  simp only [besselKernel_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

/-- Input symmetry of `bilinearRieszPotential`: `ℐ_s(f, g)(x) = ℐ_s(g, f)(x)`. -/
theorem bilinearRieszPotential_swap (s : ℝ) (f g : E → ℝ) (x : E) :
    bilinearRieszPotential s f g x = bilinearRieszPotential s g f x := by
  rw [bilinearRieszPotential_def, bilinearRieszPotential_def, ← integral_neg_eq_self]
  congr 1 with y
  rw [norm_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

/-- Input symmetry of `eBilinearRieszPotential`: `ℐ_s^+(f, g)(x) = ℐ_s^+(g, f)(x)`. -/
theorem eBilinearRieszPotential_swap (s : ℝ) (f g : E → ℝ≥0∞) (x : E) :
    eBilinearRieszPotential s f g x = eBilinearRieszPotential s g f x := by
  rw [eBilinearRieszPotential_def, eBilinearRieszPotential_def]
  have hmp : MeasurePreserving (Neg.neg : E → E) volume volume :=
    Measure.measurePreserving_neg volume
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.neg E).measurableEmbedding]
  refine lintegral_congr fun y ↦ ?_
  simp only [eNorm_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

private lemma lintegral_comp_two_smul (h : E → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ y : E, h ((2 : ℝ) • y) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(Module.finrank ℝ E : ℝ))) * ∫⁻ y : E, h y := by
  have hm1 : Measurable (fun x : E ↦ h ((2 : ℝ) • x)) :=
    hh.comp (measurable_const.smul measurable_id)
  have heq := Measure.eLpNorm_comp_inv_smul (μ := (volume : Measure E)) h
    (r := (2 : ℝ)⁻¹) (by norm_num) 1
  simp only [inv_inv, ENNReal.toReal_one, div_one, abs_inv, abs_of_pos (zero_lt_two' ℝ)] at heq
  have hl1 : eLpNorm (fun x : E ↦ h ((2 : ℝ) • x)) 1 volume = ∫⁻ y : E, h ((2 : ℝ) • y) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal one_ne_zero ENNReal.coe_ne_top
      hm1.aestronglyMeasurable]
    simp
  have hl2 : eLpNorm h 1 volume = ∫⁻ y : E, h y := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal one_ne_zero ENNReal.coe_ne_top
      hh.aestronglyMeasurable]
    simp
  rw [hl1, hl2, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two] at heq
  exact heq

private lemma lintegral_sub_add_prod_of_measurable {H : E × E → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ x : E, ∫⁻ y : E, H (x - y, x + y)) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(Module.finrank ℝ E : ℝ))) *
        ∫⁻ u : E, ∫⁻ v : E, H (u, v) := by
  have h1 : AEMeasurable (Function.uncurry fun x y : E ↦ H (x - y, x + y))
      (volume.prod volume) :=
    (hH.comp ((measurable_fst.sub measurable_snd).prodMk
      (measurable_fst.add measurable_snd))).aemeasurable
  rw [lintegral_lintegral_swap h1]
  have hstep1 : ∀ y : E, (∫⁻ x : E, H (x - y, x + y)) =
      ∫⁻ u : E, H (u, u + (2 : ℝ) • y) := fun y ↦ by
    conv_rhs => rw [← lintegral_sub_right_eq_self (fun u ↦ H (u, u + (2 : ℝ) • y)) y]
    refine lintegral_congr fun x ↦ ?_
    have hxy : x - y + (2 : ℝ) • y = x + y := by rw [two_smul]; abel
    change H (x - y, x + y) = H (x - y, x - y + (2 : ℝ) • y)
    rw [hxy]
  simp_rw [hstep1]
  have h2 : AEMeasurable (Function.uncurry fun y u : E ↦ H (u, u + (2 : ℝ) • y))
      (volume.prod volume) :=
    (hH.comp (measurable_snd.prodMk
      (measurable_snd.add (measurable_const.smul measurable_fst)))).aemeasurable
  rw [lintegral_lintegral_swap h2]
  have hstep2 : ∀ u : E, (∫⁻ y : E, H (u, u + (2 : ℝ) • y)) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(Module.finrank ℝ E : ℝ))) * ∫⁻ v : E, H (u, v) := fun u ↦ by
    have hm : Measurable (fun z : E ↦ H (u, u + z)) :=
      hH.comp (measurable_const.prodMk (measurable_const.add measurable_id))
    rw [lintegral_comp_two_smul (fun z ↦ H (u, u + z)) hm,
      lintegral_add_left_eq_self (fun z ↦ H (u, z)) u]
  simp_rw [hstep2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- **Shear change-of-variables formula on `E × E`:** for any a.e.-measurable `H : E × E → ℝ≥0∞`,
`∫⁻ x, ∫⁻ y, H(x - y, x + y) dy dx = 2^{-dim E} ∫⁻ u, ∫⁻ v, H(u, v) dv du`. -/
theorem lintegral_sub_add_prod {H : E × E → ℝ≥0∞}
    (hH : AEMeasurable H (volume.prod volume)) :
    (∫⁻ x : E, ∫⁻ y : E, H (x - y, x + y)) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(Module.finrank ℝ E : ℝ))) *
        ∫⁻ u : E, ∫⁻ v : E, H (u, v) := by
  set H₀ := hH.mk H
  obtain ⟨N, hN_sub, hN_meas, hN0⟩ := exists_measurable_superset_of_null hH.ae_eq_mk
  have hpre_meas : MeasurableSet ((fun p : E × E ↦ (p.1 - p.2, p.1 + p.2)) ⁻¹' N) :=
    hN_meas.preimage ((measurable_fst.sub measurable_snd).prodMk
      (measurable_fst.add measurable_snd))
  have hpre0 : (volume.prod volume) ((fun p : E × E ↦ (p.1 - p.2, p.1 + p.2)) ⁻¹' N) = 0 := by
    have hlin := lintegral_sub_add_prod_of_measurable (E := E)
      (H := N.indicator (1 : E × E → ℝ≥0∞)) (measurable_const.indicator hN_meas)
    have hrhs0 : (∫⁻ u : E, ∫⁻ v : E, N.indicator (1 : E × E → ℝ≥0∞) (u, v)) = 0 := by
      rw [← lintegral_prod (N.indicator (1 : E × E → ℝ≥0∞))
        (measurable_const.indicator hN_meas).aemeasurable, lintegral_indicator_one hN_meas, hN0]
    rw [hrhs0, mul_zero] at hlin
    rw [← lintegral_indicator_one hpre_meas,
      lintegral_prod (((fun p : E × E ↦ (p.1 - p.2, p.1 + p.2)) ⁻¹' N).indicator
        (1 : E × E → ℝ≥0∞)) (measurable_const.indicator hpre_meas).aemeasurable]
    refine le_antisymm ((lintegral_mono fun x ↦ lintegral_mono fun y ↦ ?_).trans_eq hlin) bot_le
    by_cases hmem : (x - y, x + y) ∈ N <;> simp [hmem]
  have hae1 : ∀ᵐ x : E ∂volume, ∀ᵐ y : E ∂volume,
      (x, y) ∉ (fun p : E × E ↦ (p.1 - p.2, p.1 + p.2)) ⁻¹' N :=
    (Measure.ae_prod_iff_ae_ae hpre_meas.compl).mp (compl_mem_ae_iff.mpr hpre0)
  have hlhs : (∫⁻ x : E, ∫⁻ y : E, H (x - y, x + y)) =
      ∫⁻ x : E, ∫⁻ y : E, H₀ (x - y, x + y) := by
    refine lintegral_congr_ae (hae1.mono fun x hx ↦ lintegral_congr_ae (hx.mono fun y hy ↦ ?_))
    exact not_not.mp fun hne ↦ hy (hN_sub hne)
  have hrhs : (∫⁻ u : E, ∫⁻ v : E, H (u, v)) = ∫⁻ u : E, ∫⁻ v : E, H₀ (u, v) := by
    rw [← lintegral_prod _ hH, ← lintegral_prod _ hH.measurable_mk.aemeasurable]
    exact lintegral_congr_ae hH.ae_eq_mk
  rw [hlhs, hrhs, lintegral_sub_add_prod_of_measurable hH.measurable_mk]

private lemma ae_ae_sub_add_eq {α : Type*} {f₁ f₂ g₁ g₂ : E → α}
    (hf : f₁ =ᵐ[volume] f₂) (hg : g₁ =ᵐ[volume] g₂) :
    ∀ᵐ x : E ∂volume, ∀ᵐ y : E ∂volume, f₁ (x - y) = f₂ (x - y) ∧ g₁ (x + y) = g₂ (x + y) := by
  obtain ⟨Bf, hBf_sub, hBf_meas, hBf0⟩ := exists_measurable_superset_of_null hf
  obtain ⟨Bg, hBg_sub, hBg_meas, hBg0⟩ := exists_measurable_superset_of_null hg
  set S : Set (E × E) := {p | p.1 - p.2 ∈ Bf ∨ p.1 + p.2 ∈ Bg}
  have hS_meas : MeasurableSet S :=
    (hBf_meas.preimage (measurable_fst.sub measurable_snd)).union
      (hBg_meas.preimage (measurable_fst.add measurable_snd))
  have hS0 : (volume.prod volume) S = 0 := by
    let T : Set (E × E) := (Bf ×ˢ univ) ∪ (univ ×ˢ Bg)
    have hT_meas : MeasurableSet T :=
      MeasurableSet.union (hBf_meas.prod MeasurableSet.univ) (MeasurableSet.univ.prod hBg_meas)
    have hT0 : (volume.prod volume) T = 0 := by
      refine measure_union_null ?_ ?_
      · rw [Measure.prod_prod, hBf0, zero_mul]
      · rw [Measure.prod_prod, hBg0, mul_zero]
    have hlin := lintegral_sub_add_prod_of_measurable (E := E)
      (H := T.indicator (1 : E × E → ℝ≥0∞)) (measurable_const.indicator hT_meas)
    have hrhs0 : (∫⁻ u : E, ∫⁻ v : E, T.indicator (1 : E × E → ℝ≥0∞) (u, v)) = 0 := by
      rw [← lintegral_prod (T.indicator (1 : E × E → ℝ≥0∞))
        (measurable_const.indicator hT_meas).aemeasurable, lintegral_indicator_one hT_meas, hT0]
    rw [hrhs0, mul_zero] at hlin
    have hsub : S.indicator (1 : E × E → ℝ≥0∞) ≤
        fun p : E × E ↦ T.indicator (1 : E × E → ℝ≥0∞) (p.1 - p.2, p.1 + p.2) := fun p ↦ by
      by_cases hp : p ∈ S
      · have hpT : (p.1 - p.2, p.1 + p.2) ∈ T := by
          rcases hp with h1 | h2
          · exact Or.inl ⟨h1, trivial⟩
          · exact Or.inr ⟨trivial, h2⟩
        simp [hp, hpT]
      · simp [hp]
    have hS_le : (volume.prod volume) S ≤ 0 := by
      rw [← lintegral_indicator_one hS_meas,
        lintegral_prod (S.indicator (1 : E × E → ℝ≥0∞))
          (measurable_const.indicator hS_meas).aemeasurable]
      exact (lintegral_mono fun x ↦ lintegral_mono fun y ↦ hsub (x, y)).trans_eq hlin
    exact le_antisymm hS_le bot_le
  have hae : ∀ᵐ x : E ∂volume, ∀ᵐ y : E ∂volume, (x, y) ∉ S :=
    (Measure.ae_prod_iff_ae_ae hS_meas.compl).mp (compl_mem_ae_iff.mpr hS0)
  filter_upwards [hae] with x hx
  filter_upwards [hx] with y hy
  exact ⟨not_not.mp fun h1 ↦ hy (Or.inl (hBf_sub h1)),
    not_not.mp fun h2 ↦ hy (Or.inr (hBg_sub h2))⟩

/-- Almost-everywhere congruence of `eLinearBesselPotential`. -/
theorem eLinearBesselPotential_congr_ae (s : ℝ) {f₁ f₂ : E → ℝ≥0∞} (hf : f₁ =ᵐ[volume] f₂)
    (x : E) :
    eLinearBesselPotential s f₁ x = eLinearBesselPotential s f₂ x := by
  rw [eLinearBesselPotential_def, eLinearBesselPotential_def]
  exact lintegral_congr_ae (hf.mono fun y hy ↦ by dsimp only; rw [hy])

/-- Almost-everywhere congruence of `bilinearBesselPotential`. -/
theorem bilinearBesselPotential_congr_ae (s : ℝ) {f₁ f₂ g₁ g₂ : E → ℝ}
    (hf : f₁ =ᵐ[volume] f₂) (hg : g₁ =ᵐ[volume] g₂) :
    bilinearBesselPotential s f₁ g₁ =ᵐ[volume] bilinearBesselPotential s f₂ g₂ := by
  filter_upwards [ae_ae_sub_add_eq hf hg] with x hx
  rw [bilinearBesselPotential_def, bilinearBesselPotential_def]
  exact integral_congr_ae (hx.mono fun y hy ↦ by dsimp only; rw [hy.1, hy.2])

/-- Almost-everywhere congruence of `eBilinearBesselPotential`. -/
theorem eBilinearBesselPotential_congr_ae (s : ℝ) {f₁ f₂ g₁ g₂ : E → ℝ≥0∞}
    (hf : f₁ =ᵐ[volume] f₂) (hg : g₁ =ᵐ[volume] g₂) :
    eBilinearBesselPotential s f₁ g₁ =ᵐ[volume] eBilinearBesselPotential s f₂ g₂ := by
  filter_upwards [ae_ae_sub_add_eq hf hg] with x hx
  rw [eBilinearBesselPotential_def, eBilinearBesselPotential_def]
  exact lintegral_congr_ae (hx.mono fun y hy ↦ by dsimp only; rw [hy.1, hy.2])

/-- Almost-everywhere congruence of `bilinearRieszPotential`. -/
theorem bilinearRieszPotential_congr_ae (s : ℝ) {f₁ f₂ g₁ g₂ : E → ℝ}
    (hf : f₁ =ᵐ[volume] f₂) (hg : g₁ =ᵐ[volume] g₂) :
    bilinearRieszPotential s f₁ g₁ =ᵐ[volume] bilinearRieszPotential s f₂ g₂ := by
  filter_upwards [ae_ae_sub_add_eq hf hg] with x hx
  rw [bilinearRieszPotential_def, bilinearRieszPotential_def]
  exact integral_congr_ae (hx.mono fun y hy ↦ by dsimp only; rw [hy.1, hy.2])

/-- Almost-everywhere congruence of `eBilinearRieszPotential`. -/
theorem eBilinearRieszPotential_congr_ae (s : ℝ) {f₁ f₂ g₁ g₂ : E → ℝ≥0∞}
    (hf : f₁ =ᵐ[volume] f₂) (hg : g₁ =ᵐ[volume] g₂) :
    eBilinearRieszPotential s f₁ g₁ =ᵐ[volume] eBilinearRieszPotential s f₂ g₂ := by
  filter_upwards [ae_ae_sub_add_eq hf hg] with x hx
  rw [eBilinearRieszPotential_def, eBilinearRieszPotential_def]
  exact lintegral_congr_ae (hx.mono fun y hy ↦ by dsimp only; rw [hy.1, hy.2])

/-- Strong a.e.-measurability of `ProbabilityTheory.besselPotentialOp` for `s > 0`. -/
theorem aestronglyMeasurable_besselPotentialOp {s : ℝ} (hs : 0 < s) {f : E → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (besselPotentialOp s f) volume := by
  have hk := (integrable_besselKernel (E := E) hs).aestronglyMeasurable
  set K := hk.mk (besselKernel s)
  set f₀ := hf.mk f
  have hmeas : StronglyMeasurable (fun x : E ↦ ∫ y : E, K (x - y) * f₀ y) :=
    ((hk.stronglyMeasurable_mk.comp_measurable (measurable_fst.sub measurable_snd)).mul
      (hf.stronglyMeasurable_mk.comp_measurable measurable_snd)).integral_prod_right'
  refine hmeas.aestronglyMeasurable.congr ?_
  filter_upwards with x
  rw [besselPotentialOp_def]
  have hsub : MeasurePreserving (fun y : E ↦ x - y) volume volume := by
    simpa [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
  refine integral_congr_ae ?_
  filter_upwards [hsub.quasiMeasurePreserving.ae hk.ae_eq_mk, hf.ae_eq_mk] with y hyK hyf
  exact congr_arg₂ (· * ·) hyK.symm hyf.symm

/-- Almost-everywhere measurability of `eLinearBesselPotential` for `s > 0`. -/
theorem aemeasurable_eLinearBesselPotential {s : ℝ} (hs : 0 < s) {f : E → ℝ≥0∞}
    (hf : AEMeasurable f volume) :
    AEMeasurable (eLinearBesselPotential s f) volume := by
  have hk := (integrable_besselKernel (E := E) hs).aemeasurable.ennreal_ofReal
  set K := hk.mk (fun z : E ↦ ENNReal.ofReal (besselKernel s z))
  set f₀ := hf.mk f
  have hmeas : Measurable (fun x : E ↦ ∫⁻ y : E, K (x - y) * f₀ y) :=
    ((hk.measurable_mk.comp (measurable_fst.sub measurable_snd)).mul
      (hf.measurable_mk.comp measurable_snd)).lintegral_prod_right'
  refine hmeas.aemeasurable.congr ?_
  filter_upwards with x
  rw [eLinearBesselPotential_def]
  have hsub : MeasurePreserving (fun y : E ↦ x - y) volume volume := by
    simpa [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
  refine lintegral_congr_ae ?_
  filter_upwards [hsub.quasiMeasurePreserving.ae hk.ae_eq_mk, hf.ae_eq_mk] with y hyK hyf
  exact congr_arg₂ (· * ·) hyK.symm hyf.symm

/-- Strong a.e.-measurability of `bilinearBesselPotential` for `s > 0`. -/
theorem aestronglyMeasurable_bilinearBesselPotential {s : ℝ} (hs : 0 < s) {f g : E → ℝ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (bilinearBesselPotential s f g) volume := by
  have hk := (integrable_besselKernel (E := E) hs).aestronglyMeasurable
  set K := hk.mk (besselKernel s)
  set f₀ := hf.mk f
  set g₀ := hg.mk g
  have hmeas : StronglyMeasurable
      (fun x : E ↦ ∫ y : E, K y * f₀ (x - y) * g₀ (x + y)) :=
    (((hk.stronglyMeasurable_mk.comp_measurable measurable_snd).mul
      (hf.stronglyMeasurable_mk.comp_measurable (measurable_fst.sub measurable_snd))).mul
      (hg.stronglyMeasurable_mk.comp_measurable
        (measurable_fst.add measurable_snd))).integral_prod_right'
  have heq1 : (fun x : E ↦ ∫ y : E, K y * f₀ (x - y) * g₀ (x + y)) =
      bilinearBesselPotential s f₀ g₀ := by
    ext x; rw [bilinearBesselPotential_def]
    refine integral_congr_ae (hk.ae_eq_mk.mono fun y hy ↦ ?_)
    change K y * f₀ (x - y) * g₀ (x + y) = besselKernel s y * f₀ (x - y) * g₀ (x + y)
    have hy' : besselKernel s y = K y := hy
    rw [hy']
  rw [heq1] at hmeas
  exact hmeas.aestronglyMeasurable.congr
    (bilinearBesselPotential_congr_ae s hf.ae_eq_mk.symm hg.ae_eq_mk.symm)

/-- Almost-everywhere measurability of `eBilinearBesselPotential` for `s > 0`. -/
theorem aemeasurable_eBilinearBesselPotential {s : ℝ} (hs : 0 < s) {f g : E → ℝ≥0∞}
    (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) :
    AEMeasurable (eBilinearBesselPotential s f g) volume := by
  have hk := (integrable_besselKernel (E := E) hs).aemeasurable.ennreal_ofReal
  set K := hk.mk (fun z : E ↦ ENNReal.ofReal (besselKernel s z))
  set f₀ := hf.mk f
  set g₀ := hg.mk g
  have hmeas : Measurable
      (fun x : E ↦ ∫⁻ y : E, K y * f₀ (x - y) * g₀ (x + y)) :=
    (((hk.measurable_mk.comp measurable_snd).mul
      (hf.measurable_mk.comp (measurable_fst.sub measurable_snd))).mul
      (hg.measurable_mk.comp (measurable_fst.add measurable_snd))).lintegral_prod_right'
  have heq1 : (fun x : E ↦ ∫⁻ y : E, K y * f₀ (x - y) * g₀ (x + y)) =
      eBilinearBesselPotential s f₀ g₀ := by
    ext x; rw [eBilinearBesselPotential_def]
    refine lintegral_congr_ae (hk.ae_eq_mk.mono fun y hy ↦ ?_)
    change K y * f₀ (x - y) * g₀ (x + y) =
      ENNReal.ofReal (besselKernel s y) * f₀ (x - y) * g₀ (x + y)
    have hy' : ENNReal.ofReal (besselKernel s y) = K y := hy
    rw [hy']
  rw [heq1] at hmeas
  exact hmeas.aemeasurable.congr
    (eBilinearBesselPotential_congr_ae s hf.ae_eq_mk.symm hg.ae_eq_mk.symm)

/-- Strong a.e.-measurability of `bilinearRieszPotential`. -/
theorem aestronglyMeasurable_bilinearRieszPotential (s : ℝ) {f g : E → ℝ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (bilinearRieszPotential s f g) volume := by
  set f₀ := hf.mk f
  set g₀ := hg.mk g
  have hker : StronglyMeasurable (fun p : E × E ↦ ‖p.2‖ ^ (s - (Module.finrank ℝ E : ℝ))) :=
    (measurable_snd.norm.pow_const _).stronglyMeasurable
  have heq : bilinearRieszPotential s f₀ g₀ =
      fun x : E ↦ ∫ y : E, ‖y‖ ^ (s - (Module.finrank ℝ E : ℝ)) * f₀ (x - y) * g₀ (x + y) :=
    funext fun x ↦ bilinearRieszPotential_def s f₀ g₀ x
  have hmeas : StronglyMeasurable (bilinearRieszPotential s f₀ g₀) := by
    rw [heq]
    exact ((hker.mul
      (hf.stronglyMeasurable_mk.comp_measurable (measurable_fst.sub measurable_snd))).mul
      (hg.stronglyMeasurable_mk.comp_measurable
        (measurable_fst.add measurable_snd))).integral_prod_right'
  exact hmeas.aestronglyMeasurable.congr
    (bilinearRieszPotential_congr_ae s hf.ae_eq_mk.symm hg.ae_eq_mk.symm)

/-- Almost-everywhere measurability of `eBilinearRieszPotential`. -/
theorem aemeasurable_eBilinearRieszPotential (s : ℝ) {f g : E → ℝ≥0∞}
    (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) :
    AEMeasurable (eBilinearRieszPotential s f g) volume := by
  set f₀ := hf.mk f
  set g₀ := hg.mk g
  have hker : Measurable (fun p : E × E ↦ ‖p.2‖ₑ ^ (s - (Module.finrank ℝ E : ℝ))) :=
    measurable_snd.eNorm.pow_const _
  have heq : eBilinearRieszPotential s f₀ g₀ =
      fun x : E ↦ ∫⁻ y : E, ‖y‖ₑ ^ (s - (Module.finrank ℝ E : ℝ)) * f₀ (x - y) * g₀ (x + y) :=
    funext fun x ↦ eBilinearRieszPotential_def s f₀ g₀ x
  have hmeas : Measurable (eBilinearRieszPotential s f₀ g₀) := by
    rw [heq]
    exact ((hker.mul
      (hf.measurable_mk.comp (measurable_fst.sub measurable_snd))).mul
      (hg.measurable_mk.comp (measurable_fst.add measurable_snd))).lintegral_prod_right'
  exact hmeas.aemeasurable.congr
    (eBilinearRieszPotential_congr_ae s hf.ae_eq_mk.symm hg.ae_eq_mk.symm)

/-- **Pointwise Riesz domination (`\eqref{eq:riesz-dominates}`):** for `0 < s < dim E`, there
exists `C : ℝ≥0` (`0 < C`) such that `𝒥_s^+(f, g)(x) ≤ C * ℐ_s^+(f, g)(x)` for all
`f, g : E → ℝ≥0∞` and every `x : E`. -/
theorem exists_eBilinearBesselPotential_le_const_mul_eBilinearRieszPotential {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (f g : E → ℝ≥0∞) (x : E),
      eBilinearBesselPotential s f g x ≤ C * eBilinearRieszPotential s f g x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp (hs.trans hsd))
  obtain ⟨C, hC, hriesz⟩ := exists_besselKernel_le_riesz (E := E) hs hsd
  set C₀ : ℝ≥0 := ⟨C, hC.le⟩
  have hC₀ : 0 < C₀ := by exact_mod_cast hC
  refine ⟨C₀, hC₀, fun f g x ↦ ?_⟩
  rw [eBilinearBesselPotential_def, eBilinearRieszPotential_def, ← lintegral_const_mul']
  · refine lintegral_mono_ae ?_
    have hzero : volume ({0} : Set E) = 0 := measure_singleton 0
    filter_upwards [compl_mem_ae_iff.mpr hzero] with y hy0
    have hy : y ≠ 0 := hy0
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hker : ENNReal.ofReal (besselKernel s y) ≤
        (C₀ : ℝ≥0∞) * ‖y‖ₑ ^ (s - (Module.finrank ℝ E : ℝ)) := by
      calc ENNReal.ofReal (besselKernel s y)
          ≤ ENNReal.ofReal (C * ‖y‖ ^ (s - (Module.finrank ℝ E : ℝ))) :=
            ENNReal.ofReal_le_ofReal (hriesz y hy)
        _ = ENNReal.ofReal C * ENNReal.ofReal (‖y‖ ^ (s - (Module.finrank ℝ E : ℝ))) :=
            ENNReal.ofReal_mul hC.le
        _ = (C₀ : ℝ≥0∞) * ‖y‖ₑ ^ (s - (Module.finrank ℝ E : ℝ)) := by
            rw [← ofReal_norm y, ENNReal.ofReal_rpow_of_pos hy_pos]
            congr 1
            change ENNReal.ofReal (C₀ : ℝ) = ↑C₀
            exact ENNReal.ofReal_coe_nnreal (p := C₀)
    calc ENNReal.ofReal (besselKernel s y) * f (x - y) * g (x + y)
        ≤ ((C₀ : ℝ≥0∞) * ‖y‖ₑ ^ (s - (Module.finrank ℝ E : ℝ))) * f (x - y) * g (x + y) := by
          gcongr
      _ = (C₀ : ℝ≥0∞) * (‖y‖ₑ ^ (s - (Module.finrank ℝ E : ℝ)) * f (x - y) * g (x + y)) := by
          ring
  · exact ENNReal.coe_ne_top

/-- **Pointwise `L^∞` linear domination (Section 6.1):** for `s > 0`, `AEMeasurable f volume`,
and `AEMeasurable g volume`, `𝒥_s^+(f, g)(x) ≤ eLpNorm g ∞ volume * J_s^+ f(x)`. -/
theorem eBilinearBesselPotential_le_eLpNorm_top_mul_eLinearBesselPotential {s : ℝ} (hs : 0 < s)
    {f : E → ℝ≥0∞} (hf : AEMeasurable f volume) {g : E → ℝ≥0∞} (hg : AEMeasurable g volume)
    (x : E) :
    eBilinearBesselPotential s f g x ≤ eLpNorm g ∞ volume * eLinearBesselPotential s f x := by
  have hmp_sub : MeasurePreserving (fun y : E ↦ x - y) volume volume := by
    simpa [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
  have hemb_sub : MeasurableEmbedding (fun y : E ↦ x - y) :=
    (Homeomorph.subLeft x).measurableEmbedding
  have hsub_id : ∫⁻ y : E, ENNReal.ofReal (besselKernel s (x - (x - y))) * f (x - y) =
      eLinearBesselPotential s f x := by
    rw [← hmp_sub.lintegral_comp_emb hemb_sub, eLinearBesselPotential_def]
    refine lintegral_congr fun y ↦ ?_
    simp [sub_sub_cancel]
  rcases eq_or_ne (eLpNorm g ∞ volume) ⊤ with hgtop | hgtop
  · rw [hgtop]
    rcases eq_or_ne (eLinearBesselPotential s f x) 0 with hf0 | hf0
    · have haemeas : AEMeasurable
          (fun y : E ↦ ENNReal.ofReal (besselKernel s (x - (x - y))) * f (x - y)) volume := by
        simp_rw [sub_sub_cancel]
        exact (integrable_besselKernel (E := E) hs).aemeasurable.ennreal_ofReal.mul
          (hf.comp_quasiMeasurePreserving hmp_sub.quasiMeasurePreserving)
      have hae0 : ∀ᵐ y ∂volume,
          ENNReal.ofReal (besselKernel s (x - (x - y))) * f (x - y) = 0 :=
        (lintegral_eq_zero_iff' haemeas).mp (hsub_id.trans hf0)
      have hlhs0 : eBilinearBesselPotential s f g x ≤ 0 := by
        rw [eBilinearBesselPotential_def]
        refine (lintegral_mono_ae ?_).trans_eq (lintegral_zero : ∫⁻ _ : E, (0 : ℝ≥0∞) = 0)
        filter_upwards [hae0] with y hy
        rw [sub_sub_cancel] at hy
        simp [hy]
      exact hlhs0.trans bot_le
    · rw [ENNReal.top_mul hf0]
      exact le_top
  · rw [← hsub_id, eBilinearBesselPotential_def, ← lintegral_const_mul' _ _ hgtop]
    have hmp : MeasurePreserving (fun y : E ↦ x + y) volume volume :=
      measurePreserving_add_left volume x
    have hae : ∀ᵐ y ∂volume, g (x + y) ≤ eLpNorm g ∞ volume := by
      have hae0 : ∀ᵐ z ∂volume, g z ≤ eLpNorm g ∞ volume := by
        rw [eLpNorm_exponent_top]
        · exact ae_le_eLpNormEssSup (f := g) (μ := volume)
        · exact hg.aestronglyMeasurable
      exact hmp.quasiMeasurePreserving.ae hae0
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with y hy
    calc ENNReal.ofReal (besselKernel s y) * f (x - y) * g (x + y)
        ≤ ENNReal.ofReal (besselKernel s y) * f (x - y) * eLpNorm g ∞ volume := by gcongr
      _ = eLpNorm g ∞ volume * (ENNReal.ofReal (besselKernel s (x - (x - y))) * f (x - y)) := by
          rw [sub_sub_cancel]; ring

end Operators

section ExponentGeometry

/-- The **admissible exponent strip** (`\eqref{eq:necessary-strip}`):
`1 / p + 1 / q - s / d ≤ 1 / r ≤ 1 / p + 1 / q` (in `ℝ≥0∞` reciprocal form). -/
def IsAdmissibleExponentStrip (d s : ℝ) (p q r : ℝ≥0∞) : Prop :=
  (p⁻¹).toReal + (q⁻¹).toReal - s / d ≤ (r⁻¹).toReal ∧
    (r⁻¹).toReal ≤ (p⁻¹).toReal + (q⁻¹).toReal

/-- Definitional unfolding of `IsAdmissibleExponentStrip`. -/
@[simp, grind =]
theorem isAdmissibleExponentStrip_iff (d s : ℝ) (p q r : ℝ≥0∞) :
    IsAdmissibleExponentStrip d s p q r ↔
      (p⁻¹).toReal + (q⁻¹).toReal - s / d ≤ (r⁻¹).toReal ∧
        (r⁻¹).toReal ≤ (p⁻¹).toReal + (q⁻¹).toReal := by rfl

/-- **Lebesgue indices** (Section 1): exponents satisfying `1 / r = 1 / p + 1 / q`. -/
def IsLebesgueExponent (p q r : ℝ≥0∞) : Prop :=
  (r⁻¹).toReal = (p⁻¹).toReal + (q⁻¹).toReal

/-- Definitional unfolding of `IsLebesgueExponent`. -/
@[simp, grind =]
theorem isLebesgueExponent_iff (p q r : ℝ≥0∞) :
    IsLebesgueExponent p q r ↔ (r⁻¹).toReal = (p⁻¹).toReal + (q⁻¹).toReal := by rfl

/-- **Fractional indices** (Section 1): exponents satisfying `1 / r = 1 / p + 1 / q - s / d`. -/
def IsFractionalExponent (d s : ℝ) (p q r : ℝ≥0∞) : Prop :=
  (r⁻¹).toReal = (p⁻¹).toReal + (q⁻¹).toReal - s / d

/-- Definitional unfolding of `IsFractionalExponent`. -/
@[simp, grind =]
theorem isFractionalExponent_iff (d s : ℝ) (p q r : ℝ≥0∞) :
    IsFractionalExponent d s p q r ↔
      (r⁻¹).toReal = (p⁻¹).toReal + (q⁻¹).toReal - s / d := by rfl

/-- **Subcritical `L^∞` triangle** (`\eqref{eq:subcritical-Linfty}`):
`0 ≤ 1 / p + 1 / q < s / d`. -/
def IsSubcriticalLinftyExponent (d s : ℝ) (p q : ℝ≥0∞) : Prop :=
  (p⁻¹).toReal + (q⁻¹).toReal < s / d

/-- Definitional unfolding of `IsSubcriticalLinftyExponent`. -/
@[simp, grind =]
theorem isSubcriticalLinftyExponent_iff (d s : ℝ) (p q : ℝ≥0∞) :
    IsSubcriticalLinftyExponent d s p q ↔ (p⁻¹).toReal + (q⁻¹).toReal < s / d := by rfl

/-- **Critical `L^∞` line** (`\eqref{eq:critical-line}`): `1 / p + 1 / q = s / d`. -/
def IsCriticalLinftyExponent (d s : ℝ) (p q : ℝ≥0∞) : Prop :=
  (p⁻¹).toReal + (q⁻¹).toReal = s / d

/-- Definitional unfolding of `IsCriticalLinftyExponent`. -/
@[simp, grind =]
theorem isCriticalLinftyExponent_iff (d s : ℝ) (p q : ℝ≥0∞) :
    IsCriticalLinftyExponent d s p q ↔ (p⁻¹).toReal + (q⁻¹).toReal = s / d := by rfl

end ExponentGeometry

end Papers.arxiv_2603_15962
