module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehad Alzabut, "Dynamic-memory fractional
   calculus via generator-based memory construction: operational theory, semigroup structure,
   and applications", arXiv:2605.26326v1, https://arxiv.org/abs/2605.26326v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_26326.Defs
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power

import PaperLib.Analysis.IntegralEquation.HalfLineVolterra
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.CompletelyMonotone.Composition
import TauCeti.Analysis.CompletelyMonotone.Power
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Dynamic-Memory Fractional Calculus: Semigroup Structure and Bernstein Generators

Formalizes the Laplace convolution product identity, kernel and fractional integral semigroup
theorems, Bernstein-generator complete monotonicity and Laplace representation results (together
with counterexamples showing the necessity of Laplace-abscissa and non-oscillation conditions),
and the tempered–power-law crossover generator under standard Lean axioms.

## Main declarations

- `integrableOn_exp_neg_mul_halfLineConv`, `realLaplaceTransform_halfLineConv`: exponential
  integrability and product rule $\mathcal{L}_{\mathbb{R}}\{f * g\}(p) =
  \mathcal{L}_{\mathbb{R}}\{f\}(p)\,\mathcal{L}_{\mathbb{R}}\{g\}(p)$.
- `dmk_semigroup_of_continuousOn`, `dmfi_semigroup`, `dmfi_comm`: kernel convolution semigroup
  $\Psi_\alpha * \Psi_\beta = \Psi_{\alpha+\beta}$ on $(0, \infty)$ via Lerch uniqueness and the
  operator semigroup and commutativity identities $\mathcal{I}_\Phi^\alpha \mathcal{I}_\Phi^\beta x
  = \mathcal{I}_\Phi^{\alpha+\beta} x = \mathcal{I}_\Phi^\beta \mathcal{I}_\Phi^\alpha x$ on
  Banach spaces.
- `isCompletelyMonotoneOnIoi_rpow_neg_of_isBernsteinFunction`,
  `existsUnique_representsLaplaceOnIoi_of_isBernsteinFunction`,
  `dmk_nonneg_of_isBernsteinFunction`: complete monotonicity of $\Phi(p)^{-\alpha}$, unique
  Hausdorff–Bernstein–Widder Laplace representation, and nonnegativity of continuous kernels for
  Bernstein generators.
- `not_exists_dmk_const_one`, `shiftExpGenerator`, `shiftExpKernel`,
  `realLaplaceTransform_shiftExpKernel`, `not_monotone_kernel_shift_exp`: counterexamples
  demonstrating that constant Bernstein generators admit no $\mathcal{DMK}$ and that
  shifted-exponential Bernstein generators produce non-monotone kernels.
- `crossoverDmg`, `isDMG_crossoverDmg`, `isBernsteinFunction_crossoverDmg`,
  `isCompletelyMonotoneOnIoi_crossoverDmg_rpow_neg`: positivity, Bernstein property, and complete
  monotonicity for $\Phi(p) = (p + \lambda)^\mu + \eta p^\nu$.

## Source correspondence

`dynamic_memory_fractional_derivative.tex`:
- Section 3.1 (Semigroup theorem): `realLaplaceTransform_halfLineConv`,
  `dmk_semigroup_of_continuousOn`, `dmfi_semigroup`, `dmfi_comm`.
- Section 3.1 (Bernstein generators & complete monotonicity):
  `isCompletelyMonotoneOnIoi_rpow_neg_of_isBernsteinFunction`,
  `existsUnique_representsLaplaceOnIoi_of_isBernsteinFunction`,
  `dmk_nonneg_of_isBernsteinFunction`, `not_exists_dmk_const_one`,
  `not_monotone_kernel_shift_exp`.
- Section 3.3 (`\label{GeneratorExample}`): `crossoverDmg`, `isDMG_crossoverDmg`,
  `isBernsteinFunction_crossoverDmg`, `isCompletelyMonotoneOnIoi_crossoverDmg_rpow_neg`.

## Formalization notes

See `README.md#formalization-notes`: `not_exists_dmk_const_one` and
`not_monotone_kernel_shift_exp` formalize the two sharp counterexamples to the unqualified claim
that every Bernstein generator produces a nonnegative completely monotone dynamic-memory kernel.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_26326

noncomputable section

/-! ### Laplace Convolution Product and Semigroup Theory -/

private lemma halfLineConv_eq_of_ae_eq_Ioi {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf : f₁ =ᵐ[volume.restrict (Ioi 0)] f₂)
    (hg : g₁ =ᵐ[volume.restrict (Ioi 0)] g₂) (t : ℝ) :
    halfLineConv f₁ g₁ t = halfLineConv f₂ g₂ t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [halfLineConv_eq_zero_of_nonpos ht, halfLineConv_eq_zero_of_nonpos ht]
  · rw [halfLineConv_apply, halfLineConv_apply, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    refine setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp ?_)
    have hf' : ∀ᵐ y ∂(volume.restrict (Ioo 0 t)), f₁ y = f₂ y :=
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hf
    have hg_null : volume ({y : ℝ | g₁ y ≠ g₂ y} ∩ Ioi 0) = 0 := by
      have heq_set : {y : ℝ | g₁ y ≠ g₂ y} ∩ Ioi 0 = {y : ℝ | ¬(y ∈ Ioi 0 → g₁ y = g₂ y)} := by
        ext y; simp only [mem_inter_iff, mem_ofPred_eq, ne_eq, mem_Ioi, not_imp]; tauto
      rw [heq_set, ← ae_iff, ← ae_restrict_iff' measurableSet_Ioi]
      exact hg
    have hg_sub : MeasurePreserving (fun y : ℝ ↦ t - y) volume volume :=
      Measure.measurePreserving_sub_left volume t
    have hg_pre : volume ((fun y : ℝ ↦ t - y) ⁻¹' ({y : ℝ | g₁ y ≠ g₂ y} ∩ Ioi 0)) = 0 := by
      rw [hg_sub.measure_preimage_emb (Homeomorph.subLeft t).measurableEmbedding, hg_null]
    have hg' : ∀ᵐ y ∂(volume.restrict (Ioo 0 t)), g₁ (t - y) = g₂ (t - y) := by
      rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
      refine measure_mono_null (fun y hy ↦ ?_) hg_pre
      simp only [mem_ofPred_eq, mem_inter_iff, mem_Ioo, mem_preimage, not_imp] at hy ⊢
      exact ⟨hy.2, sub_pos.mpr hy.1.2⟩
    filter_upwards [hf', hg'] with y hfy hgy
    rw [hfy, hgy]

private def posPart (u : ℝ → ℝ) (y : ℝ) : ℝ := max (u y) 0

private def negPart (u : ℝ → ℝ) (y : ℝ) : ℝ := max (-u y) 0

private lemma measurable_posPart {u : ℝ → ℝ} (hu : Measurable u) : Measurable (posPart u) :=
  hu.max measurable_const

private lemma measurable_negPart {u : ℝ → ℝ} (hu : Measurable u) : Measurable (negPart u) :=
  hu.neg.max measurable_const

private lemma integrableOn_posPart_Ici {u : ℝ → ℝ} (hu : Measurable u)
    (hui : IntegrableOn u (Ici 0)) : IntegrableOn (posPart u) (Ici 0) :=
  hui.norm.mono' (measurable_posPart hu).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _))

private lemma integrableOn_negPart_Ici {u : ℝ → ℝ} (hu : Measurable u)
    (hui : IntegrableOn u (Ici 0)) : IntegrableOn (negPart u) (Ici 0) :=
  hui.norm.mono' (measurable_negPart hu).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (neg_le_abs _) (abs_nonneg _))

private lemma ae_halfLineConv_decomp_Ici {u v : ℝ → ℝ}
    (hu : Measurable u) (hv : Measurable v)
    (hui : IntegrableOn u (Ici 0)) (hvi : IntegrableOn v (Ici 0)) :
    ∀ᵐ x ∂(volume.restrict (Ici 0)),
      halfLineConv u v x =
        halfLineConv (posPart u) (posPart v) x - halfLineConv (posPart u) (negPart v) x -
          halfLineConv (negPart u) (posPart v) x + halfLineConv (negPart u) (negPart v) x := by
  have hup := integrableOn_posPart_Ici hu hui
  have hun := integrableOn_negPart_Ici hu hui
  have hvp := integrableOn_posPart_Ici hv hvi
  have hvn := integrableOn_negPart_Ici hv hvi
  have hpp := ae_integrableOn_Icc_mul_sub (measurable_posPart hu) (measurable_posPart hv)
    (hf₀ := fun _ _ ↦ le_max_right _ _) (hg₀ := fun _ _ ↦ le_max_right _ _) hup hvp
  have hpn := ae_integrableOn_Icc_mul_sub (measurable_posPart hu) (measurable_negPart hv)
    (hf₀ := fun _ _ ↦ le_max_right _ _) (hg₀ := fun _ _ ↦ le_max_right _ _) hup hvn
  have hnp := ae_integrableOn_Icc_mul_sub (measurable_negPart hu) (measurable_posPart hv)
    (hf₀ := fun _ _ ↦ le_max_right _ _) (hg₀ := fun _ _ ↦ le_max_right _ _) hun hvp
  have hnn := ae_integrableOn_Icc_mul_sub (measurable_negPart hu) (measurable_negPart hv)
    (hf₀ := fun _ _ ↦ le_max_right _ _) (hg₀ := fun _ _ ↦ le_max_right _ _) hun hvn
  filter_upwards [hpp, hpn, hnp, hnn] with x h1 h2 h3 h4
  have hdecomp : (fun y : ℝ ↦ u y * v (x - y)) =
      fun y : ℝ ↦ posPart u y * posPart v (x - y) -
        posPart u y * negPart v (x - y) -
        negPart u y * posPart v (x - y) +
        negPart u y * negPart v (x - y) := by
    ext y
    simp only [posPart, negPart]
    rcases le_total 0 (u y) with huy | huy <;> rcases le_total 0 (v (x - y)) with hvy | hvy
    · simp [max_eq_left huy, max_eq_right (neg_nonpos.mpr huy),
        max_eq_left hvy, max_eq_right (neg_nonpos.mpr hvy)]
    · simp [max_eq_left huy, max_eq_right (neg_nonpos.mpr huy),
        max_eq_right hvy, max_eq_left (neg_nonneg.mpr hvy)]
    · simp [max_eq_right huy, max_eq_left (neg_nonneg.mpr huy),
        max_eq_left hvy, max_eq_right (neg_nonpos.mpr hvy)]
    · simp [max_eq_right huy, max_eq_left (neg_nonneg.mpr huy),
        max_eq_right hvy, max_eq_left (neg_nonneg.mpr hvy)]
  have h12 : IntegrableOn
      (fun y : ℝ ↦ posPart u y * posPart v (x - y) - posPart u y * negPart v (x - y)) (Icc 0 x) :=
    h1.sub h2
  have h123 : IntegrableOn
      (fun y : ℝ ↦ posPart u y * posPart v (x - y) - posPart u y * negPart v (x - y) -
        negPart u y * posPart v (x - y)) (Icc 0 x) :=
    h12.sub h3
  simp only [halfLineConv_apply]
  rw [hdecomp, integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2]

private lemma integrableOn_and_integral_halfLineConv_Ici {u v : ℝ → ℝ}
    (hu : Measurable u) (hv : Measurable v)
    (hui : IntegrableOn u (Ici 0)) (hvi : IntegrableOn v (Ici 0)) :
    IntegrableOn (halfLineConv u v) (Ici 0) ∧
      ∫ x in Ici 0, halfLineConv u v x = (∫ x in Ici 0, u x) * (∫ x in Ici 0, v x) := by
  have hup := integrableOn_posPart_Ici hu hui
  have hun := integrableOn_negPart_Ici hu hui
  have hvp := integrableOn_posPart_Ici hv hvi
  have hvn := integrableOn_negPart_Ici hv hvi
  have hipp := integrableOn_halfLineConv_Ici (measurable_posPart hu) (measurable_posPart hv)
    (hf₀ := fun _ _ ↦ le_max_right _ _) (hg₀ := fun _ _ ↦ le_max_right _ _) hup hvp
  have hipn := integrableOn_halfLineConv_Ici (measurable_posPart hu) (measurable_negPart hv)
    (hf₀ := fun _ _ ↦ le_max_right _ _) (hg₀ := fun _ _ ↦ le_max_right _ _) hup hvn
  have hinp := integrableOn_halfLineConv_Ici (measurable_negPart hu) (measurable_posPart hv)
    (hf₀ := fun _ _ ↦ le_max_right _ _) (hg₀ := fun _ _ ↦ le_max_right _ _) hun hvp
  have hinn := integrableOn_halfLineConv_Ici (measurable_negPart hu) (measurable_negPart hv)
    (hf₀ := fun _ _ ↦ le_max_right _ _) (hg₀ := fun _ _ ↦ le_max_right _ _) hun hvn
  have hae : halfLineConv u v =ᵐ[volume.restrict (Ici 0)]
      halfLineConv (posPart u) (posPart v) - halfLineConv (posPart u) (negPart v) -
        halfLineConv (negPart u) (posPart v) + halfLineConv (negPart u) (negPart v) :=
    ae_halfLineConv_decomp_Ici hu hv hui hvi
  refine ⟨(((hipp.sub hipn).sub hinp).add hinn).congr_fun_ae hae.symm, ?_⟩
  have h12 : IntegrableOn
      (fun x ↦ halfLineConv (posPart u) (posPart v) x - halfLineConv (posPart u) (negPart v) x)
      (Ici 0) :=
    hipp.sub hipn
  have h123 : IntegrableOn
      (fun x ↦ halfLineConv (posPart u) (posPart v) x - halfLineConv (posPart u) (negPart v) x -
        halfLineConv (negPart u) (posPart v) x) (Ici 0) :=
    h12.sub hinp
  rw [setIntegral_congr_ae measurableSet_Ici ((ae_restrict_iff' measurableSet_Ici).mp hae)]
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [integral_add h123 hinn, integral_sub h12 hinp, integral_sub hipp hipn,
    setIntegral_Ici_halfLineConv (measurable_posPart hu) (measurable_posPart hv)
      (hf₀ := fun _ _ ↦ le_max_right _ _) (hg₀ := fun _ _ ↦ le_max_right _ _) hup hvp,
    setIntegral_Ici_halfLineConv (measurable_posPart hu) (measurable_negPart hv)
      (hf₀ := fun _ _ ↦ le_max_right _ _) (hg₀ := fun _ _ ↦ le_max_right _ _) hup hvn,
    setIntegral_Ici_halfLineConv (measurable_negPart hu) (measurable_posPart hv)
      (hf₀ := fun _ _ ↦ le_max_right _ _) (hg₀ := fun _ _ ↦ le_max_right _ _) hun hvp,
    setIntegral_Ici_halfLineConv (measurable_negPart hu) (measurable_negPart hv)
      (hf₀ := fun _ _ ↦ le_max_right _ _) (hg₀ := fun _ _ ↦ le_max_right _ _) hun hvn]
  have hu_eq : ∫ x in Ici 0, u x = (∫ x in Ici 0, posPart u x) - ∫ x in Ici 0, negPart u x := by
    rw [← integral_sub hup hun]
    refine setIntegral_congr_fun measurableSet_Ici fun y _ ↦ ?_
    simp only [posPart, negPart]
    rcases le_total 0 (u y) with huy | huy
    · simp [max_eq_left huy, max_eq_right (neg_nonpos.mpr huy)]
    · simp [max_eq_right huy, max_eq_left (neg_nonneg.mpr huy)]
  have hv_eq : ∫ x in Ici 0, v x = (∫ x in Ici 0, posPart v x) - ∫ x in Ici 0, negPart v x := by
    rw [← integral_sub hvp hvn]
    refine setIntegral_congr_fun measurableSet_Ici fun y _ ↦ ?_
    simp only [posPart, negPart]
    rcases le_total 0 (v y) with hvy | hvy
    · simp [max_eq_left hvy, max_eq_right (neg_nonpos.mpr hvy)]
    · simp [max_eq_right hvy, max_eq_left (neg_nonneg.mpr hvy)]
  rw [hu_eq, hv_eq]
  ring

private lemma exists_measurable_ae_eq_Ioi_of_integrableOn {f : ℝ → ℝ} {p : ℝ}
    (hf : IntegrableOn (fun t ↦ Real.exp (-p * t) * f t) (Ioi 0)) :
    ∃ f₀ : ℝ → ℝ, Measurable f₀ ∧ f =ᵐ[volume.restrict (Ioi 0)] f₀ := by
  let F : ℝ → ℝ := (Ioi 0).indicator (hf.aestronglyMeasurable.mk _)
  refine ⟨fun t ↦ Real.exp (p * t) * F t,
    (by fun_prop : Measurable fun t : ℝ ↦ Real.exp (p * t)).mul
      (hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator measurableSet_Ioi), ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hf.aestronglyMeasurable.ae_eq_mk] with t ht hmk
  simp only [F, indicator_of_mem ht, ← hmk, ← mul_assoc, ← Real.exp_add]
  have h0 : p * t + -p * t = 0 := by ring
  rw [h0, Real.exp_zero, one_mul]

/-- Exponential integrability on $(0, \infty)$ is preserved under half-line convolution. -/
theorem integrableOn_exp_neg_mul_halfLineConv {f g : ℝ → ℝ} {p : ℝ}
    (hf : IntegrableOn (fun t ↦ Real.exp (-p * t) * f t) (Ioi 0))
    (hg : IntegrableOn (fun t ↦ Real.exp (-p * t) * g t) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-p * t) * halfLineConv f g t) (Ioi 0) := by
  obtain ⟨f₀, hf₀m, hf₀ae⟩ := exists_measurable_ae_eq_Ioi_of_integrableOn hf
  obtain ⟨g₀, hg₀m, hg₀ae⟩ := exists_measurable_ae_eq_Ioi_of_integrableOn hg
  let u : ℝ → ℝ := fun t ↦ Real.exp (-p * t) * f₀ t
  let v : ℝ → ℝ := fun t ↦ Real.exp (-p * t) * g₀ t
  have hum : Measurable u := (by fun_prop : Measurable fun t : ℝ ↦ Real.exp (-p * t)).mul hf₀m
  have hvm : Measurable v := (by fun_prop : Measurable fun t : ℝ ↦ Real.exp (-p * t)).mul hg₀m
  have hui : IntegrableOn u (Ici 0) := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    exact hf.congr_fun_ae (hf₀ae.mono fun t ht ↦ by dsimp [u]; rw [ht])
  have hvi : IntegrableOn v (Ici 0) := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    exact hg.congr_fun_ae (hg₀ae.mono fun t ht ↦ by dsimp [v]; rw [ht])
  have hconv_eq : ∀ t : ℝ, Real.exp (-p * t) * halfLineConv f g t = halfLineConv u v t := by
    intro t
    rw [halfLineConv_eq_of_ae_eq_Ioi hf₀ae hg₀ae t, halfLineConv_apply, halfLineConv_apply,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
    dsimp [u, v]
    calc Real.exp (-p * t) * (f₀ y * g₀ (t - y))
        = (Real.exp (-p * y) * Real.exp (-p * (t - y))) * (f₀ y * g₀ (t - y)) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = Real.exp (-p * y) * f₀ y * (Real.exp (-p * (t - y)) * g₀ (t - y)) := by ring
  rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici]
  exact (integrableOn_and_integral_halfLineConv_Ici hum hvm hui hvi).1.congr_fun
    (fun t _ ↦ (hconv_eq t).symm) measurableSet_Ici

/-- Laplace convolution product identity on $(0, \infty)$:
$\mathcal{L}_{\mathbb{R}}\{f * g\}(p) =
\mathcal{L}_{\mathbb{R}}\{f\}(p)\,\mathcal{L}_{\mathbb{R}}\{g\}(p)$. -/
theorem realLaplaceTransform_halfLineConv {f g : ℝ → ℝ} {p : ℝ}
    (hf : IntegrableOn (fun t ↦ Real.exp (-p * t) * f t) (Ioi 0))
    (hg : IntegrableOn (fun t ↦ Real.exp (-p * t) * g t) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform (halfLineConv f g) p =
      LaplaceTransform.realLaplaceTransform f p * LaplaceTransform.realLaplaceTransform g p := by
  obtain ⟨f₀, hf₀m, hf₀ae⟩ := exists_measurable_ae_eq_Ioi_of_integrableOn hf
  obtain ⟨g₀, hg₀m, hg₀ae⟩ := exists_measurable_ae_eq_Ioi_of_integrableOn hg
  let u : ℝ → ℝ := fun t ↦ Real.exp (-p * t) * f₀ t
  let v : ℝ → ℝ := fun t ↦ Real.exp (-p * t) * g₀ t
  have hum : Measurable u := (by fun_prop : Measurable fun t : ℝ ↦ Real.exp (-p * t)).mul hf₀m
  have hvm : Measurable v := (by fun_prop : Measurable fun t : ℝ ↦ Real.exp (-p * t)).mul hg₀m
  have hui : IntegrableOn u (Ici 0) := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    exact hf.congr_fun_ae (hf₀ae.mono fun t ht ↦ by dsimp [u]; rw [ht])
  have hvi : IntegrableOn v (Ici 0) := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    exact hg.congr_fun_ae (hg₀ae.mono fun t ht ↦ by dsimp [v]; rw [ht])
  have hconv_eq : ∀ t : ℝ, Real.exp (-p * t) * halfLineConv f g t = halfLineConv u v t := by
    intro t
    rw [halfLineConv_eq_of_ae_eq_Ioi hf₀ae hg₀ae t, halfLineConv_apply, halfLineConv_apply,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
    dsimp [u, v]
    calc Real.exp (-p * t) * (f₀ y * g₀ (t - y))
        = (Real.exp (-p * y) * Real.exp (-p * (t - y))) * (f₀ y * g₀ (t - y)) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = Real.exp (-p * y) * f₀ y * (Real.exp (-p * (t - y)) * g₀ (t - y)) := by ring
  rw [LaplaceTransform.realLaplaceTransform_def, LaplaceTransform.realLaplaceTransform_def,
    LaplaceTransform.realLaplaceTransform_def, ← integral_Ici_eq_integral_Ioi,
    ← integral_Ici_eq_integral_Ioi, ← integral_Ici_eq_integral_Ioi,
    setIntegral_congr_fun measurableSet_Ici fun t _ ↦ hconv_eq t,
    (integrableOn_and_integral_halfLineConv_Ici hum hvm hui hvi).2]
  congr 1
  · rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
    exact integral_congr_ae
      (hf₀ae.mono fun t ht ↦ by change Real.exp (-p * t) * f₀ t = Real.exp (-p * t) * f t; rw [ht])
  · rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
    exact integral_congr_ae
      (hg₀ae.mono fun t ht ↦ by change Real.exp (-p * t) * g₀ t = Real.exp (-p * t) * g t; rw [ht])

/-- Kernel convolution semigroup identity $\Psi_\alpha * \Psi_\beta = \Psi_{\alpha+\beta}$ on
$(0, \infty)$ for continuous dynamic-memory kernels, proved via Lerch's Laplace uniqueness
theorem. -/
theorem dmk_semigroup_of_continuousOn {Φ : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ} {p₀ α β : ℝ}
    (hΦ : IsDMG Φ) (hΨ : IsDMK Φ Ψ p₀) (hα : 0 < α) (hβ : 0 < β)
    (hc_conv : ContinuousOn (halfLineConv (Ψ α) (Ψ β)) (Ioi 0))
    (hc_sum : ContinuousOn (Ψ (α + β)) (Ioi 0)) :
    EqOn (halfLineConv (Ψ α) (Ψ β)) (Ψ (α + β)) (Ioi 0) := by
  let s₀ : ℝ := p₀ + 1
  have hs₀ : p₀ < s₀ := by dsimp [s₀]; linarith
  have hint_conv : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * halfLineConv (Ψ α) (Ψ β) t)
      (Ioi 0) := by
    simpa [neg_mul] using integrableOn_exp_neg_mul_halfLineConv
      (hΨ.integrableOn hα hs₀) (hΨ.integrableOn hβ hs₀)
  have hint_sum : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * Ψ (α + β) t) (Ioi 0) := by
    simpa [neg_mul] using hΨ.integrableOn (add_pos hα hβ) hs₀
  refine eq_of_laplace_eq_of_continuousOn hc_conv hc_sum hint_conv hint_sum fun s hs ↦ ?_
  have hps : p₀ < s := hs₀.trans_le hs
  have hs_pos : 0 < s := lt_of_le_of_lt hΨ.nonneg hps
  calc ∫ t in Ioi 0, Real.exp (-(s * t)) * halfLineConv (Ψ α) (Ψ β) t
      = LaplaceTransform.realLaplaceTransform (halfLineConv (Ψ α) (Ψ β)) s := by
        rw [LaplaceTransform.realLaplaceTransform_def]; simp_rw [neg_mul]
    _ = LaplaceTransform.realLaplaceTransform (Ψ α) s *
          LaplaceTransform.realLaplaceTransform (Ψ β) s :=
        realLaplaceTransform_halfLineConv (hΨ.integrableOn hα hps) (hΨ.integrableOn hβ hps)
    _ = (Φ s) ^ (-α) * (Φ s) ^ (-β) := by
        rw [hΨ.laplace_eq hα hps, hΨ.laplace_eq hβ hps]
    _ = (Φ s) ^ (-(α + β)) := by
        rw [← Real.rpow_add (hΦ s hs_pos), neg_add]
    _ = LaplaceTransform.realLaplaceTransform (Ψ (α + β)) s :=
        (hΨ.laplace_eq (add_pos hα hβ) hps).symm
    _ = ∫ t in Ioi 0, Real.exp (-(s * t)) * Ψ (α + β) t := by
        rw [LaplaceTransform.realLaplaceTransform_def]; simp_rw [neg_mul]

section SemigroupOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Semigroup property of the dynamic-memory fractional integral on a real Banach space:
$(\mathcal{I}_\Phi^\alpha (\mathcal{I}_\Phi^\beta x))(t) = (\mathcal{I}_\Phi^{\alpha+\beta} x)(t)$
for $\alpha, \beta > 0$ and $x$ continuous on $[0, t]$. -/
theorem dmfi_semigroup {Φ : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ} {p₀ α β t : ℝ} {x : ℝ → E}
    (hΨ : IsAdmissibleDMG Φ Ψ p₀) (hα : 0 < α) (hβ : 0 < β) (ht : 0 ≤ t)
    (hx : ContinuousOn x (Icc 0 t)) :
    dmfi (Ψ α) (dmfi (Ψ β) x) t = dmfi (Ψ (α + β)) x t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hα_int : IntegrableOn (Ψ α) (Ioo 0 t) := hΨ.integrableOn hα ht_pos
    have hβ_int : IntegrableOn (Ψ β) (Ioo 0 t) := hΨ.integrableOn hβ ht_pos
    let ψ₁ : ℝ → ℝ := (Ioo 0 t).indicator (hα_int.aestronglyMeasurable.mk _)
    let ψ₂ : ℝ → ℝ := (Ioo 0 t).indicator (hβ_int.aestronglyMeasurable.mk _)
    have hψ₁_meas : Measurable ψ₁ :=
      hα_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator measurableSet_Ioo
    have hψ₂_meas : Measurable ψ₂ :=
      hβ_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator measurableSet_Ioo
    have hψ₁_ae : Ψ α =ᵐ[volume.restrict (Ioo 0 t)] ψ₁ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        hα_int.aestronglyMeasurable.ae_eq_mk] with r hr hmk
      simp [ψ₁, indicator_of_mem hr, hmk]
    have hψ₂_ae : Ψ β =ᵐ[volume.restrict (Ioo 0 t)] ψ₂ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        hβ_int.aestronglyMeasurable.ae_eq_mk] with r hr hmk
      simp [ψ₂, indicator_of_mem hr, hmk]
    have hψ₂_int : IntegrableOn ψ₂ (Ioo 0 t) := hβ_int.congr_fun_ae hψ₂_ae
    obtain ⟨M, hM_bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
    let M₀ : ℝ := max M 0
    have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
    have hx_bound : ∀ s ∈ Icc 0 t, ‖x s‖ ≤ M₀ := fun s hs ↦ (hM_bound s hs).trans (le_max_left _ _)
    let μ : Measure ℝ := volume.restrict (Ioo 0 t)
    let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 < q.1}
    have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
    let xext : ℝ → E := Function.extend Subtype.val ((Icc 0 t).domRestrict x) 0
    have hxext_meas : StronglyMeasurable xext :=
      (MeasurableEmbedding.subtype_coe measurableSet_Icc).stronglyMeasurable_extend
        hx.domRestrict.stronglyMeasurable stronglyMeasurable_const
    have hxext_eq : ∀ s ∈ Icc 0 t, xext s = x s := fun s hs ↦
      Subtype.val_injective.extend_apply ((Icc 0 t).domRestrict x) 0 ⟨s, hs⟩
    let K : ℝ × ℝ → E := S.indicator fun q ↦ (ψ₁ (t - q.1) * ψ₂ (q.1 - q.2)) • xext q.2
    have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
      refine AEStronglyMeasurable.indicator ?_ hS
      have hm1 : Measurable fun q : ℝ × ℝ ↦ ψ₁ (t - q.1) :=
        hψ₁_meas.comp (measurable_const.sub measurable_fst)
      have hm2 : Measurable fun q : ℝ × ℝ ↦ ψ₂ (q.1 - q.2) :=
        hψ₂_meas.comp (measurable_fst.sub measurable_snd)
      exact (hm1.mul hm2).aestronglyMeasurable.smul
        (hxext_meas.comp_measurable measurable_snd).aestronglyMeasurable
    have hK_slice_u : ∀ u ∈ Ioo 0 t, ∀ s ∈ Ioo 0 t,
        K (u, s) = (Ioo 0 u).indicator (fun s ↦ (ψ₁ (t - u) * ψ₂ (u - s)) • x s) s := by
      intro u hu s hs
      dsimp only [K, S]
      by_cases hsu : s < u
      · have hmem : s ∈ Ioo 0 u := ⟨hs.1, hsu⟩
        simp [hsu, indicator_of_mem hmem, hxext_eq s (Ioo_subset_Icc_self hs)]
      · simp [hsu]
    have hK_int : IntegrableOn K (Ioo 0 t ×ˢ Ioo 0 t) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict, integrable_prod_iff hK_meas]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hsub : Ioo 0 u ⊆ Ioo 0 t := Ioo_subset_Ioo_right hu.2.le
        have hψ₂_sub : IntegrableOn (fun s ↦ ψ₂ (u - s)) (Ioo 0 u) := by
          have hmp : MeasurePreserving (fun s : ℝ ↦ u - s) volume volume :=
            Measure.measurePreserving_sub_left volume u
          have hpre : (fun s : ℝ ↦ u - s) ⁻¹' Ioo 0 u = Ioo 0 u := by
            ext s; simp only [mem_preimage, mem_Ioo]
            constructor <;> intro h <;> constructor <;> linarith
          rw [IntegrableOn, ← hpre]
          exact (hmp.integrableOn_comp_preimage (Homeomorph.subLeft u).measurableEmbedding).mpr
            (hψ₂_int.mono_set hsub)
        have hint_u : Integrable ((Ioo 0 u).indicator
            (fun s ↦ (ψ₁ (t - u) * ψ₂ (u - s)) • x s)) μ := by
          rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
            Measure.restrict_restrict_of_subset hsub]
          have hsmul : IntegrableOn (fun s ↦ ψ₂ (u - s) • x s) (Ioo 0 u) := by
            refine (hψ₂_sub.norm.mul_const M₀).mono' ?_ ?_
            · exact (hψ₂_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.smul
                (((hx.mono (Icc_subset_Icc_right hu.2.le)).mono
                  Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
            · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left
                (hx_bound s ⟨hs.1.le, hs.2.le.trans hu.2.le⟩) (abs_nonneg _)
          have hsmul' : IntegrableOn (fun s ↦ ψ₁ (t - u) • (ψ₂ (u - s) • x s)) (Ioo 0 u) :=
            hsmul.smul (ψ₁ (t - u))
          simpa [IntegrableOn, smul_smul] using hsmul'
        exact hint_u.congr (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          exact (hK_slice_u u hu s hs).symm)
      · let C : ℝ := M₀ * ∫ r in Ioo 0 t, |ψ₂ r|
        have hdom : Integrable (fun u : ℝ ↦ |ψ₁ (t - u)| * C) μ := by
          have hmp : MeasurePreserving (fun u : ℝ ↦ t - u) volume volume :=
            Measure.measurePreserving_sub_left volume t
          have hpre : (fun u : ℝ ↦ t - u) ⁻¹' Ioo 0 t = Ioo 0 t := by
            ext u; simp only [mem_preimage, mem_Ioo]
            constructor <;> intro h <;> constructor <;> linarith
          have hψ₁_t : Integrable (fun u : ℝ ↦ ψ₁ (t - u)) μ := by
            rw [← IntegrableOn, ← hpre]
            exact (hmp.integrableOn_comp_preimage (Homeomorph.subLeft t).measurableEmbedding).mpr
              (hα_int.congr_fun_ae hψ₁_ae)
          exact hψ₁_t.norm.mul_const C
        refine hdom.mono' hK_meas.norm.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hsub : Ioo 0 u ⊆ Ioo 0 t := Ioo_subset_Ioo_right hu.2.le
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have heq_norm : ∫ s, ‖K (u, s)‖ ∂μ =
            ∫ s in Ioo 0 u, |ψ₁ (t - u)| * (|ψ₂ (u - s)| * ‖x s‖) := by
          calc ∫ s, ‖K (u, s)‖ ∂μ
              = ∫ s, (Ioo 0 u).indicator
                  (fun s ↦ |ψ₁ (t - u)| * (|ψ₂ (u - s)| * ‖x s‖)) s ∂μ := by
                refine integral_congr_ae ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                rw [hK_slice_u u hu s hs, norm_indicator_eq_indicator_norm]
                by_cases hsu : s ∈ Ioo 0 u
                · simp [indicator_of_mem hsu, norm_smul, Real.norm_eq_abs, mul_assoc]
                · simp [indicator_of_notMem hsu]
            _ = _ := by
              rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
        rw [heq_norm, integral_const_mul]
        have hinner : ∫ s in Ioo 0 u, |ψ₂ (u - s)| * ‖x s‖ ≤ C := by
          have hmp : MeasurePreserving (fun s : ℝ ↦ u - s) volume volume :=
            Measure.measurePreserving_sub_left volume u
          have hpre : (fun s : ℝ ↦ u - s) ⁻¹' Ioo 0 u = Ioo 0 u := by
            ext s; simp only [mem_preimage, mem_Ioo]
            constructor <;> intro h <;> constructor <;> linarith
          have hψ₂_sub : IntegrableOn (fun s ↦ |ψ₂ (u - s)|) (Ioo 0 u) := by
            rw [IntegrableOn, ← hpre]
            exact (hmp.integrableOn_comp_preimage (Homeomorph.subLeft u).measurableEmbedding).mpr
              (IntegrableOn.mono_set hψ₂_int.norm hsub)
          have h1 : ∫ s in Ioo 0 u, |ψ₂ (u - s)| * ‖x s‖ ≤
              ∫ s in Ioo 0 u, |ψ₂ (u - s)| * M₀ := by
            refine setIntegral_mono_on ?_ (hψ₂_sub.mul_const M₀) measurableSet_Ioo fun s hs ↦ ?_
            · refine (hψ₂_sub.mul_const M₀).mono' ?_ ?_
              · exact (hψ₂_meas.comp
                  (measurable_const.sub measurable_id)).norm.aestronglyMeasurable.mul
                  (((hx.mono (Icc_subset_Icc_right hu.2.le)).mono
                    Ioo_subset_Icc_self).norm.aestronglyMeasurable measurableSet_Ioo)
              · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
                exact mul_le_mul_of_nonneg_left
                  (hx_bound s ⟨hs.1.le, hs.2.le.trans hu.2.le⟩) (abs_nonneg _)
            · exact mul_le_mul_of_nonneg_left
                (hx_bound s ⟨hs.1.le, hs.2.le.trans hu.2.le⟩) (abs_nonneg _)
          have h2 : ∫ s in Ioo 0 u, |ψ₂ (u - s)| * M₀ = M₀ * ∫ r in Ioo 0 u, |ψ₂ r| := by
            rw [integral_mul_const, mul_comm]
            congr 1
            have htr : ∫ r in Ioo 0 u, |ψ₂ r| =
                ∫ s in (fun s : ℝ ↦ u - s) ⁻¹' Ioo 0 u, |ψ₂ (u - s)| :=
              (hmp.setIntegral_preimage_emb (Homeomorph.subLeft u).measurableEmbedding
                (fun r ↦ |ψ₂ r|) (Ioo 0 u)).symm
            rw [htr, hpre]
          refine h1.trans (h2.trans_le ?_)
          exact mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hψ₂_int.norm (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
              hsub.eventuallySubset) hM₀_nn
        exact mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
    have hlhs : dmfi (Ψ α) (dmfi (Ψ β) x) t = ∫ u in Ioo 0 t, ∫ s in Ioo 0 t, K (u, s) := by
      rw [dmfi_def]
      have hψ₁_sub : ∀ᵐ u ∂(volume.restrict (Ioo 0 t)), Ψ α (t - u) = ψ₁ (t - u) := by
        have hnull : volume ({r : ℝ | Ψ α r ≠ ψ₁ r} ∩ Ioo 0 t) = 0 := by
          have heq_set : {r : ℝ | Ψ α r ≠ ψ₁ r} ∩ Ioo 0 t =
              {r : ℝ | ¬(r ∈ Ioo 0 t → Ψ α r = ψ₁ r)} := by
            ext r; simp only [mem_inter_iff, mem_ofPred_eq, ne_eq, mem_Ioo, not_imp]; tauto
          rw [heq_set, ← ae_iff, ← ae_restrict_iff' measurableSet_Ioo]
          exact hψ₁_ae
        have hmp : MeasurePreserving (fun u : ℝ ↦ t - u) volume volume :=
          Measure.measurePreserving_sub_left volume t
        have hpre : volume ((fun u : ℝ ↦ t - u) ⁻¹' ({r : ℝ | Ψ α r ≠ ψ₁ r} ∩ Ioo 0 t)) = 0 := by
          rw [hmp.measure_preimage_emb (Homeomorph.subLeft t).measurableEmbedding, hnull]
        rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
        refine measure_mono_null (fun u hu ↦ ?_) hpre
        simp only [mem_ofPred_eq, mem_inter_iff, mem_Ioo, mem_preimage, not_imp] at hu ⊢
        exact ⟨hu.2, sub_pos.mpr hu.1.2, sub_lt_self t hu.1.1⟩
      refine setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hψ₁_sub] with u hu h1u
      have hsub : Ioo 0 u ⊆ Ioo 0 t := Ioo_subset_Ioo_right hu.2.le
      have hψ₂_sub : ∀ᵐ s ∂(volume.restrict (Ioo 0 u)), Ψ β (u - s) = ψ₂ (u - s) := by
        have hnull : volume ({r : ℝ | Ψ β r ≠ ψ₂ r} ∩ Ioo 0 t) = 0 := by
          have heq_set : {r : ℝ | Ψ β r ≠ ψ₂ r} ∩ Ioo 0 t =
              {r : ℝ | ¬(r ∈ Ioo 0 t → Ψ β r = ψ₂ r)} := by
            ext r; simp only [mem_inter_iff, mem_ofPred_eq, ne_eq, mem_Ioo, not_imp]; tauto
          rw [heq_set, ← ae_iff, ← ae_restrict_iff' measurableSet_Ioo]
          exact hψ₂_ae
        have hmp : MeasurePreserving (fun s : ℝ ↦ u - s) volume volume :=
          Measure.measurePreserving_sub_left volume u
        have hpre : volume ((fun s : ℝ ↦ u - s) ⁻¹' ({r : ℝ | Ψ β r ≠ ψ₂ r} ∩ Ioo 0 t)) = 0 := by
          rw [hmp.measure_preimage_emb (Homeomorph.subLeft u).measurableEmbedding, hnull]
        rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
        refine measure_mono_null (fun s hs ↦ ?_) hpre
        simp only [mem_ofPred_eq, mem_inter_iff, mem_Ioo, mem_preimage, not_imp] at hs ⊢
        exact ⟨hs.2, sub_pos.mpr hs.1.2, (sub_lt_self u hs.1.1).trans hu.2⟩
      have hinner_eq : dmfi (Ψ β) x u = ∫ s in Ioo 0 u, ψ₂ (u - s) • x s := by
        rw [dmfi_def]
        refine setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp ?_)
        filter_upwards [hψ₂_sub] with s hs; rw [hs]
      have hslice : ∫ s in Ioo 0 t, K (u, s) =
          ∫ s in Ioo 0 t, (Ioo 0 u).indicator (fun s ↦ (ψ₁ (t - u) * ψ₂ (u - s)) • x s) s :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ hK_slice_u u hu s hs
      rw [h1u, hinner_eq, hslice, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset hsub]
      simp_rw [mul_smul]
      rw [integral_smul]
    have hrhs : ∫ s in Ioo 0 t, ∫ u in Ioo 0 t, K (u, s) = dmfi (Ψ (α + β)) x t := by
      rw [dmfi_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsub : Ioo s t ⊆ Ioo 0 t := Ioo_subset_Ioo_left hs.1.le
      have hslice : ∫ u in Ioo 0 t, K (u, s) =
          ∫ u in Ioo 0 t, (Ioo s t).indicator (fun u ↦ (ψ₁ (t - u) * ψ₂ (u - s)) • x s) u := by
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        dsimp only [K, S]
        by_cases hsu : s < u
        · have hmem : u ∈ Ioo s t := ⟨hsu, hu.2⟩
          simp [hsu, indicator_of_mem hmem, hxext_eq s (Ioo_subset_Icc_self hs)]
        · simp [hsu]
      rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
        integral_smul_const]
      congr 1
      have hmp : MeasurePreserving (fun r : ℝ ↦ r + s) volume volume :=
        measurePreserving_add_right volume s
      have hpre : (fun r : ℝ ↦ r + s) ⁻¹' Ioo s t = Ioo 0 (t - s) := by
        ext r; simp only [mem_preimage, mem_Ioo]
        constructor <;> intro h <;> constructor <;> linarith
      have hconv_ts : ∫ u in Ioo s t, ψ₁ (t - u) * ψ₂ (u - s) = halfLineConv ψ₁ ψ₂ (t - s) := by
        have htrans : ∫ u in Ioo s t, ψ₁ (t - u) * ψ₂ (u - s) =
            ∫ r in (fun r : ℝ ↦ r + s) ⁻¹' Ioo s t, ψ₁ (t - (r + s)) * ψ₂ ((r + s) - s) :=
          (hmp.setIntegral_preimage_emb (Homeomorph.addRight s).measurableEmbedding _ _).symm
        rw [htrans, hpre, halfLineConv_comm, halfLineConv_apply,
          Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
        refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
        have hsub_eq : t - (r + s) = t - s - r := by ring
        rw [add_sub_cancel_right, hsub_eq, mul_comm]
      have hae_sub : (Ioo 0 (t - s)).indicator ψ₁ =ᵐ[volume.restrict (Ioi 0)]
          (Ioo 0 (t - s)).indicator (Ψ α) := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
        have hsub_ts : Ioo 0 (t - s) ⊆ Ioo 0 t := Ioo_subset_Ioo_right (sub_le_self t hs.1.le)
        have h1 : ∀ᵐ r, r ∈ Ioo 0 t → Ψ α r = ψ₁ r := by
          rwa [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hψ₁_ae
        filter_upwards [h1] with r hr _
        by_cases hmem : r ∈ Ioo 0 (t - s)
        · rw [indicator_of_mem hmem, indicator_of_mem hmem, hr (hsub_ts hmem)]
        · rw [indicator_of_notMem hmem, indicator_of_notMem hmem]
      have hae_sub₂ : (Ioo 0 (t - s)).indicator ψ₂ =ᵐ[volume.restrict (Ioi 0)]
          (Ioo 0 (t - s)).indicator (Ψ β) := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
        have hsub_ts : Ioo 0 (t - s) ⊆ Ioo 0 t := Ioo_subset_Ioo_right (sub_le_self t hs.1.le)
        have h2 : ∀ᵐ r, r ∈ Ioo 0 t → Ψ β r = ψ₂ r := by
          rwa [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hψ₂_ae
        filter_upwards [h2] with r hr _
        by_cases hmem : r ∈ Ioo 0 (t - s)
        · rw [indicator_of_mem hmem, indicator_of_mem hmem, hr (hsub_ts hmem)]
        · rw [indicator_of_notMem hmem, indicator_of_notMem hmem]
      have hconv_eq' : halfLineConv ψ₁ ψ₂ (t - s) = halfLineConv (Ψ α) (Ψ β) (t - s) := by
        have h1 : halfLineConv ψ₁ ψ₂ (t - s) =
            halfLineConv ((Ioo 0 (t - s)).indicator ψ₁)
              ((Ioo 0 (t - s)).indicator ψ₂) (t - s) := by
          rw [halfLineConv_apply, halfLineConv_apply,
            Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
          refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
          have hr' : t - s - r ∈ Ioo 0 (t - s) := ⟨sub_pos.mpr hr.2, sub_lt_self _ hr.1⟩
          rw [indicator_of_mem hr, indicator_of_mem hr']
        have h2 : halfLineConv (Ψ α) (Ψ β) (t - s) =
            halfLineConv ((Ioo 0 (t - s)).indicator (Ψ α))
              ((Ioo 0 (t - s)).indicator (Ψ β)) (t - s) := by
          rw [halfLineConv_apply, halfLineConv_apply,
            Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
          refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
          have hr' : t - s - r ∈ Ioo 0 (t - s) := ⟨sub_pos.mpr hr.2, sub_lt_self _ hr.1⟩
          rw [indicator_of_mem hr, indicator_of_mem hr']
        rw [h1, h2, halfLineConv_eq_of_ae_eq_Ioi hae_sub hae_sub₂]
      rw [hconv_ts, hconv_eq', hΨ.semigroup hα hβ (sub_pos.mpr hs.2)]
    rw [hlhs, ← setIntegral_prod K hK_int, ← setIntegral_prod_swap,
      setIntegral_prod (fun q : ℝ × ℝ ↦ K q.swap) hK_int.swap]
    exact hrhs

/-- Commutativity of the dynamic-memory fractional integral on a real Banach space:
$(\mathcal{I}_\Phi^\alpha (\mathcal{I}_\Phi^\beta x))(t) =
(\mathcal{I}_\Phi^\beta (\mathcal{I}_\Phi^\alpha x))(t)$. -/
theorem dmfi_comm {Φ : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ} {p₀ α β t : ℝ} {x : ℝ → E}
    (hΨ : IsAdmissibleDMG Φ Ψ p₀) (hα : 0 < α) (hβ : 0 < β) (ht : 0 ≤ t)
    (hx : ContinuousOn x (Icc 0 t)) :
    dmfi (Ψ α) (dmfi (Ψ β) x) t = dmfi (Ψ β) (dmfi (Ψ α) x) t := by
  rw [dmfi_semigroup hΨ hα hβ ht hx, add_comm α β, ← dmfi_semigroup hΨ hβ hα ht hx]

end SemigroupOperators

/-! ### Bernstein Generators, Complete Monotonicity, and Counterexamples -/

/-- If $\Phi$ is a Bernstein function and a dynamic memory generator, then
$p \mapsto \Phi(p)^{-\alpha}$ is completely monotone on $(0, \infty)$ for every $\alpha > 0$. -/
theorem isCompletelyMonotoneOnIoi_rpow_neg_of_isBernsteinFunction {Φ : ℝ → ℝ}
    (hB : TauCeti.IsBernsteinFunction Φ) (hΦ : IsDMG Φ) {α : ℝ} (hα : 0 < α) :
    TauCeti.IsCompletelyMonotoneOnIoi (fun p ↦ (Φ p) ^ (-α)) :=
  (TauCeti.isCompletelyMonotoneOnIoi_rpow_neg hα.le).comp_isBernsteinFunction hB hΦ

/-- Unique Hausdorff–Bernstein–Widder representing measure on $[0, \infty)$ for
$p \mapsto \Phi(p)^{-\alpha}$ when $\Phi$ is a Bernstein dynamic memory generator. -/
theorem existsUnique_representsLaplaceOnIoi_of_isBernsteinFunction {Φ : ℝ → ℝ}
    (hB : TauCeti.IsBernsteinFunction Φ) (hΦ : IsDMG Φ) {α : ℝ} (hα : 0 < α) :
    ∃! μ : Measure ℝ≥0, TauCeti.RepresentsLaplaceOnIoi μ (fun p ↦ (Φ p) ^ (-α)) :=
  (TauCeti.hausdorff_bernstein_widder_onIoi_existsUnique _).mp
    (isCompletelyMonotoneOnIoi_rpow_neg_of_isBernsteinFunction hB hΦ hα)

/-- Nonnegativity of a continuous dynamic-memory kernel $\Psi_\alpha$ on $(0, \infty)$ generated
with abscissa $p_0 = 0$ by a Bernstein dynamic memory generator $\Phi$, proved via uniqueness in
the Hausdorff–Bernstein–Widder representation theorem. -/
theorem dmk_nonneg_of_isBernsteinFunction {Φ : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ} {α : ℝ}
    (hB : TauCeti.IsBernsteinFunction Φ) (hΦ : IsDMG Φ) (hΨ : IsDMK Φ Ψ 0)
    (hα : 0 < α) (hc : ContinuousOn (Ψ α) (Ioi 0)) :
    ∀ t > 0, 0 ≤ Ψ α t := by
  obtain ⟨μ, hμ, _⟩ := existsUnique_representsLaplaceOnIoi_of_isBernsteinFunction hB hΦ hα
  let fp : ℝ → ℝ := (Ioi 0).indicator (posPart (Ψ α))
  let fn : ℝ → ℝ := (Ioi 0).indicator (negPart (Ψ α))
  have hcm : Continuous (fun t : ℝ ↦ max t 0) := continuous_id.max continuous_const
  have hfpc : ContinuousOn (posPart (Ψ α)) (Ioi 0) := hcm.comp_continuousOn hc
  have hfnc : ContinuousOn (negPart (Ψ α)) (Ioi 0) := hcm.comp_continuousOn hc.neg
  have hmeas_ind : ∀ {g : ℝ → ℝ}, ContinuousOn g (Ioi 0) → Measurable ((Ioi 0).indicator g) := by
    intro g hgc
    have heq : (Ioi (0 : ℝ)).indicator g =
        Function.extend Subtype.val ((Ioi (0 : ℝ)).domRestrict g) 0 := by
      ext t
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem ht]
        exact (Subtype.val_injective.extend_apply ((Ioi (0 : ℝ)).domRestrict g) 0 ⟨t, ht⟩).symm
      · rw [indicator_of_notMem ht,
          Function.extend_apply' _ _ _ (by rintro ⟨⟨y, hy⟩, rfl⟩; exact ht hy)]
        rfl
    rw [heq]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurable_extend
      hgc.domRestrict.measurable measurable_const
  have hfpm : Measurable fp := hmeas_ind hfpc
  have hfnm : Measurable fn := hmeas_ind hfnc
  have hfp_nn : ∀ t, 0 ≤ fp t := fun t ↦ indicator_nonneg (fun _ _ ↦ le_max_right _ _) t
  have hfn_nn : ∀ t, 0 ≤ fn t := fun t ↦ indicator_nonneg (fun _ _ ↦ le_max_right _ _) t
  let fpn : ℝ → ℝ≥0 := Real.toNNReal ∘ fp
  let fnn : ℝ → ℝ≥0 := Real.toNNReal ∘ fn
  have hfpnm : Measurable fpn := measurable_real_toNNReal.comp hfpm
  have hfnnm : Measurable fnn := measurable_real_toNNReal.comp hfnm
  let νp : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun t ↦ ENNReal.ofReal (fp t)
  let νn : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun t ↦ ENNReal.ofReal (fn t)
  let μp : Measure ℝ≥0 := νp.map Real.toNNReal
  let μn : Measure ℝ≥0 := νn.map Real.toNNReal
  have hint_pos : ∀ p > 0,
      Integrable (fun x : ℝ≥0 ↦ Real.exp (-(p * (x : ℝ)))) μp ∧
        TauCeti.laplaceTransform μp p = ∫ t in Ioi 0, Real.exp (-p * t) * fp t := by
    intro p hp
    have hint_t : IntegrableOn (fun t ↦ Real.exp (-p * t) * fp t) (Ioi 0) := by
      refine (hΨ.integrableOn hα hp).norm.mono'
        ((by fun_prop : Measurable fun t : ℝ ↦ Real.exp (-p * t)).mul hfpm).aestronglyMeasurable
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (by simp [fp, posPart, indicator_of_mem ht])]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      simp only [fp, posPart, indicator_of_mem ht]
      exact max_le (le_abs_self _) (abs_nonneg _)
    have hmeas_toNN : AEMeasurable Real.toNNReal νp := measurable_real_toNNReal.aemeasurable
    have hint_ν : Integrable (fun t : ℝ ↦ Real.exp (-(p * ((Real.toNNReal t : ℝ≥0) : ℝ)))) νp := by
      change Integrable _ ((volume.restrict (Ioi 0)).withDensity fun t ↦ (fpn t : ℝ≥0∞))
      rw [integrable_withDensity_iff_integrable_smul hfpnm]
      refine hint_t.congr_fun_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.coe_toNNReal t (mem_Ioi.mp ht).le, NNReal.smul_def, smul_eq_mul]
      dsimp [fpn]
      rw [max_eq_left (hfp_nn t), mul_comm, neg_mul]
    refine ⟨(integrable_map_measure
      (by fun_prop : Continuous fun x : ℝ≥0 ↦ Real.exp (-(p * (x : ℝ)))).aestronglyMeasurable
      hmeas_toNN).mpr hint_ν, ?_⟩
    rw [TauCeti.laplaceTransform_apply, integral_map hmeas_toNN
      (by fun_prop : Continuous fun x : ℝ≥0 ↦ Real.exp (-(p * (x : ℝ)))).aestronglyMeasurable]
    change ∫ x : ℝ, Real.exp (-(p * ((Real.toNNReal x : ℝ≥0) : ℝ))) ∂
      ((volume.restrict (Ioi 0)).withDensity fun t ↦ (fpn t : ℝ≥0∞)) = _
    rw [integral_withDensity_eq_integral_smul hfpnm]
    refine setIntegral_congr_ae measurableSet_Ioi ((ae_restrict_iff' measurableSet_Ioi).mp ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.coe_toNNReal t (mem_Ioi.mp ht).le, NNReal.smul_def, smul_eq_mul]
    dsimp [fpn]
    rw [max_eq_left (hfp_nn t), mul_comm, neg_mul]
  have hint_neg : ∀ p > 0,
      Integrable (fun x : ℝ≥0 ↦ Real.exp (-(p * (x : ℝ)))) μn ∧
        TauCeti.laplaceTransform μn p = ∫ t in Ioi 0, Real.exp (-p * t) * fn t := by
    intro p hp
    have hint_t : IntegrableOn (fun t ↦ Real.exp (-p * t) * fn t) (Ioi 0) := by
      refine (hΨ.integrableOn hα hp).norm.mono'
        ((by fun_prop : Measurable fun t : ℝ ↦ Real.exp (-p * t)).mul hfnm).aestronglyMeasurable
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (by simp [fn, negPart, indicator_of_mem ht])]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      simp only [fn, negPart, indicator_of_mem ht]
      exact max_le (neg_le_abs _) (abs_nonneg _)
    have hmeas_toNN : AEMeasurable Real.toNNReal νn := measurable_real_toNNReal.aemeasurable
    have hint_ν : Integrable (fun t : ℝ ↦ Real.exp (-(p * ((Real.toNNReal t : ℝ≥0) : ℝ)))) νn := by
      change Integrable _ ((volume.restrict (Ioi 0)).withDensity fun t ↦ (fnn t : ℝ≥0∞))
      rw [integrable_withDensity_iff_integrable_smul hfnnm]
      refine hint_t.congr_fun_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.coe_toNNReal t (mem_Ioi.mp ht).le, NNReal.smul_def, smul_eq_mul]
      dsimp [fnn]
      rw [max_eq_left (hfn_nn t), mul_comm, neg_mul]
    refine ⟨(integrable_map_measure
      (by fun_prop : Continuous fun x : ℝ≥0 ↦ Real.exp (-(p * (x : ℝ)))).aestronglyMeasurable
      hmeas_toNN).mpr hint_ν, ?_⟩
    rw [TauCeti.laplaceTransform_apply, integral_map hmeas_toNN
      (by fun_prop : Continuous fun x : ℝ≥0 ↦ Real.exp (-(p * (x : ℝ)))).aestronglyMeasurable]
    change ∫ x : ℝ, Real.exp (-(p * ((Real.toNNReal x : ℝ≥0) : ℝ))) ∂
      ((volume.restrict (Ioi 0)).withDensity fun t ↦ (fnn t : ℝ≥0∞)) = _
    rw [integral_withDensity_eq_integral_smul hfnnm]
    refine setIntegral_congr_ae measurableSet_Ioi ((ae_restrict_iff' measurableSet_Ioi).mp ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.coe_toNNReal t (mem_Ioi.mp ht).le, NNReal.smul_def, smul_eq_mul]
    dsimp [fnn]
    rw [max_eq_left (hfn_nn t), mul_comm, neg_mul]
  have hrep1 : TauCeti.RepresentsLaplaceOnIoi μp (TauCeti.laplaceTransform μp) :=
    TauCeti.representsLaplaceOnIoi_iff.mpr ⟨fun p hp ↦ (hint_pos p hp).1, fun _ _ ↦ rfl⟩
  have hrep2 : TauCeti.RepresentsLaplaceOnIoi (μ + μn) (TauCeti.laplaceTransform μp) := by
    refine TauCeti.representsLaplaceOnIoi_iff.mpr
      ⟨fun p hp ↦ (hμ.integrable hp).add_measure (hint_neg p hp).1, fun p hp ↦ ?_⟩
    have hadd : TauCeti.laplaceTransform (μ + μn) p =
        TauCeti.laplaceTransform μ p + TauCeti.laplaceTransform μn p := by
      simp only [TauCeti.laplaceTransform_apply]
      exact integral_add_measure (hμ.integrable hp) (hint_neg p hp).1
    rw [hadd, ← hμ.eq_laplaceTransform hp, ← hΨ.laplace_eq hα hp,
      LaplaceTransform.realLaplaceTransform_def, (hint_pos p hp).2, (hint_neg p hp).2]
    have hin : IntegrableOn (fun t ↦ Real.exp (-p * t) * fn t) (Ioi 0) := by
      refine (hΨ.integrableOn hα hp).norm.mono'
        ((by fun_prop : Measurable fun t : ℝ ↦ Real.exp (-p * t)).mul hfnm).aestronglyMeasurable
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (by simp [fn, negPart, indicator_of_mem ht])]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      simp only [fn, negPart, indicator_of_mem ht]
      exact max_le (neg_le_abs _) (abs_nonneg _)
    rw [← integral_add (hΨ.integrableOn hα hp) hin]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp only [fp, fn, posPart, negPart, indicator_of_mem ht]
    rcases le_total 0 (Ψ α t) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have hmeas_eq : μp = μ + μn := hrep1.unique hrep2
  let U : Set ℝ := {t ∈ Ioi (0 : ℝ) | Ψ α t < 0}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro r hr
    have h1 : Ioi (0 : ℝ) ∈ 𝓝 r := isOpen_Ioi.mem_nhds hr.1
    have h2 : {t : ℝ | Ψ α t < 0} ∈ 𝓝 r :=
      (hc.continuousAt h1).preimage_mem_nhds (isOpen_Iio.mem_nhds hr.2)
    exact Filter.inter_mem h1 h2
  let S : Set ℝ≥0 := {x : ℝ≥0 | 0 < (x : ℝ) ∧ Ψ α (x : ℝ) < 0}
  have hS_open : IsOpen S := by
    have hpre : S = Subtype.val ⁻¹' U := by
      ext x; rfl
    rw [hpre]
    exact hU_open.preimage continuous_subtype_val
  have hpre_S : Real.toNNReal ⁻¹' S = U := by
    ext t
    simp only [mem_preimage, S, U, mem_ofPred_eq, mem_Ioi]
    constructor
    · intro ⟨h1, h2⟩
      have ht_pos : 0 < t := by
        by_contra hle
        rw [Real.toNNReal_of_nonpos (not_lt.mp hle)] at h1
        exact lt_irrefl _ h1
      rw [Real.coe_toNNReal t ht_pos.le] at h2
      exact ⟨ht_pos, h2⟩
    · intro ⟨ht_pos, h2⟩
      rw [Real.coe_toNNReal t ht_pos.le]
      exact ⟨ht_pos, h2⟩
  have hμp_S : μp S = 0 := by
    rw [Measure.map_apply measurable_real_toNNReal hS_open.measurableSet, hpre_S,
      withDensity_apply _ hU_open.measurableSet,
      Measure.restrict_restrict_of_subset (fun _ (h : _ ∈ U) ↦ h.1)]
    refine (setLIntegral_eq_zero_iff' hU_open.measurableSet hfpm.ennreal_ofReal.aemeasurable).mpr
      ((ae_restrict_iff' hU_open.measurableSet).mp ?_)
    filter_upwards [ae_restrict_mem hU_open.measurableSet] with t ht
    simp [fp, posPart, indicator_of_mem ht.1, max_eq_right ht.2.le]
  have hμn_S : νn U = 0 := by
    have hle : μn S ≤ μp S := by
      rw [hmeas_eq, add_apply]
      exact le_add_self
    have h0 : μn S = 0 := le_antisymm (hle.trans_eq hμp_S) bot_le
    rwa [Measure.map_apply measurable_real_toNNReal hS_open.measurableSet, hpre_S] at h0
  rw [withDensity_apply _ hU_open.measurableSet,
    Measure.restrict_restrict_of_subset (fun _ (h : _ ∈ U) ↦ h.1),
    setLIntegral_eq_zero_iff' hU_open.measurableSet hfnm.ennreal_ofReal.aemeasurable] at hμn_S
  intro t ht
  by_contra hneg
  push Not at hneg
  have ht_mem : t ∈ U := ⟨ht, hneg⟩
  have hvol : volume U = 0 := by
    have hsub : U ⊆ {r : ℝ | r ∈ U → ENNReal.ofReal (fn r) = 0}ᶜ := by
      intro r hr hr'
      have h0 : fn r ≤ 0 := ENNReal.ofReal_eq_zero.mp (hr' hr)
      have hpos : 0 < fn r := by
        simp only [fn, negPart, indicator_of_mem hr.1]
        exact lt_max_of_lt_left (neg_pos.mpr hr.2)
      linarith
    exact measure_mono_null hsub (ae_iff.mp hμn_S)
  exact (hU_open.measure_ne_zero volume ⟨t, ht_mem⟩) hvol

/-- Counterexample (a): the constant function $\Phi(p) = 1$ is both a Bernstein function and a
dynamic memory generator, yet admits no dynamic-memory kernel $\Psi$ on $(0, \infty)$ because
$\lim_{p \to \infty} \mathcal{L}_{\mathbb{R}}\{\Psi_1\}(p) = 0 \ne 1$. -/
theorem not_exists_dmk_const_one :
    TauCeti.IsBernsteinFunction (fun _ : ℝ ↦ (1 : ℝ)) ∧
      IsDMG (fun _ : ℝ ↦ (1 : ℝ)) ∧
      ¬ ∃ Ψ : ℝ → ℝ → ℝ, IsDMK (fun _ : ℝ ↦ (1 : ℝ)) Ψ 0 := by
  refine ⟨TauCeti.isBernsteinFunction_const zero_le_one, fun _ _ ↦ zero_lt_one, ?_⟩
  rintro ⟨Ψ, hΨ⟩
  have hint₁ : IntegrableOn (fun t : ℝ ↦ Real.exp (-1 * t) * Ψ 1 t) (Ioi 0) :=
    hΨ.integrableOn zero_lt_one zero_lt_one
  have hlim : Tendsto
      (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-((n : ℝ) + 1) * t) * Ψ 1 t)
      atTop (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ ↦ ‖Real.exp (-1 * t) * Ψ 1 t‖)
      (Filter.Eventually.of_forall fun n ↦
        ((by fun_prop : Continuous fun t : ℝ ↦
            Real.exp (-((n : ℝ) + 1) * t)).aestronglyMeasurable.mul
          (by
            have h := hint₁.aestronglyMeasurable
            have heq : (Ψ 1) =
                fun t : ℝ ↦ Real.exp (1 * t) * (Real.exp (-1 * t) * Ψ 1 t) := by
              ext t; rw [← mul_assoc, ← Real.exp_add, show 1 * t + -1 * t = 0 by ring,
                Real.exp_zero, one_mul]
            rw [heq]
            exact (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (1 * t)).aestronglyMeasurable.mul
              h)))
      (Filter.Eventually.of_forall fun n ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
        have ht_pos : 0 < t := ht
        nlinarith [Nat.cast_nonneg (α := ℝ) n])
      hint₁.norm
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := ht
        have hexp : Tendsto (fun n : ℕ ↦ Real.exp ((-1 + -(n : ℝ)) * t)) atTop (𝓝 0) := by
          refine Real.tendsto_exp_atBot.comp ?_
          have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * t) atTop atTop :=
            h1.atTop_mul_const ht_pos
          have h3 : (fun n : ℕ ↦ (-1 + -(n : ℝ)) * t) =
              (fun n : ℕ ↦ -(((n : ℝ) + 1) * t)) := by ext n; ring
          rw [h3]
          exact tendsto_neg_atTop_atBot.comp h2
        simpa using hexp.mul_const (Ψ 1 t))
  rw [integral_zero] at hlim
  have hconst : ∀ n : ℕ,
      (∫ t in Ioi (0 : ℝ), Real.exp (-((n : ℝ) + 1) * t) * Ψ 1 t) = 1 := by
    intro n
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hL := hΨ.laplace_eq zero_lt_one hp
    rw [LaplaceTransform.realLaplaceTransform_def, Real.one_rpow] at hL
    exact hL
  simp_rw [hconst] at hlim
  exact one_ne_zero (tendsto_const_nhds_iff.mp hlim)

/-- Shifted-exponential Bernstein dynamic memory generator
$\Phi(p) = p + (1 - e^{-p})\mathbf{1}_{[0, \infty)}(p)$. -/
def shiftExpGenerator (p : ℝ) : ℝ :=
  p + if 0 ≤ p then 1 - Real.exp (-p) else 0

/-- Unfolding lemma for `shiftExpGenerator`. -/
lemma shiftExpGenerator_def :
    shiftExpGenerator = fun p ↦ p + if 0 ≤ p then 1 - Real.exp (-p) else 0 := by
  ext p; simp only [shiftExpGenerator]

/-- Evaluation lemma for `shiftExpGenerator`. -/
@[simp, grind =] theorem shiftExpGenerator_apply (p : ℝ) :
    shiftExpGenerator p = p + if 0 ≤ p then 1 - Real.exp (-p) else 0 := by
  simp only [shiftExpGenerator]

/-- `shiftExpGenerator` is a Bernstein function. -/
theorem isBernsteinFunction_shiftExpGenerator :
    TauCeti.IsBernsteinFunction shiftExpGenerator := by
  have hsum : TauCeti.IsBernsteinFunction
      ((fun p : ℝ ↦ p) + (fun p : ℝ ↦ 1 - Real.exp (-1 * p))) :=
    TauCeti.isBernsteinFunction_id.add
      (TauCeti.isBernsteinFunction_one_sub_exp_neg_mul zero_le_one)
  refine hsum.congr fun p hp ↦ ?_
  simp [shiftExpGenerator_apply, mem_Ici.mp hp]

/-- `shiftExpGenerator` is a dynamic memory generator. -/
theorem isDMG_shiftExpGenerator : IsDMG shiftExpGenerator := by
  intro p hp
  simp only [shiftExpGenerator_apply]
  split_ifs with h
  · have hexp : Real.exp (-p) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hp)
    linarith
  · exact absurd hp.le h

private def shiftExpTerm (n : ℕ) (t : ℝ) : ℝ :=
  if (n : ℝ) ≤ t then (t - n) ^ n / (n.factorial : ℝ) * Real.exp (-(t - n)) else 0

private lemma shiftExpTerm_nonneg (n : ℕ) (t : ℝ) : 0 ≤ shiftExpTerm n t := by
  dsimp [shiftExpTerm]
  split_ifs with h
  · exact mul_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr h) n) (Nat.cast_nonneg _))
      (Real.exp_pos _).le
  · exact le_rfl

private lemma shiftExpTerm_eq_zero_of_lt {n : ℕ} {t : ℝ} (h : t < n) : shiftExpTerm n t = 0 := by
  simp [shiftExpTerm, not_le.mpr h]

private lemma measurable_shiftExpTerm (n : ℕ) : Measurable (shiftExpTerm n) := by
  have heq : shiftExpTerm n = (Ici (n : ℝ)).indicator
      (fun t : ℝ ↦ (t - n) ^ n / (n.factorial : ℝ) * Real.exp (-(t - n))) := by
    ext t; simp [shiftExpTerm, Set.indicator]
  rw [heq]
  exact (by fun_prop : Measurable fun t : ℝ ↦
    (t - n) ^ n / (n.factorial : ℝ) * Real.exp (-(t - n))).indicator measurableSet_Ici

private lemma summable_shiftExpTerm (t : ℝ) : Summable (fun n : ℕ ↦ shiftExpTerm n t) := by
  refine summable_of_ne_finset_zero (s := Finset.range (⌊max t 0⌋₊ + 1)) fun n hn ↦ ?_
  simp only [Finset.mem_range, not_lt] at hn
  refine shiftExpTerm_eq_zero_of_lt ?_
  have hle : max t 0 < (n : ℝ) := by
    have h1 : (⌊max t 0⌋₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
    linarith [Nat.lt_floor_add_one (max t 0)]
  exact (le_max_left t 0).trans_lt hle

/-- Order-`1` dynamic-memory kernel associated with `shiftExpGenerator`:
$\Psi_1(t) = \sum_{n=0}^{\infty} \frac{(t - n)^n}{n!} e^{-(t - n)} \mathbf{1}_{t \ge n}$. -/
def shiftExpKernel (t : ℝ) : ℝ := ∑' n : ℕ, shiftExpTerm n t

private lemma shiftExpKernel_def : shiftExpKernel = fun t ↦ ∑' n : ℕ, shiftExpTerm n t := by
  ext t; simp only [shiftExpKernel]

private lemma shiftExpKernel_apply (t : ℝ) :
    shiftExpKernel t = ∑' n : ℕ, shiftExpTerm n t := by
  simp only [shiftExpKernel]

private lemma measurable_shiftExpKernel : Measurable shiftExpKernel := by
  unfold shiftExpKernel
  exact Measurable.tsum measurable_shiftExpTerm

/-- On $[0, 2)$, `shiftExpKernel` coincides with the two-piece formula
$\mathbf{1}_{t < 1} e^{-t} + \mathbf{1}_{t \ge 1} (e^{-t} + (t - 1) e^{-(t - 1)})$. -/
theorem shiftExpKernel_eq_of_nonneg_of_lt_two {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 2) :
    shiftExpKernel t =
      if t < 1 then Real.exp (-t) else Real.exp (-t) + (t - 1) * Real.exp (-(t - 1)) := by
  have hzero : ∀ n ∉ Finset.range 2, shiftExpTerm n t = 0 := by
    intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    refine shiftExpTerm_eq_zero_of_lt ?_
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsum : shiftExpKernel t = ∑ n ∈ Finset.range 2, shiftExpTerm n t := by
    rw [shiftExpKernel_apply, tsum_eq_sum hzero]
  rw [hsum, Finset.sum_range_succ, Finset.sum_range_one]
  by_cases ht1 : t < 1
  · simp [shiftExpTerm, ht0, ht1, not_le.mpr ht1]
  · push Not at ht1
    simp [shiftExpTerm, ht0, ht1, not_lt.mpr ht1]

private lemma integrableOn_and_integral_shiftExpTerm (n : ℕ) {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * shiftExpTerm n t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * shiftExpTerm n t) =
        Real.exp (-(n : ℝ) * p) / (p + 1) ^ (n + 1) := by
  have hmp : MeasurePreserving (fun u : ℝ ↦ u + (n : ℝ)) volume volume :=
    measurePreserving_add_right volume (n : ℝ)
  have hpre : (fun u : ℝ ↦ u + (n : ℝ)) ⁻¹' Ici (n : ℝ) = Ici 0 := by
    ext u; simp
  have hbase_int : IntegrableOn
      (fun u : ℝ ↦ (Real.exp (-(n : ℝ) * p) / (n.factorial : ℝ)) *
        (u ^ (((n : ℝ) + 1) - 1) * Real.exp (-((p + 1) * u)))) (Ici 0) := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    exact (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
      (by positivity : (0 : ℝ) < (n : ℝ) + 1) (by linarith : (0 : ℝ) < p + 1)).const_mul _
  have hrew : ∀ u : ℝ,
      Real.exp (-p * (u + (n : ℝ))) *
          (((u + (n : ℝ)) - n) ^ n / (n.factorial : ℝ) * Real.exp (-((u + (n : ℝ)) - n))) =
        (Real.exp (-(n : ℝ) * p) / (n.factorial : ℝ)) *
          (u ^ (((n : ℝ) + 1) - 1) * Real.exp (-((p + 1) * u))) := by
    intro u
    have hsub : (u + (n : ℝ)) - (n : ℝ) = u := by ring
    have hpow : u ^ (((n : ℝ) + 1) - 1) = u ^ n := by
      rw [add_sub_cancel_right, Real.rpow_natCast]
    have hexp_eq : Real.exp (-p * (u + (n : ℝ))) * Real.exp (-u) =
        Real.exp (-(n : ℝ) * p) * Real.exp (-((p + 1) * u)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hsub, hpow]
    calc Real.exp (-p * (u + (n : ℝ))) * (u ^ n / (n.factorial : ℝ) * Real.exp (-u))
        = (Real.exp (-p * (u + (n : ℝ))) * Real.exp (-u)) * (u ^ n / (n.factorial : ℝ)) := by
          ring
      _ = (Real.exp (-(n : ℝ) * p) * Real.exp (-((p + 1) * u))) *
            (u ^ n / (n.factorial : ℝ)) := by rw [hexp_eq]
      _ = (Real.exp (-(n : ℝ) * p) / (n.factorial : ℝ)) * (u ^ n * Real.exp (-((p + 1) * u))) := by
          ring
  have hind : (fun t : ℝ ↦ Real.exp (-p * t) * shiftExpTerm n t) =
      (Ici (n : ℝ)).indicator (fun t : ℝ ↦
        Real.exp (-p * t) * ((t - n) ^ n / (n.factorial : ℝ) * Real.exp (-(t - n)))) := by
    ext t; simp [shiftExpTerm, Set.indicator]
  have hsub_Ici : Ici (n : ℝ) ⊆ Ici 0 := Ici_subset_Ici.mpr (Nat.cast_nonneg n)
  have hint_comp : IntegrableOn
      ((fun t : ℝ ↦ Real.exp (-p * t) * ((t - n) ^ n / (n.factorial : ℝ) * Real.exp (-(t - n)))) ∘
        fun u : ℝ ↦ u + (n : ℝ)) ((fun u : ℝ ↦ u + (n : ℝ)) ⁻¹' Ici (n : ℝ)) := by
    rw [hpre]
    exact hbase_int.congr_fun (fun u _ ↦ (hrew u).symm) measurableSet_Ici
  have hint_Ici : IntegrableOn (fun t : ℝ ↦
      Real.exp (-p * t) * ((t - n) ^ n / (n.factorial : ℝ) * Real.exp (-(t - n)))) (Ici (n : ℝ)) :=
    (hmp.integrableOn_comp_preimage (Homeomorph.addRight (n : ℝ)).measurableEmbedding).mp
      hint_comp
  refine ⟨?_, ?_⟩
  · rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici, hind]
    exact (integrable_indicator_iff measurableSet_Ici).mpr
      (by rwa [IntegrableOn, Measure.restrict_restrict_of_subset hsub_Ici])
  · have htr : ∫ t in Ici (n : ℝ),
        Real.exp (-p * t) * ((t - n) ^ n / (n.factorial : ℝ) * Real.exp (-(t - n))) =
        ∫ u in (fun u : ℝ ↦ u + (n : ℝ)) ⁻¹' Ici (n : ℝ),
          Real.exp (-p * (u + (n : ℝ))) *
            (((u + (n : ℝ)) - n) ^ n / (n.factorial : ℝ) * Real.exp (-((u + (n : ℝ)) - n))) :=
      (hmp.setIntegral_preimage_emb (Homeomorph.addRight (n : ℝ)).measurableEmbedding _ _).symm
    rw [← integral_Ici_eq_integral_Ioi, hind, integral_indicator measurableSet_Ici,
      Measure.restrict_restrict_of_subset hsub_Ici, htr, hpre,
      setIntegral_congr_fun measurableSet_Ici fun u _ ↦ hrew u,
      integral_const_mul, integral_Ici_eq_integral_Ioi,
      Real.integral_rpow_mul_exp_neg_mul_Ioi
        (by positivity : (0 : ℝ) < (n : ℝ) + 1) (by linarith : (0 : ℝ) < p + 1),
      Real.Gamma_nat_eq_factorial, one_div, Real.inv_rpow (by linarith : (0 : ℝ) ≤ p + 1),
      ← Real.rpow_natCast (p + 1) (n + 1), Nat.cast_add, Nat.cast_one]
    have hfac : ((n.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hp1 : (p + 1) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by linarith)
    field_simp [hfac, hp1]

/-- Laplace transform identity $\mathcal{L}_{\mathbb{R}}\{\Psi_1\}(p) = \Phi(p)^{-1}$ for
`shiftExpKernel` and `shiftExpGenerator` at every $p > 0$. -/
theorem realLaplaceTransform_shiftExpKernel {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * shiftExpKernel t) (Ioi 0) ∧
      LaplaceTransform.realLaplaceTransform shiftExpKernel p = (shiftExpGenerator p)⁻¹ := by
  let g : ℕ → ℝ → ℝ := fun n t ↦ Real.exp (-p * t) * shiftExpTerm n t
  have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n ↦
    (by fun_prop : Measurable fun t : ℝ ↦ Real.exp (-p * t)).mul (measurable_shiftExpTerm n)
  have hg_nn : ∀ n t, 0 ≤ g n t := fun n t ↦
    mul_nonneg (Real.exp_pos _).le (shiftExpTerm_nonneg n t)
  have hsum_eq : ∀ t : ℝ, Real.exp (-p * t) * shiftExpKernel t = ∑' n : ℕ, g n t := by
    intro t
    rw [shiftExpKernel_apply, ← (summable_shiftExpTerm t).tsum_mul_left]
  let r : ℝ := Real.exp (-p) / (p + 1)
  have hr_nn : 0 ≤ r := div_nonneg (Real.exp_pos _).le (by linarith)
  have hr_lt_one : r < 1 := by
    rw [div_lt_one (by linarith : (0 : ℝ) < p + 1)]
    have hexp : Real.exp (-p) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hp)
    linarith
  have hterm_geom : ∀ n : ℕ,
      Real.exp (-(n : ℝ) * p) / (p + 1) ^ (n + 1) = (p + 1)⁻¹ * r ^ n := by
    intro n
    dsimp [r]
    rw [div_pow, pow_succ, ← Real.exp_nat_mul]
    have hmul : (n : ℝ) * (-p) = -(n : ℝ) * p := by ring
    rw [hmul]
    field_simp
  have hgeom_sum : Summable (fun n : ℕ ↦ Real.exp (-(n : ℝ) * p) / (p + 1) ^ (n + 1)) := by
    simp_rw [hterm_geom]
    exact (summable_geometric_of_lt_one hr_nn hr_lt_one).mul_left _
  have hgeom_val : (∑' n : ℕ, Real.exp (-(n : ℝ) * p) / (p + 1) ^ (n + 1)) =
      (shiftExpGenerator p)⁻¹ := by
    simp_rw [hterm_geom]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt_one, shiftExpGenerator_apply]
    split_ifs with h
    · have hp1 : p + 1 ≠ 0 := by linarith
      have hgen : 1 + p - Real.exp (-p) ≠ 0 := by
        have hexp : Real.exp (-p) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hp)
        linarith
      dsimp [r]
      field_simp [hp1, hgen]
      ring
    · exact absurd hp.le h
  have hlint : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-p * t) * shiftExpKernel t) =
      ENNReal.ofReal (shiftExpGenerator p)⁻¹ := by
    have hfun : (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-p * t) * shiftExpKernel t)) =
        fun t : ℝ ↦ ∑' n : ℕ, ENNReal.ofReal (g n t) := by
      ext t
      rw [hsum_eq t, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hg_nn n t)
        ((summable_shiftExpTerm t).mul_left _)]
    rw [hfun, lintegral_tsum (fun n ↦ (hg_meas n).ennreal_ofReal.aemeasurable)]
    have hpiece : ∀ n : ℕ, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g n t) =
        ENNReal.ofReal (Real.exp (-(n : ℝ) * p) / (p + 1) ^ (n + 1)) := by
      intro n
      obtain ⟨hint_n, hval_n⟩ := integrableOn_and_integral_shiftExpTerm n hp
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n
        (Filter.Eventually.of_forall fun t ↦ hg_nn n t), hval_n]
    simp_rw [hpiece]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)) hgeom_sum,
      hgeom_val]
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * shiftExpKernel t) (Ioi 0) := by
    refine ⟨((by fun_prop : Measurable fun t : ℝ ↦ Real.exp (-p * t)).mul
      measurable_shiftExpKernel).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq_enorm : ∀ t : ℝ, ‖Real.exp (-p * t) * shiftExpKernel t‖ₑ =
        ENNReal.ofReal (Real.exp (-p * t) * shiftExpKernel t) := fun t ↦
      Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_pos _).le
        (tsum_nonneg fun n ↦ shiftExpTerm_nonneg n t))
    simp_rw [heq_enorm]
    rw [hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [LaplaceTransform.realLaplaceTransform_def]
  have hint_eq : (∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * shiftExpKernel t) =
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-p * t) * shiftExpKernel t)).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun t ↦ mul_nonneg (Real.exp_pos _).le
        (tsum_nonneg fun n ↦ shiftExpTerm_nonneg n t))
      hint.aestronglyMeasurable
  rw [hint_eq, hlint, ENNReal.toReal_ofReal (inv_nonneg.mpr (isDMG_shiftExpGenerator p hp).le)]

/-- Counterexample (b): `shiftExpGenerator` is a Bernstein dynamic memory generator whose
order-`1` kernel `shiftExpKernel` satisfies $\Psi_1(1) < \Psi_1(3/2)$ on $(0, \infty)$, so
$\Psi_1$ is neither nonincreasing nor completely monotone on $(0, \infty)$. -/
theorem not_monotone_kernel_shift_exp :
    TauCeti.IsBernsteinFunction shiftExpGenerator ∧
      IsDMG shiftExpGenerator ∧
      (∀ p > 0, LaplaceTransform.realLaplaceTransform shiftExpKernel p =
        (shiftExpGenerator p)⁻¹) ∧
      shiftExpKernel 1 < shiftExpKernel (3 / 2) ∧
      ¬ AntitoneOn shiftExpKernel (Ioi 0) ∧
      ¬ TauCeti.IsCompletelyMonotoneOnIoi shiftExpKernel := by
  have hlt : shiftExpKernel 1 < shiftExpKernel (3 / 2) := by
    rw [shiftExpKernel_eq_of_nonneg_of_lt_two (by norm_num) (by norm_num),
      shiftExpKernel_eq_of_nonneg_of_lt_two (by norm_num) (by norm_num)]
    norm_num
    have hmul : 0 < Real.exp (3 / 2) *
        (Real.exp (-(3 / 2)) + 1 / 2 * Real.exp (-(1 / 2)) - Real.exp (-1)) := by
      have h1 : Real.exp (3 / 2) * Real.exp (-(3 / 2)) = 1 := by
        rw [← Real.exp_add]; norm_num
      have h2 : Real.exp (3 / 2) * Real.exp (-(1 / 2)) = Real.exp (1 / 2) ^ 2 := by
        rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
      have h3 : Real.exp (3 / 2) * Real.exp (-1) = Real.exp (1 / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (3 / 2) *
              (Real.exp (-(3 / 2)) + 1 / 2 * Real.exp (-(1 / 2)) - Real.exp (-1))
          = Real.exp (3 / 2) * Real.exp (-(3 / 2)) +
              1 / 2 * (Real.exp (3 / 2) * Real.exp (-(1 / 2))) -
              Real.exp (3 / 2) * Real.exp (-1) := by ring
        _ = 1 + 1 / 2 * Real.exp (1 / 2) ^ 2 - Real.exp (1 / 2) := by rw [h1, h2, h3]
        _ = 1 / 2 * (Real.exp (1 / 2) - 1) ^ 2 + 1 / 2 := by ring
        _ > 0 := by nlinarith [sq_nonneg (Real.exp (1 / 2) - 1)]
    have hpos : 0 < Real.exp (3 / 2) := Real.exp_pos _
    nlinarith
  refine ⟨isBernsteinFunction_shiftExpGenerator, isDMG_shiftExpGenerator,
    fun p hp ↦ (realLaplaceTransform_shiftExpKernel hp).2, hlt, ?_, ?_⟩
  · intro hant
    have hle := hant (show (1 : ℝ) ∈ Ioi 0 by norm_num) (show (3 / 2 : ℝ) ∈ Ioi 0 by norm_num)
      (by norm_num : (1 : ℝ) ≤ 3 / 2)
    linarith
  · intro hcm
    have hant :=
      (hcm.isCompletelyMonotone_comp_add_const (by norm_num : (0 : ℝ) < 1 / 2)).antitoneOn
    have hle : shiftExpKernel (1 + 1 / 2) ≤ shiftExpKernel (1 / 2 + 1 / 2) :=
      hant (show (1 / 2 : ℝ) ∈ Ici 0 by norm_num)
        (show (1 : ℝ) ∈ Ici 0 by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have h1 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    have h2 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [h1, h2] at hle
    linarith

/-! ### Tempered–Power-Law Crossover Dynamic Memory Generator -/

/-- Crossover dynamic memory generator
$\Phi(p) = (p + \lambda)^\mu + \eta p^\nu$ combining exponentially tempered memory
$(p + \lambda)^\mu$ and power-law long-memory $\eta p^\nu$. -/
def crossoverDmg (lam mu eta nu p : ℝ) : ℝ :=
  (p + lam) ^ mu + eta * p ^ nu

/-- Unfolding lemma for `crossoverDmg`. -/
lemma crossoverDmg_def (lam mu eta nu : ℝ) :
    crossoverDmg lam mu eta nu = fun p ↦ (p + lam) ^ mu + eta * p ^ nu := by
  ext p; simp only [crossoverDmg]

/-- Evaluation lemma for `crossoverDmg`. -/
@[simp, grind =] theorem crossoverDmg_apply (lam mu eta nu p : ℝ) :
    crossoverDmg lam mu eta nu p = (p + lam) ^ mu + eta * p ^ nu := by
  simp only [crossoverDmg]

/-- Positivity on $(0, \infty)$ (`IsDMG`) for the crossover generator
$\Phi(p) = (p + \lambda)^\mu + \eta p^\nu$ when $\lambda > 0$ and $\eta > 0$. -/
theorem isDMG_crossoverDmg {lam mu eta nu : ℝ} (hlam : 0 < lam) (heta : 0 < eta) :
    IsDMG (crossoverDmg lam mu eta nu) := by
  intro p hp
  rw [crossoverDmg_apply]
  exact add_pos (Real.rpow_pos_of_pos (by linarith) mu)
    (mul_pos heta (Real.rpow_pos_of_pos hp nu))

/-- Bernstein-function property of the crossover generator
$\Phi(p) = (p + \lambda)^\mu + \eta p^\nu$ for $\lambda, \eta \ge 0$ and
$\mu, \nu \in [0, 1]$. -/
theorem isBernsteinFunction_crossoverDmg {lam mu eta nu : ℝ}
    (hlam : 0 ≤ lam) (heta : 0 ≤ eta)
    (hmu₀ : 0 ≤ mu) (hmu₁ : mu ≤ 1) (hnu₀ : 0 ≤ nu) (hnu₁ : nu ≤ 1) :
    TauCeti.IsBernsteinFunction (crossoverDmg lam mu eta nu) := by
  have hshift : TauCeti.IsBernsteinFunction (fun p : ℝ ↦ p + lam) :=
    (TauCeti.isBernsteinFunction_affine hlam zero_le_one).congr fun p _ ↦ by ring
  have hterm₁ : TauCeti.IsBernsteinFunction (fun p : ℝ ↦ (p + lam) ^ mu) :=
    (TauCeti.isBernsteinFunction_rpow hmu₀ hmu₁).comp hshift
  have hterm₂ : TauCeti.IsBernsteinFunction (fun p : ℝ ↦ eta * p ^ nu) :=
    (TauCeti.isBernsteinFunction_rpow hnu₀ hnu₁).smul heta
  exact hterm₁.add hterm₂

/-- Complete monotonicity on $(0, \infty)$ of $p \mapsto ((p + \lambda)^\mu + \eta p^\nu)^{-\alpha}$
for $\lambda > 0$, $\eta > 0$, $\mu, \nu \in [0, 1]$, and $\alpha > 0$. -/
theorem isCompletelyMonotoneOnIoi_crossoverDmg_rpow_neg {lam mu eta nu α : ℝ}
    (hlam : 0 < lam) (heta : 0 < eta)
    (hmu₀ : 0 ≤ mu) (hmu₁ : mu ≤ 1) (hnu₀ : 0 ≤ nu) (hnu₁ : nu ≤ 1) (hα : 0 < α) :
    TauCeti.IsCompletelyMonotoneOnIoi (fun p ↦ (crossoverDmg lam mu eta nu p) ^ (-α)) :=
  isCompletelyMonotoneOnIoi_rpow_neg_of_isBernsteinFunction
    (isBernsteinFunction_crossoverDmg hlam.le heta.le hmu₀ hmu₁ hnu₀ hnu₁)
    (isDMG_crossoverDmg hlam heta) hα

end

end Papers.arxiv_2605_26326
