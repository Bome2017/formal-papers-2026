module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Borichev, Gérard Fantolini,
   El-Hassan Youssfi, "Berezin Transform Commutators", arXiv:2610.33937,
   https://arxiv.org/abs/2610.33937. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.Complex.HolomorphicFunctions.Lp.Convergence
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Generalized Fock Spaces, Reproducing Kernels, and Berezin Kernels

This module formalizes the foundational function-space, reproducing-kernel, and Berezin-kernel
constructions on radial weighted Fock spaces $\mathcal F^m_\alpha$ ($m > 0$, $\alpha > 0$) from
Alexander Borichev, Gérard Fantolini, and El-Hassan Youssfi, *Berezin Transform Commutators*
(`arXiv:2610.33937`, Section 1, lines 216–234, and Section 3, lines 331–376):

1. **Radial Gaussian-type probability measure and monomial moments**: the normalizing factor
   `kappaFock m α`, density `weightedFockDensity m α`, Borel probability measure
   `weightedFockMeasure m α`, radial Gamma moment evaluation
   `integral_norm_pow_mul_exp_neg_rpow`, monomial orthogonality
   `integral_conj_pow_mul_pow_weightedFockMeasure`, and squared monomial norms
   `fockMonomialNormSq m α n`.
2. **Generalized Fock Hilbert space**: the closed complex submodule `genFockSubmodule m α` of
   `MeasureTheory.Lp ℂ 2 (weightedFockMeasure m α)` admitting entire representatives and the
   resulting complete inner product space `GeneralizedFockSpace m α`, constructed via locally
   uniform convergence of entire `L²` Cauchy sequences on compact disks.
3. **Reproducing kernel via the two-parameter Mittag-Leffler function**:
   `genFockKernel m α z w = Γ(2 / m) * E_{2 / m, 2 / m}(α^{2 / m} z \overline{w})`, its Taylor
   expansion, strict diagonal positivity, specialization to the classical Bargmann–Fock kernel at
   `m = 2`, and reproducing integral identities.
4. **Berezin kernel**: `berezinKernel m α z w`, nonnegativity, joint continuity, right-marginal
   normalization $\int_{\mathbb C} B_{m,\alpha}(z, w)\,dA(w) = 1$, and Gaussian kernel formula
   at `m = 2`.

## Main declarations

- `Papers.«arxiv-2610.33937».kappaFock`, `Papers.«arxiv-2610.33937».kappaFock_pos`,
  `Papers.«arxiv-2610.33937».kappaFock_two`
- `Papers.«arxiv-2610.33937».weightedFockDensity`,
  `Papers.«arxiv-2610.33937».weightedFockMeasure`,
  `Papers.«arxiv-2610.33937».integral_norm_pow_mul_exp_neg_rpow`,
  `Papers.«arxiv-2610.33937».integral_conj_pow_mul_pow_weightedFockMeasure`,
  `Papers.«arxiv-2610.33937».isProbabilityMeasure_weightedFockMeasure`
- `Papers.«arxiv-2610.33937».fockMonomialNormSq`,
  `Papers.«arxiv-2610.33937».fockMonomialNormSq_pos`
- `Papers.«arxiv-2610.33937».genFockSubmodule`,
  `Papers.«arxiv-2610.33937».GeneralizedFockSpace`,
  `Papers.«arxiv-2610.33937».GeneralizedFockSpace.ofEntire`
- `Papers.«arxiv-2610.33937».genFockKernel`,
  `Papers.«arxiv-2610.33937».genFockKernel_eq_tsum`,
  `Papers.«arxiv-2610.33937».genFockKernel_diag_pos`,
  `Papers.«arxiv-2610.33937».genFockKernel_two`,
  `Papers.«arxiv-2610.33937».integral_mul_genFockKernel`,
  `Papers.«arxiv-2610.33937».integral_norm_genFockKernel_sq`
- `Papers.«arxiv-2610.33937».berezinKernel`,
  `Papers.«arxiv-2610.33937».berezinKernel_nonneg`,
  `Papers.«arxiv-2610.33937».berezinKernel_continuous`,
  `Papers.«arxiv-2610.33937».integrable_berezinKernel_right`,
  `Papers.«arxiv-2610.33937».integral_berezinKernel_right`,
  `Papers.«arxiv-2610.33937».berezinKernel_two`

## Source correspondence

From `BFY2-l.tex` (`arXiv:2610.33937`):

- Section 1 (lines 216–226): `kappaFock`, `weightedFockDensity`, `weightedFockMeasure`,
  `genFockSubmodule`, `GeneralizedFockSpace`, `berezinKernel`.
- Section 3 (lines 333–375): `fockMonomialNormSq`,
  `integral_conj_pow_mul_pow_weightedFockMeasure`, `genFockKernel`, `genFockKernel_eq_tsum`,
  `genFockKernel_diag_pos`, `integral_mul_genFockKernel`, `integral_norm_genFockKernel_sq`.

## Formalization notes

None.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology
open scoped Real ENNReal ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2610_33937

/-! ### 1. Normalizing Constant, Radial Weight, and Probability Measure -/

/-- Normalizing constant $\varkappa_{m,\alpha} = \frac{m\alpha^{2/m}}{2\pi\Gamma(2/m)}$ for the
radial exponential weight $\mathrm{e}^{-\alpha|z|^m}$ on $\mathbb{C}$. -/
def kappaFock (m α : ℝ) : ℝ := m * α ^ (2 / m) / (2 * Real.pi * Real.Gamma (2 / m))

/-- Definitional unfolding of `kappaFock`. -/
theorem kappaFock_def (m α : ℝ) :
    kappaFock m α = m * α ^ (2 / m) / (2 * Real.pi * Real.Gamma (2 / m)) := rfl

/-- Strict positivity of `kappaFock m α` for `m > 0` and `α > 0`. -/
theorem kappaFock_pos {m α : ℝ} (hm : 0 < m) (hα : 0 < α) : 0 < kappaFock m α := by
  rw [kappaFock_def]
  have h1 : 0 < α ^ (2 / m) := Real.rpow_pos_of_pos hα _
  have h2 : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Bargmann–Fock specialization $\varkappa_{2,\alpha} = \alpha / \pi$ for `α > 0`. -/
@[simp] theorem kappaFock_two {α : ℝ} (hα : 0 < α) : kappaFock 2 α = α / Real.pi := by
  rw [kappaFock_def, div_self two_ne_zero, Real.rpow_one, Real.Gamma_one]
  exact (div_left_inj₀ hα.ne').mp (by field_simp [hα.ne', Real.pi_pos.ne'])

/-- Radon–Nikodym density $\varkappa_{m,\alpha}\mathrm{e}^{-\alpha\|z\|^m}$ of the radial
weighted Fock measure on $\mathbb{C}$. -/
def weightedFockDensity (m α : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (kappaFock m α * Real.exp (-α * ‖z‖ ^ m))

/-- Pointwise evaluation of `weightedFockDensity`. -/
@[simp, grind =] theorem weightedFockDensity_apply (m α : ℝ) (z : ℂ) :
    weightedFockDensity m α z = ENNReal.ofReal (kappaFock m α * Real.exp (-α * ‖z‖ ^ m)) := rfl

/-- Measurability of `weightedFockDensity m α`. -/
@[fun_prop] theorem measurable_weightedFockDensity (m α : ℝ) :
    Measurable (weightedFockDensity m α) := by
  change Measurable fun z : ℂ ↦ ENNReal.ofReal (kappaFock m α * Real.exp (-α * ‖z‖ ^ m))
  fun_prop

/-- Finiteness of `weightedFockDensity m α z` in `ℝ≥0∞`. -/
theorem weightedFockDensity_lt_top (m α : ℝ) (z : ℂ) : weightedFockDensity m α z < ∞ := by
  rw [weightedFockDensity_apply]; exact ENNReal.ofReal_lt_top

/-- Real value of `weightedFockDensity m α z` for `m > 0` and `α > 0`. -/
theorem toReal_weightedFockDensity {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (z : ℂ) :
    (weightedFockDensity m α z).toReal = kappaFock m α * Real.exp (-α * ‖z‖ ^ m) := by
  rw [weightedFockDensity_apply]
  have hκ : 0 < kappaFock m α := kappaFock_pos hm hα
  exact ENNReal.toReal_ofReal (by positivity)

/-- Radial weighted Fock Borel measure
$d\mu_{m,\alpha}(z) = \varkappa_{m,\alpha}\mathrm{e}^{-\alpha|z|^m}\,dA(z)$ on $\mathbb{C}$. -/
def weightedFockMeasure (m α : ℝ) : Measure ℂ :=
  MeasureTheory.volume.withDensity (weightedFockDensity m α)

/-- Definitional unfolding of `weightedFockMeasure`. -/
theorem weightedFockMeasure_def (m α : ℝ) :
    weightedFockMeasure m α = MeasureTheory.volume.withDensity (weightedFockDensity m α) := rfl

/-- Set `lintegral` against `weightedFockMeasure m α` in terms of planar Lebesgue `volume`. -/
theorem setLIntegral_weightedFockMeasure (m α : ℝ) (f : ℂ → ℝ≥0∞) {s : Set ℂ}
    (hs : MeasurableSet s) :
    (∫⁻ z in s, f z ∂weightedFockMeasure m α) =
      ∫⁻ z in s, weightedFockDensity m α z * f z ∂(volume : Measure ℂ) := by
  rw [weightedFockMeasure_def]
  exact setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable volume
    (measurable_weightedFockDensity m α) f hs (ae_of_all _ (weightedFockDensity_lt_top m α))

/-- Integrability against `weightedFockMeasure m α` in terms of planar Lebesgue `volume`. -/
theorem integrable_weightedFockMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m α : ℝ} (hm : 0 < m) (hα : 0 < α) {f : ℂ → E} :
    Integrable f (weightedFockMeasure m α) ↔
      Integrable (fun z : ℂ ↦ (kappaFock m α * Real.exp (-α * ‖z‖ ^ m)) • f z) volume := by
  rw [weightedFockMeasure_def, integrable_withDensity_iff_integrable_smul'
    (measurable_weightedFockDensity m α) (ae_of_all _ (weightedFockDensity_lt_top m α))]
  simp_rw [toReal_weightedFockDensity hm hα]

/-- Bochner integral against `weightedFockMeasure m α` with respect to planar Lebesgue `volume`. -/
theorem integral_weightedFockMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (f : ℂ → E) :
    (∫ z, f z ∂weightedFockMeasure m α) =
      ∫ z : ℂ, (kappaFock m α * Real.exp (-α * ‖z‖ ^ m)) • f z := by
  rw [weightedFockMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_weightedFockDensity m α) (ae_of_all _ (weightedFockDensity_lt_top m α))]
  simp_rw [toReal_weightedFockDensity hm hα]

/-- Radial planar Gamma integral
$\int_{\mathbb{C}} \|z\|^q \mathrm{e}^{-\alpha \|z\|^m}\,dA(z) =
\frac{2\pi}{m}\,\alpha^{-(q+2)/m}\,\Gamma\!\left(\frac{q+2}{m}\right)$ for all $m > 0$,
$q > -2$, and $\alpha > 0$. -/
theorem integral_norm_pow_mul_exp_neg_rpow {m q α : ℝ} (hm : 0 < m) (hq : -2 < q) (hα : 0 < α) :
    ∫ z : ℂ, ‖z‖ ^ q * Real.exp (-α * ‖z‖ ^ m) =
      (2 * Real.pi / m) * α ^ (-(q + 2) / m) * Real.Gamma ((q + 2) / m) := by
  calc
    (∫ z : ℂ, ‖z‖ ^ q * Real.exp (-α * ‖z‖ ^ m))
      = ∫ x in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, x.1 * (|x.1| ^ q * Real.exp (-α * |x.1| ^ m)) := by
          rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
          simp_rw [Complex.norm_polarCoord_symm, smul_eq_mul]
    _ = (∫ x in Ioi (0 : ℝ), x * |x| ^ q * Real.exp (-α * |x| ^ m)) * ∫ _ in Ioo (-π) π, 1 := by
          rw [← setIntegral_prod_mul, Measure.volume_eq_prod]
          simp_rw [mul_one]
          congr! 2; ring
    _ = 2 * π * ∫ x in Ioi (0 : ℝ), x * |x| ^ q * Real.exp (-α * |x| ^ m) := by
          simp_rw [integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
            Real.volume_real_Ioo_of_le (a := -π) (b := π) (by linarith [Real.pi_nonneg]),
            sub_neg_eq_add, ← two_mul, smul_eq_mul, mul_one, mul_comm]
    _ = 2 * π * ∫ x in Ioi (0 : ℝ), x ^ (q + 1) * Real.exp (-α * x ^ m) := by
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
          rw [mem_Ioi] at hx
          rw [abs_eq_self.mpr hx.le, Real.rpow_add hx, Real.rpow_one]
          ring
    _ = (2 * Real.pi / m) * α ^ (-(q + 2) / m) * Real.Gamma ((q + 2) / m) := by
          rw [_root_.integral_rpow_mul_exp_neg_mul_rpow hm (by linarith) hα, add_assoc,
            one_add_one_eq_two]
          ring

/-- Radial polynomial moments `‖z‖ ^ k` are integrable under `weightedFockMeasure m α`. -/
theorem integrable_norm_pow_weightedFockMeasure {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (k : ℕ) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ k) (weightedFockMeasure m α) := by
  rw [weightedFockMeasure_def, integrable_withDensity_iff (measurable_weightedFockDensity m α)
    (ae_of_all _ (weightedFockDensity_lt_top m α))]
  refine Integrable.of_integral_ne_zero ?_
  have heq : (fun z : ℂ ↦ ‖z‖ ^ k * (weightedFockDensity m α z).toReal) =
      fun z : ℂ ↦ kappaFock m α * (‖z‖ ^ (k : ℝ) * Real.exp (-α * ‖z‖ ^ m)) := by
    ext z; rw [toReal_weightedFockDensity hm hα, Real.rpow_natCast]; ring
  rw [heq, integral_const_mul,
    integral_norm_pow_mul_exp_neg_rpow hm (by linarith : (-2 : ℝ) < k) hα]
  have hκ : 0 < kappaFock m α := kappaFock_pos hm hα
  have hαp : 0 < α ^ (-((k : ℝ) + 2) / m) := Real.rpow_pos_of_pos hα _
  have hG : 0 < Real.Gamma (((k : ℝ) + 2) / m) := Real.Gamma_pos_of_pos (by positivity)
  positivity

private lemma integrable_weightedFockDensity_real {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    Integrable (fun z : ℂ ↦ kappaFock m α * Real.exp (-α * ‖z‖ ^ m)) volume := by
  simpa using (integrable_weightedFockMeasure_iff hm hα).mp
    (integrable_norm_pow_weightedFockMeasure hm hα 0)

private lemma integral_weightedFockDensity_real {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    (∫ z : ℂ, kappaFock m α * Real.exp (-α * ‖z‖ ^ m)) = 1 := by
  have heq : (fun z : ℂ ↦ kappaFock m α * Real.exp (-α * ‖z‖ ^ m)) =
      fun z : ℂ ↦ kappaFock m α * (‖z‖ ^ (0 : ℝ) * Real.exp (-α * ‖z‖ ^ m)) := by
    ext z; rw [Real.rpow_zero, one_mul]
  rw [heq, integral_const_mul, integral_norm_pow_mul_exp_neg_rpow hm (by norm_num) hα, zero_add,
    kappaFock_def]
  have hα_cancel : α ^ (2 / m) * α ^ (-2 / m) = 1 := by
    rw [← Real.rpow_add hα, show 2 / m + -2 / m = 0 by ring, Real.rpow_zero]
  have hG_ne : Real.Gamma (2 / m) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  calc m * α ^ (2 / m) / (2 * Real.pi * Real.Gamma (2 / m)) *
          (2 * Real.pi / m * α ^ (-2 / m) * Real.Gamma (2 / m))
      = (α ^ (2 / m) * α ^ (-2 / m)) *
          ((m * (2 * Real.pi) * Real.Gamma (2 / m)) / (2 * Real.pi * Real.Gamma (2 / m) * m)) := by
        ring
    _ = 1 := by rw [hα_cancel, one_mul]; field_simp [hm.ne', Real.pi_pos.ne', hG_ne]

/-- Total mass of `weightedFockMeasure m α` is `1` for `m > 0` and `α > 0`. -/
theorem weightedFockMeasure_univ {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    weightedFockMeasure m α Set.univ = 1 := by
  rw [weightedFockMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [weightedFockDensity_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_weightedFockDensity_real hm hα)
    (ae_of_all _ fun _ ↦ by
      have hκ : 0 < kappaFock m α := kappaFock_pos hm hα
      positivity),
    integral_weightedFockDensity_real hm hα, ENNReal.ofReal_one]

/-- For `m > 0` and `α > 0`, `weightedFockMeasure m α` is a Borel probability measure on `ℂ`. -/
theorem isProbabilityMeasure_weightedFockMeasure {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    IsProbabilityMeasure (weightedFockMeasure m α) :=
  ⟨weightedFockMeasure_univ hm hα⟩

/-- `weightedFockMeasure m α` is strictly positive on nonempty open sets when `m > 0`, `α > 0`. -/
theorem isOpenPosMeasure_weightedFockMeasure {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    (weightedFockMeasure m α).IsOpenPosMeasure :=
  (withDensity_absolutelyContinuous' (measurable_weightedFockDensity m α).aemeasurable
    (ae_of_all _ fun _ ↦ by
      have hκ : 0 < kappaFock m α := kappaFock_pos hm hα
      simp only [weightedFockDensity_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity)).isOpenPosMeasure

/-! ### 2. Monomial Norms and Orthogonality -/

/-- Squared norm
$\|z^n\|^2_{\mathcal F^m_\alpha} = \alpha^{-2n/m} \frac{\Gamma((2n+2)/m)}{\Gamma(2/m)}$
of the $n$-th monomial in the generalized Fock space $\mathcal F^m_\alpha$. -/
def fockMonomialNormSq (m α : ℝ) (n : ℕ) : ℝ :=
  α ^ (-(2 * (n : ℝ) / m)) * (Real.Gamma ((2 * (n : ℝ) + 2) / m) / Real.Gamma (2 / m))

/-- Definitional unfolding of `fockMonomialNormSq`. -/
theorem fockMonomialNormSq_def (m α : ℝ) (n : ℕ) :
    fockMonomialNormSq m α n =
      α ^ (-(2 * (n : ℝ) / m)) * (Real.Gamma ((2 * (n : ℝ) + 2) / m) / Real.Gamma (2 / m)) := rfl

/-- Strict positivity of `fockMonomialNormSq m α n` for `m > 0` and `α > 0`. -/
theorem fockMonomialNormSq_pos {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (n : ℕ) :
    0 < fockMonomialNormSq m α n := by
  rw [fockMonomialNormSq_def]
  have h1 : 0 < α ^ (-(2 * (n : ℝ) / m)) := Real.rpow_pos_of_pos hα _
  have h2 : 0 < Real.Gamma ((2 * (n : ℝ) + 2) / m) := Real.Gamma_pos_of_pos (by positivity)
  have h3 : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Zero-th monomial normalization `fockMonomialNormSq m α 0 = 1` for `m > 0` and `α > 0`. -/
@[simp] theorem fockMonomialNormSq_zero {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    fockMonomialNormSq m α 0 = 1 := by
  rw [fockMonomialNormSq_def]
  simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Real.rpow_zero, zero_add, one_mul]
  exact (mul_left_inj' hα.ne').mp (by rw [div_self (Real.Gamma_pos_of_pos (by positivity)).ne'])

/-- Monomials `z ↦ z ^ n` belong to `L²(ℂ, weightedFockMeasure m α)` for `m > 0` and `α > 0`. -/
theorem memLp_pow_weightedFockMeasure {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (n : ℕ) :
    MemLp (fun z : ℂ ↦ z ^ n) 2 (weightedFockMeasure m α) := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  simpa [norm_pow, ← pow_mul] using integrable_norm_pow_weightedFockMeasure hm hα (n * 2)

/-- Exact planar monomial orthogonality and norm evaluation under `weightedFockMeasure m α`:
$\int_{\mathbb{C}} \overline{z}^j z^k\,d\mu_{m,\alpha}(z) =
\delta_{jk}\alpha^{-2j/m}\frac{\Gamma((2j+2)/m)}{\Gamma(2/m)}$. -/
theorem integral_conj_pow_mul_pow_weightedFockMeasure {m α : ℝ} (hm : 0 < m) (hα : 0 < α)
    (j k : ℕ) :
    (∫ z : ℂ, starRingEnd ℂ z ^ j * z ^ k ∂weightedFockMeasure m α) =
      if j = k then
        ((α ^ (-(2 * (j : ℝ) / m)) * (Real.Gamma ((2 * (j : ℝ) + 2) / m) / Real.Gamma (2 / m)) :
          ℝ) : ℂ)
      else 0 := by
  rw [integral_weightedFockMeasure hm hα]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]
    have heq : (fun z : ℂ ↦ (kappaFock m α * Real.exp (-α * ‖z‖ ^ m)) •
          (starRingEnd ℂ z ^ j * z ^ j)) =
        fun z : ℂ ↦ RCLike.ofReal
          (kappaFock m α * (‖z‖ ^ (2 * (j : ℝ)) * Real.exp (-α * ‖z‖ ^ m))) := by
      ext z
      rw [RCLike.ofReal_eq_complex_ofReal, Complex.real_smul, ← mul_pow, Complex.conj_mul',
        ← pow_mul, mul_comm 2 j, ← Complex.ofReal_pow, ← Real.rpow_natCast ‖z‖ (j * 2),
        Nat.cast_mul, Nat.cast_ofNat, mul_comm (j : ℝ) 2]
      push_cast; ring
    rw [heq, integral_ofReal, RCLike.ofReal_eq_complex_ofReal, integral_const_mul,
      integral_norm_pow_mul_exp_neg_rpow hm (by linarith : (-2 : ℝ) < 2 * (j : ℝ)) hα,
      kappaFock_def]
    congr 1
    have hα_cancel : α ^ (2 / m) * α ^ (-(2 * (j : ℝ) + 2) / m) = α ^ (-(2 * (j : ℝ) / m)) := by
      rw [← Real.rpow_add hα]; congr 1; ring
    calc m * α ^ (2 / m) / (2 * Real.pi * Real.Gamma (2 / m)) *
            (2 * Real.pi / m * α ^ (-(2 * (j : ℝ) + 2) / m) * Real.Gamma ((2 * (j : ℝ) + 2) / m))
        = (α ^ (2 / m) * α ^ (-(2 * (j : ℝ) + 2) / m)) *
            (Real.Gamma ((2 * (j : ℝ) + 2) / m) / Real.Gamma (2 / m)) *
            ((m * (2 * Real.pi)) / (2 * Real.pi * m)) := by ring
      _ = α ^ (-(2 * (j : ℝ) / m)) * (Real.Gamma ((2 * (j : ℝ) + 2) / m) / Real.Gamma (2 / m)) := by
          rw [hα_cancel]; field_simp [hm.ne', Real.pi_pos.ne']
  · simp only [hjk, ↓reduceIte]
    have hint : Integrable (fun z : ℂ ↦ (kappaFock m α * Real.exp (-α * ‖z‖ ^ m)) •
        (starRingEnd ℂ z ^ j * z ^ k)) volume := by
      rw [← integrable_weightedFockMeasure_iff hm hα]
      exact (integrable_norm_pow_weightedFockMeasure hm hα (j + k)).mono' (by fun_prop)
        (ae_of_all _ fun z ↦ by simp [norm_pow, pow_add])
    rw [hint.integral_eq_integral_circleMap 0]
    have hcircle : ∀ r > (0 : ℝ),
        (∫ θ in -π..π, (kappaFock m α * Real.exp (-α * ‖circleMap 0 r θ‖ ^ m)) •
          (starRingEnd ℂ (circleMap 0 r θ) ^ j * circleMap 0 r θ ^ k)) = 0 := fun r hr ↦ by
      have hnorm : ∀ θ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by simp [abs_of_pos hr]
      have hterm : ∀ θ : ℝ, starRingEnd ℂ (circleMap 0 r θ) ^ j * circleMap 0 r θ ^ k =
          (r ^ (j + k) : ℂ) * Complex.exp ((((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * Complex.I * θ) :=
        fun θ ↦ by
          simp only [circleMap, zero_add, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
            Complex.conj_I, mul_neg]
          rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_mul_mul_comm,
            ← pow_add, ← Complex.exp_add]
          congr 2; push_cast; ring
      simp_rw [hnorm, hterm, Complex.real_smul, ← mul_assoc, intervalIntegral.integral_const_mul]
      rw [integral_exp_mul_complex
        (mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (by omega))) Complex.I_ne_zero)]
      have hexp : Complex.exp (((↑k - ↑j : ℤ) : ℂ) * Complex.I * (π : ℂ)) =
          Complex.exp (((↑k - ↑j : ℤ) : ℂ) * Complex.I * ((-π : ℝ) : ℂ)) :=
        Complex.exp_eq_exp_iff_exists_int.mpr ⟨(k : ℤ) - (j : ℤ), by push_cast; ring⟩
      rw [hexp, sub_self, zero_div, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by rw [hcircle r hr, smul_zero],
      integral_zero]

/-! ### 3. Generalized Fock Hilbert Space and Completeness -/

/-- The complex linear submodule of `MeasureTheory.Lp ℂ 2 (weightedFockMeasure m α)` consisting
of equivalence classes admitting an entire representative `F : ℂ → ℂ`. -/
def genFockSubmodule (m α : ℝ) : Submodule ℂ (MeasureTheory.Lp ℂ 2 (weightedFockMeasure m α)) where
  carrier := {u | ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ u =ᵐ[weightedFockMeasure m α] F}
  zero_mem' := ⟨0, differentiable_const 0, by simpa using Lp.coeFn_zero ℂ 2 _⟩
  add_mem' := fun {u v} ⟨F, hF, hu⟩ ⟨G, hG, hv⟩ ↦
    ⟨F + G, hF.add hG, (Lp.coeFn_add u v).trans (hu.add hv)⟩
  smul_mem' := fun c {u} ⟨F, hF, hu⟩ ↦
    ⟨c • F, hF.const_smul c, (Lp.coeFn_smul c u).trans (hu.const_smul c)⟩

/-- Membership characterization for `genFockSubmodule`. -/
@[simp, grind =] theorem mem_genFockSubmodule_iff {m α : ℝ}
    {u : MeasureTheory.Lp ℂ 2 (weightedFockMeasure m α)} :
    u ∈ genFockSubmodule m α ↔
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ u =ᵐ[weightedFockMeasure m α] F := Iff.rfl

private lemma volume_restrict_ball_le_smul_weightedFockMeasure {m α R : ℝ} (hm : 0 < m)
    (hα : 0 < α) (hR : 0 < R) :
    volume.restrict (ball (0 : ℂ) R) ≤
      ENNReal.ofReal ((kappaFock m α)⁻¹ * Real.exp (α * R ^ m)) •
        (weightedFockMeasure m α).restrict (ball (0 : ℂ) R) := by
  have hκ : 0 < kappaFock m α := kappaFock_pos hm hα
  have hRm : 0 < R ^ m := Real.rpow_pos_of_pos hR m
  let C : ℝ≥0∞ := ENNReal.ofReal ((kappaFock m α)⁻¹ * Real.exp (α * R ^ m))
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs,
    ← setLIntegral_one (μ := volume) (s ∩ ball 0 R), Measure.restrict_apply hs,
    ← setLIntegral_one (μ := weightedFockMeasure m α) (s ∩ ball 0 R),
    setLIntegral_weightedFockMeasure m α (fun _ ↦ 1) (hs.inter isOpen_ball.measurableSet),
    ← lintegral_const_mul C (f := fun z ↦ weightedFockDensity m α z * 1)
      ((measurable_weightedFockDensity m α).mul measurable_const)]
  refine setLIntegral_mono (f := fun _ ↦ (1 : ℝ≥0∞))
    (g := fun z ↦ C * (weightedFockDensity m α z * 1))
    (((measurable_weightedFockDensity m α).mul measurable_const).const_mul C) fun z hz ↦ ?_
  have hzR : ‖z‖ < R := by simpa [mem_ball_zero_iff] using hz.2
  have hrpow : ‖z‖ ^ m ≤ R ^ m := Real.rpow_le_rpow (norm_nonneg z) hzR.le hm.le
  have hexp : Real.exp (-α * R ^ m) ≤ Real.exp (-α * ‖z‖ ^ m) := Real.exp_le_exp.mpr (by nlinarith)
  simp only [mul_one, C, weightedFockDensity_apply]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 : ℝ) = ((kappaFock m α)⁻¹ * Real.exp (α * R ^ m)) *
          (kappaFock m α * Real.exp (-α * R ^ m)) := by
        rw [mul_mul_mul_comm, inv_mul_cancel₀ hκ.ne', one_mul, ← Real.exp_add]; simp
    _ ≤ ((kappaFock m α)⁻¹ * Real.exp (α * R ^ m)) *
          (kappaFock m α * Real.exp (-α * ‖z‖ ^ m)) := by gcongr

private lemma memLp_restrict_ball_of_memLp_weightedFockMeasure {m α R : ℝ} (hm : 0 < m)
    (hα : 0 < α) (hR : 0 < R) {f : ℂ → ℂ} (hf : MemLp f 2 (weightedFockMeasure m α)) :
    MemLp f 2 (volume.restrict (ball (0 : ℂ) R)) :=
  ((hf.restrict (ball 0 R)).smul_measure ENNReal.ofReal_ne_top).mono_measure
    (volume_restrict_ball_le_smul_weightedFockMeasure hm hα hR)

private lemma eLpNorm_restrict_ball_le_eLpNorm_weightedFockMeasure {m α R : ℝ} (hm : 0 < m)
    (hα : 0 < α) (hR : 0 < R) (f : ℂ → ℂ) :
    eLpNorm f 2 (volume.restrict (ball (0 : ℂ) R)) ≤
      ENNReal.ofReal ((kappaFock m α)⁻¹ * Real.exp (α * R ^ m)) ^ (1 / (2 : ℝ)) *
        eLpNorm f 2 (weightedFockMeasure m α) :=
  calc eLpNorm f 2 (volume.restrict (ball (0 : ℂ) R))
      ≤ eLpNorm f 2 (ENNReal.ofReal ((kappaFock m α)⁻¹ * Real.exp (α * R ^ m)) •
          (weightedFockMeasure m α).restrict (ball (0 : ℂ) R)) :=
        eLpNorm_mono_measure f (volume_restrict_ball_le_smul_weightedFockMeasure hm hα hR)
    _ ≤ ENNReal.ofReal ((kappaFock m α)⁻¹ * Real.exp (α * R ^ m)) ^ (1 / (2 : ℝ≥0∞)).toReal •
          eLpNorm f 2 ((weightedFockMeasure m α).restrict (ball (0 : ℂ) R)) :=
        eLpNorm_smul_measure_le _ f 2 _
    _ ≤ ENNReal.ofReal ((kappaFock m α)⁻¹ * Real.exp (α * R ^ m)) ^ (1 / (2 : ℝ)) *
          eLpNorm f 2 (weightedFockMeasure m α) := by
        simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
        gcongr; exact Measure.restrict_le_self

/-- For `m > 0` and `α > 0`, `genFockSubmodule m α` is closed in
`MeasureTheory.Lp ℂ 2 (weightedFockMeasure m α)`. -/
theorem isClosed_genFockSubmodule {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    IsClosed (genFockSubmodule m α : Set (MeasureTheory.Lp ℂ 2 (weightedFockMeasure m α))) := by
  have hκ : 0 < kappaFock m α := kappaFock_pos hm hα
  refine IsSeqClosed.isClosed fun v u hv hlim ↦ ?_
  choose f hf hu using hv
  have hunif : ∀ R > (0 : ℝ), ∃ gR : ℂ → ℂ, DifferentiableOn ℂ gR (ball 0 R) ∧
      TendstoLocallyUniformlyOn f gR atTop (ball 0 R) := fun R hR ↦ by
    let U : Opens ℂ := ⟨ball 0 R, isOpen_ball⟩
    let C : ℝ≥0∞ := ENNReal.ofReal ((kappaFock m α)⁻¹ * Real.exp (α * R ^ m))
    have hmem : ∀ n, MemLp (f n) 2 (volume.restrict (U : Set ℂ)) := fun n ↦
      memLp_restrict_ball_of_memLp_weightedFockMeasure hm hα hR ((Lp.memLp (v n)).ae_eq (hu n))
    let w : ℕ → Lp ℂ 2 (volume.restrict (U : Set ℂ)) := fun n ↦ (hmem n).toLp (f n)
    have hcauchy : CauchySeq w := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      let K : ℝ := √C.toReal
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε / (K + 1)) (by positivity)
      refine ⟨N, fun i hi j hj ↦ ?_⟩
      have hw_sub : w i - w j = ((hmem i).sub (hmem j)).toLp (f i - f j) := by
        ext1; filter_upwards [Lp.coeFn_sub (w i) (w j), (hmem i).coeFn_toLp, (hmem j).coeFn_toLp,
          ((hmem i).sub (hmem j)).coeFn_toLp] with z h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply]
      have heLp : eLpNorm (f i - f j) 2 (volume.restrict (U : Set ℂ)) ≤
          C ^ (1 / (2 : ℝ)) * eLpNorm (v i - v j) 2 (weightedFockMeasure m α) := by
        rw [eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans ((hu i).sub (hu j)))]
        exact eLpNorm_restrict_ball_le_eLpNorm_weightedFockMeasure hm hα hR (f i - f j)
      have hfin : C ^ (1 / (2 : ℝ)) * eLpNorm (v i - v j) 2 (weightedFockMeasure m α) ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
          (Lp.eLpNorm_ne_top _)
      have htr := ENNReal.toReal_mono hfin heLp
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] at htr
      rw [dist_eq_norm, hw_sub, Lp.norm_toLp]
      calc (eLpNorm (f i - f j) 2 (volume.restrict (U : Set ℂ))).toReal
          ≤ K * ‖v i - v j‖ := by rwa [Lp.norm_def]
        _ ≤ (K + 1) * dist (v i) (v j) := by
            rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left (hN i hi j hj) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    exact TauCeti.HolomorphicFunctions.exists_tendstoLocallyUniformlyOn_of_cauchySeq
      (fun n ↦ (hf n).differentiableOn) (fun n ↦ (hmem n).coeFn_toLp) hcauchy
  let g : ℂ → ℂ := fun z ↦ limUnder atTop (fun n ↦ f n z)
  have hloc : TendstoLocallyUniformlyOn f g atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
    obtain ⟨gR, _, hgR⟩ := hunif (max R 1) (by positivity)
    have hgR_K : TendstoUniformlyOn f gR atTop K :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hgR K
        (hR.trans (ball_subset_ball (le_max_left R 1))) hK
    exact hgR_K.congr_right fun z hz ↦ (hgR_K.tendsto_at hz).limUnder_eq.symm
  refine ⟨g, differentiableOn_univ.mp (hloc.differentiableOn
    (Eventually.of_forall fun n ↦ (hf n).differentiableOn) isOpen_univ), ?_⟩
  obtain ⟨ns, hns, hns_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [hns_lim, ae_all_iff.2 hu] with z hz hzu
  exact tendsto_nhds_unique hz (((hloc.tendsto_at (mem_univ z)).comp hns.tendsto_atTop).congr
    fun n ↦ (hzu (ns n)).symm)

/-- The generalized Fock Hilbert space $\mathcal F^m_\alpha$ of entire functions square-integrable
against `weightedFockMeasure m α`, modeled as the subtype of `genFockSubmodule m α`. -/
def GeneralizedFockSpace (m α : ℝ) : Type := ↥(genFockSubmodule m α)

namespace GeneralizedFockSpace

/-- Normed additive group structure on `GeneralizedFockSpace m α` inherited from `L²(μ_{m,α})`. -/
instance instNormedAddCommGroup (m α : ℝ) : NormedAddCommGroup (GeneralizedFockSpace m α) :=
  inferInstanceAs (NormedAddCommGroup ↥(genFockSubmodule m α))

/-- Complex inner product space structure on `GeneralizedFockSpace m α` inherited from
`L²(μ_{m,α})`. -/
instance instInnerProductSpace (m α : ℝ) : InnerProductSpace ℂ (GeneralizedFockSpace m α) :=
  inferInstanceAs (InnerProductSpace ℂ ↥(genFockSubmodule m α))

/-- Completeness of `GeneralizedFockSpace m α` as a Hilbert space for `m > 0` and `α > 0`. -/
instance instCompleteSpace (m α : ℝ) [hm : Fact (0 < m)] [hα : Fact (0 < α)] :
    CompleteSpace (GeneralizedFockSpace m α) :=
  (isClosed_genFockSubmodule hm.out hα.out).completeSpace_coe

/-- Embedding of `GeneralizedFockSpace m α` into the ambient `L²(μ_{m,α})` space. -/
def toLp (m α : ℝ) (F : GeneralizedFockSpace m α) :
    MeasureTheory.Lp ℂ 2 (weightedFockMeasure m α) :=
  (F : ↥(genFockSubmodule m α)).1

/-- Injectivity of `GeneralizedFockSpace.toLp m α`. -/
theorem toLp_injective (m α : ℝ) : Function.Injective (toLp m α) := fun _ _ h ↦ Subtype.ext h

/-- The embedding `toLp m α` preserves the `L²` norm. -/
@[simp] theorem norm_toLp (m α : ℝ) (F : GeneralizedFockSpace m α) : ‖toLp m α F‖ = ‖F‖ := rfl

/-- The embedding `toLp m α` preserves the `L²` inner product. -/
@[simp] theorem inner_toLp (m α : ℝ) (F G : GeneralizedFockSpace m α) :
    ⟪toLp m α F, toLp m α G⟫_ℂ = ⟪F, G⟫_ℂ := rfl

/-- Construct an element of `GeneralizedFockSpace m α` from an entire `L²(μ_{m,α})` function. -/
def ofEntire {m α : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hm : MemLp f 2 (weightedFockMeasure m α)) : GeneralizedFockSpace m α :=
  ⟨hm.toLp f, ⟨f, hf, hm.coeFn_toLp⟩⟩

/-- Definitional unfolding of `GeneralizedFockSpace.ofEntire`. -/
theorem ofEntire_def {m α : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hm : MemLp f 2 (weightedFockMeasure m α)) :
    ofEntire hf hm = ⟨hm.toLp f, ⟨f, hf, hm.coeFn_toLp⟩⟩ := rfl

/-- Inner product on `GeneralizedFockSpace m α` expressed via entire representatives. -/
theorem inner_eq_integral {m α : ℝ} (F G : GeneralizedFockSpace m α) {f g : ℂ → ℂ}
    (hf : toLp m α F =ᵐ[weightedFockMeasure m α] f)
    (hg : toLp m α G =ᵐ[weightedFockMeasure m α] g) :
    ⟪F, G⟫_ℂ = ∫ z : ℂ, starRingEnd ℂ (f z) * g z ∂weightedFockMeasure m α := by
  rw [← inner_toLp, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with z hfz hgz
  change ⟪(toLp m α F : ℂ → ℂ) z, (toLp m α G : ℂ → ℂ) z⟫_ℂ = starRingEnd ℂ (f z) * g z
  rw [RCLike.inner_apply, hfz, hgz, mul_comm]

/-- Squared norm on `GeneralizedFockSpace m α` expressed via an entire representative. -/
theorem norm_sq_eq_integral {m α : ℝ} (F : GeneralizedFockSpace m α) {f : ℂ → ℂ}
    (hf : toLp m α F =ᵐ[weightedFockMeasure m α] f) :
    ‖F‖ ^ 2 = ∫ z : ℂ, ‖f z‖ ^ 2 ∂weightedFockMeasure m α := by
  rw [← norm_toLp, norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← RCLike.reCLM_apply,
    ← RCLike.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) (toLp m α F) (toLp m α F))]
  refine integral_congr_ae ?_
  filter_upwards [hf] with z hfz
  change RCLike.re ⟪(toLp m α F : ℂ → ℂ) z, (toLp m α F : ℂ → ℂ) z⟫_ℂ = ‖f z‖ ^ 2
  rw [hfz, inner_self_eq_norm_sq_to_K]; norm_cast

/-- Pointwise evaluation on `GeneralizedFockSpace m α` is bounded by `C * ‖F‖` for entire
representatives. -/
theorem exists_norm_apply_le {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (z : ℂ) :
    ∃ C : ℝ, ∀ (F : GeneralizedFockSpace m α) {f : ℂ → ℂ},
      Differentiable ℂ f → toLp m α F =ᵐ[weightedFockMeasure m α] f → ‖f z‖ ≤ C * ‖F‖ := by
  have hκ : 0 < kappaFock m α := kappaFock_pos hm hα
  let R : ℝ := ‖z‖ + 2
  have hR : 0 < R := by positivity
  let U : Opens ℂ := ⟨ball 0 R, isOpen_ball⟩
  have hball : closedBall z 1 ⊆ (U : Set ℂ) := fun w hw ↦ by
    rw [show (U : Set ℂ) = ball 0 R from rfl, mem_ball_zero_iff]
    have hzw : ‖w - z‖ ≤ 1 := by simpa [dist_eq_norm] using hw
    calc ‖w‖ ≤ ‖z‖ + ‖w - z‖ := norm_le_insert' w z
      _ < ‖z‖ + 2 := by linarith
  let Cvol : ℝ := (volume.real (ball (0 : ℂ) 1))⁻¹ *
    ((volume (ball (0 : ℂ) 1)) ^ (1 / 2 : ℝ)).toReal
  let Cfock : ℝ≥0∞ := ENNReal.ofReal ((kappaFock m α)⁻¹ * Real.exp (α * R ^ m))
  refine ⟨Cvol * √Cfock.toReal, fun F {f} hf hae ↦ ?_⟩
  have hmem : MemLp f 2 (volume.restrict (U : Set ℂ)) :=
    memLp_restrict_ball_of_memLp_weightedFockMeasure hm hα hR ((Lp.memLp (toLp m α F)).ae_eq hae)
  have hlp := TauCeti.HolomorphicFunctions.norm_le_Lp_norm hf.differentiableOn hmem.coeFn_toLp
    zero_lt_one hball
  have heLp : eLpNorm f 2 (volume.restrict (U : Set ℂ)) ≤
      Cfock ^ (1 / (2 : ℝ)) * eLpNorm (toLp m α F) 2 (weightedFockMeasure m α) := by
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_restrict_ball_le_eLpNorm_weightedFockMeasure hm hα hR f
  have hfin : Cfock ^ (1 / (2 : ℝ)) * eLpNorm (toLp m α F) 2 (weightedFockMeasure m α) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      (Lp.eLpNorm_ne_top _)
  have htr := ENNReal.toReal_mono hfin heLp
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, ← Lp.norm_def] at htr
  calc ‖f z‖ ≤ Cvol * ‖hmem.toLp f‖ := hlp
    _ = Cvol * (eLpNorm f 2 (volume.restrict (U : Set ℂ))).toReal := by rw [Lp.norm_toLp]
    _ ≤ Cvol * (√Cfock.toReal * ‖toLp m α F‖) := mul_le_mul_of_nonneg_left htr (by positivity)
    _ = (Cvol * √Cfock.toReal) * ‖F‖ := by dsimp only [Cvol]; rw [norm_toLp]; ring

end GeneralizedFockSpace

/-! ### 4. Reproducing Kernel via Mittag-Leffler Function -/

/-- Reproducing kernel
$K_\alpha(z,w) = \Gamma(2/m)\,E_{2/m,\,2/m}(\alpha^{2/m} z\overline{w})$
of the generalized Fock space $\mathcal F^m_\alpha$. -/
def genFockKernel (m α : ℝ) (z w : ℂ) : ℂ :=
  (Real.Gamma (2 / m) : ℂ) *
    Complex.mittagLeffler ((2 / m : ℝ) : ℂ) ((2 / m : ℝ) : ℂ)
      (((α ^ (2 / m) : ℝ) : ℂ) * (z * starRingEnd ℂ w))

/-- Definitional unfolding of `genFockKernel`. -/
theorem genFockKernel_def (m α : ℝ) (z w : ℂ) :
    genFockKernel m α z w =
      (Real.Gamma (2 / m) : ℂ) *
        Complex.mittagLeffler ((2 / m : ℝ) : ℂ) ((2 / m : ℝ) : ℂ)
          (((α ^ (2 / m) : ℝ) : ℂ) * (z * starRingEnd ℂ w)) := rfl

/-- Hermitian conjugate symmetry $\overline{K_\alpha(z,w)} = K_\alpha(w,z)$. -/
theorem genFockKernel_conj_symm (m α : ℝ) (z w : ℂ) :
    starRingEnd ℂ (genFockKernel m α z w) = genFockKernel m α w z := by
  rw [genFockKernel_def, genFockKernel_def, Complex.mittagLeffler_def, Complex.mittagLeffler_def,
    map_mul, Complex.conj_ofReal, Complex.conj_tsum]
  congr 2; ext n
  rw [map_div₀, map_pow, map_mul, map_mul, Complex.conj_ofReal,
    starRingEnd_self_apply, mul_comm (starRingEnd ℂ z) w, ← Complex.Gamma_conj, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_natCast]

/-- For `m > 0`, `z ↦ genFockKernel m α z w` is entire on `ℂ`. -/
@[fun_prop] theorem differentiable_genFockKernel_left {m α : ℝ} (hm : 0 < m) (w : ℂ) :
    Differentiable ℂ (fun z : ℂ ↦ genFockKernel m α z w) := by
  have hre : 0 < ((2 / m : ℝ) : ℂ).re := by simpa using div_pos two_pos hm
  have hml := Complex.differentiable_mittagLeffler hre ((2 / m : ℝ) : ℂ)
  unfold genFockKernel
  fun_prop

/-- Series expansion
$K_\alpha(z,w) = \Gamma(2/m)\sum_{n=0}^\infty
\frac{\alpha^{2n/m}(z\overline{w})^n}{\Gamma((2n+2)/m)}$ for `m > 0` and `α > 0`. -/
theorem genFockKernel_eq_tsum {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (z w : ℂ) :
    genFockKernel m α z w =
      (Real.Gamma (2 / m) : ℂ) *
        ∑' n : ℕ,
          (((α ^ (2 * (n : ℝ) / m) : ℝ) : ℂ) * (z * starRingEnd ℂ w) ^ n) /
            (Real.Gamma ((2 * (n : ℝ) + 2) / m) : ℂ) := by
  rw [genFockKernel_def, Complex.mittagLeffler_def]
  congr 2; ext n
  have hnum : ((((α ^ (2 / m) : ℝ) : ℂ) * (z * starRingEnd ℂ w))) ^ n =
      ((α ^ (2 * (n : ℝ) / m) : ℝ) : ℂ) * (z * starRingEnd ℂ w) ^ n := by
    rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast (α ^ (2 / m)) n,
      ← Real.rpow_mul hα.le]
    congr 3; ring
  have hden : Complex.Gamma (((2 / m : ℝ) : ℂ) * (n : ℂ) + ((2 / m : ℝ) : ℂ)) =
      (Real.Gamma ((2 * (n : ℝ) + 2) / m) : ℂ) := by
    rw [← Complex.Gamma_ofReal]
    have harg : (2 / m) * (n : ℝ) + (2 / m) = (2 * (n : ℝ) + 2) / m := by
      field_simp [hm.ne']
    rw [← harg]; push_cast; rfl
  rw [hnum, hden]

/-- Strict positivity and reality of `genFockKernel m α z z` on the diagonal for `m > 0`,
`α > 0`. -/
theorem genFockKernel_diag_pos {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (z : ℂ) :
    0 < (genFockKernel m α z z).re ∧ ((genFockKernel m α z z).re : ℂ) = genFockKernel m α z z := by
  have hreal : genFockKernel m α z z =
      ((Real.Gamma (2 / m) * Real.mittagLeffler (2 / m) (2 / m) (α ^ (2 / m) * ‖z‖ ^ 2) : ℝ) :
        ℂ) := by
    rw [genFockKernel_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_mittagLeffler, Complex.ofReal_mul]
  have hre : (genFockKernel m α z z).re =
      Real.Gamma (2 / m) * Real.mittagLeffler (2 / m) (2 / m) (α ^ (2 / m) * ‖z‖ ^ 2) := by
    rw [hreal, Complex.ofReal_re]
  refine ⟨?_, ?_⟩
  · rw [hre]
    have hG : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos (by positivity)
    have hML : 0 < Real.mittagLeffler (2 / m) (2 / m) (α ^ (2 / m) * ‖z‖ ^ 2) :=
      Real.mittagLeffler_pos (by positivity) (by positivity) (by positivity)
    positivity
  · rw [hre, ← hreal]

/-- Classical Bargmann–Fock specialization
$K_\alpha(z,w) = \mathrm{e}^{\alpha z\overline{w}}$ at `m = 2` for `α > 0`. -/
@[simp] theorem genFockKernel_two {α : ℝ} (hα : 0 < α) (z w : ℂ) :
    genFockKernel 2 α z w = Complex.exp ((α : ℂ) * (z * starRingEnd ℂ w)) := by
  have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  refine (mul_right_inj' hα0).mp ?_
  rw [genFockKernel_def, div_self two_ne_zero, Real.Gamma_one, Complex.ofReal_one, one_mul,
    Real.rpow_one, Complex.mittagLeffler_one_one]

private lemma circleIntegral_conj_pow_mul_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ)
    {r : ℝ} (hr : 0 < r) :
    (∫ θ in -π..π, starRingEnd ℂ (circleMap 0 r θ) ^ n * f (circleMap 0 r θ)) =
      (2 * π / n.factorial * iteratedDeriv n f 0) * (r : ℂ) ^ (2 * n) := by
  have hper : Function.Periodic
      (fun θ ↦ starRingEnd ℂ (circleMap 0 r θ) ^ n * f (circleMap 0 r θ)) (2 * π) :=
    fun θ ↦ by simp [periodic_circleMap 0 r θ]
  rw [show (∫ θ in -π..π, starRingEnd ℂ (circleMap 0 r θ) ^ n * f (circleMap 0 r θ)) =
      ∫ θ in 0..2 * π, starRingEnd ℂ (circleMap 0 r θ) ^ n * f (circleMap 0 r θ) by
    simpa [show -π + 2 * π = π by ring, zero_add] using hper.intervalIntegral_add_eq (-π) 0]
  have hc := DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul hr n
    hf.differentiableOn.diffContOnCl (c := 0)
  rw [circleIntegral] at hc
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hp : ∀ θ : ℝ, deriv (circleMap 0 r) θ •
      ((1 / (circleMap 0 r θ - 0) ^ (n + 1)) • f (circleMap 0 r θ)) =
      (Complex.I / (r : ℂ) ^ (2 * n)) *
        (starRingEnd ℂ (circleMap 0 r θ) ^ n * f (circleMap 0 r θ)) := fun θ ↦ by
    set z := circleMap 0 r θ
    have hzn : ‖z‖ = r := by simp [z, abs_of_pos hr]
    have hz0 : z ≠ 0 := by rw [← norm_ne_zero_iff, hzn]; exact hr.ne'
    have hpow : starRingEnd ℂ z ^ n * z ^ n = (r : ℂ) ^ (2 * n) := by
      rw [← mul_pow, Complex.conj_mul', hzn, ← pow_mul]
    rw [deriv_circleMap, sub_zero, smul_eq_mul, smul_eq_mul, ← hpow, pow_succ]
    field_simp [hz0]; rfl
  simp_rw [hp, intervalIntegral.integral_const_mul, smul_eq_mul] at hc
  rw [← mul_right_inj' (div_ne_zero Complex.I_ne_zero (pow_ne_zero _ hr0)), hc]
  field_simp [hr0, Complex.I_ne_zero]

private lemma integrable_conj_pow_mul_of_memLp {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (n : ℕ)
    {f : ℂ → ℂ} (hf_cont : Continuous f) (hf_lp : MemLp f 2 (weightedFockMeasure m α)) :
    Integrable (fun z : ℂ ↦ starRingEnd ℂ z ^ n * f z) (weightedFockMeasure m α) := by
  have h1 : Integrable (fun z : ℂ ↦ ‖z‖ ^ (2 * n)) (weightedFockMeasure m α) :=
    integrable_norm_pow_weightedFockMeasure hm hα (2 * n)
  have h2 : Integrable (fun z : ℂ ↦ ‖f z‖ ^ 2) (weightedFockMeasure m α) :=
    (memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable).mp hf_lp
  refine (h1.add h2).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  have hsq : ‖z‖ ^ (2 * n) = (‖z‖ ^ n) ^ 2 := by rw [← pow_mul, mul_comm 2 n]
  dsimp only [Pi.add_apply]
  rw [norm_mul, norm_pow, Complex.norm_conj, hsq]
  nlinarith [sq_nonneg (‖z‖ ^ n - ‖f z‖)]

private lemma integral_conj_pow_mul_entire {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (n : ℕ)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf_lp : MemLp f 2 (weightedFockMeasure m α)) :
    (∫ z : ℂ, starRingEnd ℂ z ^ n * f z ∂weightedFockMeasure m α) =
      (iteratedDeriv n f 0 / n.factorial) * (fockMonomialNormSq m α n : ℂ) := by
  have hint_f : Integrable (fun z : ℂ ↦ (kappaFock m α * Real.exp (-α * ‖z‖ ^ m)) •
      (starRingEnd ℂ z ^ n * f z)) volume :=
    (integrable_weightedFockMeasure_iff hm hα).mp
      (integrable_conj_pow_mul_of_memLp hm hα n hf.continuous hf_lp)
  have hint_zn : Integrable (fun z : ℂ ↦ (kappaFock m α * Real.exp (-α * ‖z‖ ^ m)) •
      (starRingEnd ℂ z ^ n * z ^ n)) volume :=
    (integrable_weightedFockMeasure_iff hm hα).mp
      (integrable_conj_pow_mul_of_memLp hm hα n (by fun_prop)
        (memLp_pow_weightedFockMeasure hm hα n))
  have hmom := integral_conj_pow_mul_pow_weightedFockMeasure hm hα n n
  simp only [↓reduceIte] at hmom
  rw [integral_weightedFockMeasure hm hα, hint_zn.integral_eq_integral_circleMap 0] at hmom
  rw [integral_weightedFockMeasure hm hα, hint_f.integral_eq_integral_circleMap 0,
    setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_,
    integral_const_mul (iteratedDeriv n f 0 / n.factorial), hmom, fockMonomialNormSq_def]
  have hnorm : ∀ θ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by simp [abs_of_pos hr]
  have hc2 : ∀ θ, starRingEnd ℂ (circleMap 0 r θ) ^ n * circleMap 0 r θ ^ n = (r : ℂ) ^ (2 * n) :=
    fun θ ↦ by rw [← mul_pow, Complex.conj_mul', hnorm θ, ← pow_mul]
  change r • (∫ θ in -π..π, (kappaFock m α * Real.exp (-α * ‖circleMap 0 r θ‖ ^ m)) •
      (starRingEnd ℂ (circleMap 0 r θ) ^ n * f (circleMap 0 r θ))) =
    (iteratedDeriv n f 0 / n.factorial) *
      (r • ∫ θ in -π..π, (kappaFock m α * Real.exp (-α * ‖circleMap 0 r θ‖ ^ m)) •
        (starRingEnd ℂ (circleMap 0 r θ) ^ n * circleMap 0 r θ ^ n))
  simp_rw [hnorm, hc2, intervalIntegral.integral_smul,
    circleIntegral_conj_pow_mul_entire hf n hr, intervalIntegral.integral_const,
    show π - -π = 2 * π by ring, Complex.real_smul]
  push_cast; ring

private lemma real_gamma_div_eq_inv_fockMonomialNormSq {m α : ℝ} (hm : 0 < m) (hα : 0 < α)
    (n : ℕ) :
    Real.Gamma (2 / m) * (α ^ (2 * (n : ℝ) / m) / Real.Gamma ((2 * (n : ℝ) + 2) / m)) =
      (fockMonomialNormSq m α n)⁻¹ := by
  have _ := hm
  rw [fockMonomialNormSq_def, mul_inv, inv_div, ← Real.rpow_neg hα.le, neg_neg]
  ring

private lemma hasSum_genFockKernel_left {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (z w : ℂ) :
    HasSum (fun n : ℕ ↦ ((fockMonomialNormSq m α n)⁻¹ : ℂ) * starRingEnd ℂ z ^ n * w ^ n)
      (genFockKernel m α w z) := by
  have hre : 0 < ((2 / m : ℝ) : ℂ).re := by simpa using div_pos two_pos hm
  have hml := (Complex.hasSum_mittagLeffler hre ((2 / m : ℝ) : ℂ)
    (((α ^ (2 / m) : ℝ) : ℂ) * (w * starRingEnd ℂ z))).mul_left (Real.Gamma (2 / m) : ℂ)
  rw [← genFockKernel_def] at hml
  refine hml.congr_fun fun n ↦ ?_
  have hnum : ((((α ^ (2 / m) : ℝ) : ℂ) * (w * starRingEnd ℂ z))) ^ n =
      ((α ^ (2 * (n : ℝ) / m) : ℝ) : ℂ) * (starRingEnd ℂ z ^ n * w ^ n) := by
    rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast (α ^ (2 / m)) n,
      ← Real.rpow_mul hα.le, mul_comm w (starRingEnd ℂ z), mul_pow]
    congr 3; ring
  have hden : Complex.Gamma (((2 / m : ℝ) : ℂ) * (n : ℂ) + ((2 / m : ℝ) : ℂ)) =
      (Real.Gamma ((2 * (n : ℝ) + 2) / m) : ℂ) := by
    rw [← Complex.Gamma_ofReal]
    have harg : (2 / m) * (n : ℝ) + (2 / m) = (2 * (n : ℝ) + 2) / m := by field_simp [hm.ne']
    rw [← harg]; push_cast; rfl
  have hcoeff : ((Real.Gamma (2 / m) : ℂ) *
      (((α ^ (2 * (n : ℝ) / m) : ℝ) : ℂ) / (Real.Gamma ((2 * (n : ℝ) + 2) / m) : ℂ))) =
      ((fockMonomialNormSq m α n)⁻¹ : ℂ) := by
    exact_mod_cast real_gamma_div_eq_inv_fockMonomialNormSq hm hα n
  rw [hnum, hden]
  calc ((fockMonomialNormSq m α n)⁻¹ : ℂ) * starRingEnd ℂ z ^ n * w ^ n
      = ((Real.Gamma (2 / m) : ℂ) *
          (((α ^ (2 * (n : ℝ) / m) : ℝ) : ℂ) / (Real.Gamma ((2 * (n : ℝ) + 2) / m) : ℂ))) *
          starRingEnd ℂ z ^ n * w ^ n := by rw [hcoeff]
    _ = (Real.Gamma (2 / m) : ℂ) *
          (((α ^ (2 * (n : ℝ) / m) : ℝ) : ℂ) * (starRingEnd ℂ z ^ n * w ^ n) /
            (Real.Gamma ((2 * (n : ℝ) + 2) / m) : ℂ)) := by ring

private lemma iteratedDeriv_genFockKernel_left {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (z : ℂ)
    (n : ℕ) :
    iteratedDeriv n (fun w : ℂ ↦ genFockKernel m α w z) 0 / n.factorial =
      ((fockMonomialNormSq m α n)⁻¹ : ℂ) * starRingEnd ℂ z ^ n := by
  let a : ℕ → ℂ := fun k ↦ ((fockMonomialNormSq m α k)⁻¹ : ℂ) * starRingEnd ℂ z ^ k
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ a
  have hsum_norm : ∀ R : ℝ, 0 ≤ R → Summable fun k : ℕ ↦ ‖a k‖ * R ^ k := fun R hR ↦ by
    have hre : 0 < ((2 / m : ℝ) : ℂ).re := by simpa using div_pos two_pos hm
    have hs := (Complex.summable_norm_mittagLeffler_term hre ((2 / m : ℝ) : ℂ)
      (((α ^ (2 / m) : ℝ) : ℂ) * (R * ‖z‖))).mul_left (Real.Gamma (2 / m))
    refine hs.congr fun k ↦ ?_
    have hk_pos : 0 < fockMonomialNormSq m α k := fockMonomialNormSq_pos hm hα k
    have hnum : ‖((((α ^ (2 / m) : ℝ) : ℂ) * (R * ‖z‖))) ^ k‖ =
        α ^ (2 * (k : ℝ) / m) * (‖z‖ ^ k * R ^ k) := by
      rw [norm_pow, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hα.le _), Real.norm_of_nonneg hR,
        Real.norm_of_nonneg (norm_nonneg z), mul_pow, mul_pow,
        ← Real.rpow_natCast (α ^ (2 / m)) k, ← Real.rpow_mul hα.le]
      congr 1
      · congr 1; ring
      · ring
    have hden : ‖Complex.Gamma (((2 / m : ℝ) : ℂ) * (k : ℂ) + ((2 / m : ℝ) : ℂ))‖ =
        Real.Gamma ((2 * (k : ℝ) + 2) / m) := by
      have harg : ((2 / m : ℝ) : ℂ) * (k : ℂ) + ((2 / m : ℝ) : ℂ) =
          (((2 * (k : ℝ) + 2) / m : ℝ) : ℂ) := by push_cast; ring
      rw [harg, Complex.Gamma_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le]
    dsimp only [a]
    rw [norm_mul, norm_pow, Complex.norm_conj, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hk_pos.le, norm_div, hnum, hden, ← mul_div_assoc, ← mul_assoc,
      mul_div_right_comm, mul_div_assoc,
      real_gamma_div_eq_inv_fockMonomialNormSq hm hα k, mul_assoc]
  have hrad : p.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ p.le_radius_of_summable_norm ?_
    refine (hsum_norm r.1 r.2).congr fun k ↦ ?_
    dsimp only [p]; rw [FormalMultilinearSeries.ofScalars_norm]; rfl
  have hp : HasFPowerSeriesOnBall (fun w : ℂ ↦ genFockKernel m α w z) p 0 ⊤ := by
    have h0 := p.hasFPowerSeriesOnBall (by simp [hrad])
    rw [hrad] at h0; refine h0.congr fun w _ ↦ ?_
    change (∑' k : ℕ, p k (fun _ ↦ w)) = genFockKernel m α w z
    have hterm : ∀ k : ℕ, p k (fun _ ↦ w) =
        ((fockMonomialNormSq m α k)⁻¹ : ℂ) * starRingEnd ℂ z ^ k * w ^ k := fun k ↦ by
      dsimp only [p, a]
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
    simp_rw [hterm]
    exact (hasSum_genFockKernel_left hm hα z w).tsum_eq
  have han : AnalyticAt ℂ (fun w : ℂ ↦ genFockKernel m α w z) 0 :=
    (differentiable_genFockKernel_left hm z).analyticAt 0
  have heq := hp.hasFPowerSeriesAt.eq_formalMultilinearSeries han.hasFPowerSeriesAt
  have happ := DFunLike.congr_fun
    (congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q n) heq).symm (fun _ ↦ 1)
  dsimp only [p, a] at happ
  simpa [FormalMultilinearSeries.ofScalars_apply_eq] using happ

private lemma memLp_genFockKernel_left {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (z : ℂ) :
    MemLp (fun w : ℂ ↦ genFockKernel m α w z) 2 (weightedFockMeasure m α) := by
  let μ := weightedFockMeasure m α
  let c : ℕ → ℝ := fun n ↦ (fockMonomialNormSq m α n)⁻¹
  let S : ℕ → ℂ → ℂ := fun N w ↦ ∑ n ∈ Finset.range N, ((c n : ℂ) * starRingEnd ℂ z ^ n) * w ^ n
  have hS_norm_sq : ∀ N : ℕ, ∀ w : ℂ, ((‖S N w‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (((c j : ℂ) * z ^ j) * ((c k : ℂ) * starRingEnd ℂ z ^ k)) *
          (starRingEnd ℂ w ^ j * w ^ k) := fun N w ↦ by
    rw [Complex.ofReal_pow, ← Complex.conj_mul']
    dsimp only [S]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, map_pow, Complex.conj_ofReal, starRingEnd_self_apply]
    ring
  have hS_int : ∀ N : ℕ, (∫ w : ℂ, ‖S N w‖ ^ 2 ∂μ) =
      ∑ n ∈ Finset.range N, c n * ‖z‖ ^ (2 * n) := fun N ↦ by
    apply Complex.ofReal_injective
    rw [← RCLike.ofReal_eq_complex_ofReal, ← integral_ofReal]
    simp_rw [RCLike.ofReal_eq_complex_ofReal, hS_norm_sq N]
    have hint_pair : ∀ j k : ℕ, Integrable (fun w : ℂ ↦
        (((c j : ℂ) * z ^ j) * ((c k : ℂ) * starRingEnd ℂ z ^ k)) *
          (starRingEnd ℂ w ^ j * w ^ k)) μ := fun j k ↦
      ((integrable_conj_pow_mul_of_memLp hm hα j (by fun_prop)
        (memLp_pow_weightedFockMeasure hm hα k)).const_mul _)
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_pair j k,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hint_pair j k]
    dsimp only [μ]
    simp_rw [integral_const_mul, integral_conj_pow_mul_pow_weightedFockMeasure hm hα]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, ← fockMonomialNormSq_def]
      have hcn : (fockMonomialNormSq m α j : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (fockMonomialNormSq_pos hm hα j).ne'
      have hzn : z ^ j * starRingEnd ℂ z ^ j = ((‖z‖ ^ (2 * j) : ℝ) : ℂ) := by
        rw [← mul_pow, Complex.mul_conj', ← pow_mul, mul_comm 2 j, Complex.ofReal_pow]
      dsimp only [c]
      rw [Complex.ofReal_mul, Complex.ofReal_inv]
      calc (((fockMonomialNormSq m α j : ℂ)⁻¹ * z ^ j) *
              ((fockMonomialNormSq m α j : ℂ)⁻¹ * starRingEnd ℂ z ^ j)) *
            (fockMonomialNormSq m α j : ℂ)
          = ((fockMonomialNormSq m α j : ℂ)⁻¹ * (fockMonomialNormSq m α j : ℂ)) *
              (fockMonomialNormSq m α j : ℂ)⁻¹ * (z ^ j * starRingEnd ℂ z ^ j) := by ring
        _ = (fockMonomialNormSq m α j : ℂ)⁻¹ * ((‖z‖ ^ (2 * j) : ℝ) : ℂ) := by
            rw [inv_mul_cancel₀ hcn, one_mul, hzn]
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro hjn; exact absurd hj hjn
  have hsum_diag : HasSum (fun n : ℕ ↦ c n * ‖z‖ ^ (2 * n)) (genFockKernel m α z z).re := by
    have h1 := Complex.reCLM.hasSum (hasSum_genFockKernel_left hm hα z z)
    refine h1.congr_fun fun n ↦ ?_
    have hzn : starRingEnd ℂ z ^ n * z ^ n = ((‖z‖ ^ (2 * n) : ℝ) : ℂ) := by
      rw [← mul_pow, Complex.conj_mul', ← pow_mul, mul_comm 2 n, Complex.ofReal_pow]
    dsimp only [c]
    rw [mul_assoc, hzn, Complex.reCLM_apply, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hmem_S : ∀ N : ℕ, MemLp (S N) 2 μ := by
    intro N
    induction N with
    | zero =>
      have h0 : S 0 = 0 := by ext w; simp [S]
      rw [h0]; exact MemLp.zero
    | succ N ih =>
      have hsucc : S (N + 1) = S N + fun w : ℂ ↦ ((c N : ℂ) * starRingEnd ℂ z ^ N) * w ^ N := by
        ext w; simp [S, Finset.sum_range_succ]
      rw [hsucc]
      exact ih.add ((memLp_pow_weightedFockMeasure hm hα N).const_mul _)
  have hS_lint_le : ∀ N : ℕ,
      (∫⁻ w : ℂ, ENNReal.ofReal (‖S N w‖ ^ 2) ∂μ) ≤ ENNReal.ofReal (genFockKernel m α z z).re := by
    intro N
    have hint_S : Integrable (fun w : ℂ ↦ ‖S N w‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (by fun_prop)).mp (hmem_S N)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_S (ae_of_all _ fun _ ↦ sq_nonneg _), hS_int N]
    exact ENNReal.ofReal_le_ofReal (hsum_diag.summable.sum_le_tsum (Finset.range N)
      (fun n _ ↦ by
        have hpos := fockMonomialNormSq_pos hm hα n
        dsimp only [c]; positivity) |>.trans_eq hsum_diag.tsum_eq)
  have hliminf : (fun w : ℂ ↦ ENNReal.ofReal (‖genFockKernel m α w z‖ ^ 2)) =
      fun w : ℂ ↦ liminf (fun N ↦ ENNReal.ofReal (‖S N w‖ ^ 2)) atTop := by
    ext w
    have hsum_w : Tendsto (fun N ↦ S N w) atTop (𝓝 (genFockKernel m α w z)) := by
      dsimp only [S, c]
      push_cast
      exact (hasSum_genFockKernel_left hm hα z w).tendsto_sum_nat
    have ht : Tendsto (fun N ↦ ENNReal.ofReal (‖S N w‖ ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (‖genFockKernel m α w z‖ ^ 2))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        (((continuous_id.norm.pow 2).tendsto _).comp hsum_w)
    exact ht.liminf_eq.symm
  have hfatou : (∫⁻ w : ℂ, ENNReal.ofReal (‖genFockKernel m α w z‖ ^ 2) ∂μ) < ∞ := by
    rw [hliminf]
    refine (lintegral_liminf_le fun N ↦ by fun_prop).trans_lt ?_
    exact (Filter.liminf_le_of_frequently_le'
      (Eventually.of_forall hS_lint_le).frequently).trans_lt ENNReal.ofReal_lt_top
  rw [memLp_two_iff_integrable_sq_norm
    (differentiable_genFockKernel_left hm z).continuous.aestronglyMeasurable]
  exact ⟨(differentiable_genFockKernel_left hm z).continuous.norm.pow 2 |>.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).mpr hfatou⟩

/-- For `m > 0` and `α > 0`, `w ↦ genFockKernel m α z w` belongs to
`L²(ℂ, weightedFockMeasure m α)`. -/
theorem memLp_genFockKernel_right {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (z : ℂ) :
    MemLp (fun w : ℂ ↦ genFockKernel m α z w) 2 (weightedFockMeasure m α) := by
  have hL := memLp_genFockKernel_left hm hα z
  rw [memLp_two_iff_integrable_sq_norm] at hL ⊢
  · refine hL.congr (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [← genFockKernel_conj_symm, Complex.norm_conj]
  · have hc : Continuous (fun w : ℂ ↦ starRingEnd ℂ (genFockKernel m α w z)) :=
      Complex.continuous_conj.comp (differentiable_genFockKernel_left hm z).continuous
    simpa only [genFockKernel_conj_symm] using hc.aestronglyMeasurable
  · exact (differentiable_genFockKernel_left hm z).continuous.aestronglyMeasurable

/-- Reproducing kernel identity: for `F : GeneralizedFockSpace m α` with entire representative `f`,
$f(z) = \int_{\mathbb{C}} f(w)\,K_\alpha(z, w)\,d\mu_{m,\alpha}(w)$. -/
theorem integral_mul_genFockKernel {m α : ℝ} (hm : 0 < m) (hα : 0 < α)
    (F : GeneralizedFockSpace m α) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hF : GeneralizedFockSpace.toLp m α F =ᵐ[weightedFockMeasure m α] f) (z : ℂ) :
    f z = ∫ w : ℂ, f w * genFockKernel m α z w ∂weightedFockMeasure m α := by
  have _ : Fact (0 < m) := ⟨hm⟩
  have _ : Fact (0 < α) := ⟨hα⟩
  let kerZ : GeneralizedFockSpace m α :=
    GeneralizedFockSpace.ofEntire (differentiable_genFockKernel_left hm z)
      (memLp_genFockKernel_left hm hα z)
  let mon : ℕ → GeneralizedFockSpace m α := fun n ↦
    GeneralizedFockSpace.ofEntire (differentiable_pow n) (memLp_pow_weightedFockMeasure hm hα n)
  have hmon_ker : ∀ n : ℕ, ⟪kerZ, mon n⟫_ℂ = z ^ n := fun n ↦ by
    rw [← inner_conj_symm,
      GeneralizedFockSpace.inner_eq_integral (mon n) kerZ
        (memLp_pow_weightedFockMeasure hm hα n).coeFn_toLp
        (memLp_genFockKernel_left hm hα z).coeFn_toLp]
    simp only [map_pow]
    rw [integral_conj_pow_mul_entire hm hα n (differentiable_genFockKernel_left hm z)
        (memLp_genFockKernel_left hm hα z),
      iteratedDeriv_genFockKernel_left hm hα z n]
    have hpos := fockMonomialNormSq_pos hm hα n
    have hfn : (fockMonomialNormSq m α n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [mul_right_comm, inv_mul_cancel₀ hfn, one_mul, map_pow, starRingEnd_self_apply]
  let L₁ : GeneralizedFockSpace m α →L[ℂ] ℂ := LinearMap.mkContinuousOfExistsBound
    { toFun := fun G ↦ ⟪kerZ, G⟫_ℂ
      map_add' := fun G₁ G₂ ↦ inner_add_right kerZ G₁ G₂
      map_smul' := fun c G ↦ inner_smul_right kerZ G c }
    ⟨‖kerZ‖, fun G ↦ norm_inner_le_norm kerZ G⟩
  obtain ⟨C, hC⟩ := GeneralizedFockSpace.exists_norm_apply_le hm hα z
  have hrep_unique : ∀ G : GeneralizedFockSpace m α,
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
        GeneralizedFockSpace.toLp m α G =ᵐ[weightedFockMeasure m α] g :=
    fun G ↦ (G : ↥(genFockSubmodule m α)).2
  let evFun : GeneralizedFockSpace m α → ℂ := fun G ↦ (hrep_unique G).choose z
  have hev_eq : ∀ (G : GeneralizedFockSpace m α) {g : ℂ → ℂ}, Differentiable ℂ g →
      GeneralizedFockSpace.toLp m α G =ᵐ[weightedFockMeasure m α] g → evFun G = g z := by
    intro G g hg hae
    have : (weightedFockMeasure m α).IsOpenPosMeasure :=
      isOpenPosMeasure_weightedFockMeasure hm hα
    exact congrFun (Measure.eq_of_ae_eq
      (((hrep_unique G).choose_spec.2).symm.trans hae)
      (hrep_unique G).choose_spec.1.continuous hg.continuous) z
  let L₂ : GeneralizedFockSpace m α →L[ℂ] ℂ := LinearMap.mkContinuousOfExistsBound
    { toFun := evFun
      map_add' := fun G₁ G₂ ↦ by
        obtain ⟨g₁, hg₁, hae₁⟩ := hrep_unique G₁
        obtain ⟨g₂, hg₂, hae₂⟩ := hrep_unique G₂
        rw [hev_eq G₁ hg₁ hae₁, hev_eq G₂ hg₂ hae₂,
          hev_eq (G₁ + G₂) (hg₁.add hg₂) ((Lp.coeFn_add _ _).trans (hae₁.add hae₂)),
          Pi.add_apply]
      map_smul' := fun c G ↦ by
        obtain ⟨g, hg, hae⟩ := hrep_unique G
        rw [hev_eq G hg hae,
          hev_eq (c • G) (hg.const_smul c) ((Lp.coeFn_smul _ _).trans (hae.const_smul c)),
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rfl }
    ⟨C, fun G ↦ hC G (hrep_unique G).choose_spec.1 (hrep_unique G).choose_spec.2⟩
  have hspan_orth : (Submodule.span ℂ (Set.range mon))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro G hG
    obtain ⟨g, hg, hae⟩ := hrep_unique G
    have hderiv : ∀ n : ℕ, iteratedDeriv n g 0 = 0 := fun n ↦ by
      have horth : ⟪mon n, G⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hG _ (Submodule.subset_span ⟨n, rfl⟩)
      rw [GeneralizedFockSpace.inner_eq_integral (mon n) G
        (memLp_pow_weightedFockMeasure hm hα n).coeFn_toLp hae] at horth
      simp only [map_pow] at horth
      rw [integral_conj_pow_mul_entire hm hα n hg ((Lp.memLp _).ae_eq hae),
        mul_eq_zero, div_eq_zero_iff] at horth
      have hpos := fockMonomialNormSq_pos hm hα n
      rcases horth with (h1 | h2) | h3
      · exact h1
      · exact absurd h2 (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
      · exact absurd h3 (Complex.ofReal_ne_zero.mpr hpos.ne')
    have hg0 : g = 0 := by
      ext w
      have htaylor := Complex.hasSum_taylorSeries_of_entire hg 0 w
      simp only [hderiv, smul_zero] at htaylor
      exact htaylor.unique hasSum_zero
    have h0_ae : (GeneralizedFockSpace.toLp m α 0 : ℂ → ℂ) =ᵐ[weightedFockMeasure m α] g := by
      rw [hg0]; exact Lp.coeFn_zero ℂ 2 _
    exact GeneralizedFockSpace.toLp_injective m α (Lp.ext (hae.trans h0_ae.symm))
  have hdense : (Submodule.span ℂ (Set.range mon)).topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr hspan_orth
  have hL_eq : L₁ = L₂ := by
    ext G
    have hmem : G ∈ (Submodule.span ℂ (Set.range mon)).topologicalClosure := by
      rw [hdense]; trivial
    have hclosed : IsClosed {x : GeneralizedFockSpace m α | L₁ x = L₂ x} :=
      isClosed_eq L₁.continuous L₂.continuous
    refine hclosed.closure_subset_iff.mpr ?_ hmem
    intro x hx
    refine Submodule.span_induction (p := fun y _ ↦ L₁ y = L₂ y)
      (fun y hy ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by simp [hu, hv])
      (fun c u _ hu ↦ by simp [hu]) hx
    rcases hy with ⟨n, rfl⟩
    change ⟪kerZ, mon n⟫_ℂ = evFun (mon n)
    rw [hmon_ker n, hev_eq (mon n) (differentiable_pow n)
      (memLp_pow_weightedFockMeasure hm hα n).coeFn_toLp]
  have hF_eval := congrFun (congrArg DFunLike.coe hL_eq) F
  change ⟪kerZ, F⟫_ℂ = evFun F at hF_eval
  rw [hev_eq F hf hF,
    GeneralizedFockSpace.inner_eq_integral kerZ F
      (memLp_genFockKernel_left hm hα z).coeFn_toLp hF] at hF_eval
  rw [← hF_eval]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [genFockKernel_conj_symm, mul_comm]

/-- Squared $L^2(\mu_{m,\alpha})$ norm of the reproducing kernel:
$\int_{\mathbb{C}} |K_\alpha(z, w)|^2\,d\mu_{m,\alpha}(w) = K_\alpha(z, z)$
for `m > 0` and `α > 0`. -/
theorem integral_norm_genFockKernel_sq {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (z : ℂ) :
    (∫ w : ℂ, ‖genFockKernel m α z w‖ ^ 2 ∂weightedFockMeasure m α) =
      (genFockKernel m α z z).re := by
  let kerZ : GeneralizedFockSpace m α :=
    GeneralizedFockSpace.ofEntire (differentiable_genFockKernel_left hm z)
      (memLp_genFockKernel_left hm hα z)
  have hrep := integral_mul_genFockKernel hm hα kerZ (differentiable_genFockKernel_left hm z)
    (memLp_genFockKernel_left hm hα z).coeFn_toLp z
  have hreal := (genFockKernel_diag_pos hm hα z).2
  apply Complex.ofReal_injective
  rw [hreal, hrep, ← RCLike.ofReal_eq_complex_ofReal, ← integral_ofReal]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [RCLike.ofReal_eq_complex_ofReal, ← genFockKernel_conj_symm m α z w, Complex.ofReal_pow,
    ← Complex.conj_mul', mul_comm]

/-! ### 5. Berezin Kernel -/

/-- Berezin kernel
$B_{m,\alpha}(z, w) =
\varkappa_{m,\alpha}\,\frac{|K_\alpha(z, w)|^2}{K_\alpha(z, z)}\,\mathrm{e}^{-\alpha|w|^m}$
associated with the generalized Fock space $\mathcal F^m_\alpha$. -/
def berezinKernel (m α : ℝ) (z w : ℂ) : ℝ :=
  kappaFock m α * (‖genFockKernel m α z w‖ ^ 2 / (genFockKernel m α z z).re) *
    Real.exp (-α * ‖w‖ ^ m)

/-- Definitional unfolding of `berezinKernel`. -/
theorem berezinKernel_def (m α : ℝ) (z w : ℂ) :
    berezinKernel m α z w =
      kappaFock m α * (‖genFockKernel m α z w‖ ^ 2 / (genFockKernel m α z z).re) *
        Real.exp (-α * ‖w‖ ^ m) := rfl

/-- Nonnegativity of `berezinKernel m α z w` for `m > 0` and `α > 0`. -/
theorem berezinKernel_nonneg {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (z w : ℂ) :
    0 ≤ berezinKernel m α z w := by
  rw [berezinKernel_def]
  have hκ : 0 < kappaFock m α := kappaFock_pos hm hα
  have hdiag : 0 < (genFockKernel m α z z).re := (genFockKernel_diag_pos hm hα z).1
  positivity

/-- Joint continuity of `berezinKernel m α` on `ℂ × ℂ` for `m > 0` and `α > 0`. -/
theorem berezinKernel_continuous {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    Continuous (Function.uncurry (berezinKernel m α)) := by
  have hre : 0 < ((2 / m : ℝ) : ℂ).re := by simpa using div_pos two_pos hm
  have hml : Continuous (Complex.mittagLeffler ((2 / m : ℝ) : ℂ) ((2 / m : ℝ) : ℂ)) :=
    (Complex.differentiable_mittagLeffler hre ((2 / m : ℝ) : ℂ)).continuous
  have harg : Continuous (fun p : ℂ × ℂ ↦
      ((α ^ (2 / m) : ℝ) : ℂ) * (p.1 * starRingEnd ℂ p.2)) :=
    continuous_const.mul (continuous_fst.mul (Complex.continuous_conj.comp continuous_snd))
  have hK : Continuous (fun p : ℂ × ℂ ↦ genFockKernel m α p.1 p.2) :=
    continuous_const.mul (hml.comp harg)
  have hdiag_cont : Continuous (fun p : ℂ × ℂ ↦ (genFockKernel m α p.1 p.1).re) :=
    Complex.continuous_re.comp (hK.comp (continuous_fst.prodMk continuous_fst))
  have hdiag_ne : ∀ p : ℂ × ℂ, (genFockKernel m α p.1 p.1).re ≠ 0 := fun p ↦
    (genFockKernel_diag_pos hm hα p.1).1.ne'
  have hrpow : Continuous (fun p : ℂ × ℂ ↦ ‖p.2‖ ^ m) :=
    (continuous_norm.comp continuous_snd).rpow_const fun _ ↦ Or.inr hm.le
  have hexp : Continuous (fun p : ℂ × ℂ ↦ Real.exp (-α * ‖p.2‖ ^ m)) :=
    Real.continuous_exp.comp (continuous_const.mul hrpow)
  have hnum : Continuous (fun p : ℂ × ℂ ↦ ‖genFockKernel m α p.1 p.2‖ ^ 2) :=
    (continuous_norm.comp hK).pow 2
  exact (continuous_const.mul (hnum.div hdiag_cont hdiag_ne)).mul hexp

/-- Integrability of `w ↦ berezinKernel m α z w` against planar Lebesgue `volume` for `m > 0`,
`α > 0`. -/
theorem integrable_berezinKernel_right {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (z : ℂ) :
    Integrable (fun w : ℂ ↦ berezinKernel m α z w) volume := by
  have hcont_right : Continuous (fun w : ℂ ↦ genFockKernel m α z w) := by
    have heq : (fun w : ℂ ↦ genFockKernel m α z w) =
        fun w : ℂ ↦ starRingEnd ℂ (genFockKernel m α w z) := by
      ext w; exact (genFockKernel_conj_symm m α w z).symm
    rw [heq]
    exact Complex.continuous_conj.comp (differentiable_genFockKernel_left hm z).continuous
  have hmem : Integrable (fun w : ℂ ↦ ‖genFockKernel m α z w‖ ^ 2) (weightedFockMeasure m α) :=
    (memLp_two_iff_integrable_sq_norm hcont_right.aestronglyMeasurable).mp
      (memLp_genFockKernel_right hm hα z)
  have hdiv : Integrable (fun w : ℂ ↦ ‖genFockKernel m α z w‖ ^ 2 / (genFockKernel m α z z).re)
      (weightedFockMeasure m α) :=
    hmem.div_const _
  rw [integrable_weightedFockMeasure_iff hm hα] at hdiv
  refine hdiv.congr (ae_of_all _ fun w ↦ ?_)
  dsimp only [berezinKernel, smul_eq_mul]
  ring

/-- Right-marginal normalization $\int_{\mathbb{C}} B_{m,\alpha}(z, w)\,dA(w) = 1$ for all
`z : ℂ` when `m > 0` and `α > 0`. -/
theorem integral_berezinKernel_right {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (z : ℂ) :
    (∫ w : ℂ, berezinKernel m α z w) = 1 := by
  have heq : (fun w : ℂ ↦ berezinKernel m α z w) =
      fun w : ℂ ↦ (kappaFock m α * Real.exp (-α * ‖w‖ ^ m)) •
        (‖genFockKernel m α z w‖ ^ 2 / (genFockKernel m α z z).re) := by
    ext w; dsimp only [berezinKernel, smul_eq_mul]; ring
  rw [heq, ← integral_weightedFockMeasure hm hα, integral_div,
    integral_norm_genFockKernel_sq hm hα z,
    div_self (genFockKernel_diag_pos hm hα z).1.ne']

/-- Classical Gaussian Berezin kernel formula
$B_{2,\alpha}(z, w) = \frac{\alpha}{\pi}\mathrm{e}^{-\alpha|z - w|^2}$ at `m = 2` for `α > 0`. -/
@[simp] theorem berezinKernel_two {α : ℝ} (hα : 0 < α) (z w : ℂ) :
    berezinKernel 2 α z w = (α / Real.pi) * Real.exp (-α * ‖z - w‖ ^ 2) := by
  have hdiag : (genFockKernel 2 α z z).re = Real.exp (α * ‖z‖ ^ 2) := by
    rw [genFockKernel_two hα z z, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [berezinKernel_def, kappaFock_two hα, genFockKernel_two hα z w, hdiag, Complex.norm_exp,
    ← Real.exp_nat_mul, Nat.cast_ofNat, div_eq_mul_inv (Real.exp _), ← Real.exp_neg,
    mul_assoc (α / Real.pi), ← Real.exp_add, ← Real.exp_add]
  congr 2
  simp only [Real.rpow_two, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

end Papers.arxiv_2610_33937
