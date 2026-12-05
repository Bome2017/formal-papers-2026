module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loris Arnold, "Stability of Individually
   Eventually Positive Semigroups on $L^p$-Spaces", arXiv:2608.15038,
   https://arxiv.org/abs/2608.15038. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Spectral
public import TauCeti.Analysis.Semigroups.Complexification
public import Papers.arxiv_2608_15038.OperatorRange
public import Papers.arxiv_2608_15038.DatkoAndResolvent
public import Papers.arxiv_2608_15038.LpVectorIntegral
public import Papers.arxiv_2608_15038.LpTimeAverage
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Prod

import PaperLib.Analysis.SectorialCalculus.Generation
import TauCeti.Analysis.Semigroups.Generator.Similarity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Stability of Individually Eventually Positive $C_0$-Semigroups on $L^p$-Spaces

This module formalizes the main spectral-growth equality of Loris Arnold, *Stability of
Individually Eventually Positive Semigroups on $L^p$-Spaces* (`arXiv:2608.15038`), together with
the real-complex $L^p$ bridge, the real-$L^p$ complexification corollary, and an explicit
infinite-dimensional non-positive individually eventually positive $C_0$-semigroup witness on
$L^p$, all proved under standard Lean axioms without any $\sigma$-finiteness hypothesis on the
underlying measure space.

## Main declarations

* `Papers.arxiv_2608_15038.ofRealLpCLM`, `Papers.arxiv_2608_15038.reLpCLM`,
  `Papers.arxiv_2608_15038.imLpCLM`, and `Papers.arxiv_2608_15038.lpComplexificationCLE`:
  continuous real-linear isometric embedding, real/imaginary coordinate projections, order bridge,
  and canonical $\mathbb{C}$-linear topological isomorphism
  $\mathrm{Complexification}(L^p(\Omega, \mu; \mathbb{R})) \simeq_{\mathbb{C}}
  L^p(\Omega, \mu; \mathbb{C})$.
* `Papers.arxiv_2608_15038.growthBound_lt_zero_of_complexSpectralBound_lt_zero_lp`: negative
  spectral abscissa implies uniform exponential stability ($s(A) < 0 \implies \omega_0(T) < 0$)
  for individually eventually positive complex-linear $C_0$-semigroups on $L^p(\Omega, \mu)$
  ($1 < p < \infty$).
* `Papers.arxiv_2608_15038.growthBound_eq_complexSpectralBound_lp`: for $1 < p < \infty$ and any
  individually eventually positive complex-linear $C_0$-semigroup $T$ on $L^p(\Omega, \mu)$,
  $\omega_0(T) = s(A)$.
* `Papers.arxiv_2608_15038.growthBound_eq_complexSpectralBound_real_lp`: real-$L^p$ corollary
  identifying the growth bound of an individually eventually positive $C_0$-semigroup $S$ on
  $L^p(\Omega, \mu; \mathbb{R})$ ($1 < p < \infty$) with the complex spectral bound of the
  complexified generator.
* `Papers.arxiv_2608_15038.WitnessSpace`, `Papers.arxiv_2608_15038.witnessMeasure`,
  `Papers.arxiv_2608_15038.witnessSemigroup`, and
  `Papers.arxiv_2608_15038.witnessSemigroup_summary`: explicit infinite-dimensional $L^p$
  semigroup witness ($1 < p < \infty$) that is complex linear and individually eventually positive,
  fails to be positive at small positive times, and satisfies $\omega_0(T) = s(A) = -1$.

## Source correspondence

* Section 1, Notation and terminology (lines 150--160): `ofRealLpCLM`, `reLpCLM`, `imLpCLM`,
  `lpComplexificationCLE`.
* Section 1, Theorem 1.1 and Section 3 (lines 283--415):
  `growthBound_lt_zero_of_complexSpectralBound_lt_zero_lp`,
  `growthBound_eq_complexSpectralBound_lp`, `growthBound_eq_complexSpectralBound_real_lp`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_15038

open TauCeti.Semigroups

/-! ### Part 1: Real-Complex $L^p$ Bridge and Complexification Equivalence -/

section RealComplexLpBridge

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Canonical continuous $\mathbb{R}$-linear isometric embedding of $L^p(\Omega, \mu; \mathbb{R})$
into $L^p(\Omega, \mu; \mathbb{C})$. -/
def ofRealLpCLM : Lp ℝ p μ →L[ℝ] Lp ℂ p μ := Complex.ofRealCLM.compLpL p μ

/-- Definitional unfolding of `ofRealLpCLM`. -/
theorem ofRealLpCLM_def :
    (ofRealLpCLM : Lp ℝ p μ →L[ℝ] Lp ℂ p μ) = Complex.ofRealCLM.compLpL p μ := by rfl

/-- Continuous $\mathbb{R}$-linear real-part projection $L^p(\Omega, \mu; \mathbb{C}) \to
L^p(\Omega, \mu; \mathbb{R})$. -/
def reLpCLM : Lp ℂ p μ →L[ℝ] Lp ℝ p μ := Complex.reCLM.compLpL p μ

/-- Definitional unfolding of `reLpCLM`. -/
theorem reLpCLM_def :
    (reLpCLM : Lp ℂ p μ →L[ℝ] Lp ℝ p μ) = Complex.reCLM.compLpL p μ := by rfl

/-- Continuous $\mathbb{R}$-linear imaginary-part projection $L^p(\Omega, \mu; \mathbb{C}) \to
L^p(\Omega, \mu; \mathbb{R})$. -/
def imLpCLM : Lp ℂ p μ →L[ℝ] Lp ℝ p μ := Complex.imCLM.compLpL p μ

/-- Definitional unfolding of `imLpCLM`. -/
theorem imLpCLM_def :
    (imLpCLM : Lp ℂ p μ →L[ℝ] Lp ℝ p μ) = Complex.imCLM.compLpL p μ := by rfl

/-- Almost-everywhere pointwise formula for `ofRealLpCLM`. -/
theorem coeFn_ofRealLpCLM (f : Lp ℝ p μ) : ⇑(ofRealLpCLM f) =ᵐ[μ] fun ω ↦ (f ω : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL f

/-- Almost-everywhere pointwise formula for `reLpCLM`. -/
theorem coeFn_reLpCLM (g : Lp ℂ p μ) : ⇑(reLpCLM g) =ᵐ[μ] fun ω ↦ (g ω).re :=
  Complex.reCLM.coeFn_compLpL g

/-- Almost-everywhere pointwise formula for `imLpCLM`. -/
theorem coeFn_imLpCLM (g : Lp ℂ p μ) : ⇑(imLpCLM g) =ᵐ[μ] fun ω ↦ (g ω).im :=
  Complex.imCLM.coeFn_compLpL g

/-- Taking the real part of an embedded real $L^p$ function recovers the function. -/
@[simp, grind =]
theorem reLpCLM_ofRealLpCLM (f : Lp ℝ p μ) : reLpCLM (ofRealLpCLM f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_reLpCLM (ofRealLpCLM f), coeFn_ofRealLpCLM f] with ω hre hof
  rw [hre, hof, Complex.ofReal_re]

/-- The canonical embedding `ofRealLpCLM` is injective. -/
theorem injective_ofRealLpCLM : Function.Injective (ofRealLpCLM (Ω := Ω) (μ := μ) (p := p)) :=
  Function.LeftInverse.injective reLpCLM_ofRealLpCLM

/-- An embedded real $L^p$ function has zero imaginary part. -/
@[simp, grind =]
theorem imLpCLM_ofRealLpCLM (f : Lp ℝ p μ) : imLpCLM (ofRealLpCLM f) = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_imLpCLM (ofRealLpCLM f), coeFn_ofRealLpCLM f,
    Lp.coeFn_zero ℝ p μ] with ω him hof hz
  rw [him, hof, Complex.ofReal_im, hz, Pi.zero_apply]

/-- Multiplying an embedded real $L^p$ function by $i$ gives zero real part. -/
@[simp, grind =]
theorem reLpCLM_I_smul_ofRealLpCLM (f : Lp ℝ p μ) :
    reLpCLM (Complex.I • ofRealLpCLM f) = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_reLpCLM (Complex.I • ofRealLpCLM f),
    Lp.coeFn_smul Complex.I (ofRealLpCLM f), coeFn_ofRealLpCLM f,
    Lp.coeFn_zero ℝ p μ] with ω hre hsmul hof hz
  rw [hre, hsmul, Pi.smul_apply, hof, smul_eq_mul, hz, Pi.zero_apply]; simp

/-- Multiplying an embedded real $L^p$ function by $i$ has imaginary part equal to the function. -/
@[simp, grind =]
theorem imLpCLM_I_smul_ofRealLpCLM (f : Lp ℝ p μ) :
    imLpCLM (Complex.I • ofRealLpCLM f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_imLpCLM (Complex.I • ofRealLpCLM f),
    Lp.coeFn_smul Complex.I (ofRealLpCLM f), coeFn_ofRealLpCLM f] with ω him hsmul hof
  rw [him, hsmul, Pi.smul_apply, hof, smul_eq_mul]; simp

/-- `ofRealLpCLM` preserves the $L^p$-norm isometrically. -/
@[simp, grind =]
theorem norm_ofRealLpCLM (f : Lp ℝ p μ) : ‖ofRealLpCLM f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]; congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (ofRealLpCLM f))
    (Lp.aestronglyMeasurable f) ?_
  filter_upwards [coeFn_ofRealLpCLM f] with ω hω; rw [hω, Complex.norm_real]

/-- Every element of $L^p(\Omega, \mu; \mathbb{C})$ decomposes into its real and imaginary parts
via `ofRealLpCLM`. -/
@[simp]
theorem ofRealLpCLM_reLpCLM_add_I_smul_imLpCLM (g : Lp ℂ p μ) :
    ofRealLpCLM (reLpCLM g) + Complex.I • ofRealLpCLM (imLpCLM g) = g := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (ofRealLpCLM (reLpCLM g)) (Complex.I • ofRealLpCLM (imLpCLM g)),
    coeFn_ofRealLpCLM (reLpCLM g), coeFn_reLpCLM g,
    Lp.coeFn_smul Complex.I (ofRealLpCLM (imLpCLM g)),
    coeFn_ofRealLpCLM (imLpCLM g), coeFn_imLpCLM g] with ω hadd hof_re hre hsmul hof_im him
  rw [hadd, Pi.add_apply, hof_re, hre, hsmul, Pi.smul_apply, hof_im, him, smul_eq_mul,
    mul_comm Complex.I, Complex.re_add_im]

section OrderBridge

open scoped ComplexOrder

/-- `ofRealLpCLM` reflects and preserves nonnegativity with respect to `ComplexOrder`. -/
@[simp, grind =]
theorem ofRealLpCLM_nonneg_iff (f : Lp ℝ p μ) : 0 ≤ ofRealLpCLM f ↔ 0 ≤ f := by
  rw [← Lp.coeFn_nonneg, ← Lp.coeFn_nonneg]
  exact ⟨fun hf ↦ hf.mp ((coeFn_ofRealLpCLM f).mono fun _ hof hω ↦ by
      rwa [Pi.zero_apply, hof, Complex.zero_le_real] at hω),
    fun hf ↦ hf.mp ((coeFn_ofRealLpCLM f).mono fun _ hof hω ↦ by
      rwa [Pi.zero_apply, hof, Complex.zero_le_real])⟩

/-- Nonnegativity in $L^p(\Omega, \mu; \mathbb{R})$ is equivalent to nonnegativity of its image in
$L^p(\Omega, \mu; \mathbb{C})$. -/
theorem nonneg_iff_ofRealLpCLM_nonneg (f : Lp ℝ p μ) : 0 ≤ f ↔ 0 ≤ ofRealLpCLM f :=
  (ofRealLpCLM_nonneg_iff f).symm

/-- Under `ComplexOrder`, an element $g \in L^p(\Omega, \mu; \mathbb{C})$ is nonnegative if and
only if its real part is nonnegative and its imaginary part vanishes. -/
theorem nonneg_iff_reLpCLM_nonneg_and_imLpCLM_eq_zero (g : Lp ℂ p μ) :
    0 ≤ g ↔ 0 ≤ reLpCLM g ∧ imLpCLM g = 0 := by
  rw [← Lp.coeFn_nonneg, ← Lp.coeFn_nonneg]
  refine ⟨fun hg ↦ ⟨?_, Lp.ext ?_⟩, fun ⟨hre_nn, him_zero⟩ ↦ ?_⟩
  · filter_upwards [hg, coeFn_reLpCLM g] with ω hω hre
    rw [Pi.zero_apply, hre]; exact (Complex.nonneg_iff.mp hω).1
  · filter_upwards [hg, coeFn_imLpCLM g, Lp.coeFn_zero ℝ p μ] with ω hω him hz
    rw [him, hz, Pi.zero_apply]; exact (Complex.nonneg_iff.mp hω).2.symm
  · have him_ae : ⇑(imLpCLM g) =ᵐ[μ] 0 := him_zero ▸ Lp.coeFn_zero ℝ p μ
    filter_upwards [hre_nn, coeFn_reLpCLM g, coeFn_imLpCLM g, him_ae] with ω hre_ω hre him him0
    rw [Pi.zero_apply] at hre_ω him0 ⊢; rw [hre] at hre_ω; rw [him] at him0
    exact Complex.nonneg_iff.mpr ⟨hre_ω, him0.symm⟩

/-- Every nonnegative element $g \ge 0$ in $L^p(\Omega, \mu; \mathbb{C})$ is the image of its own
real part under `ofRealLpCLM`. -/
theorem ofRealLpCLM_reLpCLM_of_nonneg {g : Lp ℂ p μ} (hg : 0 ≤ g) :
    ofRealLpCLM (reLpCLM g) = g := by
  have him : imLpCLM g = 0 := ((nonneg_iff_reLpCLM_nonneg_and_imLpCLM_eq_zero g).mp hg).2
  simpa [him] using ofRealLpCLM_reLpCLM_add_I_smul_imLpCLM g

/-- Under `ComplexOrder`, $g \in L^p(\Omega, \mu; \mathbb{C})$ is nonnegative if and only if it is
the image of a nonnegative function $f \in L^p(\Omega, \mu; \mathbb{R})$ under `ofRealLpCLM`. -/
theorem nonneg_iff_exists_ofRealLpCLM (g : Lp ℂ p μ) :
    0 ≤ g ↔ ∃ f : Lp ℝ p μ, 0 ≤ f ∧ ofRealLpCLM f = g :=
  ⟨fun hg ↦ ⟨reLpCLM g, ((nonneg_iff_reLpCLM_nonneg_and_imLpCLM_eq_zero g).mp hg).1,
    ofRealLpCLM_reLpCLM_of_nonneg hg⟩,
   fun ⟨f, hf, hfg⟩ ↦ hfg ▸ (ofRealLpCLM_nonneg_iff f).mpr hf⟩

/-- `reLpCLM` is monotone with respect to `ComplexOrder` on $L^p(\Omega, \mu; \mathbb{C})$. -/
theorem reLpCLM_mono {g₁ g₂ : Lp ℂ p μ} (h : g₁ ≤ g₂) : reLpCLM g₁ ≤ reLpCLM g₂ := by
  rw [← sub_nonneg] at h ⊢; rw [← map_sub]
  exact ((nonneg_iff_reLpCLM_nonneg_and_imLpCLM_eq_zero (g₂ - g₁)).mp h).1

end OrderBridge

/-- Canonical continuous $\mathbb{C}$-linear equivalence between the Taylor complexification of
$L^p(\Omega, \mu; \mathbb{R})$ and $L^p(\Omega, \mu; \mathbb{C})$. -/
def lpComplexificationCLE : TauCeti.Complexification (Lp ℝ p μ) ≃L[ℂ] Lp ℂ p μ where
  toFun z := ofRealLpCLM z.re + Complex.I • ofRealLpCLM z.im
  invFun g := ⟨reLpCLM g, imLpCLM g⟩
  map_add' z w := by
    simp only [TauCeti.Complexification.add_re, TauCeti.Complexification.add_im, map_add, smul_add]
    abel
  map_smul' c z := by
    simp only [TauCeti.Complexification.smul_re, TauCeti.Complexification.smul_im,
      map_sub, map_add, map_smul, RingHom.id_apply]
    have hc : ∀ x : Lp ℂ p μ, c • x = c.re • x + c.im • (Complex.I • x) := fun x ↦ by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
        smul_smul, ← add_smul]
      simp only [Complex.coe_algebraMap, Complex.re_add_im]
    rw [hc (ofRealLpCLM z.re + Complex.I • ofRealLpCLM z.im)]
    simp only [smul_add, smul_comm (_ : ℝ) Complex.I, smul_smul Complex.I Complex.I,
      Complex.I_mul_I, neg_one_smul, smul_neg]
    abel
  left_inv z := by ext <;> simp
  right_inv g := ofRealLpCLM_reLpCLM_add_I_smul_imLpCLM g
  continuous_toFun := by
    have hre : Continuous fun z : TauCeti.Complexification (Lp ℝ p μ) ↦ z.re :=
      (TauCeti.Complexification.reCLM (Lp ℝ p μ)).continuous.congr
        fun z ↦ TauCeti.Complexification.reCLM_apply z
    have him : Continuous fun z : TauCeti.Complexification (Lp ℝ p μ) ↦ z.im :=
      (TauCeti.Complexification.imCLM (Lp ℝ p μ)).continuous.congr
        fun z ↦ TauCeti.Complexification.imCLM_apply z
    exact (ofRealLpCLM.continuous.comp hre).add
      ((ofRealLpCLM.continuous.comp him).const_smul Complex.I)
  continuous_invFun :=
    (((TauCeti.Complexification.equivProd (Lp ℝ p μ)).symm.continuous.comp
      (reLpCLM.continuous.prodMk imLpCLM.continuous)).congr
      fun _ ↦ TauCeti.Complexification.equivProd_symm_apply _)

/-- Pointwise formula for `lpComplexificationCLE`. -/
@[simp]
theorem lpComplexificationCLE_apply (z : TauCeti.Complexification (Lp ℝ p μ)) :
    lpComplexificationCLE z = ofRealLpCLM z.re + Complex.I • ofRealLpCLM z.im := by
  simp [lpComplexificationCLE]

/-- Pointwise formula for `lpComplexificationCLE.symm`. -/
@[simp]
theorem lpComplexificationCLE_symm_apply (g : Lp ℂ p μ) :
    lpComplexificationCLE.symm g = ⟨reLpCLM g, imLpCLM g⟩ := by
  apply lpComplexificationCLE.injective
  rw [lpComplexificationCLE.apply_symm_apply, lpComplexificationCLE_apply,
    ofRealLpCLM_reLpCLM_add_I_smul_imLpCLM]

/-- `lpComplexificationCLE` intertwines `TauCeti.Complexification.ofReal` with `ofRealLpCLM`. -/
theorem lpComplexificationCLE_ofReal (f : Lp ℝ p μ) :
    lpComplexificationCLE (TauCeti.Complexification.ofReal f) = ofRealLpCLM f := by
  simp [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im]

/-- `lpComplexificationCLE.symm` sends `ofRealLpCLM f` to `TauCeti.Complexification.ofReal f`. -/
theorem lpComplexificationCLE_symm_ofRealLpCLM (f : Lp ℝ p μ) :
    lpComplexificationCLE.symm (ofRealLpCLM f) = TauCeti.Complexification.ofReal f := by
  ext <;> simp

end RealComplexLpBridge

/-! ### Part 2: Core Implication $s(A) < 0 \implies \omega_0(T) < 0$ on $L^p$ -/

section NegativeAbscissaImpliesStability

open scoped ComplexOrder

private lemma integrableOn_lp_smul_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℝ≥0∞} [Fact (1 ≤ q)] {a b : ℝ}
    (u : ℝ → E) (hu : ContinuousOn u (Set.Icc a b)) (h : Lp ℝ q (volume.restrict (Set.Ioc a b))) :
    IntegrableOn (fun t ↦ h t • u t) (Set.Ioc a b) volume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  have hmeas : AEStronglyMeasurable u (volume.restrict (Set.Ioc a b)) :=
    (hu.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), ‖u t‖ ≤ C := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun t ht ↦ hC t (Set.Ioc_subset_Icc_self ht)
  exact (memLp_one_iff_integrable.mp ((Lp.memLp h).mono_exponent Fact.out)).smul_bdd C hmeas hbound

private lemma integrableOn_time_average_outer
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : StronglyContinuousSemigroup E) (f : E)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {a τ R : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ)
    (h : Lp ℝ q (volume.restrict (Set.Ioc (a + τ + 1) R))) :
    IntegrableOn
      (fun u : ℝ ↦ S.realOperator u
        (∫ r in Set.Ioc a (a + 1), lpShiftSlice (a := a) u h r • S.realOperator r f))
      (Set.Ioc τ (R - a)) volume := by
  set hExt := lpZeroExtend measurableSet_Ioc h
  have hΦ_meas : StronglyMeasurable
      (Function.uncurry fun u r : ℝ ↦ hExt (u + r) • S.realOperator (u + r) f) :=
    ((Lp.stronglyMeasurable hExt).comp_measurable (measurable_fst.add measurable_snd)).smul
      ((S.continuous_realOperator_apply f).stronglyMeasurable.comp_measurable
        (measurable_fst.add measurable_snd))
  have heq_on : ∀ u ∈ Set.Ioc τ (R - a),
      S.realOperator u
        (∫ r in Set.Ioc a (a + 1), lpShiftSlice (a := a) u h r • S.realOperator r f) =
      ∫ r in Set.Ioc a (a + 1), hExt (u + r) • S.realOperator (u + r) f := by
    intro u hu
    have hint_sl : Integrable (fun r ↦ lpShiftSlice (a := a) u h r • S.realOperator r f)
        (volume.restrict (Set.Ioc a (a + 1))) :=
      integrableOn_lp_smul_continuousOn (fun r ↦ S.realOperator r f)
        (S.continuous_realOperator_apply f).continuousOn (lpShiftSlice (a := a) u h)
    have hslice_ae : (fun r ↦ lpShiftSlice (a := a) u h r • S.realOperator r f) =ᵐ[
        volume.restrict (Set.Ioc a (a + 1))] fun r ↦ hExt (u + r) • S.realOperator r f :=
      (coeFn_lpShiftSlice (a := a) u h).mono fun r hr ↦ by dsimp only at hr ⊢; rw [hr]
    rw [integral_congr_ae hslice_ae,
      ← (S.realOperator u).integral_comp_comm (hint_sl.congr hslice_ae)]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [map_smul, ← S.realOperator_add_apply u r (hτ.trans hu.1.le) (ha.trans hr.1.le) f]
  have h_aemeas : AEStronglyMeasurable
      (fun u : ℝ ↦ S.realOperator u
        (∫ r in Set.Ioc a (a + 1), lpShiftSlice (a := a) u h r • S.realOperator r f))
      (volume.restrict (Set.Ioc τ (R - a))) := by
    refine (hΦ_meas.integral_prod_right
      (ν := volume.restrict (Set.Ioc a (a + 1)))).aestronglyMeasurable.congr ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun u hu ↦ (heq_on u hu).symm
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  obtain ⟨Bf, hBf⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (S.continuous_realOperator_apply f).continuousOn (s := Set.Icc a (a + 1))
  have hBf_nn : 0 ≤ Bf := (norm_nonneg _).trans (hBf a ⟨le_rfl, by linarith⟩)
  have hint_hExt : Integrable hExt volume :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr
      (memLp_one_iff_integrable.mp ((Lp.memLp h).mono_exponent Fact.out))).congr
      (coeFn_lpZeroExtend measurableSet_Ioc h).symm
  set Bu : ℝ := M * Real.exp (max ω 0 * max (R - a) 0)
  set L : ℝ := ∫ s : ℝ, |hExt s|
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioc τ (R - a))) :=
    Real.isFiniteMeasure_restrict_Ioc τ (R - a)
  refine Integrable.of_bound h_aemeas (Bu * (Bf * L)) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]; refine Eventually.of_forall fun u hu ↦ ?_
  have hnorm_op : ‖S.realOperator u‖ ≤ Bu :=
    hb.norm_le_mul_exp_max_zero_mul_of_le (hτ.trans hu.1.le) (hu.2.trans (le_max_left _ _))
  have hint_shift : Integrable (fun r : ℝ ↦ |hExt (u + r)|) volume := by
    simpa only [Real.norm_eq_abs] using hint_hExt.norm.comp_add_left u
  have h_l1_le : ∫ r in Set.Ioc a (a + 1), |lpShiftSlice (a := a) u h r| ≤ L := by
    have heq : (∫ r in Set.Ioc a (a + 1), |lpShiftSlice (a := a) u h r|) =
        ∫ r in Set.Ioc a (a + 1), |hExt (u + r)| :=
      integral_congr_ae ((coeFn_lpShiftSlice (a := a) u h).mono fun r hr ↦ by
        dsimp only at hr ⊢; rw [hr])
    rw [heq]
    exact (setIntegral_le_integral hint_shift (Eventually.of_forall fun _ ↦ abs_nonneg _)).trans_eq
      (integral_add_left_eq_self (fun s : ℝ ↦ |hExt s|) u)
  have hnorm_in :
      ‖∫ r in Set.Ioc a (a + 1), lpShiftSlice (a := a) u h r • S.realOperator r f‖ ≤ Bf * L := by
    have hint_abs : Integrable (fun r ↦ Bf * |lpShiftSlice (a := a) u h r|)
        (volume.restrict (Set.Ioc a (a + 1))) := by
      have hint_h1 : Integrable (lpShiftSlice (a := a) u h)
          (volume.restrict (Set.Ioc a (a + 1))) :=
        memLp_one_iff_integrable.mp ((Lp.memLp _).mono_exponent Fact.out)
      simpa only [Real.norm_eq_abs] using hint_h1.norm.const_mul Bf
    calc
      ‖∫ r in Set.Ioc a (a + 1), lpShiftSlice (a := a) u h r • S.realOperator r f‖
        ≤ ∫ r in Set.Ioc a (a + 1), Bf * |lpShiftSlice (a := a) u h r| := by
          refine norm_integral_le_of_norm_le hint_abs ?_
          rw [ae_restrict_iff' measurableSet_Ioc]; refine Eventually.of_forall fun r hr ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hBf r (Set.Ioc_subset_Icc_self hr)) (abs_nonneg _)
      _ = Bf * ∫ r in Set.Ioc a (a + 1), |lpShiftSlice (a := a) u h r| := integral_const_mul _ _
      _ ≤ Bf * L := mul_le_mul_of_nonneg_left h_l1_le hBf_nn
  exact ((S.realOperator u).le_opNorm _).trans
    (mul_le_mul hnorm_op hnorm_in (norm_nonneg _) (by positivity [hb.one_le]))

private lemma integrableOn_norm_realOperator_rpow_of_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    (T : StronglyContinuousSemigroup (Lp ℂ p μ)) (hT : T.IsComplexLinear)
    (hpos : IsIndividuallyEventuallyPositive T)
    (hspec : TauCeti.Semigroups.complexSpectralBound (T.complexGenerator hT) < 0)
    {f : Lp ℂ p μ} (hf : 0 ≤ f) :
    IntegrableOn (fun t : ℝ ↦ ‖T.realOperator t f‖ ^ p.toReal) (Set.Ioi 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  obtain ⟨a, ha, ha_pos⟩ := (isIndividuallyEventuallyPositive_iff_realOperator T).mp hpos f hf
  let γ : ℝ → Lp ℝ p μ := fun u ↦ reLpCLM (T.realOperator u f)
  have hγ_cont : Continuous γ := reLpCLM.continuous.comp (T.continuous_realOperator_apply f)
  have hγ_nn : ∀ u : ℝ, a ≤ u → 0 ≤ γ u := fun u hu ↦
    ((nonneg_iff_reLpCLM_nonneg_and_imLpCLM_eq_zero _).mp (ha_pos u hu)).1
  have hγ_coe : ∀ u : ℝ, a ≤ u → ofRealLpCLM (γ u) = T.realOperator u f := fun u hu ↦
    ofRealLpCLM_reLpCLM_of_nonneg (ha_pos u hu)
  have hab1 : a ≤ a + 1 := by linarith
  let J := lpOrbitIntegralCLM p hp1 hptop hab1 γ hγ_cont.continuousOn
  let F := lpTimePowerMean p hp1 hptop hab1 γ hγ_cont.continuousOn
  have hF_nn : 0 ≤ F := lpTimePowerMean_nonneg p hp1 hptop hab1 γ hγ_cont.continuousOn
  have hJ_ideal : ∀ y, MemPrincipalIdeal F (J y) := fun y ↦ by
    rw [memPrincipalIdeal_iff]
    exact ⟨‖y‖, norm_nonneg y, abs_lpOrbitIntegralCLM_le p hp1 hptop hab1 γ hγ_cont.continuousOn y⟩
  have hT_emb : ∀ g : Lp ℝ p μ, 0 ≤ g → ∃ t₀ : ℝ≥0, ∀ t : ℝ≥0, t₀ ≤ t →
      ∃ gt : Lp ℝ p μ, 0 ≤ gt ∧ T t (ofRealLpCLM g) = ofRealLpCLM gt := fun g hg ↦ by
    obtain ⟨t₀, ht₀⟩ := (isIndividuallyEventuallyPositive_iff T).mp hpos (ofRealLpCLM g)
      ((ofRealLpCLM_nonneg_iff g).mpr hg)
    refine ⟨t₀, fun t ht ↦ ?_⟩
    obtain ⟨gt, hgt_nn, hgt_eq⟩ :=
      (nonneg_iff_exists_ofRealLpCLM (T t (ofRealLpCLM g))).mp (ht₀ t ht)
    exact ⟨gt, hgt_nn, hgt_eq.symm⟩
  obtain ⟨t₀, _, C, hC_nn, hdom⟩ :=
    corDom_embedded ofRealLpCLM injective_ofRealLpCLM T hT_emb F hF_nn J hJ_ideal
  let τ : ℝ := max a t₀
  have hτ_nn : 0 ≤ τ := ha.trans (le_max_left a t₀)
  have ht₀_le_τ : t₀ ≤ τ := le_max_right a t₀
  have hTF_nn : ∀ u : ℝ, τ ≤ u → 0 ≤ T.realOperator u (ofRealLpCLM F) := fun u hu ↦ by
    obtain ⟨gt, hgt_nn, hgt_eq, -⟩ := hdom u (ht₀_le_τ.trans hu)
    exact hgt_eq.symm ▸ (ofRealLpCLM_nonneg_iff gt).mpr hgt_nn
  obtain ⟨H₀, -, -, -, hH₀_tail⟩ :=
    tendsto_tail_integral_Lp_of_eventually_nonneg T hT hspec hτ_nn hTF_nn
  let H_ℝ : Lp ℝ p μ := C • reLpCLM H₀
  have hb_nn : 0 ≤ a + τ + 1 := by linarith
  have h_vogt (R : ℝ) (hR : a + τ + 1 ≤ R) :
      ∫ t in Set.Ioc (a + τ + 1) R, ‖γ t‖ ^ p.toReal ≤ ‖H_ℝ‖ ^ p.toReal := by
    refine integral_norm_rpow_le_of_forall_lpOrbitIntegral_le p hp1 hptop hR γ
      hγ_cont.continuousOn (fun t ht ↦ hγ_nn t (by linarith [ht.1])) fun h _ hh_norm ↦ ?_
    have hint_C := integrableOn_lp_smul_continuousOn (fun t ↦ T.realOperator t f)
      (T.continuous_realOperator_apply f).continuousOn h
    have h_lhs : lpOrbitIntegralCLM p hp1 hptop hR γ hγ_cont.continuousOn h =
        reLpCLM (∫ t in Set.Ioc (a + τ + 1) R, h t • T.realOperator t f) := by
      rw [lpOrbitIntegralCLM_apply, ← reLpCLM.integral_comp_comm hint_C]
      exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ (map_smul reLpCLM _ _).symm
    have hint_outer := integrableOn_time_average_outer T f ha hτ_nn h
    have h_eq_outer : lpOrbitIntegralCLM p hp1 hptop hR γ hγ_cont.continuousOn h =
        ∫ u in Set.Ioc τ (R - a), reLpCLM (T.realOperator u
          (∫ r in Set.Ioc a (a + 1), lpShiftSlice (a := a) u h r • T.realOperator r f)) :=
      (h_lhs.trans (congrArg reLpCLM (orbit_weighted_integral_eq_time_average T f ha hτ_nn hR h)))
        |>.trans (reLpCLM.integral_comp_comm hint_outer).symm
    rw [h_eq_outer]
    have hint_TF : IntegrableOn (fun u : ℝ ↦ C • reLpCLM (T.realOperator u (ofRealLpCLM F)))
        (Set.Ioc τ (R - a)) volume :=
      ((reLpCLM.continuous.comp (T.continuous_realOperator_apply (ofRealLpCLM F))).const_smul
        C).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have h_pt_le : ∀ u ∈ Set.Ioc τ (R - a),
        reLpCLM (T.realOperator u
          (∫ r in Set.Ioc a (a + 1), lpShiftSlice (a := a) u h r • T.realOperator r f)) ≤
        C • reLpCLM (T.realOperator u (ofRealLpCLM F)) := fun u hu ↦ by
      have hint_γ := integrableOn_lp_smul_continuousOn γ hγ_cont.continuousOn
        (lpShiftSlice (a := a) u h)
      have h_inner : (∫ r in Set.Ioc a (a + 1), lpShiftSlice (a := a) u h r • T.realOperator r f) =
          ofRealLpCLM (J (lpShiftSlice (a := a) u h)) := by
        rw [lpOrbitIntegralCLM_apply, ← ofRealLpCLM.integral_comp_comm hint_γ]
        exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by rw [map_smul, hγ_coe r hr.1.le]
      rw [h_inner]
      obtain ⟨gt, hgt_nn, hgt_eq, hwy⟩ := hdom u (ht₀_le_τ.trans hu.1.le)
      obtain ⟨wy, hwy_eq, hwy_abs⟩ := hwy (lpShiftSlice (a := a) u h)
      rw [(congrArg reLpCLM hwy_eq).trans (reLpCLM_ofRealLpCLM wy),
        (congrArg reLpCLM hgt_eq).trans (reLpCLM_ofRealLpCLM gt)]
      have hslice_le : ‖lpShiftSlice (a := a) u h‖ ≤ 1 := (norm_lpShiftSlice_le u h).trans hh_norm
      have hc_le : C * ‖lpShiftSlice (a := a) u h‖ ≤ C := by
        nlinarith [norm_nonneg (lpShiftSlice (a := a) u h)]
      exact (le_abs_self wy).trans (hwy_abs.trans (smul_le_smul_of_nonneg_right hc_le hgt_nn))
    have h_int_le : (∫ u in Set.Ioc τ (R - a), reLpCLM (T.realOperator u
        (∫ r in Set.Ioc a (a + 1), lpShiftSlice (a := a) u h r • T.realOperator r f))) ≤
        ∫ u in Set.Ioc τ (R - a), C • reLpCLM (T.realOperator u (ofRealLpCLM F)) := by
      rw [← sub_nonneg, ← integral_sub hint_TF (reLpCLM.integrable_comp hint_outer)]
      refine integral_nonneg_of_ae ?_
      change ∀ᵐ u ∂volume.restrict (Set.Ioc τ (R - a)), 0 ≤ _
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun u hu ↦ sub_nonneg.mpr (h_pt_le u hu)
    have hτ_Ra : τ ≤ R - a := by linarith
    have hint_TF_C : IntegrableOn (fun u : ℝ ↦ T.realOperator u (ofRealLpCLM F))
        (Set.Ioc τ (R - a)) volume :=
      (T.continuous_realOperator_apply (ofRealLpCLM F)).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    calc
      (∫ u in Set.Ioc τ (R - a), reLpCLM (T.realOperator u
          (∫ r in Set.Ioc a (a + 1), lpShiftSlice (a := a) u h r • T.realOperator r f)))
        ≤ ∫ u in Set.Ioc τ (R - a), C • reLpCLM (T.realOperator u (ofRealLpCLM F)) := h_int_le
      _ = C • ∫ u in Set.Ioc τ (R - a), reLpCLM (T.realOperator u (ofRealLpCLM F)) :=
          integral_smul C _
      _ = C • reLpCLM (∫ u in Set.Ioc τ (R - a), T.realOperator u (ofRealLpCLM F)) := by
          rw [reLpCLM.integral_comp_comm hint_TF_C]
      _ = C • reLpCLM (∫ u in τ..(R - a), T.realOperator u (ofRealLpCLM F)) := by
          rw [intervalIntegral.integral_of_le hτ_Ra]
      _ ≤ C • reLpCLM H₀ :=
          smul_le_smul_of_nonneg_left (reLpCLM_mono (hH₀_tail (R - a) hτ_Ra).2) hC_nn
  have hcont_norm : Continuous (fun t : ℝ ↦ ‖T.realOperator t f‖ ^ p.toReal) :=
    (T.continuous_realOperator_apply f).norm.rpow_const fun _ ↦ Or.inr hp_pos.le
  have hint_tail : IntegrableOn (fun t : ℝ ↦ ‖T.realOperator t f‖ ^ p.toReal)
      (Set.Ioi (a + τ + 1)) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (‖H_ℝ‖ ^ p.toReal) (a + τ + 1)
      (fun R ↦ hcont_norm.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      tendsto_id ?_
    filter_upwards [eventually_ge_atTop (a + τ + 1)] with R hR
    dsimp only [id]; rw [intervalIntegral.integral_of_le hR]
    rw [setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← hγ_coe t (by linarith [ht.1]), norm_ofRealLpCLM]]
    exact h_vogt R hR
  rw [← Set.Ioc_union_Ioi_eq_Ioi hb_nn]
  exact (hcont_norm.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).union hint_tail

private lemma sup_zero_sub_neg_sup_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} (x : Lp ℝ p μ) :
    (x ⊔ 0) - (-x ⊔ 0) = x := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (x ⊔ 0) (-x ⊔ 0), Lp.coeFn_sup x 0,
    Lp.coeFn_sup (-x) 0, Lp.coeFn_neg x, Lp.coeFn_zero ℝ p μ] with ω hsub hsup1 hsup2 hneg hz
  rw [hsub, Pi.sub_apply, hsup1, hsup2, Pi.sup_apply, Pi.sup_apply, hneg, Pi.neg_apply, hz,
    Pi.zero_apply]
  rcases le_or_gt 0 (x ω) with hx | hx
  · simp [sup_eq_left.mpr hx, sup_eq_right.mpr (by linarith : -x ω ≤ 0)]
  · simp [sup_eq_right.mpr hx.le, sup_eq_left.mpr (by linarith : 0 ≤ -x ω)]

private lemma memLp_realOperator_iff_integrableOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : StronglyContinuousSemigroup E) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤) (g : E) :
    MemLp (fun t : ℝ ↦ S.realOperator t g) p (volume.restrict (Set.Ioi (0 : ℝ))) ↔
      IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t g‖ ^ p.toReal) (Set.Ioi 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rw [← memLp_norm_rpow_iff (p := p) (S.continuous_realOperator_apply g).aestronglyMeasurable
      hp0 hptop, ENNReal.div_self hp0 hptop, memLp_one_iff_integrable]
  rfl

/-- If an individually eventually positive complex-linear $C_0$-semigroup $T$ on
$L^p(\Omega, \mu)$ ($1 < p < \infty$) has negative complex spectral bound $s(A) < 0$, then its
uniform growth bound is negative ($\omega_0(T) < 0$). -/
theorem growthBound_lt_zero_of_complexSpectralBound_lt_zero_lp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    (T : StronglyContinuousSemigroup (Lp ℂ p μ)) (hT : T.IsComplexLinear)
    (hpos : IsIndividuallyEventuallyPositive T)
    (hspec : TauCeti.Semigroups.complexSpectralBound (T.complexGenerator hT) < 0) :
    T.growthBound < 0 := by
  have hp_real : 1 ≤ p.toReal :=
    (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp (by
      rw [ENNReal.ofReal_one, ENNReal.ofReal_toReal hptop]; exact Fact.out)
  refine datko_growthBound_lt_zero T hp_real fun f ↦ ?_
  rw [← memLp_realOperator_iff_integrableOn T hptop f]
  have hmem_of_nn : ∀ {g : Lp ℂ p μ}, 0 ≤ g →
      MemLp (fun t : ℝ ↦ T.realOperator t g) p (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun {g} hg ↦ (memLp_realOperator_iff_integrableOn T hptop g).mpr
      (integrableOn_norm_realOperator_rpow_of_nonneg hp1 hptop T hT hpos hspec hg)
  let r_pos : Lp ℂ p μ := ofRealLpCLM (reLpCLM f ⊔ 0)
  let r_neg : Lp ℂ p μ := ofRealLpCLM (-reLpCLM f ⊔ 0)
  let i_pos : Lp ℂ p μ := ofRealLpCLM (imLpCLM f ⊔ 0)
  let i_neg : Lp ℂ p μ := ofRealLpCLM (-imLpCLM f ⊔ 0)
  have hrp := hmem_of_nn (g := r_pos) ((ofRealLpCLM_nonneg_iff _).mpr le_sup_right)
  have hrn := hmem_of_nn (g := r_neg) ((ofRealLpCLM_nonneg_iff _).mpr le_sup_right)
  have hip := hmem_of_nn (g := i_pos) ((ofRealLpCLM_nonneg_iff _).mpr le_sup_right)
  have hin := hmem_of_nn (g := i_neg) ((ofRealLpCLM_nonneg_iff _).mpr le_sup_right)
  have hf_decomp : f = (r_pos - r_neg) + Complex.I • (i_pos - i_neg) := by
    dsimp [r_pos, r_neg, i_pos, i_neg]
    rw [← map_sub, ← map_sub, sup_zero_sub_neg_sup_zero, sup_zero_sub_neg_sup_zero,
      ofRealLpCLM_reLpCLM_add_I_smul_imLpCLM]
  refine ((hrp.sub hrn).add ((hip.sub hin).const_smul Complex.I)).ae_eq
    (Eventually.of_forall fun t ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  have hismul : T.realOperator t (Complex.I • (i_pos - i_neg)) =
      Complex.I • (T.realOperator t i_pos - T.realOperator t i_neg) :=
    (hT.realOperator_map_smul t Complex.I (i_pos - i_neg)).trans
      (congrArg (Complex.I • ·) (map_sub (T.realOperator t) i_pos i_neg))
  conv_rhs => rw [hf_decomp, map_add, map_sub]
  exact congrArg ((T.realOperator t r_pos - T.realOperator t r_neg) + ·) hismul.symm

end NegativeAbscissaImpliesStability

/-! ### Part 3: Main Stability Theorem on Complex and Real $L^p$ Spaces -/

section MainStabilityTheorem

open scoped ComplexOrder

/-- For $1 < p < \infty$ and any individually eventually positive complex-linear $C_0$-semigroup
$T$ on $L^p(\Omega, \mu)$, the uniform growth bound of $T$ coincides with the spectral bound of
its complex generator. -/
theorem growthBound_eq_complexSpectralBound_lp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hptop : p ≠ ⊤) (T : StronglyContinuousSemigroup (Lp ℂ p μ))
    (hT : T.IsComplexLinear) (hpos : IsIndividuallyEventuallyPositive T) :
    T.growthBound = TauCeti.Semigroups.complexSpectralBound (T.complexGenerator hT) := by
  refine le_antisymm ?_ (T.complexSpectralBound_complexGenerator_le_growthBound hT)
  have hshift_lt (lam : ℝ)
      (hlam : TauCeti.Semigroups.complexSpectralBound (T.complexGenerator hT) < (lam : EReal)) :
      T.growthBound < (lam : EReal) := by
    have hT' := hT.expShift lam
    have hpos' : IsIndividuallyEventuallyPositive (@StronglyContinuousSemigroup.expShift
        (Lp ℂ p μ) _ NormedSpace.complexToReal T lam) :=
      hpos.expShift (fun _ _ hr hx ↦ smul_mem_nonneg_Lp_complex hr hx) lam
    have hspec' : TauCeti.Semigroups.complexSpectralBound
        ((@StronglyContinuousSemigroup.expShift (Lp ℂ p μ) _ NormedSpace.complexToReal
          T lam).complexGenerator hT') < 0 := by
      rw [T.complexGenerator_expShift hT lam, TauCeti.Semigroups.complexSpectralBound_subScalar,
        Complex.ofReal_re]
      generalize TauCeti.Semigroups.complexSpectralBound (T.complexGenerator hT) = s at hlam ⊢
      induction s using EReal.rec with
      | bot => simp
      | coe r =>
          have hr : r < lam := EReal.coe_lt_coe_iff.mp hlam
          rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; linarith
      | top => exact absurd hlam (not_lt_of_ge le_top)
    have hgb'' : T.growthBound - (lam : EReal) < 0 :=
      (T.growthBound_expShift lam) ▸
        growthBound_lt_zero_of_complexSpectralBound_lt_zero_lp hp1 hptop _ hT' hpos' hspec'
    have hgb_top : T.growthBound < ⊤ := T.growthBound_lt_top
    generalize T.growthBound = g at hgb'' hgb_top ⊢
    induction g using EReal.rec with
    | bot => exact EReal.bot_lt_coe lam
    | coe r =>
        rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hgb''
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
    | top => exact absurd hgb_top (lt_irrefl ⊤)
  generalize hs : TauCeti.Semigroups.complexSpectralBound (T.complexGenerator hT) = s
  induction s using EReal.rec with
  | bot =>
      have hall (lam : ℝ) : T.growthBound < (lam : EReal) :=
        hshift_lt lam (by rw [hs]; exact EReal.bot_lt_coe lam)
      generalize T.growthBound = g at hall ⊢
      induction g using EReal.rec with
      | bot => exact le_rfl
      | coe r => exact absurd (hall r) (lt_irrefl _)
      | top => exact absurd (hall 0) (not_lt_of_ge le_top)
  | coe s₀ =>
      have hgb_top : T.growthBound < ⊤ := T.growthBound_lt_top
      have h_eps (ε : ℝ) (hε : 0 < ε) : T.growthBound ≤ ((s₀ + ε : ℝ) : EReal) :=
        (hshift_lt (s₀ + ε) (by rw [hs, EReal.coe_lt_coe_iff]; linarith)).le
      generalize T.growthBound = g at hgb_top h_eps ⊢
      induction g using EReal.rec with
      | bot => exact bot_le
      | coe r =>
          rw [EReal.coe_le_coe_iff]; by_contra! hgt
          linarith [EReal.coe_le_coe_iff.mp (h_eps ((r - s₀) / 2) (by linarith))]
      | top => exact absurd hgb_top (lt_irrefl ⊤)
  | top => exact le_top

/-- Complexification preserves the uniform growth bound of any real $C_0$-semigroup. -/
theorem growthBound_complexify
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (S : StronglyContinuousSemigroup X) :
    S.complexify.growthBound = S.growthBound := by
  rw [StronglyContinuousSemigroup.growthBound_def, StronglyContinuousSemigroup.growthBound_def]
  congr 2; ext ω; simp only [Set.mem_ofPred_eq, S.hasGrowthBound_complexify_iff]

section SimilarityComplex

attribute [local instance 2000] NormedSpace.complexToReal

private def restrictScalarsCLE {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y) : X ≃L[ℝ] Y :=
  ContinuousLinearEquiv.equivOfInverse (e.toContinuousLinearMap.restrictScalars ℝ)
    (e.symm.toContinuousLinearMap.restrictScalars ℝ) e.left_inv e.right_inv

private lemma isComplexLinear_similar_complex {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (U : StronglyContinuousSemigroup X) (hU : U.IsComplexLinear) (e : X ≃L[ℂ] Y) :
    (U.similar (restrictScalarsCLE e)).IsComplexLinear := by
  rw [StronglyContinuousSemigroup.isComplexLinear_iff]; intro t z y
  rw [StronglyContinuousSemigroup.similar_apply_apply,
    StronglyContinuousSemigroup.similar_apply_apply]
  change e (U t (e.symm (z • y))) = z • e (U t (e.symm y))
  rw [e.symm.map_smul, hU.map_smul, e.map_smul]

private lemma mem_resolventSet_of_equiv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (A : X →ₗ.[ℂ] X) (B : Y →ₗ.[ℂ] Y) (e : X ≃L[ℂ] Y)
    (hdom : ∀ y : Y, y ∈ B.domain ↔ e.symm y ∈ A.domain)
    (hap : ∀ (y : Y) (hy : y ∈ B.domain), B ⟨y, hy⟩ = e (A ⟨e.symm y, (hdom y).mp hy⟩))
    {z : ℂ} (hz : z ∈ A.resolventSet) : z ∈ B.resolventSet := by
  rw [LinearPMap.mem_resolventSet_iff] at hz ⊢; rcases hz with ⟨R, hR⟩
  let R' : Y →L[ℂ] Y := e.toContinuousLinearMap ∘L R ∘L e.symm.toContinuousLinearMap
  have hmem (y : Y) : R' y ∈ B.domain :=
    (hdom _).mpr (by dsimp [R']; rw [e.symm_apply_apply]; exact hR.mem_domain (e.symm y))
  refine ⟨R', ⟨hmem, fun y ↦ ?_, fun y ↦ ?_⟩⟩
  · have h2 := congrArg e (hR.smul_sub_apply (e.symm y))
    rw [map_sub, map_smul, e.apply_symm_apply] at h2
    have hB : B ⟨R' y, hmem y⟩ = e (A ⟨R (e.symm y), hR.mem_domain (e.symm y)⟩) := by
      rw [hap]; congr 2; refine Subtype.ext ?_; dsimp [R']; exact e.symm_apply_apply _
    change z • e (R (e.symm y)) - B ⟨R' y, hmem y⟩ = y; rwa [hB]
  · have hxA : e.symm y.1 ∈ A.domain := (hdom y.1).mp y.2
    have hsub : e.symm (z • (y : Y) - B y) = z • e.symm y.1 - A ⟨e.symm y.1, hxA⟩ := by
      rw [map_sub, map_smul, hap y.1 y.2, e.symm_apply_apply]
    change e (R (e.symm (z • (y : Y) - B y))) = y.1
    rw [hsub, hR.apply_smul_sub ⟨e.symm y.1, hxA⟩, e.apply_symm_apply]

private lemma complexSpectralBound_similar_complex {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (U : StronglyContinuousSemigroup X) (hU : U.IsComplexLinear) (e : X ≃L[ℂ] Y) :
    TauCeti.Semigroups.complexSpectralBound
      ((U.similar (restrictScalarsCLE e)).complexGenerator
        (isComplexLinear_similar_complex U hU e)) =
    TauCeti.Semigroups.complexSpectralBound (U.complexGenerator hU) := by
  set eR : X ≃L[ℝ] Y := restrictScalarsCLE e
  set T := U.similar eR; set hT := isComplexLinear_similar_complex U hU e
  set AU := U.complexGenerator hU; set AT := T.complexGenerator hT
  have hdom (y : Y) : y ∈ AT.domain ↔ e.symm y ∈ AU.domain := by
    rw [T.complexGenerator_domain hT, T.mem_complexDomain_iff hT,
      U.complexGenerator_domain hU, U.mem_complexDomain_iff hU, U.mem_similar_domain_iff eR y]
    rfl
  have hap (y : Y) (hy : y ∈ AT.domain) : AT ⟨y, hy⟩ = e (AU ⟨e.symm y, (hdom y).mp hy⟩) := by
    have hyT : y ∈ T.domain := by
      rwa [T.complexGenerator_domain hT, T.mem_complexDomain_iff hT] at hy
    rw [T.complexGenerator_apply hT ⟨y, hy⟩, U.similar_generator_apply eR hyT,
      U.complexGenerator_apply hU]
    rfl
  have hdom_symm (x : X) : x ∈ AU.domain ↔ e x ∈ AT.domain := by rw [hdom (e x), e.symm_apply_apply]
  have hap_symm (x : X) (hx : x ∈ AU.domain) :
      AU ⟨x, hx⟩ = e.symm (AT ⟨e x, (hdom_symm x).mp hx⟩) := by
    rw [hap (e x) ((hdom_symm x).mp hx), e.symm_apply_apply]
    congr 1; exact Subtype.ext (e.symm_apply_apply x).symm
  have hspec_eq : AT.spectrum = AU.spectrum := Set.ext fun z ↦ by
    rw [LinearPMap.mem_spectrum_iff, LinearPMap.mem_spectrum_iff]
    exact not_congr ⟨mem_resolventSet_of_equiv AT AU e.symm hdom_symm hap_symm,
      mem_resolventSet_of_equiv AU AT e hdom hap⟩
  rw [TauCeti.Semigroups.complexSpectralBound_def,
    TauCeti.Semigroups.complexSpectralBound_def, hspec_eq]

/-- Real-$L^p$ stability corollary: for $1 < p < \infty$ and any individually eventually positive
$C_0$-semigroup $S$ on $L^p(\Omega, \mu; \mathbb{R})$, the uniform growth bound of $S$ equals the
spectral bound of the complex generator of its complexification. -/
theorem growthBound_eq_complexSpectralBound_real_lp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hptop : p ≠ ⊤) (S : StronglyContinuousSemigroup (Lp ℝ p μ))
    (hpos : IsIndividuallyEventuallyPositive S) :
    S.growthBound = TauCeti.Semigroups.complexSpectralBound
      (S.complexify.complexGenerator S.isComplexLinear_complexify) := by
  let e : TauCeti.Complexification (Lp ℝ p μ) ≃L[ℂ] Lp ℂ p μ := lpComplexificationCLE
  let T : StronglyContinuousSemigroup (Lp ℂ p μ) := S.complexify.similar (restrictScalarsCLE e)
  have hT_lin : T.IsComplexLinear :=
    isComplexLinear_similar_complex S.complexify S.isComplexLinear_complexify e
  have hT_pos : IsIndividuallyEventuallyPositive T := by
    rw [isIndividuallyEventuallyPositive_iff]; intro g hg
    obtain ⟨f, hf_nn, rfl⟩ := (nonneg_iff_exists_ofRealLpCLM g).mp hg
    obtain ⟨t₀, ht₀⟩ := (isIndividuallyEventuallyPositive_iff S).mp hpos f hf_nn
    refine ⟨t₀, fun t ht ↦ ?_⟩
    have hact : T t (ofRealLpCLM f) = ofRealLpCLM (S t f) := by
      rw [StronglyContinuousSemigroup.similar_apply_apply]
      change e (S.complexify t (e.symm (ofRealLpCLM f))) = ofRealLpCLM (S t f)
      rw [lpComplexificationCLE_symm_ofRealLpCLM, S.complexify_apply_ofReal,
        lpComplexificationCLE_ofReal]
    rw [hact]; exact (ofRealLpCLM_nonneg_iff (S t f)).mpr (ht₀ t ht)
  exact ((growthBound_complexify S).symm.trans
    (S.complexify.growthBound_similar (restrictScalarsCLE e)).symm).trans
    ((growthBound_eq_complexSpectralBound_lp hp1 hptop T hT_lin hT_pos).trans
      (complexSpectralBound_similar_complex S.complexify S.isComplexLinear_complexify e))

end SimilarityComplex

end MainStabilityTheorem

/-! ### Part 4: Explicit Infinite-Dimensional Non-Positive Eventually-Positive Witness -/

section WitnessConstruction

open scoped ComplexOrder

/-- Underlying measurable space $\mathbb{R} \times \mathrm{Fin}\,3$ for the infinite-dimensional
non-positive eventually-positive $L^p$ semigroup witness. -/
abbrev WitnessSpace : Type := ℝ × Fin 3

private abbrev witnessBaseMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Product measure $(\mathrm{volume}|_{[0, 1]}) \otimes \mathrm{count}$ on
$\mathbb{R} \times \mathrm{Fin}\,3$. -/
def witnessMeasure : Measure WitnessSpace := witnessBaseMeasure.prod Measure.count

/-- Definitional unfolding of `witnessMeasure`. -/
theorem witnessMeasure_def :
    witnessMeasure = (volume.restrict (Set.Icc (0 : ℝ) 1)).prod Measure.count := by rfl

private abbrev fiberSet (i : Fin 3) : Set WitnessSpace := Set.univ ×ˢ ({i} : Set (Fin 3))
private lemma measurableSet_fiberSet (i : Fin 3) : MeasurableSet (fiberSet i) :=
  MeasurableSet.univ.prod (MeasurableSet.singleton i)

private lemma inter_fiberSet_eq (i : Fin 3) (S : Set WitnessSpace) :
    S ∩ fiberSet i = ((fun x : ℝ ↦ (x, i)) ⁻¹' S) ×ˢ ({i} : Set (Fin 3)) := by
  ext ⟨x, k⟩; simp only [fiberSet, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and,
    Set.mem_singleton_iff, Set.mem_preimage]
  exact ⟨fun ⟨hS, hk⟩ ↦ by subst hk; exact ⟨hS, rfl⟩, fun ⟨hS, hk⟩ ↦ by subst hk; exact ⟨hS, rfl⟩⟩

private lemma measurePreserving_inl_fiber (i : Fin 3) :
    MeasurePreserving (fun x : ℝ ↦ (x, i)) witnessBaseMeasure
      (witnessMeasure.restrict (fiberSet i)) where
  measurable := measurable_id.prodMk measurable_const
  map_eq := by
    have hm : Measurable (fun x : ℝ ↦ (x, i)) := measurable_id.prodMk measurable_const
    ext S hS; rw [Measure.map_apply hm hS, Measure.restrict_apply hS, inter_fiberSet_eq,
      witnessMeasure, Measure.prod_prod, Measure.count_singleton, mul_one]

private lemma measurePreserving_fst_fiber (i : Fin 3) :
    MeasurePreserving Prod.fst (witnessMeasure.restrict (fiberSet i)) witnessBaseMeasure where
  measurable := measurable_fst
  map_eq := by
    ext A hA; rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA)]
    have hpre : Prod.fst ⁻¹' A ∩ fiberSet i = A ×ˢ ({i} : Set (Fin 3)) := by
      ext ⟨x, k⟩; simp [fiberSet]
    rw [hpre, witnessMeasure, Measure.prod_prod, Measure.count_singleton, mul_one]

private lemma memLp_slice {p : ℝ≥0∞} (i : Fin 3) (f : Lp ℂ p witnessMeasure) :
    MemLp (fun x : ℝ ↦ f (x, i)) p witnessBaseMeasure :=
  ((Lp.memLp f).restrict (fiberSet i)).comp_measurePreserving (measurePreserving_inl_fiber i)

private def sliceCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin 3) :
    Lp ℂ p witnessMeasure →L[ℂ] Lp ℂ p witnessBaseMeasure :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_slice i f).toLp (fun x ↦ f (x, i))
      map_add' := fun f g ↦ by
        refine Lp.ext ?_
        have had : ∀ᵐ z ∂witnessMeasure.restrict (fiberSet i), (f + g) z = f z + g z :=
          ae_restrict_of_ae ((Lp.coeFn_add f g).mono fun z hz ↦ hz.trans (Pi.add_apply _ _ _))
        filter_upwards [MemLp.coeFn_toLp (memLp_slice i (f + g)),
          Lp.coeFn_add ((memLp_slice i f).toLp _) ((memLp_slice i g).toLp _),
          MemLp.coeFn_toLp (memLp_slice i f), MemLp.coeFn_toLp (memLp_slice i g),
          (measurePreserving_inl_fiber i).quasiMeasurePreserving.ae had] with x h1 h2 h3 h4 hfg
        rw [h1, h2, Pi.add_apply, h3, h4, hfg]
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        have hsm : ∀ᵐ z ∂witnessMeasure.restrict (fiberSet i), (c • f) z = c • f z :=
          ae_restrict_of_ae ((Lp.coeFn_smul c f).mono fun z hz ↦ hz.trans (Pi.smul_apply _ _ _))
        filter_upwards [MemLp.coeFn_toLp (memLp_slice i (c • f)),
          Lp.coeFn_smul c ((memLp_slice i f).toLp _), MemLp.coeFn_toLp (memLp_slice i f),
          (measurePreserving_inl_fiber i).quasiMeasurePreserving.ae hsm] with x h1 h2 h3 hcf
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, hcf] }
    1 (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_slice i f))]
      change eLpNorm ((f : WitnessSpace → ℂ) ∘ fun x : ℝ ↦ (x, i)) p witnessBaseMeasure ≤ _
      rw [eLpNorm_comp_measurePreserving
        (Lp.aestronglyMeasurable f).restrict (measurePreserving_inl_fiber i)]
      exact eLpNorm_restrict_le _ p witnessMeasure (fiberSet i))

private lemma coeFn_sliceCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (i : Fin 3) (f : Lp ℂ p witnessMeasure) :
    ⇑(sliceCLM p i f) =ᵐ[witnessBaseMeasure] fun x ↦ f (x, i) := MemLp.coeFn_toLp (memLp_slice i f)

private lemma memLp_embedSlice {p : ℝ≥0∞} (i : Fin 3) (g : Lp ℂ p witnessBaseMeasure) :
    MemLp ((fiberSet i).indicator fun z : WitnessSpace ↦ g z.1) p witnessMeasure := by
  rw [memLp_indicator_iff_restrict (measurableSet_fiberSet i).nullMeasurableSet]
  exact (Lp.memLp g).comp_measurePreserving (measurePreserving_fst_fiber i)

private def embedSliceCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin 3) :
    Lp ℂ p witnessBaseMeasure →L[ℂ] Lp ℂ p witnessMeasure :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_embedSlice i g).toLp ((fiberSet i).indicator fun z ↦ g z.1)
      map_add' := fun g₁ g₂ ↦ by
        refine Lp.ext ?_
        have hfg_res := (ae_restrict_iff' (measurableSet_fiberSet i)).mp
          ((measurePreserving_fst_fiber i).quasiMeasurePreserving.ae
            ((Lp.coeFn_add g₁ g₂).mono fun x hx ↦ hx.trans (Pi.add_apply _ _ _)))
        filter_upwards [MemLp.coeFn_toLp (memLp_embedSlice i (g₁ + g₂)),
          Lp.coeFn_add ((memLp_embedSlice i g₁).toLp _) ((memLp_embedSlice i g₂).toLp _),
          MemLp.coeFn_toLp (memLp_embedSlice i g₁), MemLp.coeFn_toLp (memLp_embedSlice i g₂),
          hfg_res] with z h1 h2 h3 h4 hfg
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hz : z ∈ fiberSet i
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, Set.indicator_of_mem hz, hfg hz]
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz,
            Set.indicator_of_notMem hz, add_zero]
      map_smul' := fun c g ↦ by
        refine Lp.ext ?_
        have hcg_res := (ae_restrict_iff' (measurableSet_fiberSet i)).mp
          ((measurePreserving_fst_fiber i).quasiMeasurePreserving.ae
            ((Lp.coeFn_smul c g).mono fun x hx ↦ hx.trans (Pi.smul_apply _ _ _)))
        filter_upwards [MemLp.coeFn_toLp (memLp_embedSlice i (c • g)),
          Lp.coeFn_smul c ((memLp_embedSlice i g).toLp _),
          MemLp.coeFn_toLp (memLp_embedSlice i g), hcg_res] with z h1 h2 h3 hcg
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]
        by_cases hz : z ∈ fiberSet i
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, hcg hz]
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, smul_zero] }
    1 (fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) ?_
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_embedSlice i g)),
        eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_fiberSet i).nullMeasurableSet]
      change eLpNorm ((g : ℝ → ℂ) ∘ Prod.fst) p _ ≤ _
      rw [eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable g)
        (measurePreserving_fst_fiber i)])

private lemma coeFn_embedSliceCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (i : Fin 3)
    (g : Lp ℂ p witnessBaseMeasure) :
    ⇑(embedSliceCLM p i g) =ᵐ[witnessMeasure] (fiberSet i).indicator fun z ↦ g z.1 :=
  MemLp.coeFn_toLp (memLp_embedSlice i g)

private lemma sliceCLM_comp_embedSliceCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (i j : Fin 3) :
    (sliceCLM p i).comp (embedSliceCLM p j) =
      if i = j then ContinuousLinearMap.id ℂ (Lp ℂ p witnessBaseMeasure) else 0 := by
  ext1 g
  have hcoe : ∀ᵐ x ∂witnessBaseMeasure,
      embedSliceCLM p j g (x, i) = (fiberSet j).indicator (fun z : WitnessSpace ↦ g z.1) (x, i) :=
    (measurePreserving_inl_fiber i).quasiMeasurePreserving.ae
      (ae_restrict_of_ae (coeFn_embedSliceCLM j g))
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; refine Lp.ext ?_
    filter_upwards [coeFn_sliceCLM i (embedSliceCLM p i g), hcoe] with x hs he
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hs, he]; simp [fiberSet]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]; refine Lp.ext ?_
    filter_upwards [coeFn_sliceCLM i (embedSliceCLM p j g), hcoe,
      Lp.coeFn_zero ℂ p witnessBaseMeasure] with x hs he hz
    rw [ContinuousLinearMap.comp_apply, zero_apply, hs, he, hz, Pi.zero_apply]; simp [fiberSet, hij]

private lemma sliceCLM_embedSliceCLM_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (i j : Fin 3)
    (g : Lp ℂ p witnessBaseMeasure) :
    sliceCLM p i (embedSliceCLM p j g) = if i = j then g else 0 := by
  have hc := DFunLike.congr_fun (sliceCLM_comp_embedSliceCLM p i j) g
  rw [ContinuousLinearMap.comp_apply] at hc; rw [hc]; split_ifs <;> simp

private lemma sum_embedSliceCLM_comp_sliceCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (∑ i : Fin 3, (embedSliceCLM p i).comp (sliceCLM p i)) =
      ContinuousLinearMap.id ℂ (Lp ℂ p witnessMeasure) := by
  ext1 f; refine Lp.ext ?_
  have hunion : (⋃ k : Fin 3, fiberSet k) = Set.univ := by ext ⟨x, k⟩; simp [fiberSet]
  have hall_ae : ∀ k : Fin 3, ∀ᵐ z ∂witnessMeasure.restrict (fiberSet k),
      ((∑ i : Fin 3, (embedSliceCLM p i).comp (sliceCLM p i)) f) z = f z := fun k ↦ by
    have hsum_ae : ∀ᵐ z ∂witnessMeasure.restrict (fiberSet k),
        (∑ i : Fin 3, embedSliceCLM p i (sliceCLM p i f)) z =
          ∑ i : Fin 3, (embedSliceCLM p i (sliceCLM p i f)) z :=
      ae_restrict_of_ae (Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin 3))
        (fun i ↦ embedSliceCLM p i (sliceCLM p i f)))
    have hemb_all : ∀ᵐ z ∂witnessMeasure.restrict (fiberSet k),
        ∀ i : Fin 3, (embedSliceCLM p i (sliceCLM p i f)) z =
          (fiberSet i).indicator (fun w : WitnessSpace ↦ sliceCLM p i f w.1) z :=
      eventually_all.mpr fun i ↦ ae_restrict_of_ae (coeFn_embedSliceCLM i (sliceCLM p i f))
    have hsl_k : ∀ᵐ z ∂witnessMeasure.restrict (fiberSet k), sliceCLM p k f z.1 = f (z.1, k) :=
      (measurePreserving_fst_fiber k).quasiMeasurePreserving.ae (coeFn_sliceCLM k f)
    filter_upwards [hsum_ae, hemb_all, hsl_k,
      ae_restrict_mem (measurableSet_fiberSet k)] with ⟨x, k'⟩ hsum hemb hsl hzk
    have hk' : k = k' := Eq.symm (by simpa [fiberSet] using hzk)
    subst hk'
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]
    rw [hsum, Finset.sum_eq_single k]
    · rw [hemb k, Set.indicator_of_mem hzk, hsl]
    · intro i _ hik; rw [hemb i, Set.indicator_of_notMem]; simpa [fiberSet] using Ne.symm hik
    · intro hk_not; exact False.elim (hk_not (Finset.mem_univ k))
  rw [EventuallyEq, ae_iff]; simp only [ContinuousLinearMap.id_apply]
  have hcover : {z : WitnessSpace | ¬((∑ i : Fin 3, (embedSliceCLM p i).comp (sliceCLM p i)) f) z =
      f z} = ⋃ k : Fin 3, {z : WitnessSpace |
        ¬((∑ i : Fin 3, (embedSliceCLM p i).comp (sliceCLM p i)) f) z = f z} ∩ fiberSet k := by
    rw [← Set.inter_iUnion, hunion, Set.inter_univ]
  rw [hcover, measure_iUnion_null_iff]; intro k
  have hk := hall_ae k
  rwa [ae_iff, Measure.restrict_apply' (measurableSet_fiberSet k)] at hk

private lemma sum_one_matrixLift (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (∑ i : Fin 3, ∑ j : Fin 3,
      (1 : Matrix (Fin 3) (Fin 3) ℂ) i j • ((embedSliceCLM p i).comp (sliceCLM p j))) =
    ContinuousLinearMap.id ℂ (Lp ℂ p witnessMeasure) := by
  have h1 : ∀ i : Fin 3, (∑ j : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℂ) i j •
      ((embedSliceCLM p i).comp (sliceCLM p j))) = (embedSliceCLM p i).comp (sliceCLM p i) :=
    fun i ↦ Finset.sum_eq_single i (fun j _ hji ↦ by simp [Matrix.one_apply_ne (Ne.symm hji)])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i))) |>.trans (by simp)
  simp_rw [h1]; exact sum_embedSliceCLM_comp_sliceCLM p

private def matrixLiftAlgHom (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Matrix (Fin 3) (Fin 3) ℂ →ₐ[ℂ] (Lp ℂ p witnessMeasure →L[ℂ] Lp ℂ p witnessMeasure) where
  toFun M := ∑ i : Fin 3, ∑ j : Fin 3, M i j • ((embedSliceCLM p i).comp (sliceCLM p j))
  map_one' := sum_one_matrixLift p
  map_mul' M N := by
    simp only [Matrix.mul_apply, Finset.sum_smul]
    change (∑ i : Fin 3, ∑ l : Fin 3, ∑ k : Fin 3,
        (M i k * N k l) • ((embedSliceCLM p i).comp (sliceCLM p l))) =
      (∑ i : Fin 3, ∑ j : Fin 3, M i j • ((embedSliceCLM p i).comp (sliceCLM p j))) *
        (∑ k : Fin 3, ∑ l : Fin 3, N k l • ((embedSliceCLM p k).comp (sliceCLM p l)))
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    have hstep : ∀ k : Fin 3, (M i j • ((embedSliceCLM p i).comp (sliceCLM p j))) *
        (∑ l : Fin 3, N k l • ((embedSliceCLM p k).comp (sliceCLM p l))) =
        if j = k then ∑ l : Fin 3, (M i j * N j l) • ((embedSliceCLM p i).comp (sliceCLM p l))
        else 0 := fun k ↦ by
      rw [Finset.mul_sum]
      by_cases hjk : j = k
      · subst hjk; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.comp_smul, smul_smul, ContinuousLinearMap.comp_assoc,
          ← ContinuousLinearMap.comp_assoc (sliceCLM p j) (embedSliceCLM p j),
          sliceCLM_comp_embedSliceCLM p j j]; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.comp_smul, smul_smul, ContinuousLinearMap.comp_assoc,
          ← ContinuousLinearMap.comp_assoc (sliceCLM p j) (embedSliceCLM p k),
          sliceCLM_comp_embedSliceCLM p j k]; simp [hjk]
    simp_rw [hstep]; simp
  map_zero' := by simp
  map_add' M N := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  commutes' c := by
    change (∑ i : Fin 3, ∑ j : Fin 3, (algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) c) i j •
      ((embedSliceCLM p i).comp (sliceCLM p j))) = c • ContinuousLinearMap.id ℂ _
    rw [Algebra.algebraMap_eq_smul_one]
    simp only [Matrix.smul_apply, smul_assoc, ← Finset.smul_sum, sum_one_matrixLift p]

private lemma sliceCLM_matrixLiftAlgHom {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (M : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) (f : Lp ℂ p witnessMeasure) :
    sliceCLM p i (matrixLiftAlgHom p M f) = ∑ j : Fin 3, M i j • sliceCLM p j f := by
  change sliceCLM p i
      (∑ k : Fin 3, ∑ j : Fin 3, M k j • embedSliceCLM p k (sliceCLM p j f)) = _
  simp only [map_sum, map_smul, sliceCLM_embedSliceCLM_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [Ne.symm hki]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma nonneg_witness_iff_forall_slice {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p witnessMeasure) :
    0 ≤ f ↔ ∀ i : Fin 3, 0 ≤ sliceCLM p i f := by
  constructor
  · intro hf i; rw [← Lp.coeFn_nonneg] at hf ⊢
    filter_upwards [coeFn_sliceCLM i f,
      (measurePreserving_inl_fiber i).quasiMeasurePreserving.ae (ae_restrict_of_ae hf)]
      with x hs hfx
    rw [Pi.zero_apply, hs]; exact hfx
  · intro hslice
    have hsum := DFunLike.congr_fun (sum_embedSliceCLM_comp_sliceCLM p) f
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] at hsum
    rw [← hsum]; refine Finset.sum_nonneg fun i _ ↦ ?_
    have hres := (ae_restrict_iff' (measurableSet_fiberSet i)).mp
      ((measurePreserving_fst_fiber i).quasiMeasurePreserving.ae
        ((Lp.coeFn_nonneg _).mpr (hslice i)))
    rw [← Lp.coeFn_nonneg]
    filter_upwards [coeFn_embedSliceCLM i (sliceCLM p i f), hres] with z he hz
    rw [Pi.zero_apply, he]; by_cases hmem : z ∈ fiberSet i <;> simp_all

private def projMat1 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun _ _ ↦ (1 / 3 : ℂ)
private def vec2R : Fin 3 → ℝ | 0 => 1 | 1 => -1 | 2 => 0
private def projMat2 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ (((1 / 2 : ℝ) * vec2R i * vec2R j : ℝ) : ℂ)
private def vec3R : Fin 3 → ℝ | 0 => 1 | 1 => 1 | 2 => -2
private def projMat3 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ (((1 / 6 : ℝ) * vec3R i * vec3R j : ℝ) : ℂ)

private lemma projMat_idempotent_orthog :
    projMat1 * projMat1 = projMat1 ∧ projMat2 * projMat2 = projMat2 ∧
    projMat3 * projMat3 = projMat3 ∧ projMat1 * projMat2 = 0 ∧ projMat2 * projMat1 = 0 ∧
    projMat1 * projMat3 = 0 ∧ projMat3 * projMat1 = 0 ∧ projMat2 * projMat3 = 0 ∧
    projMat3 * projMat2 = 0 ∧ projMat1 + projMat2 + projMat3 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [projMat1, projMat2, projMat3, vec2R, vec3R, Matrix.mul_apply, Fin.sum_univ_three] <;>
        norm_num

private def witnessLinComb (c₁ c₂ c₃ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  c₁ • projMat1 + c₂ • projMat2 + c₃ • projMat3

private lemma witnessLinComb_mul (a₁ a₂ a₃ b₁ b₂ b₃ : ℂ) :
    witnessLinComb a₁ a₂ a₃ * witnessLinComb b₁ b₂ b₃ =
      witnessLinComb (a₁ * b₁) (a₂ * b₂) (a₃ * b₃) := by
  obtain ⟨h11, h22, h33, h12, h21, h13, h31, h23, h32, -⟩ := projMat_idempotent_orthog
  dsimp only [witnessLinComb]
  simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    h11, h22, h33, h12, h21, h13, h31, h23, h32, smul_zero, add_zero, zero_add, mul_comm b₁,
    mul_comm b₂, mul_comm b₃]

private lemma matrixLiftAlgHom_witnessLinComb {p : ℝ≥0∞} [Fact (1 ≤ p)] (c₁ c₂ c₃ : ℂ) :
    matrixLiftAlgHom p (witnessLinComb c₁ c₂ c₃) = c₁ • matrixLiftAlgHom p projMat1 +
      c₂ • matrixLiftAlgHom p projMat2 + c₃ • matrixLiftAlgHom p projMat3 := by
  dsimp only [witnessLinComb]
  rw [map_add, map_add, AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower,
    AlgHom.map_smul_of_tower]

private def witnessGenMat : Matrix (Fin 3) (Fin 3) ℂ := witnessLinComb (-1) (-2) (-10)
private def witnessExpMat (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  witnessLinComb (Real.exp (-t)) (Real.exp (-2 * t)) (Real.exp (-10 * t))

private lemma witnessExpMat_entry_eq_ofReal (t : ℝ) (i j : Fin 3) :
    witnessExpMat t i j = ((Real.exp (-t) * (1 / 3) +
      Real.exp (-2 * t) * ((1 / 2) * vec2R i * vec2R j) +
      Real.exp (-10 * t) * ((1 / 6) * vec3R i * vec3R j) : ℝ) : ℂ) := by
  simp [witnessExpMat, witnessLinComb, projMat1, projMat2, projMat3]

private lemma witnessExpMat_zero : witnessExpMat 0 = 1 := by
  simp only [witnessExpMat, witnessLinComb, neg_zero, mul_zero, Real.exp_zero,
    Complex.ofReal_one, one_smul]
  exact projMat_idempotent_orthog.2.2.2.2.2.2.2.2.2

private lemma witnessExpMat_add (s t : ℝ) :
    witnessExpMat (s + t) = witnessExpMat s * witnessExpMat t := by
  dsimp only [witnessExpMat]; rw [witnessLinComb_mul]
  congr 1 <;> rw [← Complex.ofReal_mul, ← Real.exp_add] <;> congr 2 <;> ring

private lemma matrixLiftAlgHom_witnessExpMat_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (t : ℝ) (f : Lp ℂ p witnessMeasure) :
    matrixLiftAlgHom p (witnessExpMat t) f = (Real.exp (-t) : ℂ) • matrixLiftAlgHom p projMat1 f +
      (Real.exp (-2 * t) : ℂ) • matrixLiftAlgHom p projMat2 f +
      (Real.exp (-10 * t) : ℂ) • matrixLiftAlgHom p projMat3 f := by
  rw [witnessExpMat, matrixLiftAlgHom_witnessLinComb]; simp only [add_apply, smul_apply]

section WitnessDef
attribute [local instance 2000] NormedSpace.complexToReal

private def toRealCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (B : X →L[ℂ] X) : X →L[ℝ] X :=
  { toFun := B, map_add' := B.map_add, map_smul' := fun r x ↦ B.map_smul (r : ℂ) x,
    cont := B.continuous }

/-- Explicit non-positive individually eventually positive $C_0$-semigroup on the
infinite-dimensional Lebesgue space $L^p(\Omega, \mu; \mathbb{C})$ over `WitnessSpace`, acting
fiberwise with generator $-P_1 - 2 P_2 - 10 P_3$. -/
def witnessSemigroup (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StronglyContinuousSemigroup (Lp ℂ p witnessMeasure) where
  toFun t := toRealCLM (matrixLiftAlgHom p (witnessExpMat (t : ℝ)))
  map_zero' := by
    ext1 f; change matrixLiftAlgHom p (witnessExpMat 0) f = f; simp [witnessExpMat_zero]
  map_add' s t := by
    ext1 f; change matrixLiftAlgHom p (witnessExpMat (s + t)) f = _
    rw [witnessExpMat_add, map_mul]; rfl
  continuousAt_zero' f := by
    have hc (c : ℝ) : Continuous (fun t : ℝ≥0 ↦ (Real.exp (c * (t : ℝ)) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))
    have hcont : Continuous (fun t : ℝ≥0 ↦
        (Real.exp (-1 * (t : ℝ)) : ℂ) • matrixLiftAlgHom p projMat1 f +
        (Real.exp (-2 * (t : ℝ)) : ℂ) • matrixLiftAlgHom p projMat2 f +
        (Real.exp (-10 * (t : ℝ)) : ℂ) • matrixLiftAlgHom p projMat3 f) :=
      (((hc (-1)).smul continuous_const).add ((hc (-2)).smul continuous_const)).add
        ((hc (-10)).smul continuous_const)
    refine (hcont.congr fun t ↦ ?_).continuousAt
    change _ = matrixLiftAlgHom p (witnessExpMat (t : ℝ)) f
    rw [matrixLiftAlgHom_witnessExpMat_apply, neg_one_mul]
end WitnessDef

/-- `witnessSemigroup p` is complex linear. -/
theorem witnessSemigroup_isComplexLinear (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (witnessSemigroup p).IsComplexLinear := by
  rw [StronglyContinuousSemigroup.isComplexLinear_iff]
  exact fun t z f ↦ (matrixLiftAlgHom p (witnessExpMat (t : ℝ))).map_smul z f

private lemma tendsto_exp_slope_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℝ) (v : E) :
    Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ • ((Real.exp (c * t) : ℂ) • v - v))
      (𝓝[>] (0 : ℝ)) (𝓝 ((c : ℂ) • v)) := by
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (c * u)) c 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul c).exp).congr_deriv (by simp)
  have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.exp (c * t) - 1)) (𝓝[>] 0) (𝓝 c) :=
    ((hasDerivAt_iff_tendsto_slope.mp hexp).mono_left
      (nhdsWithin_mono 0 fun (_ : ℝ) (hy : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hy)).congr
      fun t ↦ by simp [slope_def_module]
  refine (((Complex.continuous_ofReal.tendsto c).comp hsl).smul_const v).congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
    ← smul_smul, sub_smul, one_smul]

section WitnessGen

attribute [local instance 2000] NormedSpace.complexToReal

private lemma witnessSemigroup_complexGenerator_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (witnessSemigroup p).complexGenerator (witnessSemigroup_isComplexLinear p) =
      (matrixLiftAlgHom p witnessGenMat).toLinearMap.toPMap ⊤ := by
  let A_ℂ := matrixLiftAlgHom p witnessGenMat
  let B_ℂ := A_ℂ.toLinearMap.toPMap ⊤
  let L_ℝ : Lp ℂ p witnessMeasure →ₗ[ℝ] Lp ℂ p witnessMeasure :=
    { toFun := A_ℂ, map_add' := A_ℂ.map_add, map_smul' := fun r x ↦ A_ℂ.map_smul (r : ℂ) x }
  refine (witnessSemigroup p).complexGenerator_eq_of_generator_eq_restrictScalars
    (witnessSemigroup_isComplexLinear p) ?_
  have hgen : (witnessSemigroup p).generator = L_ℝ.toPMap ⊤ := by
    refine ((witnessSemigroup p).generator_eq_toPMap_top_of_forall_tendsto L_ℝ fun f ↦ ?_).2
    let P₁f := matrixLiftAlgHom p projMat1 f
    let P₂f := matrixLiftAlgHom p projMat2 f
    let P₃f := matrixLiftAlgHom p projMat3 f
    have hsum1 : P₁f + P₂f + P₃f = f := by
      have hz := DFunLike.congr_fun ((witnessSemigroup p).map_zero) f
      change matrixLiftAlgHom p (witnessExpMat 0) f = f at hz
      rw [matrixLiftAlgHom_witnessExpMat_apply] at hz; simpa [P₁f, P₂f, P₃f] using hz
    have hlim : ((-1 : ℝ) : ℂ) • P₁f + ((-2 : ℝ) : ℂ) • P₂f + ((-10 : ℝ) : ℂ) • P₃f = L_ℝ f := by
      change _ = A_ℂ f; dsimp only [A_ℂ, witnessGenMat]
      rw [matrixLiftAlgHom_witnessLinComb]; push_cast; simp [P₁f, P₂f, P₃f]
    refine ((((tendsto_exp_slope_smul (-1) P₁f).add (tendsto_exp_slope_smul (-2) P₂f)).add
      (tendsto_exp_slope_smul (-10) P₃f)).congr' ?_).trans_eq (congrArg 𝓝 hlim)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [(witnessSemigroup p).realOperator_def]
    change _ = ((1 / t : ℝ) : ℂ) • (matrixLiftAlgHom p (witnessExpMat (t.toNNReal : ℝ)) f - f)
    rw [one_div, Complex.ofReal_inv, Real.coe_toNNReal t ht.le,
      matrixLiftAlgHom_witnessExpMat_apply]
    change _ = (t : ℂ)⁻¹ • ((Real.exp (-t) : ℂ) • P₁f + (Real.exp (-2 * t) : ℂ) • P₂f +
      (Real.exp (-10 * t) : ℂ) • P₃f - f)
    rw [← hsum1]; simp only [neg_one_mul, ← smul_add]; congr 1; abel
  rw [hgen]
  exact LinearPMap.ext
    (SetLike.ext fun _ ↦ ⟨fun _ ↦ (B_ℂ.mem_restrictScalars_domain ℝ).mpr Submodule.mem_top,
      fun _ ↦ Submodule.mem_top⟩)
    fun x _ hx2 ↦ (B_ℂ.restrictScalars_apply ℝ ⟨x, hx2⟩).symm

end WitnessGen

private lemma witnessBaseMeasure_Icc_ne_top : witnessBaseMeasure (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
  rw [Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

private def witnessBaseOne (p : ℝ≥0∞) : Lp ℂ p witnessBaseMeasure :=
  indicatorConstLp p measurableSet_Icc witnessBaseMeasure_Icc_ne_top (1 : ℂ)

private lemma coeFn_witnessBaseOne (p : ℝ≥0∞) :
    ⇑(witnessBaseOne p) =ᵐ[witnessBaseMeasure] (Set.Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℂ) :=
  indicatorConstLp_coeFn

private lemma witnessBaseOne_ne_zero (p : ℝ≥0∞) : witnessBaseOne p ≠ 0 := fun h0 ↦ by
  have hz : ⇑(witnessBaseOne p) =ᵐ[witnessBaseMeasure] 0 := h0 ▸ Lp.coeFn_zero ℂ p _
  have hfalse : ∀ᵐ x ∂witnessBaseMeasure, False := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (coeFn_witnessBaseOne p),
      (ae_restrict_iff' measurableSet_Icc).mp hz] with x hx1 hx0 hmem
    have h1 := (hx1 hmem).symm.trans (hx0 hmem); simp [hmem] at h1
  rw [ae_iff] at hfalse
  simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ,
    Real.volume_Icc] at hfalse
  norm_num at hfalse

private lemma witnessBaseOne_nonneg (p : ℝ≥0∞) : 0 ≤ witnessBaseOne p := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [coeFn_witnessBaseOne p] with x hx
  rw [Pi.zero_apply, hx]; by_cases hmem : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hmem]

/-- `Lp ℂ p witnessMeasure` is infinite-dimensional over $\mathbb{C}$ for every $1 \le p$. -/
theorem not_finiteDimensional_witnessLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ FiniteDimensional ℂ (Lp ℂ p witnessMeasure) := fun _ ↦ by
  let I_n : ℕ → Set ℝ := fun n ↦ Set.Ioc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))
  have hI_sub (n : ℕ) : I_n n ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦
    ⟨(by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2)).trans hx.1.le,
      hx.2.trans ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))⟩
  have hI_meas_pos (n : ℕ) : witnessBaseMeasure (I_n n) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr (hI_sub n), Real.volume_Ioc]
    exact (ENNReal.ofReal_pos.mpr
      (sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith)))).ne'
  have hI_meas_lt_top (n : ℕ) : witnessBaseMeasure (I_n n) ≠ ⊤ := by
    rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr (hI_sub n), Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hI_disj : Pairwise (Function.onFun Disjoint I_n) := fun m n hmn ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro x hxm hxn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hmn1 : (m : ℝ) + 2 ≤ (n : ℝ) + 1 := by
        linarith [show (m : ℝ) + 1 ≤ (n : ℝ) from by exact_mod_cast Nat.succ_le_of_lt hlt]
      linarith [hxm.1, hxn.2,
        one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 2) hmn1]
    · have hnm1 : (n : ℝ) + 2 ≤ (m : ℝ) + 1 := by
        linarith [show (n : ℝ) + 1 ≤ (m : ℝ) from by exact_mod_cast Nat.succ_le_of_lt hgt]
      linarith [hxn.1, hxm.2,
        one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 2) hnm1]
  let g_n (n : ℕ) : Lp ℂ p witnessBaseMeasure :=
    indicatorConstLp p measurableSet_Ioc (hI_meas_lt_top n) (1 : ℂ)
  have hlin : LinearIndependent ℂ (fun n ↦ embedSliceCLM p 0 (g_n n)) := by
    rw [linearIndependent_iff']; intro s c hsum m hm
    have h0 : sliceCLM p 0 (∑ k ∈ s, c k • embedSliceCLM p 0 (g_n k)) = 0 := by rw [hsum, map_zero]
    simp only [map_sum, map_smul, sliceCLM_embedSliceCLM_apply, ↓reduceIte] at h0
    have hcoe_sum : ⇑(∑ k ∈ s, c k • g_n k) =ᵐ[witnessBaseMeasure]
        fun x ↦ ∑ k ∈ s, c k * (I_n k).indicator (fun _ ↦ (1 : ℂ)) x := by
      have hall : ∀ᵐ x ∂witnessBaseMeasure, ∀ k ∈ s,
          (c k • g_n k) x = c k * (I_n k).indicator (fun _ ↦ (1 : ℂ)) x := by
        rw [Filter.eventually_all_finset]; intro k _
        have hgk : ⇑(g_n k) =ᵐ[witnessBaseMeasure] (I_n k).indicator fun _ ↦ (1 : ℂ) :=
          indicatorConstLp_coeFn
        exact ((Lp.coeFn_smul (c k) (g_n k)).and hgk).mono fun x ⟨hsm, hi⟩ ↦ by
          rw [hsm, Pi.smul_apply, hi, smul_eq_mul]
      filter_upwards [Lp.coeFn_fun_finsetSum s (fun k ↦ c k • g_n k), hall] with x hs hk
      rw [hs]; exact Finset.sum_congr rfl fun k hks ↦ hk k hks
    have hz_ae : ⇑(∑ k ∈ s, c k • g_n k) =ᵐ[witnessBaseMeasure] 0 := h0 ▸ Lp.coeFn_zero ℂ p _
    by_contra hcm
    have hempty : ∀ᵐ x ∂witnessBaseMeasure, x ∉ I_n m := by
      filter_upwards [hcoe_sum, hz_ae] with x hcs hz hxm
      have hval : (∑ k ∈ s, c k * (I_n k).indicator (fun _ ↦ (1 : ℂ)) x) = c m :=
        Finset.sum_eq_single m (fun k _ hkm ↦ by simp [Set.disjoint_left.mp (hI_disj hkm.symm) hxm])
          (fun hm_not ↦ False.elim (hm_not hm)) |>.trans (by simp [hxm])
      rw [hcs, hval, Pi.zero_apply] at hz; exact hcm hz
    rw [ae_iff] at hempty; simp only [not_not] at hempty; exact hI_meas_pos m hempty
  have _ : Finite ℕ := hlin.finite
  exact not_finite ℕ

/-- `witnessSemigroup p` is individually eventually positive (for all $t \ge 3$). -/
theorem witnessSemigroup_isIndividuallyEventuallyPositive (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsIndividuallyEventuallyPositive (witnessSemigroup p) := by
  rw [isIndividuallyEventuallyPositive_iff]; intro f hf; refine ⟨3, fun t ht ↦ ?_⟩
  have ht_real : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  let u : ℝ := Real.exp (-(t : ℝ))
  have hu_pos : 0 < u := Real.exp_pos _
  have he3 : (8 : ℝ) ≤ Real.exp 3 := by
    have hpow : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 3
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; exact hpow
  have hu_le : u ≤ 1 / 8 :=
    (Real.exp_le_exp.mpr (by linarith : -(t : ℝ) ≤ -3)).trans
      (by rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by positivity) (by norm_num; exact he3))
  have hu9_le : u ^ 9 ≤ 1 := pow_le_one₀ hu_pos.le (hu_le.trans (by norm_num))
  have hentry_nn (i j : Fin 3) : 0 ≤ witnessExpMat (t : ℝ) i j := by
    rw [witnessExpMat_entry_eq_ofReal, Complex.zero_le_real]
    have hu1 : Real.exp (-(t : ℝ)) = u := rfl
    have hu2 : Real.exp (-2 * (t : ℝ)) = u ^ 2 := by
      dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hu10 : Real.exp (-10 * (t : ℝ)) = u ^ 10 := by
      dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hu1, hu2, hu10]
    have hu9_nn : 0 ≤ u ^ 9 := pow_nonneg hu_pos.le 9
    have hu10_eq : u ^ 10 = u * u ^ 9 := by ring
    fin_cases i <;> fin_cases j <;> simp only [vec2R, vec3R] <;> nlinarith
  rw [nonneg_witness_iff_forall_slice] at hf ⊢; intro i
  change 0 ≤ sliceCLM p i (matrixLiftAlgHom p (witnessExpMat (t : ℝ)) f)
  rw [sliceCLM_matrixLiftAlgHom]; refine Finset.sum_nonneg fun j _ ↦ ?_
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp (hentry_nn i j)
  have hreal_eq : witnessExpMat (t : ℝ) i j = ((witnessExpMat (t : ℝ) i j).re : ℂ) :=
    Complex.ext rfl him.symm
  rw [hreal_eq, Complex.coe_smul]; exact smul_mem_nonneg_Lp_complex hre (hf j)

/-- `witnessSemigroup p` is **not** a positive semigroup: at $t = 1 / 20 > 0$, there exists a
nonnegative vector $f \ge 0$ in $L^p(\Omega, \mu; \mathbb{C})$ whose image $T_t f$ is not
nonnegative. -/
theorem witnessSemigroup_not_positive (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ t : ℝ≥0, 0 < t ∧ ∃ f : Lp ℂ p witnessMeasure,
      0 ≤ f ∧ ¬ (0 ≤ witnessSemigroup p t f) := by
  let t₀ : ℝ≥0 := ⟨1 / 20, by norm_num⟩
  let f₀ : Lp ℂ p witnessMeasure := embedSliceCLM p 1 (witnessBaseOne p)
  have hf₀_nn : 0 ≤ f₀ := by
    rw [nonneg_witness_iff_forall_slice]; intro i; dsimp only [f₀]
    rw [sliceCLM_embedSliceCLM_apply]; split_ifs <;> [exact witnessBaseOne_nonneg p; exact le_rfl]
  refine ⟨t₀, by exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 20), f₀, hf₀_nn, fun hpos_tf ↦ ?_⟩
  have hsl0 : 0 ≤ sliceCLM p 0 (witnessSemigroup p t₀ f₀) :=
    (nonneg_witness_iff_forall_slice _).mp hpos_tf 0
  change 0 ≤ sliceCLM p 0 (matrixLiftAlgHom p (witnessExpMat (1 / 20 : ℝ)) f₀) at hsl0
  rw [sliceCLM_matrixLiftAlgHom] at hsl0
  have hsum_eq : (∑ j : Fin 3, witnessExpMat (1 / 20 : ℝ) 0 j • sliceCLM p j f₀) =
      witnessExpMat (1 / 20 : ℝ) 0 1 • witnessBaseOne p := by
    dsimp only [f₀]; simp_rw [sliceCLM_embedSliceCLM_apply]
    exact Finset.sum_eq_single 1 (fun j _ hj1 ↦ by simp [hj1])
      (fun h1 ↦ False.elim (h1 (Finset.mem_univ 1))) |>.trans (by simp)
  rw [hsum_eq] at hsl0
  let u : ℝ := Real.exp (-(1 / 20 : ℝ))
  let w : ℝ := (1 / 3 : ℝ) * u - (1 / 2 : ℝ) * u ^ 2 + (1 / 6 : ℝ) * u ^ 10
  have hw_eq : witnessExpMat (1 / 20 : ℝ) 0 1 = (w : ℂ) := by
    rw [witnessExpMat_entry_eq_ofReal]; congr 1
    have hu1 : Real.exp (-(1 / 20 : ℝ)) = u := rfl
    have hu2 : Real.exp (-2 * (1 / 20 : ℝ)) = u ^ 2 := by
      dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hu10 : Real.exp (-10 * (1 / 20 : ℝ)) = u ^ 10 := by
      dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hu1, hu2, hu10]; simp only [vec2R, vec3R, w]; ring
  have hw_neg : w < 0 := by
    have hu_pos : 0 < u := Real.exp_pos _
    have hu_lt1 : u < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hu_ge : (19 / 20 : ℝ) ≤ u := by linarith [Real.add_one_le_exp (-(1 / 20 : ℝ))]
    have hfac : w = (u / 6) * ((1 - u) *
        (2 - (u + u ^ 2 + u ^ 3 + u ^ 4 + u ^ 5 + u ^ 6 + u ^ 7 + u ^ 8))) := by dsimp [w]; ring
    have hu2_ge := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 19 / 20) hu_ge 2
    have hu3_ge := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 19 / 20) hu_ge 3
    have hu4 : 0 ≤ u ^ 4 + u ^ 5 + u ^ 6 + u ^ 7 + u ^ 8 := by positivity
    rw [hfac]
    exact mul_neg_of_pos_of_neg (by positivity)
      (mul_neg_of_pos_of_neg (by linarith) (by linarith))
  rw [hw_eq, ← Lp.coeFn_nonneg] at hsl0
  have hae_false : ∀ᵐ x ∂witnessBaseMeasure, False := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hsl0,
      (ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_smul (w : ℂ) (witnessBaseOne p)),
      (ae_restrict_iff' measurableSet_Icc).mp (coeFn_witnessBaseOne p)]
      with x hx_nn hx_sm hx_ind hmem
    have hval := hx_nn hmem
    rw [Pi.zero_apply, hx_sm hmem, Pi.smul_apply, hx_ind hmem, Set.indicator_of_mem hmem,
      smul_eq_mul, mul_one, Complex.zero_le_real] at hval
    linarith
  rw [ae_iff] at hae_false
  simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ,
    Real.volume_Icc] at hae_false
  norm_num at hae_false

/-- The complex spectral bound of the generator of `witnessSemigroup p` is $-1$. -/
theorem complexSpectralBound_witnessSemigroup (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    TauCeti.Semigroups.complexSpectralBound
      ((witnessSemigroup p).complexGenerator (witnessSemigroup_isComplexLinear p)) = -1 := by
  let A_ℂ := matrixLiftAlgHom p witnessGenMat
  rw [witnessSemigroup_complexGenerator_eq p, TauCeti.Semigroups.complexSpectralBound_def,
    ContinuousLinearMap.spectrum_toPMap_top]
  obtain ⟨h11, -, -, -, h21, -, h31, -, -, hsum1⟩ := projMat_idempotent_orthog
  have hneg1_mem : (-1 : ℂ) ∈ _root_.spectrum ℂ A_ℂ := by
    rw [← ContinuousLinearMap.spectrum_toPMap_top, LinearPMap.mem_spectrum_iff]; intro hres
    let g₀ := witnessBaseOne p
    let v₁ := matrixLiftAlgHom p projMat1 ((3 : ℂ) • embedSliceCLM p 0 g₀)
    have hv₁_ne : v₁ ≠ 0 := fun hv0 ↦ by
      have hsl : sliceCLM p 0 v₁ = g₀ := by
        dsimp [v₁]; rw [sliceCLM_matrixLiftAlgHom, Fin.sum_univ_three]
        simp only [map_smul, sliceCLM_embedSliceCLM_apply, ↓reduceIte, Fin.reduceEq,
          projMat1, Matrix.of_apply, smul_zero, add_zero, smul_smul]; norm_num
      rw [hv0, map_zero] at hsl; exact witnessBaseOne_ne_zero p hsl.symm
    have hAv₁ : A_ℂ v₁ = (-1 : ℂ) • v₁ := by
      have hp1 : matrixLiftAlgHom p projMat1 v₁ = v₁ := by
        dsimp [v₁]; rw [← mul_apply_eq_comp, ← map_mul, h11]
      have hp2 : matrixLiftAlgHom p projMat2 v₁ = 0 := by
        dsimp [v₁]; rw [← mul_apply_eq_comp, ← map_mul, h21, map_zero, zero_apply]
      have hp3 : matrixLiftAlgHom p projMat3 v₁ = 0 := by
        dsimp [v₁]; rw [← mul_apply_eq_comp, ← map_mul, h31, map_zero, zero_apply]
      dsimp only [A_ℂ, witnessGenMat]; rw [matrixLiftAlgHom_witnessLinComb]; simp [hp1, hp2, hp3]
    exact hv₁_ne (congrArg Subtype.val
      (LinearPMap.eq_zero_of_apply_eq_smul hres ⟨v₁, Submodule.mem_top⟩ hAv₁))
  have hspec_sub (z : ℂ) (hz : z ∈ _root_.spectrum ℂ A_ℂ) : z = -1 ∨ z = -2 ∨ z = -10 := by
    by_contra! hne; rcases hne with ⟨hne1, hne2, hne10⟩
    have hz1 : z + 1 ≠ 0 := fun h ↦ hne1 (by linear_combination h)
    have hz2 : z + 2 ≠ 0 := fun h ↦ hne2 (by linear_combination h)
    have hz10 : z + 10 ≠ 0 := fun h ↦ hne10 (by linear_combination h)
    let M_shift := witnessLinComb (z + 1) (z + 2) (z + 10)
    let M_inv := witnessLinComb (z + 1)⁻¹ (z + 2)⁻¹ (z + 10)⁻¹
    have hmul_r : M_shift * M_inv = 1 := by
      dsimp only [M_shift, M_inv]; rw [witnessLinComb_mul, mul_inv_cancel₀ hz1,
        mul_inv_cancel₀ hz2, mul_inv_cancel₀ hz10]
      simpa only [witnessLinComb, one_smul] using hsum1
    have hmul_l : M_inv * M_shift = 1 := by
      dsimp only [M_shift, M_inv]; rw [witnessLinComb_mul, inv_mul_cancel₀ hz1,
        inv_mul_cancel₀ hz2, inv_mul_cancel₀ hz10]
      simpa only [witnessLinComb, one_smul] using hsum1
    have hshift_eq : algebraMap ℂ _ z - A_ℂ = matrixLiftAlgHom p M_shift := by
      have hz_id : algebraMap ℂ (Lp ℂ p witnessMeasure →L[ℂ] Lp ℂ p witnessMeasure) z =
          matrixLiftAlgHom p (z • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
        rw [Algebra.algebraMap_eq_smul_one, AlgHom.map_smul_of_tower, map_one]
      rw [hz_id, ← map_sub]; congr 1; rw [← hsum1]; ext i j
      simp only [witnessGenMat, M_shift, witnessLinComb, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]; ring
    exact hz (spectrum.mem_resolventSet_of_left_right_inverse
      (by rw [hshift_eq, ← map_mul, hmul_r, map_one])
      (by rw [hshift_eq, ← map_mul, hmul_l, map_one]))
  refine le_antisymm ?_ ?_
  · rw [sSup_le_iff]; rintro _ ⟨z, hz, rfl⟩
    change (z.re : EReal) ≤ ((-1 : ℝ) : EReal); rw [EReal.coe_le_coe_iff]
    rcases hspec_sub z hz with rfl | rfl | rfl <;> norm_num
  · have hmem : ((-1 : ℝ) : EReal) ∈ (fun z : ℂ ↦ (z.re : EReal)) '' _root_.spectrum ℂ A_ℂ :=
      ⟨-1, hneg1_mem, by simp⟩
    simpa using le_sSup hmem

/-- The uniform growth bound of `witnessSemigroup p` ($1 < p < \infty$) is $-1$. -/
theorem growthBound_witnessSemigroup {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤) :
    (witnessSemigroup p).growthBound = -1 :=
  (growthBound_eq_complexSpectralBound_lp hp1 hptop (witnessSemigroup p)
    (witnessSemigroup_isComplexLinear p)
    (witnessSemigroup_isIndividuallyEventuallyPositive p)).trans
    (complexSpectralBound_witnessSemigroup p)

/-- Summary theorem certifying that for every $1 < p < \infty$, `witnessSemigroup p` on the
infinite-dimensional space `Lp ℂ p witnessMeasure` satisfies all hypotheses of
`growthBound_eq_complexSpectralBound_lp`, is strictly non-positive at small positive times, and has
matching negative growth and spectral bounds $\omega_0(T) = s(A) = -1$. -/
theorem witnessSemigroup_summary {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤) :
    ¬ FiniteDimensional ℂ (Lp ℂ p witnessMeasure) ∧
    (witnessSemigroup p).IsComplexLinear ∧
    IsIndividuallyEventuallyPositive (witnessSemigroup p) ∧
    (∃ t : ℝ≥0, 0 < t ∧ ∃ f : Lp ℂ p witnessMeasure, 0 ≤ f ∧ ¬ (0 ≤ witnessSemigroup p t f)) ∧
    (witnessSemigroup p).growthBound = -1 ∧
    TauCeti.Semigroups.complexSpectralBound
      ((witnessSemigroup p).complexGenerator (witnessSemigroup_isComplexLinear p)) = -1 :=
  ⟨not_finiteDimensional_witnessLp p, witnessSemigroup_isComplexLinear p,
    witnessSemigroup_isIndividuallyEventuallyPositive p, witnessSemigroup_not_positive p,
    growthBound_witnessSemigroup hp1 hptop, complexSpectralBound_witnessSemigroup p⟩

end WitnessConstruction

end Papers.arxiv_2608_15038

end
