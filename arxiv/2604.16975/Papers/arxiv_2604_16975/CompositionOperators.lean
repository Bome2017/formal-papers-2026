module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yahya Saleh,
"Convergence theory for Hermite approximations under adaptive coordinate transformations",
arXiv:2604.16975 (v1), https://arxiv.org/abs/2604.16975. Original paper copyright (c) 2026
Yahya Saleh, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import PaperLib.Analysis.OrthogonalPolynomials.Hermite
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
public import TauCeti.MeasureTheory.Function.Lp.Precomposition

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.WeightL2Isometry
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Hermite Background and Unweighted Composition Operators `C_g`

This module formalizes the Hermite function preliminaries, induced Hermite sequences on open
subsets `Ω ⊆ ℝ`, and bounded/invertible unweighted composition operators `C_g : L²(ℝ) → L²(Ω)`
from `arXiv:2604.16975v1`.

## Main declarations

* `hermiteFunction_eq_physicistsHermite`, `hermiteFunction_harmonicOscillator_ode`:
  physicists' Hermite representation and quantum harmonic oscillator eigenvalue equation.
* `inducedHermiteFun`, `inducedHermiteLp`, `inducedHermiteDualAbs`, `inducedHermiteDualSigned`,
  `inducedHermiteDualAbsLp`, `inducedHermiteDualSignedLp`:
  induced Hermite functions and absolute/signed dual families in `L²(Ω)`.
* `compLpCLM`, `compLpCLE`, `compLpCLEUniv`, `compLpCLEUniv_symm_eq`:
  bounded and invertible composition operators `C_g`, together with the whole-line inverse law
  `C_g⁻¹ = C_{g⁻¹}`.

## Source correspondence

From `Schwartz.tex` (`arXiv:2604.16975v1`):

* `\label{sec:preliminaries}`, `\label{Eq:HO}`: `hermiteFunction_eq_physicistsHermite`,
  `hermiteFunction_harmonicOscillator_ode`.
* `\label{eq:induced_Riesz}`: `inducedHermiteFun`, `inducedHermiteLp`, `inducedHermiteDualAbs`,
  `inducedHermiteDualSigned`.
* `\label{app:error_comp}`, `\label{thm:props_Cg}`: `compLpCLM`, `compLpCLE`, `compLpCLEUniv`,
  `compLpCLEUniv_symm_eq`.
-/

public section

namespace Papers.arxiv_2604_16975

open Filter MeasureTheory Polynomial Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Hermite Functions and the Quantum Harmonic Oscillator -/

section HermiteBackground

/-- Physicists' Hermite polynomial `H_n(x) = (√2)^n He_n(√2 x)` over `ℝ`. -/
noncomputable def physicistsHermite (n : ℕ) : Polynomial ℝ :=
  Polynomial.C ((Real.sqrt 2) ^ n) *
    ((Polynomial.hermite n).map (algebraMap ℤ ℝ)).comp
      (Polynomial.C (Real.sqrt 2) * Polynomial.X)

/-- Evaluation of `physicistsHermite n` in terms of Mathlib's probabilists' Hermite
polynomial `Polynomial.hermite n`: `H_n(x) = (√2)^n He_n(√2 x)`. -/
theorem aeval_physicistsHermite_eq_hermite_real (n : ℕ) (x : ℝ) :
    Polynomial.aeval x (physicistsHermite n) =
      (Real.sqrt 2) ^ n * Polynomial.aeval (Real.sqrt 2 * x) (Polynomial.hermite n) := by
  simp only [physicistsHermite, Polynomial.aeval_def, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_comp, Polynomial.eval₂_X, Polynomial.eval₂_map,
    Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_comp]

/-- Explicit representation of `TauCeti.hermiteFunction` in terms of `physicistsHermite`:
`h_n(x) = (√(2^n n! √π))⁻¹ H_n(x) exp(-x² / 2)`. -/
theorem hermiteFunction_eq_physicistsHermite (n : ℕ) (x : ℝ) :
    TauCeti.hermiteFunction n x =
      (Real.sqrt (2 ^ n * (n.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
        Polynomial.aeval x (physicistsHermite n) * Real.exp (-(x ^ 2 / 2)) := by
  rw [TauCeti.hermiteFunction_def, aeval_physicistsHermite_eq_hermite_real,
    mul_comm (Real.sqrt 2) x]
  have hsqrt_pow : Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
    induction n with
    | zero => simp
    | succ m ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  have hnorm : Real.sqrt (2 ^ n * (n.factorial : ℝ) * Real.sqrt Real.pi) =
      (Real.sqrt 2) ^ n * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) := by
    rw [mul_assoc, Real.sqrt_mul (by positivity), hsqrt_pow]
  have hs2 : (Real.sqrt 2) ^ n ≠ 0 := pow_ne_zero n (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hfac : Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) ≠ 0 :=
    TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero n
  rw [hnorm]; field_simp

/-- Quantum harmonic oscillator eigenvalue equation for `TauCeti.hermiteFunction`:
`-(1/2) h_n''(x) + (1/2) x² h_n(x) = (n + 1/2) h_n(x)`. -/
theorem hermiteFunction_harmonicOscillator_ode (n : ℕ) (x : ℝ) :
    -(1 / 2 : ℝ) * deriv (deriv (TauCeti.hermiteFunction n)) x +
        (1 / 2 : ℝ) * x ^ 2 * TauCeti.hermiteFunction n x =
      ((n : ℝ) + 1 / 2) * TauCeti.hermiteFunction n x := by
  rw [TauCeti.deriv_deriv_hermiteFunction]; ring

end HermiteBackground

/-! ### 2. Induced Hermite Sequences and Unweighted Composition Operators -/

section InducedDefs

private lemma measurable_abs_deriv (g : ℝ → ℝ) : Measurable (fun x ↦ |deriv g x|) :=
  continuous_abs.measurable.comp (measurable_deriv g)

/-- Pointwise induced Hermite function `φ_n(x) = h_n(g(x))` associated with `g : ℝ → ℝ`. -/
noncomputable def inducedHermiteFun (g : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  TauCeti.hermiteFunction n (g x)

/-- Definitional equation for `MeasureTheory.inducedHermiteFun`. -/
theorem inducedHermiteFun_def (g : ℝ → ℝ) :
    inducedHermiteFun g = fun n x ↦ TauCeti.hermiteFunction n (g x) := by rfl

@[simp, grind =]
theorem inducedHermiteFun_apply (g : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    inducedHermiteFun g n x = TauCeti.hermiteFunction n (g x) := by rfl

/-- Bundled `L²(Ω)` class of the `n`-th induced Hermite function `φ_n = h_n ∘ g`. -/
noncomputable def inducedHermiteLp (Ω : Set ℝ) (g : ℝ → ℝ)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω)) (n : ℕ) :
    Lp ℝ 2 (volume.restrict Ω) := (hmem n).toLp (inducedHermiteFun g n)

/-- Definitional equation for `MeasureTheory.inducedHermiteLp`. -/
theorem inducedHermiteLp_def (Ω : Set ℝ) (g : ℝ → ℝ)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω)) (n : ℕ) :
    inducedHermiteLp Ω g hmem n = (hmem n).toLp (inducedHermiteFun g n) := by rfl

/-- Almost-everywhere pointwise representative of `inducedHermiteLp`. -/
theorem coeFn_inducedHermiteLp (Ω : Set ℝ) (g : ℝ → ℝ)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω)) (n : ℕ) :
    ⇑(inducedHermiteLp Ω g hmem n) =ᵐ[volume.restrict Ω] inducedHermiteFun g n :=
  (hmem n).coeFn_toLp

/-- Pointwise absolute-Jacobian dual function `h_n(g(x)) * |g'(x)|`. -/
noncomputable def inducedHermiteDualAbs (g : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  TauCeti.hermiteFunction n (g x) * |deriv g x|

/-- Definitional equation for `MeasureTheory.inducedHermiteDualAbs`. -/
theorem inducedHermiteDualAbs_def (g : ℝ → ℝ) :
    inducedHermiteDualAbs g = fun n x ↦ TauCeti.hermiteFunction n (g x) * |deriv g x| := by rfl

@[simp, grind =]
theorem inducedHermiteDualAbs_apply (g : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    inducedHermiteDualAbs g n x = TauCeti.hermiteFunction n (g x) * |deriv g x| := by rfl

/-- Pointwise signed-Jacobian dual function `h_n(g(x)) * g'(x)`. -/
noncomputable def inducedHermiteDualSigned (g : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  TauCeti.hermiteFunction n (g x) * deriv g x

/-- Definitional equation for `MeasureTheory.inducedHermiteDualSigned`. -/
theorem inducedHermiteDualSigned_def (g : ℝ → ℝ) :
    inducedHermiteDualSigned g = fun n x ↦ TauCeti.hermiteFunction n (g x) * deriv g x := by rfl

@[simp, grind =]
theorem inducedHermiteDualSigned_apply (g : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    inducedHermiteDualSigned g n x = TauCeti.hermiteFunction n (g x) * deriv g x := by rfl

/-- Bundled `L²(Ω)` class of `inducedHermiteDualAbs g n`. -/
noncomputable def inducedHermiteDualAbsLp (Ω : Set ℝ) (g : ℝ → ℝ)
    (hmem : ∀ n, MemLp (inducedHermiteDualAbs g n) 2 (volume.restrict Ω)) (n : ℕ) :
    Lp ℝ 2 (volume.restrict Ω) := (hmem n).toLp (inducedHermiteDualAbs g n)

/-- Definitional equation for `MeasureTheory.inducedHermiteDualAbsLp`. -/
theorem inducedHermiteDualAbsLp_def (Ω : Set ℝ) (g : ℝ → ℝ)
    (hmem : ∀ n, MemLp (inducedHermiteDualAbs g n) 2 (volume.restrict Ω)) (n : ℕ) :
    inducedHermiteDualAbsLp Ω g hmem n = (hmem n).toLp (inducedHermiteDualAbs g n) := by rfl

/-- Almost-everywhere pointwise representative of `inducedHermiteDualAbsLp`. -/
theorem coeFn_inducedHermiteDualAbsLp (Ω : Set ℝ) (g : ℝ → ℝ)
    (hmem : ∀ n, MemLp (inducedHermiteDualAbs g n) 2 (volume.restrict Ω)) (n : ℕ) :
    ⇑(inducedHermiteDualAbsLp Ω g hmem n) =ᵐ[volume.restrict Ω] inducedHermiteDualAbs g n :=
  (hmem n).coeFn_toLp

/-- Bundled `L²(Ω)` class of `inducedHermiteDualSigned g n`. -/
noncomputable def inducedHermiteDualSignedLp (Ω : Set ℝ) (g : ℝ → ℝ)
    (hmem : ∀ n, MemLp (inducedHermiteDualSigned g n) 2 (volume.restrict Ω)) (n : ℕ) :
    Lp ℝ 2 (volume.restrict Ω) := (hmem n).toLp (inducedHermiteDualSigned g n)

/-- Definitional equation for `MeasureTheory.inducedHermiteDualSignedLp`. -/
theorem inducedHermiteDualSignedLp_def (Ω : Set ℝ) (g : ℝ → ℝ)
    (hmem : ∀ n, MemLp (inducedHermiteDualSigned g n) 2 (volume.restrict Ω)) (n : ℕ) :
    inducedHermiteDualSignedLp Ω g hmem n = (hmem n).toLp (inducedHermiteDualSigned g n) := by rfl

/-- Almost-everywhere pointwise representative of `inducedHermiteDualSignedLp`. -/
theorem coeFn_inducedHermiteDualSignedLp (Ω : Set ℝ) (g : ℝ → ℝ)
    (hmem : ∀ n, MemLp (inducedHermiteDualSigned g n) 2 (volume.restrict Ω)) (n : ℕ) :
    ⇑(inducedHermiteDualSignedLp Ω g hmem n) =ᵐ[volume.restrict Ω] inducedHermiteDualSigned g n :=
  (hmem n).coeFn_toLp

/-- When `φ_n = h_n ∘ g ∈ L²(Ω)` and `|g'| ≤ K` a.e. on `Ω`, `inducedHermiteDualAbs g n ∈ L²(Ω)`. -/
theorem memLp_inducedHermiteDualAbs {Ω : Set ℝ} {g : ℝ → ℝ} {K : ℝ}
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω))
    (hK : ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ K) (n : ℕ) :
    MemLp (inducedHermiteDualAbs g n) 2 (volume.restrict Ω) := by
  have hm : AEStronglyMeasurable (inducedHermiteDualAbs g n) (volume.restrict Ω) :=
    (hmem n).aestronglyMeasurable.mul (measurable_abs_deriv g).aestronglyMeasurable
  rw [memLp_iff]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm (c := max K 0) ?_ 2).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hmem n).eLpNorm_lt_top)
  filter_upwards [hK] with x hx
  rw [inducedHermiteDualAbs_apply, ← inducedHermiteFun_apply, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left K 0)) (abs_nonneg _)

/-- When `φ_n = h_n ∘ g ∈ L²(Ω)` and `|g'| ≤ K` a.e. on `Ω`,
`inducedHermiteDualSigned g n ∈ L²(Ω)`. -/
theorem memLp_inducedHermiteDualSigned {Ω : Set ℝ} {g : ℝ → ℝ} {K : ℝ}
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω))
    (hK : ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ K) (n : ℕ) :
    MemLp (inducedHermiteDualSigned g n) 2 (volume.restrict Ω) := by
  have hm : AEStronglyMeasurable (inducedHermiteDualSigned g n) (volume.restrict Ω) :=
    (hmem n).aestronglyMeasurable.mul (measurable_deriv g).aestronglyMeasurable
  rw [memLp_iff]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm (c := max K 0) ?_ 2).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hmem n).eLpNorm_lt_top)
  filter_upwards [hK] with x hx
  rw [inducedHermiteDualSigned_apply, ← inducedHermiteFun_apply, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left K 0)) (abs_nonneg _)

/-- Under `0 ≤ deriv g` a.e. on `Ω`, the absolute and signed dual `L²(Ω)` vectors agree. -/
theorem inducedHermiteDualAbsLp_eq_signed {Ω : Set ℝ} {g : ℝ → ℝ}
    (hmemAbs : ∀ n, MemLp (inducedHermiteDualAbs g n) 2 (volume.restrict Ω))
    (hmemSig : ∀ n, MemLp (inducedHermiteDualSigned g n) 2 (volume.restrict Ω))
    (hnn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ deriv g x) (n : ℕ) :
    inducedHermiteDualAbsLp Ω g hmemAbs n = inducedHermiteDualSignedLp Ω g hmemSig n := by
  refine Lp.ext ?_
  filter_upwards [coeFn_inducedHermiteDualAbsLp Ω g hmemAbs n,
    coeFn_inducedHermiteDualSignedLp Ω g hmemSig n, hnn] with x h1 h2 hx
  rw [h1, h2, inducedHermiteDualAbs_apply, inducedHermiteDualSigned_apply, abs_of_nonneg hx]

end InducedDefs

section CompOperators

private noncomputable def piecewiseZero (Ω : Set ℝ) (g : ℝ → ℝ) : ℝ → ℝ := by
  classical exact Ω.piecewise g 0

private lemma measurable_piecewiseZero {Ω : Set ℝ} {g : ℝ → ℝ} (hΩ : IsOpen Ω)
    (hg : DifferentiableOn ℝ g Ω) : Measurable (piecewiseZero Ω g) := by
  classical exact hg.continuousOn.measurable_piecewise continuous_zero.continuousOn hΩ.measurableSet

private lemma piecewiseZero_apply_of_mem {Ω : Set ℝ} (g : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ω) :
    piecewiseZero Ω g x = g x := by
  classical exact Set.piecewise_eq_of_mem _ _ _ hx

private lemma hasDerivAt_of_differentiableOn_isOpen {Ω : Set ℝ} {g : ℝ → ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) {x : ℝ} (hx : x ∈ Ω) :
    HasDerivAt g (deriv g x) x := ((hg x hx).differentiableAt (hΩ.mem_nhds hx)).hasDerivAt

private lemma volume_diff_ae_eq_zero {Ω : Set ℝ} {P : ℝ → Prop} (hΩ : IsOpen Ω)
    (hP : ∀ᵐ x ∂volume.restrict Ω, P x) : volume (Ω \ {x ∈ Ω | P x}) = 0 := by
  rw [ae_restrict_iff' hΩ.measurableSet, ae_iff] at hP
  exact measure_mono_null (show Ω \ {x ∈ Ω | P x} ⊆ {x | ¬(x ∈ Ω → P x)} from
    fun x hx h ↦ hx.2 ⟨hx.1, h hx.1⟩) hP

private lemma map_piecewiseZero_le_smul_volume {Ω : Set ℝ} {g : ℝ → ℝ} {k : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|) :
    (volume.restrict Ω).map (piecewiseZero Ω g) ≤ (ENNReal.ofReal k)⁻¹ • volume := by
  have hgm := measurable_piecewiseZero hΩ hg
  set s : Set ℝ := {x ∈ Ω | k ≤ |deriv g x|}
  have hs_meas : MeasurableSet s :=
    hΩ.measurableSet.inter (measurableSet_le measurable_const (measurable_abs_deriv g))
  have hs_ae : s =ᵐ[volume] Ω := ae_eq_set.mpr
    ⟨measure_mono_null (fun x hx ↦ (hx.2 hx.1.1).elim) measure_empty,
      volume_diff_ae_eq_zero hΩ hk⟩
  refine Measure.le_iff.mpr fun t ht ↦ ?_
  rw [Measure.map_apply hgm ht, Measure.restrict_congr_set hs_ae.symm,
    Measure.restrict_apply (hgm ht), _root_.smul_apply, smul_eq_mul]
  have hpre : piecewiseZero Ω g ⁻¹' t ∩ s = g ⁻¹' t ∩ s := by
    ext x; simp only [mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rwa [piecewiseZero_apply_of_mem g h2.1] at h1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by rwa [piecewiseZero_apply_of_mem g h2.1], h2⟩⟩
  rw [hpre]
  set E : Set ℝ := g ⁻¹' t ∩ s
  have hE_sub : E ⊆ Ω := fun _ hx ↦ hx.2.1
  have hE_meas : MeasurableSet E := hpre ▸ (hgm ht).inter hs_meas
  have hcov : volume (g '' E) = ∫⁻ x in E, ENNReal.ofReal |deriv g x| := by
    simpa using lintegral_image_eq_lintegral_abs_deriv_mul hE_meas
      (fun x hx ↦ (hasDerivAt_of_differentiableOn_isOpen hΩ hg (hE_sub hx)).hasDerivWithinAt)
      (hinj.mono hE_sub) 1
  have hle1 : ENNReal.ofReal k * volume E ≤ volume (g '' E) := by
    rw [hcov, ← setLIntegral_const]
    exact setLIntegral_mono (measurable_abs_deriv g).ennreal_ofReal fun _ hx ↦
      ENNReal.ofReal_le_ofReal hx.2.2
  exact (ENNReal.mul_le_iff_le_inv (ENNReal.ofReal_pos.mpr hk0).ne'
    ENNReal.ofReal_ne_top).mp (hle1.trans (measure_mono (image_subset_iff.mpr fun _ hx ↦ hx.1)))

private lemma inv_rpow_half_toReal {k : ℝ} (hk0 : 0 < k) :
    (((ENNReal.ofReal k)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal).toReal : ℝ) = k ^ (-1 / 2 : ℝ) := by
  have hhalf : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
  rw [hhalf, ← ENNReal.toReal_rpow, ENNReal.toReal_inv, ENNReal.toReal_ofReal hk0.le,
    Real.inv_rpow hk0.le, ← Real.rpow_neg hk0.le]; ring_nf

/-- Bounded composition operator `C_g : L²(ℝ) →L[ℝ] L²(Ω)` sending `u` to `u ∘ g`, defined when
`Ω` is open and `g` is differentiable and injective on `Ω` with `k ≤ |g'|` a.e. (`k > 0`). -/
noncomputable def compLpCLM {Ω : Set ℝ} {g : ℝ → ℝ} {k : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  Lp.compOfMapLeSmul ℝ (measurable_piecewiseZero hΩ hg)
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hk0).ne')
    (map_piecewiseZero_le_smul_volume hΩ hg hinj hk0 hk)

/-- Almost-everywhere evaluation of `compLpCLM`: `(C_g u)(x) = u(g(x))` for a.e. `x ∈ Ω`. -/
theorem coeFn_compLpCLM {Ω : Set ℝ} {g : ℝ → ℝ} {k : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|)
    (u : Lp ℝ 2 (volume : Measure ℝ)) :
    ⇑(compLpCLM hΩ hg hinj hk0 hk u) =ᵐ[volume.restrict Ω] fun x ↦ u (g x) := by
  filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) (measurable_piecewiseZero hΩ hg)
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hk0).ne')
    (map_piecewiseZero_le_smul_volume hΩ hg hinj hk0 hk) u,
    ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
  exact hx.trans (by simp [piecewiseZero_apply_of_mem g hxΩ])

/-- Operator norm bound `‖C_g‖ ≤ k ^ (-1 / 2)` for `compLpCLM`. -/
theorem norm_compLpCLM_le {Ω : Set ℝ} {g : ℝ → ℝ} {k : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|) :
    ‖compLpCLM hΩ hg hinj hk0 hk‖ ≤ k ^ (-1 / 2 : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have h := Lp.norm_compOfMapLeSmul_le (𝕜 := ℝ) (measurable_piecewiseZero hΩ hg)
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hk0).ne')
    (map_piecewiseZero_le_smul_volume hΩ hg hinj hk0 hk) u
  rwa [inv_rpow_half_toReal hk0] at h

/-- When `g` is differentiable and injective on open `Ω` with `k ≤ |g'|` a.e. (`k > 0`),
every induced Hermite function `φ_n = h_n ∘ g` lies in `L²(Ω)`. -/
theorem memLp_inducedHermiteFun {Ω : Set ℝ} {g : ℝ → ℝ} {k : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|) (n : ℕ) :
    MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω) := by
  have hqmp : QuasiMeasurePreserving (piecewiseZero Ω g) (volume.restrict Ω) volume :=
    QuasiMeasurePreserving.of_map_le_smul (measurable_piecewiseZero hΩ hg)
      (map_piecewiseZero_le_smul_volume hΩ hg hinj hk0 hk)
  refine (Lp.memLp (compLpCLM hΩ hg hinj hk0 hk (TauCeti.hermiteFunctionLp ℝ n))).ae_eq ?_
  filter_upwards [coeFn_compLpCLM hΩ hg hinj hk0 hk (TauCeti.hermiteFunctionLp ℝ n),
    hqmp.ae_eq_comp (TauCeti.coeFn_hermiteFunctionLp_real n),
    ae_restrict_mem hΩ.measurableSet] with x h1 h2 hxΩ
  rw [h1]; exact (by simpa [piecewiseZero_apply_of_mem g hxΩ] using h2 :
    (TauCeti.hermiteFunctionLp ℝ n : ℝ → ℝ) (g x) = TauCeti.hermiteFunction n (g x))

/-- `compLpCLM` maps `TauCeti.hermiteFunctionLp ℝ n` to `inducedHermiteLp Ω g hmem n`. -/
theorem compLpCLM_hermiteFunctionLp {Ω : Set ℝ} {g : ℝ → ℝ} {k : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω) :=
      memLp_inducedHermiteFun hΩ hg hinj hk0 hk) (n : ℕ) :
    compLpCLM hΩ hg hinj hk0 hk (TauCeti.hermiteFunctionLp ℝ n) =
      inducedHermiteLp Ω g hmem n := by
  have hqmp : QuasiMeasurePreserving (piecewiseZero Ω g) (volume.restrict Ω) volume :=
    QuasiMeasurePreserving.of_map_le_smul (measurable_piecewiseZero hΩ hg)
      (map_piecewiseZero_le_smul_volume hΩ hg hinj hk0 hk)
  refine Lp.ext ?_
  filter_upwards [coeFn_compLpCLM hΩ hg hinj hk0 hk (TauCeti.hermiteFunctionLp ℝ n),
    hqmp.ae_eq_comp (TauCeti.coeFn_hermiteFunctionLp_real n),
    coeFn_inducedHermiteLp Ω g hmem n, ae_restrict_mem hΩ.measurableSet] with x h1 h2 h3 hxΩ
  rw [h1, h3, inducedHermiteFun_apply]; simpa [piecewiseZero_apply_of_mem g hxΩ] using h2

private noncomputable def invPiecewise (Ω : Set ℝ) (g : ℝ → ℝ) : ℝ → ℝ := by
  classical exact (g '' Ω).piecewise (Function.invFunOn g Ω) 0

private lemma measurableSet_image_of_isOpen_continuousOn {Ω : Set ℝ} {g : ℝ → ℝ}
    (hΩ : IsOpen Ω) (hg : ContinuousOn g Ω) : MeasurableSet (g '' Ω) := by
  have : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  obtain ⟨K, hK, hU⟩ :=
    (isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance).image_of_continuousOn hg
  exact hU ▸ MeasurableSet.iUnion fun n ↦ (hK n).isClosed.measurableSet

private lemma invFunOn_apply_image {Ω : Set ℝ} {g : ℝ → ℝ} (hinj : Set.InjOn g Ω)
    {x : ℝ} (hx : x ∈ Ω) : Function.invFunOn g Ω (g x) = x :=
  hinj (Function.invFunOn_apply_mem hx) hx (Function.invFunOn_apply_eq hx)

private lemma invPiecewise_apply_of_mem {Ω : Set ℝ} {g : ℝ → ℝ} {y : ℝ} (hy : y ∈ g '' Ω) :
    invPiecewise Ω g y = Function.invFunOn g Ω y := by
  classical exact Set.piecewise_eq_of_mem _ _ _ hy

private lemma measurable_invPiecewise {Ω : Set ℝ} {g : ℝ → ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω) :
    Measurable (invPiecewise Ω g) := by
  have himg := measurableSet_image_of_isOpen_continuousOn hΩ hg.continuousOn
  intro t ht
  have hsplit : invPiecewise Ω g ⁻¹' t =
      (g '' Ω ∩ Function.invFunOn g Ω ⁻¹' t) ∪ ((g '' Ω)ᶜ ∩ (0 : ℝ → ℝ) ⁻¹' t) := by
    ext y; classical by_cases hy : y ∈ g '' Ω <;> simp [invPiecewise, hy]
  rw [hsplit]
  refine MeasurableSet.union ?_ (himg.compl.inter (measurable_const ht))
  have heq : g '' Ω ∩ Function.invFunOn g Ω ⁻¹' t = g '' (Ω ∩ t) := by
    ext y; constructor
    · rintro ⟨⟨x, hxΩ, rfl⟩, hxt⟩
      rw [mem_preimage, invFunOn_apply_image hinj hxΩ] at hxt; exact ⟨x, ⟨hxΩ, hxt⟩, rfl⟩
    · rintro ⟨x, ⟨hxΩ, hxt⟩, rfl⟩
      exact ⟨⟨x, hxΩ, rfl⟩, by simpa [invFunOn_apply_image hinj hxΩ] using hxt⟩
  rw [heq]
  exact (hΩ.measurableSet.inter ht).image_of_continuousOn_injOn
    (hg.continuousOn.mono inter_subset_left) (hinj.mono inter_subset_left)

private lemma map_invPiecewise_le_smul_restrict {Ω : Set ℝ} {g : ℝ → ℝ} {K : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hK : ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ K)
    (hfull : volume (Set.univ \ g '' Ω) = 0) :
    volume.map (invPiecewise Ω g) ≤ ENNReal.ofReal K • volume.restrict Ω := by
  have hm := measurable_invPiecewise hΩ hg hinj
  set s : Set ℝ := {x ∈ Ω | |deriv g x| ≤ K}
  have hs_meas : MeasurableSet s :=
    hΩ.measurableSet.inter (measurableSet_le (measurable_abs_deriv g) measurable_const)
  have hs_null : volume (Ω \ s) = 0 := volume_diff_ae_eq_zero hΩ hK
  refine Measure.le_iff.mpr fun t ht ↦ ?_
  rw [Measure.map_apply hm ht, _root_.smul_apply, smul_eq_mul, Measure.restrict_apply ht]
  have hsub : invPiecewise Ω g ⁻¹' t ⊆
      (Set.univ \ g '' Ω) ∪ g '' (Ω \ s) ∪ g '' (t ∩ s) := by
    intro y hy
    by_cases hy_img : y ∈ g '' Ω
    · obtain ⟨x, hxΩ, rfl⟩ := hy_img
      rw [mem_preimage, invPiecewise_apply_of_mem ⟨x, hxΩ, rfl⟩,
        invFunOn_apply_image hinj hxΩ] at hy
      by_cases hxs : x ∈ s
      · exact Or.inr ⟨x, ⟨hy, hxs⟩, rfl⟩
      · exact Or.inl (Or.inr ⟨x, ⟨hxΩ, hxs⟩, rfl⟩)
    · exact Or.inl (Or.inl ⟨trivial, hy_img⟩)
  have himg_null : volume (g '' (Ω \ s)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hg.mono Set.sdiff_subset) hs_null
  have hcov : volume (g '' (t ∩ s)) = ∫⁻ x in t ∩ s, ENNReal.ofReal |deriv g x| := by
    simpa using lintegral_image_eq_lintegral_abs_deriv_mul (ht.inter hs_meas)
      (fun x hx ↦ (hasDerivAt_of_differentiableOn_isOpen hΩ hg hx.2.1).hasDerivWithinAt)
      (hinj.mono fun _ hx ↦ hx.2.1) 1
  calc volume (invPiecewise Ω g ⁻¹' t)
      ≤ volume ((Set.univ \ g '' Ω) ∪ g '' (Ω \ s) ∪ g '' (t ∩ s)) := measure_mono hsub
    _ ≤ volume (Set.univ \ g '' Ω) + volume (g '' (Ω \ s)) + volume (g '' (t ∩ s)) := by
        grw [measure_union_le, measure_union_le]
    _ = volume (g '' (t ∩ s)) := by simp [hfull, himg_null]
    _ ≤ ENNReal.ofReal K * volume (t ∩ s) := by
        rw [hcov, ← setLIntegral_const]
        exact setLIntegral_mono measurable_const fun _ hx ↦
          ENNReal.ofReal_le_ofReal hx.2.2
    _ ≤ ENNReal.ofReal K * volume (t ∩ Ω) := by
        gcongr; exact fun _ hx ↦ hx.1

private noncomputable def compInvLpCLM {Ω : Set ℝ} {g : ℝ → ℝ} {K : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hK : ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ K)
    (hfull : volume (Set.univ \ g '' Ω) = 0) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  Lp.compOfMapLeSmul ℝ (measurable_invPiecewise hΩ hg hinj) ENNReal.ofReal_ne_top
    (map_invPiecewise_le_smul_restrict hΩ hg hinj hK hfull)

private lemma ae_mem_image_of_compl_null {Ω : Set ℝ} {g : ℝ → ℝ}
    (hfull : volume (Set.univ \ g '' Ω) = 0) : ∀ᵐ y ∂volume, y ∈ g '' Ω := by
  rw [ae_iff, show {y : ℝ | y ∉ g '' Ω} = Set.univ \ g '' Ω by ext y; simp]; exact hfull

private lemma le_of_ae_deriv_bounds {Ω : Set ℝ} {g : ℝ → ℝ} {k K : ℝ}
    (hΩ : IsOpen Ω) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ K)
    (hfull : volume (Set.univ \ g '' Ω) = 0) : k ≤ K := by
  have hne : Ω.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; subst h; simp at hfull
  have hpos : 0 < (volume.restrict Ω) Set.univ := by
    rw [Measure.restrict_apply_univ]; exact hΩ.measure_pos volume hne
  obtain ⟨S, hS, hsub⟩ := (hk.and hK |>.mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2).exists_mem
  have hSne : S.Nonempty := nonempty_of_measure_ne_zero fun h0 ↦
    hpos.ne' (by rw [← Set.union_compl_self S]; exact measure_union_null h0 (mem_ae_iff.mp hS))
  exact hsub hSne.some hSne.some_mem

/-- Continuous linear isomorphism `C_g : L²(ℝ) ≃L[ℝ] L²(Ω)` induced by a differentiable injective
coordinate map `g` on open `Ω` with `k ≤ |g'| ≤ K` a.e. (`k > 0`) and `volume (ℝ \ g(Ω)) = 0`. -/
noncomputable def compLpCLE {Ω : Set ℝ} {g : ℝ → ℝ} {k K : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ K)
    (hfull : volume (Set.univ \ g '' Ω) = 0) :
    Lp ℝ 2 (volume : Measure ℝ) ≃L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  ContinuousLinearEquiv.equivOfInverse
    (compLpCLM hΩ hg hinj hk0 hk) (compInvLpCLM hΩ hg hinj hK hfull)
    (fun u ↦ by
      have hqmp : QuasiMeasurePreserving (invPiecewise Ω g) volume (volume.restrict Ω) :=
        QuasiMeasurePreserving.of_map_le_smul (measurable_invPiecewise hΩ hg hinj)
          (map_invPiecewise_le_smul_restrict hΩ hg hinj hK hfull)
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) (measurable_invPiecewise hΩ hg hinj)
        ENNReal.ofReal_ne_top (map_invPiecewise_le_smul_restrict hΩ hg hinj hK hfull)
        (compLpCLM hΩ hg hinj hk0 hk u),
        hqmp.ae_eq_comp (coeFn_compLpCLM hΩ hg hinj hk0 hk u),
        ae_mem_image_of_compl_null hfull] with y h1 h2 hy
      have hgi : g (invPiecewise Ω g y) = y := by
        rw [invPiecewise_apply_of_mem hy, Function.invFunOn_eq hy]
      exact h1.trans (h2.trans (by simp [hgi])))
    (fun f ↦ by
      have hqmp : QuasiMeasurePreserving (piecewiseZero Ω g) (volume.restrict Ω) volume :=
        QuasiMeasurePreserving.of_map_le_smul (measurable_piecewiseZero hΩ hg)
          (map_piecewiseZero_le_smul_volume hΩ hg hinj hk0 hk)
      refine Lp.ext ?_
      filter_upwards [coeFn_compLpCLM hΩ hg hinj hk0 hk (compInvLpCLM hΩ hg hinj hK hfull f),
        hqmp.ae_eq_comp (Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) (measurable_invPiecewise hΩ hg hinj)
          ENNReal.ofReal_ne_top (map_invPiecewise_le_smul_restrict hΩ hg hinj hK hfull) f),
        ae_restrict_mem hΩ.measurableSet] with x h1 h2 hxΩ
      rw [h1]
      have h2' : (compInvLpCLM hΩ hg hinj hK hfull f : ℝ → ℝ) (g x) =
          (f : ℝ → ℝ) (invPiecewise Ω g (g x)) := by
        change (Lp.compOfMapLeSmul ℝ _ _ _ f : ℝ → ℝ) (g x) = _
        simpa [piecewiseZero_apply_of_mem g hxΩ] using h2
      rw [h2', invPiecewise_apply_of_mem ⟨x, hxΩ, rfl⟩, invFunOn_apply_image hinj hxΩ])

/-- The forward continuous linear map of `compLpCLE` is `compLpCLM`. -/
@[simp]
theorem coe_compLpCLE {Ω : Set ℝ} {g : ℝ → ℝ} {k K : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ K)
    (hfull : volume (Set.univ \ g '' Ω) = 0) :
    (compLpCLE hΩ hg hinj hk0 hk hK hfull :
      Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)) =
      compLpCLM hΩ hg hinj hk0 hk := by ext1 u; rfl

/-- Almost-everywhere evaluation of `compLpCLE`: `(C_g u)(x) = u(g(x))` on `Ω`. -/
theorem coeFn_compLpCLE {Ω : Set ℝ} {g : ℝ → ℝ} {k K : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ K)
    (hfull : volume (Set.univ \ g '' Ω) = 0) (u : Lp ℝ 2 (volume : Measure ℝ)) :
    ⇑(compLpCLE hΩ hg hinj hk0 hk hK hfull u) =ᵐ[volume.restrict Ω] fun x ↦ u (g x) := by
  change ⇑(compLpCLM hΩ hg hinj hk0 hk u) =ᵐ[volume.restrict Ω] _
  exact coeFn_compLpCLM hΩ hg hinj hk0 hk u

/-- Almost-everywhere evaluation of `(compLpCLE ...).symm`: `(C_g⁻¹ f)(y) = f(invFunOn g Ω y)`. -/
theorem coeFn_compLpCLE_symm {Ω : Set ℝ} {g : ℝ → ℝ} {k K : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ K)
    (hfull : volume (Set.univ \ g '' Ω) = 0) (f : Lp ℝ 2 (volume.restrict Ω)) :
    ⇑((compLpCLE hΩ hg hinj hk0 hk hK hfull).symm f) =ᵐ[volume]
      fun y ↦ f (Function.invFunOn g Ω y) := by
  have h1 : ⇑((compLpCLE hΩ hg hinj hk0 hk hK hfull).symm f) =ᵐ[volume]
      fun y ↦ f (invPiecewise Ω g y) := by
    change ⇑(Lp.compOfMapLeSmul ℝ _ _ _ f) =ᵐ[volume] _
    exact Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) (measurable_invPiecewise hΩ hg hinj)
      ENNReal.ofReal_ne_top (map_invPiecewise_le_smul_restrict hΩ hg hinj hK hfull) f
  filter_upwards [h1, ae_mem_image_of_compl_null hfull] with y hy1 hy
  rw [hy1, invPiecewise_apply_of_mem hy]

/-- Operator norm bound `‖C_g⁻¹‖ ≤ K ^ (1 / 2)` for `(compLpCLE ...).symm`. -/
theorem norm_compLpCLE_symm_le {Ω : Set ℝ} {g : ℝ → ℝ} {k K : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ K)
    (hfull : volume (Set.univ \ g '' Ω) = 0) :
    ‖((compLpCLE hΩ hg hinj hk0 hk hK hfull).symm :
      Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))‖ ≤ K ^ (1 / 2 : ℝ) := by
  have hK0 : 0 < K := hk0.trans_le (le_of_ae_deriv_bounds hΩ hk hK hfull)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  have h : ‖((compLpCLE hΩ hg hinj hk0 hk hK hfull).symm :
      Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) f‖ ≤
      ((ENNReal.ofReal K) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal * ‖f‖ := by
    change ‖Lp.compOfMapLeSmul ℝ _ _ _ f‖ ≤ _
    exact Lp.norm_compOfMapLeSmul_le (𝕜 := ℝ) (measurable_invPiecewise hΩ hg hinj)
      ENNReal.ofReal_ne_top (map_invPiecewise_le_smul_restrict hΩ hg hinj hK hfull) f
  have hhalf : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
  rwa [hhalf, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hK0.le] at h

/-! #### Whole-line specialization (`Ω = ℝ`) and `C_g⁻¹ = C_{g⁻¹}` -/

private lemma dist_image_ge_of_injective_deriv_lower_bound {g : ℝ → ℝ} {k : ℝ}
    (hg : Differentiable ℝ g) (hinj : Function.Injective g)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume, k ≤ |deriv g x|) (a b : ℝ) (hab : a ≤ b) :
    k * (b - a) ≤ |g b - g a| := by
  rcases hg.continuous.strictMono_of_inj hinj with hmono | hanti
  · have hnn : ∀ x, 0 ≤ deriv g x := fun x ↦ (hg x).hasDerivAt.nonneg_of_monotone hmono.monotone
    have hvol : ∫⁻ x in Icc a b, ENNReal.ofReal (deriv g x) = volume (g '' Icc a b) :=
      lintegral_deriv_eq_volume_image_of_monotoneOn measurableSet_Icc
        (fun x _ ↦ (hg x).hasDerivAt.hasDerivWithinAt) (hmono.monotone.monotoneOn (Icc a b))
    rw [hg.continuous.continuousOn.image_Icc_of_monotoneOn hab
      (hmono.monotone.monotoneOn (Icc a b)), Real.volume_Icc] at hvol
    have hle : ENNReal.ofReal k * volume (Icc a b) ≤ ENNReal.ofReal (g b - g a) := by
      rw [← hvol, ← setLIntegral_const]
      refine setLIntegral_mono_ae (measurable_deriv g).ennreal_ofReal.aemeasurable ?_
      filter_upwards [hk] with x hx _
      rw [abs_of_nonneg (hnn x)] at hx; exact ENNReal.ofReal_le_ofReal hx
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul hk0.le] at hle
    have hsub : 0 ≤ g b - g a := sub_nonneg.mpr (hmono.monotone hab)
    rw [abs_of_nonneg hsub]; exact (ENNReal.ofReal_le_ofReal_iff hsub).mp hle
  · have hnp : ∀ x, deriv g x ≤ 0 := fun x ↦ (hg x).hasDerivAt.nonpos_of_antitone hanti.antitone
    have hvol : ∫⁻ x in Icc a b, ENNReal.ofReal (-deriv g x) = volume (g '' Icc a b) :=
      lintegral_deriv_eq_volume_image_of_antitoneOn measurableSet_Icc
        (fun x _ ↦ (hg x).hasDerivAt.hasDerivWithinAt) (hanti.antitone.antitoneOn (Icc a b))
    rw [hg.continuous.continuousOn.image_Icc_of_antitoneOn hab
      (hanti.antitone.antitoneOn (Icc a b)), Real.volume_Icc] at hvol
    have hle : ENNReal.ofReal k * volume (Icc a b) ≤ ENNReal.ofReal (g a - g b) := by
      rw [← hvol, ← setLIntegral_const]
      refine setLIntegral_mono_ae (measurable_deriv g).neg.ennreal_ofReal.aemeasurable ?_
      filter_upwards [hk] with x hx _
      rw [abs_of_nonpos (hnp x)] at hx; exact ENNReal.ofReal_le_ofReal hx
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul hk0.le] at hle
    have hsub : 0 ≤ g a - g b := sub_nonneg.mpr (hanti.antitone hab)
    rw [abs_sub_comm, abs_of_nonneg hsub]; exact (ENNReal.ofReal_le_ofReal_iff hsub).mp hle

/-- Every everywhere-differentiable injective map `g : ℝ → ℝ` with `k ≤ |g'|` a.e. (`k > 0`) is
automatically surjective onto `ℝ`. -/
theorem surjective_of_injective_deriv_lower_bound {g : ℝ → ℝ} {k : ℝ}
    (hg : Differentiable ℝ g) (hinj : Function.Injective g)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume, k ≤ |deriv g x|) : Function.Surjective g := by
  intro y
  set R : ℝ := |y - g 0| / k + 1
  have hR : 0 < R := by positivity
  have hlow0 : k * R ≤ |g R - g 0| := by
    simpa using dist_image_ge_of_injective_deriv_lower_bound hg hinj hk0 hk 0 R hR.le
  have hlow1 : k * R ≤ |g 0 - g (-R)| := by
    simpa using dist_image_ge_of_injective_deriv_lower_bound hg hinj hk0 hk (-R) 0 (by linarith)
  have hkR : |y - g 0| < k * R := by
    calc |y - g 0| = k * (|y - g 0| / k) := by field_simp
      _ < k * R := mul_lt_mul_of_pos_left (by simp [R]) hk0
  have hy_abs := abs_le.mp hkR.le
  rcases hg.continuous.strictMono_of_inj hinj with hmono | hanti
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono.monotone hR.le))] at hlow0
    rw [abs_of_nonneg (sub_nonneg.mpr (hmono.monotone (by linarith)))] at hlow1
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hg.continuous.continuousOn
      ⟨by linarith [hy_abs.1], by linarith [hy_abs.2]⟩
    exact ⟨x, hx⟩
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hanti.antitone hR.le))] at hlow0
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hanti.antitone (by linarith)))] at hlow1
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc' (by linarith : -R ≤ R) hg.continuous.continuousOn
      ⟨by linarith [hy_abs.1], by linarith [hy_abs.2]⟩
    exact ⟨x, hx⟩

private lemma dist_image_le_of_injective_deriv_upper_bound {g : ℝ → ℝ} {K : ℝ}
    (hg : Differentiable ℝ g) (hinj : Function.Injective g)
    (hK0 : 0 < K) (hK : ∀ᵐ x ∂volume, |deriv g x| ≤ K) (a b : ℝ) (hab : a ≤ b) :
    |g b - g a| ≤ K * (b - a) := by
  rcases hg.continuous.strictMono_of_inj hinj with hmono | hanti
  · have hnn : ∀ x, 0 ≤ deriv g x := fun x ↦ (hg x).hasDerivAt.nonneg_of_monotone hmono.monotone
    have hvol : ∫⁻ x in Icc a b, ENNReal.ofReal (deriv g x) = volume (g '' Icc a b) :=
      lintegral_deriv_eq_volume_image_of_monotoneOn measurableSet_Icc
        (fun x _ ↦ (hg x).hasDerivAt.hasDerivWithinAt) (hmono.monotone.monotoneOn (Icc a b))
    rw [hg.continuous.continuousOn.image_Icc_of_monotoneOn hab
      (hmono.monotone.monotoneOn (Icc a b)), Real.volume_Icc] at hvol
    have hle : ENNReal.ofReal (g b - g a) ≤ ENNReal.ofReal K * volume (Icc a b) := by
      rw [← hvol, ← setLIntegral_const]
      refine setLIntegral_mono_ae aemeasurable_const ?_
      filter_upwards [hK] with x hx _
      rw [abs_of_nonneg (hnn x)] at hx; exact ENNReal.ofReal_le_ofReal hx
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul hK0.le] at hle
    rw [abs_of_nonneg (sub_nonneg.mpr (hmono.monotone hab))]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK0.le (sub_nonneg.mpr hab))).mp hle
  · have hnp : ∀ x, deriv g x ≤ 0 := fun x ↦ (hg x).hasDerivAt.nonpos_of_antitone hanti.antitone
    have hvol : ∫⁻ x in Icc a b, ENNReal.ofReal (-deriv g x) = volume (g '' Icc a b) :=
      lintegral_deriv_eq_volume_image_of_antitoneOn measurableSet_Icc
        (fun x _ ↦ (hg x).hasDerivAt.hasDerivWithinAt) (hanti.antitone.antitoneOn (Icc a b))
    rw [hg.continuous.continuousOn.image_Icc_of_antitoneOn hab
      (hanti.antitone.antitoneOn (Icc a b)), Real.volume_Icc] at hvol
    have hle : ENNReal.ofReal (g a - g b) ≤ ENNReal.ofReal K * volume (Icc a b) := by
      rw [← hvol, ← setLIntegral_const]
      refine setLIntegral_mono_ae aemeasurable_const ?_
      filter_upwards [hK] with x hx _
      rw [abs_of_nonpos (hnp x)] at hx; exact ENNReal.ofReal_le_ofReal hx
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul hK0.le] at hle
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hanti.antitone hab))]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK0.le (sub_nonneg.mpr hab))).mp hle

private lemma pointwise_abs_deriv_bounds_of_bijective {g : ℝ → ℝ} {k K : ℝ}
    (hg : Differentiable ℝ g) (hbij : Function.Bijective g)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume, |deriv g x| ≤ K) (x : ℝ) : k ≤ |deriv g x| ∧ |deriv g x| ≤ K := by
  have hfull : volume (Set.univ \ g '' Set.univ) = 0 := by
    rw [Set.image_univ, hbij.2.range_eq, Set.sdiff_self, measure_empty]
  have hK0 : 0 < K := hk0.trans_le (le_of_ae_deriv_bounds isOpen_univ
    (by simpa [Measure.restrict_univ] using hk) (by simpa [Measure.restrict_univ] using hK) hfull)
  have hlim : Tendsto (fun t : ℝ ↦ |(g (x + t) - g x) / t|) (𝓝[>] 0) (𝓝 |deriv g x|) := by
    simpa [smul_eq_mul, div_eq_inv_mul, abs_mul] using
      ((hg x).hasDerivAt.tendsto_slope_zero_right).abs
  refine ⟨ge_of_tendsto hlim ?_, le_of_tendsto hlim ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [abs_div, abs_of_pos ht, le_div_iff₀ ht]
    simpa using
      dist_image_ge_of_injective_deriv_lower_bound hg hbij.1 hk0 hk x (x + t) (by linarith)
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
    simpa using
      dist_image_le_of_injective_deriv_upper_bound hg hbij.1 hK0 hK x (x + t) (by linarith)

private lemma continuous_invFun_of_continuous_bijective {g : ℝ → ℝ}
    (hg : Continuous g) (hbij : Function.Bijective g) : Continuous (Function.invFun g) := by
  rcases hg.strictMono_of_inj hbij.1 with hmono | hanti
  · let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective g hmono hbij.2
    have heq : Function.invFun g = e.symm := by
      ext y; exact hbij.1 ((Function.rightInverse_invFun hbij.2 y).trans
        (StrictMono.orderIsoOfSurjective_self_symm_apply g hmono hbij.2 y).symm)
    exact heq ▸ e.toHomeomorph.symm.continuous
  · have hsurj_neg : Function.Surjective (fun x ↦ -g x) := fun y ↦
      ⟨Function.invFun g (-y), by dsimp; rw [Function.rightInverse_invFun hbij.2 (-y), neg_neg]⟩
    let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (fun x ↦ -g x) hanti.neg hsurj_neg
    have heq : Function.invFun g = fun y ↦ e.symm (-y) := by
      ext y; apply hbij.1
      have h1 : -g (e.symm (-y)) = -y :=
        StrictMono.orderIsoOfSurjective_self_symm_apply (fun x ↦ -g x) hanti.neg hsurj_neg (-y)
      rw [Function.rightInverse_invFun hbij.2 y, neg_inj.mp h1]
    exact heq ▸ e.toHomeomorph.symm.continuous.comp continuous_neg

/-- For a differentiable bijection `g : ℝ → ℝ` with `k ≤ |g'| ≤ K` a.e. (`k > 0`),
`Function.invFun g` is everywhere differentiable on `ℝ`. -/
theorem differentiable_invFun_of_bijective_deriv_bounds {g : ℝ → ℝ} {k K : ℝ}
    (hg : Differentiable ℝ g) (hbij : Function.Bijective g)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume, |deriv g x| ≤ K) : Differentiable ℝ (Function.invFun g) := by
  have hcont := continuous_invFun_of_continuous_bijective hg.continuous hbij
  intro y
  have hpt := pointwise_abs_deriv_bounds_of_bijective hg hbij hk0 hk hK (Function.invFun g y)
  exact ((hg (Function.invFun g y)).hasDerivAt.of_local_left_inverse hcont.continuousAt
    (abs_pos.mp (lt_of_lt_of_le hk0 hpt.1))
    (Eventually.of_forall fun z ↦ Function.rightInverse_invFun hbij.2 z)).differentiableAt

/-- For a differentiable bijection `g : ℝ → ℝ` with `k ≤ |g'| ≤ K` a.e. (`k > 0`),
`0 < K` and `K⁻¹ ≤ |(g⁻¹)'| ≤ k⁻¹` almost everywhere. -/
theorem abs_deriv_invFun_bounds {g : ℝ → ℝ} {k K : ℝ}
    (hg : Differentiable ℝ g) (hbij : Function.Bijective g)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume, |deriv g x| ≤ K) :
    0 < K ∧ (∀ᵐ y ∂volume, K⁻¹ ≤ |deriv (Function.invFun g) y|) ∧
      (∀ᵐ y ∂volume, |deriv (Function.invFun g) y| ≤ k⁻¹) := by
  have h0 := pointwise_abs_deriv_bounds_of_bijective hg hbij hk0 hk hK 0
  have hdiff := differentiable_invFun_of_bijective_deriv_bounds hg hbij hk0 hk hK
  have hpt : ∀ y : ℝ, K⁻¹ ≤ |deriv (Function.invFun g) y| ∧
      |deriv (Function.invFun g) y| ≤ k⁻¹ := fun y ↦ by
    have hcomp : HasDerivAt (g ∘ Function.invFun g)
        (deriv g (Function.invFun g y) * deriv (Function.invFun g) y) y :=
      (hg (Function.invFun g y)).hasDerivAt.comp y (hdiff y).hasDerivAt
    have hid : HasDerivAt (g ∘ Function.invFun g) 1 y :=
      (hasDerivAt_id y).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ Function.rightInverse_invFun hbij.2 z)
    have hmul : |deriv g (Function.invFun g y)| * |deriv (Function.invFun g) y| = 1 := by
      rw [← abs_mul, hcomp.unique hid, abs_one]
    have hbd := pointwise_abs_deriv_bounds_of_bijective hg hbij hk0 hk hK (Function.invFun g y)
    rw [eq_inv_of_mul_eq_one_right hmul]
    exact ⟨inv_anti₀ (lt_of_lt_of_le hk0 hbd.1) hbd.2, inv_anti₀ hk0 hbd.1⟩
  exact ⟨hk0.trans_le (h0.1.trans h0.2), Eventually.of_forall fun y ↦ (hpt y).1,
    Eventually.of_forall fun y ↦ (hpt y).2⟩

/-- Whole-line unweighted composition isomorphism `C_g : L²(ℝ) ≃L[ℝ] L²(ℝ)` for a differentiable
bijection `g : ℝ → ℝ` with `k ≤ |g'| ≤ K` a.e. (`k > 0`). -/
noncomputable def compLpCLEUniv {g : ℝ → ℝ} {k K : ℝ}
    (hg : Differentiable ℝ g) (hbij : Function.Bijective g)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume, |deriv g x| ≤ K) :
    Lp ℝ 2 (volume : Measure ℝ) ≃L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  have hfull : volume (Set.univ \ g '' Set.univ) = 0 := by
    rw [Set.image_univ, hbij.2.range_eq, Set.sdiff_self, measure_empty]
  (compLpCLE isOpen_univ hg.differentiableOn hbij.1.injOn
    hk0 (by simpa [Measure.restrict_univ] using hk)
    (by simpa [Measure.restrict_univ] using hK) hfull).trans
    (TauCeti.castLpₗᵢ (𝕜 := ℝ) Measure.restrict_univ).toContinuousLinearEquiv

/-- Almost-everywhere evaluation of `compLpCLEUniv`: `(C_g u)(x) = u(g(x))` on `ℝ`. -/
theorem coeFn_compLpCLEUniv {g : ℝ → ℝ} {k K : ℝ}
    (hg : Differentiable ℝ g) (hbij : Function.Bijective g)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume, |deriv g x| ≤ K) (u : Lp ℝ 2 (volume : Measure ℝ)) :
    ⇑(compLpCLEUniv hg hbij hk0 hk hK u) =ᵐ[volume] fun x ↦ u (g x) := by
  have hfull : volume (Set.univ \ g '' Set.univ) = 0 := by
    rw [Set.image_univ, hbij.2.range_eq, Set.sdiff_self, measure_empty]
  have hae : ⇑(compLpCLE isOpen_univ hg.differentiableOn hbij.1.injOn
      hk0 (by simpa [Measure.restrict_univ] using hk)
      (by simpa [Measure.restrict_univ] using hK) hfull u) =ᵐ[volume] fun x ↦ u (g x) :=
    (coeFn_compLpCLE isOpen_univ hg.differentiableOn hbij.1.injOn
      hk0 (by simpa [Measure.restrict_univ] using hk)
      (by simpa [Measure.restrict_univ] using hK) hfull u).filter_mono
      (by rw [Measure.restrict_univ])
  filter_upwards [hae] with x hx
  exact (TauCeti.coeFn_castLpₗᵢ (𝕜 := ℝ) Measure.restrict_univ _ x).trans hx

/-- Whole-line inverse identity `C_g⁻¹ = C_{g⁻¹}` for `compLpCLEUniv`. -/
theorem compLpCLEUniv_symm_eq {g : ℝ → ℝ} {k K : ℝ}
    (hg : Differentiable ℝ g) (hbij : Function.Bijective g)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume, |deriv g x| ≤ K) :
    (compLpCLEUniv hg hbij hk0 hk hK).symm =
      compLpCLEUniv
        (differentiable_invFun_of_bijective_deriv_bounds hg hbij hk0 hk hK)
        ⟨(Function.rightInverse_invFun hbij.2).injective,
          (Function.leftInverse_invFun hbij.1).surjective⟩
        (inv_pos.mpr (abs_deriv_invFun_bounds hg hbij hk0 hk hK).1)
        (abs_deriv_invFun_bounds hg hbij hk0 hk hK).2.1
        (abs_deriv_invFun_bounds hg hbij hk0 hk hK).2.2 := by
  rw [← ContinuousLinearEquiv.coe_inj]
  ext1 f
  refine Lp.ext ?_
  have hfull : volume (Set.univ \ g '' Set.univ) = 0 := by
    rw [Set.image_univ, hbij.2.range_eq, Set.sdiff_self, measure_empty]
  have h0 := coeFn_compLpCLE_symm isOpen_univ hg.differentiableOn hbij.1.injOn
    hk0 (by simpa [Measure.restrict_univ] using hk)
    (by simpa [Measure.restrict_univ] using hK) hfull
    (TauCeti.castLpₗᵢ (𝕜 := ℝ) Measure.restrict_univ.symm f)
  have hsymm : ⇑((compLpCLEUniv hg hbij hk0 hk hK).symm f) =ᵐ[volume]
      fun y ↦ f (Function.invFun g y) := by
    filter_upwards [h0] with y hy
    have hcast : ((compLpCLEUniv hg hbij hk0 hk hK).symm f : ℝ → ℝ) y =
        ((compLpCLE isOpen_univ hg.differentiableOn hbij.1.injOn hk0
          (by simpa [Measure.restrict_univ] using hk)
          (by simpa [Measure.restrict_univ] using hK) hfull).symm
          (TauCeti.castLpₗᵢ (𝕜 := ℝ) Measure.restrict_univ.symm f) : ℝ → ℝ) y := by
      rw [← TauCeti.castLpₗᵢ_symm (𝕜 := ℝ) (E := ℝ) (p := 2) Measure.restrict_univ]; rfl
    rw [hcast, hy, TauCeti.coeFn_castLpₗᵢ (𝕜 := ℝ)]
    congr 1
    exact hbij.1 (by
      rw [Function.invFunOn_eq ⟨Function.invFun g y, mem_univ _,
        Function.rightInverse_invFun hbij.2 y⟩, Function.rightInverse_invFun hbij.2 y])
  exact hsymm.trans (coeFn_compLpCLEUniv
    (differentiable_invFun_of_bijective_deriv_bounds hg hbij hk0 hk hK)
    ⟨(Function.rightInverse_invFun hbij.2).injective,
      (Function.leftInverse_invFun hbij.1).surjective⟩
    (inv_pos.mpr (abs_deriv_invFun_bounds hg hbij hk0 hk hK).1)
    (abs_deriv_invFun_bounds hg hbij hk0 hk hK).2.1
    (abs_deriv_invFun_bounds hg hbij hk0 hk hK).2.2 f).symm

end CompOperators

end Papers.arxiv_2604_16975
