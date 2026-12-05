module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujin Guo, Yong Luo, Juncheng Wei,
   "Complete Classification and Nondegeneracy of $N$-Component Cubic Nonlinear Schrödinger
   System in ${\mathbb R}$", arXiv:2606.16544 (v1), https://arxiv.org/abs/2606.16544v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import PaperLib.Analysis.Sobolev.RealLineH2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.ODE.Gronwall.TwoSided
import TauCeti.Analysis.Sobolev.W1p.Morrey
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Whole-Line $H^1(\mathbb{R})^N$ Carrier, Elliptic Bootstrap, and Linearized Operator

This module formalizes under standard Lean axioms the foundational Sobolev carrier, regularity
bootstrap, linearized operator, and global second-order Cauchy uniqueness principles for the
one-dimensional $N$-component cubic nonlinear Schrödinger system

$$-u_i'' - 2\left(\sum_{j=1}^N u_j^2\right) u_i = \mu_i u_i \quad \text{in } \mathbb{R},
  \qquad i = 1, \dots, N.$$

1. **Whole-line $H^1(\mathbb{R})$ and $H^1(\mathbb{R})^N$ carriers (`H1R`, `H1RN`, `h1Rep`)**:
   Canonical continuous Morrey representative `h1Rep u : ℝ → ℝ` of `u : TauCeti.W1p volume ⊤ 2`
   packaged as a continuous linear map into `ℝ →ᵇ ℝ` (`h1RepBCF`), with pointwise bounds,
   $L^2(\mathbb{R})$ and $L^1(\mathbb{R})$ integrability of squares and products, and smooth
   `H¹(ℝ)` lifting (`h1OfContDiff`).
2. **Weak and classical NLS solution predicates (`IsNLSSolution`, `IsClassicalNLSSolution`)**:
   Distributional test-function formulation on `H1RN N` and classical $C^2(\mathbb{R})$ pointwise
   formulation, proved equivalent via a one-dimensional elliptic Sobolev-to-$C^\infty(\mathbb{R})$
   bootstrap (`IsNLSSolution.contDiff_h1Rep`, `isNLSSolution_iff_classical_h1Rep`).
3. **Linearized operator (`IsLinearizedKernel`, `linearizedOp`, `h1KernelSubmodule`)**:
   Distributional $H^1(\mathbb{R})^N$ kernel of $\mathcal{L}_U$, its $C^\infty(\mathbb{R})$
   regularity and equivalence with the classical pointwise operator `linearizedOp`, and the
   bundled $\mathbb{R}$-submodule `h1KernelSubmodule μ U ≤ H1RN N`.
4. **Global second-order Cauchy uniqueness (`eq_zero_of_second_order_linear_system_of_cauchy`,
   `eq_zero_of_scalar_second_order_linear_of_cauchy`)**: Two-sided Grönwall uniqueness on all of
   $\mathbb{R}$ for coupled $N$-component and scalar linear second-order ODEs with locally bounded
   potentials, plus the $H^1(\mathbb{R})$ Wronskian vanishing lemma for identical scalar potentials.
5. **Scalar hyperbolic ground state (`sechProfile`, `sechH1`)**: Explicit $\mathrm{sech}$
   soliton witness verifying joint non-vacuity of the Sobolev carrier and NLS solution predicates.

## Main declarations

* `Papers.arxiv_2606_16544.H1R`, `Papers.arxiv_2606_16544.H1RN`,
  `Papers.arxiv_2606_16544.h1Rep`, `Papers.arxiv_2606_16544.h1RepBCF`:
  whole-line Sobolev spaces and canonical bounded continuous Morrey representative.
* `Papers.arxiv_2606_16544.h1OfContDiff`, `Papers.arxiv_2606_16544.h1Rep_h1OfContDiff`:
  smooth `C¹ ∩ H¹(ℝ)` constructor with exact pointwise Morrey representative.
* `Papers.arxiv_2606_16544.nlsDensity`, `Papers.arxiv_2606_16544.IsNLSSolution`,
  `Papers.arxiv_2606_16544.IsClassicalNLSSolution`:
  common nonlinear density $S = \sum_{j=1}^N u_j^2$ and weak/classical NLS solution predicates.
* `Papers.arxiv_2606_16544.IsNLSSolution.contDiff_h1Rep`,
  `Papers.arxiv_2606_16544.IsNLSSolution.isClassicalNLSSolution_h1Rep`,
  `Papers.arxiv_2606_16544.isNLSSolution_iff_classical_h1Rep`,
  `Papers.arxiv_2606_16544.IsNLSSolution.toH2`:
  1D Sobolev-to-$C^\infty(\mathbb{R})$ elliptic bootstrap, weak-classical equivalence, and
  $H^2(\mathbb{R})$ lift.
* `Papers.arxiv_2606_16544.linearizedOp`, `Papers.arxiv_2606_16544.IsLinearizedKernel`,
  `Papers.arxiv_2606_16544.isLinearizedKernel_iff_linearizedOp_eq_zero`,
  `Papers.arxiv_2606_16544.h1KernelSubmodule`:
  linearized operator $\mathcal{L}_U$ around a profile $U$ and its $H^1(\mathbb{R})^N$ kernel
  submodule.
* `Papers.arxiv_2606_16544.eq_zero_of_second_order_linear_system_of_cauchy`,
  `Papers.arxiv_2606_16544.eq_zero_of_scalar_second_order_linear_of_cauchy`,
  `Papers.arxiv_2606_16544.wronskian_eq_zero_of_same_potential_h1`:
  global second-order Cauchy uniqueness and $H^1(\mathbb{R})$ Wronskian vanishing.
* `Papers.arxiv_2606_16544.sechProfile`, `Papers.arxiv_2606_16544.sechH1`,
  `Papers.arxiv_2606_16544.isNLSSolution_single_sechH1`:
  non-vacuity soliton witness in $H^1(\mathbb{R})$.

## Source correspondence

* `GLW-Classifycation-Nsystem-2026-06-14.tex`:
  * Equations `\label{FM}` and `\label{eq:multi-system}`:
    `Papers.arxiv_2606_16544.IsNLSSolution`, `Papers.arxiv_2606_16544.IsClassicalNLSSolution`,
    `Papers.arxiv_2606_16544.isNLSSolution_iff_classical_h1Rep`.
  * Equations `\label{LUa}` and `\label{eq:multi-LU}`:
    `Papers.arxiv_2606_16544.linearizedOp`, `Papers.arxiv_2606_16544.IsLinearizedKernel`,
    `Papers.arxiv_2606_16544.h1KernelSubmodule`.
  * Global Cauchy uniqueness and Wronskian steps in Sections 3.2–4.2:
    `Papers.arxiv_2606_16544.eq_zero_of_second_order_linear_system_of_cauchy`,
    `Papers.arxiv_2606_16544.eq_zero_of_scalar_second_order_linear_of_cauchy`,
    `Papers.arxiv_2606_16544.wronskian_eq_zero_of_same_potential_h1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_16544

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal InnerProductSpace NNReal
  Topology

/-! ### Section 1: Whole-line $H^1(\mathbb{R})$ carrier and Morrey representative -/

/-- Whole-line scalar Hilbert Sobolev space $H^1(\mathbb{R})$, realized on `TauCeti.W1p`. -/
abbrev H1R : Type :=
  TauCeti.W1p (volume : Measure ℝ) ⊤ 2

/-- $N$-component Sobolev space $H^1(\mathbb{R})^N = \mathrm{Fin}\,N \to H^1(\mathbb{R})$. -/
abbrev H1RN (N : ℕ) : Type :=
  Fin N → H1R

private lemma finrank_real_lt_two : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0) := by simp

local instance : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma restrict_top_volume_eq :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

/-- Continuous linear Morrey embedding of $H^1(\mathbb{R})$ into bounded continuous functions
$\mathbb{R} \to_b \mathbb{R}$. -/
def h1RepBCF : H1R →L[ℝ] (ℝ →ᵇ ℝ) :=
  TauCeti.HolderSpace.toBoundedContinuousFunctionCLM.comp
    (TauCeti.W1p.morreyEmbedding (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) finrank_real_lt_two)

/-- Definitional unfolding of `h1RepBCF`. -/
theorem h1RepBCF_def :
    h1RepBCF = TauCeti.HolderSpace.toBoundedContinuousFunctionCLM.comp
      (TauCeti.W1p.morreyEmbedding (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
        (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0))) := by
  rfl

/-- Canonical continuous representative `u : ℝ → ℝ` of a Sobolev class `u : H1R`, supplied by
one-dimensional Morrey embedding. -/
def h1Rep (u : H1R) : ℝ → ℝ :=
  h1RepBCF u

/-- Definitional unfolding of `h1Rep`. -/
theorem h1Rep_def (u : H1R) : h1Rep u = h1RepBCF u := by
  rfl

/-- Pointwise evaluation of `h1RepBCF` agrees with `h1Rep`. -/
@[simp, grind =]
theorem h1RepBCF_apply (u : H1R) (x : ℝ) : h1RepBCF u x = h1Rep u x := by
  rfl

/-- Identification of `h1Rep u` with `TauCeti.W1p.morreyRepresentative`. -/
theorem h1Rep_eq_morreyRepresentative (u : H1R) :
    h1Rep u = TauCeti.W1p.morreyRepresentative (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
      (u : TauCeti.W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞))
      (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0)) := by
  let u' : TauCeti.W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := u
  ext x
  have h1 : h1Rep u x =
      TauCeti.HolderSpace.toBoundedContinuousFunctionCLM
        (TauCeti.W1p.morreyEmbedding (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
          finrank_real_lt_two u') x := rfl
  rw [h1, TauCeti.HolderSpace.toBoundedContinuousFunctionCLM_apply,
    TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
  exact TauCeti.W1p.morreyEmbedding_apply_apply (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
    finrank_real_lt_two u' x

/-- Continuity of the canonical Morrey representative `h1Rep u`. -/
theorem continuous_h1Rep (u : H1R) : Continuous (h1Rep u) :=
  (h1RepBCF u).continuous

/-- Pointwise uniform bound `|h1Rep u x| ≤ ‖h1RepBCF u‖`. -/
theorem abs_h1Rep_le_norm (u : H1R) (x : ℝ) : |h1Rep u x| ≤ ‖h1RepBCF u‖ := by
  simpa only [Real.norm_eq_abs, h1RepBCF_apply] using (h1RepBCF u).norm_coe_le_norm x

/-- Pointwise Sobolev embedding bound `|h1Rep u x| ≤ ‖h1RepBCF‖ * ‖u‖`. -/
theorem abs_h1Rep_le_opNorm_mul_norm (u : H1R) (x : ℝ) :
    |h1Rep u x| ≤ ‖h1RepBCF‖ * ‖u‖ :=
  (abs_h1Rep_le_norm u x).trans (h1RepBCF.le_opNorm u)

/-- Almost-everywhere agreement between `TauCeti.h1ValueL u` and `h1Rep u`. -/
theorem h1ValueL_ae_eq_h1Rep (u : H1R) :
    (TauCeti.h1ValueL u : ℝ → ℝ) =ᵐ[volume] h1Rep u := by
  let u' : TauCeti.W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := u
  filter_upwards [TauCeti.W1p.value_ae_eq_morreyRepresentative
    (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) u' finrank_real_lt_two] with x hx
  rw [TauCeti.coeFn_h1ValueL, h1Rep_eq_morreyRepresentative]
  exact hx

/-- Almost-everywhere agreement between `TauCeti.W1p.value u` and `h1Rep u`. -/
theorem w1p_value_ae_eq_h1Rep (u : H1R) :
    (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume] h1Rep u := by
  filter_upwards [h1ValueL_ae_eq_h1Rep u] with x hx
  exact (TauCeti.coeFn_h1ValueL u x).symm.trans hx

/-- If a continuous function `g : ℝ → ℝ` agrees almost everywhere with `TauCeti.h1ValueL u`, then
`h1Rep u = g` everywhere on `ℝ`. -/
theorem h1Rep_eq_of_continuous_of_ae_eq {u : H1R} {g : ℝ → ℝ} (hg : Continuous g)
    (hae : (TauCeti.h1ValueL u : ℝ → ℝ) =ᵐ[volume] g) :
    h1Rep u = g :=
  (Continuous.ae_eq_iff_eq volume (continuous_h1Rep u) hg).mp
    ((h1ValueL_ae_eq_h1Rep u).symm.trans hae)

/-- Injectivity of `h1Rep`: two `H1R` classes with identical continuous representatives coincide. -/
theorem h1Rep_injective : Function.Injective h1Rep := fun u v h ↦ by
  apply TauCeti.h1ValueL_injective
  apply Lp.ext
  exact (h1ValueL_ae_eq_h1Rep u).trans (h ▸ (h1ValueL_ae_eq_h1Rep v).symm)

/-- Extensionality for `H1R` via pointwise equality of `h1Rep`. -/
theorem h1_ext {u v : H1R} (h : ∀ x, h1Rep u x = h1Rep v x) : u = v :=
  h1Rep_injective (funext h)

@[simp, grind =]
theorem h1Rep_zero : h1Rep 0 = 0 := by
  ext x
  change h1RepBCF 0 x = 0
  simp

@[simp, grind =]
theorem h1Rep_add (u v : H1R) : h1Rep (u + v) = h1Rep u + h1Rep v := by
  ext x
  change h1RepBCF (u + v) x = h1Rep u x + h1Rep v x
  simp

@[simp, grind =]
theorem h1Rep_sub (u v : H1R) : h1Rep (u - v) = h1Rep u - h1Rep v := by
  ext x
  change h1RepBCF (u - v) x = h1Rep u x - h1Rep v x
  simp

@[simp, grind =]
theorem h1Rep_neg (u : H1R) : h1Rep (-u) = -h1Rep u := by
  ext x
  change h1RepBCF (-u) x = -h1Rep u x
  simp

@[simp, grind =]
theorem h1Rep_smul (c : ℝ) (u : H1R) : h1Rep (c • u) = c • h1Rep u := by
  ext x
  change h1RepBCF (c • u) x = c • h1Rep u x
  simp

@[simp, grind =]
theorem h1Rep_sum {ι : Type*} (s : Finset ι) (f : ι → H1R) (x : ℝ) :
    h1Rep (∑ i ∈ s, f i) x = ∑ i ∈ s, h1Rep (f i) x := by
  change h1RepBCF (∑ i ∈ s, f i) x = ∑ i ∈ s, h1RepBCF (f i) x
  rw [map_sum, FunLike.coe_sum, Finset.sum_apply]

/-- `h1Rep u = 0` as a function iff `u = 0` in `H1R`. -/
@[simp, grind =]
theorem h1Rep_eq_zero_iff {u : H1R} : h1Rep u = 0 ↔ u = 0 :=
  ⟨fun h ↦ h1Rep_injective (h.trans h1Rep_zero.symm), fun h ↦ h ▸ h1Rep_zero⟩

/-- Every Morrey representative `h1Rep u` belongs to `MemLp · 2 volume`. -/
theorem memLp_two_h1Rep (u : H1R) : MemLp (h1Rep u) 2 (volume : Measure ℝ) :=
  (Lp.memLp (TauCeti.h1ValueL u)).ae_eq (h1ValueL_ae_eq_h1Rep u)

/-- Every Morrey representative `h1Rep u` is square-integrable on `ℝ`. -/
theorem integrable_sq_h1Rep (u : H1R) : Integrable (fun x ↦ (h1Rep u x) ^ 2) volume :=
  (memLp_two_h1Rep u).integrable_sq

/-- Product of two `H1R` Morrey representatives is integrable on `ℝ`. -/
theorem integrable_mul_h1Rep (u v : H1R) :
    Integrable (fun x ↦ h1Rep u x * h1Rep v x) volume :=
  (memLp_two_h1Rep u).integrable_mul (memLp_two_h1Rep v)

/-- Product of a Morrey representative `h1Rep u` and an `L²(ℝ)` function is integrable on `ℝ`. -/
theorem integrable_h1Rep_mul_l2 (u : H1R) (g : Lp ℝ 2 (volume : Measure ℝ)) :
    Integrable (fun x ↦ h1Rep u x * g x) volume :=
  (memLp_two_h1Rep u).integrable_mul (Lp.memLp g)

/-- Exact identity between `∫ (h1Rep u)²` and `‖TauCeti.h1ValueL u‖²`. -/
theorem integral_sq_h1Rep_eq_norm_sq (u : H1R) :
    ∫ x, (h1Rep u x) ^ 2 = ‖TauCeti.h1ValueL u‖ ^ 2 := by
  have h1 : ∫ x, (h1Rep u x) ^ 2 = ∫ x, ‖TauCeti.h1ValueL u x‖ ^ 2 :=
    integral_congr_ae ((h1ValueL_ae_eq_h1Rep u).symm.mono fun x hx ↦ by
      dsimp only
      rw [hx, Real.norm_eq_abs, sq_abs])
  rw [h1, Lp.integral_norm_sq_eq_norm_sq]

/-- Weak directional derivative property `HasWeakLineDerivOn` of `h1Rep u` with derivative
`TauCeti.h1DerivL u`. -/
theorem hasWeakLineDerivOn_h1Rep (u : H1R) :
    TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (h1Rep u) (TauCeti.h1DerivL u) 1 :=
  (TauCeti.hasWeakLineDerivOn_h1ValueL u).congr_ae
    ((h1ValueL_ae_eq_h1Rep u).filter_mono (ae_mono restrict_top_volume_eq.le))

/-- Weak Fréchet derivative property `HasWeakFDerivOn` of `h1Rep u` on `⊤ : Opens ℝ`. -/
theorem hasWeakFDerivOn_h1Rep (u : H1R) :
    TauCeti.HasWeakFDerivOn (volume : Measure ℝ) ⊤ (h1Rep u)
      (fun x ↦ innerSL ℝ (TauCeti.h1DerivL u x)) := by
  refine ((TauCeti.W1p.hasWeakFDerivOn u).congr_ae
    ((w1p_value_ae_eq_h1Rep u).filter_mono (ae_mono restrict_top_volume_eq.le))).congr_ae_deriv ?_
  exact Eventually.of_forall fun x ↦ by
    simp only [TauCeti.coeFn_h1DerivL]

/-- Test-function integration by parts for `h1Rep u`:
`∫ φ' (h1Rep u) = -∫ φ (h1DerivL u)` for every `φ : 𝓓((⊤ : Opens ℝ), ℝ)`. -/
theorem integral_deriv_mul_h1Rep (u : H1R) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ x, deriv (φ : ℝ → ℝ) x * h1Rep u x = -∫ x, (φ : ℝ → ℝ) x * TauCeti.h1DerivL u x := by
  have hcongr : ∫ x, deriv (φ : ℝ → ℝ) x * h1Rep u x =
      ∫ x, deriv (φ : ℝ → ℝ) x * TauCeti.h1ValueL u x :=
    integral_congr_ae ((h1ValueL_ae_eq_h1Rep u).symm.mono fun x hx ↦ by
      dsimp only
      rw [hx])
  rw [hcongr, TauCeti.integral_deriv_mul_h1ValueL]

/-- Smooth constructor lifting any `g : ℝ → ℝ` of class `C¹` with `g, g' ∈ L²(ℝ)` into `H1R`. -/
def h1OfContDiff {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg0 : MemLp g 2 (volume : Measure ℝ)) (hg1 : MemLp (deriv g) 2 (volume : Measure ℝ)) :
    H1R :=
  have hg0' : MemLp g 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_volume_eq]
  have hg1' : MemLp (deriv g) 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_volume_eq]
  TauCeti.W1p.mk (hg0'.toLp g) (hg1'.toLp (deriv g)) <| by
    have hw := TauCeti.hasWeakFDerivOn_of_differentiableOn (μ := (volume : Measure ℝ)) (Ω := ⊤)
      ((hg.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
      (fun x _ ↦ hg.differentiable one_ne_zero x)
    refine (hw.congr_ae hg0'.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg1'.coeFn_toLp] with x hx
    rw [hx]
    apply ContinuousLinearMap.ext_ring
    simp

/-- Almost-everywhere value formula for `h1OfContDiff`. -/
theorem h1ValueL_h1OfContDiff_ae {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg0 : MemLp g 2 (volume : Measure ℝ)) (hg1 : MemLp (deriv g) 2 (volume : Measure ℝ)) :
    (TauCeti.h1ValueL (h1OfContDiff hg hg0 hg1) : ℝ → ℝ) =ᵐ[volume] g := by
  have hg0' : MemLp g 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_volume_eq]
  filter_upwards [hg0'.coeFn_toLp.filter_mono (ae_mono restrict_top_volume_eq.ge)] with x hx
  rw [TauCeti.coeFn_h1ValueL, h1OfContDiff, TauCeti.W1p.value_mk]
  exact hx

/-- Exact pointwise equality `h1Rep (h1OfContDiff hg hg0 hg1) = g`. -/
@[simp, grind =]
theorem h1Rep_h1OfContDiff {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg0 : MemLp g 2 (volume : Measure ℝ)) (hg1 : MemLp (deriv g) 2 (volume : Measure ℝ)) :
    h1Rep (h1OfContDiff hg hg0 hg1) = g :=
  h1Rep_eq_of_continuous_of_ae_eq hg.continuous (h1ValueL_h1OfContDiff_ae hg hg0 hg1)

/-- Almost-everywhere weak derivative formula for `h1OfContDiff`. -/
theorem h1DerivL_h1OfContDiff_ae {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg0 : MemLp g 2 (volume : Measure ℝ)) (hg1 : MemLp (deriv g) 2 (volume : Measure ℝ)) :
    (TauCeti.h1DerivL (h1OfContDiff hg hg0 hg1) : ℝ → ℝ) =ᵐ[volume] deriv g := by
  have hg1' : MemLp (deriv g) 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_volume_eq]
  filter_upwards [hg1'.coeFn_toLp.filter_mono (ae_mono restrict_top_volume_eq.ge)] with x hx
  rw [TauCeti.coeFn_h1DerivL, h1OfContDiff, TauCeti.W1p.gradient_mk]
  exact hx

/-- If `h1Rep u` is `C¹` on `ℝ`, then `TauCeti.h1DerivL u` agrees almost everywhere with the
classical derivative `deriv (h1Rep u)`. -/
theorem h1DerivL_ae_eq_deriv_h1Rep {u : H1R} (hu : ContDiff ℝ 1 (h1Rep u)) :
    (TauCeti.h1DerivL u : ℝ → ℝ) =ᵐ[volume] deriv (h1Rep u) := by
  have h1 := hasWeakLineDerivOn_h1Rep u
  have hd : LocallyIntegrableOn (fun x ↦ lineDeriv ℝ (h1Rep u) x 1) (⊤ : Opens ℝ) volume := by
    have hcont : Continuous (fun x ↦ lineDeriv ℝ (h1Rep u) x 1) := by
      have heq : (fun x ↦ lineDeriv ℝ (h1Rep u) x 1) = deriv (h1Rep u) := by
        ext x
        rw [(hu.differentiable one_ne_zero x).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]
      rw [heq]
      exact hu.continuous_deriv le_rfl
    exact hcont.locallyIntegrable.locallyIntegrableOn _
  have hae := h1.ae_eq_lineDeriv hd
    (fun x _ ↦ (hu.differentiable one_ne_zero x).lineDifferentiableAt)
  filter_upwards [hae.filter_mono (ae_mono restrict_top_volume_eq.ge)] with x hx
  rw [hx, (hu.differentiable one_ne_zero x).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]

/-! ### Section 2: General 1D second-order elliptic regularity bootstrap -/

/-- **One-dimensional weak second-order regularity lemma**: if `u : H1R` satisfies the
distributional identity `∫ φ' u' = -∫ φ g` against all test functions `φ ∈ 𝓓(⊤, ℝ)` for a
continuous right-hand side `g : ℝ → ℝ`, then `h1Rep u` is `C²(ℝ)`, its classical second derivative
is `g` everywhere, and `TauCeti.h1DerivL u =ᵐ deriv (h1Rep u)`. -/
theorem contDiff_two_h1Rep_of_weak_second_deriv {u : H1R} {g : ℝ → ℝ} (hg : Continuous g)
    (hweak : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
      ∫ x, deriv (φ : ℝ → ℝ) x * TauCeti.h1DerivL u x = -∫ x, (φ : ℝ → ℝ) x * g x) :
    ContDiff ℝ 2 (h1Rep u) ∧
      (∀ x, deriv (deriv (h1Rep u)) x = g x) ∧
      (TauCeti.h1DerivL u : ℝ → ℝ) =ᵐ[volume] deriv (h1Rep u) := by
  set Ω : Opens ℝ := ⊤
  have hdu_loc : LocallyIntegrableOn (TauCeti.h1DerivL u : ℝ → ℝ) Ω volume :=
    ((Lp.memLp (TauCeti.h1DerivL u)).locallyIntegrable (by norm_num)).locallyIntegrableOn _
  have hg_loc : LocallyIntegrableOn g Ω volume :=
    hg.locallyIntegrable.locallyIntegrableOn _
  have hline_g : TauCeti.HasWeakLineDerivOn volume Ω (TauCeti.h1DerivL u) g 1 := by
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr
      ⟨inferInstance, hdu_loc, hg_loc, fun φ ↦ ?_⟩
    have h1 : ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • TauCeti.h1DerivL u x =
        ∫ x, deriv (φ : ℝ → ℝ) x * TauCeti.h1DerivL u x :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only
        rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
          fderiv_apply_one_eq_deriv, smul_eq_mul])
    rw [h1, hweak φ]
    simp only [smul_eq_mul]
  let G : ℝ → ℝ →L[ℝ] ℝ := fun x ↦ innerSL ℝ (g x)
  have hfderiv_g : TauCeti.HasWeakFDerivOn volume Ω (TauCeti.h1DerivL u) G := by
    refine TauCeti.hasWeakFDerivOn_iff.mpr fun t ↦ ?_
    have hs : TauCeti.HasWeakLineDerivOn volume Ω (TauCeti.h1DerivL u) (t • g) t := by
      simpa only [smul_eq_mul, mul_one] using hline_g.smul_direction t
    refine hs.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    simp [G]
  have hG_cont : ContinuousOn G Ω := ((innerSL ℝ (E := ℝ)).continuous.comp hg).continuousOn
  obtain ⟨v, hv_c1, hv_ae, hv_fderiv⟩ := hfderiv_g.exists_contDiffOn_one_ae_eq hG_cont
  have hv_ae' : (TauCeti.h1DerivL u : ℝ → ℝ) =ᵐ[volume] v :=
    hv_ae.filter_mono (ae_mono restrict_top_volume_eq.ge)
  have hv_c1_univ : ContDiff ℝ 1 v := contDiffOn_univ.mp hv_c1
  let V : ℝ → ℝ →L[ℝ] ℝ := fun x ↦ innerSL ℝ (v x)
  have hfderiv_u : TauCeti.HasWeakFDerivOn volume Ω (h1Rep u) V := by
    refine (hasWeakFDerivOn_h1Rep u).congr_ae_deriv ?_
    filter_upwards [hv_ae] with x hx
    simp [V, hx]
  have hV_c1 : ContDiffOn ℝ (1 : ℕ∞) V Ω :=
    ((innerSL ℝ (E := ℝ)).contDiff.comp hv_c1_univ).contDiffOn
  have hu_c2_on : ContDiffOn ℝ ((1 : ℕ∞ω) + 1) (h1Rep u) Ω :=
    hfderiv_u.contDiffOn_succ (continuous_h1Rep u).continuousOn hV_c1
  have hu_c2 : ContDiff ℝ 2 (h1Rep u) := contDiffOn_univ.mp hu_c2_on
  have hderiv_eq_v : deriv (h1Rep u) = v := by
    ext x
    have hfd := hfderiv_u.fderiv_eq_of_continuousOn (continuous_h1Rep u).continuousOn
      hV_c1.continuousOn (mem_univ x)
    rw [← fderiv_apply_one_eq_deriv, hfd]
    simp [V]
  have hderiv2_eq_g : ∀ x, deriv (deriv (h1Rep u)) x = g x := fun x ↦ by
    rw [hderiv_eq_v, ← fderiv_apply_one_eq_deriv, (hv_fderiv x (mem_univ x)).fderiv]
    simp [G]
  exact ⟨hu_c2, hderiv2_eq_g, hderiv_eq_v ▸ hv_ae'⟩

/-! ### Section 3: Weak & classical $N$-component cubic NLS system and $C^\infty$ bootstrap -/

/-- Common nonlinear density $S(x) = \sum_{j=1}^N u_j(x)^2$ of a profile `u : Fin N → ℝ → ℝ`. -/
def nlsDensity {N : ℕ} (u : Fin N → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin N, (u j x) ^ 2

/-- Definitional unfolding of `nlsDensity`. -/
theorem nlsDensity_def {N : ℕ} (u : Fin N → ℝ → ℝ) (x : ℝ) :
    nlsDensity u x = ∑ j : Fin N, (u j x) ^ 2 := by
  rfl

@[simp, grind =]
theorem nlsDensity_apply {N : ℕ} (u : Fin N → ℝ → ℝ) (x : ℝ) :
    nlsDensity u x = ∑ j : Fin N, (u j x) ^ 2 := by
  rfl

/-- Nonnegativity of the nonlinear density `0 ≤ nlsDensity u x`. -/
theorem nlsDensity_nonneg {N : ℕ} (u : Fin N → ℝ → ℝ) (x : ℝ) :
    0 ≤ nlsDensity u x :=
  Finset.sum_nonneg fun j _ ↦ sq_nonneg (u j x)

/-- For `u : H1RN N`, the Morrey nonlinear density `nlsDensity (fun j ↦ h1Rep (u j))` is continuous
on `ℝ`. -/
theorem continuous_nlsDensity_h1Rep {N : ℕ} (u : H1RN N) :
    Continuous (nlsDensity fun j ↦ h1Rep (u j)) := by
  unfold nlsDensity
  exact continuous_finsetSum Finset.univ fun j _ ↦ (continuous_h1Rep (u j)).pow 2

/-- Integrability of `nlsDensity (fun j ↦ h1Rep (u j))` on `(ℝ, volume)`. -/
theorem integrable_nlsDensity_h1Rep {N : ℕ} (u : H1RN N) :
    Integrable (nlsDensity fun j ↦ h1Rep (u j)) volume := by
  unfold nlsDensity
  exact integrable_finsetSum Finset.univ fun j _ ↦ integrable_sq_h1Rep (u j)

/-- Weak (distributional) $H^1(\mathbb{R})^N$ solution predicate for the $N$-component cubic NLS
system $-u_i'' - 2\bigl(\sum_{j=1}^N u_j^2\bigr) u_i = \mu_i u_i$ in $\mathbb{R}$: tested against
every $\varphi \in \mathcal{D}(\mathbb{R})$,
$$\int_{\mathbb{R}} \varphi' u_i' \, dx
  = \int_{\mathbb{R}} \varphi \bigl(2 S u_i + \mu_i u_i\bigr) \, dx.$$ -/
def IsNLSSolution {N : ℕ} (μ : Fin N → ℝ) (u : H1RN N) : Prop :=
  ∀ i : Fin N, ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
    ∫ x, deriv (φ : ℝ → ℝ) x * TauCeti.h1DerivL (u i) x =
      ∫ x, (φ : ℝ → ℝ) x *
        (2 * nlsDensity (fun j ↦ h1Rep (u j)) x * h1Rep (u i) x + μ i * h1Rep (u i) x)

/-- Definitional unfolding of `IsNLSSolution`. -/
theorem isNLSSolution_def {N : ℕ} (μ : Fin N → ℝ) (u : H1RN N) :
    IsNLSSolution μ u =
      ∀ i : Fin N, ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
        ∫ x, deriv (φ : ℝ → ℝ) x * TauCeti.h1DerivL (u i) x =
          ∫ x, (φ : ℝ → ℝ) x *
            (2 * nlsDensity (fun j ↦ h1Rep (u j)) x * h1Rep (u i) x + μ i * h1Rep (u i) x) := by
  rfl

@[simp, grind =]
theorem isNLSSolution_iff {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N} :
    IsNLSSolution μ u ↔
      ∀ i : Fin N, ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
        ∫ x, deriv (φ : ℝ → ℝ) x * TauCeti.h1DerivL (u i) x =
          ∫ x, (φ : ℝ → ℝ) x *
            (2 * nlsDensity (fun j ↦ h1Rep (u j)) x * h1Rep (u i) x + μ i * h1Rep (u i) x) :=
  Iff.rfl

/-- Classical pointwise $C^2(\mathbb{R})$ solution predicate for the $N$-component cubic NLS system
$-u_i'' - 2\bigl(\sum_{j=1}^N u_j^2\bigr) u_i = \mu_i u_i$ on $\mathbb{R}$. -/
def IsClassicalNLSSolution {N : ℕ} (μ : Fin N → ℝ) (u : Fin N → ℝ → ℝ) : Prop :=
  (∀ i : Fin N, ContDiff ℝ 2 (u i)) ∧
    ∀ i : Fin N, ∀ x : ℝ,
      -iteratedDeriv 2 (u i) x - 2 * nlsDensity u x * u i x = μ i * u i x

/-- Definitional unfolding of `IsClassicalNLSSolution`. -/
theorem isClassicalNLSSolution_def {N : ℕ} (μ : Fin N → ℝ) (u : Fin N → ℝ → ℝ) :
    IsClassicalNLSSolution μ u =
      ((∀ i : Fin N, ContDiff ℝ 2 (u i)) ∧
        ∀ i : Fin N, ∀ x : ℝ,
          -iteratedDeriv 2 (u i) x - 2 * nlsDensity u x * u i x = μ i * u i x) := by
  rfl

@[simp, grind =]
theorem isClassicalNLSSolution_iff {N : ℕ} {μ : Fin N → ℝ} {u : Fin N → ℝ → ℝ} :
    IsClassicalNLSSolution μ u ↔
      (∀ i : Fin N, ContDiff ℝ 2 (u i)) ∧
        ∀ i : Fin N, ∀ x : ℝ,
          -iteratedDeriv 2 (u i) x - 2 * nlsDensity u x * u i x = μ i * u i x :=
  Iff.rfl

/-- Rearranged ODE form $u_i'' + 2 S u_i + \mu_i u_i = 0$ of `IsClassicalNLSSolution`. -/
theorem IsClassicalNLSSolution.deriv_deriv_eq {N : ℕ} {μ : Fin N → ℝ} {u : Fin N → ℝ → ℝ}
    (h : IsClassicalNLSSolution μ u) (i : Fin N) (x : ℝ) :
    deriv (deriv (u i)) x = -(2 * nlsDensity u x * u i x + μ i * u i x) := by
  have hi := h.2 i x
  rw [iteratedDeriv_succ, iteratedDeriv_one] at hi
  linarith

/-- The zero profile is a weak solution of the NLS system. -/
theorem isNLSSolution_zero {N : ℕ} (μ : Fin N → ℝ) : IsNLSSolution μ (0 : H1RN N) := by
  intro i φ
  simp [nlsDensity]

/-- First elliptic bootstrap step: every weak $H^1(\mathbb{R})^N$ solution `u` has `C²(ℝ)` Morrey
representatives `h1Rep (u i)` satisfying the classical NLS equation everywhere. -/
theorem IsNLSSolution.isClassicalNLSSolution_h1Rep {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N}
    (hu : IsNLSSolution μ u) :
    IsClassicalNLSSolution μ (fun i ↦ h1Rep (u i)) := by
  have hstep : ∀ i : Fin N, ContDiff ℝ 2 (h1Rep (u i)) ∧
      ∀ x, deriv (deriv (h1Rep (u i))) x =
        -(2 * nlsDensity (fun j ↦ h1Rep (u j)) x * h1Rep (u i) x + μ i * h1Rep (u i) x) := by
    intro i
    let g : ℝ → ℝ := fun x ↦
      -(2 * nlsDensity (fun j ↦ h1Rep (u j)) x * h1Rep (u i) x + μ i * h1Rep (u i) x)
    have hg : Continuous g := by
      have hS := continuous_nlsDensity_h1Rep u
      have hi := continuous_h1Rep (u i)
      fun_prop
    have hweak : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
        ∫ x, deriv (φ : ℝ → ℝ) x * TauCeti.h1DerivL (u i) x = -∫ x, (φ : ℝ → ℝ) x * g x := by
      intro φ
      rw [hu i φ]
      have heq : (fun x ↦ (φ : ℝ → ℝ) x * g x) =
          fun x ↦ -((φ : ℝ → ℝ) x *
            (2 * nlsDensity (fun j ↦ h1Rep (u j)) x * h1Rep (u i) x + μ i * h1Rep (u i) x)) := by
        ext x; dsimp only [g]; ring
      rw [heq, integral_neg, neg_neg]
    obtain ⟨hc2, hd2, -⟩ := contDiff_two_h1Rep_of_weak_second_deriv hg hweak
    exact ⟨hc2, hd2⟩
  refine ⟨fun i ↦ (hstep i).1, fun i x ↦ ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, (hstep i).2 x]
  ring

/-- Higher bootstrap induction: any classical $C^2(\mathbb{R})$ solution of the cubic NLS system is
actually smooth ($C^\infty(\mathbb{R})$) in every component. -/
theorem IsClassicalNLSSolution.contDiff_top {N : ℕ} {μ : Fin N → ℝ} {u : Fin N → ℝ → ℝ}
    (hu : IsClassicalNLSSolution μ u) :
    ∀ i : Fin N, ContDiff ℝ (⊤ : ℕ∞) (u i) := by
  have hnat : ∀ k : ℕ, ∀ i : Fin N, ContDiff ℝ k (u i) := by
    intro k
    induction k with
    | zero => exact fun i ↦ (hu.1 i).of_le (by simp)
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · exact fun i ↦ (hu.1 i).of_le (by norm_num)
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        intro i
        have hderiv2 : deriv (deriv (u i)) =
            fun x ↦ -(2 * (∑ j : Fin N, (u j x) ^ 2) * u i x + μ i * u i x) := by
          ext x; exact hu.deriv_deriv_eq i x
        have ih_m : ∀ j : Fin N, ContDiff ℝ m (u j) :=
          fun j ↦ (ih j).of_le (by exact_mod_cast Nat.le_succ m)
        have hrhs : ContDiff ℝ m (deriv (deriv (u i))) := by
          rw [hderiv2]
          have hsum : ContDiff ℝ m (fun x ↦ ∑ j : Fin N, (u j x) ^ 2) :=
            ContDiff.sum fun j _ ↦ (ih_m j).pow 2
          exact (((contDiff_const.mul hsum).mul (ih_m i)).add (contDiff_const.mul (ih_m i))).neg
        have hd1 : ContDiff ℝ (m + 1) (deriv (u i)) :=
          contDiff_succ_iff_deriv.mpr
            ⟨(hu.1 i).deriv'.differentiable one_ne_zero, by simp, hrhs⟩
        exact contDiff_succ_iff_deriv.mpr
          ⟨(hu.1 i).differentiable (by norm_num), by simp, hd1⟩
  exact fun i ↦ contDiff_infty.mpr fun k ↦ hnat k i

/-- **Smoothness ($C^\infty(\mathbb{R})$) of weak $H^1(\mathbb{R})^N$ NLS solutions**: for every
weak solution `u : H1RN N`, each Morrey representative `h1Rep (u i)` belongs to
$C^\infty(\mathbb{R})$. -/
theorem IsNLSSolution.contDiff_h1Rep {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N}
    (hu : IsNLSSolution μ u) (i : Fin N) :
    ContDiff ℝ (⊤ : ℕ∞) (h1Rep (u i)) :=
  hu.isClassicalNLSSolution_h1Rep.contDiff_top i

/-- Almost-everywhere identification `TauCeti.h1DerivL (u i) =ᵐ deriv (h1Rep (u i))` for any weak
NLS solution `u`. -/
theorem IsNLSSolution.h1DerivL_ae_eq_deriv {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N}
    (hu : IsNLSSolution μ u) (i : Fin N) :
    (TauCeti.h1DerivL (u i) : ℝ → ℝ) =ᵐ[volume] deriv (h1Rep (u i)) :=
  h1DerivL_ae_eq_deriv_h1Rep ((hu.contDiff_h1Rep i).of_le (by simp))

/-- Every `H1RN N` tuple whose Morrey representatives satisfy `IsClassicalNLSSolution` is a weak
`IsNLSSolution`. -/
theorem isNLSSolution_of_classical_h1Rep {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N}
    (hcl : IsClassicalNLSSolution μ (fun i ↦ h1Rep (u i))) :
    IsNLSSolution μ u := by
  intro i φ
  have hc2 : ContDiff ℝ 2 (h1Rep (u i)) := hcl.1 i
  have hc1_deriv : ContDiff ℝ 1 (deriv (h1Rep (u i))) := hc2.deriv'
  have hline : TauCeti.HasWeakLineDerivOn volume (⊤ : Opens ℝ)
      (deriv (h1Rep (u i))) (deriv (deriv (h1Rep (u i)))) 1 :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hc1_deriv.continuous.locallyIntegrable.locallyIntegrableOn _)
      ((hc1_deriv.continuous_deriv le_rfl).locallyIntegrable.locallyIntegrableOn _)
      (fun x _ ↦ by
        simpa only [fderiv_apply_one_eq_deriv] using
          (hc1_deriv.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt 1)
  have hibp := hline.integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hae := h1DerivL_ae_eq_deriv_h1Rep (hc2.of_le (by norm_num))
  have hlhs : ∫ x, deriv (φ : ℝ → ℝ) x * TauCeti.h1DerivL (u i) x =
      ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • deriv (h1Rep (u i)) x :=
    integral_congr_ae (hae.mono fun x hx ↦ by
      dsimp only
      rw [hx, (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
        fderiv_apply_one_eq_deriv, smul_eq_mul])
  rw [hlhs, hibp]
  have hrhs : -∫ x, (φ : ℝ → ℝ) x • deriv (deriv (h1Rep (u i))) x =
      ∫ x, (φ : ℝ → ℝ) x * (-deriv (deriv (h1Rep (u i))) x) := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [smul_eq_mul])
  rw [hrhs]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [hcl.deriv_deriv_eq i x, neg_neg]

/-- **Equivalence of weak and classical NLS solutions on $H^1(\mathbb{R})^N$**: `IsNLSSolution μ u`
holds if and only if the Morrey representative tuple `fun i ↦ h1Rep (u i)` satisfies
`IsClassicalNLSSolution μ`. -/
theorem isNLSSolution_iff_classical_h1Rep {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N} :
    IsNLSSolution μ u ↔ IsClassicalNLSSolution μ (fun i ↦ h1Rep (u i)) :=
  ⟨IsNLSSolution.isClassicalNLSSolution_h1Rep, isNLSSolution_of_classical_h1Rep⟩

/-- Every component `u i` of a weak NLS solution has second classical derivative in
$L^2(\mathbb{R})$, because `deriv (deriv (h1Rep (u i))) = -(2 S u_i + μ_i u_i) ∈ L²(ℝ)`. -/
theorem IsNLSSolution.memLp_two_deriv_deriv_h1Rep {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N}
    (hu : IsNLSSolution μ u) (i : Fin N) :
    MemLp (deriv (deriv (h1Rep (u i)))) 2 (volume : Measure ℝ) := by
  have hcl := hu.isClassicalNLSSolution_h1Rep
  have heq : deriv (deriv (h1Rep (u i))) =
      fun x ↦ -(2 * nlsDensity (fun j ↦ h1Rep (u j)) x * h1Rep (u i) x +
        μ i * h1Rep (u i) x) := by
    ext x; exact hcl.deriv_deriv_eq i x
  rw [heq]
  let M : ℝ := 2 * ∑ j : Fin N, ‖h1RepBCF (u j)‖ ^ 2
  have hM_nn : 0 ≤ M := mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  have hM : ∀ x, |2 * nlsDensity (fun j ↦ h1Rep (u j)) x| ≤ M := fun x ↦ by
    rw [nlsDensity_apply, abs_of_nonneg
      (mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ ↦ sq_nonneg _))]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) zero_le_two
    exact sq_le_sq.mpr ((abs_h1Rep_le_norm (u j) x).trans (le_abs_self _))
  have hmeas1 : AEStronglyMeasurable
      (fun x ↦ 2 * nlsDensity (fun j ↦ h1Rep (u j)) x * h1Rep (u i) x) volume :=
    ((continuous_const.mul (continuous_nlsDensity_h1Rep u)).mul
      (continuous_h1Rep (u i))).aestronglyMeasurable
  have hterm1 : MemLp (fun x ↦ 2 * nlsDensity (fun j ↦ h1Rep (u j)) x * h1Rep (u i) x)
      2 volume := by
    refine ((memLp_two_h1Rep (u i)).norm.const_mul M).mono' hmeas1
      (Eventually.of_forall fun x ↦ ?_)
    change |2 * nlsDensity (fun j ↦ h1Rep (u j)) x * h1Rep (u i) x| ≤ M * |h1Rep (u i) x|
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _)
  have hterm2 : MemLp (fun x ↦ μ i * h1Rep (u i) x) 2 volume :=
    (memLp_two_h1Rep (u i)).const_mul (μ i)
  exact (hterm1.add hterm2).neg

/-- Canonical `H²(ℝ)` (`TauCeti.Wkp volume ⊤ 2 2`) lift of each component `u i` of a weak NLS
solution `u : H1RN N`, whose forgetful `H¹(ℝ)` projection recovers `u i`. -/
def IsNLSSolution.toH2 {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N}
    (hu : IsNLSSolution μ u) (i : Fin N) : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 2 :=
  TauCeti.h2OfContDiff ((hu.contDiff_h1Rep i).of_le (by simp))
    (memLp_two_h1Rep (u i))
    ((Lp.memLp (TauCeti.h1DerivL (u i))).ae_eq (hu.h1DerivL_ae_eq_deriv i))
    (hu.memLp_two_deriv_deriv_h1Rep i)

/-- The `H¹(ℝ)` projection of `hu.toH2 i` is equal to `u i`. -/
@[grind =]
theorem IsNLSSolution.h2ToH1L_toH2 {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N}
    (hu : IsNLSSolution μ u) (i : Fin N) :
    TauCeti.h2ToH1L (hu.toH2 i) = u i := by
  apply TauCeti.h1ValueL_injective
  rw [← TauCeti.h2ValueL_apply]
  unfold IsNLSSolution.toH2
  apply Lp.ext
  exact (TauCeti.h2ValueL_h2OfContDiff_ae _ _ _ _).trans (h1ValueL_ae_eq_h1Rep (u i)).symm

/-- Almost-everywhere eigenvalue identity for the negative Laplacian `realLineNegLaplacianPMap` on
each component `hu.toH2 i`: `(-d²/dx²)(u_i) - 2 S u_i = μ_i u_i` almost everywhere on `ℝ`. -/
theorem IsNLSSolution.realLineNegLaplacianPMap_ae {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N}
    (hu : IsNLSSolution μ u) (i : Fin N) :
    (TauCeti.realLineNegLaplacianPMap
      ⟨TauCeti.h2ValueL (hu.toH2 i),
        TauCeti.h2ValueL_mem_domain_realLineNegLaplacianPMap (hu.toH2 i)⟩ : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ 2 * nlsDensity (fun j ↦ h1Rep (u j)) x * h1Rep (u i) x +
        μ i * h1Rep (u i) x := by
  rw [TauCeti.realLineNegLaplacianPMap_apply_h2ValueL]
  have hd2_ae : (TauCeti.h2SecondDerivL (hu.toH2 i) : ℝ → ℝ) =ᵐ[volume]
      deriv (deriv (h1Rep (u i))) := by
    unfold IsNLSSolution.toH2
    exact TauCeti.h2SecondDerivL_h2OfContDiff_ae _ _ _ _
  filter_upwards [Lp.coeFn_neg (TauCeti.h2SecondDerivL (hu.toH2 i)), hd2_ae] with x hneg hd2
  rw [hneg, Pi.neg_apply, hd2, hu.isClassicalNLSSolution_h1Rep.deriv_deriv_eq i x, neg_neg]

/-! ### Section 4: Linearized operator $\mathcal{L}_U$ and its $H^1(\mathbb{R})^N$ kernel -/

/-- Classical pointwise linearized operator $\mathcal{L}_U$ around a profile `U : Fin N → ℝ → ℝ`:
$$(\mathcal{L}_U \phi)_i(x)
  = -\phi_i''(x) - \mu_i \phi_i(x) - 2\left(\sum_{j=1}^N U_j(x)^2\right) \phi_i(x)
    - 4 U_i(x) \sum_{j=1}^N U_j(x) \phi_j(x).$$ -/
def linearizedOp {N : ℕ} (μ : Fin N → ℝ) (U : Fin N → ℝ → ℝ) (φ : Fin N → ℝ → ℝ)
    (i : Fin N) (x : ℝ) : ℝ :=
  -iteratedDeriv 2 (φ i) x - μ i * φ i x - 2 * nlsDensity U x * φ i x -
    4 * U i x * ∑ j : Fin N, U j x * φ j x

/-- Definitional unfolding of `linearizedOp`. -/
theorem linearizedOp_def {N : ℕ} (μ : Fin N → ℝ) (U φ : Fin N → ℝ → ℝ) (i : Fin N) (x : ℝ) :
    linearizedOp μ U φ i x =
      -iteratedDeriv 2 (φ i) x - μ i * φ i x - 2 * nlsDensity U x * φ i x -
        4 * U i x * ∑ j : Fin N, U j x * φ j x := by
  rfl

@[simp, grind =]
theorem linearizedOp_apply {N : ℕ} (μ : Fin N → ℝ) (U φ : Fin N → ℝ → ℝ) (i : Fin N) (x : ℝ) :
    linearizedOp μ U φ i x =
      -iteratedDeriv 2 (φ i) x - μ i * φ i x - 2 * nlsDensity U x * φ i x -
        4 * U i x * ∑ j : Fin N, U j x * φ j x := by
  rfl

/-- Weak (distributional) $H^1(\mathbb{R})^N$ kernel predicate $\mathcal{L}_U \phi = 0$ around
`U : H1RN N`: for each component $i$ and every test function $\psi \in \mathcal{D}(\mathbb{R})$,
$$\int_{\mathbb{R}} \psi' \phi_i' \, dx
  = \int_{\mathbb{R}} \psi \left(\mu_i \phi_i + 2 S_U \phi_i
      + 4 U_i \sum_{j=1}^N U_j \phi_j\right) dx.$$ -/
def IsLinearizedKernel {N : ℕ} (μ : Fin N → ℝ) (U φ : H1RN N) : Prop :=
  ∀ i : Fin N, ∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
    ∫ x, deriv (ψ : ℝ → ℝ) x * TauCeti.h1DerivL (φ i) x =
      ∫ x, (ψ : ℝ → ℝ) x *
        (μ i * h1Rep (φ i) x + 2 * nlsDensity (fun j ↦ h1Rep (U j)) x * h1Rep (φ i) x +
          4 * h1Rep (U i) x * ∑ j : Fin N, h1Rep (U j) x * h1Rep (φ j) x)

/-- Definitional unfolding of `IsLinearizedKernel`. -/
theorem isLinearizedKernel_def {N : ℕ} (μ : Fin N → ℝ) (U φ : H1RN N) :
    IsLinearizedKernel μ U φ =
      ∀ i : Fin N, ∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
        ∫ x, deriv (ψ : ℝ → ℝ) x * TauCeti.h1DerivL (φ i) x =
          ∫ x, (ψ : ℝ → ℝ) x *
            (μ i * h1Rep (φ i) x + 2 * nlsDensity (fun j ↦ h1Rep (U j)) x * h1Rep (φ i) x +
              4 * h1Rep (U i) x * ∑ j : Fin N, h1Rep (U j) x * h1Rep (φ j) x) := by
  rfl

@[simp, grind =]
theorem isLinearizedKernel_iff {N : ℕ} {μ : Fin N → ℝ} {U φ : H1RN N} :
    IsLinearizedKernel μ U φ ↔
      ∀ i : Fin N, ∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
        ∫ x, deriv (ψ : ℝ → ℝ) x * TauCeti.h1DerivL (φ i) x =
          ∫ x, (ψ : ℝ → ℝ) x *
            (μ i * h1Rep (φ i) x + 2 * nlsDensity (fun j ↦ h1Rep (U j)) x * h1Rep (φ i) x +
              4 * h1Rep (U i) x * ∑ j : Fin N, h1Rep (U j) x * h1Rep (φ j) x) :=
  Iff.rfl

/-- Every element `φ` of the weak $H^1(\mathbb{R})^N$ kernel of $\mathcal{L}_U$ has `C²(ℝ)` Morrey
representatives satisfying `linearizedOp μ (fun j ↦ h1Rep (U j)) (fun j ↦ h1Rep (φ j)) = 0`
pointwise on $\mathbb{R}$. -/
theorem IsLinearizedKernel.contDiff_two_and_linearizedOp_eq_zero {N : ℕ} {μ : Fin N → ℝ}
    {U φ : H1RN N} (hφ : IsLinearizedKernel μ U φ) :
    (∀ i : Fin N, ContDiff ℝ 2 (h1Rep (φ i))) ∧
      ∀ i : Fin N, ∀ x : ℝ,
        linearizedOp μ (fun j ↦ h1Rep (U j)) (fun j ↦ h1Rep (φ j)) i x = 0 := by
  have hstep : ∀ i : Fin N, ContDiff ℝ 2 (h1Rep (φ i)) ∧
      ∀ x, deriv (deriv (h1Rep (φ i))) x =
        -(μ i * h1Rep (φ i) x + 2 * nlsDensity (fun j ↦ h1Rep (U j)) x * h1Rep (φ i) x +
          4 * h1Rep (U i) x * ∑ j : Fin N, h1Rep (U j) x * h1Rep (φ j) x) := by
    intro i
    let g : ℝ → ℝ := fun x ↦
      -(μ i * h1Rep (φ i) x + 2 * nlsDensity (fun j ↦ h1Rep (U j)) x * h1Rep (φ i) x +
        4 * h1Rep (U i) x * ∑ j : Fin N, h1Rep (U j) x * h1Rep (φ j) x)
    have hg : Continuous g := by
      have hSU := continuous_nlsDensity_h1Rep U
      have hUi := continuous_h1Rep (U i)
      have hφi := continuous_h1Rep (φ i)
      have hsum : Continuous (fun x ↦ ∑ j : Fin N, h1Rep (U j) x * h1Rep (φ j) x) :=
        continuous_finsetSum Finset.univ fun j _ ↦
          (continuous_h1Rep (U j)).mul (continuous_h1Rep (φ j))
      fun_prop
    have hweak : ∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
        ∫ x, deriv (ψ : ℝ → ℝ) x * TauCeti.h1DerivL (φ i) x = -∫ x, (ψ : ℝ → ℝ) x * g x := by
      intro ψ
      rw [hφ i ψ]
      have heq : (fun x ↦ (ψ : ℝ → ℝ) x * g x) =
          fun x ↦ -((ψ : ℝ → ℝ) x *
            (μ i * h1Rep (φ i) x + 2 * nlsDensity (fun j ↦ h1Rep (U j)) x * h1Rep (φ i) x +
              4 * h1Rep (U i) x * ∑ j : Fin N, h1Rep (U j) x * h1Rep (φ j) x)) := by
        ext x; dsimp only [g]; ring
      rw [heq, integral_neg, neg_neg]
    obtain ⟨hc2, hd2, -⟩ := contDiff_two_h1Rep_of_weak_second_deriv hg hweak
    exact ⟨hc2, hd2⟩
  refine ⟨fun i ↦ (hstep i).1, fun i x ↦ ?_⟩
  rw [linearizedOp_apply, iteratedDeriv_succ, iteratedDeriv_one, (hstep i).2 x]
  ring

/-- **Equivalence of weak and classical linearized kernel membership**: `IsLinearizedKernel μ U φ`
holds if and only if each `h1Rep (φ i)` is `C²(ℝ)` and `linearizedOp` vanishes everywhere. -/
theorem isLinearizedKernel_iff_linearizedOp_eq_zero {N : ℕ} {μ : Fin N → ℝ} {U φ : H1RN N} :
    IsLinearizedKernel μ U φ ↔
      (∀ i : Fin N, ContDiff ℝ 2 (h1Rep (φ i))) ∧
        ∀ i : Fin N, ∀ x : ℝ,
          linearizedOp μ (fun j ↦ h1Rep (U j)) (fun j ↦ h1Rep (φ j)) i x = 0 := by
  refine ⟨IsLinearizedKernel.contDiff_two_and_linearizedOp_eq_zero, ?_⟩
  rintro ⟨hc2, hop⟩ i ψ
  have hc1_deriv : ContDiff ℝ 1 (deriv (h1Rep (φ i))) := (hc2 i).deriv'
  have hline : TauCeti.HasWeakLineDerivOn volume (⊤ : Opens ℝ)
      (deriv (h1Rep (φ i))) (deriv (deriv (h1Rep (φ i)))) 1 :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hc1_deriv.continuous.locallyIntegrable.locallyIntegrableOn _)
      ((hc1_deriv.continuous_deriv le_rfl).locallyIntegrable.locallyIntegrableOn _)
      (fun x _ ↦ by
        simpa only [fderiv_apply_one_eq_deriv] using
          (hc1_deriv.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt 1)
  have hibp := hline.integral_lineDeriv_smul_eq_neg_integral_smul ψ
  have hae := h1DerivL_ae_eq_deriv_h1Rep ((hc2 i).of_le (by norm_num))
  have hlhs : ∫ x, deriv (ψ : ℝ → ℝ) x * TauCeti.h1DerivL (φ i) x =
      ∫ x, lineDeriv ℝ (ψ : ℝ → ℝ) x 1 • deriv (h1Rep (φ i)) x :=
    integral_congr_ae (hae.mono fun x hx ↦ by
      dsimp only
      rw [hx, (ψ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
        fderiv_apply_one_eq_deriv, smul_eq_mul])
  rw [hlhs, hibp]
  have hrhs : -∫ x, (ψ : ℝ → ℝ) x • deriv (deriv (h1Rep (φ i))) x =
      ∫ x, (ψ : ℝ → ℝ) x * (-deriv (deriv (h1Rep (φ i))) x) := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [smul_eq_mul])
  rw [hrhs]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hx := hop i x
  rw [linearizedOp_apply, iteratedDeriv_succ, iteratedDeriv_one] at hx
  congr 1
  linarith

/-- When `U` is a weak NLS solution (hence smooth), every `φ` in the linearized kernel
`IsLinearizedKernel μ U φ` is smooth ($C^\infty(\mathbb{R})$) in every component. -/
theorem IsLinearizedKernel.contDiff_top_of_isNLSSolution {N : ℕ} {μ : Fin N → ℝ}
    {U φ : H1RN N} (hU : IsNLSSolution μ U) (hφ : IsLinearizedKernel μ U φ) :
    ∀ i : Fin N, ContDiff ℝ (⊤ : ℕ∞) (h1Rep (φ i)) := by
  obtain ⟨hc2, hop⟩ := hφ.contDiff_two_and_linearizedOp_eq_zero
  have hU_smooth : ∀ j : Fin N, ContDiff ℝ (⊤ : ℕ∞) (h1Rep (U j)) := hU.contDiff_h1Rep
  have hnat : ∀ k : ℕ, ∀ i : Fin N, ContDiff ℝ k (h1Rep (φ i)) := by
    intro k
    induction k with
    | zero => exact fun i ↦ (hc2 i).of_le (by simp)
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · exact fun i ↦ (hc2 i).of_le (by norm_num)
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        intro i
        have hderiv2 : deriv (deriv (h1Rep (φ i))) = fun x ↦
            -(μ i * h1Rep (φ i) x +
              2 * (∑ j : Fin N, (h1Rep (U j) x) ^ 2) * h1Rep (φ i) x +
              4 * h1Rep (U i) x * ∑ j : Fin N, h1Rep (U j) x * h1Rep (φ j) x) := by
          ext x
          have hx := hop i x
          rw [linearizedOp_apply, iteratedDeriv_succ, iteratedDeriv_one, nlsDensity_apply] at hx
          linarith
        have ih_m : ∀ j : Fin N, ContDiff ℝ m (h1Rep (φ j)) :=
          fun j ↦ (ih j).of_le (by exact_mod_cast Nat.le_succ m)
        have hU_m : ∀ j : Fin N, ContDiff ℝ m (h1Rep (U j)) :=
          fun j ↦ (hU_smooth j).of_le (by simp)
        have hrhs : ContDiff ℝ m (deriv (deriv (h1Rep (φ i)))) := by
          rw [hderiv2]
          have hSU : ContDiff ℝ m (fun x ↦ ∑ j : Fin N, (h1Rep (U j) x) ^ 2) :=
            ContDiff.sum fun j _ ↦ (hU_m j).pow 2
          have hcross : ContDiff ℝ m (fun x ↦ ∑ j : Fin N, h1Rep (U j) x * h1Rep (φ j) x) :=
            ContDiff.sum fun j _ ↦ (hU_m j).mul (ih_m j)
          exact (((contDiff_const.mul (ih_m i)).add ((contDiff_const.mul hSU).mul (ih_m i))).add
            ((contDiff_const.mul (hU_m i)).mul hcross)).neg
        have hd1 : ContDiff ℝ (m + 1) (deriv (h1Rep (φ i))) :=
          contDiff_succ_iff_deriv.mpr
            ⟨(hc2 i).deriv'.differentiable one_ne_zero, by simp, hrhs⟩
        exact contDiff_succ_iff_deriv.mpr
          ⟨(hc2 i).differentiable (by norm_num), by simp, hd1⟩
  exact fun i ↦ contDiff_infty.mpr fun k ↦ hnat k i

private lemma integrable_linearized_rhs {N : ℕ} (μ : Fin N → ℝ) (U φ : H1RN N) (i : Fin N)
    (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Integrable (fun x ↦ (ψ : ℝ → ℝ) x *
      (μ i * h1Rep (φ i) x + 2 * nlsDensity (fun j ↦ h1Rep (U j)) x * h1Rep (φ i) x +
        4 * h1Rep (U i) x * ∑ j : Fin N, h1Rep (U j) x * h1Rep (φ j) x)) volume := by
  have hcont : Continuous (fun x ↦
      μ i * h1Rep (φ i) x + 2 * nlsDensity (fun j ↦ h1Rep (U j)) x * h1Rep (φ i) x +
        4 * h1Rep (U i) x * ∑ j : Fin N, h1Rep (U j) x * h1Rep (φ j) x) := by
    have hSU := continuous_nlsDensity_h1Rep U
    have hUi := continuous_h1Rep (U i)
    have hφi := continuous_h1Rep (φ i)
    have hsum : Continuous (fun x ↦ ∑ j : Fin N, h1Rep (U j) x * h1Rep (φ j) x) :=
      continuous_finsetSum Finset.univ fun j _ ↦
        (continuous_h1Rep (U j)).mul (continuous_h1Rep (φ j))
    fun_prop
  simpa only [smul_eq_mul] using ψ.integrable_smul (hcont.locallyIntegrable.locallyIntegrableOn _)

private lemma integrable_deriv_test_mul_h1DerivL (w : H1R) (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Integrable (fun x ↦ deriv (ψ : ℝ → ℝ) x * TauCeti.h1DerivL w x) volume := by
  have hloc : LocallyIntegrableOn (TauCeti.h1DerivL w : ℝ → ℝ) (⊤ : Opens ℝ) volume :=
    ((Lp.memLp (TauCeti.h1DerivL w)).locallyIntegrable (by norm_num)).locallyIntegrableOn _
  have hint := TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hloc ψ 1
  refine hint.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [(ψ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
    fderiv_apply_one_eq_deriv, smul_eq_mul]

/-- Bundled $\mathbb{R}$-submodule $\ker_{H^1(\mathbb{R})^N} \mathcal{L}_U \le H1RN N$
of weak linearized kernel elements around `U : H1RN N`. -/
def h1KernelSubmodule {N : ℕ} (μ : Fin N → ℝ) (U : H1RN N) : Submodule ℝ (H1RN N) where
  carrier := {φ | IsLinearizedKernel μ U φ}
  zero_mem' := by
    intro i ψ
    simp
  add_mem' {φ₁ φ₂} h₁ h₂ := by
    intro i ψ
    have hadd : TauCeti.h1DerivL ((φ₁ + φ₂) i) =
        TauCeti.h1DerivL (φ₁ i) + TauCeti.h1DerivL (φ₂ i) :=
      map_add TauCeti.h1DerivL (φ₁ i) (φ₂ i)
    have hlhs : ∫ x, deriv (ψ : ℝ → ℝ) x * TauCeti.h1DerivL ((φ₁ + φ₂) i) x =
        (∫ x, deriv (ψ : ℝ → ℝ) x * TauCeti.h1DerivL (φ₁ i) x) +
          ∫ x, deriv (ψ : ℝ → ℝ) x * TauCeti.h1DerivL (φ₂ i) x := by
      rw [hadd]
      have hae : (fun x ↦ deriv (ψ : ℝ → ℝ) x *
          ((TauCeti.h1DerivL (φ₁ i) + TauCeti.h1DerivL (φ₂ i) : Lp ℝ 2 volume) x)) =ᵐ[volume]
          (fun x ↦ deriv (ψ : ℝ → ℝ) x * TauCeti.h1DerivL (φ₁ i) x +
            deriv (ψ : ℝ → ℝ) x * TauCeti.h1DerivL (φ₂ i) x) := by
        filter_upwards [Lp.coeFn_add (TauCeti.h1DerivL (φ₁ i)) (TauCeti.h1DerivL (φ₂ i))] with x hx
        rw [hx, Pi.add_apply, mul_add]
      rw [integral_congr_ae hae, integral_add (integrable_deriv_test_mul_h1DerivL (φ₁ i) ψ)
        (integrable_deriv_test_mul_h1DerivL (φ₂ i) ψ)]
    rw [hlhs, h₁ i ψ, h₂ i ψ, ← integral_add (integrable_linearized_rhs μ U φ₁ i ψ)
      (integrable_linearized_rhs μ U φ₂ i ψ)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    simp only [h1Rep_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  smul_mem' c {φ} hφ := by
    intro i ψ
    have hsmul : TauCeti.h1DerivL ((c • φ) i) = c • TauCeti.h1DerivL (φ i) :=
      map_smul TauCeti.h1DerivL c (φ i)
    have hlhs : ∫ x, deriv (ψ : ℝ → ℝ) x * TauCeti.h1DerivL ((c • φ) i) x =
        c * ∫ x, deriv (ψ : ℝ → ℝ) x * TauCeti.h1DerivL (φ i) x := by
      rw [hsmul]
      have hae : (fun x ↦ deriv (ψ : ℝ → ℝ) x * ((c • TauCeti.h1DerivL (φ i) : Lp ℝ 2 volume) x))
          =ᵐ[volume] fun x ↦ c * (deriv (ψ : ℝ → ℝ) x * TauCeti.h1DerivL (φ i) x) := by
        filter_upwards [Lp.coeFn_smul c (TauCeti.h1DerivL (φ i))] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]
        ring
      rw [integral_congr_ae hae, integral_const_mul]
    rw [hlhs, hφ i ψ, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.smul_apply]
    simp only [h1Rep_smul, Pi.smul_apply, smul_eq_mul]
    have hsum : (∑ j : Fin N, h1Rep (U j) x * (c * h1Rep (φ j) x)) =
        c * ∑ j : Fin N, h1Rep (U j) x * h1Rep (φ j) x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    ring

/-- Membership in `h1KernelSubmodule μ U` is `IsLinearizedKernel μ U`. -/
@[simp, grind =]
theorem mem_h1KernelSubmodule_iff {N : ℕ} {μ : Fin N → ℝ} {U φ : H1RN N} :
    φ ∈ h1KernelSubmodule μ U ↔ IsLinearizedKernel μ U φ :=
  Iff.rfl

/-! ### Section 5: Global second-order Cauchy uniqueness & $H^1(\mathbb{R})$ Wronskian vanishing -/

/-- **Global Cauchy uniqueness for coupled linear second-order ODE systems on $\mathbb{R}$**:
if `z : Fin N → ℝ → ℝ` has differentiable components and derivatives on $\mathbb{R}$, satisfies
$z_i''(x) = \sum_{j=1}^N A_{ij}(x) z_j(x)$ with continuous coefficients $A_{ij}$, and satisfies
$z_i(x_0) = z_i'(x_0) = 0$ at a single point $x_0 \in \mathbb{R}$, then $z \equiv 0$ on
$\mathbb{R}$. -/
theorem eq_zero_of_second_order_linear_system_of_cauchy {N : ℕ}
    {A : Fin N → Fin N → ℝ → ℝ} (hA : ∀ i j, Continuous (A i j))
    {z : Fin N → ℝ → ℝ}
    (hz1 : ∀ i, Differentiable ℝ (z i))
    (hz2 : ∀ i, Differentiable ℝ (deriv (z i)))
    (heq : ∀ i x, deriv (deriv (z i)) x = ∑ j : Fin N, A i j x * z j x)
    {x₀ : ℝ} (h0 : ∀ i, z i x₀ = 0) (hd0 : ∀ i, deriv (z i) x₀ = 0) :
    ∀ i x, z i x = 0 := by
  intro i₀ x
  set a : ℝ := min x₀ x
  set b : ℝ := max x₀ x
  have hx₀_mem : x₀ ∈ Icc a b := ⟨min_le_left x₀ x, le_max_left x₀ x⟩
  have hx_mem : x ∈ Icc a b := ⟨min_le_right x₀ x, le_max_right x₀ x⟩
  have hcompact : IsCompact (Icc a b) := isCompact_Icc
  have hA_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ i, ∀ s ∈ Icc a b, ∑ j : Fin N, |A i j s| ≤ M := by
    let g : ℝ → ℝ := fun s ↦ ∑ i : Fin N, ∑ j : Fin N, |A i j s|
    have hg : Continuous g :=
      continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦ (hA i j).abs
    obtain ⟨M, hM⟩ := hcompact.bddAbove_image hg.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun i s hs ↦ ?_⟩
    have hi : ∑ j : Fin N, |A i j s| ≤ g s := by
      dsimp only [g]
      exact Finset.single_le_sum
        (f := fun k : Fin N ↦ ∑ j : Fin N, |A k j s|)
        (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
    exact hi.trans ((hM ⟨s, hs, rfl⟩).trans (le_max_left M 0))
  obtain ⟨M, hM_nn, hM⟩ := hA_bdd
  let F : ℝ → (Fin N → ℝ) × (Fin N → ℝ) := fun s ↦ (fun i ↦ z i s, fun i ↦ deriv (z i) s)
  let F' : ℝ → (Fin N → ℝ) × (Fin N → ℝ) :=
    fun s ↦ (fun i ↦ deriv (z i) s, fun i ↦ deriv (deriv (z i)) s)
  have hF_deriv : ∀ s ∈ Icc a b, HasDerivWithinAt F (F' s) (Icc a b) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun t i ↦ z i t) (fun i ↦ deriv (z i) s) s :=
      hasDerivAt_pi.2 fun i ↦ (hz1 i s).hasDerivAt
    have h2 : HasDerivAt (fun t i ↦ deriv (z i) t) (fun i ↦ deriv (deriv (z i)) s) s :=
      hasDerivAt_pi.2 fun i ↦ (hz2 i s).hasDerivAt
    exact HasDerivAt.hasDerivWithinAt (h1.prodMk h2)
  have hF_init : ‖F x₀‖ ≤ 0 := by
    have hFx₀ : F x₀ = 0 := by
      ext i <;> [exact h0 i; exact hd0 i]
    rw [hFx₀, norm_zero]
  let K : ℝ := max 1 M
  have hF_bound : ∀ s ∈ Icc a b, ‖F' s‖ ≤ K * ‖F s‖ + 0 := fun s hs ↦ by
    rw [add_zero, Prod.norm_def, Prod.norm_def]
    refine max_le ?_ ?_
    · calc ‖fun i ↦ deriv (z i) s‖ ≤ 1 * max ‖fun i ↦ z i s‖ ‖fun i ↦ deriv (z i) s‖ := by
            rw [one_mul]; exact le_max_right _ _
        _ ≤ K * max ‖fun i ↦ z i s‖ ‖fun i ↦ deriv (z i) s‖ :=
            mul_le_mul_of_nonneg_right (le_max_left 1 M) (by positivity)
    · rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left 1 M))
        (by positivity))]
      intro i
      change |deriv (deriv (z i)) s| ≤ K * max ‖fun k ↦ z k s‖ ‖fun k ↦ deriv (z k) s‖
      rw [heq i s]
      calc |∑ j : Fin N, A i j s * z j s|
          ≤ ∑ j : Fin N, |A i j s * z j s| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin N, |A i j s| * |z j s| := by simp_rw [abs_mul]
        _ ≤ ∑ j : Fin N, |A i j s| * ‖fun k ↦ z k s‖ := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun k ↦ z k s) j
        _ = (∑ j : Fin N, |A i j s|) * ‖fun k ↦ z k s‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ M * ‖fun k ↦ z k s‖ := mul_le_mul_of_nonneg_right (hM i s hs) (norm_nonneg _)
        _ ≤ K * max ‖fun k ↦ z k s‖ ‖fun k ↦ deriv (z k) s‖ :=
            mul_le_mul (le_max_right 1 M) (le_max_left _ _) (norm_nonneg _)
              (le_trans zero_le_one (le_max_left 1 M))
  have hgron := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
    hx₀_mem hF_deriv hF_init hF_bound x hx_mem
  rw [gronwallBound_ε0_δ0] at hgron
  have hnorm0 : ‖F x‖ = 0 := le_antisymm hgron (norm_nonneg _)
  have hFx0 : F x = 0 := norm_eq_zero.mp hnorm0
  exact congrFun (congrArg Prod.fst hFx0) i₀

/-- **Scalar global Cauchy uniqueness**: if `y : ℝ → ℝ` solves $y''(x) = q(x) y(x)$ on $\mathbb{R}$
with continuous potential $q : \mathbb{R} \to \mathbb{R}$ and $y(x_0) = y'(x_0) = 0$, then
$y \equiv 0$ on $\mathbb{R}$. -/
theorem eq_zero_of_scalar_second_order_linear_of_cauchy
    {q : ℝ → ℝ} (hq : Continuous q) {y : ℝ → ℝ}
    (hy1 : Differentiable ℝ y) (hy2 : Differentiable ℝ (deriv y))
    (heq : ∀ x, deriv (deriv y) x = q x * y x)
    {x₀ : ℝ} (h0 : y x₀ = 0) (hd0 : deriv y x₀ = 0) :
    ∀ x, y x = 0 := by
  have hsys := eq_zero_of_second_order_linear_system_of_cauchy (N := 1)
    (A := fun _ _ ↦ q) (fun _ _ ↦ hq) (z := fun _ ↦ y)
    (fun _ ↦ hy1) (fun _ ↦ hy2)
    (fun _ x ↦ by simp [heq x])
    (fun _ ↦ h0) (fun _ ↦ hd0)
  exact hsys 0

/-- **Wronskian vanishing for $H^1(\mathbb{R}) \cap C^2(\mathbb{R})$ solutions of the same linear
Schrödinger equation**: if `u, v : H1R` have `C²(ℝ)` Morrey representatives solving
$(h1Rep u)'' = q \cdot (h1Rep u)$ and $(h1Rep v)'' = q \cdot (h1Rep v)$ on $\mathbb{R}$, then
$(h1Rep u)'(x) (h1Rep v)(x) - (h1Rep u)(x) (h1Rep v)'(x) = 0$ for all $x \in \mathbb{R}$. -/
theorem wronskian_eq_zero_of_same_potential_h1
    {q : ℝ → ℝ} {u v : H1R}
    (hu2 : ContDiff ℝ 2 (h1Rep u)) (hv2 : ContDiff ℝ 2 (h1Rep v))
    (hu_eq : ∀ x, deriv (deriv (h1Rep u)) x = q x * h1Rep u x)
    (hv_eq : ∀ x, deriv (deriv (h1Rep v)) x = q x * h1Rep v x) :
    ∀ x, deriv (h1Rep u) x * h1Rep v x - h1Rep u x * deriv (h1Rep v) x = 0 := by
  let W : ℝ → ℝ := fun x ↦ deriv (h1Rep u) x * h1Rep v x - h1Rep u x * deriv (h1Rep v) x
  have hW_deriv : ∀ x, HasDerivAt W 0 x := fun x ↦ by
    have hdu1 : HasDerivAt (h1Rep u) (deriv (h1Rep u) x) x :=
      (hu2.differentiable (by norm_num) x).hasDerivAt
    have hdu2 : HasDerivAt (deriv (h1Rep u)) (deriv (deriv (h1Rep u)) x) x :=
      (hu2.deriv'.differentiable one_ne_zero x).hasDerivAt
    have hdv1 : HasDerivAt (h1Rep v) (deriv (h1Rep v) x) x :=
      (hv2.differentiable (by norm_num) x).hasDerivAt
    have hdv2 : HasDerivAt (deriv (h1Rep v)) (deriv (deriv (h1Rep v)) x) x :=
      (hv2.deriv'.differentiable one_ne_zero x).hasDerivAt
    refine ((hdu2.mul hdv1).sub (hdu1.mul hdv2)).congr_deriv ?_
    rw [hu_eq x, hv_eq x]
    ring
  have hW_const : ∀ x, W x = W 0 := fun x ↦
    is_const_of_deriv_eq_zero (fun t ↦ (hW_deriv t).differentiableAt)
      (fun t ↦ (hW_deriv t).deriv) x 0
  have hdu_l2 : MemLp (deriv (h1Rep u)) 2 volume :=
    (Lp.memLp (TauCeti.h1DerivL u)).ae_eq (h1DerivL_ae_eq_deriv_h1Rep (hu2.of_le (by norm_num)))
  have hdv_l2 : MemLp (deriv (h1Rep v)) 2 volume :=
    (Lp.memLp (TauCeti.h1DerivL v)).ae_eq (h1DerivL_ae_eq_deriv_h1Rep (hv2.of_le (by norm_num)))
  have hW_int : Integrable W volume :=
    (hdu_l2.integrable_mul (memLp_two_h1Rep v)).sub
      ((memLp_two_h1Rep u).integrable_mul hdv_l2)
  have hW0 : W 0 = 0 := by
    by_contra hne
    have hconst_int : Integrable (fun _ : ℝ ↦ W 0) volume :=
      hW_int.congr (Eventually.of_forall fun x ↦ hW_const x)
    have hmeas := (integrable_const_iff (c := W 0) (μ := (volume : Measure ℝ))).mp hconst_int
    rcases hmeas with h0 | hfin
    · exact hne h0
    · have huniv_top : (volume : Measure ℝ) Set.univ = ⊤ := by simp
      exact (measure_lt_top (volume : Measure ℝ) Set.univ).ne huniv_top
  intro x
  exact (hW_const x).trans hW0

/-! ### Section 6: Hyperbolic secant soliton witness (`sechProfile`, `sechH1`) -/

/-- Explicit hyperbolic secant soliton profile $u_\eta(x) = \eta / \cosh(\eta x)$ on $\mathbb{R}$,
solving $-u'' - 2 u^3 = -\eta^2 u$ for $\eta > 0$. -/
def sechProfile (η : ℝ) (x : ℝ) : ℝ :=
  η / Real.cosh (η * x)

/-- Definitional unfolding of `sechProfile`. -/
theorem sechProfile_def (η x : ℝ) : sechProfile η x = η / Real.cosh (η * x) := by
  rfl

@[simp, grind =]
theorem sechProfile_apply (η x : ℝ) : sechProfile η x = η / Real.cosh (η * x) := by
  rfl

/-- Strict positivity of `sechProfile η x` for `η > 0`. -/
theorem sechProfile_pos {η : ℝ} (hη : 0 < η) (x : ℝ) : 0 < sechProfile η x :=
  div_pos hη (Real.cosh_pos (η * x))

private lemma hasDerivAt_sechProfile (η x : ℝ) :
    HasDerivAt (sechProfile η) (-η ^ 2 * Real.sinh (η * x) / (Real.cosh (η * x)) ^ 2) x := by
  have hinner : HasDerivAt (fun t : ℝ ↦ η * t) η x := by
    simpa using (hasDerivAt_id x).const_mul η
  have hcosh : HasDerivAt (fun t : ℝ ↦ Real.cosh (η * t)) (Real.sinh (η * x) * η) x :=
    (Real.hasDerivAt_cosh (η * x)).comp x hinner
  have hdiv : HasDerivAt (fun t : ℝ ↦ η / Real.cosh (η * t))
      ((0 * Real.cosh (η * x) - η * (Real.sinh (η * x) * η)) / (Real.cosh (η * x)) ^ 2) x :=
    (hasDerivAt_const x η).div hcosh (Real.cosh_pos (η * x)).ne'
  exact hdiv.congr_deriv (by ring)

private lemma deriv_sechProfile_eq (η : ℝ) :
    deriv (sechProfile η) = fun x ↦ -η ^ 2 * Real.sinh (η * x) / (Real.cosh (η * x)) ^ 2 := by
  ext x; exact (hasDerivAt_sechProfile η x).deriv

private lemma hasDerivAt_deriv_sechProfile (η x : ℝ) :
    HasDerivAt (deriv (sechProfile η))
      (η ^ 3 * (Real.sinh (η * x)) ^ 2 / (Real.cosh (η * x)) ^ 3 +
        η ^ 3 / Real.cosh (η * x) - 2 * η ^ 3 / (Real.cosh (η * x)) ^ 3 -
        η ^ 3 * (Real.sinh (η * x)) ^ 2 / (Real.cosh (η * x)) ^ 3) x := by
  rw [deriv_sechProfile_eq]
  have hinner : HasDerivAt (fun t : ℝ ↦ η * t) η x := by
    simpa using (hasDerivAt_id x).const_mul η
  have hsinh : HasDerivAt (fun t : ℝ ↦ -η ^ 2 * Real.sinh (η * t))
      (-η ^ 2 * (Real.cosh (η * x) * η)) x :=
    ((Real.hasDerivAt_sinh (η * x)).comp x hinner).const_mul (-η ^ 2)
  have hcosh : HasDerivAt (fun t : ℝ ↦ Real.cosh (η * t)) (Real.sinh (η * x) * η) x :=
    (Real.hasDerivAt_cosh (η * x)).comp x hinner
  have hcosh2 : HasDerivAt (fun t : ℝ ↦ (Real.cosh (η * t)) ^ 2)
      (2 * Real.cosh (η * x) * (Real.sinh (η * x) * η)) x := by
    refine (hcosh.pow 2).congr_deriv ?_
    push_cast
    ring
  have hc_pos : 0 < Real.cosh (η * x) := Real.cosh_pos (η * x)
  have hdiv : HasDerivAt (fun t : ℝ ↦ -η ^ 2 * Real.sinh (η * t) / (Real.cosh (η * t)) ^ 2)
      ((-η ^ 2 * (Real.cosh (η * x) * η) * (Real.cosh (η * x)) ^ 2 -
        (-η ^ 2 * Real.sinh (η * x)) * (2 * Real.cosh (η * x) * (Real.sinh (η * x) * η))) /
        ((Real.cosh (η * x)) ^ 2) ^ 2) x :=
    hsinh.div hcosh2 (pow_pos hc_pos 2).ne'
  refine hdiv.congr_deriv ?_
  have hid : (Real.sinh (η * x)) ^ 2 = (Real.cosh (η * x)) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (η * x)]
  field_simp [hc_pos.ne']
  rw [hid]
  ring

private lemma deriv_deriv_sechProfile_eq (η x : ℝ) :
    deriv (deriv (sechProfile η)) x =
      η ^ 3 / Real.cosh (η * x) - 2 * η ^ 3 / (Real.cosh (η * x)) ^ 3 := by
  rw [(hasDerivAt_deriv_sechProfile η x).deriv]
  ring

/-- Smoothness ($C^\infty(\mathbb{R})$) of `sechProfile η`. -/
theorem contDiff_sechProfile (η : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (sechProfile η) := by
  unfold sechProfile
  exact contDiff_const.div (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))
    fun x ↦ (Real.cosh_pos (η * x)).ne'

private lemma cosh_ge_half_exp_abs (t : ℝ) : Real.exp |t| / 2 ≤ Real.cosh t := by
  rw [Real.cosh_eq]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    linarith [Real.exp_pos (-t)]
  · rw [abs_of_nonpos ht]
    linarith [Real.exp_pos t]

private lemma integrable_exp_neg_abs_mul {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ ↦ Real.exp (-c * |x|)) volume := by
  have h1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * x)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have h1' : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * |x|)) (Ici 0) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact h1.congr_fun (fun x (hx : 0 < x) ↦ by dsimp only; rw [abs_of_pos hx]) measurableSet_Ioi
  have h2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * |x|)) (Iio 0) volume := by
    have hrefl : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * |-x|)) (Ioi 0) volume :=
      h1.congr_fun (fun x (hx : 0 < x) ↦ by dsimp only; rw [abs_neg, abs_of_pos hx])
        measurableSet_Ioi
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (f := fun x : ℝ ↦ Real.exp (-c * |x|)) measurableEmbedding_neg (s := Iio (0 : ℝ))
    have hpre : Neg.neg ⁻¹' (Iio (0 : ℝ)) = Ioi (0 : ℝ) := by ext x; simp
    rw [hpre] at hcomp
    exact hcomp.mp hrefl
  have hunion : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * |x|)) (Iio 0 ∪ Ici 0) volume :=
    h2.union h1'
  rwa [Iio_union_Ici, integrableOn_univ] at hunion

/-- $L^2(\mathbb{R})$ membership of `sechProfile η` for `η > 0`. -/
theorem memLp_two_sechProfile {η : ℝ} (hη : 0 < η) :
    MemLp (sechProfile η) 2 (volume : Measure ℝ) := by
  rw [memLp_two_iff_integrable_sq (contDiff_sechProfile η).continuous.aestronglyMeasurable]
  refine ((integrable_exp_neg_abs_mul (c := 2 * η) (by positivity)).const_mul
    (4 * η ^ 2)).mono'
    (((contDiff_sechProfile η).continuous.pow 2).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only [sechProfile]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), div_pow]
  have hc : Real.exp (η * |x|) / 2 ≤ Real.cosh (η * x) := by
    have h := cosh_ge_half_exp_abs (η * x)
    rwa [abs_mul, abs_of_pos hη] at h
  have hexp_pos : 0 < Real.exp (η * |x|) / 2 := by positivity
  have hsq : (Real.exp (η * |x|) / 2) ^ 2 ≤ (Real.cosh (η * x)) ^ 2 :=
    pow_le_pow_left₀ hexp_pos.le hc 2
  calc η ^ 2 / (Real.cosh (η * x)) ^ 2
      ≤ η ^ 2 / (Real.exp (η * |x|) / 2) ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg η) (pow_pos hexp_pos 2) hsq
    _ = 4 * η ^ 2 * Real.exp (-(2 * η) * |x|) := by
        rw [div_pow, div_div_eq_mul_div, show (2 : ℝ) ^ 2 = 4 by norm_num,
          ← Real.exp_nat_mul, Nat.cast_ofNat, div_eq_mul_inv, ← Real.exp_neg]
        ring_nf

/-- $L^2(\mathbb{R})$ membership of `deriv (sechProfile η)` for `η > 0`. -/
theorem memLp_two_deriv_sechProfile {η : ℝ} (hη : 0 < η) :
    MemLp (deriv (sechProfile η)) 2 (volume : Measure ℝ) := by
  have hc1 : ContDiff ℝ 1 (sechProfile η) := (contDiff_sechProfile η).of_le (by simp)
  have hmeas : AEStronglyMeasurable (deriv (sechProfile η)) volume :=
    (hc1.continuous_deriv le_rfl).aestronglyMeasurable
  refine ((memLp_two_sechProfile hη).const_mul η).mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [deriv_sechProfile_eq]
  dsimp only [sechProfile]
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg η),
    abs_of_pos (pow_pos (Real.cosh_pos (η * x)) 2)]
  have hsinh_le : |Real.sinh (η * x)| ≤ Real.cosh (η * x) := by
    have h := Real.cosh_sq_sub_sinh_sq (η * x)
    have hsq : |Real.sinh (η * x)| ^ 2 ≤ (Real.cosh (η * x)) ^ 2 := by
      rw [sq_abs]; linarith
    exact (sq_le_sq₀ (abs_nonneg _) (Real.cosh_pos (η * x)).le).mp hsq
  calc η ^ 2 * |Real.sinh (η * x)| / (Real.cosh (η * x)) ^ 2
      ≤ η ^ 2 * Real.cosh (η * x) / (Real.cosh (η * x)) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsinh_le (sq_nonneg η))
          (sq_nonneg _)
    _ = η * (η / Real.cosh (η * x)) := by
        field_simp [(Real.cosh_pos (η * x)).ne']

/-- Explicit hyperbolic secant soliton `sechH1 η hη : H1R` in $H^1(\mathbb{R})$ for $\eta > 0$. -/
def sechH1 (η : ℝ) (hη : 0 < η) : H1R :=
  h1OfContDiff ((contDiff_sechProfile η).of_le (by simp))
    (memLp_two_sechProfile hη) (memLp_two_deriv_sechProfile hη)

/-- Definitional unfolding of `sechH1`. -/
theorem sechH1_def (η : ℝ) (hη : 0 < η) :
    sechH1 η hη = h1OfContDiff ((contDiff_sechProfile η).of_le (by simp))
      (memLp_two_sechProfile hη) (memLp_two_deriv_sechProfile hη) := by
  rfl

/-- Morrey representative of `sechH1 η hη` equals `sechProfile η` everywhere on $\mathbb{R}$. -/
@[simp, grind =]
theorem h1Rep_sechH1 (η : ℝ) (hη : 0 < η) :
    h1Rep (sechH1 η hη) = sechProfile η :=
  h1Rep_h1OfContDiff _ _ _

/-- `sechH1 η hη` is nonzero in $H^1(\mathbb{R})$. -/
theorem sechH1_ne_zero {η : ℝ} (hη : 0 < η) : sechH1 η hη ≠ 0 := by
  intro h
  have h0 := congrFun (congrArg h1Rep h) 0
  rw [h1Rep_sechH1, h1Rep_zero, Pi.zero_apply, sechProfile_apply, mul_zero, Real.cosh_zero,
    div_one] at h0
  linarith

/-- Non-vacuity verification: the 1-component tuple `fun _ : Fin 1 ↦ sechH1 η hη` is a genuine
nonzero weak and classical solution of the cubic NLS system with spectral parameter
$\mu = -\eta^2$. -/
theorem isNLSSolution_single_sechH1 {η : ℝ} (hη : 0 < η) :
    IsNLSSolution (fun _ : Fin 1 ↦ -η ^ 2) (fun _ : Fin 1 ↦ sechH1 η hη) := by
  rw [isNLSSolution_iff_classical_h1Rep]
  refine ⟨fun _ ↦ by
      rw [h1Rep_sechH1]; exact (contDiff_sechProfile η).of_le (by simp),
    fun _ x ↦ ?_⟩
  simp only [h1Rep_sechH1, nlsDensity_apply, Fin.sum_univ_one]
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_deriv_sechProfile_eq η x, sechProfile_apply]
  have hc : Real.cosh (η * x) ≠ 0 := (Real.cosh_pos (η * x)).ne'
  field_simp [hc]
  ring

end Papers.arxiv_2606_16544
