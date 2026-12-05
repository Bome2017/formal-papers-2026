module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Loftus, "Spectral origin of the
   topological gap exponent d + η: mechanism, kernel, decomposition, and scope",
   arXiv:2609.09159 (v1), https://arxiv.org/abs/2609.09159. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.TotalPersistence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_09159.AlphaRescaling
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Heuristic Flatness of the Bare Persistent-Homology Kernel

Formalizes Section 6 (, Conjecture 1 ) of
Matthew Loftus, "Spectral origin of the topological gap exponent $d + \eta$: mechanism, kernel,
decomposition, and scope", `arXiv:2609.09159v1`:

1. **Inhomogeneous sinusoidal Poisson point process on $[0, L]^d$**: constructs the box domain
   `boxSet d L` in `EuclideanSpace ℝ (Fin d)`, the sinusoidal intensity
   $\rho(x) = \rho_0 (1 + \varepsilon \cos(k_0 x_1))$, the inhomogeneous intensity measure
   `inhomBoxIntensity`, and the large-$n$ scaled intensity $n \rho(x)$
   (`scaledInhomBoxIntensity`, `scaledInhomBoxIntensity_eq_smul`), proving finite total
   intensity, scoped atomlessness (`NullSingletonClass`) and $\sigma$-finiteness, and the
   `TauCeti.Probability.IsPoissonRandomMeasure` laws (`isPoissonRandomMeasure_inhomBoxIntensity`,
   `isPoissonRandomMeasure_scaledInhomBoxIntensity`).
2. **Expected $n^{1/d}$-rescaled Alpha-complex $H_1$ total persistence**: extracts the finite
   support point cloud `boxPointCloud` and its $n^{1/d}$-rescaled cloud `rescaledBoxPointCloud` of
   a point-process realization, defines `boxAlphaTotalPersistence`, `expectedBoxAlphaTP`,
   `rescaledBoxAlphaTP`, and `expectedRescaledBoxAlphaTP` (proving exact $n^{1/d}$ scale
   homogeneity `rescaledBoxAlphaTP_eq_rpow_mul` and `expectedRescaledBoxAlphaTP_eq_rpow_mul`, plus
   the concrete atomic witness `rescaledBoxAlphaTP_unitSquareFour`), and defines the excess
   responses `excessBoxAlphaTP`, `scaledExcessBoxAlphaTP`, and `asymptoticExcessBoxAlphaTP`.
3. **Trigonometric mode integrals and box reduction**: proves $\int_0^L \cos(k_0 t)\, dt = 0$
   and the Parseval integral $\int_0^L \cos^2(k_0 t)\, dt = L/2$ for all periodic wavenumbers
   $k_0 = 2\pi m / L$ ($m \in \mathbb{Z} \setminus \{0\}$), together with the $d$-dimensional
   box integral reduction and exact preservation of expected total point count $\rho_0 L^d$ and
   $n \rho_0 L^d$ (`expectedCount_inhomBoxIntensity_eq`,
   `expectedCount_scaledInhomBoxIntensity_eq`).
4. **Unconditional $C^2((0, \infty))$ Taylor–Parseval flatness of the local functional**: proves
   unconditionally for any function $g$ satisfying `ContDiffOn ℝ 2 g (Set.Ioi 0)` (and hence any
   global $C^2$ function) that the first-order variation vanishes, the second-order variation
   equals $\frac{n}{4} g''(\rho_0) \varepsilon^2 \rho_0^2 L^d$ independently of
   $m \in \mathbb{Z} \setminus \{0\}$, and the local-functional excess satisfies
   $\lim_{\varepsilon \to 0} \delta\mathrm{TP}_{\mathrm{loc}}(k_0, \varepsilon) / \varepsilon^2
     = \frac{n}{4} g''(\rho_0) \rho_0^2 L^d$.
5. **Conditional bare-kernel flatness (Conjecture 1) & sharpness**: for $d \ge 2$ and
   `ContDiffOn ℝ 2 g (Set.Ioi 0)`, proves the large-$n$ coupled Conjecture 1
   (`conjecture_bare_kernel_flatness`) under the inhomogeneous Divol–Polonik /
   Hiraoka–Shirai–Trinh local-functional asymptotic
   $\mathbb{E}[\mathrm{TP}_{H_1}(n^{1/d} X_n)] = n \int_{[0, L]^d} g(\rho(x))\, dx + o(n)$
   for $|\varepsilon| < 1$, establishing convergence of `scaledExcessBoxAlphaTP / n` to
   `asymptoticExcessBoxAlphaTP`, the $O(\varepsilon^2)$ limit
   $\frac{1}{4} g''(\rho_0) \rho_0^2 L^d$, and $k_0$-independence at $O(\varepsilon^2)$,
   alongside the Divol–Polonik power-law witness `divolPolonik_rpow_functional_nonvacuity`, exact
   quadratic witness `localFunctionalExcess_quadratic`, and $k_0 = 0$ counterexample.

## Main declarations

* `boxSet`, `measurableSet_boxSet`, `volume_boxSet`: the $d$-dimensional cube $[0, L]^d$ in
  `EuclideanSpace ℝ (Fin d)` and its Lebesgue volume $L^d$.
* `sinusoidalIntensity`, `inhomBoxIntensity`, `scaledInhomBoxIntensity`,
  `scaledInhomBoxIntensity_eq_smul`, `isFiniteMeasure_inhomBoxIntensity`,
  `nullSingletonClass_inhomBoxIntensity`, `nullSingletonClass_scaledInhomBoxIntensity`,
  `isPoissonRandomMeasure_inhomBoxIntensity`, `isPoissonRandomMeasure_scaledInhomBoxIntensity`:
  inhomogeneous sinusoidal Poisson intensity measure on $[0, L]^d$, its $n$-scaled family
  $n \rho(x)$, and its `IsPoissonRandomMeasure` realizations.
* `measureSupportFinset`, `boxPointCloud`, `rescaledBoxPointCloud`, `boxAlphaTotalPersistence`,
  `rescaledBoxAlphaTP`, `rescaledBoxAlphaTP_eq_rpow_mul`, `rescaledBoxAlphaTP_unitSquareFour`,
  `expectedBoxAlphaTP`, `expectedRescaledBoxAlphaTP`, `expectedRescaledBoxAlphaTP_eq_rpow_mul`,
  `excessBoxAlphaTP`, `scaledExcessBoxAlphaTP`, `asymptoticExcessBoxAlphaTP`: finite point-cloud
  extraction, $n^{1/d}$-rescaled Alpha-complex $H_1$ total persistence, scaled excess response
  $\delta\mathrm{TP}_n(k_0, \varepsilon)$, and large-$n$ limit $\delta\mathrm{TP}_{\infty}$.
* `periodicWavevector`, `intervalIntegral_cos_periodic`, `intervalIntegral_cos_sq_periodic`,
  `integral_boxSet_coord0`, `expectedCount_inhomBoxIntensity_eq`,
  `expectedCount_scaledInhomBoxIntensity_eq`: exact 1D mode integrals, $d$-dimensional box
  integral reduction, and invariance of expected point counts $\rho_0 L^d$ and $n \rho_0 L^d$.
* `localFunctional`, `localFunctionalExcess`, `localFunctional_first_order_eq_zero`,
  `localFunctional_second_order_eq`, `taylor_second_order_remainder_at`,
  `tendsto_localFunctionalExcess_div_sq_of_contDiffOn`,
  `tendsto_localFunctionalExcess_diff_div_sq_of_contDiffOn`,
  `tendsto_localFunctionalExcess_div_sq`, `tendsto_localFunctionalExcess_diff_div_sq`:
  unconditional $C^2((0, \infty))$ Taylor–Parseval $O(\varepsilon^2)$ flatness of the local
  intensity functional.
* `conjecture_bare_kernel_flatness`, `divolPolonik_rpow_functional_nonvacuity`,
  `localFunctionalExcess_quadratic`, `counterexample_zero_wavenumber_not_flat`: large-$n$ coupled
  conditional Conjecture 1, power-law and quadratic witnesses, and
  $k_0 = 0$ boundary counterexample.

## Source correspondence

Formalizes Section 6 (, Conjecture 1 , and its
heuristic derivation) of Matthew Loftus, "Spectral origin of the topological gap exponent
$d + \eta$: mechanism, kernel, decomposition, and scope", `arXiv:2609.09159v1`
(`spectral_integral_mechanism.tex`).
-/

public section

namespace Papers.arxiv_2609_09159

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

/-! ### 1. Box Domain and Sinusoidal Inhomogeneous Poisson Process -/

section InhomogeneousPoissonBox

/-- The $d$-dimensional cube $[0, L]^d \subset \mathbb{R}^d$ in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def boxSet (d : ℕ) (L : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, WithLp.ofLp x i ∈ Icc (0 : ℝ) L}

/-- Definitional unfolding of `boxSet`. -/
theorem boxSet_def (d : ℕ) (L : ℝ) :
    boxSet d L = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, WithLp.ofLp x i ∈ Icc (0 : ℝ) L} :=
  rfl

/-- Membership characterization for `boxSet`. -/
@[simp, grind =]
theorem mem_boxSet_iff {d : ℕ} {L : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ boxSet d L ↔ ∀ i : Fin d, WithLp.ofLp x i ∈ Icc (0 : ℝ) L :=
  Iff.rfl

/-- `boxSet d L` is Borel measurable for every `d` and `L`. -/
theorem measurableSet_boxSet (d : ℕ) (L : ℝ) : MeasurableSet (boxSet d L) := by
  have hof : Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) :=
    PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)
  have heq :
      boxSet d L =
        ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ WithLp.ofLp x i) ⁻¹' Icc 0 L := by
    ext x
    simp [mem_boxSet_iff]
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ ?_
  exact measurableSet_Icc.preimage ((continuous_apply i).comp hof).measurable

/-- The Lebesgue volume of $[0, L]^d$ in `EuclideanSpace ℝ (Fin d)` equals $L^d$ for $0 \le L$. -/
theorem volume_boxSet (d : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    volume (boxSet d L) = ENNReal.ofReal (L ^ d) := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he : MeasurePreserving e :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hpre : boxSet d L = e ⁻¹' (univ.pi (fun _ : Fin d ↦ Icc (0 : ℝ) L)) := by
    ext x
    simp only [mem_boxSet_iff, mem_preimage, mem_univ_pi, e, MeasurableEquiv.toLp_symm_apply]
  rw [hpre, he.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    volume_pi_pi]
  simp [Real.volume_Icc, ENNReal.ofReal_pow hL]

/-- `boxSet d L` has finite Lebesgue measure for every $0 \le L$. -/
theorem volume_boxSet_lt_top (d : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    volume (boxSet d L) < ⊤ := by
  rw [volume_boxSet d hL]
  exact ENNReal.ofReal_lt_top

/-- Sinusoidal density modulation $\rho(t) = \rho_0 (1 + \varepsilon \cos(k_0 t))$
(Section 6, Conjecture 1). -/
@[expose] noncomputable def sinusoidalIntensity (ρ₀ ε k₀ t : ℝ) : ℝ :=
  ρ₀ * (1 + ε * Real.cos (k₀ * t))

/-- Definitional unfolding of `sinusoidalIntensity`. -/
theorem sinusoidalIntensity_def (ρ₀ ε k₀ t : ℝ) :
    sinusoidalIntensity ρ₀ ε k₀ t = ρ₀ * (1 + ε * Real.cos (k₀ * t)) :=
  rfl

/-- At $\varepsilon = 0$, the sinusoidal intensity reduces to the homogeneous baseline $\rho_0$. -/
@[simp, grind =]
theorem sinusoidalIntensity_zero (ρ₀ k₀ t : ℝ) :
    sinusoidalIntensity ρ₀ 0 k₀ t = ρ₀ := by
  simp [sinusoidalIntensity_def]

/-- Nonnegativity of `sinusoidalIntensity` whenever $\rho_0 \ge 0$ and $|\varepsilon| \le 1$. -/
theorem sinusoidalIntensity_nonneg {ρ₀ ε : ℝ} (hρ₀ : 0 ≤ ρ₀) (hε : |ε| ≤ 1) (k₀ t : ℝ) :
    0 ≤ sinusoidalIntensity ρ₀ ε k₀ t := by
  rw [sinusoidalIntensity_def]
  refine mul_nonneg hρ₀ ?_
  have hcos : |Real.cos (k₀ * t)| ≤ 1 := Real.abs_cos_le_one (k₀ * t)
  have hprod : |ε * Real.cos (k₀ * t)| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg ε, abs_nonneg (Real.cos (k₀ * t))]
  linarith [(abs_le.mp hprod).1]

/-- Measurability of $x \mapsto \rho_0 (1 + \varepsilon \cos(k_0 x_1))$ on
`EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_sinusoidalIntensity_coord0 (d : ℕ) [NeZero d] (ρ₀ ε k₀ : ℝ) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      sinusoidalIntensity ρ₀ ε k₀ (WithLp.ofLp x 0)) := by
  have hof : Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) :=
    PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)
  have hx0 : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ WithLp.ofLp x 0) :=
    ((continuous_apply (0 : Fin d)).comp hof).measurable
  unfold sinusoidalIntensity
  fun_prop

/-- Inhomogeneous Poisson intensity measure on $[0, L]^d \subset \mathbb{R}^d$ with density
$\rho(x) = \rho_0 (1 + \varepsilon \cos(k_0 x_1))$ (Section 6, Conjecture 1). -/
@[expose] noncomputable def inhomBoxIntensity (d : ℕ) [NeZero d] (L ρ₀ ε k₀ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume.restrict (boxSet d L)).withDensity
    (fun x ↦ ENNReal.ofReal (sinusoidalIntensity ρ₀ ε k₀ (WithLp.ofLp x 0)))

/-- Definitional unfolding of `inhomBoxIntensity`. -/
theorem inhomBoxIntensity_def (d : ℕ) [NeZero d] (L ρ₀ ε k₀ : ℝ) :
    inhomBoxIntensity d L ρ₀ ε k₀ =
      (volume.restrict (boxSet d L)).withDensity
        (fun x ↦ ENNReal.ofReal (sinusoidalIntensity ρ₀ ε k₀ (WithLp.ofLp x 0))) :=
  rfl

private theorem integrable_sinusoidalIntensity_boxSet (d : ℕ) [NeZero d] {L : ℝ} (hL : 0 ≤ L)
    (ρ₀ ε k₀ : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      sinusoidalIntensity ρ₀ ε k₀ (WithLp.ofLp x 0)) (volume.restrict (boxSet d L)) := by
  have hfin_box : IsFiniteMeasure (volume.restrict (boxSet d L)) :=
    ⟨by simpa using volume_boxSet_lt_top d hL⟩
  refine Integrable.of_bound
    (measurable_sinusoidalIntensity_coord0 d ρ₀ ε k₀).aestronglyMeasurable
    (|ρ₀| * (1 + |ε|)) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [sinusoidalIntensity_def, Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ρ₀)
  calc
    |1 + ε * Real.cos (k₀ * WithLp.ofLp x 0)|
        ≤ |1| + |ε * Real.cos (k₀ * WithLp.ofLp x 0)| := abs_add_le _ _
    _ = 1 + |ε| * |Real.cos (k₀ * WithLp.ofLp x 0)| := by rw [abs_one, abs_mul]
    _ ≤ 1 + |ε| * 1 := by
        gcongr
        exact Real.abs_cos_le_one _
    _ = 1 + |ε| := by ring

/-- `inhomBoxIntensity d L ρ₀ ε k₀` is a finite measure whenever $0 \le L$. -/
theorem isFiniteMeasure_inhomBoxIntensity (d : ℕ) [NeZero d] {L : ℝ} (hL : 0 ≤ L)
    (ρ₀ ε k₀ : ℝ) :
    IsFiniteMeasure (inhomBoxIntensity d L ρ₀ ε k₀) := by
  rw [inhomBoxIntensity_def]
  exact isFiniteMeasure_withDensity_ofReal
    (integrable_sinusoidalIntensity_boxSet d hL ρ₀ ε k₀).2

/-- `inhomBoxIntensity d L ρ₀ ε k₀` is $\sigma$-finite for every box side $L \in \mathbb{R}$. -/
scoped instance instSigmaFiniteInhomBoxIntensity (d : ℕ) [NeZero d] (L ρ₀ ε k₀ : ℝ) :
    SigmaFinite (inhomBoxIntensity d L ρ₀ ε k₀) := by
  rcases le_or_gt 0 L with hL | hL
  · exact (isFiniteMeasure_inhomBoxIntensity d hL ρ₀ ε k₀).toSigmaFinite
  · have hempty : boxSet d L = ∅ := by
      ext x
      simp only [mem_boxSet_iff, mem_empty_iff_false, iff_false, not_forall, mem_Icc, not_and,
        not_le]
      exact ⟨0, fun h0 ↦ hL.trans_le h0⟩
    rw [inhomBoxIntensity_def, hempty, Measure.restrict_empty]
    have hfin0 :
        IsFiniteMeasure ((0 : Measure (EuclideanSpace ℝ (Fin d))).withDensity
          (fun x ↦ ENNReal.ofReal (sinusoidalIntensity ρ₀ ε k₀ (WithLp.ofLp x 0)))) :=
      ⟨by simp⟩
    exact hfin0.toSigmaFinite

/-- `inhomBoxIntensity d L ρ₀ ε k₀` assigns zero mass to every singleton point. -/
scoped instance nullSingletonClass_inhomBoxIntensity (d : ℕ) [NeZero d] (L ρ₀ ε k₀ : ℝ) :
    NullSingletonClass (inhomBoxIntensity d L ρ₀ ε k₀) := by
  rw [inhomBoxIntensity_def]
  have hnull_euc : NullSingletonClass (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine ⟨fun x ↦ ?_⟩
    have he := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
    have hpre :
        ({x} : Set (EuclideanSpace ℝ (Fin d))) =
          (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' {WithLp.ofLp x} := by
      ext y
      simp only [mem_singleton_iff, mem_preimage, MeasurableEquiv.toLp_symm_apply]
      exact ⟨fun h ↦ by rw [h], fun h ↦ WithLp.ofLp_injective _ h⟩
    rw [hpre, he.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
    exact measure_singleton _
  infer_instance

/-- Large-$n$ scaled inhomogeneous Poisson intensity measure $n \rho(x)$ on
$[0, L]^d \subset \mathbb{R}^d$ (Section 6, Conjecture 1). -/
@[expose] noncomputable def scaledInhomBoxIntensity (d : ℕ) [NeZero d] (L n ρ₀ ε k₀ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  inhomBoxIntensity d L (n * ρ₀) ε k₀

/-- Definitional unfolding of `scaledInhomBoxIntensity`. -/
theorem scaledInhomBoxIntensity_def (d : ℕ) [NeZero d] (L n ρ₀ ε k₀ : ℝ) :
    scaledInhomBoxIntensity d L n ρ₀ ε k₀ = inhomBoxIntensity d L (n * ρ₀) ε k₀ :=
  rfl

/-- For $n \ge 0$, `scaledInhomBoxIntensity` scales `inhomBoxIntensity` by
`ENNReal.ofReal n`. -/
theorem scaledInhomBoxIntensity_eq_smul (d : ℕ) [NeZero d] (L : ℝ) {n : ℝ} (hn : 0 ≤ n)
    (ρ₀ ε k₀ : ℝ) :
    scaledInhomBoxIntensity d L n ρ₀ ε k₀ =
      ENNReal.ofReal n • inhomBoxIntensity d L ρ₀ ε k₀ := by
  rw [scaledInhomBoxIntensity_def, inhomBoxIntensity_def, inhomBoxIntensity_def,
    ← withDensity_smul' (ENNReal.ofReal n) _ ENNReal.ofReal_ne_top]
  congr 1
  ext x
  simp only [Pi.smul_apply, smul_eq_mul, sinusoidalIntensity_def]
  have hmul :
      n * ρ₀ * (1 + ε * Real.cos (k₀ * WithLp.ofLp x 0)) =
        n * (ρ₀ * (1 + ε * Real.cos (k₀ * WithLp.ofLp x 0))) := by ring
  rw [hmul, ENNReal.ofReal_mul hn]

/-- `scaledInhomBoxIntensity d L n ρ₀ ε k₀` is $\sigma$-finite for all parameters. -/
scoped instance instSigmaFiniteScaledInhomBoxIntensity (d : ℕ) [NeZero d]
    (L n ρ₀ ε k₀ : ℝ) :
    SigmaFinite (scaledInhomBoxIntensity d L n ρ₀ ε k₀) :=
  instSigmaFiniteInhomBoxIntensity d L (n * ρ₀) ε k₀

/-- `scaledInhomBoxIntensity d L n ρ₀ ε k₀` assigns zero mass to every singleton point. -/
scoped instance nullSingletonClass_scaledInhomBoxIntensity (d : ℕ) [NeZero d]
    (L n ρ₀ ε k₀ : ℝ) :
    NullSingletonClass (scaledInhomBoxIntensity d L n ρ₀ ε k₀) :=
  nullSingletonClass_inhomBoxIntensity d L (n * ρ₀) ε k₀

open scoped Papers.arxiv_2609_09159

/-- The canonical Poisson law `(inhomBoxIntensity d L ρ₀ ε k₀).poissonLaw` realizes an
inhomogeneous Poisson random measure on `EuclideanSpace ℝ (Fin d)` with intensity
`inhomBoxIntensity d L ρ₀ ε k₀` (Section 6, Conjecture 1). -/
theorem isPoissonRandomMeasure_inhomBoxIntensity (d : ℕ) [NeZero d] (L ρ₀ ε k₀ : ℝ) :
    TauCeti.Probability.IsPoissonRandomMeasure
      (inhomBoxIntensity d L ρ₀ ε k₀).poissonLaw id (inhomBoxIntensity d L ρ₀ ε k₀) :=
  TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional
    measurable_id (fun _ hf ↦ (inhomBoxIntensity d L ρ₀ ε k₀).laplaceFunctional_poissonLaw hf)

/-- The canonical Poisson law `(scaledInhomBoxIntensity d L n ρ₀ ε k₀).poissonLaw` realizes an
inhomogeneous Poisson random measure on `EuclideanSpace ℝ (Fin d)` with intensity
`scaledInhomBoxIntensity d L n ρ₀ ε k₀` (Section 6, Conjecture 1). -/
theorem isPoissonRandomMeasure_scaledInhomBoxIntensity (d : ℕ) [NeZero d]
    (L n ρ₀ ε k₀ : ℝ) :
    TauCeti.Probability.IsPoissonRandomMeasure
      (scaledInhomBoxIntensity d L n ρ₀ ε k₀).poissonLaw id
      (scaledInhomBoxIntensity d L n ρ₀ ε k₀) :=
  isPoissonRandomMeasure_inhomBoxIntensity d L (n * ρ₀) ε k₀

end InhomogeneousPoissonBox

/-! ### 2. Point-Cloud Extraction and Expected Alpha-Complex Total Persistence -/

section ExpectedPersistence

open scoped Papers.arxiv_2609_09159

/-- Finite support point set of a point-process measure $\mu$, returning `∅` if $\mu$ does not
have finitely many positive-mass singletons. -/
noncomputable def measureSupportFinset {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    Finset X := by
  classical
  exact if h : μ.positiveSingletons.Finite then h.toFinset else ∅

/-- Every finite integer-valued measure on a space with measurable singletons has finitely many
positive-mass points. -/
theorem finite_positiveSingletons_of_isIntegerValued {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsFiniteMeasure μ] (hμ : μ.IsIntegerValued) :
    μ.positiveSingletons.Finite := by
  classical
  by_contra hinf
  have hinf' : μ.positiveSingletons.Infinite := hinf
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (measure_ne_top μ univ)
  obtain ⟨F, hFsub, hFcard⟩ := hinf'.exists_subset_card_eq n
  have hsum_le : (n : ℝ≥0∞) ≤ μ univ := by
    calc
      (n : ℝ≥0∞) = ∑ _ ∈ F, (1 : ℝ≥0∞) := by simp [hFcard]
      _ ≤ ∑ x ∈ F, μ {x} :=
          Finset.sum_le_sum fun x hx ↦
            hμ.one_le_apply ((μ.mem_positiveSingletons_iff x).mp (hFsub hx))
      _ = μ (⋃ x ∈ F, {x}) := by
          rw [measure_biUnion_finset
            (fun x _ y _ hxy ↦ disjoint_singleton.mpr hxy)
            (fun x _ ↦ measurableSet_singleton x)]
      _ ≤ μ univ := measure_mono (subset_univ _)
  exact not_lt_of_ge hsum_le hn

/-- Membership in `measureSupportFinset μ` characterizes positive singleton mass for finite
integer-valued measures. -/
theorem mem_measureSupportFinset_iff {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsFiniteMeasure μ] (hμ : μ.IsIntegerValued)
    (x : X) :
    x ∈ measureSupportFinset μ ↔ μ {x} ≠ 0 := by
  classical
  have hfin := finite_positiveSingletons_of_isIntegerValued μ hμ
  simp [measureSupportFinset, hfin]

/-- Almost every realization $\xi$ of `Λ.poissonLaw` (for finite intensity `Λ` on a countably
generated measurable space) is a finite integer-valued point measure. -/
theorem ae_finite_and_isIntegerValued_poissonLaw {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] (Λ : Measure X) [IsFiniteMeasure Λ] :
    ∀ᵐ ξ ∂Λ.poissonLaw, IsFiniteMeasure ξ ∧ ξ.IsIntegerValued := by
  have hprm : TauCeti.Probability.IsPoissonRandomMeasure Λ.poissonLaw id Λ :=
    TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional
      measurable_id (fun _ hf ↦ Λ.laplaceFunctional_poissonLaw hf)
  filter_upwards [hprm.ae_lt_top MeasurableSet.univ (measure_lt_top Λ univ),
    hprm.ae_isIntegerValued] with ξ hfin hint
  exact ⟨⟨hfin⟩, hint⟩

/-- Finite point cloud extracted from a point-process realization $\xi$ on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def boxPointCloud {d : ℕ} (ξ : Measure (EuclideanSpace ℝ (Fin d))) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  measureSupportFinset ξ

/-- Definitional unfolding of `boxPointCloud`. -/
theorem boxPointCloud_def {d : ℕ} (ξ : Measure (EuclideanSpace ℝ (Fin d))) :
    boxPointCloud ξ = measureSupportFinset ξ :=
  rfl

/-- Degree-`1` Alpha-complex total persistence $\mathrm{TP}_{H_1}^{\alpha}(\xi)$ of a
point-process realization $\xi$ (Section 6, Conjecture 1). -/
@[expose]
noncomputable def boxAlphaTotalPersistence {d : ℕ} (ξ : Measure (EuclideanSpace ℝ (Fin d))) :
    ℝ :=
  AbstractSimplicialComplex.alphaTotalPersistence (boxPointCloud ξ) 1

/-- Definitional unfolding of `boxAlphaTotalPersistence`. -/
theorem boxAlphaTotalPersistence_def {d : ℕ} (ξ : Measure (EuclideanSpace ℝ (Fin d))) :
    boxAlphaTotalPersistence ξ =
      AbstractSimplicialComplex.alphaTotalPersistence (boxPointCloud ξ) 1 :=
  rfl

/-- `boxAlphaTotalPersistence` is nonnegative on every realization $\xi$. -/
theorem boxAlphaTotalPersistence_nonneg {d : ℕ} (ξ : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ boxAlphaTotalPersistence ξ :=
  AbstractSimplicialComplex.alphaTotalPersistence_nonneg (boxPointCloud ξ) 1

/-- Expected degree-`1` Alpha-complex total persistence $\mathbb{E}[\mathrm{TP}_{H_1}(X)]$
for a Poisson point process with intensity measure $\Lambda$ (Section 6, Conjecture 1). -/
@[expose] noncomputable def expectedBoxAlphaTP {d : ℕ} (Λ : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite Λ] : ℝ :=
  ∫ ξ, boxAlphaTotalPersistence ξ ∂Λ.poissonLaw

/-- Definitional unfolding of `expectedBoxAlphaTP`. -/
theorem expectedBoxAlphaTP_def {d : ℕ} (Λ : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite Λ] :
    expectedBoxAlphaTP Λ = ∫ ξ, boxAlphaTotalPersistence ξ ∂Λ.poissonLaw :=
  rfl

/-- Expected degree-`1` Alpha-complex total persistence is nonnegative. -/
theorem expectedBoxAlphaTP_nonneg {d : ℕ} (Λ : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite Λ] :
    0 ≤ expectedBoxAlphaTP Λ := by
  rw [expectedBoxAlphaTP_def]
  exact integral_nonneg fun ξ ↦ boxAlphaTotalPersistence_nonneg ξ

/-- $n^{1/d}$-rescaled finite point cloud extracted from a point-process realization $\xi$ on
`EuclideanSpace ℝ (Fin d)` (Section 6, Conjecture 1). -/
@[expose] noncomputable def rescaledBoxPointCloud {d : ℕ} (n : ℝ)
    (ξ : Measure (EuclideanSpace ℝ (Fin d))) : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact (boxPointCloud ξ).image (fun x ↦ n ^ ((1 : ℝ) / (d : ℝ)) • x)

/-- Membership in `rescaledBoxPointCloud n ξ` characterizes $n^{1/d}$-dilated points of
`boxPointCloud ξ`. -/
theorem mem_rescaledBoxPointCloud_iff {d : ℕ} (n : ℝ) (ξ : Measure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) :
    y ∈ rescaledBoxPointCloud n ξ ↔
      ∃ x ∈ boxPointCloud ξ, n ^ ((1 : ℝ) / (d : ℝ)) • x = y := by
  classical
  rw [rescaledBoxPointCloud, Finset.mem_image]

/-- At $n = 1$, `rescaledBoxPointCloud 1 ξ` reduces to `boxPointCloud ξ`. -/
theorem rescaledBoxPointCloud_one {d : ℕ} (ξ : Measure (EuclideanSpace ℝ (Fin d))) :
    rescaledBoxPointCloud 1 ξ = boxPointCloud ξ := by
  classical
  ext y
  rw [mem_rescaledBoxPointCloud_iff]
  simp [Real.one_rpow]

/-- Degree-`1` Alpha-complex total persistence $\mathrm{TP}_{H_1}^{\alpha}(n^{1/d} \xi)$ of the
$n^{1/d}$-rescaled point cloud of a realization $\xi$ (Section 6, Conjecture 1). -/
@[expose] noncomputable def rescaledBoxAlphaTP (d : ℕ) (n : ℝ)
    (ξ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  AbstractSimplicialComplex.alphaTotalPersistence (rescaledBoxPointCloud n ξ) 1

/-- Definitional unfolding of `rescaledBoxAlphaTP`. -/
theorem rescaledBoxAlphaTP_def (d : ℕ) (n : ℝ) (ξ : Measure (EuclideanSpace ℝ (Fin d))) :
    rescaledBoxAlphaTP d n ξ =
      AbstractSimplicialComplex.alphaTotalPersistence (rescaledBoxPointCloud n ξ) 1 :=
  rfl

/-- `rescaledBoxAlphaTP` is nonnegative on every realization $\xi$. -/
theorem rescaledBoxAlphaTP_nonneg (d : ℕ) (n : ℝ) (ξ : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ rescaledBoxAlphaTP d n ξ :=
  AbstractSimplicialComplex.alphaTotalPersistence_nonneg (rescaledBoxPointCloud n ξ) 1

/-- At $n = 1$, `rescaledBoxAlphaTP d 1 ξ` reduces to `boxAlphaTotalPersistence ξ`. -/
theorem rescaledBoxAlphaTP_one (d : ℕ) (ξ : Measure (EuclideanSpace ℝ (Fin d))) :
    rescaledBoxAlphaTP d 1 ξ = boxAlphaTotalPersistence ξ := by
  rw [rescaledBoxAlphaTP_def, rescaledBoxPointCloud_one, boxAlphaTotalPersistence_def]

/-- Exact $n^{1/d}$ scale homogeneity of `rescaledBoxAlphaTP` for $n > 0$. -/
theorem rescaledBoxAlphaTP_eq_rpow_mul {d : ℕ} {n : ℝ} (hn : 0 < n)
    (ξ : Measure (EuclideanSpace ℝ (Fin d))) :
    rescaledBoxAlphaTP d n ξ = n ^ ((1 : ℝ) / (d : ℝ)) * boxAlphaTotalPersistence ξ := by
  classical
  rw [rescaledBoxAlphaTP_def, rescaledBoxPointCloud, boxAlphaTotalPersistence_def]
  exact alphaTotalPersistence_image_smul (Real.rpow_pos_of_pos hn _) (boxPointCloud ξ) 1

/-- Expected degree-`1` Alpha-complex total persistence of the $n^{1/d}$-rescaled point cloud
$\mathbb{E}[\mathrm{TP}_{H_1}(n^{1/d} X_n)]$ for a Poisson point process with intensity $\Lambda$
(Section 6, Conjecture 1). -/
@[expose] noncomputable def expectedRescaledBoxAlphaTP (d : ℕ) (n : ℝ)
    (Λ : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite Λ] : ℝ :=
  ∫ ξ, rescaledBoxAlphaTP d n ξ ∂Λ.poissonLaw

/-- Definitional unfolding of `expectedRescaledBoxAlphaTP`. -/
theorem expectedRescaledBoxAlphaTP_def (d : ℕ) (n : ℝ)
    (Λ : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite Λ] :
    expectedRescaledBoxAlphaTP d n Λ = ∫ ξ, rescaledBoxAlphaTP d n ξ ∂Λ.poissonLaw :=
  rfl

/-- Expected $n^{1/d}$-rescaled degree-`1` Alpha total persistence is nonnegative. -/
theorem expectedRescaledBoxAlphaTP_nonneg (d : ℕ) (n : ℝ)
    (Λ : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite Λ] :
    0 ≤ expectedRescaledBoxAlphaTP d n Λ := by
  rw [expectedRescaledBoxAlphaTP_def]
  exact integral_nonneg fun ξ ↦ rescaledBoxAlphaTP_nonneg d n ξ

/-- At $n = 1$, `expectedRescaledBoxAlphaTP d 1 Λ` reduces to `expectedBoxAlphaTP Λ`. -/
theorem expectedRescaledBoxAlphaTP_one (d : ℕ) (Λ : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite Λ] :
    expectedRescaledBoxAlphaTP d 1 Λ = expectedBoxAlphaTP Λ := by
  rw [expectedRescaledBoxAlphaTP_def, expectedBoxAlphaTP_def]
  simp_rw [rescaledBoxAlphaTP_one]

/-- Exact $n^{1/d}$ scale homogeneity of `expectedRescaledBoxAlphaTP` for $n > 0$. -/
theorem expectedRescaledBoxAlphaTP_eq_rpow_mul {d : ℕ} {n : ℝ} (hn : 0 < n)
    (Λ : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite Λ] :
    expectedRescaledBoxAlphaTP d n Λ = n ^ ((1 : ℝ) / (d : ℝ)) * expectedBoxAlphaTP Λ := by
  rw [expectedRescaledBoxAlphaTP_def, expectedBoxAlphaTP_def]
  simp_rw [rescaledBoxAlphaTP_eq_rpow_mul hn, integral_const_mul]

/-- Concrete positive witness evaluating `rescaledBoxAlphaTP 2 n` on the finite atomic
point-process measure supported on `AbstractSimplicialComplex.unitSquareFour`. -/
theorem rescaledBoxAlphaTP_unitSquareFour {n : ℝ} (hn : 0 < n) :
    rescaledBoxAlphaTP 2 n
        (∑ x ∈ AbstractSimplicialComplex.unitSquareFour, Measure.dirac x) =
      n ^ ((1 : ℝ) / 2) * (Real.sqrt 2 / 2 - 1 / 2) ∧
    0 < rescaledBoxAlphaTP 2 n
        (∑ x ∈ AbstractSimplicialComplex.unitSquareFour, Measure.dirac x) := by
  classical
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    ∑ x ∈ AbstractSimplicialComplex.unitSquareFour, Measure.dirac x
  have hsum : ∀ (s : Finset (EuclideanSpace ℝ (Fin 2))) (A : Set (EuclideanSpace ℝ (Fin 2))),
      (∑ x ∈ s, Measure.dirac x) A = ∑ x ∈ s, Measure.dirac x A := by
    intro s A
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hposSing : μ.positiveSingletons = (AbstractSimplicialComplex.unitSquareFour : Set _) := by
    ext y
    rw [Measure.mem_positiveSingletons_iff, Finset.mem_coe]
    have hμy :
        μ {y} = ∑ x ∈ AbstractSimplicialComplex.unitSquareFour, (if x = y then 1 else 0) := by
      rw [hsum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Measure.dirac_apply, Set.indicator_apply]
      simp [eq_comm]
    rw [hμy, Finset.sum_ite_eq']
    split_ifs with hy <;> simp [hy]
  have hcloud : boxPointCloud μ = AbstractSimplicialComplex.unitSquareFour := by
    ext y
    simp [boxPointCloud_def, measureSupportFinset, hposSing]
  have heq : rescaledBoxAlphaTP 2 n μ = n ^ ((1 : ℝ) / 2) * (Real.sqrt 2 / 2 - 1 / 2) := by
    rw [rescaledBoxAlphaTP_eq_rpow_mul hn μ, boxAlphaTotalPersistence_def, hcloud,
      AbstractSimplicialComplex.alphaTotalPersistence_unitSquareFour_one]
    norm_num
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos := AbstractSimplicialComplex.alphaTotalPersistence_unitSquareFour_one_pos
  rw [AbstractSimplicialComplex.alphaTotalPersistence_unitSquareFour_one] at hpos
  exact mul_pos (Real.rpow_pos_of_pos hn _) hpos

/-- Excess expected $H_1$ Alpha total persistence
$\delta\mathrm{TP}(k_0, \varepsilon)
  \equiv \mathbb{E}[\mathrm{TP}_{H_1}(X_n)] - \mathbb{E}[\mathrm{TP}_{H_1}(X_n^{\rho_0})]$
over the homogeneous baseline $\varepsilon = 0$ (Section 6, Conjecture 1). -/
@[expose] noncomputable def excessBoxAlphaTP (d : ℕ) [NeZero d] (L ρ₀ ε k₀ : ℝ) : ℝ :=
  expectedBoxAlphaTP (inhomBoxIntensity d L ρ₀ ε k₀) -
    expectedBoxAlphaTP (inhomBoxIntensity d L ρ₀ 0 k₀)

/-- Definitional unfolding of `excessBoxAlphaTP`. -/
theorem excessBoxAlphaTP_def (d : ℕ) [NeZero d] (L ρ₀ ε k₀ : ℝ) :
    excessBoxAlphaTP d L ρ₀ ε k₀ =
      expectedBoxAlphaTP (inhomBoxIntensity d L ρ₀ ε k₀) -
        expectedBoxAlphaTP (inhomBoxIntensity d L ρ₀ 0 k₀) :=
  rfl

/-- At $\varepsilon = 0$, the excess expected Alpha total persistence vanishes identically. -/
@[simp, grind =]
theorem excessBoxAlphaTP_zero (d : ℕ) [NeZero d] (L ρ₀ k₀ : ℝ) :
    excessBoxAlphaTP d L ρ₀ 0 k₀ = 0 := by
  simp [excessBoxAlphaTP_def]

private theorem expectedBoxAlphaTP_congr {d : ℕ}
    {Λ₁ Λ₂ : Measure (EuclideanSpace ℝ (Fin d))} [SigmaFinite Λ₁] [SigmaFinite Λ₂]
    (h : Λ₁ = Λ₂) :
    expectedBoxAlphaTP Λ₁ = expectedBoxAlphaTP Λ₂ := by
  subst h
  rfl

/-- Scaled excess expected $H_1$ Alpha total persistence of the $n^{1/d}$-rescaled point cloud
$\delta\mathrm{TP}_n(k_0, \varepsilon)
  \equiv \mathbb{E}[\mathrm{TP}_{H_1}(n^{1/d} X_n)]
    - \mathbb{E}[\mathrm{TP}_{H_1}(n^{1/d} X_n^{\rho_0})]$
at scaling parameter $n$ (Section 6, Conjecture 1). -/
@[expose] noncomputable def scaledExcessBoxAlphaTP (d : ℕ) [NeZero d] (L n ρ₀ ε k₀ : ℝ) : ℝ :=
  expectedRescaledBoxAlphaTP d n (scaledInhomBoxIntensity d L n ρ₀ ε k₀) -
    expectedRescaledBoxAlphaTP d n (scaledInhomBoxIntensity d L n ρ₀ 0 k₀)

/-- Definitional unfolding of `scaledExcessBoxAlphaTP`. -/
theorem scaledExcessBoxAlphaTP_def (d : ℕ) [NeZero d] (L n ρ₀ ε k₀ : ℝ) :
    scaledExcessBoxAlphaTP d L n ρ₀ ε k₀ =
      expectedRescaledBoxAlphaTP d n (scaledInhomBoxIntensity d L n ρ₀ ε k₀) -
        expectedRescaledBoxAlphaTP d n (scaledInhomBoxIntensity d L n ρ₀ 0 k₀) :=
  rfl

/-- At $\varepsilon = 0$, the scaled excess expected Alpha total persistence vanishes
identically. -/
@[simp, grind =]
theorem scaledExcessBoxAlphaTP_zero (d : ℕ) [NeZero d] (L n ρ₀ k₀ : ℝ) :
    scaledExcessBoxAlphaTP d L n ρ₀ 0 k₀ = 0 := by
  simp [scaledExcessBoxAlphaTP_def]

/-- At $n = 1$, `scaledExcessBoxAlphaTP` reduces to `excessBoxAlphaTP`. -/
theorem scaledExcessBoxAlphaTP_one (d : ℕ) [NeZero d] (L ρ₀ ε k₀ : ℝ) :
    scaledExcessBoxAlphaTP d L 1 ρ₀ ε k₀ = excessBoxAlphaTP d L ρ₀ ε k₀ := by
  rw [scaledExcessBoxAlphaTP_def, excessBoxAlphaTP_def,
    expectedRescaledBoxAlphaTP_one, expectedRescaledBoxAlphaTP_one]
  congr 1
  · exact expectedBoxAlphaTP_congr (by rw [scaledInhomBoxIntensity_def, one_mul])
  · exact expectedBoxAlphaTP_congr (by rw [scaledInhomBoxIntensity_def, one_mul])

/-- Large-$n$ normalized limit of the scaled excess expected $H_1$ Alpha total persistence
$\delta\mathrm{TP}_{\infty}(k_0, \varepsilon)
  = \lim_{n \to \infty} \delta\mathrm{TP}_n(k_0, \varepsilon) / n$
(Section 6, Conjecture 1). -/
@[expose] noncomputable def asymptoticExcessBoxAlphaTP (d : ℕ) [NeZero d] (L ρ₀ ε k₀ : ℝ) : ℝ :=
  Filter.limUnder atTop (fun n : ℕ ↦ scaledExcessBoxAlphaTP d L n ρ₀ ε k₀ / (n : ℝ))

/-- Definitional unfolding of `asymptoticExcessBoxAlphaTP`. -/
theorem asymptoticExcessBoxAlphaTP_def (d : ℕ) [NeZero d] (L ρ₀ ε k₀ : ℝ) :
    asymptoticExcessBoxAlphaTP d L ρ₀ ε k₀ =
      Filter.limUnder atTop (fun n : ℕ ↦ scaledExcessBoxAlphaTP d L n ρ₀ ε k₀ / (n : ℝ)) :=
  rfl

end ExpectedPersistence

/-! ### 3. Trigonometric Mode Integrals and Box Reduction -/

section ModeIntegrals

/-- Periodic box wavevector $k_0 = \frac{2\pi m}{L}$ for integer mode $m \in \mathbb{Z}$
(Section 6, heuristic derivation of Conjecture 1). -/
@[expose] noncomputable def periodicWavevector (L : ℝ) (m : ℤ) : ℝ :=
  2 * Real.pi * (m : ℝ) / L

/-- Definitional unfolding of `periodicWavevector`. -/
theorem periodicWavevector_def (L : ℝ) (m : ℤ) :
    periodicWavevector L m = 2 * Real.pi * (m : ℝ) / L :=
  rfl

/-- For $L > 0$ and $m \neq 0$, `periodicWavevector L m` is nonzero. -/
theorem periodicWavevector_ne_zero {L : ℝ} (hL : 0 < L) {m : ℤ} (hm : m ≠ 0) :
    periodicWavevector L m ≠ 0 := by
  rw [periodicWavevector_def]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hm))
    hL.ne'

/-- Exact antiderivative evaluation $\int_0^L \cos(k_0 t)\, dt = \frac{\sin(k_0 L)}{k_0}$
for any nonzero wavenumber $k_0 \neq 0$. -/
theorem intervalIntegral_cos_mul (k₀ L : ℝ) (hk : k₀ ≠ 0) :
    ∫ t in (0 : ℝ)..L, Real.cos (k₀ * t) = Real.sin (k₀ * L) / k₀ := by
  have hderiv :
      ∀ t ∈ uIcc (0 : ℝ) L,
        HasDerivAt (fun s : ℝ ↦ Real.sin (k₀ * s) / k₀) (Real.cos (k₀ * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin (k₀ * s)) (Real.cos (k₀ * t) * k₀) t :=
      (Real.hasDerivAt_sin (k₀ * t)).comp t (by simpa using (hasDerivAt_id t).const_mul k₀)
    simpa [mul_div_cancel_right₀ _ hk] using h1.div_const k₀
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 L)]
  simp

/-- Exact antiderivative evaluation
$\int_0^L \cos^2(k_0 t)\, dt = \frac{L}{2} + \frac{\sin(2 k_0 L)}{4 k_0}$
for any nonzero wavenumber $k_0 \neq 0$. -/
theorem intervalIntegral_cos_sq_mul (k₀ L : ℝ) (hk : k₀ ≠ 0) :
    ∫ t in (0 : ℝ)..L, Real.cos (k₀ * t) ^ 2 = L / 2 + Real.sin (2 * k₀ * L) / (4 * k₀) := by
  have hderiv :
      ∀ t ∈ uIcc (0 : ℝ) L,
        HasDerivAt (fun s : ℝ ↦ s / 2 + Real.sin (2 * k₀ * s) / (4 * k₀))
          (Real.cos (k₀ * t) ^ 2) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := by
      simpa using (hasDerivAt_id t).div_const (2 : ℝ)
    have hsin :
        HasDerivAt (fun s : ℝ ↦ Real.sin (2 * k₀ * s) / (4 * k₀))
          ((Real.cos (2 * k₀ * t) * (2 * k₀)) / (4 * k₀)) t :=
      ((Real.hasDerivAt_sin (2 * k₀ * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul (2 * k₀))).div_const (4 * k₀)
    have hval : 1 / 2 + (Real.cos (2 * k₀ * t) * (2 * k₀)) / (4 * k₀) = Real.cos (k₀ * t) ^ 2 := by
      rw [show 2 * k₀ * t = 2 * (k₀ * t) by ring, Real.cos_two_mul]
      field_simp [hk]
      ring
    exact hval ▸ hlin.add hsin
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 L)]
  simp

/-- First-order Fourier mode cancellation $\int_0^L \cos(k_0 t)\, dt = 0$ for all
$k_0 \in \frac{2\pi}{L}\mathbb{Z}_{\neq 0}$ (Section 6, heuristic derivation). -/
theorem intervalIntegral_cos_periodic {L : ℝ} (hL : 0 < L) {m : ℤ} (hm : m ≠ 0) :
    ∫ t in (0 : ℝ)..L, Real.cos (periodicWavevector L m * t) = 0 := by
  rw [intervalIntegral_cos_mul _ L (periodicWavevector_ne_zero hL hm)]
  have harg : periodicWavevector L m * L = 0 + (m : ℝ) * (2 * Real.pi) := by
    rw [periodicWavevector_def, div_mul_cancel₀ _ hL.ne']
    ring
  rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_zero, zero_div]

/-- Second-order Parseval identity $\int_0^L \cos^2(k_0 t)\, dt = L / 2$ for all
$k_0 \in \frac{2\pi}{L}\mathbb{Z}_{\neq 0}$ (Section 6, heuristic derivation). -/
theorem intervalIntegral_cos_sq_periodic {L : ℝ} (hL : 0 < L) {m : ℤ} (hm : m ≠ 0) :
    ∫ t in (0 : ℝ)..L, Real.cos (periodicWavevector L m * t) ^ 2 = L / 2 := by
  rw [intervalIntegral_cos_sq_mul _ L (periodicWavevector_ne_zero hL hm)]
  have harg : 2 * periodicWavevector L m * L = 0 + ((2 * m : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [periodicWavevector_def]
    push_cast
    field_simp [hL.ne']
    ring
  rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_zero, zero_div, add_zero]

/-- Fubini reduction of a first-coordinate integral over the $(d + 1)$-dimensional cube
$[0, L]^{d + 1}$:
$\int_{[0, L]^{d + 1}} f(x_1)\, dx = \left(\int_0^L f(t)\, dt\right) L^d$. -/
theorem integral_boxSet_coord0 (d : ℕ) {L : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ) :
    ∫ x in boxSet (d + 1) L, f (WithLp.ofLp x 0) = (∫ t in (0 : ℝ)..L, f t) * L ^ d := by
  let e := ((MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0)
  have he : MeasurePreserving e :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0)
  let S₁ : Set ℝ := Icc 0 L
  let S₂ : Set (Fin d → ℝ) := univ.pi (fun _ : Fin d ↦ Icc (0 : ℝ) L)
  have hS₂ : MeasurableSet S₂ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hind :
      ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
        (boxSet (d + 1) L).indicator (fun y ↦ f (WithLp.ofLp y 0)) x =
          (S₁ ×ˢ S₂).indicator (fun p : ℝ × (Fin d → ℝ) ↦ f p.1 * (1 : ℝ)) (e x) := by
    intro x
    have hx_mem : x ∈ boxSet (d + 1) L ↔ e x ∈ S₁ ×ˢ S₂ := by
      simp only [mem_boxSet_iff, mem_prod, S₁, S₂, mem_univ_pi, e,
        MeasurableEquiv.trans_apply, MeasurableEquiv.toLp_symm_apply,
        MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
      exact ⟨fun hx ↦ ⟨hx 0, fun j ↦ hx j.succ⟩,
        fun ⟨h0, hsucc⟩ i ↦ Fin.cases h0 hsucc i⟩
    by_cases hx : x ∈ boxSet (d + 1) L
    · rw [indicator_of_mem hx, indicator_of_mem (hx_mem.mp hx)]
      simp [e]
    · rw [indicator_of_notMem hx, indicator_of_notMem (fun h ↦ hx (hx_mem.mpr h))]
  have hvolS₂ : volume.real S₂ = L ^ d := by
    rw [measureReal_def, volume_pi_pi]
    simp [Real.volume_Icc, ENNReal.toReal_ofReal hL]
  calc
    ∫ x in boxSet (d + 1) L, f (WithLp.ofLp x 0)
        = ∫ x, (boxSet (d + 1) L).indicator (fun y ↦ f (WithLp.ofLp y 0)) x :=
          (integral_indicator (measurableSet_boxSet (d + 1) L)).symm
    _ = ∫ x, (S₁ ×ˢ S₂).indicator (fun p : ℝ × (Fin d → ℝ) ↦ f p.1 * (1 : ℝ)) (e x) := by
          simp_rw [hind]
    _ = ∫ p : ℝ × (Fin d → ℝ),
          (S₁ ×ˢ S₂).indicator (fun q : ℝ × (Fin d → ℝ) ↦ f q.1 * (1 : ℝ)) p :=
          he.integral_comp' _
    _ = ∫ p in S₁ ×ˢ S₂, f p.1 * (1 : ℝ) := integral_indicator (measurableSet_Icc.prod hS₂)
    _ = (∫ t in S₁, f t) * (∫ _ in S₂, (1 : ℝ)) :=
          setIntegral_prod_mul f (fun _ ↦ (1 : ℝ)) S₁ S₂
    _ = (∫ t in (0 : ℝ)..L, f t) * L ^ d := by
          rw [setIntegral_const, smul_eq_mul, mul_one, hvolS₂,
            integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL]

/-- Dimension-indexed version of `integral_boxSet_coord0` for any `d ≥ 1` (`[NeZero d]`):
$\int_{[0, L]^d} f(x_1)\, dx = \left(\int_0^L f(t)\, dt\right) L^{d - 1}$. -/
theorem integral_boxSet_coord0_neZero (d : ℕ) [NeZero d] {L : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ) :
    ∫ x in boxSet d L, f (WithLp.ofLp x 0) = (∫ t in (0 : ℝ)..L, f t) * L ^ (d - 1) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  simpa using integral_boxSet_coord0 d' hL f

/-- For any periodic wavenumber $k_0 = 2\pi m / L$ ($m \neq 0$), the expected total point count
of the inhomogeneous Poisson process `inhomBoxIntensity d L ρ₀ ε k₀` equals $\rho_0 L^d$,
matching the homogeneous Poisson baseline ($\varepsilon = 0$). -/
theorem expectedCount_inhomBoxIntensity_eq (d : ℕ) [NeZero d] {L : ℝ} (hL : 0 < L)
    {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) {ε : ℝ} (hε : |ε| ≤ 1) {m : ℤ} (hm : m ≠ 0) :
    (inhomBoxIntensity d L ρ₀ ε (periodicWavevector L m) univ).toReal = ρ₀ * L ^ d := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  let φ : EuclideanSpace ℝ (Fin (d' + 1)) → ℝ :=
    fun x ↦ sinusoidalIntensity ρ₀ ε (periodicWavevector L m) (WithLp.ofLp x 0)
  have hφ_nn : 0 ≤ᶠ[ae (volume.restrict (boxSet (d' + 1) L))] φ :=
    Filter.Eventually.of_forall fun x ↦ sinusoidalIntensity_nonneg hρ₀ hε _ _
  have hφ_int :=
    integrable_sinusoidalIntensity_boxSet (d' + 1) hL.le ρ₀ ε (periodicWavevector L m)
  have hmass :
      inhomBoxIntensity (d' + 1) L ρ₀ ε (periodicWavevector L m) univ =
        ENNReal.ofReal (∫ x in boxSet (d' + 1) L, φ x) := by
    rw [inhomBoxIntensity_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hφ_int hφ_nn]
  have hint_1d :
      ∫ t in (0 : ℝ)..L, sinusoidalIntensity ρ₀ ε (periodicWavevector L m) t = ρ₀ * L := by
    simp_rw [sinusoidalIntensity_def, mul_add, mul_one, ← mul_assoc]
    have hint1 : IntervalIntegrable (fun _ : ℝ ↦ ρ₀) volume 0 L := intervalIntegrable_const
    have hint2 :
        IntervalIntegrable (fun t : ℝ ↦ ρ₀ * ε * Real.cos (periodicWavevector L m * t))
          volume 0 L := Continuous.intervalIntegrable (by fun_prop) 0 L
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, intervalIntegral.integral_const_mul, intervalIntegral_cos_periodic hL hm,
      mul_zero, add_zero, mul_comm]
  have hint_box : ∫ x in boxSet (d' + 1) L, φ x = ρ₀ * L ^ (d' + 1) := by
    change ∫ x in boxSet (d' + 1) L,
      sinusoidalIntensity ρ₀ ε (periodicWavevector L m) (WithLp.ofLp x 0) = _
    rw [integral_boxSet_coord0 d' hL.le, hint_1d, pow_succ]
    ring
  rw [hmass, hint_box, ENNReal.toReal_ofReal (mul_nonneg hρ₀ (pow_nonneg hL.le _))]

/-- For any periodic wavenumber $k_0 = 2\pi m / L$ ($m \neq 0$) and scaling $n \ge 0$, the
expected total point count of `scaledInhomBoxIntensity d L n ρ₀ ε k₀` equals $n \rho_0 L^d$,
matching the scaled homogeneous Poisson baseline ($\varepsilon = 0$). -/
theorem expectedCount_scaledInhomBoxIntensity_eq (d : ℕ) [NeZero d] {L : ℝ} (hL : 0 < L)
    {n : ℝ} (hn : 0 ≤ n) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) {ε : ℝ} (hε : |ε| ≤ 1)
    {m : ℤ} (hm : m ≠ 0) :
    (scaledInhomBoxIntensity d L n ρ₀ ε (periodicWavevector L m) univ).toReal =
      n * ρ₀ * L ^ d := by
  rw [scaledInhomBoxIntensity_def]
  exact expectedCount_inhomBoxIntensity_eq d hL (mul_nonneg hn hρ₀) hε hm

end ModeIntegrals

/-! ### 4. Unconditional C^2 Taylor–Parseval Flatness of the Local Functional -/

section LocalFunctionalFlatness

/-- Local intensity functional $F_g(\rho_0, \varepsilon, k_0) = \int_{[0, L]^d} g(\rho(x))\, dx$
appearing in the Divol–Polonik / Hiraoka–Shirai–Trinh asymptotic (Section 6, Conjecture 1). -/
@[expose]
noncomputable def localFunctional (d : ℕ) [NeZero d] (L : ℝ) (g : ℝ → ℝ) (ρ₀ ε k₀ : ℝ) : ℝ :=
  ∫ x in boxSet d L, g (sinusoidalIntensity ρ₀ ε k₀ (WithLp.ofLp x 0))

/-- Definitional unfolding of `localFunctional`. -/
theorem localFunctional_def (d : ℕ) [NeZero d] (L : ℝ) (g : ℝ → ℝ) (ρ₀ ε k₀ : ℝ) :
    localFunctional d L g ρ₀ ε k₀ =
      ∫ x in boxSet d L, g (sinusoidalIntensity ρ₀ ε k₀ (WithLp.ofLp x 0)) :=
  rfl

/-- Leading local-functional excess
$\delta\mathrm{TP}_{\mathrm{loc}}(k_0, \varepsilon)
  = n \int_{[0, L]^d} \bigl(g(\rho(x)) - g(\rho_0)\bigr)\, dx$
(Section 6, Conjecture 1). -/
@[expose] noncomputable def localFunctionalExcess (d : ℕ) [NeZero d] (L n : ℝ) (g : ℝ → ℝ)
    (ρ₀ ε k₀ : ℝ) : ℝ :=
  n * (localFunctional d L g ρ₀ ε k₀ - localFunctional d L g ρ₀ 0 k₀)

/-- Definitional unfolding of `localFunctionalExcess`. -/
theorem localFunctionalExcess_def (d : ℕ) [NeZero d] (L n : ℝ) (g : ℝ → ℝ) (ρ₀ ε k₀ : ℝ) :
    localFunctionalExcess d L n g ρ₀ ε k₀ =
      n * (localFunctional d L g ρ₀ ε k₀ - localFunctional d L g ρ₀ 0 k₀) :=
  rfl

/-- At $\varepsilon = 0$, the local-functional excess vanishes identically. -/
@[simp, grind =]
theorem localFunctionalExcess_zero (d : ℕ) [NeZero d] (L n : ℝ) (g : ℝ → ℝ) (ρ₀ k₀ : ℝ) :
    localFunctionalExcess d L n g ρ₀ 0 k₀ = 0 := by
  simp [localFunctionalExcess_def]

/-- Exact vanishing of the $O(\varepsilon)$ term in the second-order expansion of
`localFunctionalExcess` for all $k_0 = 2\pi m / L$ with $m \in \mathbb{Z} \setminus \{0\}$
(Section 6, heuristic derivation). -/
theorem localFunctional_first_order_eq_zero (d : ℕ) [NeZero d] {L : ℝ} (hL : 0 < L)
    (g : ℝ → ℝ) (ρ₀ ε : ℝ) {m : ℤ} (hm : m ≠ 0) :
    ∫ x in boxSet d L,
      deriv g ρ₀ * (ε * ρ₀ * Real.cos (periodicWavevector L m * WithLp.ofLp x 0)) = 0 := by
  rw [integral_boxSet_coord0_neZero d hL.le
    (fun t : ℝ ↦ deriv g ρ₀ * (ε * ρ₀ * Real.cos (periodicWavevector L m * t)))]
  simp_rw [← mul_assoc]
  rw [intervalIntegral.integral_const_mul, intervalIntegral_cos_periodic hL hm, mul_zero,
    zero_mul]

/-- Exact evaluation of the $O(\varepsilon^2)$ term in the second-order expansion of
`localFunctionalExcess` for all $k_0 = 2\pi m / L$ with $m \in \mathbb{Z} \setminus \{0\}$:
$\frac{n}{2} g''(\rho_0) \varepsilon^2 \rho_0^2 \int_{[0, L]^d} \cos^2(k_0 x_1)\, dx
  = \frac{n}{4} g''(\rho_0) \varepsilon^2 \rho_0^2 L^d$
(Section 6, heuristic derivation). -/
theorem localFunctional_second_order_eq (d : ℕ) [NeZero d] {L : ℝ} (hL : 0 < L)
    (n : ℝ) (g : ℝ → ℝ) (ρ₀ ε : ℝ) {m : ℤ} (hm : m ≠ 0) :
    (n / 2) * deriv (deriv g) ρ₀ * ε ^ 2 * ρ₀ ^ 2 *
        (∫ x in boxSet d L, Real.cos (periodicWavevector L m * WithLp.ofLp x 0) ^ 2) =
      (n / 4) * deriv (deriv g) ρ₀ * ε ^ 2 * ρ₀ ^ 2 * L ^ d := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  rw [integral_boxSet_coord0 d' hL.le
    (fun t : ℝ ↦ Real.cos (periodicWavevector L m * t) ^ 2),
    intervalIntegral_cos_sq_periodic hL hm, pow_succ]
  ring

private theorem isCompact_boxSet (d : ℕ) (L : ℝ) : IsCompact (boxSet d L) := by
  have hto : Continuous (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)
  have hpre :
      boxSet d L =
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)) '' (univ.pi fun _ : Fin d ↦ Icc (0 : ℝ) L) := by
    ext x
    simp only [mem_boxSet_iff, mem_image, mem_univ_pi, MeasurableEquiv.coe_toLp]
    exact ⟨fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by subst hyx; exact hy⟩
  rw [hpre]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image hto

/-- Second-order Peano Taylor remainder bound for a function $g : \mathbb{R} \to \mathbb{R}$
that is $C^2$ at $\rho_0$: for every $\eta > 0$, there exists $\delta > 0$ such that
$|t| < \delta$ implies
$|g(\rho_0 + t) - g(\rho_0) - g'(\rho_0) t - \frac{1}{2} g''(\rho_0) t^2| \le \eta t^2$. -/
theorem taylor_second_order_remainder_at {g : ℝ → ℝ} {ρ₀ : ℝ} (hg : ContDiffAt ℝ 2 g ρ₀)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      |g (ρ₀ + t) - g ρ₀ - deriv g ρ₀ * t - (1 / 2) * deriv (deriv g) ρ₀ * t ^ 2| ≤ η * t ^ 2 := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp (hg.eventually (by simp))
  have hg2_cont : ContinuousAt (deriv (deriv g)) ρ₀ :=
    ((hg.derivWithin (m := 1) (by norm_num)).derivWithin (m := 0) (by norm_num)).continuousAt
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hg2_cont η hη
  refine ⟨min δ₀ δ₁, lt_min hδ₀_pos hδ₁_pos, fun t ht ↦ ?_⟩
  have hdist : ∀ s ∈ Icc (0 : ℝ) 1, dist (ρ₀ + s * t) ρ₀ < min δ₀ δ₁ := fun s hs ↦ by
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg t)
      (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)) ht
  have hg_at : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 g (ρ₀ + s * t) :=
    fun s hs ↦ hδ₀ (lt_of_lt_of_le (hdist s hs) (min_le_left _ _))
  have hlin : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ ρ₀ + u * t) t s := fun s ↦ by
    simpa using ((hasDerivAt_id s).mul_const t).const_add ρ₀
  let ψ : ℝ → ℝ := fun s ↦ deriv g (ρ₀ + s * t) - deriv g ρ₀ - deriv (deriv g) ρ₀ * (s * t)
  have hψ_deriv :
      ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt ψ (t * (deriv (deriv g) (ρ₀ + s * t) - deriv (deriv g) ρ₀))
          (Icc 0 1) s := fun s hs ↦ by
    have h1 := ((hg_at s hs).derivWithin (m := 1) (by norm_num)).differentiableAt
      (by simp) |>.hasDerivAt.comp s (hlin s)
    have h2 : HasDerivAt (fun _ : ℝ ↦ deriv g ρ₀) 0 s := hasDerivAt_const s _
    have h3 : HasDerivAt (fun u : ℝ ↦ deriv (deriv g) ρ₀ * (u * t))
        (deriv (deriv g) ρ₀ * t) s := by
      have h := ((hasDerivAt_id s).mul_const t).const_mul (deriv (deriv g) ρ₀)
      rwa [one_mul] at h
    exact (((h1.sub h2).sub h3).congr_deriv (by ring)).hasDerivWithinAt
  have hψ_bound :
      ∀ s ∈ Ico (0 : ℝ) 1, ‖t * (deriv (deriv g) (ρ₀ + s * t) - deriv (deriv g) ρ₀)‖ ≤ η * |t| :=
    fun s hs ↦ by
      have hdiff2 : |deriv (deriv g) (ρ₀ + s * t) - deriv (deriv g) ρ₀| ≤ η := by
        have h := hδ₁ (lt_of_lt_of_le (hdist s (Ico_subset_Icc_self hs)) (min_le_right _ _))
        rw [Real.dist_eq] at h
        exact h.le
      rw [Real.norm_eq_abs, abs_mul, mul_comm |t|]
      exact mul_le_mul_of_nonneg_right hdiff2 (abs_nonneg t)
  have hψ_le : ∀ s ∈ Icc (0 : ℝ) 1, |ψ s| ≤ η * |t| := fun s hs ↦ by
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hψ_deriv hψ_bound s hs
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    rw [hψ0, sub_zero, Real.norm_eq_abs, sub_zero] at hmv
    exact hmv.trans (by simpa using mul_le_mul_of_nonneg_left hs.2 (by positivity))
  let φ : ℝ → ℝ := fun s ↦
    g (ρ₀ + s * t) - g ρ₀ - deriv g ρ₀ * (s * t) - (1 / 2) * deriv (deriv g) ρ₀ * (s * t) ^ 2
  have hφ_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (t * ψ s) (Icc 0 1) s :=
    fun s hs ↦ by
      have h1 := ((hg_at s hs).differentiableAt (by simp)).hasDerivAt.comp s (hlin s)
      have h2 : HasDerivAt (fun _ : ℝ ↦ g ρ₀) 0 s := hasDerivAt_const s _
      have h3 : HasDerivAt (fun u : ℝ ↦ deriv g ρ₀ * (u * t)) (deriv g ρ₀ * t) s := by
        have h := ((hasDerivAt_id s).mul_const t).const_mul (deriv g ρ₀)
        rwa [one_mul] at h
      have hsq : HasDerivAt (fun u : ℝ ↦ (u * t) ^ 2) (2 * (s * t) * t) s := by
        have h := (((hasDerivAt_id s).mul_const t).pow 2)
        refine h.congr_deriv ?_
        dsimp
        ring
      have h4 := hsq.const_mul ((1 / 2) * deriv (deriv g) ρ₀)
      exact ((((h1.sub h2).sub h3).sub h4).congr_deriv (by dsimp [ψ]; ring)).hasDerivWithinAt
  have hφ_bound : ∀ s ∈ Ico (0 : ℝ) 1, ‖t * ψ s‖ ≤ η * t ^ 2 := fun s hs ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |t| * |ψ s| ≤ |t| * (η * |t|) :=
          mul_le_mul_of_nonneg_left (hψ_le s (Ico_subset_Icc_self hs)) (abs_nonneg t)
      _ = η * t ^ 2 := by rw [← sq_abs t]; ring
  have hφ_mv := norm_image_sub_le_of_norm_deriv_le_segment_01' hφ_deriv hφ_bound
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 :
      φ 1 = g (ρ₀ + t) - g ρ₀ - deriv g ρ₀ * t - (1 / 2) * deriv (deriv g) ρ₀ * t ^ 2 := by
    simp [φ]
  rwa [hφ0, hφ1, sub_zero, Real.norm_eq_abs] at hφ_mv

/-- Second-order Peano Taylor remainder bound for a globally $C^2$ function
$g : \mathbb{R} \to \mathbb{R}$. -/
theorem taylor_second_order_remainder {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (ρ₀ : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      |g (ρ₀ + t) - g ρ₀ - deriv g ρ₀ * t - (1 / 2) * deriv (deriv g) ρ₀ * t ^ 2| ≤ η * t ^ 2 :=
  taylor_second_order_remainder_at hg.contDiffAt hη

/-- **Unconditional $C^2((0, \infty))$ Taylor–Parseval flatness of the local functional**:
for any $d \ge 1$ (`[NeZero d]`), $L > 0$, $\rho_0 > 0$, $n \in \mathbb{R}$, function
$g : \mathbb{R} \to \mathbb{R}$ satisfying `ContDiffOn ℝ 2 g (Set.Ioi 0)`, and nonzero mode
$m \in \mathbb{Z} \setminus \{0\}$ ($k_0 = 2\pi m / L$), the local-functional excess satisfies
$\lim_{\varepsilon \to 0,\; \varepsilon \neq 0}
  \frac{\delta\mathrm{TP}_{\mathrm{loc}}(k_0, \varepsilon)}{\varepsilon^2}
  = \frac{n}{4} g''(\rho_0) \rho_0^2 L^d$,
which is independent of $m$ (Section 6, Conjecture 1 derivation). -/
theorem tendsto_localFunctionalExcess_div_sq_of_contDiffOn (d : ℕ) [NeZero d] {L : ℝ} (hL : 0 < L)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (n : ℝ) {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Ioi 0))
    {m : ℤ} (hm : m ≠ 0) :
    Tendsto
      (fun ε : ℝ ↦ localFunctionalExcess d L n g ρ₀ ε (periodicWavevector L m) / ε ^ 2)
      (nhdsWithin 0 {0}ᶜ)
      (nhds ((n / 4) * deriv (deriv g) ρ₀ * ρ₀ ^ 2 * L ^ d)) := by
  let k₀ := periodicWavevector L m
  have hfin_box : IsFiniteMeasure (volume.restrict (boxSet d L)) :=
    ⟨by simpa using volume_boxSet_lt_top d hL.le⟩
  have hbox_real : (volume.restrict (boxSet d L)).real univ = L ^ d := by
    rw [measureReal_def, Measure.restrict_apply_univ, volume_boxSet d hL.le,
      ENNReal.toReal_ofReal (pow_nonneg hL.le _)]
  have hcomp_isCompact : IsCompact (boxSet d L) := isCompact_boxSet d L
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro γ hγ
  let C : ℝ := |n| * ρ₀ ^ 2 * L ^ d + 1
  have hC_pos : 0 < C := by positivity
  let η : ℝ := γ / (2 * C)
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    taylor_second_order_remainder_at (hg.contDiffAt (isOpen_Ioi.mem_nhds hρ₀)) hη
  refine ⟨min (δ / ρ₀) (1 / 2), lt_min (div_pos hδ_pos hρ₀) (by norm_num),
    fun ε hε_ne hε_dist ↦ ?_⟩
  have hε0 : ε ≠ 0 := by simpa using hε_ne
  rw [Real.dist_eq, sub_zero] at hε_dist
  have hε_lt : |ε| * ρ₀ < δ := (lt_div_iff₀ hρ₀).mp (lt_of_lt_of_le hε_dist (min_le_left _ _))
  have hε_half : |ε| < 1 / 2 := lt_of_lt_of_le hε_dist (min_le_right _ _)
  have hsin_pos :
      ∀ x : EuclideanSpace ℝ (Fin d), sinusoidalIntensity ρ₀ ε k₀ (WithLp.ofLp x 0) ∈ Set.Ioi 0 :=
    fun x ↦ by
      rw [mem_Ioi, sinusoidalIntensity_def]
      have hcos : |ε * Real.cos (k₀ * WithLp.ofLp x 0)| < 1 / 2 := by
        rw [abs_mul]
        exact lt_of_le_of_lt
          (mul_le_of_le_one_right (abs_nonneg ε) (Real.abs_cos_le_one _)) hε_half
      exact mul_pos hρ₀ (by linarith [(abs_lt.mp hcos).1])
  have hsin_cont :
      Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
        g (sinusoidalIntensity ρ₀ ε k₀ (WithLp.ofLp x 0))) :=
    hg.continuousOn.comp_continuous (by unfold sinusoidalIntensity; fun_prop) hsin_pos
  have hdiff_eq :
      localFunctionalExcess d L n g ρ₀ ε k₀ =
        n * ∫ x in boxSet d L, (g (sinusoidalIntensity ρ₀ ε k₀ (WithLp.ofLp x 0)) - g ρ₀) := by
    rw [localFunctionalExcess_def, localFunctional_def, localFunctional_def]
    simp_rw [sinusoidalIntensity_zero]
    rw [integral_sub (hsin_cont.continuousOn.integrableOn_compact hcomp_isCompact)
      (integrableOn_const (hs := (volume_boxSet_lt_top d hL.le).ne))]
  let f0 : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ g (sinusoidalIntensity ρ₀ ε k₀ (WithLp.ofLp x 0)) - g ρ₀
  let f1 : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ deriv g ρ₀ * (ε * ρ₀ * Real.cos (k₀ * WithLp.ofLp x 0))
  let f2 : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ (1 / 2) * deriv (deriv g) ρ₀ * (ε * ρ₀ * Real.cos (k₀ * WithLp.ofLp x 0)) ^ 2
  have hf0_int : IntegrableOn f0 (boxSet d L) :=
    (hsin_cont.sub continuous_const).continuousOn.integrableOn_compact hcomp_isCompact
  have hf1_int : IntegrableOn f1 (boxSet d L) :=
    (by unfold f1; fun_prop : Continuous f1).continuousOn.integrableOn_compact hcomp_isCompact
  have hf2_int : IntegrableOn f2 (boxSet d L) :=
    (by unfold f2; fun_prop : Continuous f2).continuousOn.integrableOn_compact hcomp_isCompact
  have hf01_int : IntegrableOn (fun x ↦ f0 x - f1 x) (boxSet d L) := hf0_int.sub hf1_int
  have hf1_zero : ∫ x in boxSet d L, f1 x = 0 :=
    localFunctional_first_order_eq_zero d hL g ρ₀ ε hm
  have hf2_val :
      n * ∫ x in boxSet d L, f2 x = (n / 4) * deriv (deriv g) ρ₀ * ε ^ 2 * ρ₀ ^ 2 * L ^ d := by
    have hfun :
        f2 = fun x : EuclideanSpace ℝ (Fin d) ↦
          ((1 / 2) * deriv (deriv g) ρ₀ * ε ^ 2 * ρ₀ ^ 2) *
            Real.cos (k₀ * WithLp.ofLp x 0) ^ 2 := by
      ext x; dsimp [f2]; ring
    rw [hfun, integral_const_mul]
    have h2 := localFunctional_second_order_eq d hL n g ρ₀ ε hm
    dsimp [k₀]
    linarith
  have hrem_pt : ∀ x : EuclideanSpace ℝ (Fin d), ‖f0 x - f1 x - f2 x‖ ≤ η * ε ^ 2 * ρ₀ ^ 2 := by
    intro x
    let t := ε * ρ₀ * Real.cos (k₀ * WithLp.ofLp x 0)
    have ht_lt : |t| < δ := by
      dsimp [t]
      rw [abs_mul, abs_mul, abs_of_pos hρ₀]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)) hε_lt
    have heq_sub :
        f0 x - f1 x - f2 x =
          g (ρ₀ + t) - g ρ₀ - deriv g ρ₀ * t - (1 / 2) * deriv (deriv g) ρ₀ * t ^ 2 := by
      dsimp [f0, f1, f2, t]
      rw [show sinusoidalIntensity ρ₀ ε k₀ (WithLp.ofLp x 0) = ρ₀ + t by
        dsimp [sinusoidalIntensity, t]; ring]
    rw [Real.norm_eq_abs, heq_sub]
    calc
      |g (ρ₀ + t) - g ρ₀ - deriv g ρ₀ * t - (1 / 2) * deriv (deriv g) ρ₀ * t ^ 2|
          ≤ η * t ^ 2 := hδ t ht_lt
      _ = η * ε ^ 2 * ρ₀ ^ 2 * Real.cos (k₀ * WithLp.ofLp x 0) ^ 2 := by dsimp [t]; ring
      _ ≤ η * ε ^ 2 * ρ₀ ^ 2 * 1 := by gcongr; exact Real.cos_sq_le_one _
      _ = η * ε ^ 2 * ρ₀ ^ 2 := mul_one _
  have hnorm_int : ‖∫ x in boxSet d L, (f0 x - f1 x - f2 x)‖ ≤ (η * ε ^ 2 * ρ₀ ^ 2) * L ^ d :=
    (norm_integral_le_of_norm_le_const (μ := volume.restrict (boxSet d L))
      (Filter.Eventually.of_forall hrem_pt)).trans_eq (by rw [hbox_real])
  have hmain_sub :
      |localFunctionalExcess d L n g ρ₀ ε k₀ -
          (n / 4) * deriv (deriv g) ρ₀ * ε ^ 2 * ρ₀ ^ 2 * L ^ d| ≤
        η * (|n| * ρ₀ ^ 2 * L ^ d) * ε ^ 2 := by
    have hexpr :
        localFunctionalExcess d L n g ρ₀ ε k₀ -
            (n / 4) * deriv (deriv g) ρ₀ * ε ^ 2 * ρ₀ ^ 2 * L ^ d =
          n * ∫ x in boxSet d L, (f0 x - f1 x - f2 x) := by
      have hint_sub :
          (∫ x in boxSet d L, f0 x) - (∫ x in boxSet d L, f1 x) - (∫ x in boxSet d L, f2 x) =
            ∫ x in boxSet d L, (f0 x - f1 x - f2 x) := by
        rw [← integral_sub hf0_int hf1_int, ← integral_sub hf01_int hf2_int]
      rw [hdiff_eq, ← hf2_val]
      change n * (∫ x in boxSet d L, f0 x) - n * (∫ x in boxSet d L, f2 x) = _
      rw [← hint_sub, hf1_zero, sub_zero]
      ring
    rw [hexpr, abs_mul]
    exact (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hnorm_int)
      (abs_nonneg n)).trans_eq (by ring)
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_ne_zero hε0
  rw [Real.dist_eq,
    show localFunctionalExcess d L n g ρ₀ ε k₀ / ε ^ 2 -
        (n / 4) * deriv (deriv g) ρ₀ * ρ₀ ^ 2 * L ^ d =
      (localFunctionalExcess d L n g ρ₀ ε k₀ -
        (n / 4) * deriv (deriv g) ρ₀ * ε ^ 2 * ρ₀ ^ 2 * L ^ d) / ε ^ 2 by field_simp [hε0],
    abs_div, abs_of_pos hε2_pos]
  calc
    |localFunctionalExcess d L n g ρ₀ ε k₀ -
        (n / 4) * deriv (deriv g) ρ₀ * ε ^ 2 * ρ₀ ^ 2 * L ^ d| / ε ^ 2
        ≤ (η * (|n| * ρ₀ ^ 2 * L ^ d) * ε ^ 2) / ε ^ 2 :=
          div_le_div_of_nonneg_right hmain_sub hε2_pos.le
    _ = η * (|n| * ρ₀ ^ 2 * L ^ d) := mul_div_cancel_right₀ _ hε2_pos.ne'
    _ < η * C := by refine mul_lt_mul_of_pos_left ?_ hη; dsimp [C]; linarith
    _ = γ / 2 := by dsimp [η]; field_simp [hC_pos.ne']
    _ < γ := half_lt_self hγ

/-- **Unconditional $C^2$ Taylor–Parseval flatness of the local functional**:
corollary of `tendsto_localFunctionalExcess_div_sq_of_contDiffOn` for globally $C^2$
$g : \mathbb{R} \to \mathbb{R}$. -/
theorem tendsto_localFunctionalExcess_div_sq (d : ℕ) [NeZero d] {L : ℝ} (hL : 0 < L)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (n : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {m : ℤ} (hm : m ≠ 0) :
    Tendsto
      (fun ε : ℝ ↦ localFunctionalExcess d L n g ρ₀ ε (periodicWavevector L m) / ε ^ 2)
      (nhdsWithin 0 {0}ᶜ)
      (nhds ((n / 4) * deriv (deriv g) ρ₀ * ρ₀ ^ 2 * L ^ d)) :=
  tendsto_localFunctionalExcess_div_sq_of_contDiffOn d hL hρ₀ n hg.contDiffOn hm

/-- **Wavenumber independence of the $O(\varepsilon^2)$ local-functional response** on
$(0, \infty)$: for any `ContDiffOn ℝ 2 g (Set.Ioi 0)` and nonzero periodic modes
$m_1, m_2 \in \mathbb{Z} \setminus \{0\}$, the difference of their local-functional excesses
is $o(\varepsilon^2)$ as $\varepsilon \to 0$ (Section 6, Conjecture 1). -/
theorem tendsto_localFunctionalExcess_diff_div_sq_of_contDiffOn (d : ℕ) [NeZero d]
    {L : ℝ} (hL : 0 < L) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (n : ℝ) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ioi 0)) {m₁ m₂ : ℤ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    Tendsto
      (fun ε : ℝ ↦
        (localFunctionalExcess d L n g ρ₀ ε (periodicWavevector L m₁) -
          localFunctionalExcess d L n g ρ₀ ε (periodicWavevector L m₂)) / ε ^ 2)
      (nhdsWithin 0 {0}ᶜ)
      (nhds 0) := by
  have hsub :=
    (tendsto_localFunctionalExcess_div_sq_of_contDiffOn d hL hρ₀ n hg hm₁).sub
      (tendsto_localFunctionalExcess_div_sq_of_contDiffOn d hL hρ₀ n hg hm₂)
  rw [sub_self] at hsub
  refine hsub.congr fun ε ↦ ?_
  ring

/-- **Wavenumber independence of the $O(\varepsilon^2)$ local-functional response**:
corollary of `tendsto_localFunctionalExcess_diff_div_sq_of_contDiffOn` for globally $C^2$
$g : \mathbb{R} \to \mathbb{R}$. -/
theorem tendsto_localFunctionalExcess_diff_div_sq (d : ℕ) [NeZero d] {L : ℝ} (hL : 0 < L)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (n : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {m₁ m₂ : ℤ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    Tendsto
      (fun ε : ℝ ↦
        (localFunctionalExcess d L n g ρ₀ ε (periodicWavevector L m₁) -
          localFunctionalExcess d L n g ρ₀ ε (periodicWavevector L m₂)) / ε ^ 2)
      (nhdsWithin 0 {0}ᶜ)
      (nhds 0) :=
  tendsto_localFunctionalExcess_diff_div_sq_of_contDiffOn d hL hρ₀ n hg.contDiffOn hm₁ hm₂

end LocalFunctionalFlatness

/-! ### 5. Conditional Bare-Kernel Flatness (Conjecture 1) and Sharpness -/

section ConjectureAndSharpness

open scoped Papers.arxiv_2609_09159

/-- **Conjecture 1 (, Flatness of the bare PH kernel)**:
Suppose for $d \ge 2$ the Divol–Polonik / Hiraoka–Shirai–Trinh asymptotic extends to the
$n$-scaled inhomogeneous Poisson point process `scaledInhomBoxIntensity d L n ρ₀ ε k₀` on
$[0, L]^d$ with $n^{1/d}$-rescaled persistence in the local-functional form
$\mathbb{E}[\mathrm{TP}_{H_1}(n^{1/d} X_n)] = n \int_{[0, L]^d} g(\rho(x))\, dx + o(n)$ as
$n \to \infty$ for some $g$ satisfying `ContDiffOn ℝ 2 g (Set.Ioi 0)` and all
$|\varepsilon| < 1$, $k_0 \in \frac{2\pi}{L}\mathbb{Z}_{\neq 0}$. Then:
1. the normalized excess persistence $\delta\mathrm{TP}_n(k_0, \varepsilon) / n$ converges
   to `asymptoticExcessBoxAlphaTP d L ρ₀ ε k₀` as $n \to \infty$;
2. $\lim_{\varepsilon \to 0,\; 0 < |\varepsilon| < 1}
   \frac{\delta\mathrm{TP}_{\infty}(k_0, \varepsilon)}{\varepsilon^2}
   = \frac{1}{4} g''(\rho_0) \rho_0^2 L^d$; and
3. $\delta\mathrm{TP}_{\infty}(k_1, \varepsilon) - \delta\mathrm{TP}_{\infty}(k_2, \varepsilon)
   = o(\varepsilon^2)$ as $\varepsilon \to 0$ ($0 < |\varepsilon| < 1$)
for all nonzero periodic wavenumbers $k_1, k_2 \in \frac{2\pi}{L}\mathbb{Z}_{\neq 0}$
(Section 6, Conjecture 1). -/
theorem conjecture_bare_kernel_flatness (d : ℕ) [NeZero d] (hd : 2 ≤ d) {L : ℝ} (hL : 0 < L)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Ioi 0))
    (h_divol_polonik :
      ∀ m : ℤ, m ≠ 0 → ∀ ε : ℝ, |ε| < 1 →
        Tendsto
          (fun n : ℕ ↦
            (expectedRescaledBoxAlphaTP d (n : ℝ)
                (scaledInhomBoxIntensity d L (n : ℝ) ρ₀ ε (periodicWavevector L m)) -
              (n : ℝ) * localFunctional d L g ρ₀ ε (periodicWavevector L m)) / (n : ℝ))
          atTop (nhds 0)) :
    (∀ m : ℤ, m ≠ 0 → ∀ ε : ℝ, |ε| < 1 →
      Tendsto
        (fun n : ℕ ↦ scaledExcessBoxAlphaTP d L n ρ₀ ε (periodicWavevector L m) / (n : ℝ))
        atTop (nhds (asymptoticExcessBoxAlphaTP d L ρ₀ ε (periodicWavevector L m)))) ∧
    (∀ m : ℤ, m ≠ 0 →
      Tendsto
        (fun ε : ℝ ↦ asymptoticExcessBoxAlphaTP d L ρ₀ ε (periodicWavevector L m) / ε ^ 2)
        (nhdsWithin 0 ({ε : ℝ | |ε| < 1} \ {0}))
        (nhds ((1 / 4) * deriv (deriv g) ρ₀ * ρ₀ ^ 2 * L ^ d))) ∧
    (∀ m₁ m₂ : ℤ, m₁ ≠ 0 → m₂ ≠ 0 →
      Tendsto
        (fun ε : ℝ ↦
          (asymptoticExcessBoxAlphaTP d L ρ₀ ε (periodicWavevector L m₁) -
            asymptoticExcessBoxAlphaTP d L ρ₀ ε (periodicWavevector L m₂)) / ε ^ 2)
        (nhdsWithin 0 ({ε : ℝ | |ε| < 1} \ {0})) (nhds 0)) := by
  have hlim_loc :
      ∀ m : ℤ, m ≠ 0 → ∀ ε : ℝ, |ε| < 1 →
        Tendsto
          (fun n : ℕ ↦ scaledExcessBoxAlphaTP d L n ρ₀ ε (periodicWavevector L m) / (n : ℝ))
          atTop (nhds (localFunctionalExcess d L 1 g ρ₀ ε (periodicWavevector L m))) := by
    intro m hm ε hε
    have hdiff := (h_divol_polonik m hm ε hε).sub (h_divol_polonik m hm 0 (by norm_num))
    have hsum := hdiff.add
      (tendsto_const_nhds (x := localFunctionalExcess d L 1 g ρ₀ ε (periodicWavevector L m)))
    rw [sub_self, zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [scaledExcessBoxAlphaTP_def, localFunctionalExcess_def, one_mul]
    simp only [sub_div]
    rw [mul_div_cancel_left₀ _ hn_real, mul_div_cancel_left₀ _ hn_real]
    ring
  have hasymp :
      ∀ m : ℤ, m ≠ 0 → ∀ ε : ℝ, |ε| < 1 →
        asymptoticExcessBoxAlphaTP d L ρ₀ ε (periodicWavevector L m) =
          localFunctionalExcess d L 1 g ρ₀ ε (periodicWavevector L m) := by
    intro m hm ε hε
    rw [asymptoticExcessBoxAlphaTP_def]
    exact (hlim_loc m hm ε hε).limUnder_eq
  have h1 :
      ∀ m : ℤ, m ≠ 0 → ∀ ε : ℝ, |ε| < 1 →
        Tendsto
          (fun n : ℕ ↦ scaledExcessBoxAlphaTP d L n ρ₀ ε (periodicWavevector L m) / (n : ℝ))
          atTop (nhds (asymptoticExcessBoxAlphaTP d L ρ₀ ε (periodicWavevector L m))) := by
    intro m hm ε hε
    rw [hasymp m hm ε hε]
    exact hlim_loc m hm ε hε
  have h2 :
      ∀ m : ℤ, m ≠ 0 →
        Tendsto
          (fun ε : ℝ ↦ asymptoticExcessBoxAlphaTP d L ρ₀ ε (periodicWavevector L m) / ε ^ 2)
          (nhdsWithin 0 ({ε : ℝ | |ε| < 1} \ {0}))
          (nhds ((1 / 4) * deriv (deriv g) ρ₀ * ρ₀ ^ 2 * L ^ d)) := by
    intro m hm
    have hloc :=
      (@tendsto_localFunctionalExcess_div_sq_of_contDiffOn
        d ⟨by omega⟩ L hL ρ₀ hρ₀ 1 g hg m hm).mono_left
        (nhdsWithin_mono (0 : ℝ) (fun ε (hε : ε ∈ ({ε : ℝ | |ε| < 1} \ {0})) ↦ hε.2))
    refine hloc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hasymp m hm ε hε.1]
  refine ⟨h1, h2, fun m₁ m₂ hm₁ hm₂ ↦ ?_⟩
  have hsub := (h2 m₁ hm₁).sub (h2 m₂ hm₂)
  rw [sub_self] at hsub
  refine hsub.congr fun ε ↦ ?_
  ring

/-- **Non-vacuity witness for the Divol–Polonik power-law local functional**: for $d \ge 2$,
the local density functional $g(\rho) = \rho^{1 - 1/d}$ belongs to $C^2((0, \infty))$
(`ContDiffOn ℝ 2 g (Set.Ioi 0)`), has explicit second derivative
$g''(\rho_0) = (1 - 1/d)(-1/d) \rho_0^{-1 - 1/d}$, and yields strictly negative second-order
flatness coefficient $\frac{1}{4} g''(\rho_0) \rho_0^2 L^d < 0$ for all $L > 0, \rho_0 > 0$. -/
theorem divolPolonik_rpow_functional_nonvacuity (d : ℕ) (hd : 2 ≤ d) {L ρ₀ : ℝ}
    (hL : 0 < L) (hρ₀ : 0 < ρ₀) :
    let g : ℝ → ℝ := fun ρ ↦ ρ ^ (1 - 1 / (d : ℝ))
    ContDiffOn ℝ 2 g (Set.Ioi 0) ∧
      deriv (deriv g) ρ₀ = (1 - 1 / (d : ℝ)) * (-1 / (d : ℝ)) * ρ₀ ^ (-1 - 1 / (d : ℝ)) ∧
      (1 / 4) * deriv (deriv g) ρ₀ * ρ₀ ^ 2 * L ^ d < 0 := by
  intro g
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hg_smooth : ContDiffOn ℝ 2 g (Set.Ioi 0) :=
    fun x hx ↦ (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt
  have hg_deriv : deriv g = fun x : ℝ ↦ (1 - 1 / (d : ℝ)) * x ^ (-1 / (d : ℝ)) := by
    rw [show g = fun ρ : ℝ ↦ ρ ^ (1 - 1 / (d : ℝ)) from rfl, Real.deriv_rpow_const']
    ext x
    rw [show (1 - 1 / (d : ℝ) - 1 : ℝ) = -1 / (d : ℝ) by ring]
  have hg_deriv2 :
      deriv (deriv g) ρ₀ = (1 - 1 / (d : ℝ)) * (-1 / (d : ℝ)) * ρ₀ ^ (-1 - 1 / (d : ℝ)) := by
    rw [hg_deriv]
    have hdiff : DifferentiableAt ℝ (fun x : ℝ ↦ x ^ (-1 / (d : ℝ))) ρ₀ :=
      (Real.hasDerivAt_rpow_const (Or.inl hρ₀.ne')).differentiableAt
    rw [deriv_const_mul _ hdiff, Real.deriv_rpow_const,
      show (-1 / (d : ℝ) - 1 : ℝ) = -1 - 1 / (d : ℝ) by ring, mul_assoc]
  refine ⟨hg_smooth, hg_deriv2, ?_⟩
  rw [hg_deriv2]
  have hcoeff_pos : 0 < 1 - 1 / (d : ℝ) := by
    have : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd_ge
    linarith
  have hrpow_pos : 0 < ρ₀ ^ (-1 - 1 / (d : ℝ)) := Real.rpow_pos_of_pos hρ₀ _
  have hneg_eq :
      (1 / 4) * ((1 - 1 / (d : ℝ)) * (-1 / (d : ℝ)) * ρ₀ ^ (-1 - 1 / (d : ℝ))) * ρ₀ ^ 2 *
          L ^ d =
        -((1 / 4) * (1 - 1 / (d : ℝ)) * (1 / (d : ℝ)) * ρ₀ ^ (-1 - 1 / (d : ℝ)) * ρ₀ ^ 2 *
          L ^ d) := by
    ring
  rw [hneg_eq]
  exact neg_lt_zero.mpr (by positivity)

/-- **Non-vacuity witness for the quadratic local functional**: for $g(u) = u^2$ ($g \in C^2$,
$g''(\rho_0) = 2$), `localFunctionalExcess` evaluates in closed form to
$\frac{n}{2} \varepsilon^2 \rho_0^2 L^d$ for every nonzero mode $m \neq 0$, matching
$\frac{n}{4} g''(\rho_0) \varepsilon^2 \rho_0^2 L^d$ identically without higher-order error. -/
theorem localFunctionalExcess_quadratic (d : ℕ) [NeZero d] {L : ℝ} (hL : 0 < L)
    (n ρ₀ ε : ℝ) {m : ℤ} (hm : m ≠ 0) :
    localFunctionalExcess d L n (fun u : ℝ ↦ u ^ 2) ρ₀ ε (periodicWavevector L m) =
      (n / 2) * ε ^ 2 * ρ₀ ^ 2 * L ^ d := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  let k₀ := periodicWavevector L m
  have hcomp_isCompact : IsCompact (boxSet (d' + 1) L) := isCompact_boxSet (d' + 1) L
  have hint_sq :
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin (d' + 1)) ↦
        sinusoidalIntensity ρ₀ ε k₀ (WithLp.ofLp x 0) ^ 2) (boxSet (d' + 1) L) :=
    (by unfold sinusoidalIntensity; fun_prop :
      Continuous (fun x : EuclideanSpace ℝ (Fin (d' + 1)) ↦
        sinusoidalIntensity ρ₀ ε k₀ (WithLp.ofLp x 0) ^ 2)).continuousOn.integrableOn_compact
      hcomp_isCompact
  have hint_c :
      IntegrableOn (fun _ : EuclideanSpace ℝ (Fin (d' + 1)) ↦ ρ₀ ^ 2) (boxSet (d' + 1) L) :=
    integrableOn_const (hs := (volume_boxSet_lt_top (d' + 1) hL.le).ne)
  have hint1 :
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin (d' + 1)) ↦
        2 * ρ₀ ^ 2 * ε * Real.cos (k₀ * WithLp.ofLp x 0)) (boxSet (d' + 1) L) :=
    (by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin (d' + 1)) ↦
      2 * ρ₀ ^ 2 * ε * Real.cos (k₀ * WithLp.ofLp x 0))).continuousOn.integrableOn_compact
      hcomp_isCompact
  have hint2 :
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin (d' + 1)) ↦
        ε ^ 2 * ρ₀ ^ 2 * Real.cos (k₀ * WithLp.ofLp x 0) ^ 2) (boxSet (d' + 1) L) :=
    (by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin (d' + 1)) ↦
      ε ^ 2 * ρ₀ ^ 2 * Real.cos (k₀ * WithLp.ofLp x 0) ^ 2)).continuousOn.integrableOn_compact
      hcomp_isCompact
  have h1 :
      ∫ x in boxSet (d' + 1) L, 2 * ρ₀ ^ 2 * ε * Real.cos (k₀ * WithLp.ofLp x 0) = 0 := by
    rw [integral_boxSet_coord0 d' hL.le (fun t : ℝ ↦ 2 * ρ₀ ^ 2 * ε * Real.cos (k₀ * t)),
      intervalIntegral.integral_const_mul, intervalIntegral_cos_periodic hL hm, mul_zero,
      zero_mul]
  have h2 :
      ∫ x in boxSet (d' + 1) L, ε ^ 2 * ρ₀ ^ 2 * Real.cos (k₀ * WithLp.ofLp x 0) ^ 2 =
        (1 / 2) * ε ^ 2 * ρ₀ ^ 2 * L ^ (d' + 1) := by
    rw [integral_boxSet_coord0 d' hL.le (fun t : ℝ ↦ ε ^ 2 * ρ₀ ^ 2 * Real.cos (k₀ * t) ^ 2),
      intervalIntegral.integral_const_mul, intervalIntegral_cos_sq_periodic hL hm, pow_succ]
    ring
  rw [localFunctionalExcess_def, localFunctional_def, localFunctional_def]
  simp_rw [sinusoidalIntensity_zero]
  rw [← integral_sub hint_sq hint_c]
  have hdecomp :
      (fun x : EuclideanSpace ℝ (Fin (d' + 1)) ↦
          sinusoidalIntensity ρ₀ ε k₀ (WithLp.ofLp x 0) ^ 2 - ρ₀ ^ 2) =
        fun x : EuclideanSpace ℝ (Fin (d' + 1)) ↦
          2 * ρ₀ ^ 2 * ε * Real.cos (k₀ * WithLp.ofLp x 0) +
            ε ^ 2 * ρ₀ ^ 2 * Real.cos (k₀ * WithLp.ofLp x 0) ^ 2 := by
    ext x; dsimp [sinusoidalIntensity]; ring
  rw [hdecomp, integral_add hint1 hint2, h1, h2, zero_add]
  ring

/-- **Sharpness at $k_0 = 0$ ($m = 0$)**: the nonzero-mode condition
$k_0 \in \frac{2\pi}{L}\mathbb{Z}_{\neq 0}$ in Conjecture 1 is essential. At $m = 0$
($k_0 = 0$), $\int_0^L \cos(0 \cdot t)\, dt = L \neq 0$ and
$\int_0^L \cos^2(0 \cdot t)\, dt = L \neq L/2$, so for $g(u) = u^2$ ($d = 2, L = 1, \rho_0 = 1,
n = 1$) the local-functional excess equals $2\varepsilon + \varepsilon^2$ rather than
$\frac{1}{2}\varepsilon^2$. -/
theorem counterexample_zero_wavenumber_not_flat (L ε : ℝ) :
    (∫ t in (0 : ℝ)..L, Real.cos (periodicWavevector L 0 * t) = L) ∧
    (∫ t in (0 : ℝ)..L, Real.cos (periodicWavevector L 0 * t) ^ 2 = L) ∧
    (localFunctionalExcess 2 1 1 (fun u : ℝ ↦ u ^ 2) 1 ε (periodicWavevector 1 0) =
      2 * ε + ε ^ 2) := by
  have hk0 : ∀ x : ℝ, periodicWavevector x 0 = 0 := fun x ↦ by simp [periodicWavevector_def]
  refine ⟨?_, ?_, ?_⟩
  · simp [hk0, intervalIntegral.integral_const]
  · simp [hk0, intervalIntegral.integral_const]
  · have hbox_real : volume.real (boxSet 2 1) = 1 := by
      rw [measureReal_def, volume_boxSet 2 zero_le_one]; simp
    have hfin_box : IsFiniteMeasure (volume.restrict (boxSet 2 1)) :=
      ⟨by simpa using volume_boxSet_lt_top 2 zero_le_one⟩
    rw [localFunctionalExcess_def, localFunctional_def, localFunctional_def]
    simp_rw [sinusoidalIntensity_zero, sinusoidalIntensity_def, hk0, zero_mul, Real.cos_zero,
      mul_one, one_mul]
    rw [setIntegral_const, setIntegral_const, hbox_real]
    simp only [smul_eq_mul, one_mul]
    ring

end ConjectureAndSharpness

end Papers.arxiv_2609_09159
