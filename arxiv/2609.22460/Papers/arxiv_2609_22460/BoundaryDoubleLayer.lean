module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Crouzeix, Anne Greenbaum, "Update
   to: Spectral sets: Numerical range and beyond", arXiv:2609.22460,
   https://arxiv.org/abs/2609.22460. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CrouzeixPalencia.ConjugateCauchy
public import PaperLib.Analysis.CrouzeixPalencia.OperatorDoubleLayer
public import Papers.arxiv_2609_22460.SpectralSet

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Contour.Cycle.HomologyCauchy

/-!
# Rectifiable Boundary Domains and Double-Layer Potential Transforms

This module formalizes the boundary integral machinery of Section 1 of Michel Crouzeix and Anne
Greenbaum, *Update to: Spectral sets: Numerical range and beyond* (`arXiv:2609.22460`).

## Main declarations

- `Papers.arxiv_2609_22460.Complex.RectifiableBoundaryDomain`: bounded open planar domains
  $\Omega \subset \mathbb{C}$ whose boundary $\partial \Omega$ has a rectifiable positively
  oriented arclength parameterization over finitely many pairwise disjoint compact intervals
  $[a_j, b_j]$.
- `Papers.arxiv_2609_22460.Complex.RectifiableBoundaryDomain.scalarCauchy` and
  `Papers.arxiv_2609_22460.Complex.RectifiableBoundaryDomain.scalarDoubleLayer`: scalar Cauchy
  transform $C(\varphi, z)$ and scalar double-layer potential transform $S(\varphi, z)$ along
  $\partial \Omega$, together with the complex Cauchy-difference kernel formula, local argument
  derivative representation, and interior mass identity $S(1, z) = 2$.
- `Papers.arxiv_2609_22460.Complex.RectifiableBoundaryDomain.operatorCauchy` and
  `Papers.arxiv_2609_22460.Complex.RectifiableBoundaryDomain.operatorDoubleLayer`: operator
  Cauchy transform $C(\varphi, A)$ and operator double-layer potential transform
  $S(\varphi, A) \in B(H)$, the operator Cauchy formula $C(f, A) = f(A)$ via Fubini exchange with
  an interior grid cycle, the Cauchy resolvent $K$-spectral set bound, and the operator mass
  identity $S(1, A) = 2 I$.
- `Papers.arxiv_2609_22460.Complex.SmoothConvexBoundary.toRectifiableBoundaryDomain`: canonical
  embedding of smooth convex domains into `RectifiableBoundaryDomain`.

## Source correspondence

- `CR_GR_n5more.tex`, Section 1 (lines 88–118):
  - Cauchy resolvent $K$-spectral estimate and operator Cauchy formula (lines 88–96):
    `Complex.RectifiableBoundaryDomain`,
    `Complex.RectifiableBoundaryDomain.operatorCauchy_eq_holomorphicCalculusOn`,
    `Complex.RectifiableBoundaryDomain.operatorCauchy_ratEval`,
    `Complex.RectifiableBoundaryDomain.isKSpectralSet_closure_of_resolvent_integral`.
  - Equations `\label{eq3}`, `\label{eq5}` (lines 98–112):
    `Complex.RectifiableBoundaryDomain.scalarDoubleLayer`,
    `Complex.RectifiableBoundaryDomain.operatorDoubleLayer`,
    `Complex.RectifiableBoundaryDomain.coe_doubleLayerKernel_param`,
    `Complex.RectifiableBoundaryDomain.exists_localArg_deriv_eq_pi_mul_doubleLayerKernel`,
    `Complex.RectifiableBoundaryDomain.operatorDoubleLayerKernel_param_eq`.
  - Equation `\label{S1zA}` (lines 113–117):
    `Complex.RectifiableBoundaryDomain.scalarDoubleLayer_one`,
    `Complex.RectifiableBoundaryDomain.integral_doubleLayerKernel_eq_two`,
    `Complex.RectifiableBoundaryDomain.operatorDoubleLayer_one`,
    `Complex.RectifiableBoundaryDomain.integral_operatorDoubleLayerKernel_eq_two`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Real Interval InnerProductSpace
open Complex

namespace Papers.arxiv_2609_22460

section RectifiableBoundaryDomain

/-- Bounded open planar domain $\Omega \subset \mathbb{C}$ whose boundary $\partial \Omega$ has a
rectifiable positively oriented arclength parameterization over finitely many pairwise disjoint
compact intervals $[a_j, b_j]$. -/
structure Complex.RectifiableBoundaryDomain (Ω : Set ℂ) where
  /-- Openness of $\Omega$. -/
  isOpen_domain : IsOpen Ω
  /-- Boundedness of $\Omega$. -/
  isBounded_domain : Bornology.IsBounded Ω
  /-- Number of boundary parameter intervals. -/
  numComponents : ℕ
  /-- Left endpoints $a_j$ of the parameter intervals. -/
  leftEnd : Fin numComponents → ℝ
  /-- Right endpoints $b_j$ of the parameter intervals. -/
  rightEnd : Fin numComponents → ℝ
  /-- Strict positivity of each interval length $a_j < b_j$. -/
  leftEnd_lt_rightEnd : ∀ j : Fin numComponents, leftEnd j < rightEnd j
  /-- Pairwise disjointness of the parameter segments $[a_j, b_j]$. -/
  pairwise_disjoint_Icc :
    Pairwise fun i j : Fin numComponents ↦
      Disjoint (Icc (leftEnd i) (rightEnd i)) (Icc (leftEnd j) (rightEnd j))
  /-- Boundary arclength parameterization $\sigma : \mathbb{R} \to \mathbb{C}$. -/
  param : ℝ → ℂ
  /-- Continuity of $\sigma$ on each interval $[a_j, b_j]$. -/
  continuousOn_param_Icc :
    ∀ j : Fin numComponents, ContinuousOn param (Icc (leftEnd j) (rightEnd j))
  /-- Injectivity of $\sigma$ on the half-open parameter intervals $\bigcup_j [a_j, b_j)$. -/
  injOn_param :
    Set.InjOn param (⋃ j : Fin numComponents, Ico (leftEnd j) (rightEnd j))
  /-- Closedness of each boundary component $\sigma(a_j) = \sigma(b_j)$. -/
  param_endpoints : ∀ j : Fin numComponents, param (leftEnd j) = param (rightEnd j)
  /-- Identification $\partial \Omega = \{\sigma(s) : s \in \partial \omega\}$. -/
  frontier_eq_image :
    frontier Ω = param '' (⋃ j : Fin numComponents, Icc (leftEnd j) (rightEnd j))
  /-- Almost-everywhere differentiability and unit-speed arclength condition $|\sigma'(s)| = 1$. -/
  ae_differentiableAt_and_norm_deriv :
    ∀ᵐ s ∂volume.restrict (⋃ j : Fin numComponents, Icc (leftEnd j) (rightEnd j)),
      DifferentiableAt ℝ param s ∧ ‖deriv param s‖ = 1
  /-- Positively oriented scalar Cauchy integral formula on $\Omega$ for functions holomorphic on
  an open neighborhood of $\overline{\Omega}$. -/
  scalar_cauchy :
    ∀ {U : Set ℂ}, IsOpen U → closure Ω ⊆ U → ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f U →
      ∀ z ∈ Ω,
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (∫ s in (⋃ j : Fin numComponents, Icc (leftEnd j) (rightEnd j)),
            f (param s) * ((param s - z)⁻¹ * deriv param s)) = f z

namespace Complex.RectifiableBoundaryDomain

variable {Ω : Set ℂ} (D : Complex.RectifiableBoundaryDomain Ω)

/-- Parameter domain $\partial \omega = \bigcup_{j} [a_j, b_j] \subset \mathbb{R}$. -/
def paramDomain : Set ℝ :=
  ⋃ j : Fin D.numComponents, Icc (D.leftEnd j) (D.rightEnd j)

/-- Definitional expansion of `RectifiableBoundaryDomain.paramDomain`. -/
theorem paramDomain_def :
    D.paramDomain = ⋃ j : Fin D.numComponents, Icc (D.leftEnd j) (D.rightEnd j) := by rfl

/-- Compactness of the parameter domain $\partial \omega$. -/
theorem isCompact_paramDomain : IsCompact D.paramDomain :=
  isCompact_iUnion fun _ ↦ isCompact_Icc

/-- Closedness of $\partial \omega$. -/
theorem isClosed_paramDomain : IsClosed D.paramDomain :=
  D.isCompact_paramDomain.isClosed

/-- Borel measurability of $\partial \omega$. -/
theorem measurableSet_paramDomain : MeasurableSet D.paramDomain :=
  D.isClosed_paramDomain.measurableSet

/-- Finite Lebesgue measure of $\partial \omega$. -/
instance instIsFiniteMeasureRestrictParamDomain :
    IsFiniteMeasure (volume.restrict D.paramDomain) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact D.isCompact_paramDomain.measure_lt_top⟩

/-- Continuity of $\sigma$ on the entire union $\partial \omega = \bigcup_j [a_j, b_j]$. -/
theorem continuousOn_param : ContinuousOn D.param D.paramDomain := by
  intro s hs
  rw [paramDomain_def, mem_iUnion] at hs
  obtain ⟨j, hsj⟩ := hs
  let C_other : Set ℝ :=
    ⋃ i ∈ ({j}ᶜ : Set (Fin D.numComponents)), Icc (D.leftEnd i) (D.rightEnd i)
  have hclosed_other : IsClosed C_other :=
    Set.Finite.isClosed_biUnion (Set.toFinite _) fun _ _ ↦ isClosed_Icc
  have hs_not : s ∉ C_other := by
    simp only [C_other, mem_iUnion, mem_compl_singleton_iff]
    rintro ⟨i, hij, hsi⟩
    exact Set.disjoint_left.mp (D.pairwise_disjoint_Icc hij) hsi hsj
  refine (D.continuousOn_param_Icc j s hsj).mono_of_mem_nhdsWithin ?_
  filter_upwards [nhdsWithin_le_nhds (hclosed_other.isOpen_compl.mem_nhds hs_not),
    self_mem_nhdsWithin] with t ht_not ht_dom
  rw [paramDomain_def, mem_iUnion] at ht_dom
  obtain ⟨i, hti⟩ := ht_dom
  by_cases hij : i = j
  · exact hij ▸ hti
  · exact False.elim (ht_not (mem_iUnion₂.mpr ⟨i, hij, hti⟩))

/-- Every parameter point $s \in \partial \omega$ maps into $\partial \Omega$. -/
theorem param_mem_frontier {s : ℝ} (hs : s ∈ D.paramDomain) : D.param s ∈ frontier Ω := by
  rw [D.frontier_eq_image]; exact mem_image_of_mem D.param hs

/-- Every parameter point $s \in \partial \omega$ maps into $\overline{\Omega}$. -/
theorem param_mem_closure {s : ℝ} (hs : s ∈ D.paramDomain) : D.param s ∈ closure Ω :=
  frontier_subset_closure (D.param_mem_frontier hs)

/-- No parameter point $s \in \partial \omega$ maps into the open set $\Omega$. -/
theorem param_notMem_domain {s : ℝ} (hs : s ∈ D.paramDomain) : D.param s ∉ Ω := by
  have hfr := D.param_mem_frontier hs
  rw [D.isOpen_domain.frontier_eq] at hfr
  exact hfr.2

/-- Every interior point $z \in \Omega$ is distinct from $\sigma(s)$ for $s \in \partial \omega$. -/
theorem param_ne_of_mem {z : ℂ} (hz : z ∈ Ω) {s : ℝ} (hs : s ∈ D.paramDomain) :
    D.param s ≠ z :=
  fun h ↦ D.param_notMem_domain hs (h ▸ hz)

/-- Almost-everywhere unit-speed property `‖deriv D.param s‖ = 1` on $\partial \omega$. -/
theorem ae_norm_deriv_eq_one :
    ∀ᵐ s ∂volume.restrict D.paramDomain, ‖deriv D.param s‖ = 1 :=
  D.ae_differentiableAt_and_norm_deriv.mono fun _ h ↦ h.2

/-- Integrability of $\sigma'$ on $\partial \omega$. -/
theorem integrableOn_deriv : IntegrableOn (deriv D.param) D.paramDomain volume := by
  refine Integrable.of_bound (stronglyMeasurable_deriv D.param).aestronglyMeasurable 1 ?_
  exact D.ae_norm_deriv_eq_one.mono fun _ h ↦ h.le

/-- Injectivity of $\sigma$ almost everywhere on $\partial \omega$, outside the finite set of right
endpoints $\{b_j\}$. -/
theorem ae_injOn_param :
    ∃ N : Set ℝ, volume N = 0 ∧ Set.InjOn D.param (D.paramDomain \ N) := by
  refine ⟨Set.range D.rightEnd, (Set.finite_range D.rightEnd).measure_zero volume, ?_⟩
  refine D.injOn_param.mono fun s hs ↦ ?_
  obtain ⟨hs_dom, hs_not⟩ := hs
  rw [paramDomain_def, mem_iUnion] at hs_dom
  obtain ⟨j, hsj⟩ := hs_dom
  exact mem_iUnion.mpr ⟨j, hsj.1, lt_of_le_of_ne hsj.2 fun h ↦ hs_not ⟨j, h.symm⟩⟩

/-- Outward unit normal $\nu(s) = \sigma'(s) / i$ along $\partial \omega$. -/
noncomputable def outwardNormal (s : ℝ) : ℂ :=
  deriv D.param s / Complex.I

/-- Definitional expansion of `RectifiableBoundaryDomain.outwardNormal`. -/
theorem outwardNormal_def (s : ℝ) : D.outwardNormal s = deriv D.param s / Complex.I := by rfl

/-- Tangent-normal relation $\sigma'(s) = i \nu(s)$. -/
theorem deriv_param_eq_I_mul_outwardNormal (s : ℝ) :
    deriv D.param s = Complex.I * D.outwardNormal s := by
  rw [outwardNormal_def]; field_simp [Complex.I_ne_zero]

/-- Almost-everywhere unit norm `‖D.outwardNormal s‖ = 1` on $\partial \omega$. -/
theorem ae_norm_outwardNormal_eq_one :
    ∀ᵐ s ∂volume.restrict D.paramDomain, ‖D.outwardNormal s‖ = 1 := by
  refine D.ae_norm_deriv_eq_one.mono fun s hs ↦ ?_
  rw [outwardNormal_def, norm_div, hs, Complex.norm_I, div_one]

/-- Decomposition of an integral over $\partial \omega$ into the finite sum of interval integrals
over $[a_j, b_j]$. -/
theorem integral_paramDomain_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : IntegrableOn g D.paramDomain volume) :
    ∫ s in D.paramDomain, g s =
      ∑ j : Fin D.numComponents, ∫ s in D.leftEnd j..D.rightEnd j, g s := by
  have hsub : ∀ j : Fin D.numComponents,
      IntegrableOn g (Icc (D.leftEnd j) (D.rightEnd j)) volume :=
    fun j ↦ hg.mono_set
      (subset_iUnion (fun i ↦ Icc (D.leftEnd i) (D.rightEnd i)) j)
  rw [paramDomain_def, integral_iUnion_fintype (fun _ ↦ measurableSet_Icc) D.pairwise_disjoint_Icc
    hsub]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (D.leftEnd_lt_rightEnd j).le]

/-- Scalar Cauchy transform $C(\varphi, z) = \frac{1}{2\pi i} \int_{\partial \omega}
\varphi(\sigma(s)) \frac{\sigma'(s)}{\sigma(s) - z}\,ds$. -/
noncomputable def scalarCauchy (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ∫ s in D.paramDomain, φ (D.param s) * ((D.param s - z)⁻¹ * deriv D.param s)

/-- Definitional expansion of `RectifiableBoundaryDomain.scalarCauchy`. -/
theorem scalarCauchy_def (φ : ℂ → ℂ) (z : ℂ) :
    D.scalarCauchy φ z =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ s in D.paramDomain, φ (D.param s) * ((D.param s - z)⁻¹ * deriv D.param s) := by rfl

/-- Scalar double-layer potential transform $S(\varphi, z) = \int_{\partial \omega}
\varphi(\sigma(s)) \mu(\sigma(s), z)\,ds$. -/
noncomputable def scalarDoubleLayer (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ s in D.paramDomain,
    φ (D.param s) * (doubleLayerKernel (D.param s) (D.outwardNormal s) z : ℂ)

/-- Definitional expansion of `RectifiableBoundaryDomain.scalarDoubleLayer`. -/
theorem scalarDoubleLayer_def (φ : ℂ → ℂ) (z : ℂ) :
    D.scalarDoubleLayer φ z =
      ∫ s in D.paramDomain,
        φ (D.param s) * (doubleLayerKernel (D.param s) (D.outwardNormal s) z : ℂ) := by rfl

/-- Complex Cauchy-difference representation of the scalar double-layer kernel (equation (4)):
$\mu(\sigma(s), z) = \frac{1}{2\pi i}\bigl(\frac{\sigma'(s)}{\sigma(s) - z} -
\frac{\overline{\sigma'(s)}}{\overline{\sigma(s)} - \overline{z}}\bigr)$. -/
theorem coe_doubleLayerKernel_param (s : ℝ) (z : ℂ) :
    (doubleLayerKernel (D.param s) (D.outwardNormal s) z : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (deriv D.param s / (D.param s - z) -
          star (deriv D.param s) / (star (D.param s) - star z)) := by
  rw [coe_doubleLayerKernel, outwardNormal_def, star_div₀, Complex.star_def, Complex.conj_I,
    ← Complex.star_def]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi, Complex.I_ne_zero]
  ring_nf

/-- Almost-everywhere local argument derivative representation (equation (4)): for every
$z \notin \partial \Omega$ and a.e. $s \in \partial \omega$, there is a local argument branch
$\theta$ of $\sigma(t) - z$ satisfying $\frac{1}{\pi} \theta'(s) = \mu(\sigma(s), z)$. -/
theorem exists_localArg_deriv_eq_pi_mul_doubleLayerKernel {z : ℂ} (hz : z ∉ frontier Ω) :
    ∀ᵐ s ∂volume.restrict D.paramDomain,
      ∃ θ : ℝ → ℝ,
        (∀ᶠ t in 𝓝 s, Complex.exp ((θ t : ℂ) * Complex.I) = (D.param t - z) / ‖D.param t - z‖) ∧
        HasDerivAt θ (Real.pi * doubleLayerKernel (D.param s) (D.outwardNormal s) z) s := by
  filter_upwards [D.ae_differentiableAt_and_norm_deriv, ae_restrict_mem D.measurableSet_paramDomain]
    with s ⟨hdiff, _⟩ hs
  have hne : D.param s ≠ z := fun heq ↦ hz (heq ▸ D.param_mem_frontier hs)
  exact exists_localArg_hasDerivAt_doubleLayerKernel hdiff hne

/-- Scalar Cauchy formula $C(f, z) = f(z)$ on $\Omega$ for functions holomorphic on a neighborhood
of $\overline{\Omega}$. -/
theorem scalarCauchy_eq_self {U : Set ℂ} (hU : IsOpen U) (hU_sub : closure Ω ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ Ω) :
    D.scalarCauchy f z = f z :=
  D.scalar_cauchy hU hU_sub hf z hz

/-- Decomposition $S(\varphi, z) = C(\varphi, z) + \overline{C(\overline{\varphi}, z)}$ for
$\varphi \in C(\partial \Omega)$ and $z \notin \partial \Omega$. -/
theorem scalarDoubleLayer_eq_scalarCauchy_add_conj {φ : ℂ → ℂ} (hφ : ContinuousOn φ (frontier Ω))
    {z : ℂ} (hz : z ∉ frontier Ω) :
    D.scalarDoubleLayer φ z =
      D.scalarCauchy φ z + star (D.scalarCauchy (star ∘ φ) z) := by
  have hne : ∀ s ∈ D.paramDomain, D.param s - z ≠ 0 :=
    fun s hs ↦ sub_ne_zero.mpr fun heq ↦ hz (heq ▸ D.param_mem_frontier hs)
  have hcont1 : ContinuousOn (fun s ↦ φ (D.param s) * (D.param s - z)⁻¹) D.paramDomain :=
    (hφ.comp D.continuousOn_param fun _ hs ↦ D.param_mem_frontier hs).mul
      ((D.continuousOn_param.sub continuousOn_const).inv₀ hne)
  have hcont2 : ContinuousOn (fun s ↦ star (φ (D.param s)) * (D.param s - z)⁻¹) D.paramDomain :=
    ((continuous_star.comp_continuousOn
      (hφ.comp D.continuousOn_param fun _ hs ↦ D.param_mem_frontier hs))).mul
      ((D.continuousOn_param.sub continuousOn_const).inv₀ hne)
  have hint1 : IntegrableOn
      (fun s ↦ φ (D.param s) * ((D.param s - z)⁻¹ * deriv D.param s)) D.paramDomain volume :=
    (D.integrableOn_deriv.smul_continuousOn hcont1 D.isCompact_paramDomain).congr_fun
      (fun _ _ ↦ by dsimp only [smul_eq_mul]; ring) D.measurableSet_paramDomain
  have hint2 : IntegrableOn
      (fun s ↦ star (φ (D.param s)) * ((D.param s - z)⁻¹ * deriv D.param s))
      D.paramDomain volume :=
    (D.integrableOn_deriv.smul_continuousOn hcont2 D.isCompact_paramDomain).congr_fun
      (fun _ _ ↦ by dsimp only [smul_eq_mul]; ring) D.measurableSet_paramDomain
  have hconj_int :
      star (∫ s in D.paramDomain,
        star (φ (D.param s)) * ((D.param s - z)⁻¹ * deriv D.param s)) =
      ∫ s in D.paramDomain,
        star (star (φ (D.param s)) * ((D.param s - z)⁻¹ * deriv D.param s)) :=
    (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint2).symm
  have hint2_star : IntegrableOn
      (fun s ↦ star (star (φ (D.param s)) * ((D.param s - z)⁻¹ * deriv D.param s)))
      D.paramDomain volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hint2
  rw [scalarCauchy_def, scalarCauchy_def]
  dsimp only [Function.comp_apply]
  rw [star_mul', hconj_int, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_add (hint1.const_mul _) (hint2_star.const_mul _),
    scalarDoubleLayer_def]
  refine setIntegral_congr_fun D.measurableSet_paramDomain fun s _ ↦ ?_
  rw [D.coe_doubleLayerKernel_param s z]
  simp only [star_mul', star_star, star_inv₀, star_sub]
  simp only [Complex.star_def, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi, Complex.I_ne_zero]
  ring

/-- Integrability of the scalar double-layer kernel $s \mapsto \mu(\sigma(s), z)$ on
$\partial \omega$ for every $z \notin \partial \Omega$. -/
theorem integrableOn_doubleLayerKernel {z : ℂ} (hz : z ∉ frontier Ω) :
    IntegrableOn
      (fun s ↦ doubleLayerKernel (D.param s) (D.outwardNormal s) z)
      D.paramDomain volume := by
  have hne : ∀ s ∈ D.paramDomain, D.param s - z ≠ 0 :=
    fun s hs ↦ sub_ne_zero.mpr fun heq ↦ hz (heq ▸ D.param_mem_frontier hs)
  have hc : ContinuousOn (fun s ↦ (D.param s - z)⁻¹) D.paramDomain :=
    (D.continuousOn_param.sub continuousOn_const).inv₀ hne
  have hint1 : IntegrableOn
      (fun s ↦ deriv D.param s / (D.param s - z)) D.paramDomain volume :=
    (D.integrableOn_deriv.smul_continuousOn hc D.isCompact_paramDomain).congr_fun
      (fun _ _ ↦ by dsimp only [smul_eq_mul]; ring) D.measurableSet_paramDomain
  have hint2 : IntegrableOn
      (fun s ↦ star (deriv D.param s) / (star (D.param s) - star z)) D.paramDomain volume := by
    have hst : IntegrableOn (fun s ↦ star (deriv D.param s / (D.param s - z)))
        D.paramDomain volume :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hint1
    exact hst.congr_fun (fun _ _ ↦ by simp) D.measurableSet_paramDomain
  have hcomb : IntegrableOn
      (fun s ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (deriv D.param s / (D.param s - z) -
          star (deriv D.param s) / (star (D.param s) - star z)))
      D.paramDomain volume :=
    (hint1.sub hint2).const_mul _
  have hint_coe : IntegrableOn
      (fun s ↦ (doubleLayerKernel (D.param s) (D.outwardNormal s) z : ℂ))
      D.paramDomain volume :=
    hcomb.congr_fun (fun s _ ↦ (D.coe_doubleLayerKernel_param s z).symm) D.measurableSet_paramDomain
  have hre : IntegrableOn
      (fun s ↦ ((doubleLayerKernel (D.param s) (D.outwardNormal s) z : ℂ)).re)
      D.paramDomain volume :=
    Complex.reCLM.integrable_comp hint_coe
  exact hre.congr_fun (fun _ _ ↦ Complex.ofReal_re _) D.measurableSet_paramDomain

/-- Interior scalar double-layer mass identity $S(1, z) = 2$ for $z \in \Omega$ (equation (6)). -/
theorem scalarDoubleLayer_one {z : ℂ} (hz : z ∈ Ω) :
    D.scalarDoubleLayer (fun _ ↦ 1) z = 2 := by
  have hz_fr : z ∉ frontier Ω := fun hfr ↦ by
    rw [D.isOpen_domain.frontier_eq] at hfr; exact hfr.2 hz
  rw [D.scalarDoubleLayer_eq_scalarCauchy_add_conj continuousOn_const hz_fr]
  have hstar1 : (star ∘ fun _ : ℂ ↦ (1 : ℂ)) = fun _ ↦ (1 : ℂ) := by ext; simp
  rw [hstar1, D.scalarCauchy_eq_self isOpen_univ (subset_univ _) (differentiableOn_const 1) hz,
    star_one]
  norm_num

/-- Real interior double-layer mass identity $\int_{\partial \omega} \mu(\sigma(s), z)\,ds = 2$ for
$z \in \Omega$ (equation (6)). -/
theorem integral_doubleLayerKernel_eq_two {z : ℂ} (hz : z ∈ Ω) :
    ∫ s in D.paramDomain, doubleLayerKernel (D.param s) (D.outwardNormal s) z = 2 := by
  have hz_fr : z ∉ frontier Ω := fun hfr ↦ by
    rw [D.isOpen_domain.frontier_eq] at hfr; exact hfr.2 hz
  have hint_coe : IntegrableOn
      (fun s ↦ (doubleLayerKernel (D.param s) (D.outwardNormal s) z : ℂ))
      D.paramDomain volume :=
    Complex.ofRealCLM.integrable_comp (D.integrableOn_doubleLayerKernel hz_fr)
  have hre := Complex.reCLM.integral_comp_comm hint_coe
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  have h1 := congrArg Complex.re (D.scalarDoubleLayer_one hz)
  simp only [scalarDoubleLayer_def, one_mul] at h1
  norm_num at h1
  linarith

end Complex.RectifiableBoundaryDomain

namespace Complex.RectifiableBoundaryDomain

section OperatorBoundaryResolvent

variable {Ω : Set ℂ} (D : Complex.RectifiableBoundaryDomain Ω)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Every boundary point $\sigma(s)$ ($s \in \partial \omega$) belongs to the resolvent set of $A$
whenever $\mathrm{Sp}(A) \subseteq \Omega$. -/
theorem param_mem_resolventSet {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω) {s : ℝ}
    (hs : s ∈ D.paramDomain) : D.param s ∈ resolventSet ℂ A :=
  spectrum.notMem_iff.mp fun hsp ↦ D.param_notMem_domain hs (hA hsp)

/-- Operator Cauchy transform $C(\varphi, A) = \frac{1}{2\pi i} \int_{\partial \omega}
\varphi(\sigma(s)) \sigma'(s) (\sigma(s) I - A)^{-1}\,ds \in B(H)$. -/
noncomputable def operatorCauchy (φ : ℂ → ℂ) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    ∫ s in D.paramDomain, (φ (D.param s) * deriv D.param s) • resolvent A (D.param s)

/-- Definitional expansion of `RectifiableBoundaryDomain.operatorCauchy`. -/
theorem operatorCauchy_def (φ : ℂ → ℂ) (A : H →L[ℂ] H) :
    D.operatorCauchy φ A =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∫ s in D.paramDomain, (φ (D.param s) * deriv D.param s) • resolvent A (D.param s) := by rfl

end OperatorBoundaryResolvent

section OperatorBoundaryTransforms

variable {Ω : Set ℂ} (D : Complex.RectifiableBoundaryDomain Ω)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Continuity of $s \mapsto (\sigma(s) I - A)^{-1}$ on $\partial \omega$ when
$\mathrm{Sp}(A) \subseteq \Omega$. -/
theorem continuousOn_resolvent_param {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω) :
    ContinuousOn (fun s ↦ resolvent A (D.param s)) D.paramDomain :=
  (spectrum.differentiableOn_resolvent A).continuousOn.comp D.continuousOn_param
    fun _ hs ↦ D.param_mem_resolventSet hA hs

/-- Operator double-layer potential transform $S(\varphi, A) = \int_{\partial \omega}
\varphi(\sigma(s)) \mu(\sigma(s), A)\,ds \in B(H)$ (equation (3)). -/
noncomputable def operatorDoubleLayer (φ : ℂ → ℂ) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  ∫ s in D.paramDomain,
    φ (D.param s) • A.operatorDoubleLayerKernel (D.param s) (D.outwardNormal s)

/-- Definitional expansion of `RectifiableBoundaryDomain.operatorDoubleLayer`. -/
theorem operatorDoubleLayer_def (φ : ℂ → ℂ) (A : H →L[ℂ] H) :
    D.operatorDoubleLayer φ A =
      ∫ s in D.paramDomain,
        φ (D.param s) • A.operatorDoubleLayerKernel (D.param s) (D.outwardNormal s) := by rfl

/-- Resolvent-difference formula for $M(s) = \mu(\sigma(s), A)$ (equation (5)):
$\mu(\sigma(s), A) = \frac{1}{2\pi i}\bigl(\sigma'(s)(\sigma(s) I - A)^{-1} -
\overline{\sigma'(s)}(\overline{\sigma(s)} I - A^*)^{-1}\bigr)$. -/
theorem operatorDoubleLayerKernel_param_eq {A : H →L[ℂ] H} {s : ℝ}
    (hs : D.param s ∈ resolventSet ℂ A) :
    A.operatorDoubleLayerKernel (D.param s) (D.outwardNormal s) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        (deriv D.param s • resolvent A (D.param s) -
          star (deriv D.param s) • resolvent A.adjoint (star (D.param s))) := by
  rw [A.operatorDoubleLayerKernel_eq_resolvent_adjoint _ hs, D.outwardNormal_def,
    RCLike.real_smul_eq_coe_smul (K := ℂ), smul_add, smul_smul, smul_smul, smul_sub, smul_smul,
    smul_smul, sub_eq_add_neg, ← neg_smul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (deriv D.param s / Complex.I) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * deriv D.param s := by
    push_cast; field_simp [hpi, Complex.I_ne_zero]
  have h2 : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * star (deriv D.param s / Complex.I) =
      -((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * star (deriv D.param s)) := by
    rw [star_div₀, Complex.star_def, Complex.conj_I, ← Complex.star_def]
    push_cast; field_simp [hpi, Complex.I_ne_zero]
  change ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * _) • _ + ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * _) • _ = _
  rw [h1, h2]

/-- Integrability of $s \mapsto \mu(\sigma(s), A)$ on $\partial \omega$ when
$\mathrm{Sp}(A) \subseteq \Omega$. -/
theorem integrableOn_operatorDoubleLayerKernel {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω) :
    IntegrableOn
      (fun s ↦ A.operatorDoubleLayerKernel (D.param s) (D.outwardNormal s))
      D.paramDomain volume := by
  have hres := D.continuousOn_resolvent_param hA
  have hadj : ContinuousOn (fun s ↦ (resolvent A (D.param s)).adjoint) D.paramDomain :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn hres
  have hn_int : IntegrableOn D.outwardNormal D.paramDomain volume :=
    D.integrableOn_deriv.div_const Complex.I
  have hint1 : IntegrableOn
      (fun s ↦ D.outwardNormal s • resolvent A (D.param s)) D.paramDomain volume :=
    hn_int.smul_continuousOn hres D.isCompact_paramDomain
  have hint2 : IntegrableOn
      (fun s ↦ star (D.outwardNormal s) • (resolvent A (D.param s)).adjoint)
      D.paramDomain volume := by
    have hstar_int : IntegrableOn (fun s ↦ star (D.outwardNormal s)) D.paramDomain volume :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hn_int
    exact hstar_int.smul_continuousOn hadj D.isCompact_paramDomain
  simp_rw [A.operatorDoubleLayerKernel_def]
  exact (hint1.add hint2).smul ((2 * Real.pi)⁻¹ : ℝ)

/-- Symmetrized Cauchy decomposition $S(\varphi, A) = C(\varphi, A) + C(\overline{\varphi}, A)^*$
for $\mathrm{Sp}(A) \subseteq \Omega$ and $\varphi \in C(\partial \Omega)$. -/
theorem operatorDoubleLayer_eq_operatorCauchy_add_adjoint {φ : ℂ → ℂ} {A : H →L[ℂ] H}
    (hA : spectrum ℂ A ⊆ Ω) (hφ : ContinuousOn φ (frontier Ω)) :
    D.operatorDoubleLayer φ A =
      D.operatorCauchy φ A + (D.operatorCauchy (star ∘ φ) A).adjoint := by
  have hφ_cont : ContinuousOn (fun s ↦ φ (D.param s)) D.paramDomain :=
    hφ.comp D.continuousOn_param fun _ hs ↦ D.param_mem_frontier hs
  have hres := D.continuousOn_resolvent_param hA
  have hadj : ContinuousOn (fun s ↦ (resolvent A (D.param s)).adjoint) D.paramDomain :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn hres
  have hint_φ : IntegrableOn
      (fun s ↦ (φ (D.param s) * deriv D.param s) • resolvent A (D.param s))
      D.paramDomain volume :=
    (D.integrableOn_deriv.smul_continuousOn (ContinuousOn.smul hφ_cont hres)
      D.isCompact_paramDomain).congr_fun
      (fun s _ ↦ by
        change deriv D.param s • (φ (D.param s) • resolvent A (D.param s)) = _
        rw [smul_smul, mul_comm]) D.measurableSet_paramDomain
  have hint_cφ : IntegrableOn
      (fun s ↦ (star (φ (D.param s)) * deriv D.param s) • resolvent A (D.param s))
      D.paramDomain volume :=
    (D.integrableOn_deriv.smul_continuousOn
      (ContinuousOn.smul (continuous_star.comp_continuousOn hφ_cont) hres)
      D.isCompact_paramDomain).congr_fun
      (fun s _ ↦ by
        change deriv D.param s • (star (φ (D.param s)) • resolvent A (D.param s)) = _
        rw [smul_smul, mul_comm]) D.measurableSet_paramDomain
  have hint_dl : IntegrableOn
      (fun s ↦ φ (D.param s) • A.operatorDoubleLayerKernel (D.param s) (D.outwardNormal s))
      D.paramDomain volume := by
    have hn_int : IntegrableOn D.outwardNormal D.paramDomain volume :=
      D.integrableOn_deriv.div_const Complex.I
    have hs_int : IntegrableOn (fun s ↦ star (D.outwardNormal s)) D.paramDomain volume :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hn_int
    have hi1 := hn_int.smul_continuousOn (ContinuousOn.smul hφ_cont hres) D.isCompact_paramDomain
    have hi2 := hs_int.smul_continuousOn (ContinuousOn.smul hφ_cont hadj) D.isCompact_paramDomain
    have hcomb : IntegrableOn
        (fun s ↦ ((2 * Real.pi)⁻¹ : ℝ) •
          (D.outwardNormal s • (φ (D.param s) • resolvent A (D.param s)) +
            star (D.outwardNormal s) • (φ (D.param s) • (resolvent A (D.param s)).adjoint)))
        D.paramDomain volume :=
      (hi1.add hi2).smul ((2 * Real.pi)⁻¹ : ℝ)
    refine hcomb.congr_fun (fun s _ ↦ ?_) D.measurableSet_paramDomain
    dsimp only
    rw [A.operatorDoubleLayerKernel_def, smul_comm (φ (D.param s)) ((2 * Real.pi)⁻¹ : ℝ),
      smul_add, smul_add, smul_comm (φ (D.param s)), smul_comm (φ (D.param s))]
    exact (smul_add _ _ _).symm
  ext y
  apply ext_inner_left ℂ
  intro x
  let L : H → H → (H →L[ℂ] H) →L[ℝ] ℂ := fun u v ↦
    ((innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ H v)).restrictScalars ℝ
  have hL_apply : ∀ (u v : H) (T : H →L[ℂ] H), L u v T = ⟪u, T v⟫_ℂ := fun _ _ _ ↦ rfl
  rw [add_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (D.operatorCauchy (star ∘ φ) A x) y]
  have hc1 := (L x y).integral_comp_comm hint_φ
  have hc2 := (L y x).integral_comp_comm hint_cφ
  have hc3 := (L x y).integral_comp_comm hint_dl
  simp only [hL_apply] at hc1 hc2 hc3
  rw [operatorCauchy_def, operatorCauchy_def, operatorDoubleLayer_def, smul_apply, smul_apply,
    inner_smul_right, inner_smul_right]
  dsimp only [Function.comp_apply]
  rw [← hc1, ← hc2, ← hc3, map_mul]
  have hint_sc1 : IntegrableOn
      (fun s ↦ ⟪x, ((φ (D.param s) * deriv D.param s) • resolvent A (D.param s)) y⟫_ℂ)
      D.paramDomain volume :=
    (L x y).integrable_comp hint_φ
  have hint_sc2 : IntegrableOn
      (fun s ↦ ⟪y, ((star (φ (D.param s)) * deriv D.param s) •
        resolvent A (D.param s)) x⟫_ℂ) D.paramDomain volume :=
    (L y x).integrable_comp hint_cφ
  have hint_sc2_conj : IntegrableOn
      (fun s ↦ (starRingEnd ℂ) ⟪y, ((star (φ (D.param s)) * deriv D.param s) •
        resolvent A (D.param s)) x⟫_ℂ) D.paramDomain volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hint_sc2
  have hconj_comm :
      (starRingEnd ℂ) (∫ s in D.paramDomain,
        ⟪y, ((star (φ (D.param s)) * deriv D.param s) • resolvent A (D.param s)) x⟫_ℂ) =
      ∫ s in D.paramDomain,
        (starRingEnd ℂ) ⟪y, ((star (φ (D.param s)) * deriv D.param s) •
          resolvent A (D.param s)) x⟫_ℂ :=
    (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint_sc2).symm
  rw [hconj_comm, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_add (hint_sc1.const_mul _) (hint_sc2_conj.const_mul _)]
  refine setIntegral_congr_fun D.measurableSet_paramDomain fun s _ ↦ ?_
  rw [D.deriv_param_eq_I_mul_outwardNormal s, smul_apply, smul_apply, smul_apply,
    ContinuousLinearMap.operatorDoubleLayerKernel_def, RCLike.real_smul_eq_coe_smul (K := ℂ),
    smul_apply, add_apply, smul_apply, smul_apply, inner_smul_right, inner_smul_right,
    inner_smul_right, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (resolvent A (D.param s) x) y]
  change _ * ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * _) = _
  push_cast
  simp only [map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.star_def, star_star]
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi0, Complex.I_ne_zero]

/-- Contour integral identity $\frac{1}{2\pi i} \int_\Gamma (\sigma - z)^{-1} (z I - A)^{-1}\,dz =
(\sigma I - A)^{-1}$ for an interior cycle $\Gamma$ in $\Omega \setminus \mathrm{Sp}(A)$ and
$\sigma \notin \Omega$. -/
private theorem cycle_integral_inv_sub_smul_resolvent {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω)
    {Γ : TauCeti.Contour.Cycle} (hΓ_in : Γ.IsIn (Ω \ spectrum ℂ A))
    (hΓ_nh : Γ.IsNullHomologous Ω)
    (hΓ_wind : ∀ z ∈ spectrum ℂ A, TauCeti.Contour.Cycle.windingNumber z Γ = 1)
    {σ : ℂ} (hσ : σ ∉ Ω) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      TauCeti.Contour.Cycle.integral (fun z ↦ (σ - z)⁻¹ • resolvent A z) Γ =
      resolvent A σ := by
  let V : TopologicalSpace.Opens ℂ := ⟨{z : ℂ | z ≠ σ}, isOpen_ne⟩
  have hΩV : Ω ⊆ V := fun z hz heq ↦ hσ (heq ▸ hz)
  have haV : spectrum ℂ A ⊆ V := hA.trans hΩV
  let Φ := TauCeti.holomorphicCalculusOn A V haV
  let qf := TauCeti.HolomorphicFunctions.of V (fun z ↦ (σ - z)⁻¹)
    ((differentiableOn_const σ).sub differentiableOn_id |>.inv
      fun z hz ↦ sub_ne_zero.mpr hz.symm)
  let linf := TauCeti.HolomorphicFunctions.of V (fun z ↦ (Polynomial.C σ - Polynomial.X).eval z)
    (Polynomial.C σ - Polynomial.X).differentiable.differentiableOn
  have hmul1 : linf * qf = 1 := by
    apply Subtype.ext; ext ⟨z, hz⟩
    dsimp only [linf, qf]
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one, ContinuousMap.mul_apply,
      ContinuousMap.one_apply, TauCeti.HolomorphicFunctions.of_apply, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X]
    exact mul_inv_cancel₀ (sub_ne_zero.mpr hz.symm)
  have hmul2 : qf * linf = 1 := by rw [mul_comm, hmul1]
  have hΦlin : Φ linf = algebraMap ℂ (H →L[ℂ] H) σ - A := by
    rw [TauCeti.holomorphicCalculusOn_polynomial, map_sub, Polynomial.aeval_C, Polynomial.aeval_X]
  have hu : IsUnit (algebraMap ℂ (H →L[ℂ] H) σ - A) :=
    ⟨⟨algebraMap ℂ (H →L[ℂ] H) σ - A, Φ qf,
      by rw [← hΦlin, ← map_mul, hmul1, map_one],
      by rw [← hΦlin, ← map_mul, hmul2, map_one]⟩, rfl⟩
  have hΦq : Φ qf = resolvent A σ := by
    have h := congrArg (· * Ring.inverse (algebraMap ℂ (H →L[ℂ] H) σ - A))
      (show Φ qf * (algebraMap ℂ (H →L[ℂ] H) σ - A) = 1 by
        rw [← hΦlin, ← map_mul, hmul2, map_one])
    simpa [mul_assoc, Ring.mul_inverse_cancel _ hu, resolvent] using h
  rw [← hΦq]
  have hΓ_V : Γ.IsIn ((V : Set ℂ) \ spectrum ℂ A) :=
    TauCeti.Contour.Cycle.isIn_iff.mpr fun z hz ↦
      ⟨hΩV (TauCeti.Contour.Cycle.isIn_iff.mp hΓ_in hz).1,
        (TauCeti.Contour.Cycle.isIn_iff.mp hΓ_in hz).2⟩
  rw [TauCeti.holomorphicCalculusOn_eq_integral A V haV qf Γ hΓ_V (hΓ_nh.mono hΩV) hΓ_wind]
  congr 1
  refine TauCeti.Contour.Cycle.integral_congr fun z hz ↦ ?_
  have hzV : z ∈ (V : Set ℂ) := (TauCeti.Contour.Cycle.isIn_iff.mp hΓ_V hz).1
  rw [TauCeti.HolomorphicFunctions.extend_apply qf ⟨z, hzV⟩]
  dsimp only [qf]
  rw [TauCeti.HolomorphicFunctions.of_apply]

/-- **Operator Cauchy Formula on Rectifiable Boundary Domains** (Section 1, line 95): for
$\mathrm{Sp}(A) \subseteq \Omega$ and $f$ holomorphic on an open neighborhood $U \supseteq
\overline{\Omega}$, $C(f, A) = f(A)$. -/
theorem operatorCauchy_eq_holomorphicCalculusOn {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω)
    {U : Set ℂ} (hU : IsOpen U) (hU_sub : closure Ω ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    D.operatorCauchy f A =
      TauCeti.holomorphicCalculusOn A ⟨U, hU⟩
        (hA.trans (subset_closure.trans hU_sub))
        (TauCeti.HolomorphicFunctions.of ⟨U, hU⟩ f hf) := by
  obtain ⟨Γ, hΓ_in, hΓ_nh, hΓ_wind⟩ :=
    (spectrum.isCompact A).exists_cycle_windingNumber_eq_one D.isOpen_domain hA
  have hΩU : (⟨Ω, D.isOpen_domain⟩ : TopologicalSpace.Opens ℂ) ≤ ⟨U, hU⟩ :=
    subset_closure.trans hU_sub
  have hres_calc :
      TauCeti.holomorphicCalculusOn A ⟨U, hU⟩ (hA.trans hΩU)
        (TauCeti.HolomorphicFunctions.of ⟨U, hU⟩ f hf) =
      TauCeti.holomorphicCalculusOn A ⟨Ω, D.isOpen_domain⟩ hA
        (TauCeti.HolomorphicFunctions.of ⟨Ω, D.isOpen_domain⟩ f (hf.mono hΩU)) := by
    rw [← TauCeti.HolomorphicFunctions.restrict_of hΩU f hf,
      TauCeti.holomorphicCalculusOn_restrict A hA hΩU]
  rw [hres_calc,
    TauCeti.holomorphicCalculusOn_eq_integral A ⟨Ω, D.isOpen_domain⟩ hA _ Γ hΓ_in hΓ_nh hΓ_wind]
  have htrace_Ω : ∀ z ∈ TauCeti.Contour.Cycle.trace Γ, z ∈ Ω :=
    fun z hz ↦ (TauCeti.Contour.Cycle.isIn_iff.mp hΓ_in hz).1
  have htrace_res : TauCeti.Contour.Cycle.IsIn Γ (resolventSet ℂ A) :=
    TauCeti.Contour.Cycle.isIn_iff.mpr fun z hz ↦
      spectrum.notMem_iff.mp (TauCeti.Contour.Cycle.isIn_iff.mp hΓ_in hz).2
  have hcongr_f : TauCeti.Contour.Cycle.integral
      (fun z ↦ TauCeti.HolomorphicFunctions.extend
        (TauCeti.HolomorphicFunctions.of ⟨Ω, D.isOpen_domain⟩ f (hf.mono hΩU)) z •
        resolvent A z) Γ =
      TauCeti.Contour.Cycle.integral
        (fun z ↦ D.scalarCauchy f z • resolvent A z) Γ := by
    refine TauCeti.Contour.Cycle.integral_congr fun z hz ↦ ?_
    have hzΩ := htrace_Ω z hz
    rw [TauCeti.HolomorphicFunctions.extend_apply _ ⟨z, hzΩ⟩,
      TauCeti.HolomorphicFunctions.of_apply, D.scalarCauchy_eq_self hU hU_sub hf hzΩ]
  rw [hcongr_f]
  -- Product integrability for Fubini along each support curve η of Γ
  let G : TauCeti.Contour.PiecewiseC1ClosedCurve → ℝ × ℝ → H →L[ℂ] H := fun η p ↦
    (f (D.param p.1) * (D.param p.1 - η p.2)⁻¹) • resolvent A (η p.2)
  have hG_prod_int : ∀ η ∈ FreeAbelianGroup.support Γ,
      Integrable (uncurry fun s t ↦ (deriv D.param s * deriv η t) • G η (s, t))
        ((volume.restrict D.paramDomain).prod (volume.restrict (Ι η.a η.b))) := by
    intro η hη
    have hη_in_trace : ∀ t ∈ uIcc η.a η.b, η t ∈ TauCeti.Contour.Cycle.trace Γ :=
      fun t ht ↦ TauCeti.Contour.Cycle.mem_trace_iff.mpr ⟨η, hη, t, ht, rfl⟩
    have hG_cont : ContinuousOn (G η) (D.paramDomain ×ˢ uIcc η.a η.b) := by
      have hf_p : ContinuousOn (fun p : ℝ × ℝ ↦ f (D.param p.1))
          (D.paramDomain ×ˢ uIcc η.a η.b) :=
        (hf.continuousOn.mono hU_sub).comp
          (D.continuousOn_param.comp continuousOn_fst fun _ hp ↦ (mem_prod.mp hp).1)
          fun _ hp ↦ D.param_mem_closure (mem_prod.mp hp).1
      have hinv_p : ContinuousOn (fun p : ℝ × ℝ ↦ (D.param p.1 - η p.2)⁻¹)
          (D.paramDomain ×ˢ uIcc η.a η.b) :=
        ((D.continuousOn_param.comp continuousOn_fst fun _ hp ↦ (mem_prod.mp hp).1).sub
          (η.continuousOn.comp continuousOn_snd fun _ hp ↦ (mem_prod.mp hp).2)).inv₀
          fun p hp ↦ sub_ne_zero.mpr
            (D.param_ne_of_mem (htrace_Ω _ (hη_in_trace p.2 (mem_prod.mp hp).2))
              (mem_prod.mp hp).1)
      have hres_p : ContinuousOn (fun p : ℝ × ℝ ↦ resolvent A (η p.2))
          (D.paramDomain ×ˢ uIcc η.a η.b) :=
        (TauCeti.Contour.Cycle.continuousOn_resolvent htrace_res).comp
          (η.continuousOn.comp continuousOn_snd fun _ hp ↦ (mem_prod.mp hp).2)
          fun p hp ↦ hη_in_trace p.2 (mem_prod.mp hp).2
      exact (hf_p.mul hinv_p).smul hres_p
    have hprod_int_on : IntegrableOn
        (fun p : ℝ × ℝ ↦ (deriv D.param p.1 * deriv η p.2) • G η p)
        (D.paramDomain ×ˢ Ι η.a η.b) volume := by
      have hderiv : IntegrableOn (fun p : ℝ × ℝ ↦ deriv D.param p.1 * deriv η p.2)
          (D.paramDomain ×ˢ Ι η.a η.b) volume := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact D.integrableOn_deriv.mul_prod η.intervalIntegrable_deriv.def'
      exact hderiv.smul_continuousOn_of_subset hG_cont
        (D.measurableSet_paramDomain.prod measurableSet_uIoc)
        (D.isCompact_paramDomain.prod isCompact_uIcc)
        (prod_mono Subset.rfl uIoc_subset_uIcc)
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod_int_on
  have ht_int_of : ∀ η ∈ FreeAbelianGroup.support Γ, ∀ s ∈ D.paramDomain,
      IntegrableOn (fun t ↦ deriv η t • ((D.param s - η t)⁻¹ • resolvent A (η t)))
        (Ι η.a η.b) volume := by
    intro η hη s hs
    have hη_in_trace : ∀ t ∈ uIcc η.a η.b, η t ∈ TauCeti.Contour.Cycle.trace Γ :=
      fun t ht ↦ TauCeti.Contour.Cycle.mem_trace_iff.mpr ⟨η, hη, t, ht, rfl⟩
    have hc : ContinuousOn (fun t ↦ (D.param s - η t)⁻¹ • resolvent A (η t)) (uIcc η.a η.b) :=
      (((continuousOn_const.sub η.continuousOn).inv₀ fun t ht ↦
        sub_ne_zero.mpr (D.param_ne_of_mem (htrace_Ω _ (hη_in_trace t ht)) hs)).smul
        ((TauCeti.Contour.Cycle.continuousOn_resolvent htrace_res).comp η.continuousOn
          hη_in_trace))
    exact η.intervalIntegrable_deriv.def'.smul_continuousOn_of_subset hc
      measurableSet_uIoc isCompact_uIcc uIoc_subset_uIcc
  have hswap_curve : ∀ η ∈ FreeAbelianGroup.support Γ,
      (∫ t in η.a..η.b, deriv η t • (D.scalarCauchy f (η t) • resolvent A (η t))) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          ∫ s in D.paramDomain, (f (D.param s) * deriv D.param s) •
            ∫ t in η.a..η.b, deriv η t • ((D.param s - η t)⁻¹ • resolvent A (η t)) := by
    intro η hη
    have hη_in_trace : ∀ t ∈ uIcc η.a η.b, η t ∈ TauCeti.Contour.Cycle.trace Γ :=
      fun t ht ↦ TauCeti.Contour.Cycle.mem_trace_iff.mpr ⟨η, hη, t, ht, rfl⟩
    have hswap := MeasureTheory.integral_integral_swap (hG_prod_int η hη)
    have hlhs_uIoc :
        (∫ t in Ι η.a η.b, deriv η t • (D.scalarCauchy f (η t) • resolvent A (η t))) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          ∫ t in Ι η.a η.b, ∫ s in D.paramDomain,
            (deriv D.param s * deriv η t) • G η (s, t) := by
      rw [← MeasureTheory.integral_smul]
      refine setIntegral_congr_fun measurableSet_uIoc fun t ht ↦ ?_
      have ht_cc : t ∈ uIcc η.a η.b := uIoc_subset_uIcc ht
      have hs_int : IntegrableOn
          (fun s ↦ f (D.param s) * ((D.param s - η t)⁻¹ * deriv D.param s))
          D.paramDomain volume := by
        have hc : ContinuousOn (fun s ↦ f (D.param s) * (D.param s - η t)⁻¹) D.paramDomain :=
          ((hf.continuousOn.mono hU_sub).comp D.continuousOn_param
            fun _ hs ↦ D.param_mem_closure hs).mul
            ((D.continuousOn_param.sub continuousOn_const).inv₀ fun s hs ↦
              sub_ne_zero.mpr (D.param_ne_of_mem (htrace_Ω _ (hη_in_trace t ht_cc)) hs))
        exact (D.integrableOn_deriv.smul_continuousOn hc D.isCompact_paramDomain).congr_fun
          (fun _ _ ↦ by dsimp only [smul_eq_mul]; ring) D.measurableSet_paramDomain
      rw [D.scalarCauchy_def, mul_smul, smul_comm (deriv η t) (2 * (Real.pi : ℂ) * Complex.I)⁻¹]
      congr 1
      let smulR : ℂ →L[ℂ] (H →L[ℂ] H) :=
        ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (resolvent A (η t))
      have hcomm1 := smulR.integral_comp_comm hs_int
      have hcomm2 := (ContinuousLinearMap.lsmul ℂ ℂ (E := H →L[ℂ] H)
        (deriv η t)).integral_comp_comm (smulR.integrable_comp hs_int)
      simp only [smulR, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
        ContinuousLinearMap.lsmul_apply] at hcomm1 hcomm2
      rw [← hcomm1, ← hcomm2]
      refine setIntegral_congr_fun D.measurableSet_paramDomain fun s _ ↦ ?_
      dsimp only [G]
      rw [smul_smul, smul_smul]
      congr 1; ring
    have hrhs_uIoc :
        (∫ s in D.paramDomain, ∫ t in Ι η.a η.b,
          (deriv D.param s * deriv η t) • G η (s, t)) =
        ∫ s in D.paramDomain, (f (D.param s) * deriv D.param s) •
          ∫ t in Ι η.a η.b, deriv η t • ((D.param s - η t)⁻¹ • resolvent A (η t)) := by
      refine setIntegral_congr_fun D.measurableSet_paramDomain fun s hs ↦ ?_
      have hcomm := (ContinuousLinearMap.lsmul ℂ ℂ (E := H →L[ℂ] H)
        (f (D.param s) * deriv D.param s)).integral_comp_comm (ht_int_of η hη s hs)
      simp only [ContinuousLinearMap.lsmul_apply] at hcomm
      rw [← hcomm]
      refine setIntegral_congr_fun measurableSet_uIoc fun t _ ↦ ?_
      dsimp only [G]
      rw [smul_smul, smul_smul, smul_smul]
      congr 1; ring
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, hlhs_uIoc, ← hswap, hrhs_uIoc,
      smul_comm _ (2 * (Real.pi : ℂ) * Complex.I)⁻¹]
    congr 1
    rw [← MeasureTheory.integral_smul]
    refine setIntegral_congr_fun D.measurableSet_paramDomain fun s _ ↦ ?_
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, smul_comm]
  rw [TauCeti.Contour.Cycle.integral_eq_sum_support]
  simp_rw [Finset.sum_congr rfl fun η hη ↦ congrArg (FreeAbelianGroup.coeff η Γ • ·)
    (hswap_curve η hη)]
  have hint_s_η : ∀ η ∈ FreeAbelianGroup.support Γ,
      IntegrableOn (fun s ↦ (f (D.param s) * deriv D.param s) •
        ∫ t in η.a..η.b, deriv η t • ((D.param s - η t)⁻¹ • resolvent A (η t)))
        D.paramDomain volume := by
    intro η hη
    refine ((hG_prod_int η hη).integral_prod_left.smul
      (if η.a ≤ η.b then (1 : ℝ) else -1)).congr
      (ae_restrict_of_forall_mem D.measurableSet_paramDomain fun s hs ↦ ?_)
    dsimp only [Pi.smul_apply]
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, smul_comm]
    have hcomm := (ContinuousLinearMap.lsmul ℂ ℂ (E := H →L[ℂ] H)
      (f (D.param s) * deriv D.param s)).integral_comp_comm (ht_int_of η hη s hs)
    simp only [ContinuousLinearMap.lsmul_apply] at hcomm
    rw [← hcomm]
    congr 1
    refine setIntegral_congr_fun measurableSet_uIoc fun t _ ↦ ?_
    dsimp only [uncurry, G]
    rw [smul_smul, smul_smul, smul_smul]
    congr 1; ring
  have hpull_sum :
      (∑ η ∈ FreeAbelianGroup.support Γ, FreeAbelianGroup.coeff η Γ •
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          ∫ s in D.paramDomain, (f (D.param s) * deriv D.param s) •
            ∫ t in η.a..η.b, deriv η t • ((D.param s - η t)⁻¹ • resolvent A (η t)))) =
      ∫ s in D.paramDomain, (f (D.param s) * deriv D.param s) •
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          TauCeti.Contour.Cycle.integral (fun z ↦ (D.param s - z)⁻¹ • resolvent A z) Γ) := by
    let term : TauCeti.Contour.PiecewiseC1ClosedCurve → ℝ → H →L[ℂ] H := fun η s ↦
      (FreeAbelianGroup.coeff η Γ : ℂ) •
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          ((f (D.param s) * deriv D.param s) •
            ∫ t in η.a..η.b, deriv η t • ((D.param s - η t)⁻¹ • resolvent A (η t))))
    have h1 : ∀ η ∈ FreeAbelianGroup.support Γ,
        FreeAbelianGroup.coeff η Γ •
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
            ∫ s in D.paramDomain, (f (D.param s) * deriv D.param s) •
              ∫ t in η.a..η.b, deriv η t • ((D.param s - η t)⁻¹ • resolvent A (η t))) =
        ∫ s in D.paramDomain, term η s := by
      intro η _
      rw [← Int.cast_smul_eq_zsmul ℂ, ← MeasureTheory.integral_smul, ← MeasureTheory.integral_smul]
    have hterm_int : ∀ η ∈ FreeAbelianGroup.support Γ,
        Integrable (term η) (volume.restrict D.paramDomain) :=
      fun η hη ↦ ((hint_s_η η hη).smul (2 * (Real.pi : ℂ) * Complex.I)⁻¹).smul
        (FreeAbelianGroup.coeff η Γ : ℂ)
    rw [Finset.sum_congr rfl h1, ← MeasureTheory.integral_finsetSum _ hterm_int]
    refine setIntegral_congr_fun D.measurableSet_paramDomain fun s _ ↦ ?_
    rw [TauCeti.Contour.Cycle.integral_eq_sum_support, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    dsimp only [term]
    rw [← Int.cast_smul_eq_zsmul ℂ, smul_comm _ (2 * (Real.pi : ℂ) * Complex.I)⁻¹,
      smul_comm (f (D.param s) * deriv D.param s),
      smul_comm (f (D.param s) * deriv D.param s)]
  rw [hpull_sum, D.operatorCauchy_def]
  congr 1
  refine setIntegral_congr_fun D.measurableSet_paramDomain fun s hs ↦ ?_
  rw [cycle_integral_inv_sub_smul_resolvent hA hΓ_in hΓ_nh hΓ_wind (D.param_notMem_domain hs)]

/-- **Operator Cauchy Formula for Rational Functions** (Section 1, line 95): for
$\mathrm{Sp}(A) \subseteq \Omega$ and any rational function $f = p / q$ without poles on
$\overline{\Omega}$, $C(p / q, A) = p(A) q(A)^{-1}$. -/
theorem operatorCauchy_ratEval {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω)
    (p : Polynomial ℂ) {q : Polynomial ℂ} (hq : ∀ z ∈ closure Ω, q.eval z ≠ 0) :
    D.operatorCauchy (fun z ↦ p.eval z / q.eval z) A =
      Papers.arxiv_2609_22460.ContinuousLinearMap.ratEval A p q := by
  let U : Set ℂ := {z : ℂ | q.eval z ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage q.continuous
  have hU_sub : closure Ω ⊆ U := hq
  exact (D.operatorCauchy_eq_holomorphicCalculusOn hA hU hU_sub
    (p.differentiable.differentiableOn.div q.differentiable.differentiableOn fun z hz ↦ hz)).trans
    (Papers.arxiv_2609_22460.ContinuousLinearMap.ratEval_eq_holomorphicCalculusOn
      A hU (hA.trans (subset_closure.trans hU_sub)) p fun z hz ↦ hz).symm

/-- **Cauchy Resolvent $K$-Spectral Set Estimate** (Section 1, line 91): if
$\mathrm{Sp}(A) \subseteq \Omega$, then $\overline{\Omega}$ is a $K$-spectral set for $A$ with
$K = \frac{1}{2\pi} \int_{\partial \omega} \|(\sigma(s) I - A)^{-1}\|\,ds$. -/
theorem isKSpectralSet_closure_of_resolvent_integral {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω) :
    Papers.arxiv_2609_22460.ContinuousLinearMap.IsKSpectralSet A (closure Ω)
      ((2 * Real.pi)⁻¹ * ∫ s in D.paramDomain, ‖resolvent A (D.param s)‖) := by
  have hcomp : IsCompact (closure Ω) := Bornology.IsBounded.isCompact_closure D.isBounded_domain
  rw [Papers.arxiv_2609_22460.ContinuousLinearMap.isKSpectralSet_iff_of_isCompact hcomp]
  refine ⟨hA.trans subset_closure, fun p q hq ↦ ?_⟩
  let f : ℂ → ℂ := fun z ↦ p.eval z / q.eval z
  have hf_cont : ContinuousOn f (closure Ω) :=
    p.continuous.continuousOn.div q.continuous.continuousOn hq
  rw [← D.operatorCauchy_ratEval hA p hq, D.operatorCauchy_def, norm_smul]
  have h2pi_inv : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  rw [h2pi_inv, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hres_int : IntegrableOn (fun s ↦ ‖resolvent A (D.param s)‖) D.paramDomain volume :=
    (D.continuousOn_resolvent_param hA).norm.integrableOn_compact D.isCompact_paramDomain
  have hbound_int : IntegrableOn
      (fun s ↦ Complex.uniformNormOn f (closure Ω) * ‖resolvent A (D.param s)‖)
      D.paramDomain volume :=
    hres_int.const_mul _
  have hle : ‖∫ s in D.paramDomain, (f (D.param s) * deriv D.param s) • resolvent A (D.param s)‖ ≤
      ∫ s in D.paramDomain, Complex.uniformNormOn f (closure Ω) * ‖resolvent A (D.param s)‖ := by
    refine norm_integral_le_of_norm_le hbound_int ?_
    filter_upwards [D.ae_norm_deriv_eq_one, ae_restrict_mem D.measurableSet_paramDomain]
      with s hnorm hs
    rw [norm_smul, norm_mul, hnorm, mul_one]
    exact mul_le_mul_of_nonneg_right
      (Complex.norm_le_uniformNormOn_of_isCompact hcomp hf_cont (D.param_mem_closure hs))
      (norm_nonneg _)
  rw [MeasureTheory.integral_const_mul, mul_comm (Complex.uniformNormOn f (closure Ω))] at hle
  exact hle

/-- Operator double-layer mass identity $S(1, A) = 2 I$ when $\mathrm{Sp}(A) \subseteq \Omega$
(equation (6)). -/
theorem operatorDoubleLayer_one {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω) :
    D.operatorDoubleLayer (fun _ ↦ 1) A = (2 : ℝ) • (1 : H →L[ℂ] H) := by
  rw [D.operatorDoubleLayer_eq_operatorCauchy_add_adjoint hA continuousOn_const]
  have hstar1 : (star ∘ fun _ : ℂ ↦ (1 : ℂ)) = fun _ ↦ (1 : ℂ) := by ext; simp
  have hc1 : D.operatorCauchy (fun _ ↦ (1 : ℂ)) A = 1 := by
    simpa using D.operatorCauchy_ratEval hA 1 (q := 1) (fun _ _ ↦ by simp)
  rw [hstar1, hc1, ← ContinuousLinearMap.star_eq_adjoint, star_one]
  ext x; simp [two_smul]

/-- Integral form of the operator double-layer mass identity $\int_{\partial \omega}
\mu(\sigma(s), A)\,ds = 2 I$ when $\mathrm{Sp}(A) \subseteq \Omega$ (equation (6)). -/
theorem integral_operatorDoubleLayerKernel_eq_two {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω) :
    ∫ s in D.paramDomain, A.operatorDoubleLayerKernel (D.param s) (D.outwardNormal s) =
      (2 : ℝ) • (1 : H →L[ℂ] H) := by
  simpa [operatorDoubleLayer_def] using D.operatorDoubleLayer_one hA

end OperatorBoundaryTransforms

end Complex.RectifiableBoundaryDomain

section SmoothConvexToRectifiable

/-- Every `SmoothConvexBoundary Ω` gives a 1-component `RectifiableBoundaryDomain Ω` on
$[0, L]$. -/
noncomputable def Complex.SmoothConvexBoundary.toRectifiableBoundaryDomain {Ω : Set ℂ}
    (B : SmoothConvexBoundary Ω) : Complex.RectifiableBoundaryDomain Ω where
  isOpen_domain := B.isOpen_domain
  isBounded_domain := B.isBounded_domain
  numComponents := 1
  leftEnd _ := 0
  rightEnd _ := B.arcLength
  leftEnd_lt_rightEnd _ := B.arcLength_pos
  pairwise_disjoint_Icc i j hij := False.elim (hij (Subsingleton.elim i j))
  param := B.param
  continuousOn_param_Icc _ := B.continuous_param.continuousOn
  injOn_param := by
    rw [Set.iUnion_const]
    exact B.injOn_param
  param_endpoints _ := by
    have h := B.periodic_param 0
    rw [zero_add] at h
    exact h.symm
  frontier_eq_image := by
    rw [B.frontier_eq_range]
    ext z
    simp only [mem_range, mem_image, mem_iUnion, Unique.exists_iff]
    refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨s, _, hs⟩ ↦ ⟨s, hs⟩⟩
    let s₀ : ℝ := s - ⌊s / B.arcLength⌋ * B.arcLength
    have hs₀_lo : 0 ≤ s₀ := by
      dsimp only [s₀]
      have h := mul_le_mul_of_nonneg_right (Int.floor_le (s / B.arcLength)) B.arcLength_pos.le
      rw [div_mul_cancel₀ _ B.arcLength_pos.ne'] at h
      linarith
    have hs₀_hi : s₀ ≤ B.arcLength := by
      dsimp only [s₀]
      have h := mul_le_mul_of_nonneg_right
        (Int.lt_floor_add_one (s / B.arcLength)).le B.arcLength_pos.le
      rw [div_mul_cancel₀ _ B.arcLength_pos.ne', add_mul, one_mul] at h
      linarith
    refine ⟨s₀, ⟨hs₀_lo, hs₀_hi⟩, ?_⟩
    have hper : B.param s₀ = B.param s := by
      dsimp only [s₀]
      simpa [sub_eq_add_neg, neg_mul] using B.periodic_param.int_mul (-⌊s / B.arcLength⌋) s
    exact hper.trans hs
  ae_differentiableAt_and_norm_deriv :=
    ae_of_all _ fun s ↦ ⟨B.differentiable_param s, B.norm_deriv_param s⟩
  scalar_cauchy {_} _ hU_sub {f} hf z hz := by
    have hdom : (⋃ _ : Fin 1, Icc (0 : ℝ) B.arcLength) = Icc 0 B.arcLength := by
      ext x; simp
    rw [hdom, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le B.arcLength_pos.le, ← B.cauchyTransform_def]
    exact B.cauchyTransform_eq_self ⟨hf.mono (subset_closure.trans hU_sub),
      hf.continuousOn.mono hU_sub⟩ hz

@[simp, grind =]
theorem Complex.SmoothConvexBoundary.toRectifiableBoundaryDomain_paramDomain {Ω : Set ℂ}
    (B : SmoothConvexBoundary Ω) :
    (Complex.SmoothConvexBoundary.toRectifiableBoundaryDomain B).paramDomain =
      Icc 0 B.arcLength := by
  ext s; simp [Complex.RectifiableBoundaryDomain.paramDomain,
    Complex.SmoothConvexBoundary.toRectifiableBoundaryDomain]

@[simp, grind =]
theorem Complex.SmoothConvexBoundary.toRectifiableBoundaryDomain_param {Ω : Set ℂ}
    (B : SmoothConvexBoundary Ω) :
    (Complex.SmoothConvexBoundary.toRectifiableBoundaryDomain B).param = B.param := by rfl

@[simp, grind =]
theorem Complex.SmoothConvexBoundary.toRectifiableBoundaryDomain_outwardNormal {Ω : Set ℂ}
    (B : SmoothConvexBoundary Ω) (s : ℝ) :
    (Complex.SmoothConvexBoundary.toRectifiableBoundaryDomain B).outwardNormal s =
      B.outwardNormal s := by rfl

end SmoothConvexToRectifiable

end RectifiableBoundaryDomain

end Papers.arxiv_2609_22460
