module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kaminaga, "Strong-disorder
   expansion of the root-averaged density of states for the Anderson model on the Bethe
   lattice", arXiv:2605.00478 (v1), https://arxiv.org/abs/2605.00478v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2605_00478.Model
public import Papers.arxiv_2605_00478.SingleSiteContinuation

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Uniform Single-Site Distribution and Explicit Stieltjes Transforms

This module formalizes the uniform single-site distribution on $[-a, a]$ ($a > 0$), constructs
the corresponding i.i.d. uniform random potential on the Bethe lattice $\mathbb{T}_q$, verifies
local analyticity of the density on $I^\sharp = (b_1 - \delta_0, b_2 + \delta_0) \subset (-a, a)$,
and derives the explicit formulas for the single-site Stieltjes transforms $s_k(\zeta)$ ($k = 1$,
$k \ge 2$, and $k = 2$) and the boundary value $s_1(\xi + i0)$ from Section 7 of Masahiro
Kaminaga, *Strong-disorder expansion of the root-averaged density of states for the Anderson
model on the Bethe lattice* (`arXiv:2605.00478v1`), proving all results under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2605_00478.uniformSingleSiteMeasure`,
  `Papers.arxiv_2605_00478.isProbabilityMeasure_uniformSingleSiteMeasure`,
  `Papers.arxiv_2605_00478.isCompact_support_uniformSingleSiteMeasure`: the uniform probability
  measure $d\mu(t) = (2a)^{-1}\chi_{[-a,a]}(t)\,dt$ and compactness of its support.
* `Papers.arxiv_2605_00478.countable_betheVertex`,
  `Papers.arxiv_2605_00478.UniformPotentialSpace`,
  `Papers.arxiv_2605_00478.uniformPotentialMeasure`,
  `Papers.arxiv_2605_00478.uniformPotential`,
  `Papers.arxiv_2605_00478.isBetheIIDPotential_uniformPotential`: canonical i.i.d. uniform
  random potential $\{\omega_x\}_{x \in \mathbb{T}_q}$ on the Bethe lattice.
* `Papers.arxiv_2605_00478.hasLocalAnalyticDensity_uniformSingleSiteMeasure`: local analyticity
  of the constant density $\rho(\zeta) = (2a)^{-1}$ on $\Omega_{\delta_0}(I)$ for
  $I = (b_1, b_2)$ with $-a < b_1 - \delta_0$ and $b_2 + \delta_0 < a$.
* `Papers.arxiv_2605_00478.singleSiteTransform_uniformSingleSiteMeasure_one`,
  `Papers.arxiv_2605_00478.singleSiteTransform_uniformSingleSiteMeasure_of_two_le`,
  `Papers.arxiv_2605_00478.singleSiteTransform_uniformSingleSiteMeasure_two`: explicit formulas
  for $s_1(\zeta)$, $s_k(\zeta)$ ($k \ge 2$), and $s_2(\zeta)$.
* `Papers.arxiv_2605_00478.continuedSingleSiteTransform_uniformSingleSiteMeasure_one_real`,
  `Papers.arxiv_2605_00478.im_continuedSingleSiteTransform_uniformSingleSiteMeasure_one_real`:
  boundary value $s_1(\xi + i0) = (2a)^{-1}\log\frac{a-\xi}{a+\xi} + \frac{\pi i}{2a}$ and
  leading density of states coefficient $a_0(\xi) = \pi^{-1}\mathrm{Im}\,s_1(\xi + i0) = (2a)^{-1}$
  for $\xi \in I$.

## Source correspondence

* `BetheLatticeDSarXiv.tex` (`arXiv:2605.00478v1`):
  * Section 7, lines 1200–1225: `uniformSingleSiteMeasure`,
    `isProbabilityMeasure_uniformSingleSiteMeasure`, `isCompact_support_uniformSingleSiteMeasure`,
    `uniformPotentialMeasure`, `uniformPotential`, `isBetheIIDPotential_uniformPotential`.
  * Section 7, lines 1226–1236: `hasLocalAnalyticDensity_uniformSingleSiteMeasure`.
  * Section 7, lines 1238–1268: `singleSiteTransform_uniformSingleSiteMeasure_one`,
    `singleSiteTransform_uniformSingleSiteMeasure_of_two_le`,
    `singleSiteTransform_uniformSingleSiteMeasure_two`.
  * Section 7, lines 1270–1288: `continuedSingleSiteTransform_uniformSingleSiteMeasure_one_real`,
    `im_continuedSingleSiteTransform_uniformSingleSiteMeasure_one_real`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_00478

open MeasureTheory Set Filter
open scoped ENNReal Interval Topology

/-! ### Uniform single-site measure on `[-a, a]` -/

section UniformMeasure

/-- The uniform probability measure $d\mu(t) = (2a)^{-1}\chi_{[-a,a]}(t)\,dt$ on $[-a, a]$
(`BetheLatticeDSarXiv.tex`, Section 7). -/
noncomputable def uniformSingleSiteMeasure (a : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc (-a) a)).withDensity (fun _ ↦ ENNReal.ofReal ((2 * a)⁻¹))

/-- Definitional unfolding of `uniformSingleSiteMeasure`. -/
theorem uniformSingleSiteMeasure_def (a : ℝ) :
    uniformSingleSiteMeasure a =
      (volume.restrict (Set.Icc (-a) a)).withDensity (fun _ ↦ ENNReal.ofReal ((2 * a)⁻¹)) := rfl

/-- Evaluation of `uniformSingleSiteMeasure a` on a measurable set `s`. -/
theorem uniformSingleSiteMeasure_apply (a : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    uniformSingleSiteMeasure a s = ENNReal.ofReal ((2 * a)⁻¹) * volume (s ∩ Set.Icc (-a) a) := by
  rw [uniformSingleSiteMeasure_def, withDensity_apply _ hs, setLIntegral_const,
    Measure.restrict_apply hs]

/-- For `0 < a`, the total mass of `uniformSingleSiteMeasure a` is `1`. -/
theorem uniformSingleSiteMeasure_univ {a : ℝ} (ha : 0 < a) :
    uniformSingleSiteMeasure a Set.univ = 1 := by
  rw [uniformSingleSiteMeasure_apply a MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  have hlen : a - -a = 2 * a := by ring
  rw [hlen, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
    ENNReal.ofReal_one]

/-- For `0 < a`, `uniformSingleSiteMeasure a` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_uniformSingleSiteMeasure {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (uniformSingleSiteMeasure a) :=
  ⟨uniformSingleSiteMeasure_univ ha⟩

/-- For `0 < a`, `uniformSingleSiteMeasure a` assigns full mass `1` to `[-a, a]`. -/
theorem uniformSingleSiteMeasure_Icc {a : ℝ} (ha : 0 < a) :
    uniformSingleSiteMeasure a (Set.Icc (-a) a) = 1 := by
  rw [uniformSingleSiteMeasure_apply a measurableSet_Icc, Set.inter_self, Real.volume_Icc]
  have hlen : a - -a = 2 * a := by ring
  rw [hlen, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
    ENNReal.ofReal_one]

/-- `uniformSingleSiteMeasure a` assigns zero measure to the complement of `[-a, a]`. -/
theorem uniformSingleSiteMeasure_compl_Icc (a : ℝ) :
    uniformSingleSiteMeasure a (Set.Icc (-a) a)ᶜ = 0 := by
  rw [uniformSingleSiteMeasure_apply a measurableSet_Icc.compl, Set.compl_inter_self,
    measure_empty, mul_zero]

/-- The topological support of `uniformSingleSiteMeasure a` is contained in `[-a, a]`. -/
theorem support_uniformSingleSiteMeasure_subset (a : ℝ) :
    (uniformSingleSiteMeasure a).support ⊆ Set.Icc (-a) a :=
  Measure.support_subset_of_isClosed isClosed_Icc
    (mem_ae_iff.mpr (uniformSingleSiteMeasure_compl_Icc a))

/-- The topological support of `uniformSingleSiteMeasure a` is compact. -/
theorem isCompact_support_uniformSingleSiteMeasure (a : ℝ) :
    IsCompact (uniformSingleSiteMeasure a).support :=
  isCompact_Icc.of_isClosed_subset Measure.isClosed_support
    (support_uniformSingleSiteMeasure_subset a)

/-- Restricting `uniformSingleSiteMeasure a` to any measurable subset `s ⊆ [-a, a]` yields the
Lebesgue measure on `s` with constant density `(2a)⁻¹`. -/
theorem restrict_uniformSingleSiteMeasure_of_subset {a : ℝ} {s : Set ℝ}
    (hs_meas : MeasurableSet s) (hs : s ⊆ Set.Icc (-a) a) :
    (uniformSingleSiteMeasure a).restrict s =
      (volume.restrict s).withDensity (fun _ ↦ ENNReal.ofReal ((2 * a)⁻¹)) := by
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.restrict_apply hE, uniformSingleSiteMeasure_apply a (hE.inter hs_meas),
    withDensity_apply _ hE, setLIntegral_const, Measure.restrict_apply hE]
  refine congrArg (ENNReal.ofReal ((2 * a)⁻¹) * volume ·) (Set.ext fun t ↦ ?_)
  simp only [Set.mem_inter_iff]
  exact ⟨fun ⟨⟨htE, hts⟩, _⟩ ↦ ⟨htE, hts⟩, fun ⟨htE, hts⟩ ↦ ⟨⟨htE, hts⟩, hs hts⟩⟩

end UniformMeasure

/-! ### Canonical i.i.d. uniform random potential on the Bethe lattice -/

section UniformPotential

/-- The vertex set `BetheVertex q` of the Bethe lattice $\mathbb{T}_q$ is countable via the
encoding of `SimpleGraph.RegularTreeBranch q`. -/
theorem countable_betheVertex (q : ℕ) : Countable (BetheVertex q) := by
  let f : SimpleGraph.RegularTreeBranch q → Option (Fin (q + 1) × List (Fin q))
    | .base => none
    | .branch dir path => some (dir, path)
  have hinj : Function.Injective f := by
    rintro (_ | ⟨d₁, p₁⟩) (_ | ⟨d₂, p₂⟩) h
    · rfl
    · simp [f] at h
    · simp [f] at h
    · injection h with h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      rfl
  exact hinj.countable

/-- The uniform probability measure on `[-a, a]` restricted to the subtype `Set.Icc (-a) a`. -/
noncomputable def uniformIccMeasure (a : ℝ) : Measure (Set.Icc (-a) a) :=
  (uniformSingleSiteMeasure a).comap (Subtype.val : Set.Icc (-a) a → ℝ)

/-- Definitional unfolding of `uniformIccMeasure`. -/
theorem uniformIccMeasure_def (a : ℝ) :
    uniformIccMeasure a =
      (uniformSingleSiteMeasure a).comap (Subtype.val : Set.Icc (-a) a → ℝ) := rfl

/-- For `0 < a`, `uniformIccMeasure a` is a probability measure on `Set.Icc (-a) a`. -/
theorem isProbabilityMeasure_uniformIccMeasure {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (uniformIccMeasure a) := by
  refine ⟨?_⟩
  rw [uniformIccMeasure_def,
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, Set.image_univ,
    Subtype.range_coe, uniformSingleSiteMeasure_Icc ha]

/-- Pushing `uniformIccMeasure a` forward along `Subtype.val : Set.Icc (-a) a → ℝ` recovers
`uniformSingleSiteMeasure a`. -/
theorem map_coe_uniformIccMeasure (a : ℝ) :
    (uniformIccMeasure a).map (Subtype.val : Set.Icc (-a) a → ℝ) =
      uniformSingleSiteMeasure a := by
  rw [uniformIccMeasure_def, (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_comap,
    Subtype.range_coe]
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.restrict_apply hE, uniformSingleSiteMeasure_apply a (hE.inter measurableSet_Icc),
    uniformSingleSiteMeasure_apply a hE, Set.inter_assoc, Set.inter_self]

/-- Canonical product configuration space `BetheVertex q → Set.Icc (-a) a` for the i.i.d.
uniform potential on $\mathbb{T}_q$. -/
abbrev UniformPotentialSpace (q : ℕ) (a : ℝ) : Type :=
  BetheVertex q → Set.Icc (-a) a

/-- Canonical infinite product probability measure $\mathbb{P} = \bigotimes_{x \in \mathbb{T}_q}
\mu$ on `UniformPotentialSpace q a`. -/
noncomputable def uniformPotentialMeasure (q : ℕ) (a : ℝ) :
    Measure (UniformPotentialSpace q a) :=
  Measure.infinitePi (fun _ : BetheVertex q ↦ uniformIccMeasure a)

/-- Definitional unfolding of `uniformPotentialMeasure`. -/
theorem uniformPotentialMeasure_def (q : ℕ) (a : ℝ) :
    uniformPotentialMeasure q a =
      Measure.infinitePi (fun _ : BetheVertex q ↦ uniformIccMeasure a) := rfl

/-- Canonical i.i.d. uniform random potential $\omega_x(\omega_0) = \omega_0(x) \in [-a, a]$ on
$\mathbb{T}_q$. -/
def uniformPotential (q : ℕ) (a : ℝ) (x : BetheVertex q)
    (ω₀ : UniformPotentialSpace q a) : ℝ :=
  (ω₀ x : ℝ)

/-- Pointwise evaluation of `uniformPotential`. -/
@[simp, grind =]
theorem uniformPotential_apply (q : ℕ) (a : ℝ) (x : BetheVertex q)
    (ω₀ : UniformPotentialSpace q a) :
    uniformPotential q a x ω₀ = (ω₀ x : ℝ) := rfl

/-- For `0 < a`, `uniformPotentialMeasure q a` is a probability measure. -/
theorem isProbabilityMeasure_uniformPotentialMeasure (q : ℕ) {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (uniformPotentialMeasure q a) := by
  have : IsProbabilityMeasure (uniformIccMeasure a) :=
    isProbabilityMeasure_uniformIccMeasure ha
  rw [uniformPotentialMeasure_def]
  infer_instance

/-- Every configuration of `uniformPotential q a` is uniformly bounded by `a`. -/
theorem uniformPotential_abs_le (q : ℕ) {a : ℝ} (x : BetheVertex q)
    (ω₀ : UniformPotentialSpace q a) :
    |uniformPotential q a x ω₀| ≤ a :=
  abs_le.mpr (ω₀ x).2

/-- For `0 < a`, `(UniformPotentialSpace q a, uniformPotentialMeasure q a, uniformPotential q a)`
satisfies `IsBetheIIDPotential` with common single-site law `uniformSingleSiteMeasure a`. -/
theorem isBetheIIDPotential_uniformPotential (q : ℕ) {a : ℝ} (ha : 0 < a) :
    IsBetheIIDPotential q (uniformPotentialMeasure q a) (uniformPotential q a)
      (uniformSingleSiteMeasure a) ⟨a, fun x ω₀ ↦ uniformPotential_abs_le q x ω₀⟩ := by
  have : IsProbabilityMeasure (uniformIccMeasure a) :=
    isProbabilityMeasure_uniformIccMeasure ha
  refine
    { measurable_coord := fun x ↦ measurable_subtype_coe.comp (measurable_pi_apply x)
      indep := ProbabilityTheory.iIndepFun_infinitePi
        (fun _ : BetheVertex q ↦ measurable_subtype_coe)
      identDistrib := fun x ↦ ?_
      compact_support := isCompact_support_uniformSingleSiteMeasure a }
  have hcomp : uniformPotential q a x =
      (Subtype.val : Set.Icc (-a) a → ℝ) ∘ fun ω₀ : UniformPotentialSpace q a ↦ ω₀ x := rfl
  rw [hcomp, ← Measure.map_map measurable_subtype_coe (measurable_pi_apply x),
    uniformPotentialMeasure_def, Measure.infinitePi_map_eval, map_coe_uniformIccMeasure a]

end UniformPotential

/-! ### Local analyticity verification on `I♯ = (b₁ - δ₀, b₂ + δ₀) ⊂ (-a, a)` -/

section LocalAnalyticity

/-- For `0 < a`, `b₁ < b₂`, `0 < δ₀` with `I♯ = (b₁ - δ₀, b₂ + δ₀) ⊂ (-a, a)`, the uniform
single-site measure satisfies `HasLocalAnalyticDensity` with constant analytic density
`ρ(ζ) = (2a)⁻¹` (`BetheLatticeDSarXiv.tex`, Section 7). -/
theorem hasLocalAnalyticDensity_uniformSingleSiteMeasure
    {a b₁ b₂ δ₀ : ℝ} (ha : 0 < a) (hb : b₁ < b₂) (hδ₀ : 0 < δ₀)
    (hleft : -a < b₁ - δ₀) (hright : b₂ + δ₀ < a) :
    HasLocalAnalyticDensity (uniformSingleSiteMeasure a) b₁ b₂ δ₀
      (fun _ ↦ ((2 * a : ℂ))⁻¹) := by
  have hsub : Set.Ioo (b₁ - δ₀) (b₂ + δ₀) ⊆ Set.Icc (-a) a := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hval : ((2 * a : ℂ))⁻¹ = (((2 * a)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  refine
    { hab := hb
      hδ₀ := hδ₀
      holo := differentiableOn_const _
      cont := continuousOn_const
      real_on_Isharp := fun _ _ ↦ by rw [hval, Complex.ofReal_im]
      nonneg_on_Isharp := fun _ _ ↦ by rw [hval, Complex.ofReal_re]; positivity
      density_eq := ?_ }
  rw [restrict_uniformSingleSiteMeasure_of_subset measurableSet_Ioo hsub]
  congr 1
  ext t
  rw [hval, Complex.ofReal_re]

end LocalAnalyticity

/-! ### Explicit single-site Stieltjes transforms and boundary value -/

section ExplicitTransforms

/-- Reduction of `singleSiteTransform (uniformSingleSiteMeasure a) k ζ` to an interval integral on
`(-a)..a`. -/
theorem singleSiteTransform_uniformSingleSiteMeasure_eq_intervalIntegral
    {a : ℝ} (ha : 0 < a) (k : ℕ) (ζ : ℂ) :
    singleSiteTransform (uniformSingleSiteMeasure a) k ζ =
      ((2 * a : ℂ))⁻¹ * ∫ t in (-a)..a, ((t : ℂ) - ζ)⁻¹ ^ k := by
  rw [singleSiteTransform_def, uniformSingleSiteMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀ aemeasurable_const
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ENNReal.toReal_ofReal (by positivity)]
  simp_rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith)]

private lemma complex_log_sub_log_of_im_neg {w₁ w₂ : ℂ} (hw₁ : w₁.im < 0) (hw₂ : w₂.im < 0) :
    Complex.log w₁ - Complex.log w₂ = Complex.log (w₁ / w₂) := by
  have hw₁_ne : w₁ ≠ 0 := fun h ↦ by simp [h] at hw₁
  have hw₂_ne : w₂ ≠ 0 := fun h ↦ by simp [h] at hw₂
  have harg₁_neg : w₁.arg < 0 := Complex.arg_neg_iff.mpr hw₁
  have harg₂_neg : w₂.arg < 0 := Complex.arg_neg_iff.mpr hw₂
  have harg₂_ne_pi : w₂.arg ≠ Real.pi := ne_of_lt (lt_trans harg₂_neg Real.pi_pos)
  have harg₂_inv : (w₂⁻¹).arg = -w₂.arg := by
    rw [Complex.arg_inv, ite_eq_right_iff.mpr fun h ↦ False.elim (harg₂_ne_pi h)]
  have hsum_gt : -Real.pi < w₁.arg + (w₂⁻¹).arg := by
    linarith [Complex.neg_pi_lt_arg w₁]
  have hsum_le : w₁.arg + (w₂⁻¹).arg ≤ Real.pi := by
    linarith [Complex.neg_pi_lt_arg w₂]
  rw [div_eq_mul_inv, Complex.log_mul hw₁_ne (inv_ne_zero hw₂_ne) ⟨hsum_gt, hsum_le⟩,
    Complex.log_inv w₂ harg₂_ne_pi, sub_eq_add_neg]

/-- Explicit formula for $s_1(\zeta)$ on the upper half-plane $\mathrm{Im}\,\zeta > 0$:
$$s_1(\zeta) = \frac{1}{2a}\log\frac{a - \zeta}{-a - \zeta}$$
(`BetheLatticeDSarXiv.tex`, Section 7). -/
theorem singleSiteTransform_uniformSingleSiteMeasure_one
    {a : ℝ} (ha : 0 < a) {ζ : ℂ} (hζ : 0 < ζ.im) :
    singleSiteTransform (uniformSingleSiteMeasure a) 1 ζ =
      ((2 * a : ℂ))⁻¹ * Complex.log (((a : ℂ) - ζ) / (-(a : ℂ) - ζ)) := by
  rw [singleSiteTransform_uniformSingleSiteMeasure_eq_intervalIntegral ha 1 ζ]
  have hsub_im (t : ℝ) : ((t : ℂ) - ζ).im < 0 := by simp [hζ]
  have hsub_ne (t : ℝ) : (t : ℂ) - ζ ≠ 0 := fun h ↦ by
    have := hsub_im t
    simp [h] at this
  have hderiv (t : ℝ) (_ : t ∈ Set.uIcc (-a) a) :
      HasDerivAt (fun s : ℝ ↦ Complex.log ((s : ℂ) - ζ)) (((t : ℂ) - ζ)⁻¹ ^ 1) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) - ζ) 1 t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).sub_const ζ
    have hslit : (t : ℂ) - ζ ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_lt (hsub_im t)))
    have hcomp : HasDerivAt (Complex.log ∘ fun s : ℝ ↦ (s : ℂ) - ζ) (((t : ℂ) - ζ)⁻¹ * 1) t :=
      (Complex.hasDerivAt_log hslit).comp t h1
    rw [mul_one, ← pow_one ((t : ℂ) - ζ)⁻¹] at hcomp
    exact hcomp
  have hint : IntervalIntegrable (fun t : ℝ ↦ ((t : ℂ) - ζ)⁻¹ ^ 1) volume (-a) a := by
    refine Continuous.intervalIntegrable ?_ _ _
    fun_prop (disch := exact hsub_ne)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Complex.ofReal_neg]
  congr 1
  exact complex_log_sub_log_of_im_neg (hsub_im a) (by simpa using hsub_im (-a))

/-- Explicit formula for $s_k(\zeta)$ ($k \ge 2$) away from $[-a, a]$:
$$s_k(\zeta) = \frac{1}{2a(k - 1)}\left\{\frac{1}{(-a - \zeta)^{k-1}} -
\frac{1}{(a - \zeta)^{k-1}}\right\}$$
(`BetheLatticeDSarXiv.tex`, Section 7). -/
theorem singleSiteTransform_uniformSingleSiteMeasure_of_two_le
    {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 2 ≤ k) {ζ : ℂ}
    (hζ : ζ ∉ ((↑) '' Set.Icc (-a) a : Set ℂ)) :
    singleSiteTransform (uniformSingleSiteMeasure a) k ζ =
      ((2 * a * (k - 1) : ℂ))⁻¹ *
        (((-(a : ℂ) - ζ) ^ (k - 1))⁻¹ - (((a : ℂ) - ζ) ^ (k - 1))⁻¹) := by
  rw [singleSiteTransform_uniformSingleSiteMeasure_eq_intervalIntegral ha k ζ]
  have hk_sub_ne : (k - 1 : ℂ) ≠ 0 := by
    have h1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hne_on_Icc : ∀ t ∈ Set.uIcc (-a) a, (t : ℂ) - ζ ≠ 0 := by
    intro t ht hzero
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact hζ ⟨t, ht, sub_eq_zero.mp hzero⟩
  have hderiv : ∀ t ∈ Set.uIcc (-a) a,
      HasDerivAt (fun s : ℝ ↦ -(((k - 1 : ℂ))⁻¹ * (((s : ℂ) - ζ)⁻¹ ^ (k - 1))))
        (((t : ℂ) - ζ)⁻¹ ^ k) t := by
    intro t ht
    have hne := hne_on_Icc t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) - ζ) 1 t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).sub_const ζ
    have h2 : HasDerivAt (fun s : ℝ ↦ ((s : ℂ) - ζ)⁻¹) (-(((t : ℂ) - ζ)⁻¹ ^ 2)) t := by
      convert h1.inv hne using 1
      field_simp [hne]
    have h3 : HasDerivAt (fun s : ℝ ↦ ((s : ℂ) - ζ)⁻¹ ^ (k - 1))
        (((k - 1 : ℂ)) * (((t : ℂ) - ζ)⁻¹ ^ (k - 2)) * (-(((t : ℂ) - ζ)⁻¹ ^ 2))) t := by
      have hp := h2.pow (k - 1)
      have hcast : (((k - 1 : ℕ) : ℂ)) = (k - 1 : ℂ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      rwa [hcast] at hp
    have h4 := (h3.const_mul ((k - 1 : ℂ))⁻¹).neg
    have hpow : ((t : ℂ) - ζ)⁻¹ ^ (k - 2) * ((t : ℂ) - ζ)⁻¹ ^ 2 = ((t : ℂ) - ζ)⁻¹ ^ k := by
      rw [← pow_add]
      congr 1
      omega
    have hval : -(((k - 1 : ℂ))⁻¹ * ((k - 1 : ℂ) * (((t : ℂ) - ζ)⁻¹ ^ (k - 2)) *
        (-(((t : ℂ) - ζ)⁻¹ ^ 2)))) = ((t : ℂ) - ζ)⁻¹ ^ k := by
      calc -(((k - 1 : ℂ))⁻¹ * ((k - 1 : ℂ) * (((t : ℂ) - ζ)⁻¹ ^ (k - 2)) *
              (-(((t : ℂ) - ζ)⁻¹ ^ 2))))
          = (((k - 1 : ℂ))⁻¹ * (k - 1 : ℂ)) *
              (((t : ℂ) - ζ)⁻¹ ^ (k - 2) * ((t : ℂ) - ζ)⁻¹ ^ 2) := by ring
        _ = ((t : ℂ) - ζ)⁻¹ ^ k := by rw [inv_mul_cancel₀ hk_sub_ne, one_mul, hpow]
    rwa [hval] at h4
  have hint : IntervalIntegrable (fun t : ℝ ↦ ((t : ℂ) - ζ)⁻¹ ^ k) volume (-a) a := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith)]
    refine ContinuousOn.pow (ContinuousOn.inv₀
      (Complex.continuous_ofReal.continuousOn.sub continuousOn_const) fun t ht ↦ ?_) k
    exact hne_on_Icc t (by rwa [Set.uIcc_of_le (by linarith)])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Complex.ofReal_neg]
  have h_alg :
      (-(((k - 1 : ℂ))⁻¹ * (((a : ℂ) - ζ)⁻¹ ^ (k - 1)))) -
        (-(((k - 1 : ℂ))⁻¹ * (((-(a : ℂ) - ζ)⁻¹ ^ (k - 1))))) =
      ((k - 1 : ℂ))⁻¹ * (((-(a : ℂ) - ζ) ^ (k - 1))⁻¹ - (((a : ℂ) - ζ) ^ (k - 1))⁻¹) := by
    rw [inv_pow, inv_pow]
    ring
  rw [h_alg, ← mul_assoc, ← mul_inv]

/-- Explicit formula for $s_k(\zeta)$ ($k \ge 2$) on the upper half-plane
$\mathrm{Im}\,\zeta > 0$. -/
theorem singleSiteTransform_uniformSingleSiteMeasure_of_two_le_of_im_pos
    {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 2 ≤ k) {ζ : ℂ} (hζ : 0 < ζ.im) :
    singleSiteTransform (uniformSingleSiteMeasure a) k ζ =
      ((2 * a * (k - 1) : ℂ))⁻¹ *
        (((-(a : ℂ) - ζ) ^ (k - 1))⁻¹ - (((a : ℂ) - ζ) ^ (k - 1))⁻¹) := by
  refine singleSiteTransform_uniformSingleSiteMeasure_of_two_le ha hk ?_
  rintro ⟨t, _, rfl⟩
  simp at hζ

/-- Explicit formula for $s_2(\zeta)$ away from $[-a, a]$:
$$s_2(\zeta) = -\frac{1}{a^2 - \zeta^2}$$
(`BetheLatticeDSarXiv.tex`, Section 7). -/
theorem singleSiteTransform_uniformSingleSiteMeasure_two
    {a : ℝ} (ha : 0 < a) {ζ : ℂ} (hζ : ζ ∉ ((↑) '' Set.Icc (-a) a : Set ℂ)) :
    singleSiteTransform (uniformSingleSiteMeasure a) 2 ζ =
      -(((a : ℂ) ^ 2 - ζ ^ 2)⁻¹) := by
  rw [singleSiteTransform_uniformSingleSiteMeasure_of_two_le ha (le_refl 2) hζ]
  have hne1 : -(a : ℂ) - ζ ≠ 0 := fun h ↦
    hζ ⟨-a, ⟨le_rfl, by linarith⟩, by push_cast; exact sub_eq_zero.mp h⟩
  have hne2 : (a : ℂ) - ζ ≠ 0 := fun h ↦
    hζ ⟨a, ⟨by linarith, le_rfl⟩, sub_eq_zero.mp h⟩
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hne4 : (a : ℂ) ^ 2 - ζ ^ 2 ≠ 0 := by
    have hfac : (a : ℂ) ^ 2 - ζ ^ 2 = -((-(a : ℂ) - ζ) * ((a : ℂ) - ζ)) := by ring
    rw [hfac]
    exact neg_ne_zero.mpr (mul_ne_zero hne1 hne2)
  have h1 : ((-(a : ℂ) - ζ) ^ 1)⁻¹ - (((a : ℂ) - ζ) ^ 1)⁻¹ =
      (2 * (a : ℂ)) / (-((a : ℂ) ^ 2 - ζ ^ 2)) := by
    rw [pow_one, pow_one, inv_sub_inv hne1 hne2]
    congr 1 <;> ring
  simp only [Nat.cast_ofNat]
  rw [h1]
  field_simp [ha_ne, hne4]
  norm_num

/-- Explicit formula for $s_2(\zeta)$ on the upper half-plane $\mathrm{Im}\,\zeta > 0$. -/
theorem singleSiteTransform_uniformSingleSiteMeasure_two_of_im_pos
    {a : ℝ} (ha : 0 < a) {ζ : ℂ} (hζ : 0 < ζ.im) :
    singleSiteTransform (uniformSingleSiteMeasure a) 2 ζ =
      -(((a : ℂ) ^ 2 - ζ ^ 2)⁻¹) := by
  refine singleSiteTransform_uniformSingleSiteMeasure_two ha ?_
  rintro ⟨t, _, rfl⟩
  simp at hζ

private lemma tendsto_uniform_log_ratio_upper {a ξ : ℝ} (ha : 0 < a) (hξ : ξ ∈ Set.Ioo (-a) a) :
    Tendsto
      (fun y : ℝ ↦
        Complex.log (((a : ℂ) - ((ξ : ℂ) + (y : ℂ) * Complex.I)) /
          (-(a : ℂ) - ((ξ : ℂ) + (y : ℂ) * Complex.I))))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((Real.log ((a - ξ) / (a + ξ)) : ℂ) + (Real.pi : ℂ) * Complex.I)) := by
  let w : ℝ → ℂ := fun y ↦
    ((a : ℂ) - ((ξ : ℂ) + (y : ℂ) * Complex.I)) / (-(a : ℂ) - ((ξ : ℂ) + (y : ℂ) * Complex.I))
  let w₀ : ℂ := -(((a - ξ) / (a + ξ) : ℝ) : ℂ)
  have hu : 0 < a - ξ := sub_pos.mpr hξ.2
  have hv : 0 < a + ξ := by linarith [hξ.1]
  have hw₀_ne : -(a : ℂ) - (ξ : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hw_tendsto : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 w₀) := by
    have hcont : ContinuousAt w 0 := by
      refine ContinuousAt.div ?_ ?_ (by simpa using hw₀_ne)
      · fun_prop
      · fun_prop
    have hw_zero : w 0 = w₀ := by
      simp only [w, w₀, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_div,
        Complex.ofReal_sub, Complex.ofReal_add]
      have hv_c : (a : ℂ) + (ξ : ℂ) ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith
      field_simp [hw₀_ne, hv_c]
      ring
    rw [← hw_zero]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hw_im_nonneg : ∀ y ∈ Set.Ioi (0 : ℝ), 0 ≤ (w y).im := by
    intro y hy
    have hy0 : 0 < y := hy
    have hden_pos : 0 < (a + ξ) ^ 2 + y ^ 2 := by positivity
    have hden_ne : (-(a : ℂ) - ((ξ : ℂ) + (y : ℂ) * Complex.I)) ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      simp at him
      linarith
    have hconj_ne : (-((a + ξ : ℝ) : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      simp at him
      linarith
    have hnum_eq : (a : ℂ) - ((ξ : ℂ) + (y : ℂ) * Complex.I) =
        (((a - ξ : ℝ) : ℂ) - (y : ℂ) * Complex.I) := by push_cast; ring
    have hden_eq : -(a : ℂ) - ((ξ : ℂ) + (y : ℂ) * Complex.I) =
        (-((a + ξ : ℝ) : ℂ) - (y : ℂ) * Complex.I) := by push_cast; ring
    have hden_mul : (-((a + ξ : ℝ) : ℂ) - (y : ℂ) * Complex.I) *
        (-((a + ξ : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        (((a + ξ) ^ 2 + y ^ 2 : ℝ) : ℂ) := by
      calc (-((a + ξ : ℝ) : ℂ) - (y : ℂ) * Complex.I) *
              (-((a + ξ : ℝ) : ℂ) + (y : ℂ) * Complex.I)
          = (-((a + ξ : ℝ) : ℂ)) ^ 2 - (y : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = (-((a + ξ : ℝ) : ℂ)) ^ 2 - (y : ℂ) ^ 2 * (-1) := by rw [Complex.I_sq]
        _ = (((a + ξ) ^ 2 + y ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hnum_mul : (((a - ξ : ℝ) : ℂ) - (y : ℂ) * Complex.I) *
        (-((a + ξ : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        (((-((a - ξ) * (a + ξ)) + y ^ 2 : ℝ) : ℂ) + (((2 * a * y : ℝ) : ℂ)) * Complex.I) := by
      calc (((a - ξ : ℝ) : ℂ) - (y : ℂ) * Complex.I) *
              (-((a + ξ : ℝ) : ℂ) + (y : ℂ) * Complex.I)
          = -(((a - ξ : ℝ) : ℂ) * ((a + ξ : ℝ) : ℂ)) - (y : ℂ) ^ 2 * Complex.I ^ 2 +
              (((a - ξ : ℝ) : ℂ) + ((a + ξ : ℝ) : ℂ)) * (y : ℂ) * Complex.I := by ring
        _ = -(((a - ξ : ℝ) : ℂ) * ((a + ξ : ℝ) : ℂ)) - (y : ℂ) ^ 2 * (-1) +
              (((a - ξ : ℝ) : ℂ) + ((a + ξ : ℝ) : ℂ)) * (y : ℂ) * Complex.I := by
            rw [Complex.I_sq]
        _ = (((-((a - ξ) * (a + ξ)) + y ^ 2 : ℝ) : ℂ) + (((2 * a * y : ℝ) : ℂ)) * Complex.I) := by
            push_cast; ring
    have h_eq : w y =
        (((-((a - ξ) * (a + ξ)) + y ^ 2 : ℝ) : ℂ) + (((2 * a * y : ℝ) : ℂ)) * Complex.I) /
          (((a + ξ) ^ 2 + y ^ 2 : ℝ) : ℂ) := by
      simp only [w]
      rw [hnum_eq, hden_eq, ← hden_mul, ← hnum_mul, mul_div_mul_right _ _ hconj_ne]
    rw [h_eq, Complex.div_ofReal_im]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_add]
    exact div_nonneg (by positivity) hden_pos.le
  have hw_within : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝[{z : ℂ | 0 ≤ z.im}] w₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within w hw_tendsto
      (eventually_nhdsWithin_of_forall hw_im_nonneg)
  have hw₀_re : w₀.re < 0 := by
    simp only [w₀, Complex.neg_re, Complex.ofReal_re, neg_lt_zero]
    exact div_pos hu hv
  have hw₀_im : w₀.im = 0 := by
    simp only [w₀, Complex.neg_im, Complex.ofReal_im, neg_zero]
  have hlog := (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hw₀_re hw₀_im).comp
    hw_within
  have hnorm : ‖w₀‖ = (a - ξ) / (a + ξ) := by
    simp only [w₀, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos hu hv)]
  rwa [hnorm] at hlog

/-- Boundary value of the analytic continuation of $s_1$ at $\xi \in I = (b_1, b_2)$:
$$s_1(\xi + i0) = \frac{1}{2a}\log\frac{a - \xi}{a + \xi} + \frac{\pi i}{2a}$$
(`BetheLatticeDSarXiv.tex`, Section 7). -/
theorem continuedSingleSiteTransform_uniformSingleSiteMeasure_one_real
    {a b₁ b₂ δ₀ ξ : ℝ} (ha : 0 < a) (hb : b₁ < b₂) (hδ₀ : 0 < δ₀)
    (hleft : -a < b₁ - δ₀) (hright : b₂ + δ₀ < a) (hξ : ξ ∈ Set.Ioo b₁ b₂) :
    continuedSingleSiteTransform (uniformSingleSiteMeasure a) b₁ b₂ δ₀
      (fun _ ↦ ((2 * a : ℂ))⁻¹) 1 (ξ : ℂ) =
      ((2 * a : ℂ))⁻¹ * (Real.log ((a - ξ) / (a + ξ)) : ℂ) +
        (Real.pi : ℂ) * Complex.I / (2 * a : ℂ) := by
  have hρ := hasLocalAnalyticDensity_uniformSingleSiteMeasure ha hb hδ₀ hleft hright
  have := isProbabilityMeasure_uniformSingleSiteMeasure ha
  have hδ : 0 < δ₀ / 2 := half_pos hδ₀
  have hξ_nbhd : (ξ : ℂ) ∈ complexNbhd b₁ b₂ (δ₀ / 2) :=
    mem_complexNbhd_of_mem_Isharp hb hδ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hcont : ContinuousAt
      (continuedSingleSiteTransform (uniformSingleSiteMeasure a) b₁ b₂ δ₀
        (fun _ ↦ ((2 * a : ℂ))⁻¹) 1) (ξ : ℂ) :=
    ((differentiableOn_continuedSingleSiteTransform hρ
      (half_lt_self hδ₀) 1).continuousOn).continuousAt
      ((isOpen_complexNbhd b₁ b₂ (δ₀ / 2)).mem_nhds hξ_nbhd)
  have hpath : Tendsto (fun y : ℝ ↦ (ξ : ℂ) + (y : ℂ) * Complex.I)
      (𝓝[>] (0 : ℝ)) (𝓝 (ξ : ℂ)) := by
    have hc : Continuous (fun y : ℝ ↦ (ξ : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim_lhs : Tendsto
      (fun y : ℝ ↦ continuedSingleSiteTransform (uniformSingleSiteMeasure a) b₁ b₂ δ₀
        (fun _ ↦ ((2 * a : ℂ))⁻¹) 1 ((ξ : ℂ) + (y : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ))
      (𝓝 (continuedSingleSiteTransform (uniformSingleSiteMeasure a) b₁ b₂ δ₀
        (fun _ ↦ ((2 * a : ℂ))⁻¹) 1 (ξ : ℂ))) :=
    hcont.tendsto.comp hpath
  have hξ_Ioo : ξ ∈ Set.Ioo (-a) a := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hlim_rhs : Tendsto
      (fun y : ℝ ↦ ((2 * a : ℂ))⁻¹ *
        Complex.log (((a : ℂ) - ((ξ : ℂ) + (y : ℂ) * Complex.I)) /
          (-(a : ℂ) - ((ξ : ℂ) + (y : ℂ) * Complex.I))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (((2 * a : ℂ))⁻¹ *
        ((Real.log ((a - ξ) / (a + ξ)) : ℂ) + (Real.pi : ℂ) * Complex.I))) :=
    tendsto_const_nhds.mul (tendsto_uniform_log_ratio_upper ha hξ_Ioo)
  have hev : (fun y : ℝ ↦ continuedSingleSiteTransform (uniformSingleSiteMeasure a) b₁ b₂ δ₀
        (fun _ ↦ ((2 * a : ℂ))⁻¹) 1 ((ξ : ℂ) + (y : ℂ) * Complex.I)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun y : ℝ ↦ ((2 * a : ℂ))⁻¹ *
        Complex.log (((a : ℂ) - ((ξ : ℂ) + (y : ℂ) * Complex.I)) /
          (-(a : ℂ) - ((ξ : ℂ) + (y : ℂ) * Complex.I)))) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have him : 0 < ((ξ : ℂ) + (y : ℂ) * Complex.I).im := by
      simpa using (show (0 : ℝ) < y from hy)
    rw [continuedSingleSiteTransform_eq_of_im_pos hρ 1 him,
      singleSiteTransform_uniformSingleSiteMeasure_one ha him]
  rw [tendsto_nhds_unique (hlim_lhs.congr' hev) hlim_rhs, mul_add]
  congr 1
  ring

/-- Leading density of states coefficient
$a_0(\xi) = \pi^{-1}\mathrm{Im}\,s_1(\xi + i0) = (2a)^{-1}$ for $\xi \in I = (b_1, b_2)$
(`BetheLatticeDSarXiv.tex`, Section 7). -/
theorem im_continuedSingleSiteTransform_uniformSingleSiteMeasure_one_real
    {a b₁ b₂ δ₀ ξ : ℝ} (ha : 0 < a) (hb : b₁ < b₂) (hδ₀ : 0 < δ₀)
    (hleft : -a < b₁ - δ₀) (hright : b₂ + δ₀ < a) (hξ : ξ ∈ Set.Ioo b₁ b₂) :
    (Real.pi)⁻¹ *
      (continuedSingleSiteTransform (uniformSingleSiteMeasure a) b₁ b₂ δ₀
        (fun _ ↦ ((2 * a : ℂ))⁻¹) 1 (ξ : ℂ)).im = (2 * a)⁻¹ := by
  rw [continuedSingleSiteTransform_uniformSingleSiteMeasure_one_real ha hb hδ₀ hleft hright hξ]
  have hval : ((2 * a : ℂ))⁻¹ = (((2 * a)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [hval, Complex.add_im, ← Complex.ofReal_mul, Complex.ofReal_im, zero_add]
  have hdiv : (Real.pi : ℂ) * Complex.I / (((2 * a : ℝ) : ℂ)) =
      (((Real.pi / (2 * a) : ℝ) : ℂ)) * Complex.I := by
    push_cast
    ring
  have hcast : (2 * a : ℂ) = ((2 * a : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, hdiv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero, div_eq_inv_mul]
  calc Real.pi⁻¹ * ((2 * a)⁻¹ * Real.pi) = (Real.pi⁻¹ * Real.pi) * (2 * a)⁻¹ := by ring
    _ = (2 * a)⁻¹ := by rw [inv_mul_cancel₀ Real.pi_ne_zero, one_mul]

end ExplicitTransforms

end Papers.arxiv_2605_00478
