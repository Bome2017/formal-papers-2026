module

/- Source paper attribution (adapted work):
Author: Abhishek Pandey
Title: A complete classification of isometries of quasihyperbolic domains
Source: arXiv:2611.24282 (v1), https://arxiv.org/abs/2611.24282v1
Copyright © 2026 Abhishek Pandey (retained under CC BY 4.0)
License: CC BY 4.0 — https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Adaptation: AI-generated Lean 4 formalization adapted from the source preprint.
Provided as-is without warranties (CC BY 4.0 Sec. 5); no author endorsement is implied.
-/

public import PaperLib.Analysis.GromovHyperbolicDomains.QuasihyperbolicSpace
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Geometry.Euclidean.Inversion.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Spiral Domains, Planar Reflection, Similarities, Möbius Maps, and Converse Isometries

Geometric domains, mappings, and rigidity notions for quasihyperbolic isometries between proper
planar domains (`arXiv_QH-isometries.tex`, `arXiv:2611.24282v1`):

- `domainConj`, `boundaryDist_domainConj`: planar reflection $D^* = \{\overline{z} : z \in D\}$.
- `spiralStrip`, `spiralDomain`, `frontier_spiralDomain`, `spiralDomain_two_pi`, `spiralLog`,
  `spiralParam`, `spiralPower`, `bijOn_spiralPower`, `boundaryDist_spiralPower`: spiral strips
  $U_{\sigma,\theta,\alpha}$, spiral sectors
  $D_{\sigma,\theta,\alpha} = \exp(U_{\sigma,\theta,\alpha})$,
  boundaries (`eq:spiral-boundary`), slit planes (`eq:spiral-slit`), holomorphic logarithm
  $L_{\sigma,\theta,\alpha}$, and complex powers
  $F(z) = \exp(\lambda_\sigma L_{\sigma,\theta,\alpha}(z))$
  (`ex:main-example`, `eq:strip-reflection`, `eq:power-similarity`, `eq:reflected-scaling`,
  `eq:converse-density`).
- `IsEuclideanSimilarity`, `IsEuclideanSimilarityOn`, `isEuclideanSimilarity_complex_iff`,
  `IsMobiusMapOn`, `isMobiusMapOn_complex_iff`, `IsQuasihyperbolicIsometry`,
  `HasSimilarityRigidity`, `HasMobiusRigidity`, `IsSelfSimilarRigid`, `IsSelfMobiusRigid`:
  rigidity definitions (`def:similarity-rigidity`) and planar complex characterizations.
- `isQuasihyperbolicIsometry_of_similarity`, `isQuasihyperbolicIsometry_affine_complex`,
  `isQuasihyperbolicIsometry_conj_affine_complex`,
  `isQuasihyperbolicIsometry_inv_compl_singleton`, `isQuasihyperbolicIsometry_spiralPower`,
  `isQuasihyperbolicIsometry_reciprocal_sector`: converse quasihyperbolic isometry theorems
  (`ex:main-example`, `thm:main`, `subsec:proof-of-main-result`).

## Formalization Notes

None.
-/

namespace Arxiv261124282

@[expose] public section

open Filter Metric Set Topology
open scoped ComplexConjugate Pointwise

/-! ### 1. Planar reflection (`domainConj`) -/

section PlanarReflection

/-- Complex conjugation reflection $D^* = \{\overline{z} : z \in D\}$ of a planar set
$D \subseteq \mathbb{C}$. -/
def domainConj (D : Set ℂ) : Set ℂ :=
  star '' D

/-- Definitional unfolding of `domainConj`. -/
lemma domainConj_def (D : Set ℂ) : domainConj D = star '' D :=
  rfl

/-- Membership characterization for `domainConj`. -/
@[simp, grind =]
lemma mem_domainConj {D : Set ℂ} {z : ℂ} : z ∈ domainConj D ↔ star z ∈ D := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa only [star_star] using hw
  · intro hz
    exact ⟨star z, hz, star_star z⟩

/-- The reflection `domainConj D` of an open planar set is open. -/
theorem isOpen_domainConj {D : Set ℂ} (hD : IsOpen D) : IsOpen (domainConj D) := by
  have heq : domainConj D = star ⁻¹' D := by
    ext z
    simp
  rw [heq]
  exact hD.preimage continuous_star

/-- The reflection `domainConj D` of a connected planar set is connected. -/
theorem isConnected_domainConj {D : Set ℂ} (hD : IsConnected D) : IsConnected (domainConj D) :=
  hD.image star continuous_star.continuousOn

/-- If `D` has nonempty complement, then `domainConj D` has nonempty complement. -/
theorem domainConj_compl_nonempty {D : Set ℂ} (hne : Dᶜ.Nonempty) :
    (domainConj D)ᶜ.Nonempty := by
  obtain ⟨z, hz⟩ := hne
  exact ⟨star z, by simpa using hz⟩

/-- Boundary distance is invariant under complex conjugation reflection:
$\delta_{D^*}(\overline{z}) = \delta_D(z)$. -/
theorem boundaryDist_domainConj (D : Set ℂ) (z : ℂ) :
    Metric.boundaryDist (domainConj D) (star z) = Metric.boundaryDist D z := by
  have himg : domainConj D = Complex.conjLIE '' D := rfl
  rw [himg]
  exact Metric.boundaryDist_linearIsometry Complex.conjLIE D z

end PlanarReflection

/-! ### 2. Spiral strips, spiral sectors, holomorphic logarithm, and complex powers -/

section SpiralDomains

/-- The open spiral strip
$U_{\sigma,\theta,\alpha} = \{s + i t \in \mathbb{C} : \theta < t - \sigma s < \theta + \alpha\}$.
-/
def spiralStrip (σ θ α : ℝ) : Set ℂ :=
  {w : ℂ | θ < w.im - σ * w.re ∧ w.im - σ * w.re < θ + α}

/-- Definitional unfolding of `spiralStrip`. -/
lemma spiralStrip_def (σ θ α : ℝ) :
    spiralStrip σ θ α = {w : ℂ | θ < w.im - σ * w.re ∧ w.im - σ * w.re < θ + α} :=
  rfl

/-- Membership characterization for `spiralStrip`. -/
@[simp, grind =]
lemma mem_spiralStrip {σ θ α : ℝ} {w : ℂ} :
    w ∈ spiralStrip σ θ α ↔ θ < w.im - σ * w.re ∧ w.im - σ * w.re < θ + α :=
  Iff.rfl

/-- Every spiral strip $U_{\sigma,\theta,\alpha}$ is open in $\mathbb{C}$. -/
theorem isOpen_spiralStrip (σ θ α : ℝ) : IsOpen (spiralStrip σ θ α) := by
  have hcont : Continuous fun w : ℂ ↦ w.im - σ * w.re :=
    Complex.continuous_im.sub (continuous_const.mul Complex.continuous_re)
  exact isOpen_Ioo.preimage hcont

/-- Every spiral strip $U_{\sigma,\theta,\alpha}$ is convex over $\mathbb{R}$. -/
theorem convex_spiralStrip (σ θ α : ℝ) : Convex ℝ (spiralStrip σ θ α) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_spiralStrip, Complex.add_im, Complex.add_re, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero] at hx hy ⊢
  have hlin : a * x.im + b * y.im - σ * (a * x.re + b * y.re) =
      a * (x.im - σ * x.re) + b * (y.im - σ * y.re) := by ring
  rw [hlin]
  constructor
  · have h1 : a * θ ≤ a * (x.im - σ * x.re) := mul_le_mul_of_nonneg_left hx.1.le ha
    have h2 : b * θ ≤ b * (y.im - σ * y.re) := mul_le_mul_of_nonneg_left hy.1.le hb
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      linarith [hy.1]
    · have h1' : a * θ < a * (x.im - σ * x.re) := mul_lt_mul_of_pos_left hx.1 ha_pos
      linarith [show (a + b) * θ = θ by rw [hab, one_mul]]
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      linarith [hy.2]
    · have h1' : a * (x.im - σ * x.re) < a * (θ + α) := mul_lt_mul_of_pos_left hx.2 ha_pos
      have h2 : b * (y.im - σ * y.re) ≤ b * (θ + α) := mul_le_mul_of_nonneg_left hy.2.le hb
      linarith [show (a + b) * (θ + α) = θ + α by rw [hab, one_mul]]

/-- When $\alpha > 0$, the spiral strip $U_{\sigma,\theta,\alpha}$ is nonempty. -/
theorem nonempty_spiralStrip {σ θ α : ℝ} (hα : 0 < α) : (spiralStrip σ θ α).Nonempty := by
  refine ⟨((θ + α / 2 : ℝ) : ℂ) * Complex.I, ?_⟩
  simp only [mem_spiralStrip, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.mul_im]
  constructor <;> linarith

/-- When $\alpha > 0$, the spiral strip $U_{\sigma,\theta,\alpha}$ is connected. -/
theorem isConnected_spiralStrip {σ θ α : ℝ} (hα : 0 < α) : IsConnected (spiralStrip σ θ α) :=
  ⟨nonempty_spiralStrip hα, (convex_spiralStrip σ θ α).isPreconnected⟩

/-- Every spiral strip $U_{\sigma,\theta,\alpha}$ has nonempty complement in $\mathbb{C}$. -/
theorem spiralStrip_compl_nonempty (σ θ α : ℝ) : (spiralStrip σ θ α)ᶜ.Nonempty := by
  refine ⟨(θ : ℂ) * Complex.I, ?_⟩
  simp

/-- The spiral sector (or ordinary sector when $\sigma = 0$)
$D_{\sigma,\theta,\alpha} = \exp(U_{\sigma,\theta,\alpha})$. -/
noncomputable def spiralDomain (σ θ α : ℝ) : Set ℂ :=
  Complex.exp '' spiralStrip σ θ α

/-- Definitional unfolding of `spiralDomain`. -/
lemma spiralDomain_def (σ θ α : ℝ) :
    spiralDomain σ θ α = Complex.exp '' spiralStrip σ θ α :=
  rfl

/-- Membership characterization for `spiralDomain`. -/
lemma mem_spiralDomain {σ θ α : ℝ} {z : ℂ} :
    z ∈ spiralDomain σ θ α ↔ ∃ w ∈ spiralStrip σ θ α, Complex.exp w = z :=
  Iff.rfl

/-- For $0 < \alpha \le 2\pi$, `Complex.exp` is injective on $U_{\sigma,\theta,\alpha}$. -/
theorem injOn_exp_spiralStrip {σ θ α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2 * Real.pi) :
    Set.InjOn Complex.exp (spiralStrip σ θ α) := by
  intro w₁ hw₁ w₂ hw₂ heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have hre : w₁.re = w₂.re := by
    have := congr_arg Complex.re hk
    simpa [Complex.mul_re] using this
  have him : w₁.im = w₂.im + 2 * Real.pi * k := by
    have h0 : w₁.im = w₂.im + (k : ℝ) * (2 * Real.pi) := by
      simpa [Complex.mul_im] using congr_arg Complex.im hk
    linarith
  have hdiff : (w₁.im - σ * w₁.re) - (w₂.im - σ * w₂.re) = 2 * Real.pi * k := by
    rw [hre, him]
    ring
  have hlt1 : 2 * Real.pi * (k : ℝ) < 2 * Real.pi := by
    have : (w₁.im - σ * w₁.re) - (w₂.im - σ * w₂.re) < α := by
      linarith [hw₁.2, hw₂.1]
    linarith
  have hlt2 : -(2 * Real.pi) < 2 * Real.pi * (k : ℝ) := by
    have : -α < (w₁.im - σ * w₁.re) - (w₂.im - σ * w₂.re) := by
      linarith [hw₁.1, hw₂.2]
    linarith
  have hk_lt : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have hk_lt' : k < 1 := by exact_mod_cast hk_lt
    have hk_gt' : -1 < k := by exact_mod_cast hk_gt
    omega
  simpa [hk0] using hk

private lemma mem_slitPlane_div_of_ball {z ζ : ℂ} (hz : z ≠ 0) (hζ : ζ ∈ Metric.ball z ‖z‖) :
    ζ / z ∈ Complex.slitPlane := by
  refine Or.inl ?_
  have hnorm : ‖ζ / z - 1‖ < 1 := by
    rw [show ζ / z - 1 = (ζ - z) / z by field_simp, norm_div, div_lt_one (norm_pos_iff.mpr hz)]
    simpa [Metric.mem_ball, dist_eq_norm] using hζ
  have hre : 1 - (ζ / z).re ≤ ‖ζ / z - 1‖ := by
    calc 1 - (ζ / z).re = (1 - ζ / z).re := by simp
      _ ≤ |(1 - ζ / z).re| := le_abs_self _
      _ ≤ ‖1 - ζ / z‖ := Complex.abs_re_le_norm _
      _ = ‖ζ / z - 1‖ := norm_sub_rev _ _
  linarith

/-- Every spiral domain $D_{\sigma,\theta,\alpha}$ is open in $\mathbb{C}$. -/
theorem isOpen_spiralDomain (σ θ α : ℝ) : IsOpen (spiralDomain σ θ α) := by
  rw [Metric.isOpen_iff]
  rintro z ⟨w, hw, rfl⟩
  let z₀ : ℂ := Complex.exp w
  have hz₀ : z₀ ≠ 0 := Complex.exp_ne_zero w
  let g : ℂ → ℂ := fun ζ ↦ w + Complex.log (ζ / z₀)
  have hg_cont : ContinuousAt g z₀ := by
    refine continuousAt_const.add ?_
    have hlog : ContinuousAt Complex.log (z₀ / z₀) := by
      rw [div_self hz₀]
      exact (Complex.hasDerivAt_log Complex.one_mem_slitPlane).continuousAt
    have hdiv : ContinuousAt (fun ζ : ℂ ↦ ζ / z₀) z₀ :=
      (continuous_id.div_const z₀).continuousAt
    exact ContinuousAt.comp (g := Complex.log) hlog hdiv
  have hgz : g z₀ ∈ spiralStrip σ θ α := by
    simpa [g, hz₀] using hw
  have hev : ∀ᶠ ζ in 𝓝 z₀, g ζ ∈ spiralStrip σ θ α ∧ ζ ∈ Metric.ball z₀ ‖z₀‖ :=
    (hg_cont.eventually_mem ((isOpen_spiralStrip σ θ α).mem_nhds hgz)).and
      (Metric.ball_mem_nhds z₀ (norm_pos_iff.mpr hz₀))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨r, hr, fun ζ hζ ↦ ?_⟩
  obtain ⟨hstrip, hball_z⟩ := hball ζ hζ
  refine ⟨g ζ, hstrip, ?_⟩
  have hdiv_ne : ζ / z₀ ≠ 0 := Complex.slitPlane_ne_zero (mem_slitPlane_div_of_ball hz₀ hball_z)
  simp only [g, Complex.exp_add, Complex.exp_log hdiv_ne]
  change z₀ * (ζ / z₀) = ζ
  exact mul_div_cancel₀ ζ hz₀

/-- When $\alpha > 0$, the spiral domain $D_{\sigma,\theta,\alpha}$ is connected. -/
theorem isConnected_spiralDomain {σ θ α : ℝ} (hα : 0 < α) :
    IsConnected (spiralDomain σ θ α) :=
  (isConnected_spiralStrip hα).image Complex.exp Complex.continuous_exp.continuousOn

/-- $0$ never belongs to $D_{\sigma,\theta,\alpha}$. -/
theorem zero_notMem_spiralDomain (σ θ α : ℝ) : (0 : ℂ) ∉ spiralDomain σ θ α := by
  rintro ⟨w, _, hw⟩
  exact Complex.exp_ne_zero w hw

/-- Every spiral domain $D_{\sigma,\theta,\alpha}$ has nonempty complement in $\mathbb{C}$. -/
theorem spiralDomain_compl_nonempty (σ θ α : ℝ) : (spiralDomain σ θ α)ᶜ.Nonempty :=
  ⟨0, zero_notMem_spiralDomain σ θ α⟩

private lemma spiral_ray_notMem_spiralDomain {σ θ α : ℝ} (hα2 : α ≤ 2 * Real.pi)
    {β : ℝ} (hβ : β = θ ∨ β = θ + α) (s : ℝ) :
    Complex.exp (((1 + Complex.I * σ) : ℂ) * s + Complex.I * β) ∉ spiralDomain σ θ α := by
  rintro ⟨w, hw, heq⟩
  let w₀ : ℂ := ((1 + Complex.I * σ) : ℂ) * s + Complex.I * β
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have hre : w.re = s := by
    have := congr_arg Complex.re hk
    simpa [w₀, Complex.add_re, Complex.mul_re] using this
  have him : w.im = σ * s + β + 2 * Real.pi * k := by
    have h0 : w.im = σ * s + β + (k : ℝ) * (2 * Real.pi) := by
      simpa [w₀, Complex.add_im, Complex.mul_im] using congr_arg Complex.im hk
    linarith
  have hval : w.im - σ * w.re = β + 2 * Real.pi * k := by
    rw [hre, him]
    ring
  rcases hβ with rfl | rfl
  · have hlt1 : (0 : ℝ) < 2 * Real.pi * k := by linarith [hw.1]
    have hlt2 : 2 * Real.pi * (k : ℝ) < 2 * Real.pi := by linarith [hw.2]
    have hk0 : (0 : ℝ) < k := by nlinarith [Real.pi_pos]
    have hk1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have hk_gt : 0 < k := by exact_mod_cast hk0
    have hk_lt : k < 1 := by exact_mod_cast hk1
    omega
  · have hlt1 : -(2 * Real.pi) < 2 * Real.pi * (k : ℝ) := by linarith [hw.1]
    have hlt2 : 2 * Real.pi * (k : ℝ) < 0 := by linarith [hw.2]
    have hk_gt : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
    have hk_lt : (k : ℝ) < 0 := by nlinarith [Real.pi_pos]
    have hk_gt' : -1 < k := by exact_mod_cast hk_gt
    have hk_lt' : k < 0 := by exact_mod_cast hk_lt
    omega

private lemma spiral_ray_mem_closure {σ θ α : ℝ} (hα : 0 < α)
    {β : ℝ} (hβ : β = θ ∨ β = θ + α) (s : ℝ) :
    Complex.exp (((1 + Complex.I * σ) : ℂ) * s + Complex.I * β) ∈
      closure (spiralDomain σ θ α) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let z₀ : ℂ := Complex.exp (((1 + Complex.I * σ) : ℂ) * s + Complex.I * β)
  have hcont : ContinuousAt Complex.exp (((1 + Complex.I * σ) : ℂ) * s + Complex.I * β) :=
    Complex.continuous_exp.continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let sign : ℝ := if β = θ then 1 else -1
  let η : ℝ := min (α / 2) (δ / 2)
  have hη : 0 < η := lt_min (half_pos hα) (half_pos hδ)
  let w : ℂ := ((1 + Complex.I * σ) : ℂ) * s + Complex.I * (β + sign * η)
  have hdist : dist w (((1 + Complex.I * σ) : ℂ) * s + Complex.I * β) < δ := by
    have hdiff : w - (((1 + Complex.I * σ) : ℂ) * s + Complex.I * β) =
        Complex.I * ((sign * η : ℝ) : ℂ) := by
      simp only [w, Complex.ofReal_mul]
      ring
    rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_mul]
    have hsign : |sign| = 1 := by
      dsimp [sign]
      split_ifs <;> simp
    rw [hsign, one_mul, abs_of_pos hη]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hw_mem : w ∈ spiralStrip σ θ α := by
    have hre : w.re = s := by
      simp [w, Complex.add_re, Complex.mul_re]
    have him : w.im = σ * s + (β + sign * η) := by
      simp [w, Complex.add_im, Complex.mul_im]
    rw [mem_spiralStrip, hre, him]
    have hη_le : η ≤ α / 2 := min_le_left _ _
    rcases hβ with rfl | hβ2
    · have hsgn : sign = 1 := by simp [sign]
      rw [hsgn, one_mul]
      constructor <;> linarith
    · subst hβ2
      by_cases h0 : θ + α = θ
      · linarith
      · have hsgn : sign = -1 := by simp [sign, h0]
        rw [hsgn]
        constructor <;> linarith
  refine ⟨Complex.exp w, ⟨w, hw_mem, rfl⟩, ?_⟩
  rw [dist_comm]
  exact hball hdist

/-- Topological boundary formula for spiral domains (`eq:spiral-boundary`):
$\partial D_{\sigma,\theta,\alpha} = \{0\} \cup \{e^{(1 + i\sigma)s + i\theta} : s \in \mathbb{R}\}
\cup \{e^{(1 + i\sigma)s + i(\theta + \alpha)} : s \in \mathbb{R}\}$. -/
theorem frontier_spiralDomain {σ θ α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2 * Real.pi) :
    frontier (spiralDomain σ θ α) =
      {0} ∪ ((fun s : ℝ ↦ Complex.exp (((1 + Complex.I * σ) : ℂ) * s + Complex.I * θ)) ''
        Set.univ) ∪
      ((fun s : ℝ ↦ Complex.exp (((1 + Complex.I * σ) : ℂ) * s + Complex.I * (θ + α))) ''
        Set.univ) := by
  rw [frontier_eq_closure_inter_closure, (isOpen_spiralDomain σ θ α).isClosed_compl.closure_eq,
    ← Set.sdiff_eq]
  ext z
  simp only [Set.mem_sdiff, mem_union, mem_singleton_iff, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨hz_clos, hz_not⟩
    by_cases hz0 : z = 0
    · exact Or.inl (Or.inl hz0)
    · rw [Metric.mem_closure_iff] at hz_clos
      have hw_seq : ∀ n : ℕ, ∃ w ∈ spiralStrip σ θ α, dist z (Complex.exp w) < 1 / (n + 1 : ℝ) :=
        fun n ↦ by
          obtain ⟨y, hy_mem, hy_dist⟩ := hz_clos (1 / (n + 1 : ℝ)) (by positivity)
          obtain ⟨w, hw, rfl⟩ := hy_mem
          exact ⟨w, hw, hy_dist⟩
      choose w hw_mem hw_dist using hw_seq
      have htend : Tendsto (fun n : ℕ ↦ Complex.exp (w n)) atTop (𝓝 z) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [dist_comm]
        refine (hw_dist n).trans (lt_of_le_of_lt ?_ hN)
        have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
        exact one_div_le_one_div_of_le (by positivity) hle
      have hnorm : Tendsto (fun n : ℕ ↦ ‖Complex.exp (w n)‖) atTop (𝓝 ‖z‖) := htend.norm
      have hre : Tendsto (fun n : ℕ ↦ (w n).re) atTop (𝓝 (Real.log ‖z‖)) := by
        have hlog := (Real.continuousAt_log (norm_ne_zero_iff.mpr hz0)).tendsto.comp hnorm
        simpa [Function.comp_def, Complex.norm_exp] using hlog
      have hmem_icc : ∀ n : ℕ, (w n).im - σ * (w n).re ∈ Icc θ (θ + α) := fun n ↦
        ⟨(hw_mem n).1.le, (hw_mem n).2.le⟩
      obtain ⟨β, hβ_mem, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hmem_icc
      have hre_sub : Tendsto (fun k : ℕ ↦ (w (φ k)).re) atTop (𝓝 (Real.log ‖z‖)) :=
        hre.comp hφ_mono.tendsto_atTop
      let s : ℝ := Real.log ‖z‖
      have him_sub : Tendsto (fun k : ℕ ↦ (w (φ k)).im) atTop (𝓝 (σ * s + β)) := by
        have hmul : Tendsto (fun k : ℕ ↦ σ * (w (φ k)).re) atTop (𝓝 (σ * s)) :=
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ σ) atTop (𝓝 σ)).mul hre_sub
        simpa [sub_add_cancel, add_comm] using hφ_lim.add hmul
      have hw_sub : Tendsto (fun k : ℕ ↦ w (φ k)) atTop
          (𝓝 (((1 + Complex.I * σ) : ℂ) * s + Complex.I * β)) := by
        have h1 : Tendsto (fun k : ℕ ↦ ((w (φ k)).re : ℂ)) atTop (𝓝 (s : ℂ)) :=
          Complex.continuous_ofReal.continuousAt.tendsto.comp hre_sub
        have h2 : Tendsto (fun k : ℕ ↦ Complex.I * ((w (φ k)).im : ℂ)) atTop
            (𝓝 (Complex.I * ((σ * s + β : ℝ) : ℂ))) :=
          tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp him_sub)
        have hsum := h1.add h2
        have hfn : (fun k : ℕ ↦ ((w (φ k)).re : ℂ) + Complex.I * ((w (φ k)).im : ℂ)) =
            fun k : ℕ ↦ w (φ k) := by
          ext k
          simpa [mul_comm] using Complex.re_add_im (w (φ k))
        have hlim : (s : ℂ) + Complex.I * ((σ * s + β : ℝ) : ℂ) =
            ((1 + Complex.I * σ) : ℂ) * s + Complex.I * β := by
          simp only [Complex.ofReal_add, Complex.ofReal_mul]
          ring
        rwa [hfn, hlim] at hsum
      have hexp_sub : Complex.exp (((1 + Complex.I * σ) : ℂ) * s + Complex.I * β) = z :=
        tendsto_nhds_unique (Complex.continuous_exp.continuousAt.tendsto.comp hw_sub)
          (htend.comp hφ_mono.tendsto_atTop)
      rcases eq_or_lt_of_le hβ_mem.1 with hleft | hlt1
      · rw [← hleft] at hexp_sub
        exact Or.inl (Or.inr ⟨s, hexp_sub⟩)
      · rcases eq_or_lt_of_le hβ_mem.2 with hright | hlt2
        · rw [hright] at hexp_sub
          exact Or.inr ⟨s, by simpa using hexp_sub⟩
        · exfalso
          apply hz_not
          refine ⟨((1 + Complex.I * σ) : ℂ) * s + Complex.I * β, ?_, hexp_sub⟩
          simp [mem_spiralStrip, hlt1, hlt2]
  · rintro ((rfl | ⟨s, rfl⟩) | ⟨s, rfl⟩)
    · refine ⟨?_, zero_notMem_spiralDomain σ θ α⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      let w : ℂ := (-((N + 1 : ℕ) : ℝ) : ℂ) +
        Complex.I * ((θ + α / 2 - σ * ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ)
      have hw_mem : w ∈ spiralStrip σ θ α := by
        simp only [w, mem_spiralStrip, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero,
          sub_zero, add_zero, Complex.add_im, Complex.neg_im, Complex.mul_im, one_mul, zero_add]
        constructor <;> linarith
      refine ⟨Complex.exp w, ⟨w, hw_mem, rfl⟩, ?_⟩
      rw [dist_zero_left, Complex.norm_exp]
      simp only [w, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
      have hexp_lt : Real.exp (-((N + 1 : ℕ) : ℝ)) < 1 / (N + 1 : ℝ) := by
        rw [Real.exp_neg]
        have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have h1 : (N : ℝ) + 1 < Real.exp ((N : ℝ) + 1) := by
          linarith [Real.add_one_lt_exp (by linarith : (N : ℝ) + 1 ≠ 0)]
        simpa [one_div] using (inv_lt_inv₀ (Real.exp_pos _) hpos).mpr h1
      exact hexp_lt.trans (by simpa using hN)
    · exact ⟨spiral_ray_mem_closure hα (Or.inl rfl) s,
        spiral_ray_notMem_spiralDomain hα2 (Or.inl rfl) s⟩
    · refine ⟨by simpa using spiral_ray_mem_closure hα (β := θ + α) (Or.inr rfl) s,
        by simpa using spiral_ray_notMem_spiralDomain hα2 (β := θ + α) (Or.inr rfl) s⟩

/-- Slit-plane characterization for $\alpha = 2\pi$ (`eq:spiral-slit`):
$D_{\sigma,\theta,2\pi} = \mathbb{C} \setminus (\{0\} \cup \{e^{(1+i\sigma)s + i\theta} :
s \in \mathbb{R}\})$. -/
theorem spiralDomain_two_pi (σ θ : ℝ) :
    spiralDomain σ θ (2 * Real.pi) =
      ({0} ∪ ((fun s : ℝ ↦ Complex.exp (((1 + Complex.I * σ) : ℂ) * s + Complex.I * θ)) ''
        Set.univ))ᶜ := by
  ext z
  simp only [mem_compl_iff, mem_union, mem_singleton_iff, mem_image, mem_univ, true_and, not_or,
    not_exists]
  constructor
  · intro hz
    refine ⟨fun hz0 ↦ zero_notMem_spiralDomain σ θ (2 * Real.pi) (hz0 ▸ hz), fun s hs ↦ ?_⟩
    exact spiral_ray_notMem_spiralDomain (le_refl (2 * Real.pi)) (Or.inl rfl) s (hs ▸ hz)
  · rintro ⟨hz0, hnot⟩
    let s : ℝ := Real.log ‖z‖
    let base : ℂ := ((1 + Complex.I * σ) : ℂ) * s + Complex.I * θ
    let ζ : ℂ := z * Complex.exp (-base)
    have hζ_norm : ‖ζ‖ = 1 := by
      have hre : (-base).re = -s := by
        simp [base, Complex.add_re, Complex.mul_re]
      rw [norm_mul, Complex.norm_exp, hre, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr hz0)]
      exact mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz0)
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      apply hnot s
      calc Complex.exp base = 1 * Complex.exp base := (one_mul _).symm
        _ = (z * Complex.exp (-base)) * Complex.exp base := by rw [← h1]
        _ = z := by rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have hζ_ne0 : ζ ≠ 0 := by
      intro h0
      have : ‖ζ‖ = 0 := by simp [h0]
      linarith
    have harg_ne0 : Complex.arg ζ ≠ 0 := by
      intro harg
      have hre_nonneg : 0 ≤ ζ.re := (Complex.arg_eq_zero_iff.mp harg).1
      have him0 : ζ.im = 0 := (Complex.arg_eq_zero_iff.mp harg).2
      have hre1 : ζ.re = 1 := by
        have hnsq : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
        rw [hζ_norm, him0] at hnsq
        nlinarith
      exact hζ_ne1 (Complex.ext hre1 him0)
    let φ : ℝ := if 0 < Complex.arg ζ then Complex.arg ζ else Complex.arg ζ + 2 * Real.pi
    have hφ_mem : φ ∈ Ioo 0 (2 * Real.pi) := by
      dsimp [φ]
      split_ifs with hpos
      · exact ⟨hpos, (Complex.arg_le_pi ζ).trans_lt (by linarith [Real.pi_pos])⟩
      · have hneg : Complex.arg ζ < 0 := lt_of_le_of_ne (not_lt.mp hpos) harg_ne0
        exact ⟨by linarith [Complex.neg_pi_lt_arg ζ], by linarith⟩
    have hexp_φ : Complex.exp (Complex.I * φ) = ζ := by
      have hpolar : Complex.exp (Complex.arg ζ * Complex.I) = ζ := by
        simpa [hζ_norm] using Complex.norm_mul_exp_arg_mul_I ζ
      dsimp [φ]
      split_ifs with hpos
      · rw [mul_comm, hpolar]
      · rw [mul_comm, Complex.ofReal_add, add_mul, Complex.exp_add]
        have h2pi : Complex.exp (2 * (Real.pi : ℂ) * Complex.I) = 1 :=
          Complex.exp_two_pi_mul_I
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat, h2pi, mul_one, hpolar]
    refine ⟨base + Complex.I * φ, ?_, ?_⟩
    · have hre : (base + Complex.I * φ).re = s := by
        simp [base, Complex.add_re, Complex.mul_re]
      have him : (base + Complex.I * φ).im = σ * s + θ + φ := by
        simp [base, Complex.add_im, Complex.mul_im]
      rw [mem_spiralStrip, hre, him]
      constructor <;> linarith [hφ_mem.1, hφ_mem.2]
    · rw [Complex.exp_add, hexp_φ]
      dsimp [ζ]
      rw [mul_comm (Complex.exp base) _, mul_assoc, ← Complex.exp_add, neg_add_cancel,
        Complex.exp_zero, mul_one]

/-- Holomorphic branch $L_{\sigma,\theta,\alpha}$ of the logarithm on $D_{\sigma,\theta,\alpha}$,
defined as the inverse of $\exp|_{U_{\sigma,\theta,\alpha}}$ on $D_{\sigma,\theta,\alpha}$ and
$0$ outside. -/
noncomputable def spiralLog (σ θ α : ℝ) (z : ℂ) : ℂ :=
  Function.invFunOn Complex.exp (spiralStrip σ θ α) z

/-- Definitional unfolding of `spiralLog`. -/
lemma spiralLog_def (σ θ α : ℝ) (z : ℂ) :
    spiralLog σ θ α z = Function.invFunOn Complex.exp (spiralStrip σ θ α) z :=
  rfl

/-- For every $z \in D_{\sigma,\theta,\alpha}$, $L_{\sigma,\theta,\alpha}(z) \in
U_{\sigma,\theta,\alpha}$. -/
theorem spiralLog_mem_spiralStrip {σ θ α : ℝ} {z : ℂ} (hz : z ∈ spiralDomain σ θ α) :
    spiralLog σ θ α z ∈ spiralStrip σ θ α :=
  Function.invFunOn_mem hz

/-- For every $z \in D_{\sigma,\theta,\alpha}$, $\exp(L_{\sigma,\theta,\alpha}(z)) = z$. -/
@[simp, grind =]
theorem exp_spiralLog {σ θ α : ℝ} {z : ℂ} (hz : z ∈ spiralDomain σ θ α) :
    Complex.exp (spiralLog σ θ α z) = z :=
  Function.invFunOn_eq hz

/-- For $0 < \alpha \le 2\pi$ and $w \in U_{\sigma,\theta,\alpha}$,
$L_{\sigma,\theta,\alpha}(\exp w) = w$. -/
@[simp, grind =]
theorem spiralLog_exp {σ θ α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2 * Real.pi) {w : ℂ}
    (hw : w ∈ spiralStrip σ θ α) :
    spiralLog σ θ α (Complex.exp w) = w :=
  injOn_exp_spiralStrip hα hα2 (spiralLog_mem_spiralStrip ⟨w, hw, rfl⟩) hw
    (exp_spiralLog ⟨w, hw, rfl⟩)

/-- Local representation of `spiralLog` around any $z \in D_{\sigma,\theta,\alpha}$ using
`Complex.log`, yielding complex differentiability and the derivative $z^{-1}$. -/
theorem hasDerivAt_spiralLog {σ θ α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2 * Real.pi) {z : ℂ}
    (hz : z ∈ spiralDomain σ θ α) :
    HasDerivAt (spiralLog σ θ α) z⁻¹ z := by
  have hz0 : z ≠ 0 := fun h0 ↦ zero_notMem_spiralDomain σ θ α (h0 ▸ hz)
  let w : ℂ := spiralLog σ θ α z
  let g : ℂ → ℂ := fun ζ ↦ w + Complex.log (ζ / z)
  have hg_deriv : HasDerivAt g z⁻¹ z := by
    have hlog : HasDerivAt (fun ζ ↦ Complex.log (ζ / z)) ((1 : ℂ)⁻¹ * z⁻¹) z := by
      have hratio : HasDerivAt (fun ζ ↦ ζ / z) (1 / z) z := (hasDerivAt_id' z).div_const z
      simpa [one_div, Function.comp_def] using
        (Complex.hasDerivAt_log Complex.one_mem_slitPlane).comp_of_eq z hratio (div_self hz0).symm
    simpa [g] using hlog.const_add w
  have hg_cont : ContinuousAt g z := hg_deriv.continuousAt
  have hgz : g z ∈ spiralStrip σ θ α := by
    simpa [g, hz0] using spiralLog_mem_spiralStrip hz
  have hev : ∀ᶠ ζ in 𝓝 z, g ζ ∈ spiralStrip σ θ α ∧ ζ ∈ Metric.ball z ‖z‖ :=
    (hg_cont.eventually_mem ((isOpen_spiralStrip σ θ α).mem_nhds hgz)).and
      (Metric.ball_mem_nhds z (norm_pos_iff.mpr hz0))
  have hev_eq : spiralLog σ θ α =ᶠ[𝓝 z] g := by
    filter_upwards [hev] with ζ hζ
    have hslit : ζ / z ∈ Complex.slitPlane := mem_slitPlane_div_of_ball hz0 hζ.2
    have hdiv_ne : ζ / z ≠ 0 := Complex.slitPlane_ne_zero hslit
    have hexp_g : Complex.exp (g ζ) = ζ := by
      simp only [g, Complex.exp_add, Complex.exp_log hdiv_ne]
      rw [exp_spiralLog hz]
      exact mul_div_cancel₀ ζ hz0
    nth_rw 1 [← hexp_g]
    exact spiralLog_exp hα hα2 hζ.1
  exact hg_deriv.congr_of_eventuallyEq hev_eq

/-- For $0 < \alpha \le 2\pi$, `spiralLog σ θ α` is holomorphic on $D_{\sigma,\theta,\alpha}$. -/
theorem differentiableOn_spiralLog {σ θ α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2 * Real.pi) :
    DifferentiableOn ℂ (spiralLog σ θ α) (spiralDomain σ θ α) := fun _ hz ↦
  (hasDerivAt_spiralLog hα hα2 hz).differentiableAt.differentiableWithinAt

/-- For $0 < \alpha \le 2\pi$, `spiralLog σ θ α` is analytic on $D_{\sigma,\theta,\alpha}$. -/
theorem analyticOnNhd_spiralLog {σ θ α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2 * Real.pi) :
    AnalyticOnNhd ℂ (spiralLog σ θ α) (spiralDomain σ θ α) :=
  DifferentiableOn.analyticOnNhd (differentiableOn_spiralLog hα hα2) (isOpen_spiralDomain σ θ α)

/-- For $0 < \alpha \le 2\pi$ and $z \in D_{\sigma,\theta,\alpha}$,
$\frac{d}{dz} L_{\sigma,\theta,\alpha}(z) = z^{-1}$. -/
@[simp]
theorem deriv_spiralLog {σ θ α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2 * Real.pi) {z : ℂ}
    (hz : z ∈ spiralDomain σ θ α) :
    deriv (spiralLog σ θ α) z = z⁻¹ :=
  (hasDerivAt_spiralLog hα hα2 hz).deriv

/-- The complex exponent $\lambda_\sigma = \frac{-1 + i\sigma}{1 + i\sigma}$ appearing in the
spiral-sector quasihyperbolic isometries. -/
noncomputable def spiralParam (σ : ℝ) : ℂ :=
  (-1 + Complex.I * σ) / (1 + Complex.I * σ)

/-- Definitional unfolding of `spiralParam`. -/
lemma spiralParam_def (σ : ℝ) :
    spiralParam σ = (-1 + Complex.I * σ) / (1 + Complex.I * σ) :=
  rfl

private lemma one_add_I_mul_ne_zero (σ : ℝ) : (1 + Complex.I * (σ : ℂ)) ≠ 0 := by
  intro h
  have := congr_arg Complex.re h
  simp at this

/-- Every `spiralParam σ` has unit modulus: $|\lambda_\sigma| = 1$. -/
@[simp]
theorem norm_spiralParam (σ : ℝ) : ‖spiralParam σ‖ = 1 := by
  rw [spiralParam_def, norm_div]
  have hnorm : ‖(-1 + Complex.I * (σ : ℂ))‖ = ‖(1 + Complex.I * (σ : ℂ))‖ := by
    have heq : (-1 + Complex.I * (σ : ℂ)) = -star (1 + Complex.I * (σ : ℂ)) := by
      simp [Complex.ext_iff]
    rw [heq, norm_neg, norm_star]
  rw [hnorm, div_self (norm_ne_zero_iff.mpr (one_add_I_mul_ne_zero σ))]

/-- Every `spiralParam σ` is nonzero. -/
lemma spiralParam_ne_zero (σ : ℝ) : spiralParam σ ≠ 0 :=
  norm_ne_zero_iff.mp (by simp)

/-- Conjugate equals reciprocal for `spiralParam σ`: $\overline{\lambda_\sigma} =
\lambda_\sigma^{-1}$. -/
lemma star_spiralParam (σ : ℝ) : star (spiralParam σ) = (spiralParam σ)⁻¹ := by
  have hmul : spiralParam σ * star (spiralParam σ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_spiralParam]
    norm_num
  exact eq_inv_of_mul_eq_one_right hmul

/-- At $\sigma = 0$, $\lambda_0 = -1$. -/
@[simp]
theorem spiralParam_zero : spiralParam 0 = -1 := by
  simp [spiralParam_def]

/-- For $\sigma \ne 0$, $\lambda_\sigma^2 \ne 1$. -/
theorem spiralParam_sq_ne_one {σ : ℝ} (hσ : σ ≠ 0) : spiralParam σ ^ 2 ≠ 1 := by
  rw [spiralParam_def]
  have hden : (1 + Complex.I * (σ : ℂ)) ≠ 0 := one_add_I_mul_ne_zero σ
  intro h
  have h1 : ((-1 + Complex.I * (σ : ℂ)) ^ 2) = (1 + Complex.I * (σ : ℂ)) ^ 2 := by
    rwa [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hden)] at h
  have h2 : (4 : ℂ) * Complex.I * (σ : ℂ) = 0 := by linear_combination -h1
  have hre : ((4 : ℂ) * Complex.I * (σ : ℂ)).im = 0 := by rw [h2]; simp
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im] at hre
  norm_num at hre
  exact hσ hre

private lemma spiralParam_eq_re_im (σ : ℝ) :
    spiralParam σ = (((-1 + σ ^ 2) / (1 + σ ^ 2) : ℝ) : ℂ) +
      Complex.I * (((2 * σ) / (1 + σ ^ 2) : ℝ) : ℂ) := by
  have hden : (1 + σ ^ 2 : ℝ) ≠ 0 := by positivity
  rw [spiralParam_def, div_eq_iff (one_add_I_mul_ne_zero σ)]
  rw [Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
  constructor <;> (field_simp; ring)

/-- Strip reflection identity (`eq:strip-reflection`):
$\mathrm{Im}(\lambda_\sigma w) + \sigma \mathrm{Re}(\lambda_\sigma w)
= -(\mathrm{Im}\, w - \sigma \mathrm{Re}\, w)$. -/
lemma im_add_mul_re_spiralParam_mul (σ : ℝ) (w : ℂ) :
    (spiralParam σ * w).im + σ * (spiralParam σ * w).re = -(w.im - σ * w.re) := by
  have hden : (1 + σ ^ 2 : ℝ) ≠ 0 := by positivity
  rw [spiralParam_eq_re_im]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  field_simp; ring

/-- Multiplication by $\lambda_\sigma$ maps $U_{\sigma,\theta,\alpha}$ onto its conjugate
$U_{\sigma,\theta,\alpha}^*$ (`eq:strip-reflection`). -/
theorem spiralParam_image_spiralStrip (σ θ α : ℝ) :
    (fun w ↦ spiralParam σ * w) '' spiralStrip σ θ α = domainConj (spiralStrip σ θ α) := by
  have hiff : ∀ w : ℂ, spiralParam σ * w ∈ domainConj (spiralStrip σ θ α) ↔
      w ∈ spiralStrip σ θ α := fun w ↦ by
    rw [mem_domainConj, mem_spiralStrip, mem_spiralStrip, Complex.star_def,
      Complex.conj_im, Complex.conj_re]
    have heq := im_add_mul_re_spiralParam_mul σ w
    have hconj : -(spiralParam σ * w).im - σ * (spiralParam σ * w).re = w.im - σ * w.re := by
      linarith
    rw [hconj]
  ext ζ
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (hiff w).mpr hw
  · intro hζ
    refine ⟨(spiralParam σ)⁻¹ * ζ, ?_, ?_⟩
    · rw [← hiff, mul_inv_cancel_left₀ (spiralParam_ne_zero σ)]
      exact hζ
    · exact mul_inv_cancel_left₀ (spiralParam_ne_zero σ) ζ

/-- The complex-power map $F(z) = \exp(\lambda_\sigma L_{\sigma,\theta,\alpha}(z))$ on
$D_{\sigma,\theta,\alpha}$. -/
noncomputable def spiralPower (σ θ α : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (spiralParam σ * spiralLog σ θ α z)

/-- Definitional unfolding of `spiralPower`. -/
lemma spiralPower_def (σ θ α : ℝ) (z : ℂ) :
    spiralPower σ θ α z = Complex.exp (spiralParam σ * spiralLog σ θ α z) :=
  rfl

private lemma domainConj_spiralDomain (σ θ α : ℝ) :
    domainConj (spiralDomain σ θ α) = Complex.exp '' domainConj (spiralStrip σ θ α) := by
  ext ζ
  simp only [mem_domainConj, mem_spiralDomain, mem_image]
  constructor
  · rintro ⟨w, hw, hexp⟩
    refine ⟨star w, ?_, ?_⟩
    · simpa [mem_domainConj] using hw
    · simpa only [Complex.star_def, ← Complex.exp_conj, starRingEnd_self_apply] using
        congr_arg star hexp
  · rintro ⟨w, hw, rfl⟩
    refine ⟨star w, hw, ?_⟩
    simp only [Complex.star_def, Complex.exp_conj]

private lemma injOn_exp_domainConj_spiralStrip {σ θ α : ℝ} (hα : 0 < α)
    (hα2 : α ≤ 2 * Real.pi) :
    Set.InjOn Complex.exp (domainConj (spiralStrip σ θ α)) := by
  intro w₁ hw₁ w₂ hw₂ heq
  rw [mem_domainConj] at hw₁ hw₂
  have hexp_star : Complex.exp (star w₁) = Complex.exp (star w₂) := by
    simpa only [Complex.star_def, Complex.exp_conj] using congr_arg star heq
  have hstar : star w₁ = star w₂ := injOn_exp_spiralStrip hα hα2 hw₁ hw₂ hexp_star
  simpa only [star_star] using congr_arg star hstar

/-- For $0 < \alpha \le 2\pi$, `spiralPower σ θ α` is a bijection from
$D_{\sigma,\theta,\alpha}$ onto $D_{\sigma,\theta,\alpha}^*$. -/
theorem bijOn_spiralPower {σ θ α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2 * Real.pi) :
    Set.BijOn (spiralPower σ θ α) (spiralDomain σ θ α) (domainConj (spiralDomain σ θ α)) := by
  have h1 : Set.BijOn (spiralLog σ θ α) (spiralDomain σ θ α) (spiralStrip σ θ α) := by
    refine ⟨fun z hz ↦ spiralLog_mem_spiralStrip hz, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_,
      fun w hw ↦ ⟨Complex.exp w, ⟨w, hw, rfl⟩, spiralLog_exp hα hα2 hw⟩⟩
    rw [← exp_spiralLog hz₁, ← exp_spiralLog hz₂, heq]
  have h2 : Set.BijOn (fun w ↦ spiralParam σ * w) (spiralStrip σ θ α)
      (domainConj (spiralStrip σ θ α)) := by
    rw [← spiralParam_image_spiralStrip σ θ α]
    exact (mul_right_injective₀ (spiralParam_ne_zero σ)).injOn.bijOn_image
  have h3 : Set.BijOn Complex.exp (domainConj (spiralStrip σ θ α))
      (domainConj (spiralDomain σ θ α)) := by
    rw [domainConj_spiralDomain]
    exact (injOn_exp_domainConj_spiralStrip hα hα2).bijOn_image
  exact h3.comp (h2.comp h1)

/-- For $0 < \alpha \le 2\pi$ and $z \in D_{\sigma,\theta,\alpha}$, `spiralPower σ θ α` has
complex derivative $\lambda_\sigma F(z) / z$ at $z$. -/
theorem hasDerivAt_spiralPower {σ θ α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2 * Real.pi) {z : ℂ}
    (hz : z ∈ spiralDomain σ θ α) :
    HasDerivAt (spiralPower σ θ α) (spiralParam σ * spiralPower σ θ α z / z) z := by
  have hlog := hasDerivAt_spiralLog hα hα2 hz
  exact ((hlog.const_mul (spiralParam σ)).cexp).congr_deriv (by
    dsimp only [spiralPower]; ring)

/-- For $0 < \alpha \le 2\pi$, `spiralPower σ θ α` is holomorphic on $D_{\sigma,\theta,\alpha}$.
-/
theorem differentiableOn_spiralPower {σ θ α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2 * Real.pi) :
    DifferentiableOn ℂ (spiralPower σ θ α) (spiralDomain σ θ α) := fun _ hz ↦
  (hasDerivAt_spiralPower hα hα2 hz).differentiableAt.differentiableWithinAt

/-- For $0 < \alpha \le 2\pi$, `spiralPower σ θ α` is analytic on $D_{\sigma,\theta,\alpha}$. -/
theorem analyticOnNhd_spiralPower {σ θ α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2 * Real.pi) :
    AnalyticOnNhd ℂ (spiralPower σ θ α) (spiralDomain σ θ α) :=
  DifferentiableOn.analyticOnNhd (differentiableOn_spiralPower hα hα2) (isOpen_spiralDomain σ θ α)

/-- For $0 < \alpha \le 2\pi$ and $z \in D_{\sigma,\theta,\alpha}$,
$F'(z) = \lambda_\sigma F(z) / z$. -/
@[simp]
theorem deriv_spiralPower {σ θ α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2 * Real.pi) {z : ℂ}
    (hz : z ∈ spiralDomain σ θ α) :
    deriv (spiralPower σ θ α) z = spiralParam σ * spiralPower σ θ α z / z :=
  (hasDerivAt_spiralPower hα hα2 hz).deriv

/-- Power-similarity identity (`eq:power-similarity`): for $w \in \mathbb{C}$ with
$\tau = -2(\mathrm{Re}\, w + \sigma \mathrm{Im}\, w) / (1 + \sigma^2)$,
$\lambda_\sigma w - \overline{w} = (1 - i\sigma)\tau$. -/
lemma spiralParam_mul_sub_star (σ : ℝ) (w : ℂ) :
    spiralParam σ * w - star w =
      ((1 - Complex.I * (σ : ℂ)) *
        ((-2 * (w.re + σ * w.im) / (1 + σ ^ 2) : ℝ) : ℂ)) := by
  have hden : (1 + σ ^ 2 : ℝ) ≠ 0 := by positivity
  rw [spiralParam_eq_re_im, Complex.ext_iff]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
  constructor <;> (field_simp; ring)

/-- Reflected scaling invariance (`eq:reflected-scaling`): for any $v \in \mathbb{R}$,
multiplication by $e^{(1 - i\sigma)v}$ preserves $D_{\sigma,\theta,\alpha}^*$ and scales its
boundary distance by $e^v$. -/
lemma boundaryDist_spiralDomain_conj_smul (σ θ α v : ℝ) (ζ : ℂ) :
    Metric.boundaryDist (domainConj (spiralDomain σ θ α))
        (Complex.exp ((1 - Complex.I * (σ : ℂ)) * (v : ℂ)) * ζ) =
      Real.exp v * Metric.boundaryDist (domainConj (spiralDomain σ θ α)) ζ := by
  let a : ℂ := Complex.exp ((1 + Complex.I * (σ : ℂ)) * (v : ℂ))
  have hstrip : ((fun w ↦ (1 + Complex.I * (σ : ℂ)) * (v : ℂ) + w) '' spiralStrip σ θ α) =
      spiralStrip σ θ α := by
    ext w
    simp only [mem_image, mem_spiralStrip]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hre : ((1 + Complex.I * (σ : ℂ)) * (v : ℂ) + u).re = v + u.re := by
        simp [Complex.add_re, Complex.mul_re]
      have him : ((1 + Complex.I * (σ : ℂ)) * (v : ℂ) + u).im = σ * v + u.im := by
        simp [Complex.add_im, Complex.mul_im]
      rw [hre, him]
      have heq : σ * v + u.im - σ * (v + u.re) = u.im - σ * u.re := by ring
      rwa [heq]
    · intro hw
      refine ⟨w - (1 + Complex.I * (σ : ℂ)) * (v : ℂ), ?_, add_sub_cancel _ _⟩
      have hre : (w - (1 + Complex.I * (σ : ℂ)) * (v : ℂ)).re = w.re - v := by
        simp [Complex.sub_re, Complex.mul_re]
      have him : (w - (1 + Complex.I * (σ : ℂ)) * (v : ℂ)).im = w.im - σ * v := by
        simp [Complex.sub_im, Complex.mul_im]
      rw [hre, him]
      have heq : w.im - σ * v - σ * (w.re - v) = w.im - σ * w.re := by ring
      rwa [heq]
  have hdom : ((fun z ↦ a * z) '' spiralDomain σ θ α) = spiralDomain σ θ α := by
    calc (fun z ↦ a * z) '' (Complex.exp '' spiralStrip σ θ α)
        = (fun w ↦ a * Complex.exp w) '' spiralStrip σ θ α := by rw [image_image]
      _ = (fun w ↦ Complex.exp ((1 + Complex.I * (σ : ℂ)) * (v : ℂ) + w)) ''
            spiralStrip σ θ α := image_congr fun w _ ↦ by dsimp only [a]; rw [← Complex.exp_add]
      _ = Complex.exp '' ((fun w ↦ (1 + Complex.I * (σ : ℂ)) * (v : ℂ) + w) ''
            spiralStrip σ θ α) := (image_image _ _ _).symm
      _ = spiralDomain σ θ α := by rw [hstrip, spiralDomain_def]
  have hstar_a : star a = Complex.exp ((1 - Complex.I * (σ : ℂ)) * (v : ℂ)) := by
    dsimp only [a]
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.ext_iff]
  have hconj_dom :
      ((fun z ↦ Complex.exp ((1 - Complex.I * (σ : ℂ)) * (v : ℂ)) * z) ''
          domainConj (spiralDomain σ θ α)) =
        domainConj (spiralDomain σ θ α) := by
    ext ξ
    simp only [mem_image, mem_domainConj]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [star_mul, ← hstar_a, star_star, mul_comm, ← hdom]
      exact ⟨star w, hw, by simp⟩
    · intro hξ
      have hξ' : star ξ ∈ (fun z ↦ a * z) '' spiralDomain σ θ α := hdom.symm ▸ hξ
      obtain ⟨u, hu, hu_eq⟩ := hξ'
      refine ⟨star u, by simpa using hu, ?_⟩
      rw [← hstar_a]
      simpa only [star_mul, star_star, mul_comm] using congr_arg star hu_eq
  let b : ℂ := Complex.exp ((1 - Complex.I * (σ : ℂ)) * (v : ℂ))
  have hb_norm : ‖b‖ = Real.exp v := by
    have hre : ((1 - Complex.I * (σ : ℂ)) * (v : ℂ)).re = v := by
      simp [Complex.sub_re, Complex.mul_re]
    rw [Complex.norm_exp, hre]
  have hb_pos : 0 < ‖b‖ := hb_norm ▸ Real.exp_pos v
  let u : Circle := ⟨b / ‖b‖, by simp [Submonoid.unitSphere, hb_pos.ne']⟩
  have hmul_eq : ∀ z : ℂ, b * z = ‖b‖ • rotation u z := fun z ↦ by
    rw [rotation_apply, Complex.real_smul]
    change b * z = (‖b‖ : ℂ) * ((b / ‖b‖) * z)
    field_simp [hb_pos.ne']
  have himg_eq : domainConj (spiralDomain σ θ α) =
      ‖b‖ • (rotation u '' domainConj (spiralDomain σ θ α)) := by
    calc domainConj (spiralDomain σ θ α)
        = (fun z ↦ b * z) '' domainConj (spiralDomain σ θ α) := hconj_dom.symm
      _ = (fun z ↦ ‖b‖ • rotation u z) '' domainConj (spiralDomain σ θ α) :=
          image_congr fun z _ ↦ hmul_eq z
      _ = ‖b‖ • (rotation u '' domainConj (spiralDomain σ θ α)) := by
          rw [← image_smul, image_image]
  calc Metric.boundaryDist (domainConj (spiralDomain σ θ α)) (b * ζ)
      = Metric.boundaryDist (‖b‖ • (rotation u '' domainConj (spiralDomain σ θ α)))
          (‖b‖ • rotation u ζ) := by rw [← himg_eq, hmul_eq]
    _ = |‖b‖| * Metric.boundaryDist (rotation u '' domainConj (spiralDomain σ θ α))
          (rotation u ζ) := Metric.boundaryDist_smul₀ hb_pos.ne' _ _
    _ = Real.exp v * Metric.boundaryDist (domainConj (spiralDomain σ θ α)) ζ := by
        rw [abs_of_pos hb_pos, hb_norm, Metric.boundaryDist_linearIsometry]

/-- Boundary-distance density identity (`eq:converse-density`) for `spiralPower`:
for $0 < \alpha \le 2\pi$ and $z \in D_{\sigma,\theta,\alpha}$,
$\delta_{D^*}(F(z)) = |F'(z)| \delta_D(z)$. -/
theorem boundaryDist_spiralPower {σ θ α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2 * Real.pi) {z : ℂ}
    (hz : z ∈ spiralDomain σ θ α) :
    Metric.boundaryDist (domainConj (spiralDomain σ θ α)) (spiralPower σ θ α z) =
      ‖deriv (spiralPower σ θ α) z‖ * Metric.boundaryDist (spiralDomain σ θ α) z := by
  let w : ℂ := spiralLog σ θ α z
  let τ : ℝ := -2 * (w.re + σ * w.im) / (1 + σ ^ 2)
  have hpow : spiralPower σ θ α z =
      Complex.exp ((1 - Complex.I * (σ : ℂ)) * (τ : ℂ)) * star z := by
    have hexp_w : Complex.exp w = z := exp_spiralLog hz
    have hstar_z : Complex.exp (star w) = star z := by
      simpa only [Complex.star_def, ← Complex.exp_conj] using congr_arg star hexp_w
    have hparam_w : spiralParam σ * w =
        (1 - Complex.I * (σ : ℂ)) * (τ : ℂ) + star w := by
      have := spiralParam_mul_sub_star σ w
      linear_combination this
    rw [spiralPower_def, hparam_w, Complex.exp_add, hstar_z]
  have hz0 : z ≠ 0 := fun h0 ↦ zero_notMem_spiralDomain σ θ α (h0 ▸ hz)
  have hnorm_deriv : ‖deriv (spiralPower σ θ α) z‖ = Real.exp τ := by
    rw [deriv_spiralPower hα hα2 hz, norm_div, norm_mul, norm_spiralParam, one_mul, hpow,
      norm_mul, Complex.norm_exp, norm_star]
    have hre : ((1 - Complex.I * (σ : ℂ)) * (τ : ℂ)).re = τ := by
      simp [Complex.sub_re, Complex.mul_re]
    rw [hre, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hz0)]
  rw [hpow, hnorm_deriv, boundaryDist_spiralDomain_conj_smul, boundaryDist_domainConj]

end SpiralDomains

/-! ### 3. Euclidean similarities, Möbius maps, and rigidity definitions -/

section SimilaritiesAndMobius

/-- A map $S : E \to E$ on a real normed space is a **Euclidean similarity** if
$S(x) = b + c\,Qx$ for some $c > 0$, linear isometric equivalence $Q : E \simeqₗᵢ[\mathbb{R}] E$,
and $b \in E$. -/
def IsEuclideanSimilarity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : E → E) : Prop :=
  ∃ (c : ℝ) (Q : E ≃ₗᵢ[ℝ] E) (b : E), 0 < c ∧ ∀ x, S x = b + c • Q x

/-- Definitional unfolding of `IsEuclideanSimilarity`. -/
lemma isEuclideanSimilarity_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : E → E) :
    IsEuclideanSimilarity S ↔
      ∃ (c : ℝ) (Q : E ≃ₗᵢ[ℝ] E) (b : E), 0 < c ∧ ∀ x, S x = b + c • Q x :=
  Iff.rfl

/-- A map $f : E \to E$ is the **restriction of a Euclidean similarity** to $\Omega \subseteq E$
if it agrees on $\Omega$ with a Euclidean similarity $S : E \to E$. -/
def IsEuclideanSimilarityOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (Ω : Set E) : Prop :=
  ∃ S : E → E, IsEuclideanSimilarity S ∧ ∀ x ∈ Ω, f x = S x

/-- Definitional unfolding of `IsEuclideanSimilarityOn`. -/
lemma isEuclideanSimilarityOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (Ω : Set E) :
    IsEuclideanSimilarityOn f Ω ↔ ∃ S : E → E, IsEuclideanSimilarity S ∧ ∀ x ∈ Ω, f x = S x :=
  Iff.rfl

/-- Any global Euclidean similarity is the restriction of a Euclidean similarity to any subset
$\Omega$. -/
lemma IsEuclideanSimilarity.isEuclideanSimilarityOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : E → E} (hS : IsEuclideanSimilarity S) (Ω : Set E) :
    IsEuclideanSimilarityOn S Ω :=
  ⟨S, hS, fun _ _ ↦ rfl⟩

/-- Characterization of Euclidean similarities on $\mathbb{C}$: $S$ is a Euclidean similarity if
and only if $S(z) = a z + b$ or $S(z) = a \overline{z} + b$ with $a \neq 0$. -/
theorem isEuclideanSimilarity_complex_iff {S : ℂ → ℂ} :
    IsEuclideanSimilarity S ↔
      ∃ a b : ℂ, a ≠ 0 ∧ ((∀ z, S z = a * z + b) ∨ (∀ z, S z = a * star z + b)) := by
  constructor
  · rintro ⟨c, Q, b, hc, hS⟩
    obtain ⟨u, rfl | rfl⟩ := linear_isometry_complex Q
    · refine ⟨(c : ℂ) * (u : ℂ), b, mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') ?_,
        Or.inl fun z ↦ ?_⟩
      · exact Circle.coe_ne_zero u
      · rw [hS z, rotation_apply, Complex.real_smul]
        ring
    · refine ⟨(c : ℂ) * (u : ℂ), b, mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') ?_,
        Or.inr fun z ↦ ?_⟩
      · exact Circle.coe_ne_zero u
      · rw [hS z, LinearIsometryEquiv.trans_apply, Complex.conjLIE_apply,
          rotation_apply, Complex.real_smul, Complex.star_def]
        ring
  · rintro ⟨a, b, ha, h_aff | h_conj⟩
    · let c : ℝ := ‖a‖
      have hc : 0 < c := norm_pos_iff.mpr ha
      let u : Circle := ⟨a / c, by simp [Submonoid.unitSphere, c, hc.ne']⟩
      refine ⟨c, rotation u, b, hc, fun z ↦ ?_⟩
      rw [h_aff z, rotation_apply, Complex.real_smul]
      have hau : (c : ℂ) * (u : ℂ) = a := by
        dsimp [u]
        exact mul_div_cancel₀ a (Complex.ofReal_ne_zero.mpr hc.ne')
      linear_combination -z * hau
    · let c : ℝ := ‖a‖
      have hc : 0 < c := norm_pos_iff.mpr ha
      let u : Circle := ⟨a / c, by simp [Submonoid.unitSphere, c, hc.ne']⟩
      refine ⟨c, Complex.conjLIE.trans (rotation u), b, hc, fun z ↦ ?_⟩
      rw [h_conj z, LinearIsometryEquiv.trans_apply, Complex.conjLIE_apply,
        rotation_apply, Complex.real_smul, Complex.star_def]
      have hau : (c : ℂ) * (u : ℂ) = a := mul_div_cancel₀ a (Complex.ofReal_ne_zero.mpr hc.ne')
      linear_combination -(starRingEnd ℂ z) * hau

/-- A map $f : E \to E$ on a real inner-product space agrees on $\Omega \subseteq E$ with a
**Möbius transformation** of $\widehat{E} = E \cup \{\infty\}$ if it agrees on $\Omega$ either with
a Euclidean similarity or with a similarity composed with spherical inversion centered at a point
$p \notin \Omega$. -/
def IsMobiusMapOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → E) (Ω : Set E) : Prop :=
  IsEuclideanSimilarityOn f Ω ∨
    ∃ (p b : E) (c : ℝ) (Q : E ≃ₗᵢ[ℝ] E),
      p ∉ Ω ∧ 0 < c ∧ ∀ x ∈ Ω, f x = b + c • Q (EuclideanGeometry.inversion 0 1 (x - p))

/-- Definitional unfolding of `IsMobiusMapOn`. -/
lemma isMobiusMapOn_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → E) (Ω : Set E) :
    IsMobiusMapOn f Ω ↔
      IsEuclideanSimilarityOn f Ω ∨
        ∃ (p b : E) (c : ℝ) (Q : E ≃ₗᵢ[ℝ] E),
          p ∉ Ω ∧ 0 < c ∧ ∀ x ∈ Ω, f x = b + c • Q (EuclideanGeometry.inversion 0 1 (x - p)) :=
  Iff.rfl

private lemma complex_inversion_zero_one {w : ℂ} (hw : w ≠ 0) :
    EuclideanGeometry.inversion (0 : ℂ) 1 w = (star w)⁻¹ := by
  simp only [EuclideanGeometry.inversion_def, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
    dist_zero_right, one_div, inv_pow, Complex.real_smul, Complex.ofReal_inv,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
  have hw_star : starRingEnd ℂ w ≠ 0 := star_ne_zero.mpr hw
  field_simp

/-- Complex Möbius / anti-Möbius characterization of `IsMobiusMapOn` on any planar set
$\Omega \subseteq \mathbb{C}$. -/
theorem isMobiusMapOn_complex_iff {Ω : Set ℂ} {f : ℂ → ℂ} :
    IsMobiusMapOn f Ω ↔
      (∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
        (∀ z ∈ Ω, c * z + d ≠ 0 ∧ f z = (a * z + b) / (c * z + d))) ∨
      (∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
        (∀ z ∈ Ω, c * star z + d ≠ 0 ∧ f z = (a * star z + b) / (c * star z + d))) := by
  constructor
  · rintro (⟨S, hS, hfS⟩ | ⟨p, b, c, Q, hp, hc, hinv⟩)
    · obtain ⟨a, b, ha, h_aff | h_conj⟩ := isEuclideanSimilarity_complex_iff.mp hS
      · exact Or.inl ⟨a, b, 0, 1, by simpa using ha,
          fun z hz ↦ ⟨by simp, by simp [hfS z hz, h_aff z]⟩⟩
      · exact Or.inr ⟨a, b, 0, 1, by simpa using ha,
          fun z hz ↦ ⟨by simp, by simp [hfS z hz, h_conj z]⟩⟩
    · obtain ⟨u, rfl | rfl⟩ := linear_isometry_complex Q
      · refine Or.inr ⟨b, (c : ℂ) * (u : ℂ) - b * star p, 1, -star p, ?_, fun z hz ↦ ?_⟩
        · have hcu : (c : ℂ) * (u : ℂ) ≠ 0 :=
            mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (Circle.coe_ne_zero u)
          have heq : b * -star p - ((c : ℂ) * (u : ℂ) - b * star p) * 1 =
              -((c : ℂ) * (u : ℂ)) := by ring
          exact heq ▸ neg_ne_zero.mpr hcu
        · have hzp : z - p ≠ 0 := sub_ne_zero.mpr fun h ↦ hp (h ▸ hz)
          have hst : 1 * star z + -star p = star (z - p) := by rw [star_sub]; ring
          have hden : 1 * star z + -star p ≠ 0 := hst ▸ star_ne_zero.mpr hzp
          refine ⟨hden, ?_⟩
          rw [hinv z hz, complex_inversion_zero_one hzp, rotation_apply, Complex.real_smul,
            eq_div_iff hden, hst, add_mul]
          let uc : ℂ := (u : ℂ)
          have hcancel : (c : ℂ) * (uc * (star (z - p))⁻¹) * star (z - p) = (c : ℂ) * uc := by
            rw [mul_assoc, mul_assoc, inv_mul_cancel₀ (star_ne_zero.mpr hzp), mul_one]
          change b * star (z - p) + (c : ℂ) * (uc * (star (z - p))⁻¹) * star (z - p) =
            b * star z + ((c : ℂ) * uc - b * star p)
          rw [hcancel, star_sub]
          ring
      · refine Or.inl ⟨b, (c : ℂ) * (u : ℂ) - b * p, 1, -p, ?_, fun z hz ↦ ?_⟩
        · have hcu : (c : ℂ) * (u : ℂ) ≠ 0 :=
            mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (Circle.coe_ne_zero u)
          have heq : b * -p - ((c : ℂ) * (u : ℂ) - b * p) * 1 = -((c : ℂ) * (u : ℂ)) := by ring
          exact heq ▸ neg_ne_zero.mpr hcu
        · have hzp : z - p ≠ 0 := sub_ne_zero.mpr fun h ↦ hp (h ▸ hz)
          have hst : 1 * z + -p = z - p := by ring
          have hden : 1 * z + -p ≠ 0 := hst ▸ hzp
          refine ⟨hden, ?_⟩
          rw [hinv z hz, complex_inversion_zero_one hzp, LinearIsometryEquiv.trans_apply,
            Complex.conjLIE_apply, rotation_apply, Complex.real_smul, Complex.star_def,
            map_inv₀, ← Complex.star_def, star_star, eq_div_iff hden, hst, add_mul]
          let uc : ℂ := (u : ℂ)
          have hcancel : (c : ℂ) * (uc * (z - p)⁻¹) * (z - p) = (c : ℂ) * uc := by
            rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hzp, mul_one]
          change b * (z - p) + (c : ℂ) * (uc * (z - p)⁻¹) * (z - p) =
            b * z + ((c : ℂ) * uc - b * p)
          rw [hcancel]
          ring
  · rintro (⟨a, b, c, d, hdet, hf⟩ | ⟨a, b, c, d, hdet, hf⟩)
    · by_cases hc0 : c = 0
      · subst hc0
        have ha : a ≠ 0 := fun h ↦ hdet (by simp [h])
        have hd : d ≠ 0 := fun h ↦ hdet (by simp [h])
        refine Or.inl ⟨fun z ↦ (a / d) * z + (b / d),
          isEuclideanSimilarity_complex_iff.mpr ⟨a / d, b / d, div_ne_zero ha hd,
            Or.inl fun _ ↦ rfl⟩, fun z hz ↦ ?_⟩
        rw [(hf z hz).2]
        simp only [zero_mul, zero_add]
        ring
      · let p : ℂ := -d / c
        have hp : p ∉ Ω := fun hp_mem ↦ (hf p hp_mem).1 (by dsimp [p]; field_simp; ring)
        let C : ℂ := (b * c - a * d) / c ^ 2
        have hC : C ≠ 0 :=
          div_ne_zero (fun h0 ↦ hdet (by linear_combination -h0)) (pow_ne_zero 2 hc0)
        let r : ℝ := ‖C‖
        have hr : 0 < r := norm_pos_iff.mpr hC
        let u : Circle := ⟨C / r, by simp [Submonoid.unitSphere, r, hr.ne']⟩
        refine Or.inr ⟨p, a / c, r, Complex.conjLIE.trans (rotation u), hp, hr, fun x hx ↦ ?_⟩
        have hxp : x - p ≠ 0 := sub_ne_zero.mpr fun h ↦ hp (h ▸ hx)
        rw [(hf x hx).2, complex_inversion_zero_one hxp, LinearIsometryEquiv.trans_apply,
          Complex.conjLIE_apply, rotation_apply, Complex.real_smul, Complex.star_def,
          map_inv₀, ← Complex.star_def, star_star, div_eq_iff (hf x hx).1]
        have hru : (r : ℂ) * ((u : ℂ) * (x - p)⁻¹) = C * (x - p)⁻¹ := by
          change (r : ℂ) * ((C / (r : ℂ)) * (x - p)⁻¹) = C * (x - p)⁻¹
          rw [← mul_assoc, mul_div_cancel₀ C (Complex.ofReal_ne_zero.mpr hr.ne')]
        change a * x + b = (a / c + (r : ℂ) * ((u : ℂ) * (x - p)⁻¹)) * (c * x + d)
        rw [hru]
        dsimp [p, C]
        have hcxd : x * c + d ≠ 0 := by rw [mul_comm]; exact (hf x hx).1
        field_simp [hc0, hxp, hcxd]
        ring
    · by_cases hc0 : c = 0
      · subst hc0
        have ha : a ≠ 0 := fun h ↦ hdet (by simp [h])
        have hd : d ≠ 0 := fun h ↦ hdet (by simp [h])
        refine Or.inl ⟨fun z ↦ (a / d) * star z + (b / d),
          isEuclideanSimilarity_complex_iff.mpr ⟨a / d, b / d, div_ne_zero ha hd,
            Or.inr fun _ ↦ rfl⟩, fun z hz ↦ ?_⟩
        rw [(hf z hz).2]; simp only [zero_mul, zero_add]; ring
      · let p : ℂ := star (-d / c)
        have hp : p ∉ Ω := fun hp_mem ↦ (hf p hp_mem).1 (by
          dsimp [p]; simp only [starRingEnd_self_apply]; field_simp; ring)
        let C : ℂ := (b * c - a * d) / c ^ 2
        have hC : C ≠ 0 :=
          div_ne_zero (fun h0 ↦ hdet (by linear_combination -h0)) (pow_ne_zero 2 hc0)
        let r : ℝ := ‖C‖
        have hr : 0 < r := norm_pos_iff.mpr hC
        let u : Circle := ⟨C / r, by simp [Submonoid.unitSphere, r, hr.ne']⟩
        refine Or.inr ⟨p, a / c, r, rotation u, hp, hr, fun x hx ↦ ?_⟩
        have hxp : x - p ≠ 0 := sub_ne_zero.mpr fun h ↦ hp (h ▸ hx)
        rw [(hf x hx).2, complex_inversion_zero_one hxp, rotation_apply, Complex.real_smul,
          div_eq_iff (hf x hx).1]
        have hru : (r : ℂ) * ((u : ℂ) * (star (x - p))⁻¹) = C * (star (x - p))⁻¹ := by
          change (r : ℂ) * ((C / (r : ℂ)) * (star (x - p))⁻¹) = C * (star (x - p))⁻¹
          rw [← mul_assoc, mul_div_cancel₀ C (Complex.ofReal_ne_zero.mpr hr.ne')]
        change a * star x + b = (a / c + (r : ℂ) * ((u : ℂ) * (star (x - p))⁻¹)) * (c * star x + d)
        rw [hru, star_sub]
        dsimp [p, C]
        simp only [starRingEnd_self_apply]
        have hcxd : starRingEnd ℂ x * c + d ≠ 0 := by
          rw [mul_comm, ← Complex.star_def]
          exact (hf x hx).1
        field_simp [hc0, star_ne_zero.mpr hxp, hcxd]
        ring

/-- A map $f : E \to E$ is a **quasihyperbolic isometry** from $\Omega$ to $\Omega'$ if it maps
$\Omega$ bijectively onto $\Omega'$ and preserves `Metric.quasihyperbolicDist`. -/
def IsQuasihyperbolicIsometry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω Ω' : Set E) (f : E → E) : Prop :=
  Set.BijOn f Ω Ω' ∧
    ∀ x ∈ Ω, ∀ y ∈ Ω, Metric.quasihyperbolicDist Ω' (f x) (f y) = Metric.quasihyperbolicDist Ω x y

/-- Definitional unfolding of `IsQuasihyperbolicIsometry`. -/
lemma isQuasihyperbolicIsometry_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω Ω' : Set E) (f : E → E) :
    IsQuasihyperbolicIsometry Ω Ω' f ↔
      Set.BijOn f Ω Ω' ∧
        ∀ x ∈ Ω, ∀ y ∈ Ω,
          Metric.quasihyperbolicDist Ω' (f x) (f y) = Metric.quasihyperbolicDist Ω x y :=
  Iff.rfl

/-- Composition of quasihyperbolic isometries. -/
theorem IsQuasihyperbolicIsometry.comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω₁ Ω₂ Ω₃ : Set E} {f g : E → E} (hg : IsQuasihyperbolicIsometry Ω₂ Ω₃ g)
    (hf : IsQuasihyperbolicIsometry Ω₁ Ω₂ f) :
    IsQuasihyperbolicIsometry Ω₁ Ω₃ (g ∘ f) := by
  refine ⟨hg.1.comp hf.1, fun x hx y hy ↦ ?_⟩
  rw [Function.comp_apply, Function.comp_apply,
    hg.2 (f x) (hf.1.mapsTo hx) (f y) (hf.1.mapsTo hy), hf.2 x hx y hy]

/-- Congruence of quasihyperbolic isometries on the source domain. -/
theorem IsQuasihyperbolicIsometry.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω Ω' : Set E} {f g : E → E} (hf : IsQuasihyperbolicIsometry Ω Ω' f)
    (heq : Set.EqOn f g Ω) :
    IsQuasihyperbolicIsometry Ω Ω' g := by
  refine ⟨hf.1.congr heq, fun x hx y hy ↦ ?_⟩
  rw [← heq hx, ← heq hy]
  exact hf.2 x hx y hy

/-- **Similarity rigidity** (`def:similarity-rigidity`): every quasihyperbolic isometry from
$\Omega$ onto a proper domain $f(\Omega) \subsetneq E$ is the restriction of a Euclidean
similarity. -/
def HasSimilarityRigidity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ω : Set E) : Prop :=
  ∀ f : E → E, IsOpen (f '' Ω) → IsConnected (f '' Ω) → (f '' Ω)ᶜ.Nonempty →
    IsQuasihyperbolicIsometry Ω (f '' Ω) f → IsEuclideanSimilarityOn f Ω

/-- **Möbius rigidity** (`def:similarity-rigidity`): every quasihyperbolic isometry from $\Omega$
onto a proper domain $f(\Omega) \subsetneq E$ is the restriction of a Möbius transformation. -/
def HasMobiusRigidity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ω : Set E) : Prop :=
  ∀ f : E → E, IsOpen (f '' Ω) → IsConnected (f '' Ω) → (f '' Ω)ᶜ.Nonempty →
    IsQuasihyperbolicIsometry Ω (f '' Ω) f → IsMobiusMapOn f Ω

/-- **Self-similar rigidity** (`def:similarity-rigidity`): every surjective quasihyperbolic
self-isometry of $\Omega$ is the restriction of a Euclidean similarity. -/
def IsSelfSimilarRigid {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ω : Set E) : Prop :=
  ∀ f : E → E, IsQuasihyperbolicIsometry Ω Ω f → IsEuclideanSimilarityOn f Ω

/-- **Self-Möbius rigidity** (`def:similarity-rigidity`): every surjective quasihyperbolic
self-isometry of $\Omega$ is the restriction of a Möbius transformation. -/
def IsSelfMobiusRigid {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ω : Set E) : Prop :=
  ∀ f : E → E, IsQuasihyperbolicIsometry Ω Ω f → IsMobiusMapOn f Ω

end SimilaritiesAndMobius

/-! ### 4. Converse quasihyperbolic isometries (`ex:main-example`, `thm:main`) -/

section ConverseIsometries

/-- Every Euclidean similarity is a quasihyperbolic isometry onto its image. -/
theorem isQuasihyperbolicIsometry_of_similarity {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : E → E} (hS : IsEuclideanSimilarity S) (Ω : Set E) :
    IsQuasihyperbolicIsometry Ω (S '' Ω) S := by
  obtain ⟨c, Q, b, hc, hSeq⟩ := hS
  have hS_fun : S = fun z ↦ b + c • Q z := funext hSeq
  have hinj : Function.Injective S := by
    intro x y hxy
    have h1 : b + c • Q x = b + c • Q y := by rw [← hSeq x, ← hSeq y, hxy]
    exact Q.injective (smul_right_injective E hc.ne' (add_left_cancel h1))
  refine ⟨hinj.injOn.bijOn_image, fun x _ y _ ↦ ?_⟩
  rw [hS_fun]
  exact Metric.quasihyperbolicDist_similarity b hc Q Ω x y

/-- Every complex affine similarity $z \mapsto a z + b$ ($a \neq 0$) is a quasihyperbolic
isometry onto its image. -/
theorem isQuasihyperbolicIsometry_affine_complex {a b : ℂ} (ha : a ≠ 0) (Ω : Set ℂ) :
    IsQuasihyperbolicIsometry Ω ((fun z ↦ a * z + b) '' Ω) (fun z ↦ a * z + b) :=
  isQuasihyperbolicIsometry_of_similarity
    (isEuclideanSimilarity_complex_iff.mpr ⟨a, b, ha, Or.inl fun _ ↦ rfl⟩) Ω

/-- Every complex conjugate-affine similarity $z \mapsto a \overline{z} + b$ ($a \neq 0$) is a
quasihyperbolic isometry onto its image. -/
theorem isQuasihyperbolicIsometry_conj_affine_complex {a b : ℂ} (ha : a ≠ 0) (Ω : Set ℂ) :
    IsQuasihyperbolicIsometry Ω ((fun z ↦ a * star z + b) '' Ω) (fun z ↦ a * star z + b) :=
  isQuasihyperbolicIsometry_of_similarity
    (isEuclideanSimilarity_complex_iff.mpr ⟨a, b, ha, Or.inr fun _ ↦ rfl⟩) Ω

private theorem isQuasihyperbolicIsometry_inv_zero :
    IsQuasihyperbolicIsometry ({0}ᶜ : Set ℂ) ({0}ᶜ : Set ℂ) Inv.inv := by
  let s : Set ℂ := {0}ᶜ
  have hs : IsOpen s := isClosed_singleton.isOpen_compl
  have hbij : Set.BijOn Inv.inv s s := by
    refine ⟨fun z hz ↦ inv_ne_zero hz, fun z₁ _ z₂ _ h ↦ inv_injective h,
      fun z hz ↦ ⟨z⁻¹, inv_ne_zero hz, inv_inv z⟩⟩
  have hdiff : DifferentiableOn ℂ (Inv.inv : ℂ → ℂ) s :=
    differentiableOn_inv
  have han : AnalyticOnNhd ℂ (Inv.inv : ℂ → ℂ) s := DifferentiableOn.analyticOnNhd hdiff hs
  have hc1 : ContDiffOn ℝ 1 (Inv.inv : ℂ → ℂ) s :=
    (han.contDiffOn hs.uniqueDiffOn).restrict_scalars ℝ
  have hlam : ∀ z ∈ s, (0 : ℝ) < ‖z‖⁻¹ ^ 2 := fun z hz ↦ by
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
    positivity
  have hdf : ∀ z ∈ s, ∀ v : ℂ, ‖fderiv ℝ (Inv.inv : ℂ → ℂ) z v‖ = (‖z‖⁻¹ ^ 2) * ‖v‖ := by
    intro z hz v
    have hcd : HasDerivAt (Inv.inv : ℂ → ℂ) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hz
    have hfd : HasFDerivAt (Inv.inv : ℂ → ℂ)
        ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (-(z ^ 2)⁻¹)).restrictScalars
          ℝ) z :=
      hcd.hasFDerivAt.restrictScalars ℝ
    rw [hfd.fderiv]
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, norm_mul, norm_neg, norm_inv, norm_pow,
      inv_pow]
    ring
  have hbd : ∀ z ∈ s, Metric.boundaryDist s z⁻¹ = (‖z‖⁻¹ ^ 2) * Metric.boundaryDist s z := by
    intro z hz
    simp only [s, Metric.boundaryDist_compl_singleton, dist_zero_right, norm_inv]
    have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    field_simp
  refine ⟨hbij, fun x hx y hy ↦ ?_⟩
  exact Metric.quasihyperbolicDist_eq_of_c1_diffeo hs hs hc1 hc1 hbij.mapsTo hbij.mapsTo
    (fun z _ ↦ inv_inv z) (fun z _ ↦ inv_inv z) hlam hdf hbd hx hy

/-- Every reciprocal map $z \mapsto B + A / (z - p)$ ($A \neq 0$) on the punctured plane
$\mathbb{C} \setminus \{p\}$ is a quasihyperbolic isometry onto $\mathbb{C} \setminus \{B\}$. -/
theorem isQuasihyperbolicIsometry_inv_compl_singleton {A : ℂ} (hA : A ≠ 0) (B p : ℂ) :
    IsQuasihyperbolicIsometry ({p}ᶜ : Set ℂ) ({B}ᶜ : Set ℂ) (fun z ↦ B + A / (z - p)) := by
  have h1 : IsQuasihyperbolicIsometry ({p}ᶜ : Set ℂ) ({0}ᶜ : Set ℂ) (fun z ↦ z - p) := by
    have himg : (fun z : ℂ ↦ 1 * z + (-p)) '' ({p}ᶜ : Set ℂ) = ({0}ᶜ : Set ℂ) := by
      ext w
      simp only [mem_image, mem_compl_iff, mem_singleton_iff, one_mul]
      exact ⟨fun ⟨z, hz, h⟩ ↦ h ▸ sub_ne_zero.mpr hz,
        fun hw ↦ ⟨w + p, by simpa using hw, add_sub_cancel_right w p⟩⟩
    have h := isQuasihyperbolicIsometry_affine_complex one_ne_zero ({p}ᶜ : Set ℂ) (b := -p)
    have heq : (fun z : ℂ ↦ 1 * z + -p) = fun z ↦ z - p := by ext z; ring
    rw [heq] at h; convert h using 1; rw [← himg]; ext z; simp [sub_eq_add_neg]
  have h3 : IsQuasihyperbolicIsometry ({0}ᶜ : Set ℂ) ({B}ᶜ : Set ℂ) (fun w ↦ A * w + B) := by
    have himg : (fun w : ℂ ↦ A * w + B) '' ({0}ᶜ : Set ℂ) = ({B}ᶜ : Set ℂ) := by
      ext ξ
      simp only [mem_image, mem_compl_iff, mem_singleton_iff]
      refine ⟨fun ⟨w, hw, h⟩ heq ↦
        hw ((mul_eq_zero.mp (add_eq_right.mp (h.trans heq))).resolve_left hA),
        fun hξ ↦ ⟨(ξ - B) / A, div_ne_zero (sub_ne_zero.mpr hξ) hA,
          by rw [mul_div_cancel₀ _ hA, sub_add_cancel]⟩⟩
    simpa [himg] using isQuasihyperbolicIsometry_affine_complex hA ({0}ᶜ : Set ℂ) (b := B)
  exact (h3.comp (isQuasihyperbolicIsometry_inv_zero.comp h1)).congr fun z _ ↦ by
    simp only [Function.comp_apply]; ring

private theorem isQuasihyperbolicIsometry_spiralPower_normalized {σ θ α : ℝ} (hα : 0 < α)
    (hα2 : α ≤ 2 * Real.pi) :
    IsQuasihyperbolicIsometry (spiralDomain σ θ α) (domainConj (spiralDomain σ θ α))
      (spiralPower σ θ α) := by
  let D : Set ℂ := spiralDomain σ θ α
  let D' : Set ℂ := domainConj D
  have hD : IsOpen D := isOpen_spiralDomain σ θ α
  have hD' : IsOpen D' := isOpen_domainConj hD
  let f : ℂ → ℂ := spiralPower σ θ α
  let g : ℂ → ℂ := fun ζ ↦
    Complex.exp ((spiralParam σ)⁻¹ * star (spiralLog σ θ α (star ζ)))
  have hbij : Set.BijOn f D D' := bijOn_spiralPower hα hα2
  have han_f : AnalyticOnNhd ℂ f D := analyticOnNhd_spiralPower hα hα2
  have hc1_f : ContDiffOn ℝ 1 f D := (han_f.contDiffOn hD.uniqueDiffOn).restrict_scalars ℝ
  have hlog_c1 : ContDiffOn ℝ 1 (spiralLog σ θ α) D :=
    ((analyticOnNhd_spiralLog hα hα2).contDiffOn hD.uniqueDiffOn).restrict_scalars ℝ
  have hc1_g : ContDiffOn ℝ 1 g D' := by
    have hconj_c1 : ContDiff ℝ 1 (Complex.conjLIE : ℂ → ℂ) := Complex.conjLIE.contDiff
    have hcomp1 : ContDiffOn ℝ 1 (fun ζ ↦ spiralLog σ θ α (Complex.conjLIE ζ)) D' :=
      hlog_c1.comp hconj_c1.contDiffOn fun ζ hζ ↦ by simpa [D'] using hζ
    have hcomp2 : ContDiffOn ℝ 1 (fun ζ ↦ Complex.conjLIE (spiralLog σ θ α (Complex.conjLIE ζ)))
        D' := hconj_c1.comp_contDiffOn hcomp1
    have hcomp3 : ContDiffOn ℝ 1
        (fun ζ ↦ (spiralParam σ)⁻¹ * Complex.conjLIE (spiralLog σ θ α (Complex.conjLIE ζ))) D' :=
      contDiffOn_const.mul hcomp2
    exact (Complex.contDiff_exp (𝕜 := ℝ) (n := 1)).comp_contDiffOn hcomp3
  have inv_mul_mem_strip : ∀ ζ ∈ D',
      (spiralParam σ)⁻¹ * star (spiralLog σ θ α (star ζ)) ∈ spiralStrip σ θ α := by
    intro ζ hζ
    have hmem_conj : spiralParam σ * ((spiralParam σ)⁻¹ * star (spiralLog σ θ α (star ζ))) ∈
        domainConj (spiralStrip σ θ α) := by
      rw [mul_inv_cancel_left₀ (spiralParam_ne_zero σ), mem_domainConj, star_star]
      exact spiralLog_mem_spiralStrip (mem_domainConj.mp hζ)
    rw [← spiralParam_image_spiralStrip] at hmem_conj
    obtain ⟨u, hu, hu_eq⟩ := hmem_conj
    dsimp only at hu_eq
    have heq : u = (spiralParam σ)⁻¹ * star (spiralLog σ θ α (star ζ)) :=
      mul_right_injective₀ (spiralParam_ne_zero σ)
        (by dsimp only; rw [hu_eq, mul_inv_cancel_left₀ (spiralParam_ne_zero σ)])
    exact heq ▸ hu
  have hg_maps : MapsTo g D' D := fun ζ hζ ↦ ⟨_, inv_mul_mem_strip ζ hζ, rfl⟩
  have hgf : LeftInvOn g f D := fun z hz ↦ by
    have hstar_eq : star (f z) =
        Complex.exp (star (spiralParam σ * spiralLog σ θ α z)) := by
      simp only [f, spiralPower, Complex.star_def, Complex.exp_conj]
    have hmem_strip : star (spiralParam σ * spiralLog σ θ α z) ∈ spiralStrip σ θ α := by
      rw [star_mul, star_spiralParam, mul_comm]
      have h1 : spiralParam σ * spiralLog σ θ α z ∈ domainConj (spiralStrip σ θ α) := by
        rw [← spiralParam_image_spiralStrip]
        exact ⟨spiralLog σ θ α z, spiralLog_mem_spiralStrip hz, rfl⟩
      simpa only [star_mul, star_spiralParam, mul_comm] using mem_domainConj.mp h1
    have hlog_star : spiralLog σ θ α (star (f z)) =
        star (spiralParam σ * spiralLog σ θ α z) := by
      rw [hstar_eq]
      exact spiralLog_exp hα hα2 hmem_strip
    dsimp only [g]
    rw [hlog_star, star_star, inv_mul_cancel_left₀ (spiralParam_ne_zero σ), exp_spiralLog hz]
  have hfg : RightInvOn g f D' := fun ζ hζ ↦ by
    have harg_mem := inv_mul_mem_strip ζ hζ
    dsimp only [f, g, spiralPower]
    rw [spiralLog_exp hα hα2 harg_mem, mul_inv_cancel_left₀ (spiralParam_ne_zero σ)]
    have hexp_star : Complex.exp (star (spiralLog σ θ α (star ζ))) = ζ := by
      rw [Complex.star_def, Complex.exp_conj, ← Complex.star_def,
        exp_spiralLog (mem_domainConj.mp hζ), star_star]
    exact hexp_star
  have hlam : ∀ z ∈ D, 0 < ‖deriv f z‖ := fun z hz ↦ by
    have hz0 : z ≠ 0 := fun h0 ↦ zero_notMem_spiralDomain σ θ α (h0 ▸ hz)
    have hf0 : f z ≠ 0 := Complex.exp_ne_zero _
    rw [deriv_spiralPower hα hα2 hz]
    exact norm_pos_iff.mpr (div_ne_zero (mul_ne_zero (spiralParam_ne_zero σ) hf0) hz0)
  have hdf : ∀ z ∈ D, ∀ v : ℂ, ‖fderiv ℝ f z v‖ = ‖deriv f z‖ * ‖v‖ := fun z hz v ↦ by
    have hd : HasDerivAt f (deriv f z) z := by
      rw [deriv_spiralPower hα hα2 hz]
      exact hasDerivAt_spiralPower hα hα2 hz
    have hfd : HasFDerivAt f
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars ℝ) z :=
      hd.hasFDerivAt.restrictScalars ℝ
    rw [hfd.fderiv]
    simp [mul_comm]
  have hbd : ∀ z ∈ D, Metric.boundaryDist D' (f z) = ‖deriv f z‖ * Metric.boundaryDist D z :=
    fun z hz ↦ boundaryDist_spiralPower hα hα2 hz
  refine ⟨hbij, fun x hx y hy ↦ ?_⟩
  exact Metric.quasihyperbolicDist_eq_of_c1_diffeo hD hD' hc1_f hc1_g hbij.mapsTo hg_maps hgf hfg
    hlam hdf hbd hx hy

/-- Every spiral-power map $z \mapsto B + A \exp(\lambda_\sigma L_{\sigma,\theta,\alpha}(z - p))$
($A \neq 0$, $0 < \alpha \le 2\pi$, $\sigma \in \mathbb{R}$) is a quasihyperbolic isometry from
$p + D_{\sigma,\theta,\alpha}$ onto $B + A\,D_{\sigma,\theta,\alpha}^*$. -/
theorem isQuasihyperbolicIsometry_spiralPower {A : ℂ} (hA : A ≠ 0) (B p : ℂ) {σ θ α : ℝ}
    (hα : 0 < α) (hα2 : α ≤ 2 * Real.pi) :
    IsQuasihyperbolicIsometry ((p + ·) '' spiralDomain σ θ α)
      ((fun w ↦ A * w + B) '' domainConj (spiralDomain σ θ α))
      (fun z ↦ B + A * spiralPower σ θ α (z - p)) := by
  have h1 : IsQuasihyperbolicIsometry ((p + ·) '' spiralDomain σ θ α) (spiralDomain σ θ α)
      (fun z ↦ z - p) := by
    have himg : (fun z : ℂ ↦ 1 * z + (-p)) '' ((p + ·) '' spiralDomain σ θ α) =
        spiralDomain σ θ α := by
      ext w
      simp only [mem_image, one_mul]
      exact ⟨fun ⟨_, ⟨u, hu, h1⟩, h2⟩ ↦ by simpa [← h1, ← h2] using hu,
        fun hw ↦ ⟨p + w, ⟨w, hw, rfl⟩, by ring⟩⟩
    have h := isQuasihyperbolicIsometry_affine_complex one_ne_zero
      ((p + ·) '' spiralDomain σ θ α) (b := -p)
    have heq : (fun z : ℂ ↦ 1 * z + -p) = fun z ↦ z - p := by ext z; ring
    rw [himg, heq] at h; exact h
  have h3 := isQuasihyperbolicIsometry_affine_complex hA (domainConj (spiralDomain σ θ α)) (b := B)
  exact (h3.comp ((isQuasihyperbolicIsometry_spiralPower_normalized hα hα2).comp h1)).congr
    fun z _ ↦ by simp only [Function.comp_apply]; ring

/-- Every reciprocal map $z \mapsto B + A / (z - p)$ ($A \neq 0$) on a sector
$p + D_{0,\theta,\alpha}$ ($0 < \alpha \le 2\pi$) is a quasihyperbolic isometry onto
$B + A\,D_{0,\theta,\alpha}^*$. -/
theorem isQuasihyperbolicIsometry_reciprocal_sector {A : ℂ} (hA : A ≠ 0) (B p : ℂ) {θ α : ℝ}
    (hα : 0 < α) (hα2 : α ≤ 2 * Real.pi) :
    IsQuasihyperbolicIsometry ((p + ·) '' spiralDomain 0 θ α)
      ((fun w ↦ A * w + B) '' domainConj (spiralDomain 0 θ α))
      (fun z ↦ B + A / (z - p)) := by
  refine (isQuasihyperbolicIsometry_spiralPower hA B p hα hα2 (σ := 0)).congr fun z hz ↦ ?_
  obtain ⟨u, hu, rfl⟩ := hz
  have hu' : (p + u) - p ∈ spiralDomain 0 θ α := by simpa using hu
  dsimp only
  rw [spiralPower_def, spiralParam_zero, neg_one_mul, Complex.exp_neg, exp_spiralLog hu',
    add_sub_cancel_left, div_eq_mul_inv]

end ConverseIsometries

end

end Arxiv261124282
