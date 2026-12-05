module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongseok Namkoong, "Local Sensitivity Under
   Transport Restrictions", arXiv:2606.04276, https://arxiv.org/abs/2606.04276. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04276.CausalGradient
public import Papers.arxiv_2606_04276.CausalSlope
public import Papers.arxiv_2606_04276.InductiveBias

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Known-Propensity Velocity Subspace and the Sensitivity Gap over Hahn Variance Invariance

This module formalizes Subsection 3.1 (`sec:known-prop`) of
`causal.tex` under standard Lean axioms:

1. **Propensity advection and pointwise vs global orthogonality**: `hasDerivAt_propensity_advect`
   shows $\frac{d}{dt}\pi_0(x + t v_x)\big|_{t=0} = \langle v_x, \nabla\pi_0(x)\rangle$. We define
   both the pointwise level-set tangent subspace `knownPropensitySubspace`
   ($\langle v_x(o), \nabla\pi_0(o_X)\rangle = 0$ a.e.) and the weaker global orthogonality
   subspace `globalPropensityOrthSubspace` ($\mathbb{E}\langle v_x, \nabla\pi_0\rangle = 0$), and
   prove `exists_globalPropensityOrth_not_knownPropensity`.
2. **Explicit orthogonal projection and closedness**: via the pointwise orthogonal projection
   `projKnownPropVec` and its $L^2(P_0)$ continuous linear projection operator `projKnownPropCLM`,
   we prove `isClosed_knownPropensitySubspace` and `starProjection_knownPropensitySubspace`.
3. **Known-propensity sensitivity and the sensitivity gap**: we prove the exact closed-form
   known-propensity sensitivity `localSensitivity_knownPropensitySubspace_sq` (`eq:known-pi-sens`),
   the non-negative sensitivity drop `inductiveBiasGap_knownPropensitySubspace` (`eq:hahn-gap`),
   the exact strict-positivity characterization `inductiveBiasGap_knownPropensitySubspace_pos_iff`
   via Fermat's local maximum theorem ($\pi_0 \le 1$ on open support forces $\pi_0 < 1$ wherever
   $\nabla\pi_0 \ne 0$), and the randomized-trial edge case
   `inductiveBiasGap_knownPropensitySubspace_eq_zero_of_const_propensity`.

## Main declarations

- `Papers.arxiv_2606_04276.hasDerivAt_propensity_advect`,
  `Papers.arxiv_2606_04276.orthComplementProj`, `Papers.arxiv_2606_04276.orthParallelProj`,
  `Papers.arxiv_2606_04276.knownPropensitySubspace`,
  `Papers.arxiv_2606_04276.globalPropensityOrthSubspace`,
  `Papers.arxiv_2606_04276.exists_globalPropensityOrth_not_knownPropensity`.
- `Papers.arxiv_2606_04276.projKnownPropCLM`,
  `Papers.arxiv_2606_04276.isClosed_knownPropensitySubspace`,
  `Papers.arxiv_2606_04276.starProjection_knownPropensitySubspace`.
- `Papers.arxiv_2606_04276.localSensitivity_knownPropensitySubspace_sq`,
  `Papers.arxiv_2606_04276.inductiveBiasGap_knownPropensitySubspace`,
  `Papers.arxiv_2606_04276.inductiveBiasGap_knownPropensitySubspace_pos_iff`,
  `Papers.arxiv_2606_04276.inductiveBiasGap_knownPropensitySubspace_eq_zero_of_const_propensity`,
  `Papers.arxiv_2606_04276.localSensitivity_knownPropensitySubspace_eq_full_reg_iff`.

## Source correspondence

Source: `causal.tex`.

- `\label{sec:known-prop}`: `hasDerivAt_propensity_advect`, `knownPropensitySubspace`,
  `globalPropensityOrthSubspace`,
  `exists_globalPropensityOrth_not_knownPropensity`.
- `\label{eq:known-pi-sens}`: `localSensitivity_knownPropensitySubspace_sq`.
- `\label{eq:hahn-gap}`: `inductiveBiasGap_knownPropensitySubspace`,
  `inductiveBiasGap_knownPropensitySubspace_pos_iff`,
  `inductiveBiasGap_knownPropensitySubspace_eq_zero_of_const_propensity`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter InnerProductSpace
open scoped ENNReal Gradient InnerProductSpace ProbabilityTheory Topology

namespace Papers.arxiv_2606_04276

section PointwiseOrthogonalProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Propensity advection along a covariate displacement**: for any differentiable propensity
$\pi_0 : E \to \mathbb{R}$ and displacement vector $v_x \in E$,
$t \mapsto \pi_0(x + t v_x)$ has derivative $\langle v_x, \nabla \pi_0(x) \rangle$ at $t = 0$. -/
theorem hasDerivAt_propensity_advect [CompleteSpace E] {π₀ : E → ℝ} {x : E}
    (hπ : DifferentiableAt ℝ π₀ x) (vx : E) :
    HasDerivAt (fun t : ℝ ↦ π₀ (x + t • vx)) (inner ℝ vx (∇ π₀ x)) 0 := by
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • vx) vx 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const vx).const_add x
  have hπ' : HasFDerivAt π₀ (fderiv ℝ π₀ (x + (0 : ℝ) • vx)) (x + (0 : ℝ) • vx) := by
    simpa only [zero_smul, add_zero] using hπ.hasFDerivAt
  have hc := hπ'.comp_hasDerivAt 0 hl
  have hgd : fderiv ℝ π₀ (x + (0 : ℝ) • vx) vx = inner ℝ vx (∇ π₀ x) := by
    simp only [zero_smul, add_zero]
    rw [gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  simpa only [Function.comp_def, hgd] using hc

/-- Pointwise projection of $u \in E$ onto the orthogonal complement $(\mathbb{R} g)^\perp$ of a
vector $g \in E$. -/
def orthComplementProj (g u : E) : E :=
  u - (inner ℝ u g / ‖g‖ ^ 2) • g

/-- Definitional unfolding of `orthComplementProj`. -/
lemma orthComplementProj_def (g u : E) :
    orthComplementProj g u = u - (inner ℝ u g / ‖g‖ ^ 2) • g := rfl

/-- Pointwise projection of $u \in E$ onto the line $\mathbb{R} g$ spanned by $g \in E$. -/
def orthParallelProj (g u : E) : E :=
  (inner ℝ u g / ‖g‖ ^ 2) • g

/-- Definitional unfolding of `orthParallelProj`. -/
lemma orthParallelProj_def (g u : E) :
    orthParallelProj g u = (inner ℝ u g / ‖g‖ ^ 2) • g := rfl

@[simp]
theorem orthComplementProj_zero_left (u : E) : orthComplementProj 0 u = u := by
  simp [orthComplementProj]

@[simp]
theorem orthParallelProj_zero_left (u : E) : orthParallelProj 0 u = 0 := by
  simp [orthParallelProj]

@[simp]
theorem orthComplementProj_add_orthParallelProj (g u : E) :
    orthComplementProj g u + orthParallelProj g u = u := by
  simp [orthComplementProj, orthParallelProj]

@[simp]
theorem orthComplementProj_self (g : E) : orthComplementProj g g = 0 := by
  by_cases hg : g = 0
  · simp [hg]
  · have hgn : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
    simp [orthComplementProj, div_self hgn]

@[simp]
theorem orthComplementProj_smul (g : E) (c : ℝ) (u : E) :
    orthComplementProj g (c • u) = c • orthComplementProj g u := by
  simp only [orthComplementProj, inner_smul_left, RCLike.conj_to_real, smul_sub, smul_smul]
  ring_nf

@[simp]
theorem orthComplementProj_add (g u v : E) :
    orthComplementProj g (u + v) = orthComplementProj g u + orthComplementProj g v := by
  simp only [orthComplementProj, inner_add_left, add_div, add_smul]
  abel

@[simp]
theorem inner_orthComplementProj_right (g u : E) :
    inner ℝ (orthComplementProj g u) g = 0 := by
  by_cases hg : g = 0
  · simp [hg]
  · have hgn : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
    simp only [orthComplementProj, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hgn, sub_self]

theorem inner_orthComplementProj_orthParallelProj (g u : E) :
    inner ℝ (orthComplementProj g u) (orthParallelProj g u) = 0 := by
  simp only [orthParallelProj, inner_smul_right, inner_orthComplementProj_right, mul_zero]

theorem norm_sq_eq_norm_orthComplementProj_sq_add_norm_orthParallelProj_sq (g u : E) :
    ‖u‖ ^ 2 = ‖orthComplementProj g u‖ ^ 2 + ‖orthParallelProj g u‖ ^ 2 := by
  have hsum := orthComplementProj_add_orthParallelProj g u
  conv_lhs => rw [← hsum]
  rw [norm_add_sq_real, inner_orthComplementProj_orthParallelProj, mul_zero, add_zero]

theorem norm_orthComplementProj_le (g u : E) : ‖orthComplementProj g u‖ ≤ ‖u‖ := by
  have h := norm_sq_eq_norm_orthComplementProj_sq_add_norm_orthParallelProj_sq g u
  have hsq : ‖orthComplementProj g u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    linarith [sq_nonneg ‖orthParallelProj g u‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem norm_orthParallelProj_le (g u : E) : ‖orthParallelProj g u‖ ≤ ‖u‖ := by
  have h := norm_sq_eq_norm_orthComplementProj_sq_add_norm_orthParallelProj_sq g u
  have hsq : ‖orthParallelProj g u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    linarith [sq_nonneg ‖orthComplementProj g u‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem norm_orthParallelProj_sq (g u : E) :
    ‖orthParallelProj g u‖ ^ 2 = (inner ℝ u g) ^ 2 / ‖g‖ ^ 2 := by
  by_cases hg : g = 0
  · simp [hg]
  · have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
    simp only [orthParallelProj, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
    field_simp [hgn]

/-- Scale invariance of the parallel propensity-gradient projection (`sec:known-prop`):
$\Pi_{c g} u = \Pi_g u$ for any $c \ne 0$. -/
theorem orthParallelProj_smul_left {c : ℝ} (hc : c ≠ 0) (g u : E) :
    orthParallelProj (c • g) u = orthParallelProj g u := by
  simp only [orthParallelProj, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    smul_smul]
  congr 1
  field_simp [hc]

/-- Scale invariance of the tangential propensity-level-set projection (`sec:known-prop`):
$\Pi_{(c g)^\perp} u = \Pi_{g^\perp} u$ for any $c \ne 0$. -/
theorem orthComplementProj_smul_left {c : ℝ} (hc : c ≠ 0) (g u : E) :
    orthComplementProj (c • g) u = orthComplementProj g u := by
  have h1 := orthComplementProj_add_orthParallelProj (c • g) u
  have h2 := orthComplementProj_add_orthParallelProj g u
  rw [orthParallelProj_smul_left hc] at h1
  exact eq_of_sub_eq_zero (by rw [sub_eq_zero]; exact add_right_cancel (h1.trans h2.symm))

theorem orthParallelProj_eq_zero_iff {g u : E} :
    orthParallelProj g u = 0 ↔ g = 0 ∨ inner ℝ u g = 0 := by
  by_cases hg : g = 0
  · simp [hg]
  · have hgn : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
    simp only [orthParallelProj, smul_eq_zero, div_eq_zero_iff, hgn, or_false, hg, false_or]

theorem orthComplementProj_eq_self_iff {g u : E} :
    orthComplementProj g u = u ↔ inner ℝ u g = 0 := by
  by_cases hg : g = 0
  · simp [hg]
  · have hgn : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
    simp only [orthComplementProj, sub_eq_self, smul_eq_zero, div_eq_zero_iff, hgn, or_false,
      hg]

theorem measurable_orthComplementProj [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] :
    Measurable (fun p : E × E ↦ orthComplementProj p.1 p.2) := by
  have hin : Measurable (fun p : E × E ↦ inner ℝ p.2 p.1) :=
    continuous_inner.measurable.comp (measurable_snd.prodMk measurable_fst)
  have hden : Measurable (fun p : E × E ↦ ‖p.1‖ ^ 2) :=
    (continuous_norm.measurable.comp measurable_fst).pow_const 2
  exact measurable_snd.sub ((hin.div hden).smul measurable_fst)

theorem measurable_orthParallelProj [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] :
    Measurable (fun p : E × E ↦ orthParallelProj p.1 p.2) := by
  have hin : Measurable (fun p : E × E ↦ inner ℝ p.2 p.1) :=
    continuous_inner.measurable.comp (measurable_snd.prodMk measurable_fst)
  have hden : Measurable (fun p : E × E ↦ ‖p.1‖ ^ 2) :=
    (continuous_norm.measurable.comp measurable_fst).pow_const 2
  exact (hin.div hden).smul measurable_fst

/-- Pointwise projection of a spatial velocity $(v_x, v_y) \in E \times \mathbb{R}$ onto the
tangent hyperplane $\{(v_x, v_y) : \langle v_x, g \rangle = 0\}$ preserving $v_y$. -/
def projKnownPropVec (g : E) (z : WithLp 2 (E × ℝ)) : WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 (orthComplementProj g (WithLp.ofLp z).1, (WithLp.ofLp z).2)

@[simp]
theorem projKnownPropVec_fst (g : E) (z : WithLp 2 (E × ℝ)) :
    (projKnownPropVec g z).fst = orthComplementProj g z.fst := rfl

theorem projKnownPropVec_ofLp_fst (g : E) (z : WithLp 2 (E × ℝ)) :
    (WithLp.ofLp (projKnownPropVec g z)).1 = orthComplementProj g (WithLp.ofLp z).1 := rfl

@[simp]
theorem projKnownPropVec_snd (g : E) (z : WithLp 2 (E × ℝ)) :
    (projKnownPropVec g z).snd = z.snd := rfl

theorem projKnownPropVec_ofLp_snd (g : E) (z : WithLp 2 (E × ℝ)) :
    (WithLp.ofLp (projKnownPropVec g z)).2 = (WithLp.ofLp z).2 := rfl

@[simp]
theorem projKnownPropVec_add (g : E) (z w : WithLp 2 (E × ℝ)) :
    projKnownPropVec g (z + w) = projKnownPropVec g z + projKnownPropVec g w := by
  apply WithLp.ofLp_injective
  ext <;> simp [projKnownPropVec]

@[simp]
theorem projKnownPropVec_smul (g : E) (c : ℝ) (z : WithLp 2 (E × ℝ)) :
    projKnownPropVec g (c • z) = c • projKnownPropVec g z := by
  apply WithLp.ofLp_injective
  ext <;> simp [projKnownPropVec]

theorem norm_projKnownPropVec_le (g : E) (z : WithLp 2 (E × ℝ)) :
    ‖projKnownPropVec g z‖ ≤ ‖z‖ := by
  have hsq : ‖projKnownPropVec g z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(WithLp.ofLp (projKnownPropVec g z)).1‖ ^ 2 +
        ‖(WithLp.ofLp (projKnownPropVec g z)).2‖ ^ 2 ≤
      ‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2
    rw [projKnownPropVec_ofLp_fst, projKnownPropVec_ofLp_snd]
    have hle : ‖orthComplementProj g (WithLp.ofLp z).1‖ ^ 2 ≤ ‖(WithLp.ofLp z).1‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_orthComplementProj_le g _)
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem inner_projKnownPropVec_sub_self (g : E) (z w : WithLp 2 (E × ℝ))
    (hw : inner ℝ (WithLp.ofLp w).1 g = 0) :
    inner ℝ (z - projKnownPropVec g z) w = 0 := by
  rw [WithLp.prod_inner_apply]
  change inner ℝ (WithLp.ofLp (z - projKnownPropVec g z)).1 (WithLp.ofLp w).1 +
      inner ℝ (WithLp.ofLp (z - projKnownPropVec g z)).2 (WithLp.ofLp w).2 = 0
  simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, projKnownPropVec_ofLp_fst,
    projKnownPropVec_ofLp_snd, sub_self, inner_zero_left, add_zero]
  have hsub : (WithLp.ofLp z).1 - orthComplementProj g (WithLp.ofLp z).1 =
      (inner ℝ (WithLp.ofLp z).1 g / ‖g‖ ^ 2) • g := by
    simp [orthComplementProj]
  have hgw : inner ℝ g (WithLp.ofLp w).1 = 0 := by rw [real_inner_comm]; exact hw
  rw [hsub, inner_smul_left, RCLike.conj_to_real, hgw, mul_zero]

theorem projKnownPropVec_eq_self_iff {g : E} {z : WithLp 2 (E × ℝ)} :
    projKnownPropVec g z = z ↔ inner ℝ (WithLp.ofLp z).1 g = 0 := by
  constructor
  · intro h
    have h1 : (WithLp.ofLp (projKnownPropVec g z)).1 = (WithLp.ofLp z).1 :=
      congrArg (fun u ↦ (WithLp.ofLp u).1) h
    rw [projKnownPropVec_ofLp_fst, orthComplementProj_eq_self_iff] at h1
    exact h1
  · intro h
    apply WithLp.ofLp_injective
    ext
    · change orthComplementProj g (WithLp.ofLp z).1 = (WithLp.ofLp z).1
      exact orthComplementProj_eq_self_iff.mpr h
    · rfl

end PointwiseOrthogonalProjections

section KnownPropensitySubspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- **Known-propensity velocity subspace** $\mathcal{T}^{\mathrm{known}\text{-}\pi}$:
$L^2(P_0)$ velocity fields $v = (v_x, v_y)$ whose covariate velocity satisfies the pointwise
level-set tangency condition $\langle v_x(o), \nabla \pi_0(o_X) \rangle = 0$ $P_0$-a.e. -/
def knownPropensitySubspace (P₀ : Measure (E × Bool × ℝ)) (π₀ : E → ℝ) :
    Submodule ℝ (Lp (WithLp 2 (E × ℝ)) 2 P₀) where
  carrier := {v | ∀ᵐ o ∂P₀, inner ℝ (WithLp.ofLp (v o)).1 (∇ π₀ o.1) = 0}
  add_mem' {u v} hu hv := by
    filter_upwards [hu, hv, Lp.coeFn_add u v] with o huo hvo hadd
    simp only [hadd, Pi.add_apply, WithLp.ofLp_add, Prod.fst_add, inner_add_left, huo, hvo,
      add_zero]
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero (WithLp 2 (E × ℝ)) 2 P₀] with o ho
    change inner ℝ (WithLp.ofLp ((0 : Lp (WithLp 2 (E × ℝ)) 2 P₀) o)).1 (∇ π₀ o.1) = 0
    rw [ho]
    simp
  smul_mem' c {v} hv := by
    filter_upwards [hv, Lp.coeFn_smul c v] with o hvo hsm
    change inner ℝ (WithLp.ofLp ((c • v : Lp (WithLp 2 (E × ℝ)) 2 P₀) o)).1 (∇ π₀ o.1) = 0
    rw [hsm, Pi.smul_apply, WithLp.ofLp_smul]
    change inner ℝ (c • (WithLp.ofLp (v o)).1) (∇ π₀ o.1) = 0
    rw [inner_smul_left, RCLike.conj_to_real, hvo, mul_zero]

omit [BorelSpace E] [SecondCountableTopology E] in
/-- Definitional unfolding of `knownPropensitySubspace`. -/
lemma knownPropensitySubspace_def (P₀ : Measure (E × Bool × ℝ)) (π₀ : E → ℝ) :
    (knownPropensitySubspace P₀ π₀ : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀)) =
      {v | ∀ᵐ o ∂P₀, inner ℝ (WithLp.ofLp (v o)).1 (∇ π₀ o.1) = 0} := rfl

omit [BorelSpace E] [SecondCountableTopology E] in
@[simp, grind =]
theorem mem_knownPropensitySubspace_iff {P₀ : Measure (E × Bool × ℝ)} {π₀ : E → ℝ}
    {v : Lp (WithLp 2 (E × ℝ)) 2 P₀} :
    v ∈ knownPropensitySubspace P₀ π₀ ↔
      ∀ᵐ o ∂P₀, inner ℝ (WithLp.ofLp (v o)).1 (∇ π₀ o.1) = 0 := Iff.rfl

private lemma integrable_inner_fst_grad_of_memLp {P₀ : Measure (E × Bool × ℝ)} (π₀ : E → ℝ)
    (hgradπ : MemLp (fun o : E × Bool × ℝ ↦ ∇ π₀ o.1) 2 P₀)
    (v : Lp (WithLp 2 (E × ℝ)) 2 P₀) :
    Integrable (fun o ↦ inner ℝ (WithLp.ofLp (v o)).1 (∇ π₀ o.1)) P₀ := by
  have hv₁ : MemLp (fun o : E × Bool × ℝ ↦ (WithLp.ofLp (v o)).1) 2 P₀ := by
    refine (Lp.memLp v).of_le_mul (c := 1) ?_ (Eventually.of_forall fun o ↦ ?_)
    · exact (measurable_fst.comp ((WithLp.measurable_ofLp 2 (E × ℝ)).comp
        (Lp.stronglyMeasurable v).measurable)).aestronglyMeasurable
    · rw [one_mul]
      have hsq : ‖(WithLp.ofLp (v o)).1‖ ^ 2 ≤ ‖v o‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖(WithLp.ofLp (v o)).1‖ ^ 2 ≤
          ‖(WithLp.ofLp (v o)).1‖ ^ 2 + ‖(WithLp.ofLp (v o)).2‖ ^ 2
        linarith [sq_nonneg ‖(WithLp.ofLp (v o)).2‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  exact (L2.integrable_inner (𝕜 := ℝ) hv₁.toLp hgradπ.toLp).congr (by
    filter_upwards [hv₁.coeFn_toLp, hgradπ.coeFn_toLp] with o h1 h2
    rw [h1, h2])

/-- Weaker global-orthogonality velocity subspace:
$\{v \in L^2(P_0) : \int \langle v_x(o), \nabla \pi_0(o_X) \rangle\,dP_0(o) = 0\}$,
which enforces orthogonality only on average rather than pointwise on propensity level sets. -/
def globalPropensityOrthSubspace (P₀ : Measure (E × Bool × ℝ)) (π₀ : E → ℝ)
    (hgradπ : MemLp (fun o : E × Bool × ℝ ↦ ∇ π₀ o.1) 2 P₀) :
    Submodule ℝ (Lp (WithLp 2 (E × ℝ)) 2 P₀) where
  carrier := {v | ∫ o, inner ℝ (WithLp.ofLp (v o)).1 (∇ π₀ o.1) ∂P₀ = 0}
  add_mem' {u v} hu hv := by
    change ∫ o, inner ℝ (WithLp.ofLp ((u + v : Lp (WithLp 2 (E × ℝ)) 2 P₀) o)).1
      (∇ π₀ o.1) ∂P₀ = 0
    have hae : (fun o ↦ inner ℝ (WithLp.ofLp ((u + v : Lp (WithLp 2 (E × ℝ)) 2 P₀) o)).1
        (∇ π₀ o.1)) =ᵐ[P₀]
        fun o ↦ inner ℝ (WithLp.ofLp (u o)).1 (∇ π₀ o.1) +
          inner ℝ (WithLp.ofLp (v o)).1 (∇ π₀ o.1) := by
      filter_upwards [Lp.coeFn_add u v] with o ho
      simp only [ho, Pi.add_apply, WithLp.ofLp_add, Prod.fst_add, inner_add_left]
    rw [integral_congr_ae hae, integral_add
      (integrable_inner_fst_grad_of_memLp π₀ hgradπ u)
      (integrable_inner_fst_grad_of_memLp π₀ hgradπ v), hu, hv, add_zero]
  zero_mem' := by
    change ∫ o, inner ℝ (WithLp.ofLp ((0 : Lp (WithLp 2 (E × ℝ)) 2 P₀) o)).1 (∇ π₀ o.1) ∂P₀ = 0
    have hae : (fun o ↦ inner ℝ (WithLp.ofLp ((0 : Lp (WithLp 2 (E × ℝ)) 2 P₀) o)).1
        (∇ π₀ o.1)) =ᵐ[P₀] fun _ ↦ 0 := by
      filter_upwards [Lp.coeFn_zero (WithLp 2 (E × ℝ)) 2 P₀] with o ho
      rw [ho]
      simp
    rw [integral_congr_ae hae, integral_zero]
  smul_mem' c {v} hv := by
    change ∫ o, inner ℝ (WithLp.ofLp ((c • v : Lp (WithLp 2 (E × ℝ)) 2 P₀) o)).1
      (∇ π₀ o.1) ∂P₀ = 0
    have hae : (fun o ↦ inner ℝ (WithLp.ofLp ((c • v : Lp (WithLp 2 (E × ℝ)) 2 P₀) o)).1
        (∇ π₀ o.1)) =ᵐ[P₀]
        fun o ↦ c * inner ℝ (WithLp.ofLp (v o)).1 (∇ π₀ o.1) := by
      filter_upwards [Lp.coeFn_smul c v] with o ho
      rw [ho, Pi.smul_apply, WithLp.ofLp_smul]
      change inner ℝ (c • (WithLp.ofLp (v o)).1) (∇ π₀ o.1) =
        c * inner ℝ (WithLp.ofLp (v o)).1 (∇ π₀ o.1)
      rw [inner_smul_left, RCLike.conj_to_real]
    rw [integral_congr_ae hae, integral_const_mul, hv, mul_zero]

/-- Definitional unfolding of `globalPropensityOrthSubspace`. -/
lemma globalPropensityOrthSubspace_def (P₀ : Measure (E × Bool × ℝ)) (π₀ : E → ℝ)
    (hgradπ : MemLp (fun o : E × Bool × ℝ ↦ ∇ π₀ o.1) 2 P₀) :
    (globalPropensityOrthSubspace P₀ π₀ hgradπ : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀)) =
      {v | ∫ o, inner ℝ (WithLp.ofLp (v o)).1 (∇ π₀ o.1) ∂P₀ = 0} := rfl

/-- Membership characterization for `globalPropensityOrthSubspace`. -/
@[simp, grind =]
theorem mem_globalPropensityOrthSubspace_iff {P₀ : Measure (E × Bool × ℝ)} {π₀ : E → ℝ}
    {hgradπ : MemLp (fun o : E × Bool × ℝ ↦ ∇ π₀ o.1) 2 P₀}
    {v : Lp (WithLp 2 (E × ℝ)) 2 P₀} :
    v ∈ globalPropensityOrthSubspace P₀ π₀ hgradπ ↔
      ∫ o, inner ℝ (WithLp.ofLp (v o)).1 (∇ π₀ o.1) ∂P₀ = 0 := Iff.rfl

/-- Pointwise propensity orthogonality implies global propensity orthogonality. -/
theorem knownPropensitySubspace_le_globalPropensityOrthSubspace
    (P₀ : Measure (E × Bool × ℝ)) (π₀ : E → ℝ)
    (hgradπ : MemLp (fun o : E × Bool × ℝ ↦ ∇ π₀ o.1) 2 P₀) :
    knownPropensitySubspace P₀ π₀ ≤ globalPropensityOrthSubspace P₀ π₀ hgradπ := by
  intro v hv
  change ∫ o, inner ℝ (WithLp.ofLp (v o)).1 (∇ π₀ o.1) ∂P₀ = 0
  rw [integral_congr_ae ((mem_knownPropensitySubspace_iff.mp hv).mono fun _ ho ↦ ho),
    integral_zero]

/-- **Pointwise vs global propensity orthogonality separation**: on $\mathrm{Unif}(0, 1)$ with
$\pi_0(x) = \frac{1}{2} + \frac{1}{4} x$, the mean-zero displacement $v_x(x) = x - \frac{1}{2}$
belongs to `globalPropensityOrthSubspace` (raising $\pi_0$ on one half and lowering it on the
other so the average perturbation vanishes) yet fails `knownPropensitySubspace`. -/
theorem exists_globalPropensityOrth_not_knownPropensity :
    ∃ (P₀ : Measure (ℝ × Bool × ℝ)) (_ : IsProbabilityMeasure P₀) (π₀ : ℝ → ℝ)
      (hgradπ : MemLp (fun o : ℝ × Bool × ℝ ↦ ∇ π₀ o.1) 2 P₀)
      (v : Lp (WithLp 2 (ℝ × ℝ)) 2 P₀),
      v ∈ globalPropensityOrthSubspace P₀ π₀ hgradπ ∧
      v ∉ knownPropensitySubspace P₀ π₀ := by
  let f : ℝ → ℝ × Bool × ℝ := fun x ↦ (x, true, 0)
  have hf_meas : Measurable f := by fun_prop
  let P₀ : Measure (ℝ × Bool × ℝ) := unifIoo.map f
  have hP₀_prob : IsProbabilityMeasure P₀ :=
    ⟨by rw [Measure.map_apply hf_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let π₀ : ℝ → ℝ := fun x ↦ 1 / 2 + 1 / 4 * x
  have hgradπ_pt (x : ℝ) : ∇ π₀ x = 1 / 4 := by
    have hd : HasDerivAt π₀ (1 / 4 : ℝ) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * t) (1 / 4) x := by
        simpa using (hasDerivAt_id' x).const_mul (1 / 4 : ℝ)
      simpa [π₀] using h1.const_add (1 / 2 : ℝ)
    rw [gradient_eq_deriv', hd.deriv]
  have hgradπ : MemLp (fun o : ℝ × Bool × ℝ ↦ ∇ π₀ o.1) 2 P₀ := by
    simp_rw [hgradπ_pt]
    exact memLp_const (1 / 4 : ℝ)
  let vraw : ℝ × Bool × ℝ → WithLp 2 (ℝ × ℝ) := fun o ↦ WithLp.toLp 2 (o.1 - 1 / 2, 0)
  have hv_meas : Measurable vraw :=
    (WithLp.measurable_toLp 2 (ℝ × ℝ)).comp ((measurable_fst.sub measurable_const).prodMk
      measurable_const)
  have hP₀_ae : ∀ᵐ o ∂P₀, o.1 ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_iff]
    change P₀ {o : ℝ × Bool × ℝ | o.1 ∈ Set.Ioo (0 : ℝ) 1}ᶜ = 0
    have hm : MeasurableSet ({o : ℝ × Bool × ℝ | o.1 ∈ Set.Ioo (0 : ℝ) 1}ᶜ) :=
      (measurable_fst measurableSet_Ioo).compl
    rw [Measure.map_apply hf_meas hm, unifIoo_def, Measure.restrict_apply (hf_meas hm)]
    convert measure_empty (μ := volume)
    ext x
    simp [f]
  have hv_lp : MemLp vraw 2 P₀ := by
    refine MemLp.of_bound hv_meas.aestronglyMeasurable 1 ?_
    filter_upwards [hP₀_ae] with o ho
    have hsq : ‖vraw o‖ ^ 2 ≤ 1 ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖o.1 - 1 / 2‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 ≤ 1 ^ 2
      rw [norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, sq_abs]
      nlinarith [ho.1, ho.2]
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  let v : Lp (WithLp 2 (ℝ × ℝ)) 2 P₀ := hv_lp.toLp vraw
  refine ⟨P₀, hP₀_prob, π₀, hgradπ, v, ?_, ?_⟩
  · change ∫ o, inner ℝ (WithLp.ofLp (v o)).1 (∇ π₀ o.1) ∂P₀ = 0
    have hae : (fun o ↦ inner ℝ (WithLp.ofLp (v o)).1 (∇ π₀ o.1)) =ᵐ[P₀]
        fun o ↦ (o.1 - 1 / 2) * (1 / 4) := by
      filter_upwards [hv_lp.coeFn_toLp] with o ho
      rw [ho]
      change inner ℝ (o.1 - 1 / 2) (∇ π₀ o.1) = (o.1 - 1 / 2) * (1 / 4)
      rw [hgradπ_pt, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hae]
    have hm_int : Measurable (fun o : ℝ × Bool × ℝ ↦ (o.1 - 1 / 2) * (1 / 4 : ℝ)) :=
      (measurable_fst.sub measurable_const).mul measurable_const
    rw [integral_map hf_meas.aemeasurable hm_int.aestronglyMeasurable]
    simp only [f, integral_mul_const]
    rw [unifIoo_def, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) ^ 2 / 2) (x - 1 / 2) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 x := (hasDerivAt_id' x).sub_const _
      simpa using (h1.pow 2).div_const 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.sub continuous_const).intervalIntegrable 0 1)]
    norm_num
  · rw [mem_knownPropensitySubspace_iff]
    intro hae
    have hae2 : ∀ᵐ o ∂P₀, o.1 = 1 / 2 := by
      filter_upwards [hae, hv_lp.coeFn_toLp] with o ho1 ho2
      rw [ho2] at ho1
      change inner ℝ (o.1 - 1 / 2) (∇ π₀ o.1) = 0 at ho1
      rw [hgradπ_pt, RCLike.inner_apply, conj_trivial, mul_eq_zero] at ho1
      rcases ho1 with h | h
      · norm_num at h
      · linarith
    have hnull : P₀ {o : ℝ × Bool × ℝ | o.1 = 1 / 2}ᶜ = 0 := ae_iff.mp hae2
    have hm_c : MeasurableSet ({o : ℝ × Bool × ℝ | o.1 = 1 / 2}ᶜ) :=
      (measurable_fst (measurableSet_singleton (1 / 2 : ℝ))).compl
    rw [Measure.map_apply hf_meas hm_c, unifIoo_def, Measure.restrict_apply (hf_meas hm_c)]
      at hnull
    have hpre : f ⁻¹' {o : ℝ × Bool × ℝ | o.1 = 1 / 2}ᶜ ∩ Set.Ioo (0 : ℝ) 1 =
        Set.Ioo (0 : ℝ) 1 \ {1 / 2} := by
      ext x
      simp [f, and_comm]
    rw [hpre] at hnull
    have hvol : volume (Set.Ioo (0 : ℝ) 1 \ ({1 / 2} : Set ℝ)) = 1 := by
      rw [measure_sdiff_null (measure_singleton _), Real.volume_Ioo]
      norm_num
    rw [hvol] at hnull
    exact one_ne_zero hnull

/-- Continuous linear orthogonal projection operator $P_{\mathrm{kn}} : L^2(P_0) \to L^2(P_0)$
mapping $(v_x, v_y)$ to $(\Pi_{\nabla\pi_0(X)^\perp} v_x, v_y)$. -/
def projKnownPropCLM (P₀ : Measure (E × Bool × ℝ)) (π₀ : E → ℝ) :
    Lp (WithLp 2 (E × ℝ)) 2 P₀ →L[ℝ] Lp (WithLp 2 (E × ℝ)) 2 P₀ :=
  let T : Lp (WithLp 2 (E × ℝ)) 2 P₀ → Lp (WithLp 2 (E × ℝ)) 2 P₀ := fun v ↦
    have hmem : MemLp (fun o ↦ projKnownPropVec (∇ π₀ o.1) (v o)) 2 P₀ := by
      refine (Lp.memLp v).of_le_mul (c := (1 : ℝ)) ?_ (Eventually.of_forall fun o ↦ ?_)
      · have hv_meas : Measurable (fun o ↦ WithLp.ofLp (v o)) :=
          (WithLp.measurable_ofLp 2 (E × ℝ)).comp (Lp.stronglyMeasurable v).measurable
        have hfst : Measurable (fun o ↦
            orthComplementProj (∇ π₀ o.1) (WithLp.ofLp (v o)).1) :=
          measurable_orthComplementProj.comp
            (((TauCeti.measurable_gradient π₀).comp measurable_fst).prodMk
              (measurable_fst.comp hv_meas))
        exact ((WithLp.measurable_toLp 2 (E × ℝ)).comp
          (hfst.prodMk (measurable_snd.comp hv_meas))).aestronglyMeasurable
      · simpa only [one_mul] using norm_projKnownPropVec_le (∇ π₀ o.1) (v o)
    hmem.toLp (fun o ↦ projKnownPropVec (∇ π₀ o.1) (v o))
  have hT_ae (v : Lp (WithLp 2 (E × ℝ)) 2 P₀) :
      (T v : E × Bool × ℝ → WithLp 2 (E × ℝ)) =ᵐ[P₀]
        fun o ↦ projKnownPropVec (∇ π₀ o.1) (v o) :=
    MemLp.coeFn_toLp _
  let L : Lp (WithLp 2 (E × ℝ)) 2 P₀ →ₗ[ℝ] Lp (WithLp 2 (E × ℝ)) 2 P₀ :=
    { toFun := T
      map_add' := fun u v ↦ by
        rw [Lp.ext_iff]
        filter_upwards [hT_ae (u + v), hT_ae u, hT_ae v, Lp.coeFn_add u v,
          Lp.coeFn_add (T u) (T v)] with o huv hu hv hadd1 hadd2
        rw [huv, hadd2, Pi.add_apply, hu, hv, hadd1, Pi.add_apply, projKnownPropVec_add]
      map_smul' := fun c v ↦ by
        rw [Lp.ext_iff]
        filter_upwards [hT_ae (c • v), hT_ae v, Lp.coeFn_smul c v,
          Lp.coeFn_smul c (T v)] with o hcv hv hsm1 hsm2
        simp only [RingHom.id_apply]
        rw [hcv, hsm2, Pi.smul_apply, hv, hsm1, Pi.smul_apply, projKnownPropVec_smul] }
  LinearMap.mkContinuous L 1 (fun v ↦ by
    rw [one_mul]
    have hnorm : eLpNorm (T v) 2 P₀ ≤ eLpNorm v 2 P₀ := by
      calc eLpNorm (T v) 2 P₀
          = eLpNorm (fun o ↦ projKnownPropVec (∇ π₀ o.1) (v o)) 2 P₀ :=
            eLpNorm_congr_ae (hT_ae v)
        _ ≤ eLpNorm (v : E × Bool × ℝ → WithLp 2 (E × ℝ)) 2 P₀ := by
            refine eLpNorm_mono_ae ?_ (Eventually.of_forall fun o ↦
              norm_projKnownPropVec_le (∇ π₀ o.1) (v o))
            have hv_meas : Measurable (fun o ↦ WithLp.ofLp (v o)) :=
              (WithLp.measurable_ofLp 2 (E × ℝ)).comp (Lp.stronglyMeasurable v).measurable
            have hfst : Measurable (fun o ↦
                orthComplementProj (∇ π₀ o.1) (WithLp.ofLp (v o)).1) :=
              measurable_orthComplementProj.comp
                (((TauCeti.measurable_gradient π₀).comp measurable_fst).prodMk
                  (measurable_fst.comp hv_meas))
            exact ((WithLp.measurable_toLp 2 (E × ℝ)).comp
              (hfst.prodMk (measurable_snd.comp hv_meas))).aestronglyMeasurable
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v) hnorm)

theorem coeFn_projKnownPropCLM (P₀ : Measure (E × Bool × ℝ)) (π₀ : E → ℝ)
    (v : Lp (WithLp 2 (E × ℝ)) 2 P₀) :
    (projKnownPropCLM P₀ π₀ v : E × Bool × ℝ → WithLp 2 (E × ℝ)) =ᵐ[P₀]
      fun o ↦ projKnownPropVec (∇ π₀ o.1) (v o) := by
  dsimp only [projKnownPropCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

theorem projKnownPropCLM_mem (P₀ : Measure (E × Bool × ℝ)) (π₀ : E → ℝ)
    (v : Lp (WithLp 2 (E × ℝ)) 2 P₀) :
    projKnownPropCLM P₀ π₀ v ∈ knownPropensitySubspace P₀ π₀ := by
  rw [mem_knownPropensitySubspace_iff]
  filter_upwards [coeFn_projKnownPropCLM P₀ π₀ v] with o ho
  rw [ho, projKnownPropVec_ofLp_fst, inner_orthComplementProj_right]

theorem projKnownPropCLM_eq_self_iff (P₀ : Measure (E × Bool × ℝ)) (π₀ : E → ℝ)
    (v : Lp (WithLp 2 (E × ℝ)) 2 P₀) :
    projKnownPropCLM P₀ π₀ v = v ↔ v ∈ knownPropensitySubspace P₀ π₀ := by
  rw [mem_knownPropensitySubspace_iff, Lp.ext_iff]
  constructor
  · intro h
    filter_upwards [h, coeFn_projKnownPropCLM P₀ π₀ v] with o ho1 ho2
    have ho' : projKnownPropVec (∇ π₀ o.1) (v o) = v o := ho2.symm.trans ho1
    exact projKnownPropVec_eq_self_iff.mp ho'
  · intro h
    filter_upwards [h, coeFn_projKnownPropCLM P₀ π₀ v] with o ho1 ho2
    exact ho2.trans (projKnownPropVec_eq_self_iff.mpr ho1)

/-- Closedness of `knownPropensitySubspace P₀ π₀` in $L^2(P_0)$ as the kernel of
$\mathrm{id} - P_{\mathrm{kn}}$. -/
theorem isClosed_knownPropensitySubspace (P₀ : Measure (E × Bool × ℝ)) (π₀ : E → ℝ) :
    IsClosed (knownPropensitySubspace P₀ π₀ : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀)) := by
  have heq : (knownPropensitySubspace P₀ π₀ : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀)) =
      {v | projKnownPropCLM P₀ π₀ v = v} := by
    ext v
    exact (projKnownPropCLM_eq_self_iff P₀ π₀ v).symm
  rw [heq]
  exact isClosed_eq (projKnownPropCLM P₀ π₀).continuous continuous_id

instance instCompleteSpaceKnownPropensitySubspace (P₀ : Measure (E × Bool × ℝ)) (π₀ : E → ℝ) :
    CompleteSpace (knownPropensitySubspace P₀ π₀) :=
  (isClosed_knownPropensitySubspace P₀ π₀).completeSpace_coe

/-- Orthogonal projection onto `knownPropensitySubspace P₀ π₀` equals `projKnownPropCLM P₀ π₀`. -/
theorem starProjection_knownPropensitySubspace (P₀ : Measure (E × Bool × ℝ)) (π₀ : E → ℝ)
    (γ : Lp (WithLp 2 (E × ℝ)) 2 P₀) :
    (knownPropensitySubspace P₀ π₀).starProjection γ = projKnownPropCLM P₀ π₀ γ := by
  refine (knownPropensitySubspace P₀ π₀).eq_starProjection_of_mem_orthogonal
    (projKnownPropCLM_mem P₀ π₀ γ) ?_
  rw [Submodule.mem_orthogonal]
  intro w hw
  rw [L2.inner_def]
  have hae : (fun o ↦ inner ℝ (w o) ((γ - projKnownPropCLM P₀ π₀ γ : Lp _ 2 P₀) o)) =ᵐ[P₀]
      fun _ ↦ 0 := by
    filter_upwards [hw, Lp.coeFn_sub γ (projKnownPropCLM P₀ π₀ γ),
      coeFn_projKnownPropCLM P₀ π₀ γ] with o hwo hsub hp
    rw [hsub, Pi.sub_apply, hp, real_inner_comm]
    exact inner_projKnownPropVec_sub_self (∇ π₀ o.1) (γ o) (w o) hwo
  rw [integral_congr_ae hae, integral_zero]

end KnownPropensitySubspace

section KnownPropensitySensitivityAndGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private lemma integrable_orthComplement_and_parallel_terms {P₀ : Measure (E × Bool × ℝ)}
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀) :
    Integrable (fun o : E × Bool × ℝ ↦
      (1 / π₀ o.1 - 1) * ‖orthComplementProj (∇ π₀ o.1) (∇ μ₁ o.1)‖ ^ 2) P₀ ∧
    Integrable (fun o : E × Bool × ℝ ↦
      (1 / π₀ o.1 - 1) * ‖orthParallelProj (∇ π₀ o.1) (∇ μ₁ o.1)‖ ^ 2) P₀ := by
  have hint_full := integrable_regression_slope_term h hgradμ
  have hm_c : Measurable (fun o : E × Bool × ℝ ↦
      (1 / π₀ o.1 - 1) * ‖orthComplementProj (∇ π₀ o.1) (∇ μ₁ o.1)‖ ^ 2) :=
    ((measurable_const.div (h.measurable_propensity.comp measurable_fst)).sub_const 1).mul
      ((measurable_orthComplementProj.comp
        ((TauCeti.measurable_gradient π₀).comp measurable_fst |>.prodMk
          ((TauCeti.measurable_gradient μ₁).comp measurable_fst))).norm.pow_const 2)
  have hm_p : Measurable (fun o : E × Bool × ℝ ↦
      (1 / π₀ o.1 - 1) * ‖orthParallelProj (∇ π₀ o.1) (∇ μ₁ o.1)‖ ^ 2) :=
    ((measurable_const.div (h.measurable_propensity.comp measurable_fst)).sub_const 1).mul
      ((measurable_orthParallelProj.comp
        ((TauCeti.measurable_gradient π₀).comp measurable_fst |>.prodMk
          ((TauCeti.measurable_gradient μ₁).comp measurable_fst))).norm.pow_const 2)
  have hc : Integrable (fun o : E × Bool × ℝ ↦
      (1 / π₀ o.1 - 1) * ‖orthComplementProj (∇ π₀ o.1) (∇ μ₁ o.1)‖ ^ 2) P₀ := by
    refine hint_full.mono' hm_c.aestronglyMeasurable ?_
    filter_upwards [h.ae_one_div_propensity_sub_one_nonneg] with o hnn
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (sq_nonneg _))]
    have hle : ‖orthComplementProj (∇ π₀ o.1) (∇ μ₁ o.1)‖ ^ 2 ≤ ‖∇ μ₁ o.1‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_orthComplementProj_le _ _)
    exact mul_le_mul_of_nonneg_left hle hnn
  have hp : Integrable (fun o : E × Bool × ℝ ↦
      (1 / π₀ o.1 - 1) * ‖orthParallelProj (∇ π₀ o.1) (∇ μ₁ o.1)‖ ^ 2) P₀ := by
    refine hint_full.mono' hm_p.aestronglyMeasurable ?_
    filter_upwards [h.ae_one_div_propensity_sub_one_nonneg] with o hnn
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (sq_nonneg _))]
    have hle : ‖orthParallelProj (∇ π₀ o.1) (∇ μ₁ o.1)‖ ^ 2 ≤ ‖∇ μ₁ o.1‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_orthParallelProj_le _ _)
    exact mul_le_mul_of_nonneg_left hle hnn
  exact ⟨hc, hp⟩

/-- **Known-propensity local sensitivity** (`eq:known-pi-sens`): restricting displacements to
$\mathcal{T}^{\mathrm{known}\text{-}\pi}$ annihilates the propensity-slope term and projects
the regression gradient onto $(\nabla\pi_0)^\perp$, leaving the outcome term unchanged:
$$\mathsf{S}(\theta; \mathcal{T}^{\mathrm{known}\text{-}\pi})^2 =
\mathbb{E}_{P_0}\!\bigl[(1/\pi_0 - 1)\|\Pi_{\nabla\pi_0^\perp}\nabla\mu_1\|^2\bigr] +
\mathbb{E}_{P_0}[1/\pi_0].$$ -/
theorem localSensitivity_knownPropensitySubspace_sq {P₀ : Measure (E × Bool × ℝ)}
    [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ μ₁ o.1 ∧ DifferentiableAt ℝ π₀ o.1)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀) :
    localSensitivity (knownPropensitySubspace P₀ π₀ : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀))
        (causalEIFGradLp h hdiff hgradμ hgradπ) ^ 2 =
      (∫ o, (1 / π₀ o.1 - 1) * ‖orthComplementProj (∇ π₀ o.1) (∇ μ₁ o.1)‖ ^ 2 ∂P₀) +
        (∫ o, 1 / π₀ o.1 ∂P₀) := by
  rw [localSensitivity_closedSubmodule_eq_norm_starProjection _
      (isClosed_knownPropensitySubspace P₀ π₀),
    starProjection_knownPropensitySubspace, ← real_inner_self_eq_norm_sq, L2.inner_def]
  let g_perp : E × Bool × ℝ → E :=
    fun o ↦ (1 - MeasureTheory.trtInd o / π₀ o.1) • orthComplementProj (∇ π₀ o.1) (∇ μ₁ o.1)
  let g_y : E × Bool × ℝ → ℝ := fun o ↦ MeasureTheory.trtInd o / π₀ o.1
  have hae_proj :
      (fun o ↦ inner ℝ ((projKnownPropCLM P₀ π₀ (causalEIFGradLp h hdiff hgradμ hgradπ)) o)
        ((projKnownPropCLM P₀ π₀ (causalEIFGradLp h hdiff hgradμ hgradπ)) o)) =ᵐ[P₀]
      fun o ↦ ‖g_perp o‖ ^ 2 + ‖g_y o‖ ^ 2 := by
    filter_upwards [coeFn_projKnownPropCLM P₀ π₀ (causalEIFGradLp h hdiff hgradμ hgradπ),
      coeFn_causalEIFGradLp_fst h hdiff hgradμ hgradπ,
      coeFn_causalEIFGradLp_snd h hdiff hgradμ hgradπ] with o hp hfst hsnd
    rw [hp, real_inner_self_eq_norm_sq, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(WithLp.ofLp (projKnownPropVec (∇ π₀ o.1)
          (causalEIFGradLp h hdiff hgradμ hgradπ o))).1‖ ^ 2 +
        ‖(WithLp.ofLp (projKnownPropVec (∇ π₀ o.1)
          (causalEIFGradLp h hdiff hgradμ hgradπ o))).2‖ ^ 2 =
      ‖g_perp o‖ ^ 2 + ‖g_y o‖ ^ 2
    rw [projKnownPropVec_ofLp_fst, projKnownPropVec_ofLp_snd, hfst, hsnd]
    have hcomp : orthComplementProj (∇ π₀ o.1)
        ((1 - MeasureTheory.trtInd o / π₀ o.1) • (∇ μ₁ o.1) -
          (MeasureTheory.trtInd o * (o.2.2 - μ₁ o.1) / π₀ o.1 ^ 2) • (∇ π₀ o.1)) =
        g_perp o := by
      have hsub : ((1 - MeasureTheory.trtInd o / π₀ o.1) • (∇ μ₁ o.1) -
          (MeasureTheory.trtInd o * (o.2.2 - μ₁ o.1) / π₀ o.1 ^ 2) • (∇ π₀ o.1)) =
          (1 - MeasureTheory.trtInd o / π₀ o.1) • (∇ μ₁ o.1) +
          (-(MeasureTheory.trtInd o * (o.2.2 - μ₁ o.1) / π₀ o.1 ^ 2)) • (∇ π₀ o.1) := by
        rw [sub_eq_add_neg, ← neg_smul]
      rw [hsub, orthComplementProj_add, orthComplementProj_smul, orthComplementProj_smul,
        orthComplementProj_self, smul_zero, add_zero]
    rw [hcomp]
  rw [integral_congr_ae hae_proj]
  have hg_perp_int : Integrable (fun o ↦ ‖g_perp o‖ ^ 2) P₀ := by
    have hm : Measurable g_perp :=
      (measurable_const.sub (measurable_trtInd_obs.div
        (h.measurable_propensity.comp measurable_fst))).smul
        (measurable_orthComplementProj.comp
          ((TauCeti.measurable_gradient π₀).comp measurable_fst |>.prodMk
            ((TauCeti.measurable_gradient μ₁).comp measurable_fst)))
    have hmem : MemLp g_perp 2 P₀ := by
      refine MemLp.of_le_mul (c := 1 + η⁻¹) hgradμ hm.aestronglyMeasurable ?_
      filter_upwards [h.ae_overlap] with o ho
      rw [norm_smul]
      have hpos_η : 0 < η := h.overlap_pos
      refine mul_le_mul ?_ (norm_orthComplementProj_le _ _) (norm_nonneg _) (by positivity)
      refine (norm_sub_le (1 : ℝ) (MeasureTheory.trtInd o / π₀ o.1)).trans ?_
      rw [norm_one]
      refine add_le_add le_rfl ?_
      rw [norm_div, Real.norm_eq_abs (MeasureTheory.trtInd o),
        abs_of_nonneg (MeasureTheory.trtInd_nonneg o), Real.norm_eq_abs (π₀ o.1),
        abs_of_pos (h.overlap_pos.trans_le ho), ← one_div]
      exact div_le_div₀ zero_le_one (MeasureTheory.trtInd_le_one o) h.overlap_pos ho
    exact hmem.norm.integrable_sq
  have hg_y_int : Integrable (fun o ↦ ‖g_y o‖ ^ 2) P₀ := by
    have hm : Measurable g_y :=
      measurable_trtInd_obs.div (h.measurable_propensity.comp measurable_fst)
    have hmem : MemLp g_y 2 P₀ := by
      refine MemLp.of_bound hm.aestronglyMeasurable η⁻¹ ?_
      filter_upwards [h.ae_overlap] with o ho
      rw [norm_div, Real.norm_eq_abs (MeasureTheory.trtInd o),
        abs_of_nonneg (MeasureTheory.trtInd_nonneg o), Real.norm_eq_abs (π₀ o.1),
        abs_of_pos (h.overlap_pos.trans_le ho), ← one_div]
      exact div_le_div₀ zero_le_one (MeasureTheory.trtInd_le_one o) h.overlap_pos ho
    exact hmem.norm.integrable_sq
  rw [integral_add hg_perp_int hg_y_int]
  congr 1
  · let w₁ : E × Bool × ℝ → ℝ :=
      (fun x : E ↦ ‖orthComplementProj (∇ π₀ x) (∇ μ₁ x)‖ ^ 2) ∘ Prod.fst
    let q₁ : E × Bool × ℝ → ℝ := fun o ↦ (1 - MeasureTheory.trtInd o / π₀ o.1) ^ 2
    have hw₁_sm : StronglyMeasurable[MeasureTheory.covarSigma E] w₁ :=
      (((measurable_orthComplementProj.comp
        ((TauCeti.measurable_gradient π₀).prodMk (TauCeti.measurable_gradient μ₁))).norm.pow_const
          2).comp (comap_measurable Prod.fst)).stronglyMeasurable
    have hq₁_int : Integrable q₁ P₀ := by
      refine (integrable_const ((1 + η⁻¹) ^ 2)).mono'
        (((measurable_const.sub (measurable_trtInd_obs.div
          (h.measurable_propensity.comp measurable_fst))).pow_const 2)).aestronglyMeasurable ?_
      filter_upwards [h.ae_overlap] with o ho
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hbd : |1 - MeasureTheory.trtInd o / π₀ o.1| ≤ 1 + η⁻¹ := by
        refine (norm_sub_le (1 : ℝ) (MeasureTheory.trtInd o / π₀ o.1)).trans ?_
        rw [norm_one]
        refine add_le_add le_rfl ?_
        rw [norm_div, Real.norm_eq_abs (MeasureTheory.trtInd o),
          abs_of_nonneg (MeasureTheory.trtInd_nonneg o), Real.norm_eq_abs (π₀ o.1),
          abs_of_pos (h.overlap_pos.trans_le ho), ← one_div]
        exact div_le_div₀ zero_le_one (MeasureTheory.trtInd_le_one o) h.overlap_pos ho
      rw [show q₁ o = |1 - MeasureTheory.trtInd o / π₀ o.1| ^ 2 by simp only [q₁, sq_abs]]
      exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
    have hq₁_ce : P₀[q₁ | MeasureTheory.covarSigma E] =ᵐ[P₀] fun o ↦ 1 / π₀ o.1 - 1 := by
      let c₁ : E × Bool × ℝ → ℝ := fun o ↦ 2 * (π₀ o.1)⁻¹ - (π₀ o.1 ^ 2)⁻¹
      have hc₁_sm : StronglyMeasurable[MeasureTheory.covarSigma E] c₁ :=
        (((h.measurable_propensity.inv.const_mul 2).sub
          ((h.measurable_propensity.pow_const 2).inv)).comp
            (comap_measurable Prod.fst)).stronglyMeasurable
      have htrt_int : Integrable (MeasureTheory.trtInd (𝒲 := E)) P₀ := integrable_trtInd_obs P₀
      have hq₁_rew : q₁ = (fun _ ↦ (1 : ℝ)) - c₁ * MeasureTheory.trtInd := by
        ext o
        simp only [Pi.sub_apply, Pi.mul_apply, q₁, c₁]
        have htrt_sq : MeasureTheory.trtInd o ^ 2 = MeasureTheory.trtInd o := by
          rw [sq, MeasureTheory.trtInd_mul_self]
        calc (1 - MeasureTheory.trtInd o / π₀ o.1) ^ 2
            = 1 - 2 * (MeasureTheory.trtInd o / π₀ o.1) +
                MeasureTheory.trtInd o ^ 2 / π₀ o.1 ^ 2 := by ring
          _ = 1 - (2 * (π₀ o.1)⁻¹ - (π₀ o.1 ^ 2)⁻¹) * MeasureTheory.trtInd o := by
                rw [htrt_sq]; ring
      have hc₁A_int : Integrable (c₁ * MeasureTheory.trtInd) P₀ := by
        have hsub : c₁ * MeasureTheory.trtInd = (fun _ ↦ (1 : ℝ)) - q₁ := by
          rw [hq₁_rew]; ext o; simp
        rw [hsub]; exact (integrable_const 1).sub hq₁_int
      rw [hq₁_rew]
      filter_upwards [condExp_sub (integrable_const 1) hc₁A_int (MeasureTheory.covarSigma E),
        condExp_mul_of_stronglyMeasurable_left hc₁_sm hc₁A_int htrt_int,
        h.condExp_trtInd, h.ae_propensity_ne_zero] with o hsub hmul hπ_ce hne
      simp only [Pi.sub_apply] at hsub
      change P₀[c₁ * MeasureTheory.trtInd | MeasureTheory.covarSigma E] o =
        c₁ o * P₀[MeasureTheory.trtInd | MeasureTheory.covarSigma E] o at hmul
      rw [hsub, condExp_const covarSigma_le_prod (1 : ℝ), hmul, hπ_ce]
      simp only [c₁]
      field_simp [hne]
      ring
    have hg_rew : (fun o ↦ ‖g_perp o‖ ^ 2) = w₁ * q₁ := by
      ext o
      simp only [g_perp, w₁, q₁, Function.comp_apply, Pi.mul_apply, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      ring
    have hw₁q₁_int : Integrable (w₁ * q₁) P₀ := hg_rew ▸ hg_perp_int
    have hce_w₁q₁ : P₀[w₁ * q₁ | MeasureTheory.covarSigma E] =ᵐ[P₀]
        fun o ↦ (1 / π₀ o.1 - 1) * ‖orthComplementProj (∇ π₀ o.1) (∇ μ₁ o.1)‖ ^ 2 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hw₁_sm hw₁q₁_int hq₁_int,
        hq₁_ce] with o h₁ h₂
      change P₀[w₁ * q₁ | MeasureTheory.covarSigma E] o =
        w₁ o * P₀[q₁ | MeasureTheory.covarSigma E] o at h₁
      rw [h₁, h₂]
      simp only [w₁, Function.comp_apply]
      ring
    rw [hg_rew, ← integral_condExp covarSigma_le_prod, integral_congr_ae hce_w₁q₁]
  · let w₃ : E × Bool × ℝ → ℝ := fun o ↦ (π₀ o.1 ^ 2)⁻¹
    have hw₃_sm : StronglyMeasurable[MeasureTheory.covarSigma E] w₃ :=
      (((h.measurable_propensity.pow_const 2).inv).comp
        (comap_measurable Prod.fst)).stronglyMeasurable
    have htrt_int : Integrable (MeasureTheory.trtInd (𝒲 := E)) P₀ := integrable_trtInd_obs P₀
    have hs_ae : (fun o ↦ ‖g_y o‖ ^ 2) =ᵐ[P₀] w₃ * MeasureTheory.trtInd := by
      filter_upwards [h.ae_propensity_ne_zero] with o _
      have htrt_sq : MeasureTheory.trtInd o ^ 2 = MeasureTheory.trtInd o := by
        rw [sq, MeasureTheory.trtInd_mul_self]
      change |MeasureTheory.trtInd o / π₀ o.1| ^ 2 = w₃ o * MeasureTheory.trtInd o
      rw [sq_abs, div_pow, htrt_sq]
      simp only [w₃, div_eq_mul_inv, mul_comm]
    have hw₃A_int : Integrable (w₃ * MeasureTheory.trtInd) P₀ := hg_y_int.congr hs_ae
    have hce₃ : P₀[w₃ * MeasureTheory.trtInd | MeasureTheory.covarSigma E] =ᵐ[P₀]
        fun o ↦ 1 / π₀ o.1 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hw₃_sm hw₃A_int htrt_int,
        h.condExp_trtInd, h.ae_propensity_ne_zero] with o h₁ h₂ hne
      change P₀[w₃ * MeasureTheory.trtInd | MeasureTheory.covarSigma E] o =
        w₃ o * P₀[MeasureTheory.trtInd | MeasureTheory.covarSigma E] o at h₁
      rw [h₁, h₂]
      simp only [w₃]
      field_simp [hne]
    rw [integral_congr_ae hs_ae, ← integral_condExp covarSigma_le_prod, integral_congr_ae hce₃]

/-- **Value of knowing the propensity (Hahn sensitivity gap, `eq:hahn-gap`)**: although the
semiparametric efficiency bound is identical under known and unknown propensity
(`norm_starProjection_knownPropensityScoreSubspace_causalEIF_sq`), restricting displacements to
preserve $\pi_0$ strictly reduces the squared local sensitivity by
$$\mathsf{S}(\theta; \mathcal{T})^2 - \mathsf{S}(\theta; \mathcal{T}^{\mathrm{known}\text{-}\pi})^2
= \mathbb{E}_{P_0}\!\bigl[(1/\pi_0 - 1)\|\Pi_{\nabla\pi_0}\nabla\mu_1\|^2\bigr] +
\mathbb{E}_{P_0}\!\bigl[\sigma_1^2 \|\nabla\pi_0\|^2 / \pi_0^3\bigr] \ge 0.$$ -/
theorem inductiveBiasGap_knownPropensitySubspace {P₀ : Measure (E × Bool × ℝ)}
    [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ μ₁ o.1 ∧ DifferentiableAt ℝ π₀ o.1)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀) :
    localSensitivity (Set.univ : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀))
        (causalEIFGradLp h hdiff hgradμ hgradπ) ^ 2 -
      localSensitivity (knownPropensitySubspace P₀ π₀ : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀))
        (causalEIFGradLp h hdiff hgradμ hgradπ) ^ 2 =
      (∫ o, (1 / π₀ o.1 - 1) * ‖orthParallelProj (∇ π₀ o.1) (∇ μ₁ o.1)‖ ^ 2 ∂P₀) +
        (∫ o, σ₁Sq o.1 * ‖(gradient π₀) o.1‖ ^ 2 / π₀ o.1 ^ 3 ∂P₀) := by
  rw [localSensitivity_univ, norm_causalEIFGradLp_sq h hdiff hgradμ hgradπ,
    localSensitivity_knownPropensitySubspace_sq h hdiff hgradμ hgradπ]
  obtain ⟨hc_int, hp_int⟩ := integrable_orthComplement_and_parallel_terms h hgradμ
  have hsplit_reg :
      ∫ o, (1 / π₀ o.1 - 1) * ‖(gradient μ₁) o.1‖ ^ 2 ∂P₀ =
        (∫ o, (1 / π₀ o.1 - 1) * ‖orthComplementProj (∇ π₀ o.1) (∇ μ₁ o.1)‖ ^ 2 ∂P₀) +
          (∫ o, (1 / π₀ o.1 - 1) * ‖orthParallelProj (∇ π₀ o.1) (∇ μ₁ o.1)‖ ^ 2 ∂P₀) := by
    rw [← integral_add hc_int hp_int]
    refine integral_congr_ae (Eventually.of_forall fun o ↦ ?_)
    dsimp only
    rw [norm_sq_eq_norm_orthComplementProj_sq_add_norm_orthParallelProj_sq (∇ π₀ o.1) (∇ μ₁ o.1),
      mul_add]
  rw [hsplit_reg]
  ring

theorem inductiveBiasGap_knownPropensitySubspace_nonneg {P₀ : Measure (E × Bool × ℝ)}
    [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ μ₁ o.1 ∧ DifferentiableAt ℝ π₀ o.1)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀) :
    0 ≤ localSensitivity (Set.univ : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀))
          (causalEIFGradLp h hdiff hgradμ hgradπ) ^ 2 -
        localSensitivity (knownPropensitySubspace P₀ π₀ : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀))
          (causalEIFGradLp h hdiff hgradμ hgradπ) ^ 2 := by
  rw [inductiveBiasGap_knownPropensitySubspace h hdiff hgradμ hgradπ]
  have h1 : 0 ≤ ∫ o, (1 / π₀ o.1 - 1) * ‖orthParallelProj (∇ π₀ o.1) (∇ μ₁ o.1)‖ ^ 2 ∂P₀ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [h.ae_one_div_propensity_sub_one_nonneg] with o hnn
    exact mul_nonneg hnn (sq_nonneg _)
  have h2 : 0 ≤ ∫ o, σ₁Sq o.1 * ‖(gradient π₀) o.1‖ ^ 2 / π₀ o.1 ^ 3 ∂P₀ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [h.ae_condVar_nonneg, h.ae_propensity_pos] with o hσ hpos
    exact div_nonneg (mul_nonneg hσ (sq_nonneg _)) (pow_nonneg hpos.le 3)
  exact add_nonneg h1 h2

/-- **Strict positivity characterization of the Hahn sensitivity gap**: when $\pi_0 \le 1$ on an
open covariate support $U$ ($\mathbb{P}(X \in U) = 1$), Fermat's local maximum theorem ensures
$\pi_0(x) < 1$ whenever $\nabla\pi_0(x) \ne 0$. Hence the sensitivity drop
$\mathsf{S}(\theta; \mathcal{T})^2 - \mathsf{S}(\theta; \mathcal{T}^{\mathrm{known}\text{-}\pi})^2$
is strictly positive if and only if it is NOT true that at $P_0$-almost every point where
$\nabla\pi_0 \ne 0$, the outcome is noiseless ($\sigma_1^2 = 0$) and
$\nabla\mu_1 \perp \nabla\pi_0$. -/
theorem inductiveBiasGap_knownPropensitySubspace_pos_iff {P₀ : Measure (E × Bool × ℝ)}
    [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ μ₁ o.1 ∧ DifferentiableAt ℝ π₀ o.1)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀)
    {U : Set E} (hU_open : IsOpen U) (hU_ae : ∀ᵐ o ∂P₀, o.1 ∈ U)
    (hπ_ub : ∀ x ∈ U, π₀ x ≤ 1) :
    0 < localSensitivity (Set.univ : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀))
          (causalEIFGradLp h hdiff hgradμ hgradπ) ^ 2 -
        localSensitivity (knownPropensitySubspace P₀ π₀ : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀))
          (causalEIFGradLp h hdiff hgradμ hgradπ) ^ 2 ↔
      ¬ (∀ᵐ o ∂P₀, ∇ π₀ o.1 ≠ 0 →
        σ₁Sq o.1 = 0 ∧ inner ℝ (∇ μ₁ o.1) (∇ π₀ o.1) = 0) := by
  rw [inductiveBiasGap_knownPropensitySubspace h hdiff hgradμ hgradπ]
  obtain ⟨_, hp_int⟩ := integrable_orthComplement_and_parallel_terms h hgradμ
  have hprop_int : Integrable (fun o : E × Bool × ℝ ↦
      σ₁Sq o.1 * ‖(gradient π₀) o.1‖ ^ 2 / π₀ o.1 ^ 3) P₀ :=
    integrable_propensity_slope_term h hgradπ
  let f₁ : E × Bool × ℝ → ℝ :=
    fun o ↦ (1 / π₀ o.1 - 1) * ‖orthParallelProj (∇ π₀ o.1) (∇ μ₁ o.1)‖ ^ 2
  let f₂ : E × Bool × ℝ → ℝ :=
    fun o ↦ σ₁Sq o.1 * ‖(gradient π₀) o.1‖ ^ 2 / π₀ o.1 ^ 3
  change 0 < (∫ o, f₁ o ∂P₀) + (∫ o, f₂ o ∂P₀) ↔ _
  rw [← integral_add hp_int hprop_int]
  have hf_nn : 0 ≤ᵐ[P₀] fun o ↦ f₁ o + f₂ o := by
    filter_upwards [h.ae_one_div_propensity_sub_one_nonneg, h.ae_condVar_nonneg,
      h.ae_propensity_pos] with o hnn hσ hpos
    have h1 : 0 ≤ f₁ o := mul_nonneg hnn (sq_nonneg _)
    have h2 : 0 ≤ f₂ o := div_nonneg (mul_nonneg hσ (sq_nonneg _)) (pow_nonneg hpos.le 3)
    exact add_nonneg h1 h2
  have hf_int : Integrable (fun o ↦ f₁ o + f₂ o) P₀ := hp_int.add hprop_int
  have hpos_iff_ne_zero :
      (0 < ∫ o, (f₁ o + f₂ o) ∂P₀) ↔ ¬ (∀ᵐ o ∂P₀, f₁ o + f₂ o = 0) := by
    have hint_nn : 0 ≤ ∫ o, (f₁ o + f₂ o) ∂P₀ := integral_nonneg_of_ae hf_nn
    constructor
    · intro hlt hae
      rw [integral_congr_ae hae, integral_zero] at hlt
      exact lt_irrefl 0 hlt
    · intro hne
      refine lt_of_le_of_ne hint_nn ?_
      intro heq0
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae hf_nn hf_int).mp heq0.symm
      exact hne hae0
  rw [hpos_iff_ne_zero, not_iff_not]
  have hpt_fermat : ∀ o : E × Bool × ℝ, o.1 ∈ U → DifferentiableAt ℝ π₀ o.1 →
      ∇ π₀ o.1 ≠ 0 → π₀ o.1 < 1 := by
    intro o hoU hdiffπ hgrad_ne
    refine lt_of_le_of_ne (hπ_ub o.1 hoU) ?_
    intro heq1
    have hmax : IsLocalMax π₀ o.1 := by
      refine Filter.Eventually.mono (hU_open.mem_nhds hoU) fun y hy ↦ ?_
      exact (hπ_ub y hy).trans_eq heq1.symm
    have hf0 : fderiv ℝ π₀ o.1 = 0 := hmax.fderiv_eq_zero
    have hg0 : ∇ π₀ o.1 = 0 := by
      rw [gradient, hf0, map_zero]
    exact hgrad_ne hg0
  constructor
  · intro hae
    filter_upwards [hae, hU_ae, hdiff, h.ae_propensity_pos, h.ae_condVar_nonneg,
      h.ae_one_div_propensity_sub_one_nonneg] with
        (o : E × Bool × ℝ) ho_sum hoU hdiff_o hpos hσ hnn hgrad_ne
    have hdiffπ : DifferentiableAt ℝ π₀ o.1 := hdiff_o.2
    have h1_nn : 0 ≤ f₁ o := mul_nonneg hnn (sq_nonneg _)
    have h2_nn : 0 ≤ f₂ o := div_nonneg (mul_nonneg hσ (sq_nonneg _)) (pow_nonneg hpos.le 3)
    have hf1_0 : f₁ o = 0 := by linarith
    have hf2_0 : f₂ o = 0 := by linarith
    have hπ_lt : π₀ o.1 < 1 := hpt_fermat o hoU hdiffπ hgrad_ne
    have hinv_pos : 0 < 1 / π₀ o.1 - 1 := sub_pos.mpr (one_lt_one_div hpos hπ_lt)
    have hnorm_pos : 0 < ‖∇ π₀ o.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgrad_ne)
    have hden_pos : 0 < π₀ o.1 ^ 3 := pow_pos hpos 3
    have hσ0 : σ₁Sq o.1 = 0 := by
      simp only [f₂, div_eq_zero_iff, mul_eq_zero] at hf2_0
      rcases hf2_0 with (hσ0 | hn0) | hd0
      · exact hσ0
      · exact absurd hn0 hnorm_pos.ne'
      · exact absurd hd0 hden_pos.ne'
    have hpar0 : orthParallelProj (∇ π₀ o.1) (∇ μ₁ o.1) = 0 := by
      simp only [f₁, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero] at hf1_0
      rcases hf1_0 with hinv0 | hpar
      · exact absurd hinv0 hinv_pos.ne'
      · exact hpar
    have hin0 : inner ℝ (∇ μ₁ o.1) (∇ π₀ o.1) = 0 := by
      rcases orthParallelProj_eq_zero_iff.mp hpar0 with h0 | h0
      · exact absurd h0 hgrad_ne
      · exact h0
    exact ⟨hσ0, hin0⟩
  · intro hae
    filter_upwards [hae] with o ho
    by_cases hg : ∇ π₀ o.1 = 0
    · simp [f₁, f₂, hg]
    · obtain ⟨hσ0, hin0⟩ := ho hg
      have hpar0 : orthParallelProj (∇ π₀ o.1) (∇ μ₁ o.1) = 0 :=
        orthParallelProj_eq_zero_iff.mpr (Or.inr hin0)
      simp [f₁, f₂, hpar0, hσ0]

/-- **Randomized-trial edge case**: when the propensity score $\pi_0$ is constant in the
covariates ($\nabla \pi_0 = 0$ a.e.), knowing the propensity leaves the local sensitivity
completely unchanged, even when the outcome is noisy ($\sigma_1^2 > 0$). -/
theorem inductiveBiasGap_knownPropensitySubspace_eq_zero_of_const_propensity
    {P₀ : Measure (E × Bool × ℝ)} [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ μ₁ o.1 ∧ DifferentiableAt ℝ π₀ o.1)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀)
    (hconst : ∀ᵐ o ∂P₀, ∇ π₀ o.1 = 0) :
    localSensitivity (Set.univ : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀))
        (causalEIFGradLp h hdiff hgradμ hgradπ) ^ 2 -
      localSensitivity (knownPropensitySubspace P₀ π₀ : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀))
        (causalEIFGradLp h hdiff hgradμ hgradπ) ^ 2 = 0 := by
  rw [inductiveBiasGap_knownPropensitySubspace h hdiff hgradμ hgradπ]
  have hae1 : (fun o ↦ (1 / π₀ o.1 - 1) * ‖orthParallelProj (∇ π₀ o.1) (∇ μ₁ o.1)‖ ^ 2) =ᵐ[P₀]
      fun _ ↦ 0 := by
    filter_upwards [hconst] with o ho
    simp [ho]
  have hae2 : (fun o ↦ σ₁Sq o.1 * ‖(gradient π₀) o.1‖ ^ 2 / π₀ o.1 ^ 3) =ᵐ[P₀] fun _ ↦ 0 := by
    filter_upwards [hconst] with o ho
    simp [ho]
  rw [integral_congr_ae hae1, integral_congr_ae hae2]
  simp


/-- **Tangential reduction of the known-propensity regression slope (`sec:known-prop`)**:
$\mathbb{E}_{P_0}[(1/\pi_0 - 1)\|\Pi_{\nabla\pi_0^\perp} \nabla\mu_1\|^2] =
\mathbb{E}_{P_0}[(1/\pi_0 - 1)\|\nabla\mu_1\|^2]$ if and only if
$\nabla\mu_1 \perp \nabla\pi_0$ almost surely on $\{\pi_0 < 1\}$. -/
theorem localSensitivity_knownPropensitySubspace_eq_full_reg_iff {P₀ : Measure (E × Bool × ℝ)}
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀) :
    (∫ o, (1 / π₀ o.1 - 1) * ‖orthComplementProj (∇ π₀ o.1) (∇ μ₁ o.1)‖ ^ 2 ∂P₀ =
      ∫ o, (1 / π₀ o.1 - 1) * ‖(gradient μ₁) o.1‖ ^ 2 ∂P₀) ↔
      ∀ᵐ o ∂P₀, π₀ o.1 < 1 → inner ℝ (∇ μ₁ o.1) (∇ π₀ o.1) = 0 := by
  obtain ⟨hc_int, hp_int⟩ := integrable_orthComplement_and_parallel_terms h hgradμ
  have hfull := integrable_regression_slope_term h hgradμ
  have hsplit : ∫ o, (1 / π₀ o.1 - 1) * ‖(gradient μ₁) o.1‖ ^ 2 ∂P₀ =
      (∫ o, (1 / π₀ o.1 - 1) * ‖orthComplementProj (∇ π₀ o.1) (∇ μ₁ o.1)‖ ^ 2 ∂P₀) +
        (∫ o, (1 / π₀ o.1 - 1) * ‖orthParallelProj (∇ π₀ o.1) (∇ μ₁ o.1)‖ ^ 2 ∂P₀) := by
    rw [← integral_add hc_int hp_int]
    refine integral_congr_ae (Eventually.of_forall fun o ↦ ?_)
    dsimp only
    rw [norm_sq_eq_norm_orthComplementProj_sq_add_norm_orthParallelProj_sq (∇ π₀ o.1) (∇ μ₁ o.1),
      mul_add]
  have hpar_eq0 :
      (∫ o, (1 / π₀ o.1 - 1) * ‖orthComplementProj (∇ π₀ o.1) (∇ μ₁ o.1)‖ ^ 2 ∂P₀ =
        ∫ o, (1 / π₀ o.1 - 1) * ‖(gradient μ₁) o.1‖ ^ 2 ∂P₀) ↔
      ∫ o, (1 / π₀ o.1 - 1) * ‖orthParallelProj (∇ π₀ o.1) (∇ μ₁ o.1)‖ ^ 2 ∂P₀ = 0 := by
    rw [hsplit]
    constructor <;> intro h0 <;> linarith
  have hp_nn : 0 ≤ᵐ[P₀] fun o ↦
      (1 / π₀ o.1 - 1) * ‖orthParallelProj (∇ π₀ o.1) (∇ μ₁ o.1)‖ ^ 2 := by
    filter_upwards [h.ae_one_div_propensity_sub_one_nonneg] with o hnn
    exact mul_nonneg hnn (sq_nonneg _)
  rw [hpar_eq0, integral_eq_zero_iff_of_nonneg_ae hp_nn hp_int]
  constructor
  · intro hae
    filter_upwards [hae, h.ae_propensity_pos] with o ho hpos hlt
    have hinv_pos : 0 < 1 / π₀ o.1 - 1 := sub_pos.mpr (one_lt_one_div hpos hlt)
    simp only [Pi.zero_apply, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero] at ho
    rcases ho with h0 | hpar
    · exact absurd h0 hinv_pos.ne'
    · by_cases hg : ∇ π₀ o.1 = 0
      · simp [hg]
      · rcases orthParallelProj_eq_zero_iff.mp hpar with h0 | h0
        · exact absurd h0 hg
        · exact h0
  · intro hae
    filter_upwards [hae, h.ae_propensity_le_one] with o ho hle
    by_cases hlt : π₀ o.1 < 1
    · have hpar0 : orthParallelProj (∇ π₀ o.1) (∇ μ₁ o.1) = 0 :=
        orthParallelProj_eq_zero_iff.mpr (Or.inr (ho hlt))
      simp [hpar0]
    · have heq1 : π₀ o.1 = 1 := le_antisymm hle (not_lt.mp hlt)
      simp [heq1]

end KnownPropensitySensitivityAndGap

end Papers.arxiv_2606_04276
