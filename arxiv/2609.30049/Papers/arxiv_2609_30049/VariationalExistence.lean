module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Wang, Gideon Simpson, Jaroslaw Knap,
   "Optimal Recovery for Solving Variational Problems", arXiv:2609.30049 (v1),
   https://arxiv.org/abs/2609.30049. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.Duality.Basic
public import PaperLib.Analysis.Variational.DirectMethod
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Papers.arxiv_2609_30049.GammaConvergence
public import Papers.arxiv_2609_30049.OptimalRecovery
public import TauCeti.Analysis.Sobolev.W1p.Zero

import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Variational Conditions, Nodal RKHS Basis, and Existence of Discrete Minimizers

This module formalizes Section 5.1 (`\label{sec:existence-minimizer}`, lines 1538–1804) of
Wang, Simpson, and Knap (*Optimal Recovery for Solving Variational Problems*, `arXiv:2609.30049v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Variational conditions and existence (`Conditions C.1–C.4`, `Remark E.1`)**:
  `w1pVariationalEnergy`, `SatisfiesC1`, `SatisfiesC2`,
  `SatisfiesC2.strictConvexOn_w1pVariationalEnergy`,
  `SatisfiesC3Pointwise`, `SatisfiesC3Pointwise.to_satisfiesC3`, `SatisfiesC3`,
  `SatisfiesC4`, and `existsUnique_variational_minimizer`. Note that the main existence and
  $\Gamma$-convergence theorems take `StrictConvexOn`, `LowerSemicontinuous`, `SatisfiesC3`, and
  `SatisfiesC4` directly at the functional level on `W1p volume Ω p` (avoiding extra upper growth
  assumptions on `G`), while `SatisfiesC2.strictConvexOn_w1pVariationalEnergy` and
  `SatisfiesC3Pointwise.to_satisfiesC3` bridge the density-level conditions to
  `w1pVariationalEnergy`.
* **Optimal recovery basis, nodal subspace, and $\Gamma$-functionals (`Eqs. (E.1)–(E.3)`)**:
  `optimalRecoveryCardinalBasis`, `optimalRecoveryLatentRepresenter`, `rkhsNodalSubspace`,
  `discreteGammaFunctional` (`F_M`), and `limitGammaFunctional` (`F`).
* **Quadratic stiffness estimate and discrete existence (`Lemma E.1`, `Theorem E.1`)**:
  `stiffnessGramBlock`, `stiffnessGramBlock_posDef`,
  `exists_pos_mul_sum_sq_le_integral_norm_gradient_sq`,
  `tendsto_integral_norm_gradient_sq_of_tendsto_sum_sq`, and
  `existsUnique_discreteGammaFunctional_minimizer` (established for all `1 ≤ p < ∞`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_30049

open Bornology Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Matrix NNReal Topology

/-! ### Section 1: Variational Problem, Conditions C.1–C.4, and Remark 5.1 -/

section Conditions

section Topological

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- **Condition C.1 (`a:continuity`)**: `G(x, u, ξ)` is jointly continuously differentiable on
`closure Ω × ℝ × D`. -/
def SatisfiesC1 (Ω : Opens D) (G : D → ℝ → D → ℝ) : Prop :=
  ContDiffOn ℝ 1 (fun q : D × ℝ × D ↦ G q.1 q.2.1 q.2.2) (closure (Ω : Set D) ×ˢ univ)

/-- Definitional characterization of `SatisfiesC1`. -/
theorem satisfiesC1_def (Ω : Opens D) (G : D → ℝ → D → ℝ) :
    SatisfiesC1 Ω G ↔
      ContDiffOn ℝ 1 (fun q : D × ℝ × D ↦ G q.1 q.2.1 q.2.2) (closure (Ω : Set D) ×ˢ univ) :=
  Iff.rfl

/-- Simp characterization of `SatisfiesC1`. -/
@[simp]
theorem satisfiesC1_iff {Ω : Opens D} {G : D → ℝ → D → ℝ} :
    SatisfiesC1 Ω G ↔
      ContDiffOn ℝ 1 (fun q : D × ℝ × D ↦ G q.1 q.2.1 q.2.2) (closure (Ω : Set D) ×ˢ univ) :=
  Iff.rfl

/-- **Condition C.2 (`a:convexity`)**: for every `x ∈ closure Ω`, the mapping `(u, ξ) ↦ G(x, u, ξ)`
is strictly convex on `ℝ × D`. -/
def SatisfiesC2 (Ω : Opens D) (G : D → ℝ → D → ℝ) : Prop :=
  ∀ x ∈ closure (Ω : Set D), StrictConvexOn ℝ univ (fun q : ℝ × D ↦ G x q.1 q.2)

/-- Definitional characterization of `SatisfiesC2`. -/
theorem satisfiesC2_def (Ω : Opens D) (G : D → ℝ → D → ℝ) :
    SatisfiesC2 Ω G ↔
      ∀ x ∈ closure (Ω : Set D), StrictConvexOn ℝ univ (fun q : ℝ × D ↦ G x q.1 q.2) :=
  Iff.rfl

/-- Simp characterization of `SatisfiesC2`. -/
@[simp]
theorem satisfiesC2_iff {Ω : Opens D} {G : D → ℝ → D → ℝ} :
    SatisfiesC2 Ω G ↔
      ∀ x ∈ closure (Ω : Set D), StrictConvexOn ℝ univ (fun q : ℝ × D ↦ G x q.1 q.2) :=
  Iff.rfl

end Topological

section PointwiseC3

variable {D : Type*} [NormedAddCommGroup D]

/-- **Condition C.3, pointwise density form (`a:coercivity`)**: there exist `α₁ > 0` and `α₂ ∈ ℝ`
such that `G(x, u, ξ) ≥ α₁ ‖ξ‖^p + α₂` for all `(x, u, ξ) ∈ closure Ω × ℝ × D`. -/
def SatisfiesC3Pointwise (Ω : Opens D) (p : ℝ) (G : D → ℝ → D → ℝ) : Prop :=
  ∃ α₁ α₂ : ℝ, 0 < α₁ ∧ ∀ x ∈ closure (Ω : Set D), ∀ (u : ℝ) (ξ : D),
    α₁ * ‖ξ‖ ^ p + α₂ ≤ G x u ξ

/-- Definitional characterization of `SatisfiesC3Pointwise`. -/
theorem satisfiesC3Pointwise_def (Ω : Opens D) (p : ℝ) (G : D → ℝ → D → ℝ) :
    SatisfiesC3Pointwise Ω p G ↔
      ∃ α₁ α₂ : ℝ, 0 < α₁ ∧ ∀ x ∈ closure (Ω : Set D), ∀ (u : ℝ) (ξ : D),
        α₁ * ‖ξ‖ ^ p + α₂ ≤ G x u ξ :=
  Iff.rfl

/-- Simp characterization of `SatisfiesC3Pointwise`. -/
@[simp]
theorem satisfiesC3Pointwise_iff {Ω : Opens D} {p : ℝ} {G : D → ℝ → D → ℝ} :
    SatisfiesC3Pointwise Ω p G ↔
      ∃ α₁ α₂ : ℝ, 0 < α₁ ∧ ∀ x ∈ closure (Ω : Set D), ∀ (u : ℝ) (ξ : D),
        α₁ * ‖ξ‖ ^ p + α₂ ≤ G x u ξ :=
  Iff.rfl

end PointwiseC3

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]

/-- The variational energy functional `J(u) = ∫_Ω G(x, u(x), ∇u(x)) dx` on `W^{1,p}(Ω)`
(Eq. (3.1), `eqn:var-problem-Sobolev`). -/
def w1pVariationalEnergy (Ω : Opens D) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (G : D → ℝ → D → ℝ) (u : W1p volume Ω p) : ℝ :=
  ∫ x in (Ω : Set D), G x (W1p.value u x) (W1p.gradient u x)

/-- Definitional unfolding of `w1pVariationalEnergy`. -/
theorem w1pVariationalEnergy_def (Ω : Opens D) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (G : D → ℝ → D → ℝ) :
    w1pVariationalEnergy Ω p G =
      fun u ↦ ∫ x in (Ω : Set D), G x (W1p.value u x) (W1p.gradient u x) := by
  unfold w1pVariationalEnergy; rfl

/-- Evaluation formula for `w1pVariationalEnergy`. -/
@[simp]
theorem w1pVariationalEnergy_apply (Ω : Opens D) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (G : D → ℝ → D → ℝ) (u : W1p volume Ω p) :
    w1pVariationalEnergy Ω p G u = ∫ x in (Ω : Set D), G x (W1p.value u x) (W1p.gradient u x) := by
  unfold w1pVariationalEnergy; rfl

/-- **Condition C.3, integrated gradient coercivity (`a:coercivity`)**: there exist `α₁ > 0` and
`α₂ ∈ ℝ` such that `α₁ * ‖W1p.gradient u‖ ^ p.toReal + α₂ ≤ J u` for all `u ∈ W^{1,p}(Ω)`. -/
def SatisfiesC3 (Ω : Opens D) (p : ℝ≥0∞) [Fact (1 ≤ p)] (J : W1p volume Ω p → ℝ) : Prop :=
  ∃ α₁ α₂ : ℝ, 0 < α₁ ∧ ∀ u : W1p volume Ω p, α₁ * ‖W1p.gradient u‖ ^ p.toReal + α₂ ≤ J u

/-- Definitional characterization of `SatisfiesC3`. -/
theorem satisfiesC3_def (Ω : Opens D) (p : ℝ≥0∞) [Fact (1 ≤ p)] (J : W1p volume Ω p → ℝ) :
    SatisfiesC3 Ω p J ↔
      ∃ α₁ α₂ : ℝ, 0 < α₁ ∧ ∀ u : W1p volume Ω p, α₁ * ‖W1p.gradient u‖ ^ p.toReal + α₂ ≤ J u :=
  Iff.rfl

/-- Simp characterization of `SatisfiesC3`. -/
@[simp]
theorem satisfiesC3_iff {Ω : Opens D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {J : W1p volume Ω p → ℝ} :
    SatisfiesC3 Ω p J ↔
      ∃ α₁ α₂ : ℝ, 0 < α₁ ∧ ∀ u : W1p volume Ω p, α₁ * ‖W1p.gradient u‖ ^ p.toReal + α₂ ≤ J u :=
  Iff.rfl

/-- Pointwise density coercivity `SatisfiesC3Pointwise` implies integrated gradient coercivity
`SatisfiesC3` for `w1pVariationalEnergy Ω p G` on any bounded open set `Ω` with `1 ≤ p < ∞`. -/
theorem SatisfiesC3Pointwise.to_satisfiesC3 {Ω : Opens D} (hb : IsBounded (Ω : Set D))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {G : D → ℝ → D → ℝ}
    (hG : SatisfiesC3Pointwise Ω p.toReal G)
    (hint : ∀ u : W1p volume Ω p,
      Integrable (fun x ↦ G x (W1p.value u x) (W1p.gradient u x)) (volume.restrict (Ω : Set D))) :
    SatisfiesC3 Ω p (w1pVariationalEnergy Ω p G) := by
  obtain ⟨α₁, α₂, hα₁, hpt⟩ := hG
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set D)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  refine ⟨α₁, α₂ * (volume (Ω : Set D)).toReal, hα₁, fun u ↦ ?_⟩
  have hnorm_eq : ∫ x in (Ω : Set D), ‖W1p.gradient u x‖ ^ p.toReal =
      ‖W1p.gradient u‖ ^ p.toReal :=
    Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (W1p.gradient u)
  have hint_grad : Integrable (fun x ↦ ‖W1p.gradient u x‖ ^ p.toReal)
      (volume.restrict (Ω : Set D)) := by
    have hm := (Lp.memLp (W1p.gradient u)).norm_rpow hp0 hp_top
    have hint1 := hm.integrable_norm_rpow one_ne_zero ENNReal.one_ne_top
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hint1
  have hint_lhs : Integrable (fun x ↦ α₁ * ‖W1p.gradient u x‖ ^ p.toReal + α₂)
      (volume.restrict (Ω : Set D)) :=
    (hint_grad.const_mul α₁).add (integrable_const α₂)
  have hae : ∀ᵐ x ∂volume.restrict (Ω : Set D),
      α₁ * ‖W1p.gradient u x‖ ^ p.toReal + α₂ ≤ G x (W1p.value u x) (W1p.gradient u x) := by
    rw [ae_restrict_iff' Ω.isOpen.measurableSet]
    exact Eventually.of_forall fun x hx ↦ hpt x (subset_closure hx) _ _
  calc α₁ * ‖W1p.gradient u‖ ^ p.toReal + α₂ * (volume (Ω : Set D)).toReal
      = (∫ x in (Ω : Set D), α₁ * ‖W1p.gradient u x‖ ^ p.toReal) +
          (∫ _ in (Ω : Set D), α₂) := by
        rw [integral_const_mul, hnorm_eq, setIntegral_const, smul_eq_mul,
          Measure.real_def, mul_comm α₂]
    _ = ∫ x in (Ω : Set D), (α₁ * ‖W1p.gradient u x‖ ^ p.toReal + α₂) := by
        rw [← integral_add (hint_grad.const_mul α₁) (integrable_const α₂)]
    _ ≤ w1pVariationalEnergy Ω p G u := integral_mono_ae hint_lhs (hint u) hae

/-- Pointwise strict convexity `SatisfiesC2` of the energy density `G` implies `StrictConvexOn`
of `w1pVariationalEnergy Ω p G` on `W^{1,p}(Ω)` whenever `G(x, u(x), ∇u(x))` is integrable for
every `u ∈ W^{1,p}(Ω)`. -/
theorem SatisfiesC2.strictConvexOn_w1pVariationalEnergy {Ω : Opens D}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {G : D → ℝ → D → ℝ}
    (hG : SatisfiesC2 Ω G)
    (hint : ∀ u : W1p volume Ω p,
      Integrable (fun x ↦ G x (W1p.value u x) (W1p.gradient u x)) (volume.restrict (Ω : Set D))) :
    StrictConvexOn ℝ univ (w1pVariationalEnergy Ω p G) := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  let μ : Measure D := volume.restrict (Ω : Set D)
  have hval_ae : W1p.value (a • u + b • v) =ᵐ[μ]
      fun x ↦ a * W1p.value u x + b * W1p.value v x := by
    have hveq : W1p.value (a • u + b • v) = a • W1p.value u + b • W1p.value v := by
      simp only [← W1p.valueL_apply, map_add, map_smul]
    rw [hveq]
    filter_upwards [Lp.coeFn_add (a • W1p.value u) (b • W1p.value v),
      Lp.coeFn_smul a (W1p.value u), Lp.coeFn_smul b (W1p.value v)] with x hx1 hx2 hx3
    rw [hx1, Pi.add_apply, hx2, hx3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hgrad_ae : W1p.gradient (a • u + b • v) =ᵐ[μ]
      fun x ↦ a • W1p.gradient u x + b • W1p.gradient v x := by
    have hgeq : W1p.gradient (a • u + b • v) = a • W1p.gradient u + b • W1p.gradient v := by
      simp only [← W1p.gradientL_apply, map_add, map_smul]
    rw [hgeq]
    filter_upwards [Lp.coeFn_add (a • W1p.gradient u) (b • W1p.gradient v),
      Lp.coeFn_smul a (W1p.gradient u), Lp.coeFn_smul b (W1p.gradient v)] with x hx1 hx2 hx3
    rw [hx1, Pi.add_apply, hx2, hx3, Pi.smul_apply, Pi.smul_apply]
  let f₁ : D → ℝ := fun x ↦ G x (W1p.value (a • u + b • v) x) (W1p.gradient (a • u + b • v) x)
  let f₂ : D → ℝ := fun x ↦
    a * G x (W1p.value u x) (W1p.gradient u x) + b * G x (W1p.value v x) (W1p.gradient v x)
  have hint₁ : Integrable f₁ μ := hint (a • u + b • v)
  have hint₂ : Integrable f₂ μ := ((hint u).const_mul a).add ((hint v).const_mul b)
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ f₂ x - f₁ x := by
    filter_upwards [hval_ae, hgrad_ae, ae_restrict_mem Ω.isOpen.measurableSet] with x hvx hgx hxΩ
    have hconv := (hG x (subset_closure hxΩ)).convexOn.2
      (mem_univ (W1p.value u x, W1p.gradient u x))
      (mem_univ (W1p.value v x, W1p.gradient v x)) ha.le hb.le hab
    dsimp only [f₁, f₂]
    rw [hvx, hgx]
    simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, sub_nonneg] using hconv
  have hdiff_pos : 0 < ∫ x, (f₂ x - f₁ x) ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnonneg) (fun h0 ↦ ?_)
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnonneg (hint₂.sub hint₁)).mp h0.symm
    have hval_uv : W1p.value u =ᵐ[μ] W1p.value v := by
      filter_upwards [hval_ae, hgrad_ae, hae0, ae_restrict_mem Ω.isOpen.measurableSet]
        with x hvx hgx hx0 hxΩ
      by_contra hne
      have hp_ne : (W1p.value u x, W1p.gradient u x) ≠ (W1p.value v x, W1p.gradient v x) :=
        fun heq ↦ hne (congrArg Prod.fst heq)
      have hlt := (hG x (subset_closure hxΩ)).2
        (mem_univ (W1p.value u x, W1p.gradient u x))
        (mem_univ (W1p.value v x, W1p.gradient v x)) hp_ne ha hb hab
      dsimp only [f₁, f₂, Pi.zero_apply] at hx0
      rw [hvx, hgx] at hx0
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hlt
      linarith
    exact huv (W1p.ext_value (Lp.ext hval_uv))
  have hlt_int : ∫ x, f₁ x ∂μ < ∫ x, f₂ x ∂μ := by
    rw [integral_sub hint₂ hint₁] at hdiff_pos
    linarith
  have hf₂_eq : ∫ x, f₂ x ∂μ =
      a * w1pVariationalEnergy Ω p G u + b * w1pVariationalEnergy Ω p G v := by
    dsimp only [f₂]
    rw [integral_add ((hint u).const_mul a) ((hint v).const_mul b),
      integral_const_mul, integral_const_mul]
    rfl
  simpa only [w1pVariationalEnergy_apply, smul_eq_mul, hf₂_eq] using hlt_int

/-- **Condition C.4 (`a:strong-c`)**: `J` is strongly continuous in `W^{1,p}(Ω)`, i.e.,
`J(u_n) → J(u)` whenever `u_n → u` in `W^{1,p}(Ω)`. -/
def SatisfiesC4 (Ω : Opens D) (p : ℝ≥0∞) [Fact (1 ≤ p)] (J : W1p volume Ω p → ℝ) : Prop :=
  ∀ (u : W1p volume Ω p) (uSeq : ℕ → W1p volume Ω p),
    Tendsto uSeq atTop (𝓝 u) → Tendsto (fun n ↦ J (uSeq n)) atTop (𝓝 (J u))

/-- Definitional characterization of `SatisfiesC4`. -/
theorem satisfiesC4_def (Ω : Opens D) (p : ℝ≥0∞) [Fact (1 ≤ p)] (J : W1p volume Ω p → ℝ) :
    SatisfiesC4 Ω p J ↔
      ∀ (u : W1p volume Ω p) (uSeq : ℕ → W1p volume Ω p),
        Tendsto uSeq atTop (𝓝 u) → Tendsto (fun n ↦ J (uSeq n)) atTop (𝓝 (J u)) :=
  Iff.rfl

/-- Simp characterization of `SatisfiesC4`. -/
@[simp]
theorem satisfiesC4_iff {Ω : Opens D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {J : W1p volume Ω p → ℝ} :
    SatisfiesC4 Ω p J ↔
      ∀ (u : W1p volume Ω p) (uSeq : ℕ → W1p volume Ω p),
        Tendsto uSeq atTop (𝓝 u) → Tendsto (fun n ↦ J (uSeq n)) atTop (𝓝 (J u)) :=
  Iff.rfl

/-- Strong sequential continuity `SatisfiesC4` is equivalent to norm continuity of `J`. -/
theorem satisfiesC4_iff_continuous {Ω : Opens D} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {J : W1p volume Ω p → ℝ} :
    SatisfiesC4 Ω p J ↔ Continuous J :=
  ⟨fun h ↦ continuous_iff_seqContinuous.mpr fun uSeq u hu ↦ h u uSeq hu,
   fun h _ _ hu ↦ (h.tendsto _).comp hu⟩

end Conditions

section Remark5_1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Remark 5.1 (Existence and uniqueness of the continuous variational minimizer)**:
on a bounded, preconnected, nonempty Lipschitz domain `Ω` with `1 < p < ∞`, any strictly convex,
lower semicontinuous functional `J : W^{1,p}(Ω) → ℝ` satisfying Condition `C.3` admits a unique
minimizer `u^* ∈ W^{1,p}_0(Ω)`. -/
theorem existsUnique_variational_minimizer
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty)
    {J : W1p volume Ω p → ℝ}
    (hJ_strict : StrictConvexOn ℝ (w1p0Submodule volume Ω p : Set (W1p volume Ω p)) J)
    (hJ_lsc : LowerSemicontinuousOn J (w1p0Submodule volume Ω p : Set (W1p volume Ω p)))
    (hJ_c3 : SatisfiesC3 Ω p J) :
    ∃! u_star : W1p volume Ω p,
      u_star ∈ w1p0Submodule volume Ω p ∧
        IsMinOn J (w1p0Submodule volume Ω p : Set (W1p volume Ω p)) u_star := by
  obtain ⟨C₀, hC₀, hpoinc⟩ := generalized_poincare_boundary_trace hp_top hΩ hb hconn hne
  obtain ⟨α₁, α₂, hα₁, hc3⟩ := hJ_c3
  have hp_ge : (1 : ℝ) ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hp_top Fact.out
    simpa using h1
  have hcoerc : TauCeti.IsNormCoerciveOn (fun u ↦ (J u : EReal))
      (w1p0Submodule volume Ω p : Set (W1p volume Ω p)) := by
    refine TauCeti.isNormCoerciveOn_of_rpow_norm_le
      (α := α₁ * (C₀⁻¹) ^ p.toReal) (β := -α₂) (p := p.toReal)
      (by positivity) hp_ge fun u hu ↦ ?_
    have htr : TauCeti.W1p.frontierTrace hp_top hΩ hb u = 0 :=
      (TauCeti.W1p.mem_w1p0Submodule_iff_frontierTrace_eq_zero hp_top hΩ hb u).1 hu
    have hu_le : ‖u‖ ≤ C₀ * ‖TauCeti.W1p.gradient u‖ := by
      simpa [htr] using hpoinc u
    have hgrad_ge : C₀⁻¹ * ‖u‖ ≤ ‖TauCeti.W1p.gradient u‖ := by
      rw [inv_mul_le_iff₀ hC₀]
      exact hu_le
    have hrpow : (C₀⁻¹) ^ p.toReal * ‖u‖ ^ p.toReal ≤ ‖TauCeti.W1p.gradient u‖ ^ p.toReal := by
      rw [← Real.mul_rpow (inv_nonneg.mpr hC₀.le) (norm_nonneg u)]
      exact Real.rpow_le_rpow (by positivity) hgrad_ge (zero_le_one.trans hp_ge)
    refine EReal.coe_le_coe_iff.mpr ?_
    have hmul : α₁ * ((C₀⁻¹) ^ p.toReal * ‖u‖ ^ p.toReal) ≤
        α₁ * ‖TauCeti.W1p.gradient u‖ ^ p.toReal :=
      mul_le_mul_of_nonneg_left hrpow hα₁.le
    linarith [hc3 u]
  have hrefl : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (W1p volume Ω p)) :=
    TauCeti.W1p.surjective_inclusionInDoubleDual hp hp_top
  exact TauCeti.existsUnique_isMinOn_of_strictConvexOn hrefl
    ⟨0, (w1p0Submodule volume Ω p).zero_mem⟩
    (w1p0Submodule volume Ω p).isClosed
    hJ_strict hJ_lsc (Or.inr hcoerc)

end Remark5_1

/-! ### Section 2: Cardinal Basis, Nodal Subspace, and Extended Functionals `F_M`, `F` -/

section BasisAndFunctionals

variable {X : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- The `i`-th optimal recovery cardinal basis function `ψ_i ∈ H` solving Eq. (5.1)
(`eqn:optimal-recovery-basis`): minimum `H`-norm interpolant with `ψ_i(x_j) = δ_{ij}`. -/
def optimalRecoveryCardinalBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) (i : ι) : H :=
  optimalRecoveryRepresenter (rieszDualityOp H) (fun j ↦ RKHS.eval H (x j)) (Pi.single i 1)

/-- Definitional unfolding of `optimalRecoveryCardinalBasis`. -/
theorem optimalRecoveryCardinalBasis_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) (i : ι) :
    optimalRecoveryCardinalBasis H x i =
      optimalRecoveryRepresenter (rieszDualityOp H) (fun j ↦ RKHS.eval H (x j))
        (Pi.single i 1) := by
  unfold optimalRecoveryCardinalBasis; rfl

/-- Evaluation of `optimalRecoveryCardinalBasis`. -/
@[simp]
theorem optimalRecoveryCardinalBasis_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) (i : ι) (y : X) :
    (optimalRecoveryCardinalBasis H x i) y =
      (optimalRecoveryRepresenter (rieszDualityOp H)
        (fun j ↦ RKHS.eval H (x j)) (Pi.single i 1)) y := by
  rw [optimalRecoveryCardinalBasis_def]

/-- Riesz representer identity `rieszDualityOp H (RKHS.eval H y) = RKHS.kerFun H y 1`. -/
theorem rieszDualityOp_rkhs_eval (y : X) :
    rieszDualityOp H (RKHS.eval H y) = RKHS.kerFun H y 1 := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [real_inner_comm, inner_rieszDualityOp, RKHS.eval_apply, real_inner_comm, RKHS.kerFun_inner]
  simp

/-- Each cardinal basis function `ψ_i` belongs to `RKHS.nodalSubspace H x`. -/
theorem optimalRecoveryCardinalBasis_mem_nodalSubspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) (i : ι) :
    optimalRecoveryCardinalBasis H x i ∈ RKHS.nodalSubspace H x := by
  rw [optimalRecoveryCardinalBasis_def, optimalRecoveryRepresenter_def]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  rw [rieszDualityOp_rkhs_eval]
  exact RKHS.kerFun_mem_nodalSubspace x j

/-- Kronecker-delta interpolation property `ψ_i(x_j) = δ_{ij}` when the observation Gram matrix
is positive definite. -/
theorem optimalRecoveryCardinalBasis_apply_node {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → X}
    (hG : (obsGramMatrix (rieszDualityOp H) (fun j ↦ RKHS.eval H (x j))).PosDef)
    (i j : ι) :
    (optimalRecoveryCardinalBasis H x i) (x j) = Pi.single (M := fun _ ↦ ℝ) i 1 j := by
  rw [optimalRecoveryCardinalBasis_def, ← RKHS.eval_apply]
  exact optimalRecoveryRepresenter_constraint hG (Pi.single i 1) j

/-- Minimum-norm optimality of `ψ_i` (Eq. (5.1), `eqn:optimal-recovery-basis`). -/
theorem optimalRecoveryCardinalBasis_isOptimalRecoveryMin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → X}
    (hG : (obsGramMatrix (rieszDualityOp H) (fun j ↦ RKHS.eval H (x j))).PosDef)
    (i : ι) :
    IsOptimalRecoveryMin (rieszDualityOp H) (fun j ↦ RKHS.eval H (x j)) (Pi.single i 1)
      (optimalRecoveryCardinalBasis H x i) :=
  optimalRecoveryRepresenter_isOptimalRecoveryMin
    (isSymmetricDualityOp_rieszDualityOp H) (isPosDefDualityOp_rieszDualityOp H) hG (Pi.single i 1)

/-- Linear independence of the cardinal basis `{ψ_i}_{i ∈ ι}` when the observation Gram matrix is
positive definite. -/
theorem optimalRecoveryCardinalBasis_linearIndependent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → X}
    (hG : (obsGramMatrix (rieszDualityOp H) (fun j ↦ RKHS.eval H (x j))).PosDef) :
    LinearIndependent ℝ (optimalRecoveryCardinalBasis H x) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have heval : (∑ i, c i • optimalRecoveryCardinalBasis H x i) (x j) = 0 := by
    rw [hc, RKHS.coe_zero, Pi.zero_apply]
  have hsum : (∑ i, c i • optimalRecoveryCardinalBasis H x i) (x j) = c j := by
    trans ∑ i, c i * (optimalRecoveryCardinalBasis H x i) (x j)
    · clear heval
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, RKHS.coe_add, Pi.add_apply,
          RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, ih]
    · simp only [optimalRecoveryCardinalBasis_apply_node H hG, Pi.single_apply, mul_ite, mul_one,
        mul_zero]
      simp
  exact hsum.symm.trans heval

/-- The finite-dimensional nodal subspace `U_M = span{ψ_1, ..., ψ_M} ⊆ H` (lines 1608–1610). -/
def rkhsNodalSubspace {ι : Type*} (x : ι → X) : Submodule ℝ H :=
  RKHS.nodalSubspace H x

/-- Definitional unfolding of `rkhsNodalSubspace`. -/
theorem rkhsNodalSubspace_def {ι : Type*} (x : ι → X) :
    rkhsNodalSubspace H x = RKHS.nodalSubspace H x := by
  unfold rkhsNodalSubspace; rfl

/-- Membership characterization of `rkhsNodalSubspace`. -/
@[simp]
theorem mem_rkhsNodalSubspace_iff {ι : Type*} {x : ι → X} {u : H} :
    u ∈ rkhsNodalSubspace H x ↔ u ∈ RKHS.nodalSubspace H x := by
  rw [rkhsNodalSubspace_def]

/-- Every `u ∈ rkhsNodalSubspace H x` expands in the cardinal basis as `∑ i, u(x_i) • ψ_i` when
the observation Gram matrix is positive definite. -/
theorem eq_sum_optimalRecoveryCardinalBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → X}
    (hG : (obsGramMatrix (rieszDualityOp H) (fun j ↦ RKHS.eval H (x j))).PosDef)
    {u : H} (hu : u ∈ rkhsNodalSubspace H x) :
    u = ∑ i, u (x i) • optimalRecoveryCardinalBasis H x i := by
  set w : H := ∑ i, u (x i) • optimalRecoveryCardinalBasis H x i
  have hw_mem : w ∈ RKHS.nodalSubspace H x :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (optimalRecoveryCardinalBasis_mem_nodalSubspace H x i)
  have hw_interp : ∀ j, w (x j) = u (x j) := fun j ↦ by
    dsimp only [w]
    trans ∑ i, u (x i) * (optimalRecoveryCardinalBasis H x i) (x j)
    · induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, RKHS.coe_add, Pi.add_apply,
          RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, ih]
    · simp only [optimalRecoveryCardinalBasis_apply_node H hG, Pi.single_apply, mul_ite, mul_one,
        mul_zero]
      simp
  have hdiff_mem : u - w ∈ RKHS.nodalSubspace H x :=
    Submodule.sub_mem _ ((mem_rkhsNodalSubspace_iff H).1 hu) hw_mem
  have horth : ⟪u - w, u - w⟫_ℝ = 0 :=
    RKHS.inner_sub_eq_zero_of_mem_nodalSubspace hw_interp hdiff_mem
  exact sub_eq_zero.mp (inner_self_eq_zero.mp horth)

/-- The span of the cardinal basis `{ψ_i}_{i ∈ ι}` coincides with `rkhsNodalSubspace H x`. -/
theorem span_optimalRecoveryCardinalBasis_eq_rkhsNodalSubspace {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → X}
    (hG : (obsGramMatrix (rieszDualityOp H) (fun j ↦ RKHS.eval H (x j))).PosDef) :
    Submodule.span ℝ (Set.range (optimalRecoveryCardinalBasis H x)) = rkhsNodalSubspace H x := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_rkhsNodalSubspace_iff]
    exact optimalRecoveryCardinalBasis_mem_nodalSubspace H x i
  · intro u hu
    rw [eq_sum_optimalRecoveryCardinalBasis H hG hu]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The latent optimal recovery interpolant `u_M^z` (Eq. (3.4), `eqn:uz`) with interior values `z`
at `xΩ` and zero values at boundary collocation points `xb`. -/
def optimalRecoveryLatentRepresenter {MΩ M_b : ℕ}
    (xΩ : Fin MΩ → X) (xb : Fin M_b → X) (z : Fin MΩ → ℝ) : H :=
  optimalRecoveryRepresenter (rieszDualityOp H)
    (fun k ↦ RKHS.eval H (Sum.elim xΩ xb k)) (Sum.elim z 0)

/-- Definitional unfolding of `optimalRecoveryLatentRepresenter`. -/
theorem optimalRecoveryLatentRepresenter_def {MΩ M_b : ℕ}
    (xΩ : Fin MΩ → X) (xb : Fin M_b → X) (z : Fin MΩ → ℝ) :
    optimalRecoveryLatentRepresenter H xΩ xb z =
      optimalRecoveryRepresenter (rieszDualityOp H)
        (fun k ↦ RKHS.eval H (Sum.elim xΩ xb k)) (Sum.elim z 0) := by
  unfold optimalRecoveryLatentRepresenter; rfl

/-- Evaluation of `optimalRecoveryLatentRepresenter`. -/
@[simp]
theorem optimalRecoveryLatentRepresenter_apply {MΩ M_b : ℕ}
    (xΩ : Fin MΩ → X) (xb : Fin M_b → X) (z : Fin MΩ → ℝ) (y : X) :
    (optimalRecoveryLatentRepresenter H xΩ xb z) y =
      (optimalRecoveryRepresenter (rieszDualityOp H)
        (fun k ↦ RKHS.eval H (Sum.elim xΩ xb k)) (Sum.elim z 0)) y := by
  rw [optimalRecoveryLatentRepresenter_def]

/-- `u_M^z` belongs to `rkhsNodalSubspace H (Sum.elim xΩ xb)`. -/
theorem optimalRecoveryLatentRepresenter_mem_rkhsNodalSubspace {MΩ M_b : ℕ}
    (xΩ : Fin MΩ → X) (xb : Fin M_b → X) (z : Fin MΩ → ℝ) :
    optimalRecoveryLatentRepresenter H xΩ xb z ∈ rkhsNodalSubspace H (Sum.elim xΩ xb) := by
  rw [optimalRecoveryLatentRepresenter_def, optimalRecoveryRepresenter_def,
    mem_rkhsNodalSubspace_iff]
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
  rw [rieszDualityOp_rkhs_eval]
  exact RKHS.kerFun_mem_nodalSubspace (Sum.elim xΩ xb) k

/-- Interior collocation property `u_M^z(xΩ i) = z i`. -/
theorem optimalRecoveryLatentRepresenter_apply_inl {MΩ M_b : ℕ}
    {xΩ : Fin MΩ → X} {xb : Fin M_b → X}
    (hG : (obsGramMatrix (rieszDualityOp H)
      (fun k ↦ RKHS.eval H (Sum.elim xΩ xb k))).PosDef)
    (z : Fin MΩ → ℝ) (i : Fin MΩ) :
    (optimalRecoveryLatentRepresenter H xΩ xb z) (xΩ i) = z i := by
  rw [optimalRecoveryLatentRepresenter_def, ← RKHS.eval_apply]
  exact optimalRecoveryRepresenter_constraint hG (Sum.elim z 0) (Sum.inl i)

/-- Boundary collocation property `u_M^z(xb j) = 0`. -/
theorem optimalRecoveryLatentRepresenter_apply_inr {MΩ M_b : ℕ}
    {xΩ : Fin MΩ → X} {xb : Fin M_b → X}
    (hG : (obsGramMatrix (rieszDualityOp H)
      (fun k ↦ RKHS.eval H (Sum.elim xΩ xb k))).PosDef)
    (z : Fin MΩ → ℝ) (j : Fin M_b) :
    (optimalRecoveryLatentRepresenter H xΩ xb z) (xb j) = 0 := by
  rw [optimalRecoveryLatentRepresenter_def, ← RKHS.eval_apply]
  exact optimalRecoveryRepresenter_constraint hG (Sum.elim z 0) (Sum.inr j)

/-- Linearity of `z ↦ u_M^z` as a linear map `(Fin MΩ → ℝ) →ₗ[ℝ] H`. -/
def optimalRecoveryLatentLinearMap {MΩ M_b : ℕ}
    (xΩ : Fin MΩ → X) (xb : Fin M_b → X) : (Fin MΩ → ℝ) →ₗ[ℝ] H where
  toFun := optimalRecoveryLatentRepresenter H xΩ xb
  map_add' z₁ z₂ := by
    simp only [optimalRecoveryLatentRepresenter_def, optimalRecoveryRepresenter_def]
    have hsum : Sum.elim (z₁ + z₂) (0 : Fin M_b → ℝ) = Sum.elim z₁ 0 + Sum.elim z₂ 0 := by
      ext (i | j) <;> simp
    rw [hsum, Matrix.mulVec_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [add_smul]
  map_smul' c z := by
    simp only [optimalRecoveryLatentRepresenter_def, optimalRecoveryRepresenter_def,
      RingHom.id_apply]
    have hsmul : Sum.elim (c • z) (0 : Fin M_b → ℝ) = c • Sum.elim z 0 := by
      ext (i | j) <;> simp
    rw [hsmul, Matrix.mulVec_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [smul_smul]

/-- Characterization of boundary-vanishing nodal functions: every `u ∈ rkhsNodalSubspace` with
`∀ j, u(xb j) = 0` equals `u_M^z` for `z i = u(xΩ i)`. -/
theorem eq_optimalRecoveryLatentRepresenter_of_mem_nodalSubspace {MΩ M_b : ℕ}
    {xΩ : Fin MΩ → X} {xb : Fin M_b → X}
    (hG : (obsGramMatrix (rieszDualityOp H)
      (fun k ↦ RKHS.eval H (Sum.elim xΩ xb k))).PosDef)
    {u : H} (hu : u ∈ rkhsNodalSubspace H (Sum.elim xΩ xb))
    (hb : ∀ j : Fin M_b, u (xb j) = 0) :
    u = optimalRecoveryLatentRepresenter H xΩ xb (fun i ↦ u (xΩ i)) := by
  set w := optimalRecoveryLatentRepresenter H xΩ xb (fun i ↦ u (xΩ i))
  have hw_mem : w ∈ RKHS.nodalSubspace H (Sum.elim xΩ xb) := by
    rw [← mem_rkhsNodalSubspace_iff]
    exact optimalRecoveryLatentRepresenter_mem_rkhsNodalSubspace H xΩ xb _
  have hw_interp : ∀ k, w (Sum.elim xΩ xb k) = u (Sum.elim xΩ xb k) := by
    rintro (i | j)
    · exact optimalRecoveryLatentRepresenter_apply_inl H hG _ i
    · rw [Sum.elim_inr, optimalRecoveryLatentRepresenter_apply_inr H hG, hb j]
  have hdiff_mem : u - w ∈ RKHS.nodalSubspace H (Sum.elim xΩ xb) :=
    Submodule.sub_mem _ ((mem_rkhsNodalSubspace_iff H).1 hu) hw_mem
  have horth : ⟪u - w, u - w⟫_ℝ = 0 :=
    RKHS.inner_sub_eq_zero_of_mem_nodalSubspace hw_interp hdiff_mem
  exact sub_eq_zero.mp (inner_self_eq_zero.mp horth)

end BasisAndFunctionals

section ExtendedFunctionals

variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H D ℝ]

/-- The discrete extended functional `F_M : W^{1,p}(Ω) → EReal` (Eq. (5.2), `eqn:F-M`):
equals `J(u)` when `u = ι(v)` for some `v ∈ rkhsNodalSubspace H (Sum.elim xΩ xb)` vanishing at all
boundary collocation points `xb j`, and `⊤` otherwise. -/
def discreteGammaFunctional {Ω : Opens D} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ι : H →L[ℝ] W1p volume Ω p) {MΩ M_b : ℕ}
    (xΩ : Fin MΩ → D) (xb : Fin M_b → D)
    (J : W1p volume Ω p → ℝ) (u : W1p volume Ω p) : EReal :=
  @ite _ (∃ v ∈ rkhsNodalSubspace H (Sum.elim xΩ xb), (∀ j, v (xb j) = 0) ∧ ι v = u)
    (Classical.propDecidable _) (J u : EReal) ⊤

/-- Definitional unfolding of `discreteGammaFunctional`. -/
theorem discreteGammaFunctional_def {Ω : Opens D} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ι : H →L[ℝ] W1p volume Ω p) {MΩ M_b : ℕ}
    (xΩ : Fin MΩ → D) (xb : Fin M_b → D) (J : W1p volume Ω p → ℝ) :
    discreteGammaFunctional ι xΩ xb J = fun u ↦
      @ite _ (∃ v ∈ rkhsNodalSubspace H (Sum.elim xΩ xb), (∀ j, v (xb j) = 0) ∧ ι v = u)
        (Classical.propDecidable _) (J u : EReal) ⊤ := by
  unfold discreteGammaFunctional; rfl

/-- On feasible nodal functions `ι v`, `discreteGammaFunctional` evaluates to `J (ι v)`. -/
theorem discreteGammaFunctional_of_mem {Ω : Opens D} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ι : H →L[ℝ] W1p volume Ω p) {MΩ M_b : ℕ}
    {xΩ : Fin MΩ → D} {xb : Fin M_b → D} (J : W1p volume Ω p → ℝ)
    {v : H} (hv : v ∈ rkhsNodalSubspace H (Sum.elim xΩ xb))
    (hb : ∀ j, v (xb j) = 0) :
    discreteGammaFunctional ι xΩ xb J (ι v) = (J (ι v) : EReal) := by
  rw [discreteGammaFunctional_def]
  exact @ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
    fun h ↦ False.elim (h ⟨v, hv, hb, rfl⟩)

/-- Outside the boundary-constrained nodal subspace, `discreteGammaFunctional` equals `⊤`. -/
theorem discreteGammaFunctional_of_not_mem {Ω : Opens D} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ι : H →L[ℝ] W1p volume Ω p) {MΩ M_b : ℕ}
    {xΩ : Fin MΩ → D} {xb : Fin M_b → D} (J : W1p volume Ω p → ℝ) {u : W1p volume Ω p}
    (hu : ¬ ∃ v ∈ rkhsNodalSubspace H (Sum.elim xΩ xb), (∀ j, v (xb j) = 0) ∧ ι v = u) :
    discreteGammaFunctional ι xΩ xb J u = ⊤ := by
  rw [discreteGammaFunctional_def]
  exact @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ False.elim (hu h)

/-- `discreteGammaFunctional` always dominates `(J u : EReal)`. -/
theorem coe_le_discreteGammaFunctional {Ω : Opens D} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ι : H →L[ℝ] W1p volume Ω p) {MΩ M_b : ℕ}
    (xΩ : Fin MΩ → D) (xb : Fin M_b → D) (J : W1p volume Ω p → ℝ) (u : W1p volume Ω p) :
    (J u : EReal) ≤ discreteGammaFunctional ι xΩ xb J u := by
  by_cases hmem : ∃ v ∈ rkhsNodalSubspace H (Sum.elim xΩ xb), (∀ j, v (xb j) = 0) ∧ ι v = u
  · obtain ⟨v, hv, hb, rfl⟩ := hmem
    rw [discreteGammaFunctional_of_mem ι J hv hb]
  · rw [discreteGammaFunctional_of_not_mem ι J hmem]
    exact le_top

/-- The limiting extended functional `F : W^{1,p}(Ω) → EReal` (Eq. (5.3), `eqn:F-inf`):
equals `J(u)` when `u ∈ W^{1,p}_0(Ω)` and `⊤` otherwise. -/
def limitGammaFunctional (Ω : Opens D) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : W1p volume Ω p → ℝ) (u : W1p volume Ω p) : EReal :=
  @ite _ (u ∈ w1p0Submodule volume Ω p) (Classical.propDecidable _) (J u : EReal) ⊤

/-- Definitional unfolding of `limitGammaFunctional`. -/
theorem limitGammaFunctional_def (Ω : Opens D) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : W1p volume Ω p → ℝ) :
    limitGammaFunctional Ω p J = fun u ↦
      @ite _ (u ∈ w1p0Submodule volume Ω p) (Classical.propDecidable _) (J u : EReal) ⊤ := by
  unfold limitGammaFunctional; rfl

/-- For `u ∈ W^{1,p}_0(Ω)`, `limitGammaFunctional` equals `(J u : EReal)`. -/
theorem limitGammaFunctional_of_mem {Ω : Opens D} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (J : W1p volume Ω p → ℝ) {u : W1p volume Ω p} (hu : u ∈ w1p0Submodule volume Ω p) :
    limitGammaFunctional Ω p J u = (J u : EReal) := by
  rw [limitGammaFunctional_def]
  exact @ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ False.elim (h hu)

/-- For `u ∉ W^{1,p}_0(Ω)`, `limitGammaFunctional` equals `⊤`. -/
theorem limitGammaFunctional_of_not_mem {Ω : Opens D} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (J : W1p volume Ω p → ℝ) {u : W1p volume Ω p} (hu : u ∉ w1p0Submodule volume Ω p) :
    limitGammaFunctional Ω p J u = ⊤ := by
  rw [limitGammaFunctional_def]
  exact @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ False.elim (hu h)

end ExtendedFunctionals

/-! ### Section 3: Quadratic Stiffness Estimate (Lemma 5.1) and Discrete Existence (Theorem 5.1) -/

section Lemma5_1_and_Theorem5_1

section NodalContinuity

variable {D H : Type*} [TopologicalSpace D] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H D ℝ]

/-- Every element of `rkhsNodalSubspace H x` is continuous on `closure Ω` whenever the kernel is
jointly continuous on `closure Ω ×ˢ closure Ω`. -/
theorem continuousOn_closure_of_mem_nodalSubspace
    {Ω : Opens D}
    (hK_cont : ContinuousOn (fun q : D × D ↦ RKHS.kernel H q.1 q.2 1)
      (closure (Ω : Set D) ×ˢ closure (Ω : Set D)))
    {ι : Type*} (x : ι → D) (hx : ∀ k, x k ∈ closure (Ω : Set D))
    {v : H} (hv : v ∈ rkhsNodalSubspace H x) :
    ContinuousOn (v : D → ℝ) (closure (Ω : Set D)) := by
  rw [mem_rkhsNodalSubspace_iff, RKHS.nodalSubspace_def] at hv
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨k, rfl⟩ := hu
    have hcomp : ContinuousOn (fun y : D ↦ RKHS.kernel H y (x k) 1) (closure (Ω : Set D)) :=
      hK_cont.comp (continuous_id.continuousOn.prodMk continuousOn_const)
        fun y hy ↦ ⟨hy, hx k⟩
    have heq : (fun y : D ↦ (RKHS.kerFun H (x k) 1 : H) y) =
        fun y ↦ RKHS.kernel H y (x k) 1 := by
      ext y; exact RKHS.kerFun_apply H (x k) 1 y
    simpa only [heq] using hcomp
  | zero =>
    rw [RKHS.coe_zero]
    exact continuousOn_const
  | add u w _ _ hu hw =>
    rw [RKHS.coe_add]
    exact hu.add hw
  | smul c u _ hu =>
    rw [RKHS.coe_smul]
    exact continuousOn_const.mul hu

omit [TopologicalSpace D] in
/-- Decomposition of `u_M^z` as `∑ i, z i • ψ_{inl i}` when `K(x, x)` is positive definite. -/
private theorem optimalRecoveryLatentRepresenter_eq_sum_cardinalBasis {MΩ M_b : ℕ}
    {xΩ : Fin MΩ → D} {xb : Fin M_b → D}
    (hG : (obsGramMatrix (rieszDualityOp H)
      (fun k ↦ RKHS.eval H (Sum.elim xΩ xb k))).PosDef)
    (z : Fin MΩ → ℝ) :
    optimalRecoveryLatentRepresenter H xΩ xb z =
      ∑ i : Fin MΩ, z i • optimalRecoveryCardinalBasis H (Sum.elim xΩ xb) (Sum.inl i) := by
  have hmem := optimalRecoveryLatentRepresenter_mem_rkhsNodalSubspace H xΩ xb z
  rw [eq_sum_optimalRecoveryCardinalBasis H hG hmem, Fintype.sum_sum_type]
  have hright : (∑ j : Fin M_b,
      (optimalRecoveryLatentRepresenter H xΩ xb z) (Sum.elim xΩ xb (Sum.inr j)) •
        optimalRecoveryCardinalBasis H (Sum.elim xΩ xb) (Sum.inr j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [optimalRecoveryLatentRepresenter_apply_inr H hG]
  rw [hright, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [optimalRecoveryLatentRepresenter_apply_inl H hG]

end NodalContinuity

variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H D ℝ]

/-- If a nodal RKHS function `v` has vanishing weak gradient on a preconnected open set `Ω` and
vanishes at a boundary collocation point `xb 0 ∈ closure Ω`, then `v` vanishes identically on
`closure Ω`, and hence its interior node vector `z` is zero. -/
theorem eq_zero_of_gradient_latentRepresenter_eq_zero
    {Ω : Opens D} (hconn : IsPreconnected (Ω : Set D))
    (hK_cont : ContinuousOn (fun q : D × D ↦ RKHS.kernel H q.1 q.2 1)
      (closure (Ω : Set D) ×ˢ closure (Ω : Set D)))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (ι : H →L[ℝ] W1p volume Ω p)
    (hι_val : ∀ v : H,
      TauCeti.W1p.value (ι v) =ᵐ[volume.restrict (Ω : Set D)] (v : D → ℝ))
    {MΩ M_b : ℕ} {xΩ : Fin MΩ → D} {xb : Fin (M_b + 1) → D}
    (hxΩ : ∀ i, xΩ i ∈ closure (Ω : Set D))
    (hxb : ∀ j, xb j ∈ closure (Ω : Set D))
    (hG : (obsGramMatrix (rieszDualityOp H)
      (fun k ↦ RKHS.eval H (Sum.elim xΩ xb k))).PosDef)
    {z : Fin MΩ → ℝ}
    (hgrad : TauCeti.W1p.gradient (ι (optimalRecoveryLatentRepresenter H xΩ xb z)) = 0) :
    z = 0 := by
  set v := optimalRecoveryLatentRepresenter H xΩ xb z
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hgrad
  have hae : (v : D → ℝ) =ᵐ[volume.restrict (Ω : Set D)] fun _ ↦ c :=
    (hι_val v).symm.trans hc
  have hv_cont : ContinuousOn (v : D → ℝ) (closure (Ω : Set D)) :=
    continuousOn_closure_of_mem_nodalSubspace hK_cont (Sum.elim xΩ xb)
      (fun k ↦ Sum.casesOn k hxΩ hxb)
      (optimalRecoveryLatentRepresenter_mem_rkhsNodalSubspace H xΩ xb z)
  have heq_Ω : EqOn (v : D → ℝ) (fun _ ↦ c) (Ω : Set D) :=
    Measure.eqOn_of_ae_eq hae (hv_cont.mono subset_closure) continuousOn_const
      (by rw [Ω.isOpen.interior_eq]; exact subset_closure)
  have heq_cl : EqOn (v : D → ℝ) (fun _ ↦ c) (closure (Ω : Set D)) :=
    heq_Ω.of_subset_closure hv_cont continuousOn_const subset_closure Subset.rfl
  have hc0 : c = 0 := by
    have h0 := heq_cl (hxb 0)
    rw [optimalRecoveryLatentRepresenter_apply_inr H hG z 0] at h0
    exact h0.symm
  ext i
  rw [← optimalRecoveryLatentRepresenter_apply_inl H hG z i, heq_cl (hxΩ i), hc0, Pi.zero_apply]

/-- The interior-block stiffness Gram matrix `M₁₁ ∈ ℝ^{MΩ × MΩ}` with entries
`(M₁₁)_{ij} = ∫_Ω ⟪∇ψ_i(x), ∇ψ_j(x)⟫ dx` (Lemma 5.1, line 1671). -/
def stiffnessGramBlock {Ω : Opens D} (ι : H →L[ℝ] W1p volume Ω 2)
    {MΩ M_b : ℕ} (xΩ : Fin MΩ → D) (xb : Fin M_b → D) : Matrix (Fin MΩ) (Fin MΩ) ℝ :=
  Matrix.of fun i j ↦
    ⟪TauCeti.W1p.gradient (ι (optimalRecoveryCardinalBasis H (Sum.elim xΩ xb) (Sum.inl i))),
     TauCeti.W1p.gradient (ι (optimalRecoveryCardinalBasis H (Sum.elim xΩ xb) (Sum.inl j)))⟫_ℝ

/-- Definitional unfolding of `stiffnessGramBlock`. -/
theorem stiffnessGramBlock_def {Ω : Opens D} (ι : H →L[ℝ] W1p volume Ω 2)
    {MΩ M_b : ℕ} (xΩ : Fin MΩ → D) (xb : Fin M_b → D) :
    stiffnessGramBlock ι xΩ xb = Matrix.of fun i j ↦
      ⟪TauCeti.W1p.gradient
          (ι (optimalRecoveryCardinalBasis H (Sum.elim xΩ xb) (Sum.inl i))),
       TauCeti.W1p.gradient
          (ι (optimalRecoveryCardinalBasis H (Sum.elim xΩ xb) (Sum.inl j)))⟫_ℝ := by
  unfold stiffnessGramBlock; rfl

/-- Entrywise evaluation of `stiffnessGramBlock`. -/
@[simp]
theorem stiffnessGramBlock_apply {Ω : Opens D} (ι : H →L[ℝ] W1p volume Ω 2)
    {MΩ M_b : ℕ} (xΩ : Fin MΩ → D) (xb : Fin M_b → D) (i j : Fin MΩ) :
    stiffnessGramBlock ι xΩ xb i j =
      ⟪TauCeti.W1p.gradient
          (ι (optimalRecoveryCardinalBasis H (Sum.elim xΩ xb) (Sum.inl i))),
       TauCeti.W1p.gradient
          (ι (optimalRecoveryCardinalBasis H (Sum.elim xΩ xb) (Sum.inl j)))⟫_ℝ := by
  rw [stiffnessGramBlock_def]; rfl

/-- Quadratic form identity `zᵀ M₁₁ z = ∫_Ω ‖∇u_M^z(x)‖² dx` (Eq. (5.4), line 1662). -/
theorem stiffnessGramBlock_quadForm {Ω : Opens D} (ι : H →L[ℝ] W1p volume Ω 2)
    {MΩ M_b : ℕ} {xΩ : Fin MΩ → D} {xb : Fin M_b → D}
    (hG : (obsGramMatrix (rieszDualityOp H)
      (fun k ↦ RKHS.eval H (Sum.elim xΩ xb k))).PosDef)
    (z : Fin MΩ → ℝ) :
    z ⬝ᵥ (stiffnessGramBlock ι xΩ xb *ᵥ z) =
      ∫ x in (Ω : Set D),
        ‖TauCeti.W1p.gradient (ι (optimalRecoveryLatentRepresenter H xΩ xb z)) x‖ ^ 2 := by
  let g : Fin MΩ → Lp D 2 (volume.restrict (Ω : Set D)) := fun i ↦
    TauCeti.W1p.gradient (ι (optimalRecoveryCardinalBasis H (Sum.elim xΩ xb) (Sum.inl i)))
  have hgrad_sum : TauCeti.W1p.gradient (ι (optimalRecoveryLatentRepresenter H xΩ xb z)) =
      ∑ i : Fin MΩ, z i • g i := by
    rw [optimalRecoveryLatentRepresenter_eq_sum_cardinalBasis hG z, map_sum,
      ← TauCeti.W1p.gradientL_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, TauCeti.W1p.gradientL_apply]
  rw [TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, hgrad_sum,
    ← real_inner_self_eq_norm_sq, sum_inner]
  simp only [dotProduct, Matrix.mulVec, stiffnessGramBlock_apply, g, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

/-- **Lemma 5.1, positive definiteness of `M₁₁` (`lem:quadratic-estimate`, line 1673)**:
for a preconnected open set `Ω` with at least one boundary collocation point (`Fin (M_b + 1)`),
the interior stiffness Gram block `stiffnessGramBlock ι xΩ xb` is positive definite. -/
theorem stiffnessGramBlock_posDef {Ω : Opens D} (hconn : IsPreconnected (Ω : Set D))
    (hK_cont : ContinuousOn (fun q : D × D ↦ RKHS.kernel H q.1 q.2 1)
      (closure (Ω : Set D) ×ˢ closure (Ω : Set D)))
    (ι : H →L[ℝ] W1p volume Ω 2)
    (hι_val : ∀ v : H,
      TauCeti.W1p.value (ι v) =ᵐ[volume.restrict (Ω : Set D)] (v : D → ℝ))
    {MΩ M_b : ℕ} {xΩ : Fin MΩ → D} {xb : Fin (M_b + 1) → D}
    (hxΩ : ∀ i, xΩ i ∈ closure (Ω : Set D))
    (hxb : ∀ j, xb j ∈ closure (Ω : Set D))
    (hG : (obsGramMatrix (rieszDualityOp H)
      (fun k ↦ RKHS.eval H (Sum.elim xΩ xb k))).PosDef) :
    (stiffnessGramBlock ι xΩ xb).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun z hz ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, stiffnessGramBlock_apply, real_inner_comm]
  · simp only [star_trivial, stiffnessGramBlock_quadForm ι hG,
      TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    have hgrad_ne : TauCeti.W1p.gradient (ι (optimalRecoveryLatentRepresenter H xΩ xb z)) ≠ 0 :=
      fun h0 ↦ hz
        (eq_zero_of_gradient_latentRepresenter_eq_zero hconn hK_cont ι hι_val hxΩ hxb hG h0)
    exact sq_pos_of_pos (norm_pos_iff.mpr hgrad_ne)

/-- **Lemma 5.1, quantitative lower bound (`lem:quadratic-estimate`, lines 1680–1685)**:
there exists `α > 0` such that `α * ∑ i, z i ^ 2 ≤ ∫_Ω ‖∇u_M^z(x)‖² dx` for all `z : Fin MΩ → ℝ`. -/
theorem exists_pos_mul_sum_sq_le_integral_norm_gradient_sq
    {Ω : Opens D} (hconn : IsPreconnected (Ω : Set D))
    (hK_cont : ContinuousOn (fun q : D × D ↦ RKHS.kernel H q.1 q.2 1)
      (closure (Ω : Set D) ×ˢ closure (Ω : Set D)))
    (ι : H →L[ℝ] W1p volume Ω 2)
    (hι_val : ∀ v : H,
      TauCeti.W1p.value (ι v) =ᵐ[volume.restrict (Ω : Set D)] (v : D → ℝ))
    {MΩ M_b : ℕ} {xΩ : Fin MΩ → D} {xb : Fin (M_b + 1) → D}
    (hxΩ : ∀ i, xΩ i ∈ closure (Ω : Set D))
    (hxb : ∀ j, xb j ∈ closure (Ω : Set D))
    (hG : (obsGramMatrix (rieszDualityOp H)
      (fun k ↦ RKHS.eval H (Sum.elim xΩ xb k))).PosDef) :
    ∃ α : ℝ, 0 < α ∧ ∀ z : Fin MΩ → ℝ,
      α * ∑ i : Fin MΩ, z i ^ 2 ≤
        ∫ x in (Ω : Set D),
          ‖TauCeti.W1p.gradient (ι (optimalRecoveryLatentRepresenter H xΩ xb z)) x‖ ^ 2 := by
  let T : EuclideanSpace ℝ (Fin MΩ) →ₗ[ℝ] Lp D 2 (volume.restrict (Ω : Set D)) :=
    TauCeti.W1p.gradientL.toLinearMap.comp
      (ι.toLinearMap.comp
        ((optimalRecoveryLatentLinearMap H xΩ xb).comp
          (WithLp.linearEquiv 2 ℝ (Fin MΩ → ℝ)).toLinearMap))
  have hker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot, injective_iff_map_eq_zero]
    intro z hz
    have hgrad : TauCeti.W1p.gradient
        (ι (optimalRecoveryLatentRepresenter H xΩ xb (WithLp.ofLp z))) = 0 := by
      simpa [T, optimalRecoveryLatentLinearMap, TauCeti.W1p.gradientL_apply] using hz
    have hz0 :=
      eq_zero_of_gradient_latentRepresenter_eq_zero hconn hK_cont ι hι_val hxΩ hxb hG hgrad
    ext i
    exact congrFun hz0 i
  obtain ⟨c, hc_pos_nn, hc⟩ := T.exists_antilipschitzWith hker
  have hc_pos : 0 < (c : ℝ) := NNReal.coe_pos.mpr hc_pos_nn
  refine ⟨((c : ℝ)⁻¹) ^ 2, sq_pos_of_pos (inv_pos.mpr hc_pos), fun z ↦ ?_⟩
  let zE : EuclideanSpace ℝ (Fin MΩ) := WithLp.toLp 2 z
  have hanti := ZeroHomClass.bound_of_antilipschitz T hc zE
  have hnorm_zE : ‖zE‖ ^ 2 = ∑ i : Fin MΩ, z i ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    simp [zE, Real.norm_eq_abs, sq_abs]
  have hTz : ‖T zE‖ =
      ‖TauCeti.W1p.gradient (ι (optimalRecoveryLatentRepresenter H xΩ xb z))‖ := by
    simp [T, zE, optimalRecoveryLatentLinearMap, TauCeti.W1p.gradientL_apply]
  rw [hTz, mul_comm (c : ℝ)] at hanti
  have hdiv : (c : ℝ)⁻¹ * ‖zE‖ ≤
      ‖TauCeti.W1p.gradient (ι (optimalRecoveryLatentRepresenter H xΩ xb z))‖ := by
    rw [inv_mul_le_iff₀ hc_pos, mul_comm]
    exact hanti
  have hsq : ((c : ℝ)⁻¹) ^ 2 * ‖zE‖ ^ 2 ≤
      ‖TauCeti.W1p.gradient (ι (optimalRecoveryLatentRepresenter H xΩ xb z))‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hdiv 2
  rw [TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← hnorm_zE]
  exact hsq

/-- **Lemma 5.1 (`lem:quadratic-estimate`, lines 1644–1687)**:
if `∑ i, (z_n i)^2 → ∞` as `n → ∞`, then `∫_Ω ‖∇u_M^{z_n}(x)‖² dx → ∞`. -/
theorem tendsto_integral_norm_gradient_sq_of_tendsto_sum_sq
    {Ω : Opens D} (hconn : IsPreconnected (Ω : Set D))
    (hK_cont : ContinuousOn (fun q : D × D ↦ RKHS.kernel H q.1 q.2 1)
      (closure (Ω : Set D) ×ˢ closure (Ω : Set D)))
    (ι : H →L[ℝ] W1p volume Ω 2)
    (hι_val : ∀ v : H,
      TauCeti.W1p.value (ι v) =ᵐ[volume.restrict (Ω : Set D)] (v : D → ℝ))
    {MΩ M_b : ℕ} {xΩ : Fin MΩ → D} {xb : Fin (M_b + 1) → D}
    (hxΩ : ∀ i, xΩ i ∈ closure (Ω : Set D))
    (hxb : ∀ j, xb j ∈ closure (Ω : Set D))
    (hG : (obsGramMatrix (rieszDualityOp H)
      (fun k ↦ RKHS.eval H (Sum.elim xΩ xb k))).PosDef)
    {zSeq : ℕ → Fin MΩ → ℝ}
    (hz : Tendsto (fun n ↦ ∑ i : Fin MΩ, zSeq n i ^ 2) atTop atTop) :
    Tendsto (fun n ↦ ∫ x in (Ω : Set D),
      ‖TauCeti.W1p.gradient (ι (optimalRecoveryLatentRepresenter H xΩ xb (zSeq n))) x‖ ^ 2)
      atTop atTop := by
  obtain ⟨α, hα, hbound⟩ :=
    exists_pos_mul_sum_sq_le_integral_norm_gradient_sq hconn hK_cont ι hι_val hxΩ hxb hG
  exact tendsto_atTop_mono (fun n ↦ hbound (zSeq n)) (hz.const_mul_atTop hα)

/-- **Theorem E.1 (`eqn:var_JM`, lines 1703–1804)**:
for ALL `1 ≤ p < ∞` (using finite-dimensional norm equivalence between `z` and `∇u_M^z` on
`Fin MΩ → ℝ`), if `J : W^{1,p}(Ω) → ℝ` is strictly convex, lower semicontinuous, and satisfies
Condition `C.3`, then `discreteGammaFunctional` admits a unique global minimizer
`u_M^* = ι(u_M^{z^*})`. -/
theorem existsUnique_discreteGammaFunctional_minimizer
    {Ω : Opens D} (hconn : IsPreconnected (Ω : Set D))
    (hK_cont : ContinuousOn (fun q : D × D ↦ RKHS.kernel H q.1 q.2 1)
      (closure (Ω : Set D) ×ˢ closure (Ω : Set D)))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (ι : H →L[ℝ] W1p volume Ω p)
    (hι_val : ∀ v : H,
      TauCeti.W1p.value (ι v) =ᵐ[volume.restrict (Ω : Set D)] (v : D → ℝ))
    {MΩ M_b : ℕ} {xΩ : Fin MΩ → D} {xb : Fin (M_b + 1) → D}
    (hxΩ : ∀ i, xΩ i ∈ closure (Ω : Set D))
    (hxb : ∀ j, xb j ∈ closure (Ω : Set D))
    (hG : (obsGramMatrix (rieszDualityOp H)
      (fun k ↦ RKHS.eval H (Sum.elim xΩ xb k))).PosDef)
    {J : W1p volume Ω p → ℝ}
    (hJ_strict : StrictConvexOn ℝ univ J)
    (hJ_lsc : LowerSemicontinuous J)
    (hJ_c3 : SatisfiesC3 Ω p J) :
    ∃! u_M_star : W1p volume Ω p,
      IsMinOn (discreteGammaFunctional ι xΩ xb J) univ u_M_star ∧
        ∃ z_star : Fin MΩ → ℝ,
          u_M_star = ι (optimalRecoveryLatentRepresenter H xΩ xb z_star) := by
  let L_ι : (Fin MΩ → ℝ) →ₗ[ℝ] W1p volume Ω p :=
    ι.toLinearMap.comp (optimalRecoveryLatentLinearMap H xΩ xb)
  let L_grad : (Fin MΩ → ℝ) →ₗ[ℝ] Lp D p (volume.restrict (Ω : Set D)) :=
    TauCeti.W1p.gradientL.toLinearMap.comp L_ι
  have hker_grad : LinearMap.ker L_grad = ⊥ := by
    rw [LinearMap.ker_eq_bot, injective_iff_map_eq_zero]
    intro z hz
    have hgrad : TauCeti.W1p.gradient
        (ι (optimalRecoveryLatentRepresenter H xΩ xb z)) = 0 := by
      simpa [L_grad, L_ι, optimalRecoveryLatentLinearMap, TauCeti.W1p.gradientL_apply] using hz
    exact eq_zero_of_gradient_latentRepresenter_eq_zero hconn hK_cont ι hι_val hxΩ hxb hG hgrad
  have hinj_ι : Function.Injective L_ι := fun z₁ z₂ h ↦ by
    have hker : L_grad z₁ = L_grad z₂ := by simp [L_grad, h]
    exact (LinearMap.ker_eq_bot.mp hker_grad) hker
  obtain ⟨c, hc_pos_nn, hc⟩ := L_grad.exists_antilipschitzWith hker_grad
  have hc_pos : 0 < (c : ℝ) := NNReal.coe_pos.mpr hc_pos_nn
  let I_M : (Fin MΩ → ℝ) → ℝ := fun z ↦ J (L_ι z)
  have hIM_strict : StrictConvexOn ℝ univ I_M := by
    refine ⟨convex_univ, fun z₁ _ z₂ _ hne a b ha hb hab ↦ ?_⟩
    have hne' : L_ι z₁ ≠ L_ι z₂ := fun h ↦ hne (hinj_ι h)
    have hmap : L_ι (a • z₁ + b • z₂) = a • L_ι z₁ + b • L_ι z₂ := by
      rw [map_add, map_smul, map_smul]
    simpa [I_M, hmap] using hJ_strict.2 (mem_univ _) (mem_univ _) hne' ha hb hab
  have hIM_lsc : LowerSemicontinuousOn I_M univ :=
    (hJ_lsc.comp L_ι.continuous_of_finiteDimensional).lowerSemicontinuousOn univ
  obtain ⟨α₁, α₂, hα₁, hc3⟩ := hJ_c3
  have hp_ge : (1 : ℝ) ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hp_top Fact.out
    simpa using h1
  have hIM_coerc : TauCeti.IsNormCoerciveOn (fun z ↦ (I_M z : EReal)) univ := by
    refine TauCeti.isNormCoerciveOn_of_rpow_norm_le
      (α := α₁ * ((c : ℝ)⁻¹) ^ p.toReal) (β := -α₂) (p := p.toReal)
      (by positivity) hp_ge fun z _ ↦ ?_
    have hanti := ZeroHomClass.bound_of_antilipschitz L_grad hc z
    have hTz : L_grad z = TauCeti.W1p.gradient (L_ι z) := by
      simp [L_grad, TauCeti.W1p.gradientL_apply]
    rw [hTz, mul_comm (c : ℝ)] at hanti
    have hgrad_ge : (c : ℝ)⁻¹ * ‖z‖ ≤ ‖TauCeti.W1p.gradient (L_ι z)‖ := by
      rw [inv_mul_le_iff₀ hc_pos, mul_comm]
      exact hanti
    have hrpow : ((c : ℝ)⁻¹) ^ p.toReal * ‖z‖ ^ p.toReal ≤
        ‖TauCeti.W1p.gradient (L_ι z)‖ ^ p.toReal := by
      rw [← Real.mul_rpow (inv_nonneg.mpr hc_pos.le) (norm_nonneg z)]
      exact Real.rpow_le_rpow (by positivity) hgrad_ge (zero_le_one.trans hp_ge)
    refine EReal.coe_le_coe_iff.mpr ?_
    have hmul : α₁ * (((c : ℝ)⁻¹) ^ p.toReal * ‖z‖ ^ p.toReal) ≤
        α₁ * ‖TauCeti.W1p.gradient (L_ι z)‖ ^ p.toReal :=
      mul_le_mul_of_nonneg_left hrpow hα₁.le
    linarith [hc3 (L_ι z)]
  have hrefl_fin : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (Fin MΩ → ℝ)) :=
    surjective_inclusionInDoubleDual_of_finiteDimensional
  obtain ⟨z_star, ⟨_, hz_min⟩, hz_uniq⟩ :=
    TauCeti.existsUnique_isMinOn_of_strictConvexOn hrefl_fin
      ⟨0, mem_univ 0⟩ isClosed_univ hIM_strict hIM_lsc (Or.inr hIM_coerc)
  have hfeas (z : Fin MΩ → ℝ) :
      discreteGammaFunctional ι xΩ xb J (L_ι z) = (I_M z : EReal) :=
    discreteGammaFunctional_of_mem ι J
      (optimalRecoveryLatentRepresenter_mem_rkhsNodalSubspace H xΩ xb z)
      (optimalRecoveryLatentRepresenter_apply_inr H hG z)
  have hu_min : IsMinOn (discreteGammaFunctional ι xΩ xb J) univ (L_ι z_star) := by
    intro u _
    by_cases hmem : ∃ v ∈ rkhsNodalSubspace H (Sum.elim xΩ xb), (∀ j, v (xb j) = 0) ∧ ι v = u
    · obtain ⟨v, hv, hb, rfl⟩ := hmem
      have hv_eq := eq_optimalRecoveryLatentRepresenter_of_mem_nodalSubspace H hG hv hb
      have hιv : ι v = L_ι (fun i ↦ v (xΩ i)) := by
        simp [L_ι, optimalRecoveryLatentLinearMap, ← hv_eq]
      change discreteGammaFunctional ι xΩ xb J (L_ι z_star) ≤
        discreteGammaFunctional ι xΩ xb J (ι v)
      rw [hιv, hfeas, hfeas]
      exact EReal.coe_le_coe_iff.mpr (hz_min (mem_univ _))
    · change discreteGammaFunctional ι xΩ xb J (L_ι z_star) ≤
        discreteGammaFunctional ι xΩ xb J u
      rw [discreteGammaFunctional_of_not_mem ι J hmem]
      exact le_top
  refine ⟨L_ι z_star, ⟨hu_min, ⟨z_star, rfl⟩⟩, ?_⟩
  rintro u ⟨humin, z', rfl⟩
  have hz'_min : IsMinOn I_M univ z' := by
    intro z _
    have h1 := humin (mem_univ (L_ι z))
    change discreteGammaFunctional ι xΩ xb J (L_ι z') ≤
      discreteGammaFunctional ι xΩ xb J (L_ι z) at h1
    rw [hfeas, hfeas, EReal.coe_le_coe_iff] at h1
    exact h1
  have hz'_eq : z' = z_star := hz_uniq z' ⟨mem_univ z', hz'_min⟩
  simp [L_ι, optimalRecoveryLatentLinearMap, hz'_eq]

end Lemma5_1_and_Theorem5_1

end Papers.arxiv_2609_30049
