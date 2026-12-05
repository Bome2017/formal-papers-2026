module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Shen, Mengxin Yu, "Conditional
   Predictive Inference for General Structured Data with Group Symmetries", arXiv:2605.17934
   (v1), https://arxiv.org/abs/2605.17934. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2605_17934.PinballOptimality
public import Papers.arxiv_2605_17934.Preliminaries

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Linear Function Class for C-SymmPI

This module formalizes Section 3.3.1 (Low-Dimensional Linear Function Class, Assumption 3.2,
coset-reduced loss decomposition, and Theorem 3.3) and Section G.4 from `arXiv:2605.17934v1` under
standard Lean axioms. In particular, the almost-sure interpolation count bound $|A| \le d$ is
derived from conditional absolute continuity of the coset score vector $\Psi$ given the coset
feature matrix $\Phi$ via `ProbabilityTheory.condDistrib`, accompanied by compiling counterexamples
for the ball-constraint and marginal-density errata and a joint non-vacuity witness.

## Main declarations

* `Papers.arxiv_2605_17934.linearFunc`, `Papers.arxiv_2605_17934.linearFuncClass`,
  `Papers.arxiv_2605_17934.IsBoundedFeatureMap`, and
  `Papers.arxiv_2605_17934.abs_linearFunc_le`: the $d$-dimensional linear function class
  $\mathcal{F}_L = \{o \mapsto \langle \theta, \varphi(o)\rangle\}$, feature/parameter norm
  bounds, and the Cauchy–Schwarz uniform bound.
* `Papers.arxiv_2605_17934.linearFeatureScoreMap`, `Papers.arxiv_2605_17934.linearCosetLoss`,
  and `Papers.arxiv_2605_17934.linearLoss_orbit_eq_quotient_sum`: the joint feature-score map
  $F(z) = (\varphi(\mathrm{obs}(z)), \psi(V(z)))$ and the orbit-stabilizer coset reduction of the
  group-averaged pinball loss.
* `Papers.arxiv_2605_17934.linearCSymmpiSet`,
  `Papers.arxiv_2605_17934.volume_range_linearMap_eq_zero_of_lt`, and
  `Papers.arxiv_2605_17934.measure_mem_range_linearMap_eq_zero_of_absolutelyContinuous`: the
  linear C-SymmPI prediction set and Lebesgue nullity of low-rank linear images.
* `Papers.arxiv_2605_17934.linearCosetFeatures`, `Papers.arxiv_2605_17934.linearCosetScores`,
  `Papers.arxiv_2605_17934.subspaceOfSubset`,
  `Papers.arxiv_2605_17934.volume_subspaceOfSubset_eq_zero`, and
  `Papers.arxiv_2605_17934.ae_card_linearInterpSet_le`: derivation of the almost-sure
  interpolation bound $|A| \le d$ from conditional Lebesgue absolute continuity of $\Psi$ given
  $\Phi$.
* `Papers.arxiv_2605_17934.linearCSymmpi_near_conditional_coverage` and
  `Papers.arxiv_2605_17934.linearCSymmpi_near_conditional_coverage_of_indep`: Theorem 3.3 and
  its independence specialization.
* `Papers.arxiv_2605_17934.exists_linearCSymmpi_ballConstrained_counterexample`,
  `Papers.arxiv_2605_17934.exists_linearCSymmpi_marginalDensity_counterexample`, and
  `Papers.arxiv_2605_17934.exists_linearCSymmpi_nonvacuous_witness`: counterexamples to the
  ball-constrained optimization and marginal-density statements in Theorem 3.3, together with a
  joint non-vacuity witness on an i.i.d. uniform product model.

## Source correspondence

* Section 3.3.1 & Section G.4: `linearFunc`, `linearFuncClass`, `IsBoundedFeatureMap`,
  `abs_linearFunc_le`, `linearFeatureScoreMap`, `linearCosetLoss`,
  `linearLoss_orbit_eq_quotient_sum`, `linearCSymmpiSet`, `volume_range_linearMap_eq_zero_of_lt`,
  `measure_mem_range_linearMap_eq_zero_of_absolutelyContinuous`, `subspaceOfSubset`,
  `volume_subspaceOfSubset_eq_zero`, `ae_card_linearInterpSet_le`,
  `linearCSymmpi_near_conditional_coverage`.

## Formalization Notes

* Equation (3.4) & Theorem 3.3: the displayed
  optimization problem restricts $\hat{\theta}_z$ to $\|\theta\|_2 \le b_\theta$, whereas Section
  G.4 uses unconstrained first-order stationarity
  (`exists_linearCSymmpi_ballConstrained_counterexample`).
* Theorem 3.3 & Section G.4: the theorem assumes only a joint
  density for $\Psi$ marginally, whereas the proof conditions on $\Phi$ so that $\Psi$ remains
  diffuse relative to $\mathrm{range}(\Phi_A)$
  (`exists_linearCSymmpi_marginalDensity_counterexample`).
-/

public section

namespace Papers.arxiv_2605_17934

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped BigOperators RealInnerProductSpace ENNReal

/-! ### Section 1: Linear Function Class and Assumption 3.2 -/

/-- A linear function $f(o) = \langle \theta, \varphi(o)\rangle$ induced by a feature map
$\varphi : \mathcal{O} \to \mathbb{R}^d$ and parameter vector $\theta \in \mathbb{R}^d$. -/
noncomputable def linearFunc {O : Type*} {d : ℕ} (φ : O → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (o : O) : ℝ :=
  ⟪θ, φ o⟫_ℝ

theorem linearFunc_def {O : Type*} {d : ℕ} (φ : O → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    linearFunc φ θ = fun o ↦ ⟪θ, φ o⟫_ℝ := by unfold linearFunc; rfl

@[simp, grind =]
theorem linearFunc_apply {O : Type*} {d : ℕ} (φ : O → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (o : O) :
    linearFunc φ θ o = ⟪θ, φ o⟫_ℝ := by unfold linearFunc; rfl

theorem linearFunc_add_smul {O : Type*} {d : ℕ} (φ : O → EuclideanSpace ℝ (Fin d))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (o : O) :
    linearFunc φ (θ₁ + ε • θ₂) o = linearFunc φ θ₁ o + ε * linearFunc φ θ₂ o := by
  simp only [linearFunc_apply, inner_add_left, real_inner_smul_left]

/-- The $d$-dimensional linear function class
$\mathcal{F}_L = \{f : \mathcal{O} \to \mathbb{R} \mid \exists \theta \in \mathbb{R}^d,
f(\cdot) = \langle \theta, \varphi(\cdot)\rangle\}$. -/
noncomputable def linearFuncClass {O : Type*} {d : ℕ} (φ : O → EuclideanSpace ℝ (Fin d)) :
    Set (O → ℝ) :=
  Set.range (linearFunc φ)

theorem linearFuncClass_def {O : Type*} {d : ℕ} (φ : O → EuclideanSpace ℝ (Fin d)) :
    linearFuncClass φ = Set.range (linearFunc φ) := by unfold linearFuncClass; rfl

@[simp, grind =]
theorem mem_linearFuncClass_iff {O : Type*} {d : ℕ} {φ : O → EuclideanSpace ℝ (Fin d)}
    {f : O → ℝ} :
    f ∈ linearFuncClass φ ↔ ∃ θ : EuclideanSpace ℝ (Fin d), linearFunc φ θ = f := by
  unfold linearFuncClass; rfl

/-- Bounded feature map and parameter norm conditions (Assumption 3.2): $b_\varphi > 0$,
$b_\theta > 0$, and $\|\varphi(o)\|_2 \le b_\varphi$ for all $o \in \mathcal{O}$. -/
def IsBoundedFeatureMap {O : Type*} {d : ℕ} (φ : O → EuclideanSpace ℝ (Fin d))
    (b_φ b_θ : ℝ) : Prop :=
  0 < b_φ ∧ 0 < b_θ ∧ ∀ o : O, ‖φ o‖ ≤ b_φ

theorem isBoundedFeatureMap_def {O : Type*} {d : ℕ} (φ : O → EuclideanSpace ℝ (Fin d))
    (b_φ b_θ : ℝ) :
    IsBoundedFeatureMap φ b_φ b_θ ↔ 0 < b_φ ∧ 0 < b_θ ∧ ∀ o : O, ‖φ o‖ ≤ b_φ := by
  unfold IsBoundedFeatureMap; rfl

/-- Cauchy–Schwarz uniform bound on linear functions: if $\|\varphi(o)\|_2 \le b_\varphi$ and
$\|\theta\|_2 \le b_\theta$, then $|\langle \theta, \varphi(o)\rangle| \le b_\theta b_\varphi$. -/
theorem abs_linearFunc_le {O : Type*} {d : ℕ} {φ : O → EuclideanSpace ℝ (Fin d)} {b_φ b_θ : ℝ}
    (hφ : IsBoundedFeatureMap φ b_φ b_θ) {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ ≤ b_θ)
    (o : O) : |linearFunc φ θ o| ≤ b_θ * b_φ := by
  have hφ' := (isBoundedFeatureMap_def φ b_φ b_θ).mp hφ
  rw [linearFunc_apply]
  calc |⟪θ, φ o⟫_ℝ| ≤ ‖θ‖ * ‖φ o‖ := abs_real_inner_le_norm θ (φ o)
    _ ≤ b_θ * b_φ := mul_le_mul hθ (hφ'.2.2 o) (norm_nonneg _) hφ'.2.1.le

/-! ### Section 2: Coset Reduction via Orbit–Stabilizer -/

/-- The joint feature-score mapping
$F(z) = (\varphi(\mathrm{obs}(z)), \psi(V(z))) \in \mathbb{R}^d \times \mathbb{R}$ whose
stabilizer subgroup $\mathcal{H} \le \mathcal{G}$ determines redundant orbit terms in the linear
pinball loss. -/
def linearFeatureScoreMap {Z O Ztilde : Type*} {d : ℕ} (obs : Z → O)
    (φ : O → EuclideanSpace ℝ (Fin d)) (V : Z → Ztilde) (ψ : Ztilde → ℝ) (z : Z) :
    EuclideanSpace ℝ (Fin d) × ℝ :=
  (φ (obs z), ψ (V z))

theorem linearFeatureScoreMap_def {Z O Ztilde : Type*} {d : ℕ} (obs : Z → O)
    (φ : O → EuclideanSpace ℝ (Fin d)) (V : Z → Ztilde) (ψ : Ztilde → ℝ) :
    linearFeatureScoreMap obs φ V ψ = fun z ↦ (φ (obs z), ψ (V z)) := by
  unfold linearFeatureScoreMap; rfl

@[simp, grind =]
theorem linearFeatureScoreMap_apply {Z O Ztilde : Type*} {d : ℕ} (obs : Z → O)
    (φ : O → EuclideanSpace ℝ (Fin d)) (V : Z → Ztilde) (ψ : Ztilde → ℝ) (z : Z) :
    linearFeatureScoreMap obs φ V ψ z = (φ (obs z), ψ (V z)) := by
  unfold linearFeatureScoreMap; rfl

/-- The pinball loss $\ell_\alpha(\langle \theta, \varphi(\mathrm{obs}(g^{-1} \cdot z))\rangle,
\psi(V(g^{-1} \cdot z)))$ induced by a left coset
$q \in \mathcal{G} \mathbin{\!/\!} \mathrm{Stab}(F)$ of `linearFeatureScoreMap`. -/
noncomputable def linearCosetLoss {G Z O Ztilde : Type*} [Group G] [MulAction G Z] {d : ℕ}
    (obs : Z → O) (φ : O → EuclideanSpace ℝ (Fin d)) (V : Z → Ztilde) (ψ : Ztilde → ℝ)
    (α : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (z : Z)
    (q : G ⧸ funcStabilizer G (linearFeatureScoreMap obs φ V ψ)) : ℝ :=
  let Fq := (quotientToFuncOrbit G (linearFeatureScoreMap obs φ V ψ) q :
    Z → EuclideanSpace ℝ (Fin d) × ℝ) z
  pinballLoss α ⟪θ, Fq.1⟫_ℝ Fq.2

@[simp, grind =]
theorem linearCosetLoss_mk {G Z O Ztilde : Type*} [Group G] [MulAction G Z] {d : ℕ}
    (obs : Z → O) (φ : O → EuclideanSpace ℝ (Fin d)) (V : Z → Ztilde) (ψ : Ztilde → ℝ)
    (α : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (z : Z) (g : G) :
    linearCosetLoss obs φ V ψ α θ z (QuotientGroup.mk g) =
      pinballLoss α ⟪θ, φ (obs (g⁻¹ • z))⟫_ℝ (ψ (V (g⁻¹ • z))) := by
  unfold linearCosetLoss
  simp only [quotientToFuncOrbit_mk, funcAction_apply, linearFeatureScoreMap_apply]

/-- Every left coset fiber `{g : G | QuotientGroup.mk g = q}` of a subgroup `H : Subgroup G` in a
finite group `G` has cardinality `Fintype.card H`. -/
private theorem card_quotientGroup_mk_fiber {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] [DecidableEq (G ⧸ H)] (q : G ⧸ H) :
    (Finset.univ.filter fun g : G ↦ (QuotientGroup.mk g : G ⧸ H) = q).card =
      Fintype.card H := by
  induction q using Quotient.inductionOn' with | h g₀ =>
  rw [← Finset.card_univ (α := H)]
  symm
  refine Finset.card_bij (fun (h : H) _ ↦ g₀ * h.1) (fun h _ ↦ ?_) (fun h₁ _ h₂ _ heq ↦ ?_)
    (fun g hg ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact QuotientGroup.eq.mpr (by simp [h.2])
  · exact Subtype.ext (mul_left_cancel heq)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    have hmem : g₀⁻¹ * g ∈ H := QuotientGroup.eq.mp hg.symm
    exact ⟨⟨g₀⁻¹ * g, hmem⟩, Finset.mem_univ _, by simp⟩

/-- Coset decomposition of the linear pinball loss objective: grouping elements of a finite group
$\mathcal{G}$ into left cosets of the stabilizer subgroup
$\mathcal{H} = \mathrm{Stab}(F)$ reduces the average over $\mathcal{G}$ to the coset average
weighted by $|\mathcal{H}| / |\mathcal{G}|$. -/
theorem linearLoss_orbit_eq_quotient_sum {G Z O Ztilde : Type*} [Group G] [Fintype G]
    [MulAction G Z] {d : ℕ} (obs : Z → O) (φ : O → EuclideanSpace ℝ (Fin d)) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) [instH : Fintype (funcStabilizer G (linearFeatureScoreMap obs φ V ψ))]
    [Fintype (G ⧸ funcStabilizer G (linearFeatureScoreMap obs φ V ψ))]
    (α : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (z : Z) :
    (1 / (Fintype.card G : ℝ)) *
        ∑ g : G, pinballLoss α ⟪θ, φ (obs (g • z))⟫_ℝ (ψ (V (g • z))) =
      ((Fintype.card (funcStabilizer G (linearFeatureScoreMap obs φ V ψ)) : ℝ) /
        (Fintype.card G : ℝ)) *
        ∑ q : G ⧸ funcStabilizer G (linearFeatureScoreMap obs φ V ψ),
          linearCosetLoss obs φ V ψ α θ z q := by
  classical
  have hinv :
      (∑ g : G, pinballLoss α ⟪θ, φ (obs (g • z))⟫_ℝ (ψ (V (g • z)))) =
        ∑ g : G, linearCosetLoss obs φ V ψ α θ z (QuotientGroup.mk g) := by
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ ?_
    simp [linearCosetLoss_mk]
  have hfiber :
      (∑ g : G, linearCosetLoss obs φ V ψ α θ z (QuotientGroup.mk g)) =
        (Fintype.card (funcStabilizer G (linearFeatureScoreMap obs φ V ψ)) : ℝ) *
          ∑ q : G ⧸ funcStabilizer G (linearFeatureScoreMap obs φ V ψ),
            linearCosetLoss obs φ V ψ α θ z q := by
    let H := funcStabilizer G (linearFeatureScoreMap obs φ V ψ)
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun g : G ↦ (QuotientGroup.mk g : G ⧸ H)) (fun _ _ ↦ Finset.mem_univ _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hcongr :
        (∑ x ∈ Finset.univ.filter (fun g : G ↦ (QuotientGroup.mk g : G ⧸ H) = q),
          linearCosetLoss obs φ V ψ α θ z (QuotientGroup.mk x)) =
        ∑ _x ∈ Finset.univ.filter (fun g : G ↦ (QuotientGroup.mk g : G ⧸ H) = q),
          linearCosetLoss obs φ V ψ α θ z q := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, card_quotientGroup_mk_fiber H q, nsmul_eq_mul]
  rw [hinv, hfiber]
  ring

/-! ### Section 3: Linear Prediction Set and Lebesgue Zero-Measure Lemma -/

/-- The linear C-SymmPI prediction set
$T^{\mathrm{C\text{-}SymmPI}}_L(z_{\mathrm{obs}}) =
\{z \in \mathcal{Z} : \psi(V(z)) \le \langle \hat{\theta}_z, \varphi(z_{\mathrm{obs}})\rangle \land
\mathrm{obs}(z) = z_{\mathrm{obs}}\}$. -/
def linearCSymmpiSet {Z O Ztilde : Type*} {d : ℕ} (obs : Z → O)
    (φ : O → EuclideanSpace ℝ (Fin d)) (V : Z → Ztilde) (ψ : Ztilde → ℝ)
    (θ_hat : Z → EuclideanSpace ℝ (Fin d)) (z_obs : O) : Set Z :=
  {z : Z | ψ (V z) ≤ ⟪θ_hat z, φ z_obs⟫_ℝ ∧ obs z = z_obs}

theorem linearCSymmpiSet_def {Z O Ztilde : Type*} {d : ℕ} (obs : Z → O)
    (φ : O → EuclideanSpace ℝ (Fin d)) (V : Z → Ztilde) (ψ : Ztilde → ℝ)
    (θ_hat : Z → EuclideanSpace ℝ (Fin d)) (z_obs : O) :
    linearCSymmpiSet obs φ V ψ θ_hat z_obs =
      {z : Z | ψ (V z) ≤ ⟪θ_hat z, φ z_obs⟫_ℝ ∧ obs z = z_obs} := by
  unfold linearCSymmpiSet; rfl

@[simp, grind =]
theorem mem_linearCSymmpiSet_iff {Z O Ztilde : Type*} {d : ℕ} {obs : Z → O}
    {φ : O → EuclideanSpace ℝ (Fin d)} {V : Z → Ztilde} {ψ : Ztilde → ℝ}
    {θ_hat : Z → EuclideanSpace ℝ (Fin d)} {z_obs : O} {z : Z} :
    z ∈ linearCSymmpiSet obs φ V ψ θ_hat z_obs ↔
      ψ (V z) ≤ ⟪θ_hat z, φ z_obs⟫_ℝ ∧ obs z = z_obs := by
  unfold linearCSymmpiSet; rfl

theorem mem_covSet_linearCSymmpiSet_iff {Z O Ztilde : Type*} {d : ℕ} {obs : Z → O}
    {φ : O → EuclideanSpace ℝ (Fin d)} {V : Z → Ztilde} {ψ : Ztilde → ℝ}
    {θ_hat : Z → EuclideanSpace ℝ (Fin d)} {z : Z} :
    z ∈ covSet obs (linearCSymmpiSet obs φ V ψ θ_hat) ↔
      ψ (V z) ≤ ⟪θ_hat z, φ (obs z)⟫_ℝ := by
  rw [mem_covSet_iff, mem_linearCSymmpiSet_iff]; simp

/-- Pointwise identity relating the coverage residual of `linearCSymmpiSet` to the subgradient
step indicator $\alpha - \mathbf{1}\{\langle \hat{\theta}_z, \varphi(\mathrm{obs}(z))\rangle <
\psi(V(z))\}$. -/
theorem covIndicator_linearCSymmpiSet_sub_eq {Z O Ztilde : Type*} {d : ℕ} (obs : Z → O)
    (φ : O → EuclideanSpace ℝ (Fin d)) (V : Z → Ztilde) (ψ : Ztilde → ℝ)
    (θ_hat : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (z : Z) :
    covIndicator obs (linearCSymmpiSet obs φ V ψ θ_hat) z - (1 - α) =
      α - if ⟪θ_hat z, φ (obs z)⟫_ℝ < ψ (V z) then 1 else 0 := by
  by_cases h : ψ (V z) ≤ ⟪θ_hat z, φ (obs z)⟫_ℝ
  · have hmem : z ∈ linearCSymmpiSet obs φ V ψ θ_hat (obs z) := ⟨h, rfl⟩
    rw [covIndicator_of_mem hmem, ite_eq_right_iff.mpr fun hlt ↦ (not_lt_of_ge h hlt).elim]
    ring
  · have hnot : z ∉ linearCSymmpiSet obs φ V ψ θ_hat (obs z) := fun hm ↦ h hm.1
    rw [covIndicator_of_notMem hnot, ite_eq_left_iff.mpr fun hle ↦ (h (not_lt.mp hle)).elim]
    ring

/-- For any linear map $\Phi_A : \mathbb{R}^d \to \mathbb{R}^m$ with $d < m$, the range
$\mathrm{range}(\Phi_A)$ is a proper subspace of $\mathbb{R}^m$ and therefore has Lebesgue measure
zero. -/
theorem volume_range_linearMap_eq_zero_of_lt {d m : ℕ} (hdm : d < m)
    (Φ_A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (Fin m → ℝ)) :
    MeasureTheory.volume (LinearMap.range Φ_A : Set (Fin m → ℝ)) = 0 := by
  refine MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume (LinearMap.range Φ_A) ?_
  intro htop
  have hle : Module.finrank ℝ (LinearMap.range Φ_A) ≤
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) :=
    LinearMap.finrank_range_le Φ_A
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin,
    finrank_euclideanSpace, Fintype.card_fin] at hle
  exact not_lt_of_ge hle hdm

/-- If $d < m$ and the law of a random vector $\Psi_A : \mathcal{Z} \to \mathbb{R}^m$ under $P$ is
absolutely continuous with respect to Lebesgue measure, then
$P(\Psi_A(Z) \in \mathrm{range}(\Phi_A)) = 0$. -/
theorem measure_mem_range_linearMap_eq_zero_of_absolutelyContinuous {Z : Type*}
    [MeasurableSpace Z] {P : Measure Z} {d m : ℕ} (hdm : d < m)
    (Φ_A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (Fin m → ℝ))
    {Ψ_A : Z → (Fin m → ℝ)} (hΨ_meas : AEMeasurable Ψ_A P)
    (hac : Measure.map Ψ_A P ≪ MeasureTheory.volume) :
    P {z : Z | Ψ_A z ∈ LinearMap.range Φ_A} = 0 := by
  have hmset : MeasurableSet (LinearMap.range Φ_A : Set (Fin m → ℝ)) :=
    (Submodule.isClosed_of_finiteDimensional (LinearMap.range Φ_A)).measurableSet
  have hmap : (Measure.map Ψ_A P) (LinearMap.range Φ_A : Set (Fin m → ℝ)) =
      P {z : Z | Ψ_A z ∈ LinearMap.range Φ_A} :=
    Measure.map_apply_of_aemeasurable hΨ_meas hmset
  rw [← hmap]
  exact hac (volume_range_linearMap_eq_zero_of_lt hdm Φ_A)

/-! ### Section 4: Conditional-Density Derivation of $|A| \le d$ Almost Surely -/

/-- Coset feature matrix $\Phi(z) = (\varphi(\mathrm{obs}(g_i \cdot z)))_{i \in \mathrm{Fin}\,m}$
along coset representatives `g_rep : Fin m → G`. -/
def linearCosetFeatures {G Z O : Type*} [Group G] [MulAction G Z] {d m : ℕ}
    (obs : Z → O) (φ : O → EuclideanSpace ℝ (Fin d)) (g_rep : Fin m → G)
    (z : Z) (i : Fin m) : EuclideanSpace ℝ (Fin d) :=
  φ (obs (g_rep i • z))

theorem linearCosetFeatures_def {G Z O : Type*} [Group G] [MulAction G Z] {d m : ℕ}
    (obs : Z → O) (φ : O → EuclideanSpace ℝ (Fin d)) (g_rep : Fin m → G) (z : Z) :
    linearCosetFeatures obs φ g_rep z = fun i ↦ φ (obs (g_rep i • z)) := by
  unfold linearCosetFeatures; rfl

@[simp, grind =]
theorem linearCosetFeatures_apply {G Z O : Type*} [Group G] [MulAction G Z] {d m : ℕ}
    (obs : Z → O) (φ : O → EuclideanSpace ℝ (Fin d)) (g_rep : Fin m → G)
    (z : Z) (i : Fin m) :
    linearCosetFeatures obs φ g_rep z i = φ (obs (g_rep i • z)) := by
  unfold linearCosetFeatures; rfl

/-- Coset score vector $\Psi(z) = (\psi(V(g_i \cdot z)))_{i \in \mathrm{Fin}\,m}$
along coset representatives `g_rep : Fin m → G`. -/
def linearCosetScores {G Z Ztilde : Type*} [Group G] [MulAction G Z] {m : ℕ}
    (V : Z → Ztilde) (ψ : Ztilde → ℝ) (g_rep : Fin m → G) (z : Z) (i : Fin m) : ℝ :=
  ψ (V (g_rep i • z))

theorem linearCosetScores_def {G Z Ztilde : Type*} [Group G] [MulAction G Z] {m : ℕ}
    (V : Z → Ztilde) (ψ : Ztilde → ℝ) (g_rep : Fin m → G) (z : Z) :
    linearCosetScores V ψ g_rep z = fun i ↦ ψ (V (g_rep i • z)) := by
  unfold linearCosetScores; rfl

@[simp, grind =]
theorem linearCosetScores_apply {G Z Ztilde : Type*} [Group G] [MulAction G Z] {m : ℕ}
    (V : Z → Ztilde) (ψ : Ztilde → ℝ) (g_rep : Fin m → G) (z : Z) (i : Fin m) :
    linearCosetScores V ψ g_rep z i = ψ (V (g_rep i • z)) := by
  unfold linearCosetScores; rfl

/-- Linear subspace of $\mathbb{R}^m$ consisting of score vectors $y$ that match
$\langle \theta, M_i\rangle$ on all coordinates $i \in S$ for some $\theta \in \mathbb{R}^d$. -/
def subspaceOfSubset {d m : ℕ} (M : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin m)) : Submodule ℝ (Fin m → ℝ) where
  carrier := {y : Fin m → ℝ | ∃ θ : EuclideanSpace ℝ (Fin d), ∀ i ∈ S, y i = ⟪θ, M i⟫_ℝ}
  add_mem' := by
    rintro y₁ y₂ ⟨θ₁, h₁⟩ ⟨θ₂, h₂⟩
    exact ⟨θ₁ + θ₂, fun i hi ↦ by simp [h₁ i hi, h₂ i hi, inner_add_left]⟩
  zero_mem' := ⟨0, fun i _ ↦ by simp⟩
  smul_mem' := by
    rintro c y ⟨θ, h⟩
    exact ⟨c • θ, fun i hi ↦ by simp [h i hi, real_inner_smul_left]⟩

@[simp, grind =]
theorem mem_subspaceOfSubset_iff {d m : ℕ} (M : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin m)) {y : Fin m → ℝ} :
    y ∈ subspaceOfSubset M S ↔
      ∃ θ : EuclideanSpace ℝ (Fin d), ∀ i ∈ S, y i = ⟪θ, M i⟫_ℝ := by
  unfold subspaceOfSubset; rfl

/-- Whenever $d < |S|$, `subspaceOfSubset M S` is a proper linear subspace of $\mathbb{R}^m$ and
therefore has $m$-dimensional Lebesgue measure zero. -/
theorem volume_subspaceOfSubset_eq_zero {d m : ℕ} (M : Fin m → EuclideanSpace ℝ (Fin d))
    {S : Finset (Fin m)} (hSd : d < S.card) :
    MeasureTheory.volume (subspaceOfSubset M S : Set (Fin m → ℝ)) = 0 := by
  classical
  let r : (Fin m → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun y i ↦ y i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hr_surj : Function.Surjective r := fun u ↦
    ⟨fun i ↦ if hi : i ∈ S then u ⟨i, hi⟩ else 0,
      funext fun i ↦ by simp [r, i.2]⟩
  let Φ_S : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun θ i ↦ ⟪θ, M i.1⟫_ℝ
      map_add' := fun θ₁ θ₂ ↦ funext fun i ↦ inner_add_left _ _ _
      map_smul' := fun c θ ↦ funext fun i ↦ real_inner_smul_left _ _ _ }
  have hsub_eq : subspaceOfSubset M S = (LinearMap.range Φ_S).comap r := by
    ext y
    simp only [Submodule.mem_comap, LinearMap.mem_range, mem_subspaceOfSubset_iff]
    constructor
    · rintro ⟨θ, hθ⟩
      exact ⟨θ, funext fun i ↦ (hθ i.1 i.2).symm⟩
    · rintro ⟨θ, hθ⟩
      exact ⟨θ, fun i hi ↦ (congr_fun hθ ⟨i, hi⟩).symm⟩
  refine MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume (subspaceOfSubset M S) ?_
  intro htop
  have hrange_top : LinearMap.range Φ_S = ⊤ := by
    have hr_top : LinearMap.range r = ⊤ := LinearMap.range_eq_top.mpr hr_surj
    calc LinearMap.range Φ_S = LinearMap.range r ⊓ LinearMap.range Φ_S := by
          rw [hr_top, top_inf_eq]
      _ = ((LinearMap.range Φ_S).comap r).map r := (Submodule.map_comap_eq r _).symm
      _ = (subspaceOfSubset M S).map r := by rw [← hsub_eq]
      _ = Submodule.map r ⊤ := by rw [htop]
      _ = LinearMap.range r := Submodule.map_top r
      _ = ⊤ := hr_top
  have hle : Module.finrank ℝ (LinearMap.range Φ_S) ≤
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) :=
    LinearMap.finrank_range_le Φ_S
  rw [hrange_top, finrank_top, Module.finrank_pi, Fintype.card_coe,
    finrank_euclideanSpace, Fintype.card_fin] at hle
  exact not_lt_of_ge hle hSd

/-- Measurability of the joint interpolation event
$\{(M, y) : y \in \mathrm{subspaceOfSubset}\ M\ S\}$ via an $F_\sigma$ exhaustion by compact
balls. -/
private theorem measurableSet_jointSubspaceOfSubset {d m : ℕ} (S : Finset (Fin m)) :
    MeasurableSet {p : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → ℝ) |
      p.2 ∈ (subspaceOfSubset p.1 S : Set (Fin m → ℝ))} := by
  classical
  let f : (Fin m → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) × (Fin m → ℝ) →
      (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → ℝ) :=
    fun q ↦ (q.1, fun i ↦ if i ∈ S then ⟪q.2.1, q.1 i⟫_ℝ else q.2.2 i)
  have hf_cont : Continuous f := by
    refine continuous_fst.prodMk (continuous_pi fun i ↦ ?_)
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      exact Continuous.inner (continuous_fst.comp continuous_snd)
        ((continuous_apply i).comp continuous_fst)
    · simp only [hi, ↓reduceIte]
      exact (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  let K : ℕ →
      Set ((Fin m → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) × (Fin m → ℝ)) :=
    fun n ↦ Metric.closedBall 0 (n : ℝ) ×ˢ Metric.closedBall 0 (n : ℝ) ×ˢ
      Metric.closedBall 0 (n : ℝ)
  have heq : {p : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → ℝ) |
      p.2 ∈ (subspaceOfSubset p.1 S : Set (Fin m → ℝ))} = ⋃ n : ℕ, f '' K n := by
    ext ⟨M, y⟩
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_subspaceOfSubset_iff, Set.mem_iUnion,
      Set.mem_image]
    constructor
    · rintro ⟨θ, hθ⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (max (max ‖M‖ ‖θ‖) ‖y‖)
      have hM : M ∈ Metric.closedBall (0 : Fin m → EuclideanSpace ℝ (Fin d)) (n : ℝ) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
      have hθn : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
      have hy : y ∈ Metric.closedBall (0 : Fin m → ℝ) (n : ℝ) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact le_trans (le_max_right _ _) hn
      refine ⟨n, (M, θ, y), ⟨hM, hθn, hy⟩, Prod.ext rfl (funext fun i ↦ ?_)⟩
      by_cases hi : i ∈ S <;> simp [f, hi, hθ]
    · rintro ⟨n, ⟨M', θ, y₀⟩, _, hfeq⟩
      obtain ⟨rfl, hy_eq⟩ := Prod.mk.inj hfeq
      refine ⟨θ, fun i hi ↦ ?_⟩
      have hval := congr_fun hy_eq i
      simpa [f, hi] using hval.symm
  rw [heq]
  refine MeasurableSet.iUnion fun n ↦ ?_
  have hKc : IsCompact (K n) :=
    (isCompact_closedBall 0 (n : ℝ)).prod
      ((isCompact_closedBall 0 (n : ℝ)).prod (isCompact_closedBall 0 (n : ℝ)))
  exact (hKc.image hf_cont).isClosed.measurableSet

/-- Almost-sure interpolation count bound $|A| \le d$ derived from conditional Lebesgue absolute
continuity of the coset score vector $\Psi = (\psi(V(g_i \cdot Z)))_{i}$ given the coset
feature matrix $\Phi = (\varphi(\mathrm{obs}(g_i \cdot Z)))_{i}$: for $P$-almost every $z$, no
parameter vector $\theta \in \mathbb{R}^d$ can interpolate $\Psi(z)$ at strictly more than $d$
coset coordinates. -/
theorem ae_card_linearInterpSet_le {G Z O Ztilde : Type*} [Group G] [MulAction G Z]
    [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] {d m : ℕ}
    (obs : Z → O) (φ : O → EuclideanSpace ℝ (Fin d)) (V : Z → Ztilde) (ψ : Ztilde → ℝ)
    (g_rep : Fin m → G)
    (hΦ : AEMeasurable (linearCosetFeatures obs φ g_rep) P)
    (hΨ : AEMeasurable (linearCosetScores V ψ g_rep) P)
    (hcond : ∀ᵐ M ∂(P.map (linearCosetFeatures obs φ g_rep)),
      ProbabilityTheory.condDistrib (linearCosetScores V ψ g_rep)
        (linearCosetFeatures obs φ g_rep) P M ≪ MeasureTheory.volume) :
    ∀ᵐ z ∂P, ∀ θ : EuclideanSpace ℝ (Fin d),
      (Finset.univ.filter fun i : Fin m ↦
        ψ (V (g_rep i • z)) = ⟪θ, φ (obs (g_rep i • z))⟫_ℝ).card ≤ d := by
  let Φ := linearCosetFeatures obs φ g_rep
  let Ψ := linearCosetScores V ψ g_rep
  let B : Set ((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → ℝ)) :=
    ⋃ (S : Finset (Fin m)) (_ : d < S.card),
      {p : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → ℝ) |
        p.2 ∈ (subspaceOfSubset p.1 S : Set (Fin m → ℝ))}
  have hB_meas : MeasurableSet B := by
    refine MeasurableSet.iUnion fun S ↦ MeasurableSet.iUnion fun _ ↦ ?_
    exact measurableSet_jointSubspaceOfSubset S
  have hP_zero : P {z : Z | (Φ z, Ψ z) ∈ B} = 0 := by
    have hmap : P {z : Z | (Φ z, Ψ z) ∈ B} =
        ((P.map Φ) ⊗ₘ ProbabilityTheory.condDistrib Ψ Φ P) B := by
      rw [show {z : Z | (Φ z, Ψ z) ∈ B} = (fun z ↦ (Φ z, Ψ z)) ⁻¹' B from rfl,
        ← Measure.map_apply_of_aemeasurable (hΦ.prodMk hΨ) hB_meas,
        ProbabilityTheory.compProd_map_condDistrib hΦ hΨ]
    rw [hmap, Measure.compProd_apply hB_meas]
    have hae_zero : ∀ᵐ M ∂(P.map Φ),
        ProbabilityTheory.condDistrib Ψ Φ P M (Prod.mk M ⁻¹' B) = 0 := by
      filter_upwards [hcond] with M hMac
      have hpre : Prod.mk M ⁻¹' B = ⋃ (S : Finset (Fin m)) (_ : d < S.card),
          (subspaceOfSubset M S : Set (Fin m → ℝ)) := by
        ext y; simp [B]
      rw [hpre]
      refine measure_iUnion_null fun S ↦ measure_iUnion_null fun hSd ↦ ?_
      exact hMac (volume_subspaceOfSubset_eq_zero M hSd)
    rw [lintegral_eq_zero_iff' ?_]
    · exact hae_zero
    · exact ((ProbabilityTheory.condDistrib Ψ Φ P).measurable_kernel_prodMk_left
        hB_meas).aemeasurable
  have hae_notMem : ∀ᵐ z ∂P, (Φ z, Ψ z) ∉ B := ae_iff.mpr (by simpa using hP_zero)
  filter_upwards [hae_notMem] with z hz θ
  by_contra hgt
  push Not at hgt
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦
    ψ (V (g_rep i • z)) = ⟪θ, φ (obs (g_rep i • z))⟫_ℝ
  have hSd : d < S.card := hgt
  have hmem : (Φ z, Ψ z) ∈ B := by
    refine Set.mem_iUnion.mpr ⟨S, Set.mem_iUnion.mpr ⟨hSd, ?_⟩⟩
    refine ⟨θ, fun i hi ↦ ?_⟩
    simpa [S, Φ, Ψ] using (Finset.mem_filter.mp hi).2
  exact hz hmem

/-! ### Section 5: Theorem 3.3 and Independence Specialization -/

/-- **Theorem 3.3**: near-conditional coverage guarantee for the
$d$-dimensional linear function class. Under Assumption 3.2 (`IsBoundedFeatureMap φ b_φ b_θ`),
distributional invariance along the $m$ coset representatives `g_rep : Fin m → G`, unconstrained
optimality of the orbit-invariant parameter estimator $\hat{\theta}_z$, and conditional Lebesgue
absolute continuity of the coset score vector $\Psi$ given the coset feature matrix $\Phi$, every
linear test function $f = \langle \theta, \varphi(\cdot)\rangle$ with $\|\theta\|_2 \le b_\theta$
satisfies
$\left|\mathbb{E}_Z\left[f(Z_{\mathrm{obs}})(\mathbf{1}\{Z \in T^{\mathrm{C\text{-}SymmPI}}_L
(Z_{\mathrm{obs}})\} - (1 - \alpha))\right]\right| \le \frac{b_\varphi b_\theta d}{m}$. -/
theorem linearCSymmpi_near_conditional_coverage {G Z O Ztilde : Type*} [Group G] [MulAction G Z]
    [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] {d m : ℕ} (hm : 0 < m)
    (obs : Z → O) (φ : O → EuclideanSpace ℝ (Fin d)) (V : Z → Ztilde) (ψ : Ztilde → ℝ)
    (g_rep : Fin m → G) {b_φ b_θ α : ℝ}
    (hact : ∀ i : Fin m, AEMeasurable (fun z : Z ↦ g_rep i • z) P)
    (hdist : IsDistInvariant (fun (g : G) (z : Z) ↦ g • z) P)
    (hφ : IsBoundedFeatureMap φ b_φ b_θ)
    (θ_hat : Z → EuclideanSpace ℝ (Fin d))
    (hθ_inv : ∀ (i : Fin m) (z : Z), θ_hat (g_rep i • z) = θ_hat z)
    (hopt : ∀ (z : Z) (θ' : EuclideanSpace ℝ (Fin d)),
      ∑ i : Fin m, pinballLoss α ⟪θ_hat z, φ (obs (g_rep i • z))⟫_ℝ (ψ (V (g_rep i • z))) ≤
        ∑ i : Fin m, pinballLoss α ⟪θ', φ (obs (g_rep i • z))⟫_ℝ (ψ (V (g_rep i • z))))
    (hΦ : AEMeasurable (linearCosetFeatures obs φ g_rep) P)
    (hΨ : AEMeasurable (linearCosetScores V ψ g_rep) P)
    (hcond : ∀ᵐ M ∂(P.map (linearCosetFeatures obs φ g_rep)),
      ProbabilityTheory.condDistrib (linearCosetScores V ψ g_rep)
        (linearCosetFeatures obs φ g_rep) P M ≪ MeasureTheory.volume)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ ≤ b_θ)
    (hint : Integrable (fun z : Z ↦ linearFunc φ θ (obs z) *
      (covIndicator obs (linearCSymmpiSet obs φ V ψ θ_hat) z - (1 - α))) P) :
    |∫ z, linearFunc φ θ (obs z) *
        (covIndicator obs (linearCSymmpiSet obs φ V ψ θ_hat) z - (1 - α)) ∂P| ≤
      (b_φ * b_θ * (d : ℝ)) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hφ_def := (isBoundedFeatureMap_def φ b_φ b_θ).mp hφ
  have hcard : ∀ᵐ z ∂P,
      (Finset.univ.filter fun i : Fin m ↦
        ψ (V (g_rep i • z)) = ⟪θ_hat z, φ (obs (g_rep i • z))⟫_ℝ).card ≤ d := by
    filter_upwards [ae_card_linearInterpSet_le P obs φ V ψ g_rep hΦ hΨ hcond] with z hz
    exact hz (θ_hat z)
  set g : Z → ℝ := fun z ↦ linearFunc φ θ (obs z) *
    (covIndicator obs (linearCSymmpiSet obs φ V ψ θ_hat) z - (1 - α))
  have hint_comp : ∀ i : Fin m, Integrable (fun z : Z ↦ g (g_rep i • z)) P := by
    intro i
    have hmap : Integrable g (Measure.map (fun z ↦ g_rep i • z) P) := by
      rwa [(isDistInvariant_def _ _).mp hdist (g_rep i)]
    exact hmap.comp_aemeasurable (hact i)
  have havg_int :
      ∫ z, g z ∂P = ∫ z, (∑ i : Fin m, (1 / (m : ℝ)) * g (g_rep i • z)) ∂P := by
    rw [integral_finsetSum Finset.univ (fun i _ ↦ (hint_comp i).const_mul (1 / (m : ℝ)))]
    have hterm : ∀ i : Fin m, (∫ z, (1 / (m : ℝ)) * g (g_rep i • z) ∂P) =
        (1 / (m : ℝ)) * ∫ z, g z ∂P := by
      intro i
      rw [integral_const_mul, hdist.integral_comp (g_rep i) (hact i) hint.aestronglyMeasurable]
    simp_rw [hterm]
    simp [hm_ne]
  have hae_bound : ∀ᵐ z ∂P,
      |∑ i : Fin m, (1 / (m : ℝ)) * g (g_rep i • z)| ≤ (b_φ * b_θ * (d : ℝ)) / (m : ℝ) := by
    filter_upwards [hcard] with z hz_card
    have hfirst := abs_sum_pinball_first_order_add_dirDeriv_le (ι := Fin m) (α := α)
      (w := fun _ ↦ 1 / (m : ℝ)) (fun _ ↦ by positivity)
      (fun i ↦ obs (g_rep i • z)) (fun i ↦ ψ (V (g_rep i • z)))
      (t_hat := linearFunc φ (θ_hat z)) (f := linearFunc φ θ)
      (hasDirectionalDeriv_zero (linearFunc φ (θ_hat z)) (linearFunc φ θ))
      (fun ε ↦ by
        simp only [add_zero, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa only [linearFunc_apply, inner_add_left, real_inner_smul_left] using
          hopt z (θ_hat z + ε • θ))
    rw [add_zero] at hfirst
    have hrew :
        (∑ i : Fin m, (1 / (m : ℝ)) * g (g_rep i • z)) =
          ∑ i : Fin m, (1 / (m : ℝ)) * (linearFunc φ θ (obs (g_rep i • z)) *
            (α - if linearFunc φ (θ_hat z) (obs (g_rep i • z)) <
              ψ (V (g_rep i • z)) then 1 else 0)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [g, covIndicator_linearCSymmpiSet_sub_eq, hθ_inv i z, linearFunc_apply]
    rw [hrew]
    refine hfirst.trans ?_
    have hle_each :
        (∑ i : Fin m, (1 / (m : ℝ)) *
          (if ψ (V (g_rep i • z)) = linearFunc φ (θ_hat z) (obs (g_rep i • z)) then
            |linearFunc φ θ (obs (g_rep i • z))| else 0)) ≤
        ∑ i : Fin m, (1 / (m : ℝ)) *
          (if ψ (V (g_rep i • z)) = ⟪θ_hat z, φ (obs (g_rep i • z))⟫_ℝ then
            b_φ * b_θ else 0) := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
      by_cases heq : ψ (V (g_rep i • z)) = ⟪θ_hat z, φ (obs (g_rep i • z))⟫_ℝ
      · simp only [linearFunc_apply, heq, ↓reduceIte]
        simpa [mul_comm, linearFunc_apply] using abs_linearFunc_le hφ hθ (obs (g_rep i • z))
      · simp [linearFunc_apply, heq]
    refine hle_each.trans ?_
    rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard_real : ((Finset.univ.filter fun i : Fin m ↦
        ψ (V (g_rep i • z)) = ⟪θ_hat z, φ (obs (g_rep i • z))⟫_ℝ).card : ℝ) ≤ (d : ℝ) :=
      Nat.cast_le.mpr hz_card
    have hmul : ((Finset.univ.filter fun i : Fin m ↦
        ψ (V (g_rep i • z)) = ⟪θ_hat z, φ (obs (g_rep i • z))⟫_ℝ).card : ℝ) * (b_φ * b_θ) ≤
        (d : ℝ) * (b_φ * b_θ) :=
      mul_le_mul_of_nonneg_right hcard_real (by positivity [hφ_def.1, hφ_def.2.1])
    calc (1 / (m : ℝ)) * (((Finset.univ.filter fun i : Fin m ↦
          ψ (V (g_rep i • z)) = ⟪θ_hat z, φ (obs (g_rep i • z))⟫_ℝ).card : ℝ) * (b_φ * b_θ))
        ≤ (1 / (m : ℝ)) * ((d : ℝ) * (b_φ * b_θ)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (b_φ * b_θ * (d : ℝ)) / (m : ℝ) := by ring
  rw [havg_int]
  refine abs_integral_le_integral_abs.trans ?_
  have hint_sum : Integrable (fun z : Z ↦ |∑ i : Fin m, (1 / (m : ℝ)) * g (g_rep i • z)|) P :=
    (integrable_finsetSum Finset.univ (fun i _ ↦ (hint_comp i).const_mul (1 / (m : ℝ)))).norm
  refine (integral_mono_ae hint_sum (integrable_const _) hae_bound).trans ?_
  simp

/-- Specialization of Theorem 3.3 (`linearCSymmpi_near_conditional_coverage`) when the coset
score vector $\Psi$ is independent of the coset feature matrix $\Phi$ and $\Psi$ has a law
absolutely continuous with respect to Lebesgue measure on $\mathbb{R}^m$. -/
theorem linearCSymmpi_near_conditional_coverage_of_indep {G Z O Ztilde : Type*} [Group G]
    [MulAction G Z] [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] {d m : ℕ}
    (hm : 0 < m) (obs : Z → O) (φ : O → EuclideanSpace ℝ (Fin d)) (V : Z → Ztilde)
    (ψ : Ztilde → ℝ) (g_rep : Fin m → G) {b_φ b_θ α : ℝ}
    (hact : ∀ i : Fin m, AEMeasurable (fun z : Z ↦ g_rep i • z) P)
    (hdist : IsDistInvariant (fun (g : G) (z : Z) ↦ g • z) P)
    (hφ : IsBoundedFeatureMap φ b_φ b_θ)
    (θ_hat : Z → EuclideanSpace ℝ (Fin d))
    (hθ_inv : ∀ (i : Fin m) (z : Z), θ_hat (g_rep i • z) = θ_hat z)
    (hopt : ∀ (z : Z) (θ' : EuclideanSpace ℝ (Fin d)),
      ∑ i : Fin m, pinballLoss α ⟪θ_hat z, φ (obs (g_rep i • z))⟫_ℝ (ψ (V (g_rep i • z))) ≤
        ∑ i : Fin m, pinballLoss α ⟪θ', φ (obs (g_rep i • z))⟫_ℝ (ψ (V (g_rep i • z))))
    (hΦ : AEMeasurable (linearCosetFeatures obs φ g_rep) P)
    (hΨ : AEMeasurable (linearCosetScores V ψ g_rep) P)
    (hindep : linearCosetFeatures obs φ g_rep ⟂ᵢ[P] linearCosetScores V ψ g_rep)
    (hac : Measure.map (linearCosetScores V ψ g_rep) P ≪ MeasureTheory.volume)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ ≤ b_θ)
    (hint : Integrable (fun z : Z ↦ linearFunc φ θ (obs z) *
      (covIndicator obs (linearCSymmpiSet obs φ V ψ θ_hat) z - (1 - α))) P) :
    |∫ z, linearFunc φ θ (obs z) *
        (covIndicator obs (linearCSymmpiSet obs φ V ψ θ_hat) z - (1 - α)) ∂P| ≤
      (b_φ * b_θ * (d : ℝ)) / (m : ℝ) := by
  have hmap_prod :
      P.map (fun z ↦ (linearCosetFeatures obs φ g_rep z, linearCosetScores V ψ g_rep z)) =
        (P.map (linearCosetFeatures obs φ g_rep)) ⊗ₘ
          Kernel.const (Fin m → EuclideanSpace ℝ (Fin d))
            (P.map (linearCosetScores V ψ g_rep)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hΦ hΨ).mp hindep, Measure.compProd_const]
  have hcond : ∀ᵐ M ∂(P.map (linearCosetFeatures obs φ g_rep)),
      ProbabilityTheory.condDistrib (linearCosetScores V ψ g_rep)
        (linearCosetFeatures obs φ g_rep) P M ≪ MeasureTheory.volume := by
    have hcd := ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd hΦ hΨ hmap_prod
    filter_upwards [hcd] with M hM
    rw [hM, Kernel.const_apply]
    exact hac
  exact linearCSymmpi_near_conditional_coverage P hm obs φ V ψ g_rep hact hdist hφ θ_hat hθ_inv
    hopt hΦ hΨ hcond hθ hint

/-! ### Section 6: Source Discrepancy Counterexamples and Joint Non-Vacuity Witness -/

/-- Counterexample showing that if the linear threshold estimator $\hat{\theta}_z$ is constrained to
the ball $\|\theta\|_2 \le b_\theta$ as written in equation (3.4), then
the bound $\frac{b_\varphi b_\theta d}{|\mathcal{G}| / |\mathcal{H}|}$ of Theorem 3.3 fails:
for $d = 1$, $m = |\mathcal{G}| / |\mathcal{H}| = 3$, $b_\varphi = 1$, $b_\theta = 1$,
$\alpha = 1 / 2$, unit feature map $\varphi \equiv e_0$, and scores $\psi(V(z)) \ge 2$, every
ball-constrained estimator $\hat{\theta}_z$ with $\|\hat{\theta}_z\|_2 \le b_\theta$ yields
coverage residual $1 / 2 > 1 / 3 = \frac{b_\varphi b_\theta d}{m}$ on the test function
$f = \langle e_0, \varphi(\cdot)\rangle \in \mathcal{F}_L$. -/
theorem exists_linearCSymmpi_ballConstrained_counterexample :
    ∃ (d m : ℕ) (b_φ b_θ α : ℝ) (φ : Unit → EuclideanSpace ℝ (Fin d))
      (θ_test : EuclideanSpace ℝ (Fin d)),
      d = 1 ∧ m = 3 ∧ d ≤ m ∧ α = 1 / 2 ∧
      IsBoundedFeatureMap φ b_φ b_θ ∧ ‖θ_test‖ ≤ b_θ ∧
      ∀ {Z : Type*} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
        (obs : Z → Unit) (V : Z → ℝ) (ψ : ℝ → ℝ) (θ_hat : Z → EuclideanSpace ℝ (Fin d)),
        (∀ z : Z, ‖θ_hat z‖ ≤ b_θ) → (∀ z : Z, 2 ≤ ψ (V z)) →
        |∫ z, linearFunc φ θ_test (obs z) *
          (covIndicator obs (linearCSymmpiSet obs φ V ψ θ_hat) z - (1 - α)) ∂P| >
            (b_φ * b_θ * (d : ℝ)) / (m : ℝ) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  refine ⟨1, 3, 1, 1, 1 / 2, fun _ ↦ e₀, e₀, rfl, rfl, by decide, rfl,
    ⟨by norm_num, by norm_num, fun _ ↦ by rw [he₀_norm]⟩, by rw [he₀_norm], ?_⟩
  intro Z _ P _ obs V ψ θ_hat hθ_hat hψ
  have hcov_zero : ∀ z : Z,
      covIndicator obs (linearCSymmpiSet obs (fun _ ↦ e₀) V ψ θ_hat) z = 0 := by
    intro z
    apply covIndicator_of_notMem
    intro hmem
    have hle : ⟪θ_hat z, e₀⟫_ℝ ≤ 1 := by
      have habs := abs_linearFunc_le (φ := fun _ : Unit ↦ e₀) (b_φ := 1) (b_θ := 1)
        ⟨by norm_num, by norm_num, fun _ ↦ by rw [he₀_norm]⟩ (hθ_hat z) (obs z)
      rw [linearFunc_apply, mul_one] at habs
      exact (le_abs_self _).trans habs
    linarith [(mem_linearCSymmpiSet_iff.mp hmem).1, hψ z]
  have hint_eq :
      (∫ z, linearFunc (fun _ ↦ e₀) e₀ (obs z) *
        (covIndicator obs (linearCSymmpiSet obs (fun _ ↦ e₀) V ψ θ_hat) z - (1 - 1 / 2)) ∂P) =
      -(1 / 2) := by
    simp_rw [hcov_zero, linearFunc_apply, he₀_inner]
    simp
    norm_num
  rw [hint_eq]
  norm_num

private instance instMulActionShiftZMod (m : ℕ) :
    MulAction (Multiplicative (ZMod m)) (ZMod m → ℝ) where
  smul g z i := z (i - Multiplicative.toAdd g)
  one_smul z := by
    ext i
    change z (i - Multiplicative.toAdd (1 : Multiplicative (ZMod m))) = z i
    rw [toAdd_one, sub_zero]
  mul_smul g₁ g₂ z := by
    ext i
    change z (i - Multiplicative.toAdd (g₁ * g₂)) =
      z ((i - Multiplicative.toAdd g₁) - Multiplicative.toAdd g₂)
    rw [toAdd_mul, sub_add_eq_sub_sub]

private theorem smul_shiftZMod_apply {m : ℕ} (g : Multiplicative (ZMod m)) (z : ZMod m → ℝ)
    (i : ZMod m) : (g • z) i = z (i - Multiplicative.toAdd g) := rfl

private theorem isDistInvariant_pi_shiftZMod (m : ℕ) [NeZero m] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    IsDistInvariant (fun (g : Multiplicative (ZMod m)) (z : ZMod m → ℝ) ↦ g • z)
      (Measure.pi fun _ : ZMod m ↦ ν) := by
  rw [isDistInvariant_def]
  intro g
  let e : ZMod m ≃ ZMod m := Equiv.addRight (Multiplicative.toAdd g)
  have he : (fun z : ZMod m → ℝ ↦ g • z) =
      MeasurableEquiv.piCongrLeft (fun _ : ZMod m ↦ ℝ) e := by
    ext z i
    change (g • z) i = (Equiv.piCongrLeft (fun _ : ZMod m ↦ ℝ) e) z i
    conv_rhs => rw [← e.apply_symm_apply i, Equiv.piCongrLeft_apply_apply]
    simp [smul_shiftZMod_apply, e, Equiv.addRight_symm, sub_eq_add_neg]
  rw [he]
  exact Measure.pi_map_piCongrLeft e (fun _ : ZMod m ↦ ν)

private theorem measurable_smul_shiftZMod {m : ℕ} (g : Multiplicative (ZMod m)) :
    Measurable (fun z : ZMod m → ℝ ↦ g • z) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (i - Multiplicative.toAdd g)

/-- Counterexample showing that assuming only a joint Lebesgue density for the coset score vector
$\Psi$ marginally (without conditional absolute continuity of $\Psi$ given the coset feature matrix
$\Phi$) is insufficient for Theorem 3.3: with $G = C_9$, $m = |\mathcal{G}| / |\mathcal{H}| = 9$,
$d = 1$, $b_\varphi = 1$, $b_\theta = 2$, $\alpha = 1 / 2$, $Z \sim (\mathrm{Unif}[1, 2])^9$,
$\psi(z) = \max(1, \min(2, z_0))$, and $\varphi(u) = \frac{1}{2} \max(1, \min(2, u)) e_0$,
$\Psi$ admits an explicit uniform joint density on $[1, 2]^9$, $\hat{\theta}_z = 2 e_0$ is an
unconstrained global minimizer satisfying $\|\hat{\theta}_z\|_2 = 2 \le b_\theta$, yet $|A| = 9 >
1 = d$ everywhere and the coverage residual exceeds $\frac{b_\varphi b_\theta d}{m} =
\frac{2}{9}$. -/
theorem exists_linearCSymmpi_marginalDensity_counterexample :
    ∃ (G Z O Ztilde : Type) (_ : Group G) (_ : MulAction G Z) (_ : Fintype G)
      (_ : MeasurableSpace Z) (P : Measure Z) (_ : IsProbabilityMeasure P)
      (d m : ℕ) (obs : Z → O) (φ : O → EuclideanSpace ℝ (Fin d)) (V : Z → Ztilde)
      (ψ : Ztilde → ℝ) (g_rep : Fin m → G) (b_φ b_θ α : ℝ)
      (θ_hat : Z → EuclideanSpace ℝ (Fin d)) (θ_test : EuclideanSpace ℝ (Fin d)),
      d = 1 ∧ m = 9 ∧ d ≤ m ∧ b_φ = 1 ∧ b_θ = 2 ∧ α = 1 / 2 ∧
      IsBoundedFeatureMap φ b_φ b_θ ∧
      (∀ i : Fin m, AEMeasurable (fun z : Z ↦ g_rep i • z) P) ∧
      IsDistInvariant (fun (g : G) (z : Z) ↦ g • z) P ∧
      (funcOrbit G (linearFeatureScoreMap obs φ V ψ)).ncard = m ∧
      (∀ z : Z, ‖θ_hat z‖ ≤ b_θ) ∧
      (∀ (i : Fin m) (z : Z), θ_hat (g_rep i • z) = θ_hat z) ∧
      (∀ (z : Z) (θ' : EuclideanSpace ℝ (Fin d)),
        ∑ i : Fin m, pinballLoss α ⟪θ_hat z, φ (obs (g_rep i • z))⟫_ℝ (ψ (V (g_rep i • z))) ≤
          ∑ i : Fin m, pinballLoss α ⟪θ', φ (obs (g_rep i • z))⟫_ℝ (ψ (V (g_rep i • z)))) ∧
      AEMeasurable (linearCosetFeatures obs φ g_rep) P ∧
      AEMeasurable (linearCosetScores V ψ g_rep) P ∧
      Measure.map (linearCosetScores V ψ g_rep) P ≪ MeasureTheory.volume ∧
      (∃ p : (Fin m → ℝ) → ℝ, Measurable p ∧ (∀ y, 0 ≤ p y) ∧
        Measure.map (linearCosetScores V ψ g_rep) P =
          MeasureTheory.volume.withDensity (fun y ↦ ENNReal.ofReal (p y))) ∧
      ‖θ_test‖ ≤ b_θ ∧
      Integrable (fun z : Z ↦ linearFunc φ θ_test (obs z) *
        (covIndicator obs (linearCSymmpiSet obs φ V ψ θ_hat) z - (1 - α))) P ∧
      |∫ z, linearFunc φ θ_test (obs z) *
        (covIndicator obs (linearCSymmpiSet obs φ V ψ θ_hat) z - (1 - α)) ∂P| >
          (b_φ * b_θ * (d : ℝ)) / (m : ℝ) := by
  let ν : Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 2)
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  let P : Measure (ZMod 9 → ℝ) := Measure.pi (fun _ : ZMod 9 ↦ ν)
  let obs : (ZMod 9 → ℝ) → ℝ := fun z ↦ z 0
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  let clamp : ℝ → ℝ := fun u ↦ max 1 (min 2 u)
  have hclamp_mem : ∀ u : ℝ, clamp u ∈ Set.Icc (1 : ℝ) 2 := fun u ↦
    ⟨le_max_left 1 _, max_le (by norm_num) (min_le_left 2 _)⟩
  have hclamp_meas : Measurable clamp :=
    (continuous_const.max (continuous_const.min continuous_id)).measurable
  let φ : ℝ → EuclideanSpace ℝ (Fin 1) := fun u ↦ (clamp u / 2) • e₀
  let V : (ZMod 9 → ℝ) → (ZMod 9 → ℝ) := id
  let ψ : (ZMod 9 → ℝ) → ℝ := fun w ↦ clamp (w 0)
  let g_rep : Fin 9 → Multiplicative (ZMod 9) :=
    fun i ↦ Multiplicative.ofAdd (ZMod.finEquiv 9 i)
  let θ_hat : (ZMod 9 → ℝ) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (2 : ℝ) • e₀
  let θ_test : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • e₀
  have hφ_bdd : IsBoundedFeatureMap φ 1 2 := by
    refine ⟨one_pos, by norm_num, fun u ↦ ?_⟩
    rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (by linarith [(hclamp_mem u).1]) (by norm_num))]
    linarith [(hclamp_mem u).2]
  have hact : ∀ i : Fin 9, AEMeasurable (fun z : ZMod 9 → ℝ ↦ g_rep i • z) P := fun i ↦
    (measurable_smul_shiftZMod (g_rep i)).aemeasurable
  have hdist : IsDistInvariant (fun (g : Multiplicative (ZMod 9)) (z : ZMod 9 → ℝ) ↦ g • z) P :=
    isDistInvariant_pi_shiftZMod 9 ν
  have hstab_bot : funcStabilizer (Multiplicative (ZMod 9))
      (linearFeatureScoreMap obs φ V ψ) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    have hg' := (mem_funcStabilizer_iff_forall.mp hg)
      (fun j : ZMod 9 ↦ if j = 0 then (2 : ℝ) else 1)
    have hψ_eq := congrArg Prod.snd hg'
    by_cases h0 : -Multiplicative.toAdd g = 0
    · exact Multiplicative.toAdd.injective (by simpa using neg_eq_zero.mp h0)
    · exfalso
      have hbad : (1 : ℝ) = 2 := by
        simp [linearFeatureScoreMap_apply, V, ψ, clamp, smul_shiftZMod_apply, h0] at hψ_eq
      norm_num at hbad
  have horb_card : (funcOrbit (Multiplicative (ZMod 9))
      (linearFeatureScoreMap obs φ V ψ)).ncard = 9 := by
    rw [ncard_funcOrbit_eq_div, hstab_bot, Subgroup.card_bot, Nat.div_one,
      Fintype.card_multiplicative, ZMod.card]
  have hθ_hat_norm : ∀ z : ZMod 9 → ℝ, ‖θ_hat z‖ ≤ 2 := fun _ ↦ by
    rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
    norm_num
  have hθ_inv : ∀ (i : Fin 9) (z : ZMod 9 → ℝ), θ_hat (g_rep i • z) = θ_hat z := fun _ _ ↦ rfl
  have hmatch : ∀ (z : ZMod 9 → ℝ) (i : Fin 9),
      ⟪θ_hat z, φ (obs (g_rep i • z))⟫_ℝ = ψ (V (g_rep i • z)) := fun z i ↦ by
    change ⟪(2 : ℝ) • e₀, (clamp ((g_rep i • z) 0) / 2) • e₀⟫_ℝ = clamp ((g_rep i • z) 0)
    rw [real_inner_smul_left, real_inner_smul_right, he₀_inner]
    ring
  have hopt : ∀ (z : ZMod 9 → ℝ) (θ' : EuclideanSpace ℝ (Fin 1)),
      ∑ i : Fin 9, pinballLoss (1 / 2) ⟪θ_hat z, φ (obs (g_rep i • z))⟫_ℝ
          (ψ (V (g_rep i • z))) ≤
        ∑ i : Fin 9, pinballLoss (1 / 2) ⟪θ', φ (obs (g_rep i • z))⟫_ℝ
          (ψ (V (g_rep i • z))) := fun z θ' ↦ by
    have hlhs : ∑ i : Fin 9, pinballLoss (1 / 2) ⟪θ_hat z, φ (obs (g_rep i • z))⟫_ℝ
        (ψ (V (g_rep i • z))) = 0 := by
      simp [hmatch]
    rw [hlhs]
    exact Finset.sum_nonneg fun i _ ↦ pinballLoss_nonneg (by norm_num) (by norm_num) _ _
  have hΦ_meas : AEMeasurable (linearCosetFeatures obs φ g_rep) P := by
    refine aemeasurable_pi_iff.mpr fun i ↦ ?_
    have hcont : Continuous (fun u : ℝ ↦ (clamp u / 2) • e₀) :=
      ((continuous_const.max (continuous_const.min continuous_id)).div_const 2).smul
        continuous_const
    exact (hcont.measurable.comp ((measurable_pi_apply 0).comp
      (measurable_smul_shiftZMod (g_rep i)))).aemeasurable
  have hΨ_meas : AEMeasurable (linearCosetScores V ψ g_rep) P := by
    refine aemeasurable_pi_iff.mpr fun i ↦ ?_
    exact (hclamp_meas.comp ((measurable_pi_apply 0).comp
      (measurable_smul_shiftZMod (g_rep i)))).aemeasurable
  have hae_coord : ∀ᵐ z ∂P, ∀ j : ZMod 9, z j ∈ Set.Icc (1 : ℝ) 2 := by
    rw [ae_all_iff]
    intro j
    have heval : MeasurePreserving (Function.eval j) P ν := measurePreserving_eval _ j
    rw [ae_iff]
    have hpre : {z : ZMod 9 → ℝ | ¬ z j ∈ Set.Icc (1 : ℝ) 2} =
        Function.eval j ⁻¹' (Set.Icc (1 : ℝ) 2)ᶜ := rfl
    rw [hpre, heval.measure_preimage measurableSet_Icc.compl.nullMeasurableSet]
    exact ae_iff.mp (ae_restrict_mem measurableSet_Icc)
  let e_neg : ZMod 9 ≃ Fin 9 :=
    (Equiv.neg (ZMod 9)).trans (ZMod.finEquiv 9).toEquiv.symm
  have he_neg_symm : ∀ i : Fin 9, e_neg.symm i = -(ZMod.finEquiv 9 i) := fun _ ↦ rfl
  have hae_scores : linearCosetScores V ψ g_rep =ᵐ[P]
      MeasurableEquiv.piCongrLeft (fun _ : Fin 9 ↦ ℝ) e_neg := by
    filter_upwards [hae_coord] with z hz
    ext i
    rw [linearCosetScores_apply]
    change clamp (z (0 - Multiplicative.toAdd (Multiplicative.ofAdd (ZMod.finEquiv 9 i)))) =
      (Equiv.piCongrLeft (fun _ : Fin 9 ↦ ℝ) e_neg) z i
    conv_rhs => rw [← e_neg.apply_symm_apply i, Equiv.piCongrLeft_apply_apply]
    rw [toAdd_ofAdd, zero_sub, ← he_neg_symm i]
    have hzi := hz (e_neg.symm i)
    dsimp [clamp]
    rw [min_eq_right hzi.2, max_eq_right hzi.1]
  have hmap_scores : P.map (linearCosetScores V ψ g_rep) = Measure.pi (fun _ : Fin 9 ↦ ν) := by
    rw [Measure.map_congr hae_scores]
    exact Measure.pi_map_piCongrLeft e_neg (fun _ : Fin 9 ↦ ν)
  have hac_scores : Measure.map (linearCosetScores V ψ g_rep) P ≪ MeasureTheory.volume := by
    rw [hmap_scores, volume_pi]
    exact Measure.AbsolutelyContinuous.pi fun _ ↦ Measure.absolutelyContinuous_restrict
  have hdens_scores : ∃ p : (Fin 9 → ℝ) → ℝ, Measurable p ∧ (∀ y, 0 ≤ p y) ∧
      Measure.map (linearCosetScores V ψ g_rep) P =
        MeasureTheory.volume.withDensity (fun y ↦ ENNReal.ofReal (p y)) := by
    let p₁ : ℝ → ℝ := (Set.Icc (1 : ℝ) 2).indicator (fun _ ↦ 1)
    let g₁ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (p₁ t)
    let p : (Fin 9 → ℝ) → ℝ := fun y ↦ ∏ i : Fin 9, p₁ (y i)
    have hp₁_meas : Measurable p₁ := measurable_const.indicator measurableSet_Icc
    have hg₁_meas : Measurable g₁ := ENNReal.measurable_ofReal.comp hp₁_meas
    have hp₁_nonneg : ∀ t : ℝ, 0 ≤ p₁ t := Set.indicator_nonneg fun _ _ ↦ zero_le_one
    have hp_meas : Measurable p :=
      Finset.measurable_prod Finset.univ fun i _ ↦ hp₁_meas.comp (measurable_pi_apply i)
    have hp_nonneg : ∀ y : Fin 9 → ℝ, 0 ≤ p y := fun y ↦
      Finset.prod_nonneg fun i _ ↦ hp₁_nonneg (y i)
    have hν_eq : ν = MeasureTheory.volume.withDensity g₁ := by
      dsimp [ν, g₁, p₁]
      rw [← withDensity_indicator_one measurableSet_Icc]
      congr 1; ext t; by_cases ht : t ∈ Set.Icc (1 : ℝ) 2 <;> simp [ht]
    have hpi_eq : Measure.pi (fun _ : Fin 9 ↦ ν) =
        MeasureTheory.volume.withDensity (fun y ↦ ENNReal.ofReal (p y)) := by
      have hsub : Measure.pi (fun _ : Fin 9 ↦ ν) =
          Measure.pi (fun _ : Fin 9 ↦ MeasureTheory.volume.withDensity g₁) := by
        simp_rw [← hν_eq]
      have hsf : ∀ _ : Fin 9, SigmaFinite (MeasureTheory.volume.withDensity g₁) :=
        fun _ ↦ by rw [← hν_eq]; infer_instance
      rw [hsub, TauCeti.pi_withDensity (fun _ : Fin 9 ↦ MeasureTheory.volume)
        (fun _ ↦ hg₁_meas), ← volume_pi]
      congr 1; ext y
      simpa [p, g₁] using (ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hp₁_nonneg (y i))).symm
    exact ⟨p, hp_meas, hp_nonneg, hmap_scores.trans hpi_eq⟩
  have hθ_test_norm : ‖θ_test‖ ≤ 2 := hθ_hat_norm (fun _ ↦ 0)
  have hcov_one : ∀ z : ZMod 9 → ℝ,
      covIndicator obs (linearCSymmpiSet obs φ V ψ θ_hat) z = 1 := fun z ↦ by
    apply covIndicator_of_mem
    refine ⟨?_, rfl⟩
    change ψ (V z) ≤ ⟪θ_hat z, φ (obs z)⟫_ℝ
    have hz0 := hmatch z 0
    have hg0 : g_rep 0 • z = z := by
      ext j
      change z (j - Multiplicative.toAdd (Multiplicative.ofAdd (ZMod.finEquiv 9 0))) = z j
      rw [toAdd_ofAdd, map_zero, sub_zero]
    simpa [hg0] using hz0.ge
  have hintegrand_eq : ∀ z : ZMod 9 → ℝ,
      linearFunc φ θ_test (obs z) *
        (covIndicator obs (linearCSymmpiSet obs φ V ψ θ_hat) z - (1 - 1 / 2)) =
      (1 / 2 : ℝ) * clamp (z 0) := fun z ↦ by
    rw [hcov_one z, linearFunc_apply]
    have hinner : ⟪θ_test, φ (obs z)⟫_ℝ = clamp (z 0) := by
      change ⟪(2 : ℝ) • e₀, (clamp (z 0) / 2) • e₀⟫_ℝ = clamp (z 0)
      rw [real_inner_smul_left, real_inner_smul_right, he₀_inner]
      ring
    rw [hinner]
    ring
  have hint : Integrable (fun z : ZMod 9 → ℝ ↦ linearFunc φ θ_test (obs z) *
      (covIndicator obs (linearCSymmpiSet obs φ V ψ θ_hat) z - (1 - 1 / 2))) P := by
    simp_rw [hintegrand_eq]
    have hm : AEStronglyMeasurable (fun z : ZMod 9 → ℝ ↦ (1 / 2 : ℝ) * clamp (z 0)) P :=
      (measurable_const.mul (hclamp_meas.comp (measurable_pi_apply 0))).aestronglyMeasurable
    refine Integrable.of_bound hm 1 (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hclamp_mem (z 0)).1])]
    linarith [(hclamp_mem (z 0)).2]
  have hlow : (1 / 2 : ℝ) ≤ ∫ z : ZMod 9 → ℝ, linearFunc φ θ_test (obs z) *
      (covIndicator obs (linearCSymmpiSet obs φ V ψ θ_hat) z - (1 - 1 / 2)) ∂P := by
    have hpt : ∀ z : ZMod 9 → ℝ, (1 / 2 : ℝ) ≤ linearFunc φ θ_test (obs z) *
        (covIndicator obs (linearCSymmpiSet obs φ V ψ θ_hat) z - (1 - 1 / 2)) := fun z ↦ by
      rw [hintegrand_eq z]
      linarith [(hclamp_mem (z 0)).1]
    calc (1 / 2 : ℝ) = ∫ _ : ZMod 9 → ℝ, (1 / 2 : ℝ) ∂P := by simp
      _ ≤ _ := integral_mono (integrable_const _) hint hpt
  refine ⟨Multiplicative (ZMod 9), ZMod 9 → ℝ, ℝ, ZMod 9 → ℝ,
    inferInstance, inferInstance, inferInstance, inferInstance, P, inferInstance,
    1, 9, obs, φ, V, ψ, g_rep, 1, 2, 1 / 2, θ_hat, θ_test,
    rfl, rfl, by decide, rfl, rfl, rfl, hφ_bdd, hact, hdist, horb_card, hθ_hat_norm, hθ_inv,
    hopt, hΦ_meas, hΨ_meas, hac_scores, hdens_scores, hθ_test_norm, hint, ?_⟩
  have habs_ge : (1 / 2 : ℝ) ≤ |∫ z, linearFunc φ θ_test (obs z) *
      (covIndicator obs (linearCSymmpiSet obs φ V ψ θ_hat) z - (1 - 1 / 2)) ∂P| :=
    hlow.trans (le_abs_self _)
  norm_num at habs_ge ⊢
  linarith

/-- Symmetric 3-element median `a + b + c - min (min a b) c - max (max a b) c`. -/
private def med3 (a b c : ℝ) : ℝ :=
  a + b + c - min (min a b) c - max (max a b) c

private theorem med3_cyclic (a b c : ℝ) : med3 b c a = med3 a b c := by
  dsimp [med3]
  have hmin : min (min b c) a = min (min a b) c := by
    rw [min_comm (min b c) a, ← min_assoc]
  have hmax : max (max b c) a = max (max a b) c := by
    rw [max_comm (max b c) a, ← max_assoc]
  rw [hmin, hmax]
  ring

private theorem pinballLoss_half_eq (t s : ℝ) :
    pinballLoss (1 / 2) t s = (1 / 2 : ℝ) * |t - s| := by
  rcases le_total t s with h | h
  · rw [pinballLoss_eq_of_le (1 / 2) t s h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [pinballLoss_eq_of_ge (1 / 2) t s h, abs_of_nonneg (sub_nonneg.mpr h)]

private theorem med3_isMin (a b c t : ℝ) :
    pinballLoss (1 / 2) (med3 a b c) a + pinballLoss (1 / 2) (med3 a b c) b +
        pinballLoss (1 / 2) (med3 a b c) c ≤
      pinballLoss (1 / 2) t a + pinballLoss (1 / 2) t b + pinballLoss (1 / 2) t c := by
  simp only [pinballLoss_half_eq]
  suffices h : |med3 a b c - a| + |med3 a b c - b| + |med3 a b c - c| ≤
      |t - a| + |t - b| + |t - c| by linarith
  have hordered : ∀ x y z : ℝ, x ≤ y → y ≤ z →
      |y - x| + |y - y| + |y - z| ≤ |t - x| + |t - y| + |t - z| := by
    intro x y z hxy hyz
    rw [sub_self, abs_zero, add_zero, abs_of_nonneg (sub_nonneg.mpr hxy),
      abs_of_nonpos (sub_nonpos.mpr hyz)]
    have htri : z - x ≤ |t - x| + |t - z| := by
      calc z - x ≤ |z - x| := le_abs_self _
        _ ≤ |z - t| + |t - x| := abs_sub_le z t x
        _ = |t - x| + |t - z| := by rw [abs_sub_comm z t, add_comm]
    linarith [abs_nonneg (t - y)]
  rcases le_total a b with hab | hba <;>
  rcases le_total b c with hbc | hcb <;>
  rcases le_total a c with hac | hca
  · have hm : med3 a b c = b := by
      dsimp [med3]
      rw [min_eq_left hab, min_eq_left hac, max_eq_right hab, max_eq_right hbc]
      ring
    rw [hm]; exact hordered a b c hab hbc
  · have hm : med3 a b c = b := by
      dsimp [med3]
      rw [min_eq_left hab, min_eq_left (hab.trans hbc), max_eq_right hab, max_eq_right hbc]
      ring
    rw [hm]; exact hordered a b c hab hbc
  · have hm : med3 a b c = c := by
      dsimp [med3]
      rw [min_eq_left hab, min_eq_left hac, max_eq_right hab, max_eq_left hcb]
      ring
    rw [hm]; linarith [hordered a c b hac hcb]
  · have hm : med3 a b c = a := by
      dsimp [med3]
      rw [min_eq_left hab, min_eq_right hca, max_eq_right hab, max_eq_left hcb]
      ring
    rw [hm]; linarith [hordered c a b hca hab]
  · have hm : med3 a b c = a := by
      dsimp [med3]
      rw [min_eq_right hba, min_eq_left hbc, max_eq_left hba, max_eq_right hac]
      ring
    rw [hm]; linarith [hordered b a c hba hac]
  · have hm : med3 a b c = c := by
      dsimp [med3]
      rw [min_eq_right hba, min_eq_left hbc, max_eq_left hba, max_eq_left hca]
      ring
    rw [hm]; linarith [hordered b c a hbc hca]
  · have hm : med3 a b c = b := by
      dsimp [med3]
      rw [min_eq_right hba, min_eq_right hcb, max_eq_left hba, max_eq_left (hcb.trans hba)]
      ring
    rw [hm]; linarith [hordered c b a hcb hba]
  · have hm : med3 a b c = b := by
      dsimp [med3]
      rw [min_eq_right hba, min_eq_right hcb, max_eq_left hba, max_eq_left hca]
      ring
    rw [hm]; linarith [hordered c b a hcb hba]

/-- Joint non-vacuity witness verifying that every hypothesis and conclusion of
`linearCSymmpi_near_conditional_coverage` holds simultaneously on a non-degenerate continuous
product model ($G = C_3$, $Z = \mathrm{ZMod}\,3 \to \mathbb{R}$, $P = (\mathrm{Unif}[0, 1])^3$,
$d = 1$, $m = 3$, $\varphi \equiv e_0$, $\hat{\theta}_z = \mathrm{median}(z_0, z_1, z_2) e_0$). -/
theorem exists_linearCSymmpi_nonvacuous_witness :
    ∃ (G Z O Ztilde : Type) (_ : Group G) (_ : MulAction G Z) (_ : Fintype G)
      (_ : MeasurableSpace Z) (P : Measure Z) (_ : IsProbabilityMeasure P)
      (d m : ℕ) (obs : Z → O) (φ : O → EuclideanSpace ℝ (Fin d)) (V : Z → Ztilde)
      (ψ : Ztilde → ℝ) (g_rep : Fin m → G) (b_φ b_θ α : ℝ)
      (θ_hat : Z → EuclideanSpace ℝ (Fin d)) (θ_test : EuclideanSpace ℝ (Fin d)),
      0 < m ∧ d ≤ m ∧
      (∃ (g : G) (z : Z), g • z ≠ z) ∧
      (∃ z₁ z₂ : Z, θ_hat z₁ ≠ θ_hat z₂) ∧
      (funcOrbit G (linearFeatureScoreMap obs φ V ψ)).ncard = m ∧
      (∀ i : Fin m, AEMeasurable (fun z : Z ↦ g_rep i • z) P) ∧
      IsDistInvariant (fun (g : G) (z : Z) ↦ g • z) P ∧
      IsBoundedFeatureMap φ b_φ b_θ ∧
      (∀ (i : Fin m) (z : Z), θ_hat (g_rep i • z) = θ_hat z) ∧
      (∀ (z : Z) (θ' : EuclideanSpace ℝ (Fin d)),
        ∑ i : Fin m, pinballLoss α ⟪θ_hat z, φ (obs (g_rep i • z))⟫_ℝ (ψ (V (g_rep i • z))) ≤
          ∑ i : Fin m, pinballLoss α ⟪θ', φ (obs (g_rep i • z))⟫_ℝ (ψ (V (g_rep i • z)))) ∧
      AEMeasurable (linearCosetFeatures obs φ g_rep) P ∧
      AEMeasurable (linearCosetScores V ψ g_rep) P ∧
      (∀ᵐ M ∂(P.map (linearCosetFeatures obs φ g_rep)),
        ProbabilityTheory.condDistrib (linearCosetScores V ψ g_rep)
          (linearCosetFeatures obs φ g_rep) P M ≪ MeasureTheory.volume) ∧
      ‖θ_test‖ ≤ b_θ ∧
      Integrable (fun z : Z ↦ linearFunc φ θ_test (obs z) *
        (covIndicator obs (linearCSymmpiSet obs φ V ψ θ_hat) z - (1 - α))) P ∧
      |∫ z, linearFunc φ θ_test (obs z) *
        (covIndicator obs (linearCSymmpiSet obs φ V ψ θ_hat) z - (1 - α)) ∂P| ≤
          (b_φ * b_θ * (d : ℝ)) / (m : ℝ) := by
  let ν : Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  let P : Measure (ZMod 3 → ℝ) := Measure.pi (fun _ : ZMod 3 ↦ ν)
  let obs : (ZMod 3 → ℝ) → Unit := fun _ ↦ ()
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  let φ : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
  let V : (ZMod 3 → ℝ) → (ZMod 3 → ℝ) := id
  let ψ : (ZMod 3 → ℝ) → ℝ := fun w ↦ w 0
  let g_rep : Fin 3 → Multiplicative (ZMod 3) :=
    fun i ↦ Multiplicative.ofAdd (ZMod.finEquiv 3 i)
  let θ_hat : (ZMod 3 → ℝ) → EuclideanSpace ℝ (Fin 1) :=
    fun z ↦ med3 (z 0) (z 1) (z 2) • e₀
  let θ_test : EuclideanSpace ℝ (Fin 1) := e₀
  have hact_nontriv : ∃ (g : Multiplicative (ZMod 3)) (z : ZMod 3 → ℝ), g • z ≠ z := by
    refine ⟨g_rep 1, fun j ↦ if j = 0 then (1 : ℝ) else 0, fun h ↦ ?_⟩
    have h0 := congr_fun h 0
    have h1 : (g_rep 1 • fun j : ZMod 3 ↦ if j = 0 then (1 : ℝ) else 0) 0 = (0 : ℝ) := by
      change (if (0 - Multiplicative.toAdd (Multiplicative.ofAdd (ZMod.finEquiv 3 1))) =
          (0 : ZMod 3) then (1 : ℝ) else 0) = 0
      rw [toAdd_ofAdd, map_one, zero_sub]
      exact ite_eq_right_iff.mpr fun hne ↦ absurd hne (by decide)
    rw [h1] at h0
    norm_num at h0
  have hθ_nontriv : ∃ z₁ z₂ : ZMod 3 → ℝ, θ_hat z₁ ≠ θ_hat z₂ := by
    refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    have hmed0 : med3 0 0 0 = 0 := by dsimp [med3]; norm_num
    have hmed1 : med3 1 1 1 = 1 := by dsimp [med3]; norm_num
    simp [θ_hat, e₀, hmed0, hmed1] at h0
  have hstab_bot : funcStabilizer (Multiplicative (ZMod 3))
      (linearFeatureScoreMap obs φ V ψ) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    have hg' := (mem_funcStabilizer_iff_forall.mp hg)
      (fun j : ZMod 3 ↦ if j = 0 then (1 : ℝ) else 0)
    have hψ_eq := congrArg Prod.snd hg'
    by_cases h0 : -Multiplicative.toAdd g = 0
    · exact Multiplicative.toAdd.injective (by simpa using neg_eq_zero.mp h0)
    · exfalso
      have hbad : (0 : ℝ) = 1 := by
        simp [linearFeatureScoreMap_apply, V, ψ, smul_shiftZMod_apply, h0] at hψ_eq
      norm_num at hbad
  have horb_card : (funcOrbit (Multiplicative (ZMod 3))
      (linearFeatureScoreMap obs φ V ψ)).ncard = 3 := by
    rw [ncard_funcOrbit_eq_div, hstab_bot, Subgroup.card_bot, Nat.div_one,
      Fintype.card_multiplicative, ZMod.card]
  have hact : ∀ i : Fin 3, AEMeasurable (fun z : ZMod 3 → ℝ ↦ g_rep i • z) P := fun i ↦
    (measurable_smul_shiftZMod (g_rep i)).aemeasurable
  have hdist : IsDistInvariant (fun (g : Multiplicative (ZMod 3)) (z : ZMod 3 → ℝ) ↦ g • z) P :=
    isDistInvariant_pi_shiftZMod 3 ν
  have hφ_bdd : IsBoundedFeatureMap φ 1 1 :=
    ⟨one_pos, one_pos, fun _ ↦ by rw [he₀_norm]⟩
  have hfe0 : ZMod.finEquiv 3 0 = (0 : ZMod 3) := map_zero _
  have hfe1 : ZMod.finEquiv 3 1 = (1 : ZMod 3) := map_one _
  have hfe2 : ZMod.finEquiv 3 2 = (2 : ZMod 3) := by
    rw [show (2 : Fin 3) = 1 + 1 from rfl, map_add, map_one]
    decide
  have hshift0 : ∀ z : ZMod 3 → ℝ, (g_rep 0 • z) 0 = z 0 := fun z ↦ by
    change z ((0 : ZMod 3) - Multiplicative.toAdd
      (Multiplicative.ofAdd (ZMod.finEquiv 3 0))) = z 0
    rw [toAdd_ofAdd, hfe0, sub_zero]
  have hshift1_0 : ∀ z : ZMod 3 → ℝ, (g_rep 1 • z) 0 = z 2 := fun z ↦ by
    change z ((0 : ZMod 3) - Multiplicative.toAdd
      (Multiplicative.ofAdd (ZMod.finEquiv 3 1))) = z 2
    rw [toAdd_ofAdd, hfe1, show (0 : ZMod 3) - 1 = 2 by decide]
  have hshift2_0 : ∀ z : ZMod 3 → ℝ, (g_rep 2 • z) 0 = z 1 := fun z ↦ by
    change z ((0 : ZMod 3) - Multiplicative.toAdd
      (Multiplicative.ofAdd (ZMod.finEquiv 3 2))) = z 1
    rw [toAdd_ofAdd, hfe2, show (0 : ZMod 3) - 2 = 1 by decide]
  have hθ_inv : ∀ (i : Fin 3) (z : ZMod 3 → ℝ), θ_hat (g_rep i • z) = θ_hat z := by
    intro i z
    dsimp [θ_hat]
    congr 1
    fin_cases i <;> dsimp
    · have hg0 : g_rep 0 • z = z := by
        ext j
        change z (j - Multiplicative.toAdd (Multiplicative.ofAdd (ZMod.finEquiv 3 0))) = z j
        rw [toAdd_ofAdd, hfe0, sub_zero]
      rw [hg0]
    · have hz0 : (g_rep 1 • z) 0 = z 2 := hshift1_0 z
      have hz1 : (g_rep 1 • z) 1 = z 0 := by
        change z ((1 : ZMod 3) - Multiplicative.toAdd
          (Multiplicative.ofAdd (ZMod.finEquiv 3 1))) = z 0
        rw [toAdd_ofAdd, hfe1, sub_self]
      have hz2 : (g_rep 1 • z) 2 = z 1 := by
        change z ((2 : ZMod 3) - Multiplicative.toAdd
          (Multiplicative.ofAdd (ZMod.finEquiv 3 1))) = z 1
        rw [toAdd_ofAdd, hfe1, show (2 : ZMod 3) - 1 = 1 by decide]
      rw [hz0, hz1, hz2, med3_cyclic, med3_cyclic]
    · have hz0 : (g_rep 2 • z) 0 = z 1 := hshift2_0 z
      have hz1 : (g_rep 2 • z) 1 = z 2 := by
        change z ((1 : ZMod 3) - Multiplicative.toAdd
          (Multiplicative.ofAdd (ZMod.finEquiv 3 2))) = z 2
        rw [toAdd_ofAdd, hfe2, show (1 : ZMod 3) - 2 = 2 by decide]
      have hz2 : (g_rep 2 • z) 2 = z 0 := by
        change z ((2 : ZMod 3) - Multiplicative.toAdd
          (Multiplicative.ofAdd (ZMod.finEquiv 3 2))) = z 0
        rw [toAdd_ofAdd, hfe2, sub_self]
      rw [hz0, hz1, hz2, med3_cyclic]
  have hopt : ∀ (z : ZMod 3 → ℝ) (θ' : EuclideanSpace ℝ (Fin 1)),
      ∑ i : Fin 3, pinballLoss (1 / 2) ⟪θ_hat z, φ (obs (g_rep i • z))⟫_ℝ
          (ψ (V (g_rep i • z))) ≤
        ∑ i : Fin 3, pinballLoss (1 / 2) ⟪θ', φ (obs (g_rep i • z))⟫_ℝ
          (ψ (V (g_rep i • z))) := by
    intro z θ'
    have hinner_hat : ⟪θ_hat z, e₀⟫_ℝ = med3 (z 0) (z 1) (z 2) := by
      dsimp [θ_hat]; rw [real_inner_smul_left, he₀_inner, mul_one]
    have hs0 : ψ (V (g_rep 0 • z)) = z 0 := hshift0 z
    have hs1 : ψ (V (g_rep 1 • z)) = z 2 := hshift1_0 z
    have hs2 : ψ (V (g_rep 2 • z)) = z 1 := hshift2_0 z
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    change pinballLoss (1 / 2) ⟪θ_hat z, e₀⟫_ℝ (ψ (V (g_rep 0 • z))) +
        pinballLoss (1 / 2) ⟪θ_hat z, e₀⟫_ℝ (ψ (V (g_rep 1 • z))) +
        pinballLoss (1 / 2) ⟪θ_hat z, e₀⟫_ℝ (ψ (V (g_rep 2 • z))) ≤
      pinballLoss (1 / 2) ⟪θ', e₀⟫_ℝ (ψ (V (g_rep 0 • z))) +
        pinballLoss (1 / 2) ⟪θ', e₀⟫_ℝ (ψ (V (g_rep 1 • z))) +
        pinballLoss (1 / 2) ⟪θ', e₀⟫_ℝ (ψ (V (g_rep 2 • z)))
    rw [hinner_hat, hs0, hs1, hs2]
    have hm := med3_isMin (z 0) (z 1) (z 2) ⟪θ', e₀⟫_ℝ
    linarith
  have hΦ_eq : linearCosetFeatures obs φ g_rep = fun _ _ ↦ e₀ := rfl
  have hΦ_meas : AEMeasurable (linearCosetFeatures obs φ g_rep) P := by
    rw [hΦ_eq]; exact measurable_const.aemeasurable
  have hΨ_meas : AEMeasurable (linearCosetScores V ψ g_rep) P := by
    refine aemeasurable_pi_iff.mpr fun i ↦ ?_
    exact ((measurable_pi_apply 0).comp (measurable_smul_shiftZMod (g_rep i))).aemeasurable
  have hindep : linearCosetFeatures obs φ g_rep ⟂ᵢ[P] linearCosetScores V ψ g_rep := by
    rw [hΦ_eq]; exact indepFun_const_left _ _
  let e_neg : ZMod 3 ≃ Fin 3 :=
    (Equiv.neg (ZMod 3)).trans (ZMod.finEquiv 3).toEquiv.symm
  have he_neg_symm : ∀ i : Fin 3, e_neg.symm i = -(ZMod.finEquiv 3 i) := fun _ ↦ rfl
  have hΨ_equiv : linearCosetScores V ψ g_rep =
      MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) e_neg := by
    ext z i
    rw [linearCosetScores_apply]
    change z (0 - Multiplicative.toAdd (Multiplicative.ofAdd (ZMod.finEquiv 3 i))) =
      (Equiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) e_neg) z i
    rw [toAdd_ofAdd, zero_sub, Equiv.piCongrLeft_apply]
    simp [he_neg_symm i]
  have hac_scores : Measure.map (linearCosetScores V ψ g_rep) P ≪ MeasureTheory.volume := by
    rw [hΨ_equiv, Measure.pi_map_piCongrLeft e_neg (fun _ : Fin 3 ↦ ν), volume_pi]
    exact Measure.AbsolutelyContinuous.pi fun _ ↦ Measure.absolutelyContinuous_restrict
  have hmap_prod :
      P.map (fun z ↦ (linearCosetFeatures obs φ g_rep z, linearCosetScores V ψ g_rep z)) =
        (P.map (linearCosetFeatures obs φ g_rep)) ⊗ₘ
          Kernel.const (Fin 3 → EuclideanSpace ℝ (Fin 1))
            (P.map (linearCosetScores V ψ g_rep)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hΦ_meas hΨ_meas).mp hindep, Measure.compProd_const]
  have hcond : ∀ᵐ M ∂(P.map (linearCosetFeatures obs φ g_rep)),
      ProbabilityTheory.condDistrib (linearCosetScores V ψ g_rep)
        (linearCosetFeatures obs φ g_rep) P M ≪ MeasureTheory.volume := by
    have hcd := ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd hΦ_meas hΨ_meas hmap_prod
    filter_upwards [hcd] with M hM
    rw [hM, Kernel.const_apply]
    exact hac_scores
  have hθ_test_norm : ‖θ_test‖ ≤ 1 := by rw [he₀_norm]
  have hmed_meas : Measurable (fun z : ZMod 3 → ℝ ↦ med3 (z 0) (z 1) (z 2)) := by
    have hm0 : Measurable (fun z : ZMod 3 → ℝ ↦ z 0) := measurable_pi_apply 0
    have hm1 : Measurable (fun z : ZMod 3 → ℝ ↦ z 1) := measurable_pi_apply 1
    have hm2 : Measurable (fun z : ZMod 3 → ℝ ↦ z 2) := measurable_pi_apply 2
    exact (((hm0.add hm1).add hm2).sub ((hm0.min hm1).min hm2)).sub ((hm0.max hm1).max hm2)
  have hcov_meas : MeasurableSet (covSet obs (linearCSymmpiSet obs φ V ψ θ_hat)) := by
    have heq : covSet obs (linearCSymmpiSet obs φ V ψ θ_hat) =
        {z : ZMod 3 → ℝ | z 0 ≤ med3 (z 0) (z 1) (z 2)} := by
      ext z
      rw [mem_covSet_linearCSymmpiSet_iff]
      simp [V, ψ, obs, φ, θ_hat, real_inner_smul_left, he₀_norm]
    rw [heq]
    exact measurableSet_le (measurable_pi_apply 0) hmed_meas
  have hint : Integrable (fun z : ZMod 3 → ℝ ↦ linearFunc φ θ_test (obs z) *
      (covIndicator obs (linearCSymmpiSet obs φ V ψ θ_hat) z - (1 - 1 / 2))) P := by
    have h1 : (fun z : ZMod 3 → ℝ ↦ linearFunc φ θ_test (obs z) *
        (covIndicator obs (linearCSymmpiSet obs φ V ψ θ_hat) z - (1 - 1 / 2))) =
        fun z : ZMod 3 → ℝ ↦ covIndicator obs (linearCSymmpiSet obs φ V ψ θ_hat) z -
          (1 - 1 / 2) := by
      ext z; simp [linearFunc_apply, obs, φ, θ_test, he₀_norm]
    rw [h1]
    simp_rw [covIndicator_apply]
    exact ((integrable_const (1 : ℝ)).indicator hcov_meas).sub (integrable_const _)
  have hbound := linearCSymmpi_near_conditional_coverage_of_indep P (by decide) obs φ V ψ g_rep
    hact hdist hφ_bdd θ_hat hθ_inv hopt hΦ_meas hΨ_meas hindep hac_scores hθ_test_norm hint
  exact ⟨Multiplicative (ZMod 3), ZMod 3 → ℝ, Unit, ZMod 3 → ℝ,
    inferInstance, inferInstance, inferInstance, inferInstance, P, inferInstance,
    1, 3, obs, φ, V, ψ, g_rep, 1, 1, 1 / 2, θ_hat, θ_test,
    by decide, by decide, hact_nontriv, hθ_nontriv, horb_card, hact, hdist, hφ_bdd,
    hθ_inv, hopt, hΦ_meas, hΨ_meas, hcond, hθ_test_norm, hint, hbound⟩

end Papers.arxiv_2605_17934
