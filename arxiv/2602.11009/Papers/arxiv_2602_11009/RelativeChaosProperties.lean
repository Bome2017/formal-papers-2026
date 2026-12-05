module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Nafia, Aziz El Ghazouani, M'hamed
   El Omari, "Relative Chaos for $C_0$-Semigroups Beyond Topological Notions", arXiv:2602.11009,
   https://arxiv.org/abs/2602.11009v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2602_11009.Defs
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.Generation.HilleYosida.Generation
public import TauCeti.Analysis.Semigroups.GrowthBound

import PaperLib.Analysis.Semigroups.Duhamel
import PaperLib.Dynamics.LinearDynamics.Chaos.GodefroyShapiro
import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Semigroups.Complexification
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative

/-!
# Preliminaries, Deviation Bounds, Invariances, Dimension Obstruction, and Perturbations

This module formalizes the semigroup preliminaries, equilibrium characterizations, deviation
estimates, invariance properties, finite-dimensional obstruction, infinite-dimensional realization,
and bounded-perturbation analysis for relative chaos of strongly continuous semigroups.

## Main declarations

- `Papers.arxiv_2602_11009.hille_yosida_generation_iff`,
  `Papers.arxiv_2602_11009.hille_yosida_generation_exists_iff`,
  `Papers.arxiv_2602_11009.exists_semigroup_growth_bound`: Hille--Yosida generation
  characterization and existence of exponential growth bounds for $C_0$-semigroups.
- `Papers.arxiv_2602_11009.equilibrium_fixedpoint_iff`: equivalence between invariant reference
  trajectories in the generator domain and zeros of the generator.
- `Papers.arxiv_2602_11009.deviation_eq_norm_realOperator_sub`,
  `Papers.arxiv_2602_11009.deviation_le_opNorm_mul`,
  `Papers.arxiv_2602_11009.deviation_le_growth_bound`,
  `Papers.arxiv_2602_11009.continuousOn_deviation`: linearity reduction, operator-norm and
  growth-bound estimates, and continuity of the deviation function on $[0, \infty)$.
- `Papers.arxiv_2602_11009.isRelativelyChaoticTrajectory_translation_iff`,
  `Papers.arxiv_2602_11009.not_isRelativelyChaoticTrajectory_of_exp_decay`,
  `Papers.arxiv_2602_11009.isRelativelyChaoticTrajectory_timeShift`,
  `Papers.arxiv_2602_11009.isRelativelyChaoticTrajectory_smul`,
  `Papers.arxiv_2602_11009.isRelativelyChaoticTrajectory_complex_smul`,
  `Papers.arxiv_2602_11009.isRelativelyChaoticTrajectory_iff_norm_values`: translation
  reduction, absence under uniform exponential stability, forward time-shift invariance, real
  and complex nonzero scaling invariance, and invariance under norm-preserving conjugacies.
- `Papers.arxiv_2602_11009.not_exists_relativelyChaoticTrajectory_of_finiteDimensional`,
  `Papers.arxiv_2602_11009.exists_relativelyChaoticSemigroup_infiniteDimensional`: absence of
  relatively chaotic trajectories on finite-dimensional spaces and explicit realization via the
  unweighted backward-shift semigroup on $\ell^1(\mathbb{N}, \mathbb{R})$.
- `Papers.arxiv_2602_11009.erratum_boundedPert_counterexample`,
  `Papers.arxiv_2602_11009.realOperator_duhamel_of_generator_eq_vadd`,
  `Papers.arxiv_2602_11009.isRelativelyChaoticTrajectory_boundedPert_repaired`: counterexample to
  unconditional persistence under bounded perturbations, Duhamel's variation-of-constants
  formula, and repaired persistence criteria along common return sequences.

## Source correspondence

- `Chaos_relative_Beyond_topolo.tex` (`arXiv:2602.11009v1`):
  - Section 2 (`sec:preliminaries`): Hille--Yosida theorem and `prop:growth_bound`.
  - Section 4.2: `lem:equilibrium_fixedpoint`, `prop:deviation_linear_reduction`,
    `lem:deviation_bound`, `prop:deviation_continuity`.
  - Section 4.3: `lem:translation`, `lem:noexpstable`.
  - Section 4.4: `lem:timeshift`, `lem:scaling`, `lem:boundedpert`, `prop:normbased`,
    `thm:finite`, `thm:infinite`.

## Formalization Notes

- `lem:boundedpert` in `arXiv:2602.11009v1` claims that if $x$ is an irregular vector for the
  unperturbed $C_0$-semigroup $T$ and $\limsup_{t \to \infty} \|S(t) x\| = +\infty$ for the
  perturbed $C_0$-semigroup $S$ generated by $A + B$ ($B \in \mathcal{L}(X)$), then $x$ is
  relatively chaotic for $S$. This fails even for $B = 2 I$: on $\ell^1(\mathbb{N}, \mathbb{R})$
  with the backward-shift semigroup $T$, any irregular vector $x$ is nonzero and satisfies
  $\|S(t) x\| = e^{2t} \|T(t) x\| \ge e^t \|x\| \to +\infty$, so $\liminf_{t \to \infty}
  \|S(t) x\| = +\infty \ne 0$ (`erratum_boundedPert_counterexample`). Requiring in addition a
  vanishing joint $\liminf$ of $\|T(t) x\|$ and the Duhamel integral remainder (or convergence of
  the Duhamel remainder to $0$) yields the repaired statement
  (`isRelativelyChaoticTrajectory_boundedPert_repaired`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2602_11009

open TauCeti.Semigroups

/-! ### Section 2: Semigroup Preliminaries -/

section Preliminaries

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Hille--Yosida generation theorem**: on a real Banach space `X`, an unbounded linear
operator `A` generates a $C_0$-semigroup with growth bound `(ω, M)` if and only if `1 ≤ M`,
`A.domain` is dense in `X`, `(ω, ∞)` lies in the resolvent set of `A`, and every resolvent
power satisfies `‖R(λ, A) ^ n‖ ≤ M / (λ - ω) ^ n`. -/
theorem hille_yosida_generation_iff (A : X →ₗ.[ℝ] X) (M ω : ℝ) :
    (∃ S : StronglyContinuousSemigroup X, S.generator = A ∧ S.HasGrowthBound ω M) ↔
      1 ≤ M ∧ Dense (A.domain : Set X) ∧
        (∀ lambda : ℝ, ω < lambda → lambda ∈ LinearPMap.resolventSet A) ∧
        ∀ n : ℕ, 1 ≤ n → ∀ lambda : ℝ, ω < lambda →
          ‖LinearPMap.resolvent A lambda ^ n‖ ≤ M / (lambda - ω) ^ n :=
  TauCeti.Semigroups.hilleYosida_generation_iff A M ω

/-- Existential form of the Hille--Yosida generation theorem: `A` generates a $C_0$-semigroup on
`X` if and only if there exist `M ≥ 1` and `ω : ℝ` satisfying the Hille--Yosida resolvent
conditions. -/
theorem hille_yosida_generation_exists_iff (A : X →ₗ.[ℝ] X) :
    (∃ S : StronglyContinuousSemigroup X, S.generator = A) ↔
      ∃ M ≥ 1, ∃ ω : ℝ, Dense (A.domain : Set X) ∧
        (∀ lambda : ℝ, ω < lambda → lambda ∈ LinearPMap.resolventSet A) ∧
        ∀ n : ℕ, 1 ≤ n → ∀ lambda : ℝ, ω < lambda →
          ‖LinearPMap.resolvent A lambda ^ n‖ ≤ M / (lambda - ω) ^ n := by
  constructor
  · rintro ⟨S, rfl⟩
    obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
    obtain ⟨hM, hdense, hres, hpow⟩ :=
      (TauCeti.Semigroups.hilleYosida_generation_iff S.generator M ω).mp ⟨S, rfl, hb⟩
    exact ⟨M, hM, ω, hdense, hres, hpow⟩
  · rintro ⟨M, hM, ω, hdense, hres, hpow⟩
    obtain ⟨S, hgen, _⟩ :=
      (TauCeti.Semigroups.hilleYosida_generation_iff A M ω).mpr ⟨hM, hdense, hres, hpow⟩
    exact ⟨S, hgen⟩

/-- Every $C_0$-semigroup `S` on a Banach space `X` admits constants `M ≥ 1` and `ω : ℝ` such that
`‖S.realOperator t‖ ≤ M * Real.exp (ω * t)` for all `t ≥ 0`. -/
theorem exists_semigroup_growth_bound (S : StronglyContinuousSemigroup X) :
    ∃ M ≥ 1, ∃ ω : ℝ, S.HasGrowthBound ω M := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  exact ⟨M, hb.one_le, ω, hb⟩

end Preliminaries

/-! ### Equilibria and Deviation Properties -/

section DeviationProperties

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A vector `uRef` in the generator domain of a $C_0$-semigroup `S` generates an invariant
reference trajectory if and only if `S.generator uRef = 0`. -/
theorem equilibrium_fixedpoint_iff [CompleteSpace X] (S : StronglyContinuousSemigroup X)
    (uRef : X) (huRef : uRef ∈ S.domain) :
    IsReferenceTrajectory S uRef ↔
      S.generator ⟨uRef, by simpa [S.generator_domain] using huRef⟩ = 0 := by
  constructor
  · intro href
    refine S.generator_eq_of_tendsto huRef ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [href t (le_of_lt ht), sub_self, smul_zero]
  · intro hgen t ht
    have hderiv : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun r : ℝ ↦ S.realOperator r uRef) 0 (Set.Ici 0) s := by
      intro s hs
      have hs_deriv := S.realOperator_hasDerivWithinAt_Ici ⟨uRef, huRef⟩ hs
      have hcomm : S.generator ⟨S.realOperator s uRef,
          by rw [S.generator_domain]; exact S.realOperator_mem_domain huRef⟩ = 0 := by
        rw [S.realOperator_generator_map ⟨uRef, huRef⟩]
        convert map_zero (S.realOperator s) using 2
      exact hcomm ▸ hs_deriv
    have hconst : S.realOperator t uRef = S.realOperator 0 uRef :=
      (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
        (fun s hs ↦ (hderiv s hs).differentiableWithinAt)
        (fun s hs ↦ by
          rw [(hderiv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs)]
          simp)
        ht self_mem_Ici
    simpa [S.realOperator_zero_apply] using hconst

/-- By linearity of `S`, the deviation between trajectories issued from `u₀` and `uRef` equals
`‖S.realOperator t (u₀ - uRef)‖`. -/
theorem deviation_eq_norm_realOperator_sub (S : StronglyContinuousSemigroup X)
    (u₀ uRef : X) (t : ℝ) :
    deviation S u₀ uRef t = ‖S.realOperator t (u₀ - uRef)‖ := by
  rw [deviation_def, (S.realOperator t).map_sub]

/-- At any time `t`, the deviation is bounded by `‖S.realOperator t‖ * ‖u₀ - uRef‖`. -/
theorem deviation_le_opNorm_mul (S : StronglyContinuousSemigroup X)
    (u₀ uRef : X) (t : ℝ) :
    deviation S u₀ uRef t ≤ ‖S.realOperator t‖ * ‖u₀ - uRef‖ := by
  rw [deviation_eq_norm_realOperator_sub]
  exact (S.realOperator t).le_opNorm (u₀ - uRef)

/-- Under an exponential growth bound `(ω, M)`, the deviation satisfies
`deviation S u₀ uRef t ≤ M * Real.exp (ω * t) * ‖u₀ - uRef‖` for all `t ≥ 0`. -/
theorem deviation_le_growth_bound (S : StronglyContinuousSemigroup X) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (u₀ uRef : X) {t : ℝ} (ht : 0 ≤ t) :
    deviation S u₀ uRef t ≤ M * Real.exp (ω * t) * ‖u₀ - uRef‖ :=
  (deviation_le_opNorm_mul S u₀ uRef t).trans
    (mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg _))

/-- For fixed initial data `u₀, uRef` in a Banach space, `t ↦ deviation S u₀ uRef t` is
continuous on `[0, ∞)`. -/
theorem continuousOn_deviation [CompleteSpace X] (S : StronglyContinuousSemigroup X)
    (u₀ uRef : X) :
    ContinuousOn (deviation S u₀ uRef) (Set.Ici 0) := by
  have heq : deviation S u₀ uRef = fun t ↦ ‖S.realOperator t (u₀ - uRef)‖ :=
    funext (deviation_eq_norm_realOperator_sub S u₀ uRef)
  rw [heq]
  exact (S.realOperator_continuousOn_Ici (u₀ - uRef)).norm

end DeviationProperties

/-! ### Invariances and Exponential Stability Obstruction -/

section Invariances

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Translation reduction: relative to an invariant reference trajectory `uRef`, the trajectory
from `u₀` is relatively chaotic if and only if the trajectory from `u₀ - uRef` is relatively
chaotic relative to `0`. -/
theorem isRelativelyChaoticTrajectory_translation_iff (S : StronglyContinuousSemigroup X)
    {u₀ uRef : X} (href : IsReferenceTrajectory S uRef) :
    IsRelativelyChaoticTrajectory S u₀ uRef ↔ IsRelativelyChaoticTrajectory S (u₀ - uRef) 0 := by
  have hev : (fun t : ℝ ↦ (deviation S u₀ uRef t : EReal)) =ᶠ[Filter.atTop]
      fun t : ℝ ↦ (deviation S (u₀ - uRef) 0 t : EReal) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    rw [deviation_zero_right, ← deviation_eq_norm_realOperator_sub,
      deviation_eq_norm_sub_of_isReferenceTrajectory href u₀ ht]
  simp only [isRelativelyChaoticTrajectory_iff, Filter.liminf_congr hev, Filter.limsup_congr hev]

/-- No trajectory of a uniformly exponentially stable $C_0$-semigroup can be relatively chaotic
with respect to any reference state. -/
theorem not_isRelativelyChaoticTrajectory_of_exp_decay (S : StronglyContinuousSemigroup X)
    (hstab : ∃ M ≥ 1, ∃ ω > 0, S.HasGrowthBound (-ω) M) (u₀ uRef : X) :
    ¬ IsRelativelyChaoticTrajectory S u₀ uRef := by
  obtain ⟨M, _, ω, hω, hb⟩ := hstab
  intro hchaos
  obtain ⟨_, hsup⟩ := (isRelativelyChaoticTrajectory_iff_forall_exists S u₀ uRef).mp hchaos
  obtain ⟨t, ht, hgt⟩ := hsup (M * ‖u₀ - uRef‖) 0
  have hle : deviation S u₀ uRef t ≤ M * ‖u₀ - uRef‖ := by
    have h1 := deviation_le_growth_bound S hb u₀ uRef ht
    have hexp : Real.exp (-ω * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hM0 : 0 ≤ M := le_trans zero_le_one hb.one_le
    calc
      deviation S u₀ uRef t ≤ M * Real.exp (-ω * t) * ‖u₀ - uRef‖ := h1
      _ ≤ M * 1 * ‖u₀ - uRef‖ := by gcongr
      _ = M * ‖u₀ - uRef‖ := by ring
  linarith

/-- Forward time-shift invariance: if `uRef` is a reference trajectory and the orbit of `u₀` is
chaotic relative to `uRef`, then for every `τ ≥ 0` the shifted orbit starting at
`S.realOperator τ u₀` is also chaotic relative to `uRef`. -/
theorem isRelativelyChaoticTrajectory_timeShift (S : StronglyContinuousSemigroup X)
    {u₀ uRef : X} (href : IsReferenceTrajectory S uRef) {τ : ℝ} (hτ : 0 ≤ τ)
    (hchaos : IsRelativelyChaoticTrajectory S u₀ uRef) :
    IsRelativelyChaoticTrajectory S (S.realOperator τ u₀) uRef := by
  rw [isRelativelyChaoticTrajectory_iff_forall_exists] at hchaos ⊢
  obtain ⟨hinf, hsup⟩ := hchaos
  have hdev : ∀ t : ℝ, 0 ≤ t →
      deviation S (S.realOperator τ u₀) uRef t = deviation S u₀ uRef (t + τ) := by
    intro t ht
    rw [deviation_def, deviation_def, ← S.realOperator_add_apply t τ ht hτ,
      href t ht, href (t + τ) (add_nonneg ht hτ)]
  refine ⟨fun ε hε T ↦ ?_, fun R T ↦ ?_⟩
  · obtain ⟨s, hs, hlt⟩ := hinf ε hε (max T 0 + τ)
    have ht0 : 0 ≤ s - τ := by linarith [le_max_right T 0]
    refine ⟨s - τ, by linarith [le_max_left T 0], ?_⟩
    rw [hdev (s - τ) ht0, sub_add_cancel]
    exact hlt
  · obtain ⟨s, hs, hgt⟩ := hsup R (max T 0 + τ)
    have ht0 : 0 ≤ s - τ := by linarith [le_max_right T 0]
    refine ⟨s - τ, by linarith [le_max_left T 0], ?_⟩
    rw [hdev (s - τ) ht0, sub_add_cancel]
    exact hgt

/-- Real nonzero scaling invariance of relatively chaotic trajectories. -/
theorem isRelativelyChaoticTrajectory_smul (S : StronglyContinuousSemigroup X)
    {c : ℝ} (hc : c ≠ 0) {u₀ uRef : X}
    (hchaos : IsRelativelyChaoticTrajectory S u₀ uRef) :
    IsRelativelyChaoticTrajectory S (c • u₀) (c • uRef) := by
  rw [isRelativelyChaoticTrajectory_iff_forall_exists] at hchaos ⊢
  obtain ⟨hinf, hsup⟩ := hchaos
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hdev : ∀ t : ℝ, deviation S (c • u₀) (c • uRef) t = |c| * deviation S u₀ uRef t := by
    intro t
    rw [deviation_def, deviation_def, ← (S.realOperator t).map_sub, ← smul_sub,
      (S.realOperator t).map_smul, norm_smul, Real.norm_eq_abs, (S.realOperator t).map_sub]
  refine ⟨fun ε hε T ↦ ?_, fun R T ↦ ?_⟩
  · obtain ⟨t, ht, hlt⟩ := hinf (ε / |c|) (div_pos hε hc_pos) T
    refine ⟨t, ht, ?_⟩
    rw [hdev t]
    exact (lt_div_iff₀' hc_pos).mp hlt
  · obtain ⟨t, ht, hgt⟩ := hsup (R / |c|) T
    refine ⟨t, ht, ?_⟩
    rw [hdev t]
    exact (div_lt_iff₀' hc_pos).mp hgt

/-- Complex nonzero scaling invariance of relatively chaotic trajectories for a complex-linear
$C_0$-semigroup. -/
theorem isRelativelyChaoticTrajectory_complex_smul {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] (S : StronglyContinuousSemigroup Y)
    (hS : S.IsComplexLinear) {c : ℂ} (hc : c ≠ 0) {u₀ uRef : Y}
    (hchaos : IsRelativelyChaoticTrajectory S u₀ uRef) :
    IsRelativelyChaoticTrajectory S (c • u₀) (c • uRef) := by
  rw [isRelativelyChaoticTrajectory_iff_forall_exists] at hchaos ⊢
  obtain ⟨hinf, hsup⟩ := hchaos
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hdev : ∀ t : ℝ, deviation S (c • u₀) (c • uRef) t = ‖c‖ * deviation S u₀ uRef t := by
    intro t
    rw [deviation_def, deviation_def, ← (S.realOperator t).map_sub, ← smul_sub,
      hS.realOperator_map_smul t c (u₀ - uRef), norm_smul, (S.realOperator t).map_sub]
  refine ⟨fun ε hε T ↦ ?_, fun R T ↦ ?_⟩
  · obtain ⟨t, ht, hlt⟩ := hinf (ε / ‖c‖) (div_pos hε hc_pos) T
    refine ⟨t, ht, ?_⟩
    rw [hdev t]
    exact (lt_div_iff₀' hc_pos).mp hlt
  · obtain ⟨t, ht, hgt⟩ := hsup (R / ‖c‖) T
    refine ⟨t, ht, ?_⟩
    rw [hdev t]
    exact (div_lt_iff₀' hc_pos).mp hgt

/-- Invariance of relative chaos under any norm-preserving linear conjugacy between $C_0$-semigroups
(and in particular under changing the ambient topology while keeping the norm fixed). -/
theorem isRelativelyChaoticTrajectory_iff_norm_values {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : StronglyContinuousSemigroup X) (T : StronglyContinuousSemigroup Y)
    (e : X →ₗᵢ[ℝ] Y) (hconj : ∀ (t : ℝ≥0) (x : X), T t (e x) = e (S t x))
    (u₀ uRef : X) :
    IsRelativelyChaoticTrajectory T (e u₀) (e uRef) ↔
      IsRelativelyChaoticTrajectory S u₀ uRef := by
  have hdev : ∀ t : ℝ, deviation T (e u₀) (e uRef) t = deviation S u₀ uRef t := by
    intro t
    rw [deviation_def, deviation_def, T.realOperator_def, S.realOperator_def,
      hconj t.toNNReal u₀, hconj t.toNNReal uRef, ← e.map_sub, e.norm_map]
  simp only [isRelativelyChaoticTrajectory_iff, hdev]

/-- General norm-value invariance: any two trajectories (possibly for different semigroups or
topologies) with identical deviation norms on `[0, ∞)` have equivalent relative chaos. -/
theorem isRelativelyChaoticTrajectory_congr_norm {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : StronglyContinuousSemigroup X) (T : StronglyContinuousSemigroup Y)
    {u₀ uRef : X} {v₀ vRef : Y}
    (hnorm : ∀ t : ℝ, 0 ≤ t →
      ‖T.realOperator t v₀ - T.realOperator t vRef‖ =
        ‖S.realOperator t u₀ - S.realOperator t uRef‖) :
    IsRelativelyChaoticTrajectory T v₀ vRef ↔ IsRelativelyChaoticTrajectory S u₀ uRef := by
  have hev : (fun t : ℝ ↦ (deviation T v₀ vRef t : EReal)) =ᶠ[Filter.atTop]
      fun t : ℝ ↦ (deviation S u₀ uRef t : EReal) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    rw [deviation_def, deviation_def, hnorm t ht]
  simp only [isRelativelyChaoticTrajectory_iff, Filter.liminf_congr hev, Filter.limsup_congr hev]

/-- Changing the normed-space topology on the same vector space `W` without altering the norm
leaves relative chaos unchanged. -/
theorem isRelativelyChaoticTrajectory_topology_independent {W : Type*}
    (inst₁ : NormedAddCommGroup W) (instS₁ : @NormedSpace ℝ W _ inst₁.toSeminormedAddCommGroup)
    (inst₂ : NormedAddCommGroup W) (instS₂ : @NormedSpace ℝ W _ inst₂.toSeminormedAddCommGroup)
    (hadd : inst₂.toAddCommGroup = inst₁.toAddCommGroup)
    (hnorm : ∀ x : W, @norm W inst₂.toNorm x = @norm W inst₁.toNorm x)
    (S₁ : @StronglyContinuousSemigroup W inst₁ instS₁)
    (S₂ : @StronglyContinuousSemigroup W inst₂ instS₂)
    (hact : ∀ (t : ℝ≥0) (x : W), S₂ t x = S₁ t x) (u₀ uRef : W) :
    @IsRelativelyChaoticTrajectory W inst₂ instS₂ S₂ u₀ uRef ↔
      @IsRelativelyChaoticTrajectory W inst₁ instS₁ S₁ u₀ uRef := by
  refine @isRelativelyChaoticTrajectory_congr_norm (X := W) (Y := W) inst₁ instS₁ inst₂ instS₂
    S₁ S₂ u₀ uRef u₀ uRef fun t _ ↦ ?_
  have hsub : @HSub.hSub W W W (@instHSub W inst₂.toAddCommGroup.toSubNegMonoid.toSub) =
      @HSub.hSub W W W (@instHSub W inst₁.toAddCommGroup.toSubNegMonoid.toSub) :=
    congrArg (fun g : AddCommGroup W ↦ @HSub.hSub W W W (@instHSub W g.toSubNegMonoid.toSub)) hadd
  rw [@StronglyContinuousSemigroup.realOperator_def W inst₂ instS₂ S₂ t,
    @StronglyContinuousSemigroup.realOperator_def W inst₁ instS₁ S₁ t, hact, hact, hsub, hnorm]

end Invariances

/-! ### Finite-Dimensional Obstruction -/

section FiniteDimensionalObstruction

private lemma clm_sub_smul_pow_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (B : Y →L[ℂ] Y) (μ : ℂ) (k : ℕ) (v : Y) :
    ((B - μ • ContinuousLinearMap.id ℂ Y) ^ k) v =
      ((B.toLinearMap - μ • (1 : Module.End ℂ Y)) ^ k) v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih]
    simp

private lemma exp_smul_nilpotent_eq_sum {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] (N : Y →L[ℂ] Y) {v : Y} {M : ℕ} (hv : (N ^ M) v = 0) (t : ℂ) :
    NormedSpace.exp (t • N) v =
      ∑ k ∈ Finset.range M, ((Nat.factorial k : ℂ)⁻¹ * t ^ k) • (N ^ k) v := by
  have hpow : ∀ k : ℕ, M ≤ k → ((t • N) ^ k) v = 0 := by
    intro k hk
    rw [smul_pow, smul_apply, show k = (k - M) + M by omega, pow_add N (k - M) M,
      mul_apply_eq_comp, hv, map_zero, smul_zero]
  have hsum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • N)).mapL
    (ContinuousLinearMap.apply ℂ Y v)
  simp only [ContinuousLinearMap.apply_apply, smul_apply] at hsum
  have htsum : NormedSpace.exp (t • N) v =
      ∑' k : ℕ, ((Nat.factorial k : ℂ)⁻¹ * t ^ k) • (N ^ k) v := by
    rw [← hsum.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [smul_pow, smul_apply, smul_smul]
  rw [htsum]
  refine tsum_eq_sum fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  have hk0 : ((t • N) ^ k) v = 0 := hpow k hk
  rw [smul_pow, smul_apply] at hk0
  calc
    ((Nat.factorial k : ℂ)⁻¹ * t ^ k) • (N ^ k) v
        = (Nat.factorial k : ℂ)⁻¹ • (t ^ k • (N ^ k) v) := (smul_smul _ _ _).symm
    _ = (Nat.factorial k : ℂ)⁻¹ • (0 : Y) := by rw [hk0]
    _ = 0 := smul_zero _

private lemma exp_smul_add_nilpotent {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] (B : Y →L[ℂ] Y) (μ : ℂ) {v : Y} {M : ℕ}
    (hv : ((B - μ • ContinuousLinearMap.id ℂ Y) ^ M) v = 0) (t : ℂ) :
    NormedSpace.exp (t • B) v =
      ∑ k ∈ Finset.range M,
        (Complex.exp (t * μ) * ((Nat.factorial k : ℂ)⁻¹ * t ^ k)) •
          ((B - μ • ContinuousLinearMap.id ℂ Y) ^ k) v := by
  let +nondep : NormedAlgebra ℚ (Y →L[ℂ] Y) := .restrictScalars ℚ ℂ _
  set I : Y →L[ℂ] Y := ContinuousLinearMap.id ℂ Y
  set N : Y →L[ℂ] Y := B - μ • I
  have hB : t • B = (t * μ) • I + t • N := by
    ext y
    simp [I, N, smul_sub, smul_smul, mul_comm]
  have hcomm : Commute ((t * μ) • I) (t • N) := by
    have hI : Commute I N := by
      ext y
      simp [I, ContinuousLinearMap.mul_def]
    exact (hI.smul_left (t * μ)).smul_right t
  have hexpI : NormedSpace.exp ((t * μ) • I) = Complex.exp (t * μ) • I := by
    have h1 : (t * μ) • I = algebraMap ℂ (Y →L[ℂ] Y) (t * μ) := by
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
    rw [h1, ← NormedSpace.algebraMap_exp_comm (𝔸 := Y →L[ℂ] Y) (t * μ),
      ← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one]
    rfl
  rw [hB, NormedSpace.exp_add_of_commute hcomm, mul_apply_eq_comp, hexpI, smul_apply,
    ContinuousLinearMap.id_apply, exp_smul_nilpotent_eq_sum N hv t, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul]

private lemma tendsto_rpow_mul_exp_neg_atTop {a : ℝ} (ha : a < 0) (k : ℕ) :
    Filter.Tendsto (fun t : ℝ ↦ Real.exp (a * t) * t ^ k) Filter.atTop (nhds 0) := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have hcomp := h.comp (Filter.tendsto_id.const_mul_atTop (neg_pos.mpr ha))
  have heq : (fun t : ℝ ↦ Real.exp (a * t) * t ^ k) =
      fun t : ℝ ↦ (-a)⁻¹ ^ k * (((-a) * t) ^ k * Real.exp (-((-a) * t))) := by
    ext t
    have hne : -a ≠ 0 := (neg_pos.mpr ha).ne'
    rw [← mul_assoc, ← mul_pow, ← mul_assoc (-a)⁻¹, inv_mul_cancel₀ hne, one_mul,
      show -((-a) * t) = a * t by ring, mul_comm]
  rw [heq]
  simpa using hcomp.const_mul ((-a)⁻¹ ^ k)

private lemma bddAbove_on_Ici_of_tendsto {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (hlim : Filter.Tendsto f Filter.atTop (nhds 0)) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → |f t| ≤ C := by
  obtain ⟨T, hT⟩ :=
    Filter.eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max T 0)).exists_bound_of_continuousOn
    (hf.mono (Set.Icc_subset_Ici_self))
  refine ⟨max C₀ 1, fun t ht ↦ ?_⟩
  rcases le_total t (max T 0) with hle | hge
  · simpa [Real.norm_eq_abs] using (hC₀ t ⟨ht, hle⟩).trans (le_max_left C₀ 1)
  · have hball := hT t ((le_max_left T 0).trans hge)
    rw [Real.dist_0_eq_abs] at hball
    exact hball.le.trans (le_max_right C₀ 1)

private lemma finiteDimensional_complex_exp_dichotomy {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [FiniteDimensional ℂ Y] (B : Y →L[ℂ] Y) (z : Y) :
    (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • B) z‖ ≤ C) ∨
      Filter.Tendsto (fun t : ℝ ↦ ‖NormedSpace.exp ((t : ℂ) • B) z‖)
        Filter.atTop Filter.atTop := by
  classical
  have hcomp : CompleteSpace Y := FiniteDimensional.completeSpace ℂ Y
  let f : Module.End ℂ Y := B.toLinearMap
  have htop : z ∈ ⨆ μ : ℂ, f.maxGenEigenspace μ := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top f]
    trivial
  obtain ⟨m, hm_mem, hm_sum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp htop
  have hk_exists : ∀ μ : ℂ, ∃ k : ℕ, ((f - μ • (1 : Module.End ℂ Y)) ^ k) (m μ) = 0 :=
    fun μ ↦ (Module.End.mem_maxGenEigenspace f μ (m μ)).mp (hm_mem μ)
  choose k_of hk_spec using hk_exists
  let M : ℕ := m.support.sup k_of + 1
  have hm_nilp : ∀ μ ∈ m.support,
      ((B - μ • ContinuousLinearMap.id ℂ Y) ^ M) (m μ) = 0 := by
    intro μ hμ
    have hk_le : k_of μ ≤ M := (Finset.le_sup hμ).trans (Nat.le_succ _)
    rw [clm_sub_smul_pow_apply, show M = (M - k_of μ) + k_of μ by omega, pow_add,
      mul_apply_eq_comp, hk_spec μ, map_zero]
  let w : ℂ × ℕ → Y := fun p ↦
    ((Nat.factorial p.2 : ℂ)⁻¹) • (((B - p.1 • ContinuousLinearMap.id ℂ Y) ^ p.2) (m p.1))
  have hexp_z : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • B) z =
      ∑ p ∈ m.support ×ˢ Finset.range M,
        (Complex.exp ((t : ℂ) * p.1) * (t : ℂ) ^ p.2) • w p := by
    intro t
    have hz_eq : z = ∑ μ ∈ m.support, m μ := hm_sum.symm
    rw [hz_eq, map_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    rw [exp_smul_add_nilpotent B μ (hm_nilp μ hμ) (t : ℂ)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, mul_assoc, mul_comm ((t : ℂ) ^ k)]
  let P : Finset (ℂ × ℕ) := (m.support ×ˢ Finset.range M).filter (fun p ↦ w p ≠ 0)
  have hexp_P : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • B) z =
      ∑ p ∈ P, (Complex.exp ((t : ℂ) * p.1) * (t : ℂ) ^ p.2) • w p := by
    intro t
    rw [hexp_z t, ← Finset.sum_filter_add_sum_filter_not (m.support ×ˢ Finset.range M)
      (fun p ↦ w p ≠ 0)]
    have hzero : ∑ p ∈ (m.support ×ˢ Finset.range M).filter (fun p ↦ ¬ w p ≠ 0),
        (Complex.exp ((t : ℂ) * p.1) * (t : ℂ) ^ p.2) • w p = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hwp : w p = 0 := not_not.mp (Finset.mem_filter.mp hp).2
      rw [hwp, smul_zero]
    rw [hzero, add_zero]
  have hterm_norm : ∀ (p : ℂ × ℕ) {t : ℝ}, 0 ≤ t →
      ‖(Complex.exp ((t : ℂ) * p.1) * (t : ℂ) ^ p.2) • w p‖ =
        (Real.exp (p.1.re * t) * t ^ p.2) * ‖w p‖ := by
    intro p t ht
    have harg : (t : ℂ) * p.1 = ((p.1.re * t : ℝ) : ℂ) +
        Complex.I * ((p.1.im * t : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [mul_comm]
    rw [norm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht,
      harg, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  by_cases hgrow : ∃ p ∈ P, 0 < p.1.re ∨ (p.1.re = 0 ∧ 1 ≤ p.2)
  · right
    obtain ⟨p₀, hp₀, hp₀_grow⟩ := hgrow
    have hP_ne : P.Nonempty := ⟨p₀, hp₀⟩
    let α : ℝ := P.sup' hP_ne (fun p ↦ p.1.re)
    let P_α : Finset (ℂ × ℕ) := P.filter (fun p ↦ p.1.re = α)
    obtain ⟨p₁, hp₁P, hp₁_eq⟩ := Finset.exists_mem_eq_sup' hP_ne (fun p ↦ p.1.re)
    have hPα_ne : P_α.Nonempty := ⟨p₁, Finset.mem_filter.mpr ⟨hp₁P, hp₁_eq.symm⟩⟩
    let k₀ : ℕ := P_α.sup' hPα_ne (fun p ↦ p.2)
    obtain ⟨p₂, hp₂Pα, hp₂_eq⟩ := Finset.exists_mem_eq_sup' hPα_ne (fun p ↦ p.2)
    have hα_nonneg : 0 < α ∨ (α = 0 ∧ 1 ≤ k₀) := by
      have hp₀_le : p₀.1.re ≤ α := Finset.le_sup' (fun p ↦ p.1.re) hp₀
      rcases hp₀_grow with hpos | ⟨hzre, hkpos⟩
      · exact Or.inl (lt_of_lt_of_le hpos hp₀_le)
      · rw [hzre] at hp₀_le
        rcases eq_or_lt_of_le hp₀_le with hα0 | hαpos
        · right
          refine ⟨hα0.symm, ?_⟩
          have hp₀_mem : p₀ ∈ P_α := Finset.mem_filter.mpr ⟨hp₀, by rw [hzre, ← hα0]⟩
          exact hkpos.trans (Finset.le_sup' (fun p ↦ p.2) hp₀_mem)
        · exact Or.inl hαpos
    let S_max : Finset ℂ := (P_α.filter (fun p ↦ p.2 = k₀)).image Prod.fst
    have hS_max_mem : ∀ μ : ℂ, μ ∈ S_max ↔ (μ, k₀) ∈ P ∧ μ.re = α := by
      intro μ
      simp only [S_max, P_α, Finset.mem_image, Finset.mem_filter, Prod.exists]
      constructor
      · rintro ⟨a, b, ⟨⟨hab, ha⟩, rfl⟩, rfl⟩
        exact ⟨hab, ha⟩
      · rintro ⟨hmem, ha⟩
        exact ⟨μ, k₀, ⟨⟨hmem, ha⟩, rfl⟩, rfl⟩
    have hw_max_mem : ∀ μ : S_max, w (μ.1, k₀) ∈ f.maxGenEigenspace μ.1 := by
      rintro ⟨μ, hμ⟩
      obtain ⟨hmemP, _⟩ := (hS_max_mem μ).mp hμ
      have hmem_prod := (Finset.mem_filter.mp hmemP).1
      have hμ_supp := (Finset.mem_product.mp hmem_prod).1
      refine Submodule.smul_mem _ _ ?_
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨M, ?_⟩
      rw [clm_sub_smul_pow_apply]
      have hcomm_pow : ((f - μ • (1 : Module.End ℂ Y)) ^ M)
          (((f - μ • (1 : Module.End ℂ Y)) ^ k₀) (m μ)) =
          ((f - μ • (1 : Module.End ℂ Y)) ^ k₀)
          (((f - μ • (1 : Module.End ℂ Y)) ^ M) (m μ)) := by
        rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_add, ← pow_add, add_comm]
      have hmM : ((f - μ • (1 : Module.End ℂ Y)) ^ M) (m μ) = 0 := by
        simpa [f, clm_sub_smul_pow_apply] using hm_nilp μ hμ_supp
      exact hcomm_pow.trans (by rw [hmM, map_zero])
    have hw_max_ne : ∀ μ : S_max, w (μ.1, k₀) ≠ 0 := by
      rintro ⟨μ, hμ⟩
      exact (Finset.mem_filter.mp ((hS_max_mem μ).mp hμ).1).2
    have hlin : LinearIndependent ℂ (fun μ : S_max ↦ w (μ.1, k₀)) :=
      (f.independent_maxGenEigenspace.comp Subtype.coe_injective).linearIndependent _
        (fun μ : S_max ↦ hw_max_mem μ) hw_max_ne
    let K : Set (S_max → ℂ) := Set.pi Set.univ fun _ : S_max ↦ Metric.sphere (0 : ℂ) 1
    have hK_compact : IsCompact K :=
      isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : ℂ) 1
    have hK_ne : K.Nonempty := ⟨fun _ ↦ 1, fun _ _ ↦ by simp⟩
    let F : (S_max → ℂ) → ℝ := fun c ↦ ‖∑ μ : S_max, c μ • w (μ.1, k₀)‖
    have hF_cont : Continuous F :=
      Continuous.norm (continuous_iff_continuousAt.mpr fun c ↦
        tendsto_finsetSum Finset.univ fun μ _ ↦
          ((continuous_apply μ).smul continuous_const).continuousAt)
    obtain ⟨c₀, hc₀K, hc₀_min⟩ := hK_compact.exists_isMinOn hK_ne hF_cont.continuousOn
    let δ : ℝ := F c₀
    have hδ_pos : 0 < δ := by
      rw [norm_pos_iff]
      intro hzero
      have hc₀_zero := (linearIndependent_iff'.mp hlin) Finset.univ c₀ hzero
      have hp₂_pair : (p₂.1, k₀) = p₂ := Prod.ext rfl hp₂_eq
      have hμ₂ : p₂.1 ∈ S_max := (hS_max_mem p₂.1).mpr
        ⟨hp₂_pair ▸ (Finset.mem_filter.mp hp₂Pα).1, (Finset.mem_filter.mp hp₂Pα).2⟩
      have h1 : ‖c₀ ⟨p₂.1, hμ₂⟩‖ = 1 := by
        simpa [K] using hc₀K ⟨p₂.1, hμ₂⟩ trivial
      have h2 : c₀ ⟨p₂.1, hμ₂⟩ = 0 := hc₀_zero ⟨p₂.1, hμ₂⟩ (Finset.mem_univ _)
      rw [h2, norm_zero] at h1
      exact zero_ne_one h1
    let g : ℝ → ℝ := fun t ↦ Real.exp (α * t) * t ^ k₀
    have hlead_bound : ∀ t : ℝ, 0 ≤ t →
        δ * g t ≤
          ‖∑ p ∈ P with p.1.re = α ∧ p.2 = k₀,
            (Complex.exp ((t : ℂ) * p.1) * (t : ℂ) ^ p.2) • w p‖ := by
      intro t ht
      let c_t : S_max → ℂ := fun μ ↦ Complex.exp (Complex.I * ((μ.1.im * t : ℝ) : ℂ))
      have hc_t_mem : c_t ∈ K := fun μ _ ↦ by
        simp only [c_t, Metric.mem_sphere, dist_zero_right]
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      have hδ_le : δ ≤ F c_t := hc₀_min hc_t_mem
      have hsum_eq : (∑ p ∈ P with p.1.re = α ∧ p.2 = k₀,
          (Complex.exp ((t : ℂ) * p.1) * (t : ℂ) ^ p.2) • w p) =
          ((g t : ℝ) : ℂ) • (∑ μ : S_max, c_t μ • w (μ.1, k₀)) := by
        rw [Finset.smul_sum]
        have hbij : ∑ p ∈ P with p.1.re = α ∧ p.2 = k₀,
            (Complex.exp ((t : ℂ) * p.1) * (t : ℂ) ^ p.2) • w p =
            ∑ μ ∈ S_max, (Complex.exp ((t : ℂ) * μ) * (t : ℂ) ^ k₀) • w (μ, k₀) := by
          refine Finset.sum_nbij' (fun p ↦ p.1) (fun μ ↦ (μ, k₀)) ?_ ?_ ?_ ?_ ?_
          · intro p hp
            rw [Finset.mem_filter] at hp
            exact (hS_max_mem p.1).mpr ⟨by rw [← hp.2.2]; exact hp.1, hp.2.1⟩
          · intro μ hμ
            obtain ⟨hmem, ha⟩ := (hS_max_mem μ).mp hμ
            exact Finset.mem_filter.mpr ⟨hmem, ha, rfl⟩
          · exact fun p hp ↦ Prod.ext rfl (Finset.mem_filter.mp hp).2.2.symm
          · exact fun _ _ ↦ rfl
          · intro p hp
            rw [← (Finset.mem_filter.mp hp).2.2]
        rw [hbij, ← Finset.sum_coe_sort S_max]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        have hμ_re : μ.1.re = α := ((hS_max_mem μ.1).mp μ.2).2
        have hexp_split : Complex.exp ((t : ℂ) * μ.1) =
            ((Real.exp (α * t) : ℝ) : ℂ) * c_t μ := by
          have harg : (t : ℂ) * μ.1 = ((α * t : ℝ) : ℂ) +
              Complex.I * ((μ.1.im * t : ℝ) : ℂ) := by
            apply Complex.ext <;> simp [hμ_re, mul_comm]
          rw [harg, Complex.exp_add, Complex.ofReal_exp]
        have hscalar : Complex.exp ((t : ℂ) * μ.1) * (t : ℂ) ^ k₀ =
            ((g t : ℝ) : ℂ) * c_t μ := by
          rw [hexp_split]; simp only [g]; push_cast; ring
        rw [hscalar, ← smul_smul]
      rw [hsum_eq, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg ht _)), mul_comm δ]
      exact mul_le_mul_of_nonneg_left hδ_le (mul_nonneg (Real.exp_nonneg _) (pow_nonneg ht _))
    let P_rem : Finset (ℂ × ℕ) := P.filter (fun p ↦ ¬ (p.1.re = α ∧ p.2 = k₀))
    have hrem_ratio : ∀ p ∈ P_rem, Filter.Tendsto
        (fun t : ℝ ↦ (Real.exp (p.1.re * t) * t ^ p.2) / g t * ‖w p‖)
        Filter.atTop (nhds 0) := by
      intro p hp
      obtain ⟨hpP, hp_not⟩ := Finset.mem_filter.mp hp
      have hp_re_le : p.1.re ≤ α := Finset.le_sup' (fun q ↦ q.1.re) hpP
      have hquot : Filter.Tendsto
          (fun t : ℝ ↦ (Real.exp (p.1.re * t) * t ^ p.2) / g t)
          Filter.atTop (nhds 0) := by
        rcases lt_or_eq_of_le hp_re_le with hlt | heq
        · have hsub : p.1.re - α < 0 := sub_lt_zero.mpr hlt
          have hlim := tendsto_rpow_mul_exp_neg_atTop hsub p.2
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
          · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht0
            exact div_nonneg (by positivity) (by positivity)
          · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht1
            have hpow1 : (1 : ℝ) ≤ t ^ k₀ := one_le_pow₀ ht1
            have hdiv_eq : (Real.exp (p.1.re * t) * t ^ p.2) / g t =
                (Real.exp ((p.1.re - α) * t) * t ^ p.2) / t ^ k₀ := by
              have hexp_mul : Real.exp (p.1.re * t) =
                  Real.exp ((p.1.re - α) * t) * Real.exp (α * t) := by
                rw [← Real.exp_add]; congr 1; ring
              simp only [g]; rw [hexp_mul]; field_simp
            rw [hdiv_eq]
            exact div_le_self (by positivity) hpow1
        · have hk_lt : p.2 < k₀ := by
            have hpPα : p ∈ P_α := Finset.mem_filter.mpr ⟨hpP, heq⟩
            have hk_le : p.2 ≤ k₀ := Finset.le_sup' (fun q ↦ q.2) hpPα
            exact lt_of_le_of_ne hk_le fun hkeq ↦ hp_not ⟨heq, hkeq⟩
          have hlim : Filter.Tendsto (fun t : ℝ ↦ (t ^ (k₀ - p.2))⁻¹) Filter.atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (Nat.sub_ne_zero_iff_lt.mpr hk_lt))
          refine Filter.Tendsto.congr' ?_ hlim
          filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht0
          have hdiv : t ^ p.2 / t ^ k₀ = (t ^ (k₀ - p.2))⁻¹ := by
            conv_lhs => rhs; rw [show k₀ = (k₀ - p.2) + p.2 by omega]
            rw [pow_add, div_mul_cancel_right₀ (pow_pos ht0 p.2).ne', inv_eq_one_div]
          simp only [g]
          rw [heq, mul_div_mul_left _ _ (Real.exp_pos (α * t)).ne', hdiv]
      simpa using hquot.mul_const ‖w p‖
    have hrem_sum_lim : Filter.Tendsto
        (fun t : ℝ ↦ ∑ p ∈ P_rem, (Real.exp (p.1.re * t) * t ^ p.2) / g t * ‖w p‖)
        Filter.atTop (nhds 0) := by
      simpa using tendsto_finsetSum P_rem hrem_ratio
    obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp
      (hrem_sum_lim.eventually (Metric.ball_mem_nhds 0 (half_pos hδ_pos)))
    have hlow : ∀ᶠ t : ℝ in Filter.atTop, (δ / 2) * g t ≤
        ‖NormedSpace.exp ((t : ℂ) • B) z‖ := by
      filter_upwards [Filter.eventually_ge_atTop (max T₁ 1)] with t ht
      have ht1 : 1 ≤ t := (le_max_right T₁ 1).trans ht
      have ht0 : 0 ≤ t := zero_le_one.trans ht1
      have hg_pos : 0 < g t := by positivity
      have hsplit : NormedSpace.exp ((t : ℂ) • B) z =
          (∑ p ∈ P with p.1.re = α ∧ p.2 = k₀,
            (Complex.exp ((t : ℂ) * p.1) * (t : ℂ) ^ p.2) • w p) +
          (∑ p ∈ P_rem, (Complex.exp ((t : ℂ) * p.1) * (t : ℂ) ^ p.2) • w p) := by
        rw [hexp_P t, ← Finset.sum_filter_add_sum_filter_not P (fun p ↦ p.1.re = α ∧ p.2 = k₀)]
      have hrem_le : ‖∑ p ∈ P_rem, (Complex.exp ((t : ℂ) * p.1) * (t : ℂ) ^ p.2) • w p‖ ≤
          (δ / 2) * g t := by
        have h1 : ‖∑ p ∈ P_rem, (Complex.exp ((t : ℂ) * p.1) * (t : ℂ) ^ p.2) • w p‖ ≤
            ∑ p ∈ P_rem, (Real.exp (p.1.re * t) * t ^ p.2) * ‖w p‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ (hterm_norm p ht0).le)
        have h2 : ∑ p ∈ P_rem, (Real.exp (p.1.re * t) * t ^ p.2) * ‖w p‖ =
            (∑ p ∈ P_rem, (Real.exp (p.1.re * t) * t ^ p.2) / g t * ‖w p‖) * g t := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [div_mul_eq_mul_div, mul_assoc, div_mul_cancel₀ _ hg_pos.ne']
        have h3 : ∑ p ∈ P_rem, (Real.exp (p.1.re * t) * t ^ p.2) / g t * ‖w p‖ ≤ δ / 2 := by
          have hball := hT₁ t ((le_max_left T₁ 1).trans ht)
          rw [Real.dist_0_eq_abs] at hball
          exact (le_abs_self _).trans hball.le
        exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_right h3 hg_pos.le)
      have htri : ‖∑ p ∈ P with p.1.re = α ∧ p.2 = k₀,
            (Complex.exp ((t : ℂ) * p.1) * (t : ℂ) ^ p.2) • w p‖ -
          ‖∑ p ∈ P_rem, (Complex.exp ((t : ℂ) * p.1) * (t : ℂ) ^ p.2) • w p‖ ≤
          ‖NormedSpace.exp ((t : ℂ) • B) z‖ := by
        rw [hsplit]
        simpa using norm_sub_norm_le
          (∑ p ∈ P with p.1.re = α ∧ p.2 = k₀,
            (Complex.exp ((t : ℂ) * p.1) * (t : ℂ) ^ p.2) • w p)
          (-∑ p ∈ P_rem, (Complex.exp ((t : ℂ) * p.1) * (t : ℂ) ^ p.2) • w p)
      linarith [hlead_bound t ht0]
    have hg_top : Filter.Tendsto g Filter.atTop Filter.atTop := by
      rcases hα_nonneg with hα_pos | ⟨hα0, hk₀_pos⟩
      · have hexp_top : Filter.Tendsto (fun t : ℝ ↦ Real.exp (α * t))
            Filter.atTop Filter.atTop :=
          Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop hα_pos)
        refine Filter.tendsto_atTop_mono' _ ?_ hexp_top
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht1
        simpa [g] using le_mul_of_one_le_right (Real.exp_nonneg _) (one_le_pow₀ ht1)
      · have hk₀_ne : k₀ ≠ 0 := by omega
        have hpow_top : Filter.Tendsto (fun t : ℝ ↦ t ^ k₀) Filter.atTop Filter.atTop :=
          tendsto_pow_atTop hk₀_ne
        simpa [g, hα0] using hpow_top
    exact Filter.tendsto_atTop_mono' _ hlow (hg_top.const_mul_atTop (half_pos hδ_pos))
  · left
    push Not at hgrow
    have hterm_bdd : ∀ p ∈ P, ∃ C_p : ℝ, ∀ t : ℝ, 0 ≤ t →
        ‖(Complex.exp ((t : ℂ) * p.1) * (t : ℂ) ^ p.2) • w p‖ ≤ C_p := by
      intro p hp
      have hp_not := hgrow p hp
      have hp_le : p.1.re ≤ 0 := hp_not.1
      rcases lt_or_eq_of_le hp_le with hneg | hzero
      · have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (p.1.re * t) * t ^ p.2) (Set.Ici 0) :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (continuous_pow p.2)).continuousOn
        obtain ⟨C₀, hC₀⟩ :=
          bddAbove_on_Ici_of_tendsto hcont (tendsto_rpow_mul_exp_neg_atTop hneg p.2)
        refine ⟨C₀ * ‖w p‖, fun t ht ↦ ?_⟩
        rw [hterm_norm p ht]
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC₀ t ht)) (norm_nonneg _)
      · have hkzero : p.2 = 0 := Nat.lt_one_iff.mp (hp_not.2 hzero)
        refine ⟨‖w p‖, fun t ht ↦ ?_⟩
        rw [hterm_norm p ht, hzero, hkzero, zero_mul, Real.exp_zero, pow_zero, mul_one, one_mul]
    choose C_of hC_of using hterm_bdd
    refine ⟨∑ p ∈ P.attach, C_of p.1 p.2, fun t ht ↦ ?_⟩
    rw [hexp_P t]
    calc
      ‖∑ p ∈ P, (Complex.exp ((t : ℂ) * p.1) * (t : ℂ) ^ p.2) • w p‖
          ≤ ∑ p ∈ P, ‖(Complex.exp ((t : ℂ) * p.1) * (t : ℂ) ^ p.2) • w p‖ :=
        norm_sum_le _ _
      _ = ∑ p ∈ P.attach, ‖(Complex.exp ((t : ℂ) * p.1.1) * (t : ℂ) ^ p.1.2) • w p.1‖ :=
        (Finset.sum_attach P _).symm
      _ ≤ ∑ p ∈ P.attach, C_of p.1 p.2 :=
        Finset.sum_le_sum fun p _ ↦ hC_of p.1 p.2 t ht

private lemma complexify_exp_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (A : X →L[ℝ] X) (t : ℝ) :
    (NormedSpace.exp (t • A)).complexify = NormedSpace.exp ((t : ℂ) • A.complexify) := by
  let φ : (X →L[ℝ] X) →L[ℝ] (TauCeti.Complexification X →L[ℂ] TauCeti.Complexification X) :=
    (ContinuousLinearMap.complexifyₗᵢ X X).toContinuousLinearMap
  have hφ : ∀ T : X →L[ℝ] X, φ T = T.complexify := fun T ↦ by simp [φ]
  have hsmul : (t • A).complexify = (t : ℂ) • A.complexify := by
    ext <;> simp
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).mapL φ
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((t : ℂ) • A.complexify)
  have hterm : (fun n : ℕ ↦ φ ((Nat.factorial n : ℝ)⁻¹ • (t • A) ^ n)) =
      fun n : ℕ ↦ (Nat.factorial n : ℝ)⁻¹ • ((t : ℂ) • A.complexify) ^ n := by
    funext n
    rw [φ.map_smul, hφ, ContinuousLinearMap.complexify_pow, hsmul]
  rw [hterm, hφ] at h1
  exact h1.unique h2

/-- On a finite-dimensional real normed space `X`, no $C_0$-semigroup admits a relatively chaotic
trajectory. -/
theorem not_exists_relativelyChaoticTrajectory_of_finiteDimensional
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (S : StronglyContinuousSemigroup X) (u₀ uRef : X) :
    ¬ IsRelativelyChaoticTrajectory S u₀ uRef := by
  have hcompX : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  have hclosed : IsClosed (S.domain : Set X) := Submodule.isClosed_of_finiteDimensional S.domain
  have hdom : S.domain = ⊤ := SetLike.coe_injective <| by
    rw [Submodule.top_coe, ← S.dense_domain.closure_eq, hclosed.closure_eq]
  let e : X ≃ₗ[ℝ] S.generator.domain :=
    Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ (S.generator_domain.trans hdom).symm)
  let A_lin : X →ₗ[ℝ] X := S.generator.toFun.comp e.toLinearMap
  let A : X →L[ℝ] X := ⟨A_lin, LinearMap.continuous_of_finiteDimensional A_lin⟩
  have hgen : S.generator = (A : X →ₗ[ℝ] X).toPMap ⊤ := by
    refine LinearPMap.ext (S.generator_domain.trans hdom) fun y hy _ ↦ ?_
    change S.generator ⟨y, hy⟩ = S.generator (e y)
    congr 1
  have hS : S = StronglyContinuousSemigroup.ofBounded A := S.eq_ofBounded_of_generator_eq A hgen
  let Y := TauCeti.Complexification X
  have hfinCY : FiniteDimensional ℂ Y := (TauCeti.tensorEquivComplexification X).finiteDimensional
  have hnorm_eq : ∀ t : ℝ, 0 ≤ t →
      deviation S u₀ uRef t =
        ‖NormedSpace.exp ((t : ℂ) • A.complexify)
          (TauCeti.Complexification.ofReal (u₀ - uRef))‖ := by
    intro t ht
    rw [deviation_eq_norm_realOperator_sub, hS,
      StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg A ht,
      ← TauCeti.Complexification.norm_ofReal, ← ContinuousLinearMap.complexify_ofReal,
      complexify_exp_smul A t]
  intro hchaos
  rcases finiteDimensional_complex_exp_dichotomy A.complexify
      (TauCeti.Complexification.ofReal (u₀ - uRef)) with ⟨C, hC⟩ | htop
  · obtain ⟨_, hsup⟩ := (isRelativelyChaoticTrajectory_iff_forall_exists S u₀ uRef).mp hchaos
    obtain ⟨t, ht, hgt⟩ := hsup C 0
    rw [hnorm_eq t ht] at hgt
    exact (not_le_of_gt hgt) (hC t ht)
  · obtain ⟨hinf, _⟩ := (isRelativelyChaoticTrajectory_iff_forall_exists S u₀ uRef).mp hchaos
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (htop.eventually_ge_atTop (1 : ℝ))
    obtain ⟨t, htT, hlt⟩ := hinf 1 zero_lt_one (max T 0)
    have ht0 : 0 ≤ t := (le_max_right T 0).trans htT
    have hge1 : 1 ≤ deviation S u₀ uRef t := by
      rw [hnorm_eq t ht0]
      exact hT t ((le_max_left T 0).trans htT)
    linarith

end FiniteDimensionalObstruction

/-! ### Infinite-Dimensional Realization -/

section InfiniteDimensionalRealization

/-- The real sequence space $\ell^1(\mathbb{N}, \mathbb{R})$. -/
abbrev RealL1 : Type := lp (fun _ : ℕ ↦ ℝ) 1

private lemma lp1_real_nontrivial : Nontrivial RealL1 :=
  ⟨⟨lp.single 1 0 1, 0, fun h ↦ by
    simpa using congrArg (fun x : RealL1 ↦ x 0) h⟩⟩

/-- The space $\ell^1(\mathbb{N}, \mathbb{R})$ is separable. -/
theorem separableSpace_realL1 : TopologicalSpace.SeparableSpace RealL1 := by
  obtain ⟨D₀, hD₀_count, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense ℝ
  let D : Set ℝ := insert 0 D₀
  have hD_count : Countable D := (hD₀_count.insert 0).to_subtype
  let enum : (Σ N : ℕ, Fin N → D) → RealL1 :=
    fun ⟨N, g⟩ ↦ ∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ ℝ) 1 (i : ℕ) (g i).1
  refine ⟨⟨Set.range enum, Set.countable_range enum, ?_⟩⟩
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp
    ((lp.hasSum_single ENNReal.one_ne_top x).tendsto_sum_nat) (ε / 2) (half_pos hε)).exists
  have hchoose : ∀ i : Fin N, ∃ d : D, dist (d : ℝ) (x i) < ε / (2 * (N + 1 : ℝ)) := fun i ↦ by
    obtain ⟨d, hd_ball, hd₀⟩ := (hD₀_dense.mono (Set.subset_insert 0 D₀)).inter_open_nonempty
      (Metric.ball (x i) (ε / (2 * (N + 1 : ℝ)))) Metric.isOpen_ball
      ⟨x i, Metric.mem_ball_self (by positivity)⟩
    exact ⟨⟨d, hd₀⟩, hd_ball⟩
  choose g hg using hchoose
  refine ⟨enum ⟨N, g⟩, ?_, ⟨N, g⟩, rfl⟩
  rw [Metric.mem_ball, dist_comm]
  let Sx : RealL1 := ∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ ℝ) 1 (i : ℕ) (x i)
  have hsub_eq : Sx - enum ⟨N, g⟩ =
      ∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ ℝ) 1 (i : ℕ) (x i - (g i).1) := by
    dsimp only [Sx, enum]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      (lp.single_sub (E := fun _ : ℕ ↦ ℝ) 1 (i : ℕ) (x i) (g i).1).symm
  have hdiff : dist Sx (enum ⟨N, g⟩) < ε / 2 := by
    rw [dist_eq_norm, hsub_eq]
    calc
      ‖∑ i : Fin N, lp.single (E := fun _ : ℕ ↦ ℝ) 1 (i : ℕ) (x i - (g i).1)‖
          ≤ ∑ i : Fin N, ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 (i : ℕ) (x i - (g i).1)‖ :=
        norm_sum_le _ _
      _ = ∑ i : Fin N, dist (g i : ℝ) (x i) := Finset.sum_congr rfl fun i _ ↦ by
        rw [lp.norm_single zero_lt_one, dist_comm, dist_eq_norm]
      _ ≤ ∑ _i : Fin N, ε / (2 * (N + 1 : ℝ)) := Finset.sum_le_sum fun i _ ↦ (hg i).le
      _ < ε / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (N + 1 : ℝ))]
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have h1 : dist x Sx < ε / 2 := by
    simpa only [Sx, ← Fin.sum_univ_eq_sum_range, dist_comm] using hN
  exact (dist_triangle x Sx (enum ⟨N, g⟩)).trans_lt (by linarith)

/-- The space $\ell^1(\mathbb{N}, \mathbb{R})$ is infinite-dimensional. -/
theorem infiniteDimensional_realL1 : ¬ FiniteDimensional ℝ RealL1 := by
  intro hfin
  let N : ℕ := Module.finrank ℝ RealL1 + 1
  let v : Fin N → RealL1 := fun i ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 1 (i : ℕ) 1
  have hlin : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have heval := congrArg (fun x : RealL1 ↦ x (i : ℕ)) hc
    simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_zero, Pi.zero_apply, v] at heval
    have hsum : ∑ j : Fin N, c j * (lp.single (E := fun _ : ℕ ↦ ℝ) 1 (j : ℕ) (1 : ℝ)) (i : ℕ) =
        c i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hij
        have hne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hij (Fin.ext h)
        simp [lp.single_apply, hne]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    exact hsum.symm.trans heval
  have hle := hlin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

/-- The continuous unweighted backward shift on $\ell^1(\mathbb{N}, \mathbb{R})$. -/
def backwardShiftCLM : RealL1 →L[ℝ] RealL1 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨show PreLp (fun _ : ℕ ↦ ℝ) from fun n ↦ x (n + 1), by
        change Memℓp (fun n : ℕ ↦ x (n + 1)) 1
        rw [memℓp_gen_iff (by norm_num)]
        have hx : Summable fun n : ℕ ↦ ‖x n‖ := by
          simpa using (memℓp_gen_iff (by norm_num)).mp x.2
        simpa using (summable_nat_add_iff 1).mpr hx⟩
      map_add' := fun _ _ ↦ by ext n; rfl
      map_smul' := fun _ _ ↦ by ext n; rfl }
    1
    fun x ↦ by
      rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, LinearMap.coe_mk,
        AddHom.coe_mk]
      have hx : Summable fun n : ℕ ↦ ‖x n‖ := by
        simpa using (memℓp_gen_iff (by norm_num)).mp x.2
      change (∑' n : ℕ, ‖x (n + 1)‖) ≤ ∑' n : ℕ, ‖x n‖
      rw [← hx.sum_add_tsum_nat_add 1, Finset.sum_range_one]
      exact le_add_of_nonneg_left (norm_nonneg _)

@[simp]
private lemma backwardShiftCLM_apply (x : RealL1) (n : ℕ) :
    backwardShiftCLM x n = x (n + 1) := rfl

private lemma norm_backwardShiftCLM_le : ‖backwardShiftCLM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The uniformly continuous $C_0$-semigroup generated by the unweighted backward shift on
$\ell^1(\mathbb{N}, \mathbb{R})$. -/
def backwardShiftSemigroup : StronglyContinuousSemigroup RealL1 :=
  StronglyContinuousSemigroup.ofBounded backwardShiftCLM

private noncomputable def realL1GeomVec {r : ℝ} (hr : |r| < 1) : RealL1 :=
  ⟨show PreLp (fun _ : ℕ ↦ ℝ) from fun n : ℕ ↦ r ^ n, by
    change Memℓp (fun n : ℕ ↦ r ^ n) 1
    rw [memℓp_gen_iff (by norm_num)]
    simpa [Real.norm_eq_abs, abs_pow] using summable_geometric_of_lt_one (abs_nonneg r) hr⟩

private lemma realL1GeomVec_apply {r : ℝ} (hr : |r| < 1) (n : ℕ) :
    realL1GeomVec hr n = r ^ n := rfl

private lemma backwardShiftCLM_realL1GeomVec {r : ℝ} (hr : |r| < 1) :
    backwardShiftCLM (realL1GeomVec hr) = r • realL1GeomVec hr := by
  ext n
  simp [realL1GeomVec_apply, pow_succ']

private lemma hasSum_realL1GeomVec {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (r ^ n)) (realL1GeomVec hr) := by
  simpa [realL1GeomVec_apply] using lp.hasSum_single ENNReal.one_ne_top (realL1GeomVec hr)

private lemma dense_span_realL1GeomVec_Ioo {a b : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Dense (Submodule.span ℝ
      {v : RealL1 | ∃ r : ℝ, ∃ hr : |r| < 1, r ∈ Set.Ioo a b ∧ v = realL1GeomVec hr} :
      Set RealL1) := by
  let S : Submodule ℝ RealL1 := Submodule.span ℝ
    {v : RealL1 | ∃ r : ℝ, ∃ hr : |r| < 1, r ∈ Set.Ioo a b ∧ v = realL1GeomVec hr}
  rw [Dense]
  intro z
  by_contra hz
  let Sc : Submodule ℝ RealL1 := S.topologicalClosure
  have hSc_closed : IsClosed (Sc : Set RealL1) := S.isClosed_topologicalClosure
  have hmk_ne : Sc.mkQL z ≠ 0 := fun h0 ↦ hz ((Submodule.Quotient.mk_eq_zero Sc).mp h0)
  have hmk_norm : ‖Sc.mkQL z‖ ≠ 0 := norm_ne_zero_iff.mpr hmk_ne
  obtain ⟨ψ, _, hψ_eq⟩ := exists_dual_vector ℝ (Sc.mkQL z) hmk_norm
  let φ : StrongDual ℝ RealL1 := ψ.comp Sc.mkQL
  have hφ_z : φ z ≠ 0 := by
    change ψ (Sc.mkQL z) ≠ 0
    rw [hψ_eq]
    exact hmk_norm
  have hφ_S : ∀ w ∈ S, φ w = 0 := fun w hw ↦ by
    simp [φ, (Submodule.Quotient.mk_eq_zero Sc).mpr (S.le_topologicalClosure hw)]
  let c : ℕ → ℝ := fun n ↦ φ (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1)
  have hc_bound : ∀ n : ℕ, |c n| ≤ ‖φ‖ := fun n ↦ by
    have hnorm1 : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ)‖ = 1 := by
      simp
    simpa [c, Real.norm_eq_abs, hnorm1] using φ.le_opNorm (lp.single 1 n 1)
  have hvanish : ∀ r : ℝ, r ∈ Set.Ioo a b → (∑' n : ℕ, c n * r ^ n) = 0 := by
    intro r hrIoo
    have hr1 : |r| < 1 := abs_lt.mpr ⟨by linarith [hrIoo.1], by linarith [hrIoo.2]⟩
    have hmemS : realL1GeomVec hr1 ∈ S := Submodule.subset_span ⟨r, hr1, hrIoo, rfl⟩
    have hsum_vec := (hasSum_realL1GeomVec hr1).mapL φ
    have hterm_eq : (fun n : ℕ ↦ φ (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (r ^ n))) =
        fun n : ℕ ↦ c n * r ^ n := by
      ext n
      have hsingle : lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (r ^ n) =
          r ^ n • lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1 := by
        ext j
        by_cases hj : j = n <;> simp [lp.single_apply, hj]
      rw [hsingle, map_smul, smul_eq_mul, mul_comm]
    rw [hterm_eq] at hsum_vec
    exact hsum_vec.tsum_eq.trans (hφ_S _ hmemS)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ fun n ↦ (c n : ℂ)
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound ‖φ‖ fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, Real.norm_eq_abs]
    simpa using hc_bound n
  have hp_pos : 0 < p.radius := lt_of_lt_of_le zero_lt_one hrad
  have hp_sum_eq : ∀ w : ℂ, p.sum w = ∑' n : ℕ, (c n : ℂ) * w ^ n := fun w ↦
    tsum_congr fun n ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  set r₀ : ℝ := (a + b) / 2 with hr₀_def
  have hr₀_Ioo : r₀ ∈ Set.Ioo a b := ⟨by linarith [hr₀_def], by linarith [hr₀_def]⟩
  have hr₀_abs : |r₀| < 1 := abs_lt.mpr ⟨by linarith [hr₀_Ioo.1], by linarith [hr₀_Ioo.2]⟩
  have hr₀_eb : (r₀ : ℂ) ∈ Metric.eball (0 : ℂ) p.radius := by
    rw [Metric.mem_eball, edist_zero_right]
    have h1 : (‖(r₀ : ℂ)‖₊ : ℝ≥0∞) < (1 : ℝ≥0∞) := by
      rw [ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_coe, coe_nnNorm, Complex.norm_real,
        Real.norm_eq_abs]
      exact hr₀_abs
    exact lt_of_lt_of_le h1 hrad
  have hfreq : ∃ᶠ w in nhdsWithin (r₀ : ℂ) {(r₀ : ℂ)}ᶜ, p.sum w = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_interior) (r₀ : ℂ)
      (mem_interior_iff_mem_nhds.mpr hV)
    let η : ℝ := min (δ / 2) ((b - r₀) / 2)
    have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hr₀_Ioo.2))
    have hrη_Ioo : r₀ + η ∈ Set.Ioo a b :=
      ⟨by linarith [hr₀_Ioo.1], by linarith [min_le_right (δ / 2) ((b - r₀) / 2), hr₀_Ioo.2]⟩
    have hrη_V : ((r₀ + η : ℝ) : ℂ) ∈ V := by
      apply interior_subset
      apply hball
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hη_pos]
      linarith [min_le_left (δ / 2) ((b - r₀) / 2)]
    have hrη_ne : ((r₀ + η : ℝ) : ℂ) ∉ ({(r₀ : ℂ)} : Set ℂ) := by
      simp [hη_pos.ne']
    refine ⟨((r₀ + η : ℝ) : ℂ), hVU ⟨hrη_V, hrη_ne⟩, ?_⟩
    rw [hp_sum_eq]
    have hsum_eq : (∑' n : ℕ, (c n : ℂ) * ((r₀ + η : ℝ) : ℂ) ^ n) =
        ((∑' n : ℕ, c n * (r₀ + η) ^ n : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      push_cast
      rfl
    rw [hsum_eq, hvanish (r₀ + η) hrη_Ioo, Complex.ofReal_zero]
  have heqOn :=
    (p.hasFPowerSeriesOnBall hp_pos).analyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_eball (0 : ℂ) p.radius).isPreconnected hr₀_eb hfreq
  have hp0 : HasFPowerSeriesAt 0 p 0 := ((p.hasFPowerSeriesOnBall hp_pos).hasFPowerSeriesAt).congr
    (Filter.eventually_of_mem (Metric.eball_mem_nhds (0 : ℂ) hp_pos) heqOn)
  have hc_zero : ∀ n : ℕ, c n = 0 := fun n ↦ by
    have hC :=
      congrFun ((FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℂ)).mp hp0.eq_zero) n
    exact Complex.ofReal_eq_zero.mp hC
  have hφ_zero : φ = 0 := by
    ext x
    have hx_sum := (lp.hasSum_single ENNReal.one_ne_top x).mapL φ
    have hzero_sum : HasSum (fun _ : ℕ ↦ (0 : ℝ)) 0 := hasSum_zero
    have hterm0 : (fun n : ℕ ↦ φ (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (x n))) = fun _ ↦ 0 := by
      ext n
      have hsingle : lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (x n) =
          x n • lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1 := by
        ext j
        by_cases hj : j = n <;> simp [lp.single_apply, hj]
      rw [hsingle, map_smul, smul_eq_mul]
      change x n * c n = 0
      rw [hc_zero n, mul_zero]
    rw [hterm0] at hx_sum
    exact hx_sum.unique hzero_sum
  exact hφ_z (by simp [hφ_zero])

/-- The unweighted backward-shift semigroup on $\ell^1(\mathbb{N}, \mathbb{R})$ is relatively
chaotic with respect to `0`. -/
theorem isRelativelyChaoticSemigroup_backwardShiftSemigroup :
    IsRelativelyChaoticSemigroup backwardShiftSemigroup 0 := by
  classical
  let T : RealL1 →L[ℝ] RealL1 := backwardShiftSemigroup.realOperator 1
  have hT_eq : T = NormedSpace.exp ((1 : ℝ) • backwardShiftCLM) :=
    StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg backwardShiftCLM zero_le_one
  have heig : ∀ {r : ℝ} (hr : |r| < 1), T (realL1GeomVec hr) = Real.exp r • realL1GeomVec hr := by
    intro r hr
    rw [hT_eq, one_smul]
    simpa [Real.exp_eq_exp_ℝ] using
      ContinuousLinearMap.exp_apply_of_apply_eq_smul backwardShiftCLM
        (backwardShiftCLM_realL1GeomVec hr)
  have h_lt : Dense (Submodule.span ℝ {v : RealL1 | ∃ μ : ℝ, ‖μ‖ < 1 ∧ T v = μ • v} :
      Set RealL1) := by
    refine (dense_span_realL1GeomVec_Ioo (a := -1) (b := 0) le_rfl (by norm_num)
      (by norm_num)).mono (SetLike.coe_subset_coe.mpr (Submodule.span_mono ?_))
    rintro v ⟨r, hr, hrIoo, rfl⟩
    refine ⟨Real.exp r, ?_, heig hr⟩
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_lt_one_iff]
    exact hrIoo.2
  have h_gt : Dense (Submodule.span ℝ {v : RealL1 | ∃ μ : ℝ, 1 < ‖μ‖ ∧ T v = μ • v} :
      Set RealL1) := by
    refine (dense_span_realL1GeomVec_Ioo (a := 0) (b := 1) (by norm_num) (by norm_num)
      le_rfl).mono (SetLike.coe_subset_coe.mpr (Submodule.span_mono ?_))
    rintro v ⟨r, hr, hrIoo, rfl⟩
    refine ⟨Real.exp r, ?_, heig hr⟩
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.one_lt_exp_iff]
    exact hrIoo.1
  have hsep : TopologicalSpace.SeparableSpace RealL1 := separableSpace_realL1
  have hhc : Dynamics.IsHypercyclic T :=
    Dynamics.isHypercyclic_of_dense_span_eigenvectors h_lt h_gt
  have hdense_hc : Dense {x : RealL1 | Dynamics.IsHypercyclicVector T x} :=
    hhc.isTopologicallyTransitive.dense_hypercyclicVectors
  rw [isRelativelyChaoticSemigroup_iff]
  refine hdense_hc.mono fun x hx ↦ ?_
  rw [mem_relativelyChaoticSet_iff, ← isIrregularVector_iff_isRelativelyChaoticTrajectory_zero,
    isIrregularVector_iff_forall_exists]
  have horb_n : ∀ n : ℕ, (T ^ n) x = backwardShiftSemigroup.realOperator (n : ℝ) x := by
    intro n
    have hpow : T ^ n = backwardShiftSemigroup (n : ℝ≥0) := by
      have h1 : T = backwardShiftSemigroup (1 : ℝ≥0) := by
        simp [T, backwardShiftSemigroup.realOperator_def]
      rw [h1, ← backwardShiftSemigroup.map_natCast_mul, mul_one]
    rw [hpow, ← backwardShiftSemigroup.realOperator_coe]
    rfl
  have horb_dense :
      Dense (Set.range fun n : ℕ ↦ backwardShiftSemigroup.realOperator (n : ℝ) x) := by
    simpa only [← horb_n] using Dynamics.isHypercyclicVector_iff.mp hx
  refine ⟨fun ε hε M ↦ ?_, fun R M ↦ ?_⟩
  · let N : ℕ := Nat.ceil (max M 0) + 1
    let S_fin : Finset RealL1 :=
      (Finset.range N).image fun k : ℕ ↦ backwardShiftSemigroup.realOperator (k : ℝ) x
    have hnontriv : Nontrivial RealL1 := lp1_real_nontrivial
    obtain ⟨y₀, hy₀⟩ := exists_ne (0 : RealL1)
    let U : Set RealL1 := Metric.ball (0 : RealL1) ε \ (S_fin : Set RealL1)
    have hU_open : IsOpen U := Metric.isOpen_ball.sdiff S_fin.finite_toSet.isClosed
    have hU_ne : U.Nonempty := by
      have hinj : Function.Injective fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 1)) • y₀ := by
        intro a b hab
        have hsm : (1 : ℝ) / ((a : ℝ) + 1) = (1 : ℝ) / ((b : ℝ) + 1) :=
          smul_left_injective ℝ hy₀ hab
        have hinv : ((a : ℝ) + 1) = ((b : ℝ) + 1) := by
          have := congrArg Inv.inv hsm
          simpa only [one_div, inv_inv] using this
        exact Nat.cast_injective (add_right_cancel hinv)
      have hfin := S_fin.finite_toSet.preimage hinj.injOn
      have hK_ex : ∃ K : ℕ, ∀ k ≥ K, ((1 : ℝ) / ((k : ℝ) + 1)) • y₀ ∉ (S_fin : Set RealL1) := by
        by_cases hne : {k : ℕ | ((1 : ℝ) / ((k : ℝ) + 1)) • y₀ ∈ (S_fin : Set RealL1)}.Nonempty
        · obtain ⟨K₀, hK₀⟩ := hfin.bddAbove
          exact ⟨K₀ + 1, fun k hk hmem ↦ absurd (hK₀ hmem) (by omega)⟩
        · exact ⟨0, fun k _ hmem ↦ hne ⟨k, hmem⟩⟩
      obtain ⟨K, hK⟩ := hK_ex
      obtain ⟨K₂, hK₂⟩ := exists_nat_one_div_lt (div_pos hε (norm_pos_iff.mpr hy₀))
      let k := max K K₂
      refine ⟨((1 : ℝ) / ((k : ℝ) + 1)) • y₀, ?_, hK k (le_max_left K K₂)⟩
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc
        (1 : ℝ) / ((k : ℝ) + 1) * ‖y₀‖
            ≤ (1 : ℝ) / ((K₂ : ℝ) + 1) * ‖y₀‖ := by
              gcongr
              exact le_max_right K K₂
        _ < (ε / ‖y₀‖) * ‖y₀‖ := by gcongr
        _ = ε := div_mul_cancel₀ ε (norm_pos_iff.mpr hy₀).ne'
    obtain ⟨_, ⟨hball, hnot⟩, ⟨n, rfl⟩⟩ := horb_dense.inter_open_nonempty U hU_open hU_ne
    have hnN : N ≤ n := by
      by_contra hlt
      refine hnot (Finset.mem_coe.mpr (Finset.mem_image.mpr ?_))
      exact ⟨n, Finset.mem_range.mpr (Nat.lt_of_not_ge hlt), rfl⟩
    have hnM : M ≤ (n : ℝ) := by
      have hceil : max M 0 ≤ (N : ℝ) := by
        have := Nat.le_ceil (max M 0)
        push_cast [N]
        linarith
      exact (le_max_left M 0).trans (hceil.trans (Nat.cast_le.mpr hnN))
    rw [Metric.mem_ball, dist_zero_right] at hball
    exact ⟨(n : ℝ), hnM, hball⟩
  · let N : ℕ := Nat.ceil (max M 0) + 1
    let B₀ : ℝ := max R 0 +
      (∑ k ∈ Finset.range N, ‖backwardShiftSemigroup.realOperator (k : ℝ) x‖) + 1
    let y₀ : RealL1 := lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 B₀
    have hy₀_norm : ‖y₀‖ = B₀ := by
      rw [lp.norm_single zero_lt_one, Real.norm_of_nonneg (by positivity)]
    obtain ⟨_, hy_ball, ⟨n, rfl⟩⟩ :=
      horb_dense.inter_open_nonempty (Metric.ball y₀ 1) Metric.isOpen_ball
        ⟨y₀, Metric.mem_ball_self zero_lt_one⟩
    dsimp only at hy_ball
    rw [Metric.mem_ball, dist_eq_norm] at hy_ball
    have hnorm_gt : B₀ - 1 < ‖backwardShiftSemigroup.realOperator (n : ℝ) x‖ := by
      have hsub := norm_sub_norm_le y₀ (backwardShiftSemigroup.realOperator (n : ℝ) x)
      rw [hy₀_norm, norm_sub_rev] at hsub
      linarith
    have hnN : N ≤ n := by
      by_contra hlt
      have hmem : n ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_ge hlt)
      have hle_sum : ‖backwardShiftSemigroup.realOperator (n : ℝ) x‖ ≤
          ∑ k ∈ Finset.range N, ‖backwardShiftSemigroup.realOperator (k : ℝ) x‖ :=
        Finset.single_le_sum (f := fun k : ℕ ↦ ‖backwardShiftSemigroup.realOperator (k : ℝ) x‖)
          (fun _ _ ↦ norm_nonneg _) hmem
      linarith [le_max_right R 0]
    have hnM : M ≤ (n : ℝ) := by
      have hceil : max M 0 ≤ (N : ℝ) := by
        have := Nat.le_ceil (max M 0)
        push_cast [N]
        linarith
      exact (le_max_left M 0).trans (hceil.trans (Nat.cast_le.mpr hnN))
    have hR_lt : R < ‖backwardShiftSemigroup.realOperator (n : ℝ) x‖ := by
      have hsum_nonneg :
          0 ≤ ∑ k ∈ Finset.range N, ‖backwardShiftSemigroup.realOperator (k : ℝ) x‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith [le_max_left R 0]
    exact ⟨(n : ℝ), hnM, hR_lt⟩

/-- There exists a separable infinite-dimensional real Banach space admitting a relatively
chaotic $C_0$-semigroup. -/
theorem exists_relativelyChaoticSemigroup_infiniteDimensional :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : TopologicalSpace.SeparableSpace X),
      ¬ FiniteDimensional ℝ X ∧
      ∃ S : StronglyContinuousSemigroup X, IsRelativelyChaoticSemigroup S 0 :=
  ⟨RealL1, inferInstance, inferInstance, inferInstance, separableSpace_realL1,
    infiniteDimensional_realL1, backwardShiftSemigroup,
    isRelativelyChaoticSemigroup_backwardShiftSemigroup⟩

end InfiniteDimensionalRealization

/-! ### Bounded Perturbations, Counterexample, and Duhamel Repair -/

section BoundedPerturbations

/-- Counterexample disproving the unconditional bounded-perturbation lemma: there exist a
Banach space `X`, $C_0$-semigroups `T` and `S` with `S.generator = B +ᵥ T.generator` for a
bounded operator `B`, and an irregular vector `x` for `T` such that
`limsup_{t → ∞} ‖S.realOperator t x‖ = ⊤`, yet `‖S.realOperator t x‖ → +∞` and `x` is not
relatively chaotic for `S`. -/
theorem erratum_boundedPert_counterexample :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (T S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X) (x : X),
      S.generator = (B : X →ₗ[ℝ] X) +ᵥ T.generator ∧
      IsIrregularVector T x ∧
      Filter.limsup (fun t : ℝ ↦ (‖S.realOperator t x‖ : EReal)) Filter.atTop = ⊤ ∧
      Filter.Tendsto (fun t : ℝ ↦ ‖S.realOperator t x‖) Filter.atTop Filter.atTop ∧
      ¬ IsRelativelyChaoticTrajectory S x 0 := by
  let T : StronglyContinuousSemigroup RealL1 := backwardShiftSemigroup
  let B : RealL1 →L[ℝ] RealL1 := (2 : ℝ) • ContinuousLinearMap.id ℝ RealL1
  let S : StronglyContinuousSemigroup RealL1 := T.expShift (-2)
  have hgen : S.generator = (B : RealL1 →ₗ[ℝ] RealL1) +ᵥ T.generator := by
    rw [T.generator_expShift (-2)]
    refine LinearPMap.ext (by simp) fun y hy hy' ↦ ?_
    rw [LinearPMap.subScalar_apply, LinearPMap.vadd_apply]
    simp [B, add_comm]
  have hne_set : (relativelyChaoticSet T 0).Nonempty :=
    isRelativelyChaoticSemigroup_backwardShiftSemigroup.nonempty
  obtain ⟨x, hx⟩ := hne_set
  rw [mem_relativelyChaoticSet_iff, ← isIrregularVector_iff_isRelativelyChaoticTrajectory_zero]
    at hx
  have hx_ne : x ≠ 0 := by
    rintro rfl
    obtain ⟨_, hsup⟩ := (isIrregularVector_iff_forall_exists T 0).mp hx
    obtain ⟨t, _, hgt⟩ := hsup 0 0
    simp [T.realOperator_def] at hgt
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  have hS_low : ∀ t : ℝ, 0 ≤ t → Real.exp t * ‖x‖ ≤ ‖S.realOperator t x‖ := by
    intro t ht
    have hT_eq : T.realOperator t = NormedSpace.exp (t • backwardShiftCLM) :=
      StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg backwardShiftCLM ht
    have hinv : NormedSpace.exp ((-t) • backwardShiftCLM) (T.realOperator t x) = x := by
      rw [hT_eq, neg_smul t backwardShiftCLM]
      simpa using (t • backwardShiftCLM).expEquiv.symm_apply_apply x
    have hexp_norm : ‖NormedSpace.exp ((-t) • backwardShiftCLM)‖ ≤ Real.exp t := by
      have h1 := TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le backwardShiftCLM (-t)
      have h2 : ‖backwardShiftCLM‖ * ‖-t‖ ≤ t := by
        rw [Real.norm_of_nonpos (neg_nonpos.mpr ht), neg_neg]
        simpa using mul_le_of_le_one_left ht norm_backwardShiftCLM_le
      exact h1.trans (Real.exp_le_exp.mpr h2)
    have hx_le : ‖x‖ ≤ Real.exp t * ‖T.realOperator t x‖ := by
      calc
        ‖x‖ = ‖NormedSpace.exp ((-t) • backwardShiftCLM) (T.realOperator t x)‖ := by rw [hinv]
        _ ≤ ‖NormedSpace.exp ((-t) • backwardShiftCLM)‖ * ‖T.realOperator t x‖ :=
          (NormedSpace.exp ((-t) • backwardShiftCLM)).le_opNorm _
        _ ≤ Real.exp t * ‖T.realOperator t x‖ :=
          mul_le_mul_of_nonneg_right hexp_norm (norm_nonneg _)
    have hS_norm : ‖S.realOperator t x‖ = Real.exp (2 * t) * ‖T.realOperator t x‖ := by
      rw [T.expShift_realOperator_apply_of_nonneg (-2) t ht, norm_smul,
        Real.norm_of_nonneg (Real.exp_nonneg _), neg_mul, neg_neg]
    rw [hS_norm]
    calc
      Real.exp t * ‖x‖ ≤ Real.exp t * (Real.exp t * ‖T.realOperator t x‖) :=
        mul_le_mul_of_nonneg_left hx_le (Real.exp_nonneg _)
      _ = (Real.exp t * Real.exp t) * ‖T.realOperator t x‖ := by ring
      _ = Real.exp (2 * t) * ‖T.realOperator t x‖ := by rw [← Real.exp_add, two_mul]
  have hS_tendsto :
      Filter.Tendsto (fun t : ℝ ↦ ‖S.realOperator t x‖) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' _ ?_ (Real.tendsto_exp_atTop.atTop_mul_const hx_pos)
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    exact hS_low t ht
  have hS_sup : Filter.limsup (fun t : ℝ ↦ (‖S.realOperator t x‖ : EReal)) Filter.atTop = ⊤ := by
    rw [ereal_limsup_eq_top_iff_forall_exists]
    intro R M
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hS_tendsto.eventually_gt_atTop R)
    exact ⟨max M T₀, le_max_left M T₀, hT₀ (max M T₀) (le_max_right M T₀)⟩
  have hS_not_chaos : ¬ IsRelativelyChaoticTrajectory S x 0 := by
    intro hchaos
    obtain ⟨hinf, _⟩ := (isRelativelyChaoticTrajectory_iff_forall_exists S x 0).mp hchaos
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hS_tendsto.eventually_ge_atTop (1 : ℝ))
    obtain ⟨t, ht, hlt⟩ := hinf 1 zero_lt_one (max T₀ 0)
    have hge : 1 ≤ deviation S x 0 t := by
      rw [deviation_zero_right]
      exact hT₀ t ((le_max_left T₀ 0).trans ht)
    linarith
  exact ⟨RealL1, inferInstance, inferInstance, inferInstance, T, S, B, x,
    hgen, hx, hS_sup, hS_tendsto, hS_not_chaos⟩

/-- **Duhamel's variation-of-constants formula** for bounded perturbations: if `S` and `T` are
$C_0$-semigroups on a Banach space `X` with `T.generator = B +ᵥ S.generator` for a bounded
operator `B : X →L[ℝ] X`, then for every `x : X` and `t ≥ 0`,
`T.realOperator t x = S.realOperator t x +
∫ s in (0, t], S.realOperator (t - s) (B (T.realOperator s x))`. -/
theorem realOperator_duhamel_of_generator_eq_vadd
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {S T : StronglyContinuousSemigroup X} {B : X →L[ℝ] X}
    (hgen : T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator) (x : X)
    {t : ℝ} (ht : 0 ≤ t) :
    T.realOperator t x = S.realOperator t x +
      ∫ s in Set.Ioc 0 t, S.realOperator (t - s) (B (T.realOperator s x)) := by
  simpa [StronglyContinuousSemigroup.duhamel_apply] using
    S.realOperator_eq_duhamel_of_generator_eq_vadd hgen x ht

/-- Symmetric Duhamel variation-of-constants formula for bounded perturbations: under
`T.generator = B +ᵥ S.generator`, for every `x : X` and `t ≥ 0`,
`T.realOperator t x = S.realOperator t x +
∫ s in (0, t], T.realOperator (t - s) (B (S.realOperator s x))`. -/
theorem realOperator_duhamel_symm_of_generator_eq_vadd
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {S T : StronglyContinuousSemigroup X} {B : X →L[ℝ] X}
    (hgen : T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator) (x : X)
    {t : ℝ} (ht : 0 ≤ t) :
    T.realOperator t x = S.realOperator t x +
      ∫ s in Set.Ioc 0 t, T.realOperator (t - s) (B (S.realOperator s x)) :=
  S.realOperator_eq_add_integral_vadd hgen x ht

/-- **Repaired bounded-perturbation persistence theorem**: if `S.generator = B +ᵥ T.generator`
on a Banach space `X`, `limsup_{t → ∞} ‖S.realOperator t x‖ = ⊤`, and the sum of the
unperturbed norm `‖T.realOperator t x‖` and the Duhamel integral remainder
`‖∫ s in (0, t], T.realOperator (t - s) (B (S.realOperator s x))‖` has `liminf = 0` as
`t → ∞`, then `x` generates a relatively chaotic trajectory for `S`. -/
theorem isRelativelyChaoticTrajectory_boundedPert_repaired
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {T S : StronglyContinuousSemigroup X} {B : X →L[ℝ] X}
    (hgen : S.generator = (B : X →ₗ[ℝ] X) +ᵥ T.generator) (x : X)
    (hS_sup : Filter.limsup (fun t : ℝ ↦ (‖S.realOperator t x‖ : EReal)) Filter.atTop = ⊤)
    (hliminf : Filter.liminf (fun t : ℝ ↦
      ((‖T.realOperator t x‖ +
        ‖∫ s in Set.Ioc 0 t, T.realOperator (t - s) (B (S.realOperator s x))‖ : ℝ) : EReal))
      Filter.atTop = 0) :
    IsRelativelyChaoticTrajectory S x 0 := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ ‖T.realOperator t x‖ +
      ‖∫ s in Set.Ioc 0 t, T.realOperator (t - s) (B (S.realOperator s x))‖ :=
    fun t _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [ereal_liminf_eq_zero_iff_forall_exists hnonneg] at hliminf
  rw [isRelativelyChaoticTrajectory_iff_forall_exists]
  refine ⟨fun ε hε M ↦ ?_, ?_⟩
  · obtain ⟨t, htM, hlt⟩ := hliminf ε hε (max M 0)
    have ht0 : 0 ≤ t := (le_max_right M 0).trans htM
    have hduh := realOperator_duhamel_of_generator_eq_vadd hgen x ht0
    have hbound : deviation S x 0 t ≤ ‖T.realOperator t x‖ +
        ‖∫ s in Set.Ioc 0 t, T.realOperator (t - s) (B (S.realOperator s x))‖ := by
      rw [deviation_zero_right, hduh]
      exact norm_add_le _ _
    exact ⟨t, (le_max_left M 0).trans htM, hbound.trans_lt hlt⟩
  · simpa only [deviation_zero_right] using ereal_limsup_eq_top_iff_forall_exists.mp hS_sup

/-- Bounded perturbation persistence when the unperturbed vector `x` is irregular for `T` and
the Duhamel integral remainder converges to `0` as `t → ∞`. -/
theorem isRelativelyChaoticTrajectory_boundedPert_of_irregular_of_tendsto_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {T S : StronglyContinuousSemigroup X} {B : X →L[ℝ] X}
    (hgen : S.generator = (B : X →ₗ[ℝ] X) +ᵥ T.generator) (x : X)
    (hT : IsIrregularVector T x)
    (hI : Filter.Tendsto (fun t : ℝ ↦
      ‖∫ s in Set.Ioc 0 t, T.realOperator (t - s) (B (S.realOperator s x))‖)
      Filter.atTop (nhds 0)) :
    IsRelativelyChaoticTrajectory S x 0 := by
  obtain ⟨hT_inf, hT_sup⟩ := (isIrregularVector_iff_forall_exists T x).mp hT
  have hS_sup : Filter.limsup (fun t : ℝ ↦ (‖S.realOperator t x‖ : EReal)) Filter.atTop = ⊤ := by
    rw [ereal_limsup_eq_top_iff_forall_exists]
    intro R M
    obtain ⟨T₀, hT₀⟩ :=
      Filter.eventually_atTop.mp (hI.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
    obtain ⟨t, ht, hgt⟩ := hT_sup (R + 1) (max M (max T₀ 0))
    have ht0 : 0 ≤ t := (le_max_right T₀ 0).trans ((le_max_right M _).trans ht)
    have htT₀ : T₀ ≤ t := (le_max_left T₀ 0).trans ((le_max_right M _).trans ht)
    have hI_lt : ‖∫ s in Set.Ioc 0 t, T.realOperator (t - s) (B (S.realOperator s x))‖ < 1 := by
      have hb := hT₀ t htT₀
      rwa [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at hb
    have hduh := realOperator_duhamel_of_generator_eq_vadd hgen x ht0
    have hsub : ‖T.realOperator t x‖ -
        ‖∫ s in Set.Ioc 0 t, T.realOperator (t - s) (B (S.realOperator s x))‖ ≤
        ‖S.realOperator t x‖ := by
      rw [hduh]
      simpa using norm_sub_norm_le (T.realOperator t x)
        (-∫ s in Set.Ioc 0 t, T.realOperator (t - s) (B (S.realOperator s x)))
    exact ⟨t, (le_max_left M _).trans ht, by linarith⟩
  refine isRelativelyChaoticTrajectory_boundedPert_repaired hgen x hS_sup ?_
  have hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ ‖T.realOperator t x‖ +
      ‖∫ s in Set.Ioc 0 t, T.realOperator (t - s) (B (S.realOperator s x))‖ :=
    fun t _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [ereal_liminf_eq_zero_iff_forall_exists hnonneg]
  intro ε hε M
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
    (hI.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
  obtain ⟨t, ht, hlt⟩ := hT_inf (ε / 2) (half_pos hε) (max M T₀)
  have hb := hT₀ t ((le_max_right M T₀).trans ht)
  rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at hb
  exact ⟨t, (le_max_left M T₀).trans ht, (add_lt_add hlt hb).trans_eq (add_halves ε)⟩

/-- Bounded perturbation persistence along a return sequence: if `x` is irregular for `T`,
`limsup_{t → ∞} ‖S.realOperator t x‖ = ⊤`, and along every sequence `seq n → +∞` with
`‖T.realOperator (seq n) x‖ → 0` the Duhamel integral remainder has `liminf = 0`, then `x` is
relatively chaotic for `S`. -/
theorem isRelativelyChaoticTrajectory_boundedPert_of_irregular_of_seq
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {T S : StronglyContinuousSemigroup X} {B : X →L[ℝ] X}
    (hgen : S.generator = (B : X →ₗ[ℝ] X) +ᵥ T.generator) (x : X)
    (hT : IsIrregularVector T x)
    (hS_sup : Filter.limsup (fun t : ℝ ↦ (‖S.realOperator t x‖ : EReal)) Filter.atTop = ⊤)
    (hI : ∀ seq : ℕ → ℝ, Filter.Tendsto seq Filter.atTop Filter.atTop →
      Filter.Tendsto (fun n ↦ ‖T.realOperator (seq n) x‖) Filter.atTop (nhds 0) →
      Filter.liminf (fun n ↦
        (‖∫ s in Set.Ioc 0 (seq n), T.realOperator (seq n - s) (B (S.realOperator s x))‖ : EReal))
        Filter.atTop = 0) :
    IsRelativelyChaoticTrajectory S x 0 := by
  obtain ⟨⟨seq, hseq_top, hseq_T⟩, _⟩ := (isIrregularVector_iff_exists_seq T x).mp hT
  have hseq_I := hI seq hseq_top hseq_T
  refine isRelativelyChaoticTrajectory_boundedPert_repaired hgen x hS_sup ?_
  have hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ ‖T.realOperator t x‖ +
      ‖∫ s in Set.Ioc 0 t, T.realOperator (t - s) (B (S.realOperator s x))‖ :=
    fun t _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [ereal_liminf_eq_zero_iff_forall_exists hnonneg]
  intro ε hε M
  obtain ⟨N₁, hN₁⟩ := Filter.tendsto_atTop_atTop.mp hseq_top (max M 0)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hseq_T (ε / 2) (half_pos hε)
  have hI_freq : ∃ n ≥ max N₁ N₂,
      ‖∫ s in Set.Ioc 0 (seq n), T.realOperator (seq n - s) (B (S.realOperator s x))‖ < ε / 2 := by
    by_contra! hge
    have hle_sSup : (min (ε / 2) 1 : EReal) ≤
        sSup {a : EReal | ∀ᶠ n : ℕ in Filter.atTop,
          a ≤ (‖∫ s in Set.Ioc 0 (seq n),
            T.realOperator (seq n - s) (B (S.realOperator s x))‖ : EReal)} := by
      refine le_sSup ?_
      rw [Set.mem_ofPred_eq, Filter.eventually_atTop]
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      exact EReal.coe_le_coe_iff.mpr ((min_le_left _ _).trans (hge n hn))
    rw [← Filter.liminf_eq, hseq_I] at hle_sSup
    exact (not_le_of_gt (EReal.coe_pos.mpr (lt_min (half_pos hε) zero_lt_one))) hle_sSup
  obtain ⟨n, hn, hI_lt⟩ := hI_freq
  have hT_lt : ‖T.realOperator (seq n) x‖ < ε / 2 := by
    have hd := hN₂ n ((le_max_right N₁ N₂).trans hn)
    rwa [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at hd
  exact ⟨seq n, (le_max_left M 0).trans (hN₁ n ((le_max_left N₁ N₂).trans hn)),
    (add_lt_add hT_lt hI_lt).trans_eq (add_halves ε)⟩

end BoundedPerturbations

end Papers.arxiv_2602_11009

end
