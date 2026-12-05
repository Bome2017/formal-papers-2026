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

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Order.LiminfLimsup
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
public import TauCeti.Analysis.Semigroups.Resolvent.Basic

import TauCeti.Data.EReal.Operations

/-!
# Core Definitions for Relative Chaos of $C_0$-Semigroups

This module defines the fundamental dynamical and topological notions for studying
topology-dependent Devaney chaos and norm-anchored relative chaos of strongly continuous
one-parameter semigroups ($C_0$-semigroups) on Banach spaces.

## Main declarations

- `Papers.arxiv_2602_11009.weakTopology`: the weak topology $\sigma(X, X^\ast)$ induced on a
  normed space $X$ by its continuous dual.
- `Papers.arxiv_2602_11009.IsTopologicallyHypercyclic`,
  `Papers.arxiv_2602_11009.IsHypercyclicSemigroup`,
  `Papers.arxiv_2602_11009.IsWeaklyHypercyclic`: hypercyclicity of a $C_0$-semigroup with
  respect to a topology $\tau$, the norm topology, and the weak topology.
- `Papers.arxiv_2602_11009.periodicPoints`,
  `Papers.arxiv_2602_11009.IsTopologicallyDevaneyChaotic`,
  `Papers.arxiv_2602_11009.IsDevaneyChaoticSemigroup`,
  `Papers.arxiv_2602_11009.IsWeaklyDevaneyChaotic`: periodic points and Devaney chaos of a
  $C_0$-semigroup with respect to $\tau$, the norm topology, and the weak topology.
- `Papers.arxiv_2602_11009.IsReferenceTrajectory`, `Papers.arxiv_2602_11009.deviation`,
  `Papers.arxiv_2602_11009.seminormDeviation`: invariant reference trajectories and deviation
  functions measured in the canonical norm or a physical seminorm.
- `Papers.arxiv_2602_11009.IsRelativelyChaoticTrajectory`,
  `Papers.arxiv_2602_11009.IsSeminormRelativelyChaoticTrajectory`,
  `Papers.arxiv_2602_11009.IsIrregularVector`,
  `Papers.arxiv_2602_11009.relativelyChaoticSet`,
  `Papers.arxiv_2602_11009.IsRelativelyChaoticSemigroup`: extended-real $\liminf$--$\limsup$
  definitions and sequential / $\varepsilon$-$T$ characterizations of irregular vectors and
  relative chaos.
- `Papers.arxiv_2602_11009.IsEquivalentNorm`,
  `Papers.arxiv_2602_11009.seminormVectorTopology`,
  `Papers.arxiv_2602_11009.IsPhysicalTopology`,
  `Papers.arxiv_2602_11009.HasExponentialDichotomy`,
  `Papers.arxiv_2602_11009.HasStableUnstableSplitting`,
  `Papers.arxiv_2602_11009.HasSpectralCoexistence`: physical topologies, invariant splittings,
  and spectral coexistence predicates.

## Source correspondence

- `Chaos_relative_Beyond_topolo.tex` (`arXiv:2602.11009v1`):
  - Section 2 (`sec:preliminaries`), Section 3 (`sec:topology_dependence`),
    Section 4 (`sec:Reftraj`, `def:devaney_tau`, `def:relative_chaos_remedy`, `def:reftraj`,
    `def:deviation`, `def:reltraj`, `def:relchaos_semigroup`),
    Section 5 (`DERE`, irregular vectors, `ass:split`),
    Section 6 (`TIRCR`, physical topology),
    Section 7 (`DRCSUC`, `ass:splitting`, spectral coexistence).

## Formalization Notes

None in the definitions themselves; see `TopologyDependence.lean`,
`RelativeChaosProperties.lean`, `DevaneyAndSplitting.lean`, `RobinPDE.lean`, and
`README.md#formalization-notes`
for counterexamples and repairs to later statements.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2602_11009

open TauCeti.Semigroups

/-! ### Extended-real liminf and limsup characterizations -/

section ERealLimits

/-- For a function `f : ℝ → ℝ` that is nonnegative on `[0, ∞)`, `liminf_{t → ∞} (f t : EReal) = 0`
if and only if `f` enters `(-∞, ε)` at arbitrarily large times for every `ε > 0`. -/
theorem ereal_liminf_eq_zero_iff_forall_exists {f : ℝ → ℝ} (hf : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t) :
    Filter.liminf (fun t : ℝ ↦ (f t : EReal)) Filter.atTop = 0 ↔
      ∀ ε : ℝ, 0 < ε → ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ f t < ε := by
  have hnonneg : (0 : EReal) ≤ Filter.liminf (fun t : ℝ ↦ (f t : EReal)) Filter.atTop := by
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    exact EReal.coe_nonneg.mpr (hf t ht)
  rw [Filter.liminf_eq]
  constructor
  · intro hlim ε hε T
    by_contra! hge
    have hle_sSup : (min ε 1 : EReal) ≤
        sSup {a : EReal | ∀ᶠ t : ℝ in Filter.atTop, a ≤ (f t : EReal)} := by
      refine le_sSup ?_
      rw [Set.mem_ofPred_eq, Filter.eventually_atTop]
      refine ⟨max T 0, fun t ht ↦ ?_⟩
      exact EReal.coe_le_coe_iff.mpr ((min_le_left ε 1).trans (hge t ((le_max_left T 0).trans ht)))
    rw [hlim] at hle_sSup
    have hpos : (0 : EReal) < (min ε 1 : EReal) := EReal.coe_pos.mpr (lt_min hε zero_lt_one)
    exact (not_le_of_gt hpos) hle_sSup
  · intro hfreq
    refine le_antisymm ?_ (by simpa [Filter.liminf_eq] using hnonneg)
    refine sSup_le ?_
    rintro a ha
    by_contra! ha_pos
    rcases eq_or_ne a ⊤ with rfl | ha_top
    · rw [Set.mem_ofPred_eq, Filter.eventually_atTop] at ha
      obtain ⟨T, hT⟩ := ha
      exact (not_le_of_gt (EReal.coe_lt_top (f T))) (hT T le_rfl)
    · obtain ⟨ε, hε_pos, hε_le⟩ : ∃ ε : ℝ, 0 < ε ∧ (ε : EReal) ≤ a := by
        cases a using EReal.rec with
        | bot => exact absurd ha_pos (not_lt_of_ge bot_le)
        | top => exact absurd rfl ha_top
        | coe r => exact ⟨r, EReal.coe_pos.mp ha_pos, le_rfl⟩
      rw [Set.mem_ofPred_eq, Filter.eventually_atTop] at ha
      obtain ⟨T, hT⟩ := ha
      obtain ⟨t, htT, hft⟩ := hfreq ε hε_pos T
      exact (not_le_of_gt (EReal.coe_lt_coe_iff.mpr hft)) (hε_le.trans (hT t htT))

/-- For a function `f : ℝ → ℝ` that is nonnegative on `[0, ∞)`, `liminf_{t → ∞} (f t : EReal) = 0`
if and only if there exists a sequence `seq n → +∞` with `f (seq n) → 0`. -/
theorem ereal_liminf_eq_zero_iff_exists_seq {f : ℝ → ℝ} (hf : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t) :
    Filter.liminf (fun t : ℝ ↦ (f t : EReal)) Filter.atTop = 0 ↔
      ∃ seq : ℕ → ℝ, Filter.Tendsto seq Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun n : ℕ ↦ f (seq n)) Filter.atTop (nhds 0) := by
  rw [ereal_liminf_eq_zero_iff_forall_exists hf]
  constructor
  · intro hfreq
    have hstep : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧ f t < 1 / ((n : ℝ) + 1) :=
      fun n ↦ hfreq (1 / ((n : ℝ) + 1)) (by positivity) (n : ℝ)
    choose seq hseq_ge hseq_lt using hstep
    refine ⟨seq, Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_, ?_⟩
    · obtain ⟨N, hN⟩ := exists_nat_ge B
      exact ⟨N, fun n hn ↦ hN.trans ((Nat.cast_le.mpr hn).trans (hseq_ge n))⟩
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hn0 : 0 ≤ seq n := (Nat.cast_nonneg n).trans (hseq_ge n)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf (seq n) hn0)]
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      exact (hseq_lt n).trans (hdiv.trans_lt hN)
  · rintro ⟨seq, hseq_top, hseq_zero⟩ ε hε T
    rw [Metric.tendsto_atTop] at hseq_zero
    obtain ⟨N₁, hN₁⟩ := hseq_zero ε hε
    obtain ⟨N₂, hN₂⟩ := Filter.tendsto_atTop_atTop.mp hseq_top (max T 0)
    set n := max N₁ N₂
    have hnT : max T 0 ≤ seq n := hN₂ n (le_max_right N₁ N₂)
    have hnn : 0 ≤ seq n := (le_max_right T 0).trans hnT
    have hdist := hN₁ n (le_max_left N₁ N₂)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf (seq n) hnn)] at hdist
    exact ⟨seq n, (le_max_left T 0).trans hnT, hdist⟩

/-- For any function `f : ℝ → ℝ`, `limsup_{t → ∞} (f t : EReal) = ⊤` if and only if `f` exceeds
every real bound `R` at arbitrarily large times. -/
theorem ereal_limsup_eq_top_iff_forall_exists {f : ℝ → ℝ} :
    Filter.limsup (fun t : ℝ ↦ (f t : EReal)) Filter.atTop = ⊤ ↔
      ∀ R : ℝ, ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ R < f t := by
  rw [Filter.limsup_eq]
  constructor
  · intro hlim R T
    by_contra! hle
    have hsInf_le :
        sInf {a : EReal | ∀ᶠ t : ℝ in Filter.atTop, (f t : EReal) ≤ a} ≤ (R : EReal) :=
      sInf_le (Filter.eventually_atTop.mpr ⟨T, fun t ht ↦ EReal.coe_le_coe_iff.mpr (hle t ht)⟩)
    rw [hlim] at hsInf_le
    exact (not_le_of_gt (EReal.coe_lt_top R)) hsInf_le
  · intro hunb
    rw [eq_top_iff]
    refine le_sInf ?_
    rintro a ha
    rcases eq_or_ne a ⊤ with rfl | ha_top
    · exact le_rfl
    · obtain ⟨R, hle_R⟩ : ∃ R : ℝ, a ≤ (R : EReal) := by
        cases a using EReal.rec with
        | bot => exact ⟨0, bot_le⟩
        | top => exact absurd rfl ha_top
        | coe r => exact ⟨r, le_rfl⟩
      rw [Set.mem_ofPred_eq, Filter.eventually_atTop] at ha
      obtain ⟨T, hT⟩ := ha
      obtain ⟨t, htT, hft⟩ := hunb R T
      exact absurd ((hT t htT).trans hle_R) (not_le_of_gt (EReal.coe_lt_coe_iff.mpr hft))

/-- For any function `f : ℝ → ℝ`, `limsup_{t → ∞} (f t : EReal) = ⊤` if and only if there exists
a sequence `seq n → +∞` with `f (seq n) → +∞`. -/
theorem ereal_limsup_eq_top_iff_exists_seq {f : ℝ → ℝ} :
    Filter.limsup (fun t : ℝ ↦ (f t : EReal)) Filter.atTop = ⊤ ↔
      ∃ seq : ℕ → ℝ, Filter.Tendsto seq Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun n : ℕ ↦ f (seq n)) Filter.atTop Filter.atTop := by
  rw [ereal_limsup_eq_top_iff_forall_exists]
  constructor
  · intro hunb
    have hstep : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧ (n : ℝ) < f t :=
      fun n ↦ hunb (n : ℝ) (n : ℝ)
    choose seq hseq_ge hseq_gt using hstep
    refine ⟨seq, Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_,
      Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_⟩
    · obtain ⟨N, hN⟩ := exists_nat_ge B
      exact ⟨N, fun n hn ↦ hN.trans ((Nat.cast_le.mpr hn).trans (hseq_ge n))⟩
    · obtain ⟨N, hN⟩ := exists_nat_ge B
      exact ⟨N, fun n hn ↦ hN.trans ((Nat.cast_le.mpr hn).trans (hseq_gt n).le)⟩
  · rintro ⟨seq, hseq_top, hseq_inf⟩ R T
    obtain ⟨N₁, hN₁⟩ := Filter.tendsto_atTop_atTop.mp hseq_top T
    obtain ⟨N₂, hN₂⟩ := Filter.tendsto_atTop_atTop.mp hseq_inf (R + 1)
    set n := max N₁ N₂
    exact ⟨seq n, hN₁ n (le_max_left N₁ N₂), by linarith [hN₂ n (le_max_right N₁ N₂)]⟩

end ERealLimits

/-! ### Weak topology on a normed space -/

section WeakTopology

/-- The weak topology $\sigma(X, X^\ast)$ on a normed space $X$ over $\mathbb{K}$ (`ℝ` or `ℂ`),
defined as the topology induced by the canonical map into `WeakSpace 𝕜 X`. -/
@[instance_reducible]
def weakTopology (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    TopologicalSpace X :=
  TopologicalSpace.induced (toWeakSpace 𝕜 X) inferInstance

/-- Definitional equation for `weakTopology`. -/
theorem weakTopology_def (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    weakTopology 𝕜 X = TopologicalSpace.induced (toWeakSpace 𝕜 X) inferInstance :=
  rfl

/-- The norm topology on $X$ is finer than the weak topology $\sigma(X, X^\ast)$. -/
theorem norm_le_weakTopology (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    (inferInstance : TopologicalSpace X) ≤ weakTopology 𝕜 X := by
  rw [weakTopology_def, ← continuous_iff_le_induced]
  exact (toWeakSpaceCLM 𝕜 X).continuous

/-- The weak topology $\sigma(X, X^\ast)$ is the coarsest topology on $X$ for which all continuous
linear functionals $f \in X^\ast$ are continuous. -/
theorem weakTopology_eq_iInf (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    weakTopology 𝕜 X = ⨅ f : StrongDual 𝕜 X, TopologicalSpace.induced f inferInstance := by
  rw [weakTopology_def]
  change TopologicalSpace.induced (toWeakSpace 𝕜 X)
    (TopologicalSpace.induced (fun x : WeakSpace 𝕜 X ↦ fun f : StrongDual 𝕜 X ↦ f x)
      (⨅ f : StrongDual 𝕜 X, TopologicalSpace.induced (Function.eval f) inferInstance)) = _
  rw [induced_iInf, induced_iInf]
  refine iInf_congr fun f ↦ ?_
  rw [induced_compose, induced_compose]
  rfl

/-- Every continuous linear functional $f \in X^\ast$ is continuous with respect to
`weakTopology 𝕜 X`. -/
theorem continuous_strongDual_weakTopology (𝕜 X : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (f : StrongDual 𝕜 X) :
    @Continuous X 𝕜 (weakTopology 𝕜 X) inferInstance f := by
  rw [weakTopology_eq_iInf]
  exact continuous_iInf_dom (i := f) continuous_induced_dom

/-- Equivalence between `weakTopology 𝕜 X`-continuity and `WeakSpace 𝕜 X`-continuity. -/
theorem continuous_toWeakSpace_weakTopology (𝕜 X : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    @Continuous X (WeakSpace 𝕜 X) (weakTopology 𝕜 X) inferInstance (toWeakSpace 𝕜 X) :=
  continuous_induced_dom

/-- Density in `weakTopology 𝕜 X` is equivalent to density of the image in `WeakSpace 𝕜 X`. -/
theorem dense_weakTopology_iff (𝕜 : Type*) {X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (s : Set X) :
    @Dense X (weakTopology 𝕜 X) s ↔ Dense (⇑(toWeakSpace 𝕜 X) '' s) := by
  rw [@dense_iff_inter_open X (weakTopology 𝕜 X), dense_iff_inter_open]
  simp only [isOpen_induced_iff]
  constructor
  · rintro hs V hV ⟨y, hyV⟩
    obtain ⟨x, rfl⟩ := (toWeakSpace 𝕜 X).surjective y
    obtain ⟨z, hzV, hzs⟩ := hs (toWeakSpace 𝕜 X ⁻¹' V) ⟨V, hV, rfl⟩ ⟨x, hyV⟩
    exact ⟨toWeakSpace 𝕜 X z, hzV, Set.mem_image_of_mem _ hzs⟩
  · rintro hs U ⟨V, hV, rfl⟩ ⟨x, hxV⟩
    obtain ⟨y, hzV, ⟨z, hzs, rfl⟩⟩ := hs V hV ⟨toWeakSpace 𝕜 X x, hxV⟩
    exact ⟨z, hzV, hzs⟩

end WeakTopology

/-! ### Topological hypercyclicity, periodic points, and Devaney chaos -/

section TopologicalChaos

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A $C_0$-semigroup `S` on `X` is `τ`-hypercyclic if there exists `x : X` whose forward orbit
`{S.realOperator t x | 0 ≤ t}` is dense in `(X, τ)`. -/
def IsTopologicallyHypercyclic (τ : TopologicalSpace X) (S : StronglyContinuousSemigroup X) :
    Prop :=
  ∃ x : X, @Dense X τ {y : X | ∃ t : ℝ, 0 ≤ t ∧ S.realOperator t x = y}

/-- Definitional equation for `IsTopologicallyHypercyclic`. -/
theorem isTopologicallyHypercyclic_def (τ : TopologicalSpace X)
    (S : StronglyContinuousSemigroup X) :
    IsTopologicallyHypercyclic τ S =
      (∃ x : X, @Dense X τ {y : X | ∃ t : ℝ, 0 ≤ t ∧ S.realOperator t x = y}) :=
  rfl

/-- Logical unfolding of `IsTopologicallyHypercyclic`. -/
@[simp, grind =]
theorem isTopologicallyHypercyclic_iff (τ : TopologicalSpace X)
    (S : StronglyContinuousSemigroup X) :
    IsTopologicallyHypercyclic τ S ↔
      ∃ x : X, @Dense X τ {y : X | ∃ t : ℝ, 0 ≤ t ∧ S.realOperator t x = y} :=
  Iff.rfl

/-- Forward orbit set equality between `0 ≤ t` on `realOperator` and `t : ℝ≥0`. -/
theorem orbit_realOperator_eq_range_nnreal (S : StronglyContinuousSemigroup X) (x : X) :
    {y : X | ∃ t : ℝ, 0 ≤ t ∧ S.realOperator t x = y} = Set.range (fun t : ℝ≥0 ↦ S t x) := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t.toNNReal, ?_⟩
    dsimp only
    rw [← S.realOperator_coe, Real.coe_toNNReal t ht]
  · rintro ⟨t, rfl⟩
    exact ⟨t, t.coe_nonneg, by rw [S.realOperator_coe]⟩

/-- Characterization of `τ`-hypercyclicity using `ℝ≥0` times. -/
theorem isTopologicallyHypercyclic_iff_nnreal (τ : TopologicalSpace X)
    (S : StronglyContinuousSemigroup X) :
    IsTopologicallyHypercyclic τ S ↔
      ∃ x : X, @Dense X τ (Set.range (fun t : ℝ≥0 ↦ S t x)) := by
  simp only [isTopologicallyHypercyclic_iff, orbit_realOperator_eq_range_nnreal]

/-- A $C_0$-semigroup `S` is hypercyclic if it is hypercyclic for the norm topology on `X`. -/
def IsHypercyclicSemigroup (S : StronglyContinuousSemigroup X) : Prop :=
  IsTopologicallyHypercyclic inferInstance S

/-- Definitional equation for `IsHypercyclicSemigroup`. -/
theorem isHypercyclicSemigroup_def (S : StronglyContinuousSemigroup X) :
    IsHypercyclicSemigroup S = IsTopologicallyHypercyclic inferInstance S :=
  rfl

/-- Logical unfolding of `IsHypercyclicSemigroup`. -/
@[simp, grind =]
theorem isHypercyclicSemigroup_iff (S : StronglyContinuousSemigroup X) :
    IsHypercyclicSemigroup S ↔
      ∃ x : X, Dense {y : X | ∃ t : ℝ, 0 ≤ t ∧ S.realOperator t x = y} :=
  Iff.rfl

/-- The set of periodic points `{x : X | ∃ t₀ > 0, S.realOperator t₀ x = x}` of `S`. -/
def periodicPoints (S : StronglyContinuousSemigroup X) : Set X :=
  {x : X | ∃ t₀ : ℝ, 0 < t₀ ∧ S.realOperator t₀ x = x}

/-- Definitional equation for `periodicPoints`. -/
theorem periodicPoints_def (S : StronglyContinuousSemigroup X) :
    periodicPoints S = {x : X | ∃ t₀ : ℝ, 0 < t₀ ∧ S.realOperator t₀ x = x} :=
  rfl

/-- Membership characterization for `periodicPoints`. -/
@[simp, grind =]
theorem mem_periodicPoints_iff (S : StronglyContinuousSemigroup X) (x : X) :
    x ∈ periodicPoints S ↔ ∃ t₀ : ℝ, 0 < t₀ ∧ S.realOperator t₀ x = x :=
  Iff.rfl

/-- Membership characterization for `periodicPoints` in terms of `ℝ≥0`. -/
theorem mem_periodicPoints_iff_nnreal (S : StronglyContinuousSemigroup X) (x : X) :
    x ∈ periodicPoints S ↔ ∃ t₀ : ℝ≥0, 0 < t₀ ∧ S t₀ x = x := by
  rw [mem_periodicPoints_iff]
  constructor
  · rintro ⟨t₀, ht₀, hx⟩
    exact ⟨t₀.toNNReal, Real.toNNReal_pos.mpr ht₀,
      by rw [← S.realOperator_coe, Real.coe_toNNReal t₀ ht₀.le, hx]⟩
  · rintro ⟨t₀, ht₀, hx⟩
    exact ⟨t₀, ht₀, by rw [S.realOperator_coe, hx]⟩

/-- Zero is always a periodic point of any $C_0$-semigroup. -/
theorem zero_mem_periodicPoints (S : StronglyContinuousSemigroup X) :
    (0 : X) ∈ periodicPoints S :=
  ⟨1, zero_lt_one, map_zero (S.realOperator 1)⟩

/-- A $C_0$-semigroup `S` is Devaney chaotic with respect to a topology `τ` on `X` if it is
`τ`-hypercyclic and its set of periodic points is `τ`-dense in `X`. -/
def IsTopologicallyDevaneyChaotic (τ : TopologicalSpace X) (S : StronglyContinuousSemigroup X) :
    Prop :=
  IsTopologicallyHypercyclic τ S ∧ @Dense X τ (periodicPoints S)

/-- Definitional equation for `IsTopologicallyDevaneyChaotic`. -/
theorem isTopologicallyDevaneyChaotic_def (τ : TopologicalSpace X)
    (S : StronglyContinuousSemigroup X) :
    IsTopologicallyDevaneyChaotic τ S =
      (IsTopologicallyHypercyclic τ S ∧ @Dense X τ (periodicPoints S)) :=
  rfl

/-- Logical unfolding of `IsTopologicallyDevaneyChaotic`. -/
@[simp, grind =]
theorem isTopologicallyDevaneyChaotic_iff (τ : TopologicalSpace X)
    (S : StronglyContinuousSemigroup X) :
    IsTopologicallyDevaneyChaotic τ S ↔
      IsTopologicallyHypercyclic τ S ∧ @Dense X τ (periodicPoints S) :=
  Iff.rfl

/-- A $C_0$-semigroup `S` is Devaney chaotic if it is Devaney chaotic for the norm topology. -/
def IsDevaneyChaoticSemigroup (S : StronglyContinuousSemigroup X) : Prop :=
  IsTopologicallyDevaneyChaotic inferInstance S

/-- Definitional equation for `IsDevaneyChaoticSemigroup`. -/
theorem isDevaneyChaoticSemigroup_def (S : StronglyContinuousSemigroup X) :
    IsDevaneyChaoticSemigroup S = IsTopologicallyDevaneyChaotic inferInstance S :=
  rfl

/-- Logical unfolding of `IsDevaneyChaoticSemigroup`. -/
@[simp, grind =]
theorem isDevaneyChaoticSemigroup_iff (S : StronglyContinuousSemigroup X) :
    IsDevaneyChaoticSemigroup S ↔
      IsHypercyclicSemigroup S ∧ Dense (periodicPoints S) :=
  Iff.rfl

end TopologicalChaos

section WeakTopologicalChaos

/-- A $C_0$-semigroup `S` on a normed space over `𝕜` is weakly hypercyclic if it is hypercyclic
for the weak topology `weakTopology 𝕜 X`. -/
def IsWeaklyHypercyclic (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedSpace 𝕜 X] (S : StronglyContinuousSemigroup X) : Prop :=
  IsTopologicallyHypercyclic (weakTopology 𝕜 X) S

/-- Definitional equation for `IsWeaklyHypercyclic`. -/
theorem isWeaklyHypercyclic_def (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedSpace 𝕜 X] (S : StronglyContinuousSemigroup X) :
    IsWeaklyHypercyclic 𝕜 S = IsTopologicallyHypercyclic (weakTopology 𝕜 X) S :=
  rfl

/-- Logical unfolding of `IsWeaklyHypercyclic`. -/
@[simp, grind =]
theorem isWeaklyHypercyclic_iff (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedSpace 𝕜 X] (S : StronglyContinuousSemigroup X) :
    IsWeaklyHypercyclic 𝕜 S ↔
      ∃ x : X, @Dense X (weakTopology 𝕜 X) {y : X | ∃ t : ℝ, 0 ≤ t ∧ S.realOperator t x = y} :=
  Iff.rfl

/-- A $C_0$-semigroup `S` on a normed space over `𝕜` is weakly Devaney chaotic if it is
Devaney chaotic for the weak topology `weakTopology 𝕜 X`. -/
def IsWeaklyDevaneyChaotic (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedSpace 𝕜 X] (S : StronglyContinuousSemigroup X) : Prop :=
  IsTopologicallyDevaneyChaotic (weakTopology 𝕜 X) S

/-- Definitional equation for `IsWeaklyDevaneyChaotic`. -/
theorem isWeaklyDevaneyChaotic_def (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedSpace 𝕜 X] (S : StronglyContinuousSemigroup X) :
    IsWeaklyDevaneyChaotic 𝕜 S = IsTopologicallyDevaneyChaotic (weakTopology 𝕜 X) S :=
  rfl

/-- Logical unfolding of `IsWeaklyDevaneyChaotic`. -/
@[simp, grind =]
theorem isWeaklyDevaneyChaotic_iff (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedSpace 𝕜 X] (S : StronglyContinuousSemigroup X) :
    IsWeaklyDevaneyChaotic 𝕜 S ↔
      IsWeaklyHypercyclic 𝕜 S ∧ @Dense X (weakTopology 𝕜 X) (periodicPoints S) :=
  Iff.rfl

end WeakTopologicalChaos

/-! ### Reference trajectories, deviations, irregular vectors, and relative chaos -/

section RelativeChaos

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A state `uRef : X` generates a reference trajectory for `S` if it is invariant under `S`:
`S.realOperator t uRef = uRef` for all `t ≥ 0`. -/
def IsReferenceTrajectory (S : StronglyContinuousSemigroup X) (uRef : X) : Prop :=
  ∀ t : ℝ, 0 ≤ t → S.realOperator t uRef = uRef

/-- Definitional equation for `IsReferenceTrajectory`. -/
theorem isReferenceTrajectory_def (S : StronglyContinuousSemigroup X) (uRef : X) :
    IsReferenceTrajectory S uRef = (∀ t : ℝ, 0 ≤ t → S.realOperator t uRef = uRef) :=
  rfl

/-- Logical unfolding of `IsReferenceTrajectory`. -/
@[simp, grind =]
theorem isReferenceTrajectory_iff (S : StronglyContinuousSemigroup X) (uRef : X) :
    IsReferenceTrajectory S uRef ↔ ∀ t : ℝ, 0 ≤ t → S.realOperator t uRef = uRef :=
  Iff.rfl

/-- Nonnegative-time characterization of `IsReferenceTrajectory`. -/
theorem isReferenceTrajectory_iff_nnreal (S : StronglyContinuousSemigroup X) (uRef : X) :
    IsReferenceTrajectory S uRef ↔ ∀ t : ℝ≥0, S t uRef = uRef := by
  constructor
  · intro h t
    simpa only [S.realOperator_coe] using h t t.coe_nonneg
  · intro h t ht
    rw [← Real.coe_toNNReal t ht, S.realOperator_coe]
    exact h t.toNNReal

/-- Zero is always a reference trajectory. -/
theorem isReferenceTrajectory_zero (S : StronglyContinuousSemigroup X) :
    IsReferenceTrajectory S 0 :=
  fun t _ ↦ map_zero (S.realOperator t)

/-- The norm deviation `D_{u₀, uRef}(t) = ‖S(t) u₀ - S(t) uRef‖` between two trajectories of `S`. -/
def deviation (S : StronglyContinuousSemigroup X) (u₀ uRef : X) (t : ℝ) : ℝ :=
  ‖S.realOperator t u₀ - S.realOperator t uRef‖

/-- Definitional equation for `deviation`. -/
theorem deviation_def (S : StronglyContinuousSemigroup X) (u₀ uRef : X) (t : ℝ) :
    deviation S u₀ uRef t = ‖S.realOperator t u₀ - S.realOperator t uRef‖ :=
  rfl

/-- The deviation function is always nonnegative. -/
theorem deviation_nonneg (S : StronglyContinuousSemigroup X) (u₀ uRef : X) (t : ℝ) :
    0 ≤ deviation S u₀ uRef t :=
  norm_nonneg _

/-- Deviation relative to `0` is the trajectory norm. -/
@[simp]
theorem deviation_zero_right (S : StronglyContinuousSemigroup X) (u₀ : X) (t : ℝ) :
    deviation S u₀ 0 t = ‖S.realOperator t u₀‖ := by
  simp [deviation_def]

/-- Deviation relative to an invariant reference trajectory reduces to `‖S(t) u₀ - uRef‖`. -/
theorem deviation_eq_norm_sub_of_isReferenceTrajectory {S : StronglyContinuousSemigroup X}
    {uRef : X} (href : IsReferenceTrajectory S uRef) (u₀ : X) {t : ℝ} (ht : 0 ≤ t) :
    deviation S u₀ uRef t = ‖S.realOperator t u₀ - uRef‖ := by
  rw [deviation_def, href t ht]

/-- Deviation measured with respect to an arbitrary real seminorm `p` on `X`. -/
def seminormDeviation (p : Seminorm ℝ X) (S : StronglyContinuousSemigroup X)
    (u₀ uRef : X) (t : ℝ) : ℝ :=
  p (S.realOperator t u₀ - S.realOperator t uRef)

/-- Definitional equation for `seminormDeviation`. -/
theorem seminormDeviation_def (p : Seminorm ℝ X) (S : StronglyContinuousSemigroup X)
    (u₀ uRef : X) (t : ℝ) :
    seminormDeviation p S u₀ uRef t = p (S.realOperator t u₀ - S.realOperator t uRef) :=
  rfl

/-- Seminorm deviation is always nonnegative. -/
theorem seminormDeviation_nonneg (p : Seminorm ℝ X) (S : StronglyContinuousSemigroup X)
    (u₀ uRef : X) (t : ℝ) :
    0 ≤ seminormDeviation p S u₀ uRef t :=
  apply_nonneg p _

/-- For the canonical norm seminorm, `seminormDeviation` equals `deviation`. -/
@[simp]
theorem seminormDeviation_normSeminorm (S : StronglyContinuousSemigroup X) (u₀ uRef : X) (t : ℝ) :
    seminormDeviation (normSeminorm ℝ X) S u₀ uRef t = deviation S u₀ uRef t :=
  rfl

/-- A trajectory issued from `u₀` is chaotic relative to `uRef` if its deviation has
`liminf_{t → ∞} D(t) = 0` and `limsup_{t → ∞} D(t) = +∞`. -/
def IsRelativelyChaoticTrajectory (S : StronglyContinuousSemigroup X) (u₀ uRef : X) : Prop :=
  Filter.liminf (fun t : ℝ ↦ (deviation S u₀ uRef t : EReal)) Filter.atTop = 0 ∧
    Filter.limsup (fun t : ℝ ↦ (deviation S u₀ uRef t : EReal)) Filter.atTop = ⊤

/-- Definitional equation for `IsRelativelyChaoticTrajectory`. -/
theorem isRelativelyChaoticTrajectory_def (S : StronglyContinuousSemigroup X) (u₀ uRef : X) :
    IsRelativelyChaoticTrajectory S u₀ uRef =
      (Filter.liminf (fun t : ℝ ↦ (deviation S u₀ uRef t : EReal)) Filter.atTop = 0 ∧
        Filter.limsup (fun t : ℝ ↦ (deviation S u₀ uRef t : EReal)) Filter.atTop = ⊤) :=
  rfl

/-- Logical unfolding of `IsRelativelyChaoticTrajectory`. -/
@[simp, grind =]
theorem isRelativelyChaoticTrajectory_iff (S : StronglyContinuousSemigroup X) (u₀ uRef : X) :
    IsRelativelyChaoticTrajectory S u₀ uRef ↔
      Filter.liminf (fun t : ℝ ↦ (deviation S u₀ uRef t : EReal)) Filter.atTop = 0 ∧
        Filter.limsup (fun t : ℝ ↦ (deviation S u₀ uRef t : EReal)) Filter.atTop = ⊤ :=
  Iff.rfl

/-- Quantitative `ε`-`T` and `R`-`T` characterization of `IsRelativelyChaoticTrajectory`. -/
theorem isRelativelyChaoticTrajectory_iff_forall_exists (S : StronglyContinuousSemigroup X)
    (u₀ uRef : X) :
    IsRelativelyChaoticTrajectory S u₀ uRef ↔
      (∀ ε : ℝ, 0 < ε → ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ deviation S u₀ uRef t < ε) ∧
      (∀ R : ℝ, ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ R < deviation S u₀ uRef t) := by
  rw [isRelativelyChaoticTrajectory_iff,
    ereal_liminf_eq_zero_iff_forall_exists (fun t _ ↦ deviation_nonneg S u₀ uRef t),
    ereal_limsup_eq_top_iff_forall_exists]

/-- Sequential characterization of `IsRelativelyChaoticTrajectory`. -/
theorem isRelativelyChaoticTrajectory_iff_exists_seq (S : StronglyContinuousSemigroup X)
    (u₀ uRef : X) :
    IsRelativelyChaoticTrajectory S u₀ uRef ↔
      (∃ seq₁ : ℕ → ℝ, Filter.Tendsto seq₁ Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun n ↦ deviation S u₀ uRef (seq₁ n)) Filter.atTop (nhds 0)) ∧
      (∃ seq₂ : ℕ → ℝ, Filter.Tendsto seq₂ Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun n ↦ deviation S u₀ uRef (seq₂ n)) Filter.atTop Filter.atTop) := by
  rw [isRelativelyChaoticTrajectory_iff,
    ereal_liminf_eq_zero_iff_exists_seq (fun t _ ↦ deviation_nonneg S u₀ uRef t),
    ereal_limsup_eq_top_iff_exists_seq]

/-- A trajectory issued from `u₀` is relatively chaotic with respect to `uRef` and a physical
seminorm `p` if its `p`-deviation has `liminf = 0` and `limsup = +∞`. -/
def IsSeminormRelativelyChaoticTrajectory (p : Seminorm ℝ X) (S : StronglyContinuousSemigroup X)
    (u₀ uRef : X) : Prop :=
  Filter.liminf (fun t : ℝ ↦ (seminormDeviation p S u₀ uRef t : EReal)) Filter.atTop = 0 ∧
    Filter.limsup (fun t : ℝ ↦ (seminormDeviation p S u₀ uRef t : EReal)) Filter.atTop = ⊤

/-- Definitional equation for `IsSeminormRelativelyChaoticTrajectory`. -/
theorem isSeminormRelativelyChaoticTrajectory_def (p : Seminorm ℝ X)
    (S : StronglyContinuousSemigroup X) (u₀ uRef : X) :
    IsSeminormRelativelyChaoticTrajectory p S u₀ uRef =
      (Filter.liminf (fun t : ℝ ↦ (seminormDeviation p S u₀ uRef t : EReal)) Filter.atTop = 0 ∧
        Filter.limsup (fun t : ℝ ↦ (seminormDeviation p S u₀ uRef t : EReal)) Filter.atTop = ⊤) :=
  rfl

/-- Quantitative characterization of `IsSeminormRelativelyChaoticTrajectory`. -/
theorem isSeminormRelativelyChaoticTrajectory_iff_forall_exists (p : Seminorm ℝ X)
    (S : StronglyContinuousSemigroup X) (u₀ uRef : X) :
    IsSeminormRelativelyChaoticTrajectory p S u₀ uRef ↔
      (∀ ε : ℝ, 0 < ε → ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ seminormDeviation p S u₀ uRef t < ε) ∧
      (∀ R : ℝ, ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ R < seminormDeviation p S u₀ uRef t) := by
  rw [IsSeminormRelativelyChaoticTrajectory,
    ereal_liminf_eq_zero_iff_forall_exists (fun t _ ↦ seminormDeviation_nonneg p S u₀ uRef t),
    ereal_limsup_eq_top_iff_forall_exists]

/-- For the canonical norm seminorm, `IsSeminormRelativelyChaoticTrajectory` coincides with
`IsRelativelyChaoticTrajectory`. -/
@[simp]
theorem isSeminormRelativelyChaoticTrajectory_normSeminorm (S : StronglyContinuousSemigroup X)
    (u₀ uRef : X) :
    IsSeminormRelativelyChaoticTrajectory (normSeminorm ℝ X) S u₀ uRef ↔
      IsRelativelyChaoticTrajectory S u₀ uRef :=
  Iff.rfl

/-- A vector `x : X` is irregular for `S` if `liminf_{t → ∞} ‖S(t) x‖ = 0` and
`limsup_{t → ∞} ‖S(t) x‖ = +∞`. -/
def IsIrregularVector (S : StronglyContinuousSemigroup X) (x : X) : Prop :=
  Filter.liminf (fun t : ℝ ↦ (‖S.realOperator t x‖ : EReal)) Filter.atTop = 0 ∧
    Filter.limsup (fun t : ℝ ↦ (‖S.realOperator t x‖ : EReal)) Filter.atTop = ⊤

/-- Definitional equation for `IsIrregularVector`. -/
theorem isIrregularVector_def (S : StronglyContinuousSemigroup X) (x : X) :
    IsIrregularVector S x =
      (Filter.liminf (fun t : ℝ ↦ (‖S.realOperator t x‖ : EReal)) Filter.atTop = 0 ∧
        Filter.limsup (fun t : ℝ ↦ (‖S.realOperator t x‖ : EReal)) Filter.atTop = ⊤) :=
  rfl

/-- Logical unfolding of `IsIrregularVector`. -/
@[simp, grind =]
theorem isIrregularVector_iff (S : StronglyContinuousSemigroup X) (x : X) :
    IsIrregularVector S x ↔
      Filter.liminf (fun t : ℝ ↦ (‖S.realOperator t x‖ : EReal)) Filter.atTop = 0 ∧
        Filter.limsup (fun t : ℝ ↦ (‖S.realOperator t x‖ : EReal)) Filter.atTop = ⊤ :=
  Iff.rfl

/-- A vector `x` is irregular for `S` if and only if its trajectory is chaotic relative to `0`. -/
theorem isIrregularVector_iff_isRelativelyChaoticTrajectory_zero
    (S : StronglyContinuousSemigroup X) (x : X) :
    IsIrregularVector S x ↔ IsRelativelyChaoticTrajectory S x 0 := by
  simp only [IsIrregularVector, IsRelativelyChaoticTrajectory, deviation_zero_right]

/-- Quantitative characterization of `IsIrregularVector`. -/
theorem isIrregularVector_iff_forall_exists (S : StronglyContinuousSemigroup X) (x : X) :
    IsIrregularVector S x ↔
      (∀ ε : ℝ, 0 < ε → ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ ‖S.realOperator t x‖ < ε) ∧
      (∀ R : ℝ, ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ R < ‖S.realOperator t x‖) := by
  rw [isIrregularVector_iff_isRelativelyChaoticTrajectory_zero,
    isRelativelyChaoticTrajectory_iff_forall_exists]
  simp only [deviation_zero_right]

/-- Sequential characterization of `IsIrregularVector`. -/
theorem isIrregularVector_iff_exists_seq (S : StronglyContinuousSemigroup X) (x : X) :
    IsIrregularVector S x ↔
      (∃ seq₁ : ℕ → ℝ, Filter.Tendsto seq₁ Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun n ↦ ‖S.realOperator (seq₁ n) x‖) Filter.atTop (nhds 0)) ∧
      (∃ seq₂ : ℕ → ℝ, Filter.Tendsto seq₂ Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun n ↦ ‖S.realOperator (seq₂ n) x‖) Filter.atTop Filter.atTop) := by
  rw [isIrregularVector_iff_isRelativelyChaoticTrajectory_zero,
    isRelativelyChaoticTrajectory_iff_exists_seq]
  simp only [deviation_zero_right]

/-- The set `C_rel(uRef)` of initial data whose trajectories are chaotic relative to `uRef`. -/
def relativelyChaoticSet (S : StronglyContinuousSemigroup X) (uRef : X) : Set X :=
  {u₀ : X | IsRelativelyChaoticTrajectory S u₀ uRef}

/-- Definitional equation for `relativelyChaoticSet`. -/
theorem relativelyChaoticSet_def (S : StronglyContinuousSemigroup X) (uRef : X) :
    relativelyChaoticSet S uRef = {u₀ : X | IsRelativelyChaoticTrajectory S u₀ uRef} :=
  rfl

/-- Membership characterization for `relativelyChaoticSet`. -/
@[simp, grind =]
theorem mem_relativelyChaoticSet_iff (S : StronglyContinuousSemigroup X) (u₀ uRef : X) :
    u₀ ∈ relativelyChaoticSet S uRef ↔ IsRelativelyChaoticTrajectory S u₀ uRef :=
  Iff.rfl

/-- A $C_0$-semigroup `S` is chaotic relative to `uRef` if `relativelyChaoticSet S uRef` is dense
in `X` with respect to the norm topology. -/
def IsRelativelyChaoticSemigroup (S : StronglyContinuousSemigroup X) (uRef : X) : Prop :=
  Dense (relativelyChaoticSet S uRef)

/-- Definitional equation for `IsRelativelyChaoticSemigroup`. -/
theorem isRelativelyChaoticSemigroup_def (S : StronglyContinuousSemigroup X) (uRef : X) :
    IsRelativelyChaoticSemigroup S uRef = Dense (relativelyChaoticSet S uRef) :=
  rfl

/-- Logical unfolding of `IsRelativelyChaoticSemigroup`. -/
@[simp, grind =]
theorem isRelativelyChaoticSemigroup_iff (S : StronglyContinuousSemigroup X) (uRef : X) :
    IsRelativelyChaoticSemigroup S uRef ↔ Dense (relativelyChaoticSet S uRef) :=
  Iff.rfl

end RelativeChaos

/-! ### Physical norms, splittings, and spectral coexistence -/

/-- The locally convex vector topology on `X` generated by a single physical seminorm
`p : Seminorm ℝ X` via its open-ball module filter basis. -/
@[instance_reducible]
def seminormVectorTopology {X : Type*} [AddCommGroup X] [Module ℝ X] (p : Seminorm ℝ X) :
    TopologicalSpace X :=
  (SeminormFamily.moduleFilterBasis (fun _ : Unit ↦ p)).topology

/-- Definitional equation for `seminormVectorTopology`. -/
theorem seminormVectorTopology_def {X : Type*} [AddCommGroup X] [Module ℝ X] (p : Seminorm ℝ X) :
    seminormVectorTopology p =
      (SeminormFamily.moduleFilterBasis (fun _ : Unit ↦ p)).topology :=
  rfl

section PhysicalAndSplitting

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A real seminorm `p` on `X` is an equivalent norm if `c * ‖x‖ ≤ p x ≤ C * ‖x‖` for positive
constants `c, C`. -/
def IsEquivalentNorm (p : Seminorm ℝ X) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : X, c * ‖x‖ ≤ p x ∧ p x ≤ C * ‖x‖

/-- A topology `τ` on `X` is a physical topology if it is the locally convex vector topology
induced by a real seminorm `p : Seminorm ℝ X` measuring a physical quantity such as energy or
mass. -/
def IsPhysicalTopology (τ : TopologicalSpace X) : Prop :=
  ∃ p : Seminorm ℝ X, τ = seminormVectorTopology p

/-- Definitional equation for `IsPhysicalTopology`. -/
theorem isPhysicalTopology_def (τ : TopologicalSpace X) :
    IsPhysicalTopology τ = (∃ p : Seminorm ℝ X, τ = seminormVectorTopology p) :=
  rfl

/-- Logical unfolding of `IsPhysicalTopology`. -/
@[simp, grind =]
theorem isPhysicalTopology_iff (τ : TopologicalSpace X) :
    IsPhysicalTopology τ ↔ ∃ p : Seminorm ℝ X, τ = seminormVectorTopology p :=
  Iff.rfl

/-- Every seminorm vector topology `seminormVectorTopology p` is a physical topology. -/
theorem isPhysicalTopology_seminormVectorTopology (p : Seminorm ℝ X) :
    IsPhysicalTopology (seminormVectorTopology p) :=
  ⟨p, rfl⟩

/-- The canonical norm topology on `X` is a physical topology (induced by `normSeminorm ℝ X`). -/
theorem isPhysicalTopology_norm :
    IsPhysicalTopology (inferInstance : TopologicalSpace X) := by
  have hws : WithSeminorms (fun _ : Unit ↦ normSeminorm ℝ X) := by
    rw [withSeminorms_iff_mem_nhds_isVonNBounded]
    refine ⟨?_, ?_⟩
    · refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 zero_lt_one) fun x hx ↦ ?_
      rw [Metric.mem_ball, dist_zero_right] at hx
      rwa [Seminorm.mem_ball_zero, coe_normSeminorm]
    · rw [(norm_withSeminorms ℝ X).isVonNBounded_iff_seminorm_bounded]
      intro _
      refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
      rw [Seminorm.mem_ball_zero] at hx
      exact hx
  exact ⟨normSeminorm ℝ X, hws.withSeminorms_eq⟩

/-- An exponential dichotomy splitting `X = Xs ⊕ Xu` into closed, nontrivial, `S`-invariant
subspaces with uniform exponential decay on `Xs` and uniform exponential growth on `Xu`. -/
def HasExponentialDichotomy (S : StronglyContinuousSemigroup X)
    (Xs Xu : Submodule ℝ X) : Prop :=
  IsClosed (Xs : Set X) ∧ IsClosed (Xu : Set X) ∧ Nontrivial Xs ∧ Nontrivial Xu ∧
    IsCompl Xs Xu ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Xs, S.realOperator t x ∈ Xs) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Xu, S.realOperator t x ∈ Xu) ∧
    (∃ Ms : ℝ, 1 ≤ Ms ∧ ∃ ωs : ℝ, 0 < ωs ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x ∈ Xs, ‖S.realOperator t x‖ ≤ Ms * Real.exp (-ωs * t) * ‖x‖) ∧
    (∃ Mu : ℝ, 1 ≤ Mu ∧ ∃ ωu : ℝ, 0 < ωu ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x ∈ Xu, Mu * Real.exp (ωu * t) * ‖x‖ ≤ ‖S.realOperator t x‖)

/-- An invariant splitting `X = Xs ⊕ Xu` into closed, nontrivial, `S`-invariant subspaces with
uniform exponential decay on `Xs` and at least one unbounded orbit in `Xu`. -/
def HasStableUnstableSplitting (S : StronglyContinuousSemigroup X)
    (Xs Xu : Submodule ℝ X) : Prop :=
  IsClosed (Xs : Set X) ∧ IsClosed (Xu : Set X) ∧ Nontrivial Xs ∧ Nontrivial Xu ∧
    IsCompl Xs Xu ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Xs, S.realOperator t x ∈ Xs) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Xu, S.realOperator t x ∈ Xu) ∧
    (∃ Ms : ℝ, 1 ≤ Ms ∧ ∃ ωs : ℝ, 0 < ωs ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x ∈ Xs, ‖S.realOperator t x‖ ≤ Ms * Real.exp (-ωs * t) * ‖x‖) ∧
    (∃ xu ∈ Xu, xu ≠ 0 ∧ ∃ seq : ℕ → ℝ, Filter.Tendsto seq Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n : ℕ ↦ ‖S.realOperator (seq n) xu‖) Filter.atTop Filter.atTop)

/-- A complex unbounded operator `A` exhibits spectral coexistence if its spectrum intersects both
the open left half-plane `{Re z < 0}` and the open right half-plane `{Re z > 0}`. -/
def HasSpectralCoexistence {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (A : Y →ₗ.[ℂ] Y) : Prop :=
  (∃ z : ℂ, z ∉ LinearPMap.resolventSet A ∧ z.re < 0) ∧
    (∃ z : ℂ, z ∉ LinearPMap.resolventSet A ∧ 0 < z.re)

end PhysicalAndSplitting

end Papers.arxiv_2602_11009

end
