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

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2602_11009.Defs
public import TauCeti.Analysis.Semigroups.Group.Stone.Basic

import PaperLib.Analysis.NormedSpace.WeakTopology
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Weak-Topology Obstructions, Topology Independence, and Physical Norms

This module formalizes Section 2 (`lem:weak_neighborhoods_unbounded`), Section 3
(`ex:weak_vs_norm`), Section 4.1 (`subsec:weak_vs_norm_example`: `def:devaney_tau`,
`lem:isometry_not_norm_hypercyclic`, `lem:weak_neighborhoods_unbounded`,
`thm:exist_weak_hypercyclic_isometry`, `def:relative_chaos_remedy`,
`prop:relative_topology_independent`, `cor:weak_devaney_not_physical`), and Section 6 (`TIRCR`:
`lem:topology_independence`, `thm:relative_remedy`, `prop:physical_norm`, `Principle`) of
`arXiv:2602.11009v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_11009.not_isHypercyclicSemigroup_of_isometry`,
  `Papers.arxiv_2602_11009.not_isDevaneyChaoticSemigroup_of_isometry`:
  `lem:isometry_not_norm_hypercyclic`.
- `Papers.arxiv_2602_11009.not_isBounded_of_isOpen_weakTopology`,
  `Papers.arxiv_2602_11009.not_isBounded_of_isOpen_weakTopology_rclike`,
  `Papers.arxiv_2602_11009.tendsto_weakTopology_iff`:
  `lem:weak_neighborhoods_unbounded` and weak convergence characterization.
- `Papers.arxiv_2602_11009.not_isWeaklyHypercyclic_of_norm_le`,
  `Papers.arxiv_2602_11009.erratum_unitary_not_weaklyHypercyclic`,
  `Papers.arxiv_2602_11009.erratum_exist_weak_hypercyclic_isometry_false`,
  `Papers.arxiv_2602_11009.erratum_exist_separable_infiniteDim_weak_hypercyclic_unitary_false`,
  `Papers.arxiv_2602_11009.UnitIntervalL2`,
  `Papers.arxiv_2602_11009.unitary_weak_closure_zero`,
  `Papers.arxiv_2602_11009.exists_unitary_orbit_weak_accumulation_zero`: refutation of
  `ex:weak_vs_norm` and `thm:exist_weak_hypercyclic_isometry` (together with joint non-vacuity of
  separable infinite-dimensional complex Hilbert spaces carrying unitary $C_0$-groups) and the
  repaired unitary weak-accumulation phenomenon on $L^2((0, 1), \mathbb{C})$.
- `Papers.arxiv_2602_11009.seminormRelativelyChaotic_iff_of_deviation_eq`,
  `Papers.arxiv_2602_11009.isSeminormRelativelyChaoticTrajectory_independent_of_topology`,
  `Papers.arxiv_2602_11009.seminormDeviation_eq_const_of_isometry`,
  `Papers.arxiv_2602_11009.not_isSeminormRelativelyChaoticTrajectory_of_isometry`,
  `Papers.arxiv_2602_11009.not_isSeminormRelativelyChaoticTrajectory_of_equivalent_isometry`,
  `Papers.arxiv_2602_11009.unitary_not_seminormRelativelyChaotic_of_isEquivalentNorm`:
  `prop:relative_topology_independent` and `cor:weak_devaney_not_physical`.
- `Papers.arxiv_2602_11009.isRelativelyChaoticTrajectory_independent_of_weaker_topology`,
  `Papers.arxiv_2602_11009.relative_chaos_remedy_iff`,
  `Papers.arxiv_2602_11009.isRelativelyChaoticTrajectory_iff_of_isEquivalentNorm`,
  `Papers.arxiv_2602_11009.physical_norm_principle`: `lem:topology_independence`,
  `thm:relative_remedy`, `prop:physical_norm`, and Section 6.2 `Principle`.

## Source correspondence

- `Chaos_relative_Beyond_topolo.tex` (`arXiv:2602.11009v1`):
  - Section 2 (`sec:preliminaries`): Brezis weak-unboundedness lemma (`L78-80`).
  - Section 3 (`sec:topology_dependence`): `ex:weak_vs_norm`.
  - Section 4.1 (`subsec:weak_vs_norm_example`): `def:devaney_tau`,
    `lem:isometry_not_norm_hypercyclic`, `lem:weak_neighborhoods_unbounded`,
    `thm:exist_weak_hypercyclic_isometry`, `def:relative_chaos_remedy`,
    `prop:relative_topology_independent`, `cor:weak_devaney_not_physical`.
  - Section 6 (`TIRCR`): `lem:topology_independence`, `thm:relative_remedy`,
    `prop:physical_norm`, `Principle`.

## Formalization Notes

- `thm:exist_weak_hypercyclic_isometry` (`arXiv:2602.11009v1`, Section 4.1, together with
  `ex:weak_vs_norm` in Section 3) asserts the existence of a strongly continuous unitary group on
  an infinite-dimensional separable Hilbert space $H$ whose forward semigroup is hypercyclic in
  the weak topology $\sigma(H, H)$. As proved in `not_isWeaklyHypercyclic_of_norm_le`,
  `erratum_exist_weak_hypercyclic_isometry_false`, and
  `erratum_exist_separable_infiniteDim_weak_hypercyclic_unitary_false`, **no** contractive,
  isometric, or unitary $C_0$-semigroup on a nontrivial normed space is weakly hypercyclic,
  because every forward orbit lies in a norm-closed ball $\overline{B(0, \|x\|)}$ which is weakly
  closed and proper. By contrast, non-return to $0$ in norm (`‖U(t) x₀‖ = 1`) *does* coexist with
  weak accumulation at $0$ (`unitary_weak_closure_zero`,
  `exists_unitary_orbit_weak_accumulation_zero`), while `cor:weak_devaney_not_physical` holds
  unconditionally for all isometric or unitary dynamics and all equivalent physical norms
  (`not_isSeminormRelativelyChaoticTrajectory_of_equivalent_isometry`,
  `unitary_not_seminormRelativelyChaotic_of_isEquivalentNorm`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2602_11009

open TauCeti.Semigroups

/-! ### Section 4.1 Steps 1--2: Isometric Norm Obstruction and Weak Unboundedness -/

section IsometricAndWeakNeighborhoods

/-- **Norm obstruction for isometric semigroups (`lem:isometry_not_norm_hypercyclic`)**: on a
nontrivial normed space `X`, any $C_0$-semigroup `S` preserving norms (`‖S(t) x‖ = ‖x‖` for all
`t ≥ 0` and `x ∈ X`) is not hypercyclic for the norm topology. -/
theorem not_isHypercyclicSemigroup_of_isometry {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X] {S : StronglyContinuousSemigroup X}
    (hiso : ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖S.realOperator t x‖ = ‖x‖) :
    ¬ IsHypercyclicSemigroup S := by
  rintro ⟨x, hx⟩
  by_cases hx0 : x = 0
  · subst hx0
    obtain ⟨y, hy0⟩ := exists_ne (0 : X)
    obtain ⟨_, hyU, ⟨t, ht0, rfl⟩⟩ :=
      hx.inter_open_nonempty ({0}ᶜ : Set X) isOpen_compl_singleton ⟨y, hy0⟩
    rw [map_zero] at hyU
    exact hyU rfl
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    obtain ⟨_, ht_ball, ⟨t, ht0, rfl⟩⟩ :=
      hx.inter_open_nonempty (Metric.ball (0 : X) ‖x‖) Metric.isOpen_ball
        ⟨0, Metric.mem_ball_self hx_pos⟩
    rw [Metric.mem_ball, dist_zero_right, hiso t ht0 x] at ht_ball
    exact lt_irrefl ‖x‖ ht_ball

/-- Corollary of `lem:isometry_not_norm_hypercyclic`: no isometric $C_0$-semigroup on a nontrivial
normed space is Devaney chaotic in the norm topology. -/
theorem not_isDevaneyChaoticSemigroup_of_isometry {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X] {S : StronglyContinuousSemigroup X}
    (hiso : ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖S.realOperator t x‖ = ‖x‖) :
    ¬ IsDevaneyChaoticSemigroup S :=
  fun hD ↦ not_isHypercyclicSemigroup_of_isometry hiso hD.1

/-- **Weakly open sets are norm-unbounded (`lem:weak_neighborhoods_unbounded`, real scalars)**: on
an infinite-dimensional real normed space `X`, every nonempty weakly open set in
`(X, weakTopology ℝ X)` is unbounded in norm. -/
theorem not_isBounded_of_isOpen_weakTopology {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hinf : ¬ FiniteDimensional ℝ X) {U : Set X} (hU_open : @IsOpen X (weakTopology ℝ X) U)
    (hU_ne : U.Nonempty) :
    ¬ Bornology.IsBounded U := by
  rw [weakTopology_def, isOpen_induced_iff] at hU_open
  obtain ⟨V, hV_open, rfl⟩ := hU_open
  obtain ⟨x₀, hx₀⟩ := hU_ne
  exact NormedSpace.not_isBounded_preimage_of_mem_nhds_toWeakSpace hinf x₀ (hV_open.mem_nhds hx₀)

/-- **Weakly open sets are norm-unbounded (`lem:weak_neighborhoods_unbounded`, `ℝ` or `ℂ`)**: on
any normed space `X` over `𝕜` (`ℝ` or `ℂ`) that is infinite-dimensional over `𝕜`, every nonempty
weakly open set in `(X, weakTopology 𝕜 X)` is unbounded in norm. -/
theorem not_isBounded_of_isOpen_weakTopology_rclike (𝕜 : Type*) {X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hinf : ¬ FiniteDimensional 𝕜 X)
    {U : Set X} (hU_open : @IsOpen X (weakTopology 𝕜 X) U) (hU_ne : U.Nonempty) :
    ¬ Bornology.IsBounded U := by
  let +nondep : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have hinfR : ¬ FiniteDimensional ℝ X := by
    intro hfinR
    exact hinf (Module.Finite.of_restrictScalars_finite ℝ 𝕜 X)
  have hle : weakTopology ℝ X ≤ weakTopology 𝕜 X := by
    rw [weakTopology_eq_iInf 𝕜 X]
    refine le_iInf fun f ↦ ?_
    rw [← continuous_iff_le_induced]
    let f_re : StrongDual ℝ X :=
      (RCLike.reCLM (K := 𝕜)).comp (f.restrictScalars ℝ)
    let f_im : StrongDual ℝ X :=
      (RCLike.imCLM (K := 𝕜)).comp (f.restrictScalars ℝ)
    have hre_cont : @Continuous X ℝ (weakTopology ℝ X) inferInstance f_re :=
      continuous_strongDual_weakTopology ℝ X f_re
    have him_cont : @Continuous X ℝ (weakTopology ℝ X) inferInstance f_im :=
      continuous_strongDual_weakTopology ℝ X f_im
    have hf_eq : (f : X → 𝕜) = fun x ↦ (f_re x : 𝕜) + (f_im x : 𝕜) * RCLike.I := by
      ext x
      exact (RCLike.re_add_im (f x)).symm
    rw [hf_eq]
    have hpair :
        @Continuous X (ℝ × ℝ) (weakTopology ℝ X) inferInstance (fun x ↦ (f_re x, f_im x)) :=
      (@continuous_prodMk X ℝ ℝ (weakTopology ℝ X) inferInstance inferInstance f_re f_im).mpr
        ⟨hre_cont, him_cont⟩
    have hlin : Continuous (fun p : ℝ × ℝ ↦ (p.1 : 𝕜) + (p.2 : 𝕜) * RCLike.I) :=
      (RCLike.continuous_ofReal.comp continuous_fst).add
        ((RCLike.continuous_ofReal.comp continuous_snd).mul continuous_const)
    exact @Continuous.comp X (ℝ × ℝ) 𝕜 (weakTopology ℝ X) inferInstance inferInstance
      (fun x ↦ (f_re x, f_im x)) (fun p : ℝ × ℝ ↦ (p.1 : 𝕜) + (p.2 : 𝕜) * RCLike.I) hlin hpair
  exact not_isBounded_of_isOpen_weakTopology hinfR (hle U hU_open) hU_ne

/-- **Weak convergence characterization (Section 2)**: a sequence or filter-indexed family
`x : ι → X` converges to `a` in `weakTopology 𝕜 X` along a filter `l` if and only if
`f (x i) → f a` along `l` for every continuous linear functional `f : StrongDual 𝕜 X`. -/
theorem tendsto_weakTopology_iff (𝕜 : Type*) {X ι : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {x : ι → X} {l : Filter ι} {a : X} :
    Filter.Tendsto x l (@nhds X (weakTopology 𝕜 X) a) ↔
      ∀ f : StrongDual 𝕜 X, Filter.Tendsto (fun i ↦ f (x i)) l (nhds (f a)) := by
  rw [weakTopology_eq_iInf, nhds_iInf, tendsto_iInf]
  refine forall_congr' fun f ↦ ?_
  rw [nhds_induced, tendsto_comap_iff]
  rfl

end IsometricAndWeakNeighborhoods

/-! ### Section 3 & Section 4.1 Step 3: Unitary Obstruction and Weak Accumulation at Zero -/

section WeakHypercyclicityObstruction

/-- **General refutation of weak hypercyclicity for norm-nonexpansive semigroups
(`ex:weak_vs_norm` & `thm:exist_weak_hypercyclic_isometry` erratum)**: if `S` is a $C_0$-semigroup
on a nontrivial normed space `X` over `𝕜` (`ℝ` or `ℂ`) satisfying `‖S(t) x‖ ≤ ‖x‖` for all
`t ≥ 0` and `x ∈ X`, then `S` is **not** weakly hypercyclic (`¬ IsWeaklyHypercyclic 𝕜 S`). -/
theorem not_isWeaklyHypercyclic_of_norm_le (𝕜 : Type*) {X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace 𝕜 X] [Nontrivial X]
    {S : StronglyContinuousSemigroup X}
    (hcontr : ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖S.realOperator t x‖ ≤ ‖x‖) :
    ¬ IsWeaklyHypercyclic 𝕜 S := by
  rintro ⟨x, hx⟩
  obtain ⟨v, hv_ne⟩ := exists_ne (0 : X)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let c : 𝕜 := (((‖x‖ + 1) / ‖v‖ : ℝ) : 𝕜)
  let y : X := c • v
  have hy_norm : ‖y‖ = ‖x‖ + 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity), div_mul_cancel₀ _ hv_pos.ne']
  have hy_norm_ne : ‖y‖ ≠ 0 := by
    linarith [norm_nonneg x]
  obtain ⟨f, hf_norm, hfy⟩ := exists_dual_vector 𝕜 y hy_norm_ne
  let W : Set X := {z : X | ‖x‖ < ‖f z‖}
  have hf_norm_cont : @Continuous X ℝ (weakTopology 𝕜 X) inferInstance (fun z : X ↦ ‖f z‖) :=
    @Continuous.comp X 𝕜 ℝ (weakTopology 𝕜 X) inferInstance inferInstance (f : X → 𝕜) norm
      continuous_norm (continuous_strongDual_weakTopology 𝕜 X f)
  have hW_open : @IsOpen X (weakTopology 𝕜 X) W :=
    @IsOpen.preimage X ℝ (weakTopology 𝕜 X) inferInstance (fun z : X ↦ ‖f z‖) hf_norm_cont
      (Set.Ioi ‖x‖) isOpen_Ioi
  have hW_ne : W.Nonempty := by
    refine ⟨y, ?_⟩
    change ‖x‖ < ‖f y‖
    rw [hfy, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg y), hy_norm]
    linarith
  rw [@dense_iff_inter_open X (weakTopology 𝕜 X)] at hx
  obtain ⟨_, htW, ⟨t, ht0, rfl⟩⟩ := hx W hW_open hW_ne
  change ‖x‖ < ‖f (S.realOperator t x)‖ at htW
  have hle : ‖f (S.realOperator t x)‖ ≤ ‖x‖ := by
    calc ‖f (S.realOperator t x)‖
        ≤ ‖f‖ * ‖S.realOperator t x‖ := f.le_opNorm _
      _ = 1 * ‖S.realOperator t x‖ := by rw [hf_norm]
      _ = ‖S.realOperator t x‖ := one_mul _
      _ ≤ ‖x‖ := hcontr t ht0 x
  exact (not_lt_of_ge hle) htW

/-- **Refutation of `thm:exist_weak_hypercyclic_isometry` for every unitary group**: on any
nontrivial complex Hilbert space `H`, no unitary strongly continuous group `U` has a weakly
hypercyclic forward semigroup `U.toSemigroup` (nor is it weakly Devaney chaotic). -/
theorem erratum_unitary_not_weaklyHypercyclic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] (U : StronglyContinuousGroup H)
    (hU : U.IsUnitary) :
    ¬ IsWeaklyHypercyclic ℂ U.toSemigroup ∧ ¬ IsWeaklyDevaneyChaotic ℂ U.toSemigroup := by
  have hnot : ¬ IsWeaklyHypercyclic ℂ U.toSemigroup :=
    not_isWeaklyHypercyclic_of_norm_le ℂ fun t ht x ↦ by
      rw [U.toSemigroup_realOperator_of_nonneg ht, hU.norm_map]
  exact ⟨hnot, fun hD ↦ hnot hD.1⟩

/-- **Negation of the literal existential claim `thm:exist_weak_hypercyclic_isometry`**: there does
not exist any nontrivial complex Hilbert space `H` and unitary group `U` on `H` whose forward
semigroup is weakly hypercyclic. -/
theorem erratum_exist_weak_hypercyclic_isometry_false :
    ¬ ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : Nontrivial H) (U : StronglyContinuousGroup H),
      U.IsUnitary ∧ IsWeaklyHypercyclic ℂ U.toSemigroup := by
  rintro ⟨H, _, _, _, _, U, hU, hwhc⟩
  exact (erratum_unitary_not_weaklyHypercyclic U hU).1 hwhc

private abbrev unitIntervalMeasure : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- The separable infinite-dimensional complex Hilbert space $L^2((0, 1), \mathbb{C})$ used to
witness unitary weak accumulation at $0$. -/
abbrev UnitIntervalL2 : Type :=
  MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))

private lemma isFiniteMeasure_unitIntervalMeasure :
    MeasureTheory.IsFiniteMeasure unitIntervalMeasure := by
  have hlt : MeasureTheory.volume (Set.Ioo (0 : ℝ) 1) < ⊤ := by
    simp [Real.volume_Ioo]
  have : Fact (MeasureTheory.volume (Set.Ioo (0 : ℝ) 1) < ⊤) := ⟨hlt⟩
  infer_instance

private lemma separableSpace_unitIntervalL2 :
    TopologicalSpace.SeparableSpace UnitIntervalL2 := by
  let +nondep : MeasureTheory.IsFiniteMeasure unitIntervalMeasure :=
    isFiniteMeasure_unitIntervalMeasure
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  infer_instance

private def mulBddCLM :
    BoundedContinuousFunction ℝ ℂ →L[ℂ] (UnitIntervalL2 →L[ℂ] UnitIntervalL2) :=
  let +nondep : MeasureTheory.IsFiniteMeasure unitIntervalMeasure :=
    isFiniteMeasure_unitIntervalMeasure
  ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL unitIntervalMeasure ∞ 2 2).comp
    (BoundedContinuousFunction.toLp (E := ℂ) ∞ unitIntervalMeasure ℂ)

private lemma coeFn_mulBddCLM_apply (g : BoundedContinuousFunction ℝ ℂ) (f : UnitIntervalL2) :
    (mulBddCLM g f : ℝ → ℂ) =ᵐ[unitIntervalMeasure] fun s : ℝ ↦ g s * f s := by
  let +nondep : MeasureTheory.IsFiniteMeasure unitIntervalMeasure :=
    isFiniteMeasure_unitIntervalMeasure
  have h1 :=
    (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder
      (μ := unitIntervalMeasure) (p := ∞) (q := 2) (r := 2)
      (BoundedContinuousFunction.toLp (E := ℂ) ∞ unitIntervalMeasure ℂ g) f
  have h2 := BoundedContinuousFunction.coeFn_toLp (E := ℂ) (p := ∞) unitIntervalMeasure ℂ g
  filter_upwards [h1, h2] with s hs1 hs2
  simpa [mulBddCLM, hs2] using hs1

private def mulBddRingHom :
    BoundedContinuousFunction ℝ ℂ →+* (UnitIntervalL2 →L[ℂ] UnitIntervalL2) where
  toFun := mulBddCLM
  map_zero' := map_zero mulBddCLM
  map_add' := map_add mulBddCLM
  map_one' := by
    ext f : 1
    apply MeasureTheory.Lp.ext
    filter_upwards [coeFn_mulBddCLM_apply 1 f] with s hs
    simp [hs]
  map_mul' g₁ g₂ := by
    ext f : 1
    apply MeasureTheory.Lp.ext
    filter_upwards [coeFn_mulBddCLM_apply (g₁ * g₂) f,
      coeFn_mulBddCLM_apply g₁ (mulBddCLM g₂ f), coeFn_mulBddCLM_apply g₂ f] with s h12 h1 h2
    simp [h12, h1, h2, mul_assoc]

private def clampCoordBCF : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun s : ℝ ↦ ((max 0 (min 1 s) : ℝ) : ℂ), by fun_prop⟩ 2 (by
      have hle : ∀ z : ℝ, ‖((max (0 : ℝ) (min 1 z) : ℝ) : ℂ)‖ ≤ 1 := fun z ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one (min_le_left _ _)
      intro x y
      change dist (((max (0 : ℝ) (min 1 x) : ℝ) : ℂ)) (((max (0 : ℝ) (min 1 y) : ℝ) : ℂ)) ≤ 2
      exact (dist_le_norm_add_norm _ _).trans (by linarith [hle x, hle y]))

private lemma clampCoordBCF_apply_of_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    clampCoordBCF s = (s : ℂ) := by
  change (((max (0 : ℝ) (min 1 s) : ℝ) : ℂ)) = (s : ℂ)
  rw [min_eq_right hs.2.le, max_eq_right hs.1.le]

private def positionMulCLM : UnitIntervalL2 →L[ℂ] UnitIntervalL2 :=
  mulBddCLM clampCoordBCF

private lemma isSelfAdjoint_positionMulCLM : IsSelfAdjoint positionMulCLM := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [coeFn_mulBddCLM_apply clampCoordBCF x,
    coeFn_mulBddCLM_apply clampCoordBCF y] with s hx hy
  change ⟪(positionMulCLM x : ℝ → ℂ) s, (y : ℝ → ℂ) s⟫_ℂ =
    ⟪(x : ℝ → ℂ) s, (positionMulCLM y : ℝ → ℂ) s⟫_ℂ
  dsimp only [positionMulCLM]
  rw [hx, hy]
  have hreal : (starRingEnd ℂ) (clampCoordBCF s) = clampCoordBCF s := by
    change (starRingEnd ℂ) (((max (0 : ℝ) (min 1 s) : ℝ) : ℂ)) =
      (((max (0 : ℝ) (min 1 s) : ℝ) : ℂ))
    simp
  simp [RCLike.inner_apply, hreal, mul_left_comm, mul_comm]

private lemma eval_exp_bcf (g : BoundedContinuousFunction ℝ ℂ) (s : ℝ) :
    (NormedSpace.exp g : BoundedContinuousFunction ℝ ℂ) s = Complex.exp (g s) := by
  let ev : BoundedContinuousFunction ℝ ℂ →+* ℂ :=
    { toFun := fun h ↦ h s
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hev_cont : Continuous ev :=
    (BoundedContinuousFunction.evalCLM ℂ s : BoundedContinuousFunction ℝ ℂ →L[ℂ] ℂ).continuous
  have h := NormedSpace.map_exp ev hev_cont g
  rw [Complex.exp_eq_exp_ℂ]
  exact h

private lemma ofBoundedExp_positionMulCLM_ae (t : ℝ) (f : UnitIntervalL2) :
    ((StronglyContinuousGroup.ofBoundedExp positionMulCLM t) f : ℝ → ℂ) =ᵐ[unitIntervalMeasure]
      fun s : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I * (s : ℂ)) * f s := by
  rw [StronglyContinuousGroup.ofBoundedExp_apply]
  change ((NormedSpace.exp ((t : ℂ) • (Complex.I • positionMulCLM))) f : ℝ → ℂ)
    =ᵐ[unitIntervalMeasure] _
  have harg : (t : ℂ) • (Complex.I • positionMulCLM) =
      mulBddRingHom ((t : ℂ) • (Complex.I • clampCoordBCF)) := by
    change (t : ℂ) • (Complex.I • mulBddCLM clampCoordBCF) =
      mulBddCLM ((t : ℂ) • (Complex.I • clampCoordBCF))
    rw [map_smul, map_smul]
  rw [harg, ← NormedSpace.map_exp mulBddRingHom mulBddCLM.continuous]
  have hae_mem : ∀ᵐ s ∂unitIntervalMeasure, s ∈ Set.Ioo (0 : ℝ) 1 :=
    MeasureTheory.ae_restrict_mem measurableSet_Ioo
  filter_upwards [coeFn_mulBddCLM_apply
    (NormedSpace.exp ((t : ℂ) • (Complex.I • clampCoordBCF))) f, hae_mem] with s hs hmem
  change (mulBddCLM (NormedSpace.exp ((t : ℂ) • (Complex.I • clampCoordBCF))) f : ℝ → ℂ) s = _
  rw [hs, eval_exp_bcf]
  simp [clampCoordBCF_apply_of_mem_Ioo hmem, mul_assoc]

private def unitConstL2 : UnitIntervalL2 :=
  let +nondep : MeasureTheory.IsFiniteMeasure unitIntervalMeasure :=
    isFiniteMeasure_unitIntervalMeasure
  (MeasureTheory.memLp_const (1 : ℂ)).toLp (fun _ : ℝ ↦ (1 : ℂ))

private lemma coeFn_unitConstL2 :
    (unitConstL2 : ℝ → ℂ) =ᵐ[unitIntervalMeasure] fun _ : ℝ ↦ (1 : ℂ) := by
  let +nondep : MeasureTheory.IsFiniteMeasure unitIntervalMeasure :=
    isFiniteMeasure_unitIntervalMeasure
  exact (MeasureTheory.memLp_const (1 : ℂ)).coeFn_toLp

private lemma inner_unitConstL2_self : ⟪unitConstL2, unitConstL2⟫_ℂ = 1 := by
  rw [MeasureTheory.L2.inner_def]
  have hcongr : (fun s : ℝ ↦ ⟪(unitConstL2 : ℝ → ℂ) s, (unitConstL2 : ℝ → ℂ) s⟫_ℂ)
      =ᵐ[unitIntervalMeasure] fun _ : ℝ ↦ (1 : ℂ) := by
    filter_upwards [coeFn_unitConstL2] with s hs
    simp [hs]
  rw [MeasureTheory.integral_congr_ae hcongr, MeasureTheory.integral_const]
  simp [unitIntervalMeasure, MeasureTheory.Measure.real_def, Real.volume_Ioo]

private lemma norm_unitConstL2 : ‖unitConstL2‖ = 1 := by
  have hsq : ‖unitConstL2‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_unitConstL2_self]
    rfl
  nlinarith [norm_nonneg unitConstL2]

private lemma orthonormal_fourier_orbit :
    Orthonormal ℂ (fun k : ℕ ↦
      (StronglyContinuousGroup.ofBoundedExp positionMulCLM)
        (2 * Real.pi * ((k : ℝ) + 1)) unitConstL2) := by
  have hU : (StronglyContinuousGroup.ofBoundedExp positionMulCLM).IsUnitary :=
    StronglyContinuousGroup.isUnitary_ofBoundedExp positionMulCLM isSelfAdjoint_positionMulCLM
  rw [orthonormal_iff_ite]
  intro j k
  set tj : ℝ := 2 * Real.pi * ((j : ℝ) + 1)
  set tk : ℝ := 2 * Real.pi * ((k : ℝ) + 1)
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    rw [inner_self_eq_norm_sq_to_K, hU.norm_map, norm_unitConstL2]
    norm_num
  · simp only [hjk, ↓reduceIte]
    rw [MeasureTheory.L2.inner_def]
    set m : ℤ := (k : ℤ) - (j : ℤ)
    have hm_ne : m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hjk)
    set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)
    have hc_ne : c ≠ 0 := by
      simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hm_ne]
    have hcongr :
        (fun s : ℝ ↦
          ⟪((StronglyContinuousGroup.ofBoundedExp positionMulCLM tj) unitConstL2 : ℝ → ℂ) s,
            ((StronglyContinuousGroup.ofBoundedExp positionMulCLM tk) unitConstL2 : ℝ → ℂ) s⟫_ℂ)
          =ᵐ[unitIntervalMeasure] fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) := by
      filter_upwards [ofBoundedExp_positionMulCLM_ae tj unitConstL2,
        ofBoundedExp_positionMulCLM_ae tk unitConstL2, coeFn_unitConstL2] with s hj hk h1
      rw [hj, hk, h1, mul_one, mul_one, RCLike.inner_apply, ← Complex.exp_conj]
      have hconj : (starRingEnd ℂ) ((tj : ℂ) * Complex.I * (s : ℂ)) =
          -((tj : ℂ) * Complex.I * (s : ℂ)) := by
        simp [mul_comm, mul_left_comm]
      rw [hconj, mul_comm, ← Complex.exp_add]
      congr 1
      simp only [tj, tk, c, m]
      push_cast
      ring
    rw [MeasureTheory.integral_congr_ae hcongr,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      integral_exp_mul_complex hc_ne]
    have hexp1 : Complex.exp (c * (1 : ℝ)) = 1 := by
      have heq : c * (1 : ℝ) = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        simp only [c]
        push_cast
        ring
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have hexp0 : Complex.exp (c * (0 : ℝ)) = 1 := by simp
    rw [hexp1, hexp0, sub_self, zero_div]

private lemma tendsto_orthonormal_weakTopology_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {v : ℕ → H} (hv : Orthonormal ℂ v) :
    Filter.Tendsto v Filter.atTop (@nhds H (weakTopology ℂ H) 0) := by
  rw [weakTopology_eq_iInf, nhds_iInf, tendsto_iInf]
  intro f
  rw [nhds_induced, tendsto_comap_iff]
  change Filter.Tendsto (fun k : ℕ ↦ f (v k)) Filter.atTop (nhds (f 0))
  rw [map_zero]
  set y : H := (InnerProductSpace.toDual ℂ H).symm f
  have hfy : ∀ z : H, f z = ⟪y, z⟫_ℂ := fun z ↦ by
    simp [y]
  simp_rw [hfy]
  have hsum : Summable (fun k : ℕ ↦ ‖⟪v k, y⟫_ℂ‖ ^ 2) :=
    summable_of_sum_le (fun k ↦ sq_nonneg _) (fun s ↦ hv.sum_inner_products_le y)
  have hnorm_sq : Filter.Tendsto (fun k : ℕ ↦ ‖⟪y, v k⟫_ℂ‖ ^ 2) Filter.atTop (nhds 0) := by
    have hnorm_symm : (fun k : ℕ ↦ ‖⟪y, v k⟫_ℂ‖ ^ 2) = fun k : ℕ ↦ ‖⟪v k, y⟫_ℂ‖ ^ 2 := by
      ext k
      rw [norm_inner_symm]
    rw [hnorm_symm]
    exact hsum.tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  exact Real.sqrt_sq (norm_nonneg _)

/-- **Repaired unitary weak-accumulation phenomenon on $L^2((0, 1), \mathbb{C})$**: on the
separable infinite-dimensional complex Hilbert space `UnitIntervalL2`, there exist a bounded
self-adjoint operator `A : UnitIntervalL2 →L[ℂ] UnitIntervalL2` and a unit vector `x₀`
(`‖x₀‖ = 1`) such that the unitary $C_0$-group `U = StronglyContinuousGroup.ofBoundedExp A` keeps
`‖U(t) x₀‖ = 1` at constant unit norm (so `0` does not lie in the norm closure of its forward
orbit and `U.toSemigroup` is neither norm hypercyclic nor weakly hypercyclic), yet `0` **does**
lie in the weak closure of the forward orbit `{U.toSemigroup.realOperator t x₀ | 0 ≤ t}`. -/
theorem unitary_weak_closure_zero :
    TopologicalSpace.SeparableSpace UnitIntervalL2 ∧ ¬ FiniteDimensional ℂ UnitIntervalL2 ∧
      ∃ (A : UnitIntervalL2 →L[ℂ] UnitIntervalL2) (x₀ : UnitIntervalL2),
        IsSelfAdjoint A ∧
        (StronglyContinuousGroup.ofBoundedExp A).IsUnitary ∧
        ‖x₀‖ = 1 ∧
        (∀ t : ℝ, ‖StronglyContinuousGroup.ofBoundedExp A t x₀‖ = 1) ∧
        (0 : UnitIntervalL2) ∉ closure {y : UnitIntervalL2 |
          ∃ t : ℝ, 0 ≤ t ∧
            (StronglyContinuousGroup.ofBoundedExp A).toSemigroup.realOperator t x₀ = y} ∧
        (0 : UnitIntervalL2) ∈ @closure UnitIntervalL2 (weakTopology ℂ UnitIntervalL2)
          {y : UnitIntervalL2 |
            ∃ t : ℝ, 0 ≤ t ∧
              (StronglyContinuousGroup.ofBoundedExp A).toSemigroup.realOperator t x₀ = y} := by
  have hinf : ¬ FiniteDimensional ℂ UnitIntervalL2 := fun _ ↦ by
    have : Finite ℕ := orthonormal_fourier_orbit.linearIndependent.finite
    exact _root_.not_finite ℕ
  have hU : (StronglyContinuousGroup.ofBoundedExp positionMulCLM).IsUnitary :=
    StronglyContinuousGroup.isUnitary_ofBoundedExp positionMulCLM isSelfAdjoint_positionMulCLM
  refine ⟨separableSpace_unitIntervalL2, hinf, positionMulCLM, unitConstL2,
    isSelfAdjoint_positionMulCLM, hU, norm_unitConstL2,
    fun t ↦ by rw [hU.norm_map, norm_unitConstL2], ?_, ?_⟩
  · intro hmem
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨_, ⟨t, ht0, rfl⟩, hdist⟩ := hmem (1 / 2) (by norm_num)
    rw [dist_zero_left,
      (StronglyContinuousGroup.ofBoundedExp positionMulCLM).toSemigroup_realOperator_of_nonneg ht0,
      hU.norm_map, norm_unitConstL2] at hdist
    linarith
  · refine @mem_closure_of_tendsto UnitIntervalL2 (weakTopology ℂ UnitIntervalL2) ℕ 0 _ _
      Filter.atTop Filter.atTop_neBot
      (tendsto_orthonormal_weakTopology_zero orthonormal_fourier_orbit)
      (Filter.Eventually.of_forall fun k ↦ ⟨2 * Real.pi * ((k : ℝ) + 1), by positivity, ?_⟩)
    rw [(StronglyContinuousGroup.ofBoundedExp positionMulCLM).toSemigroup_realOperator_of_nonneg
      (by positivity)]

/-- Existential form of the repaired unitary weak-accumulation phenomenon on a separable
infinite-dimensional complex Hilbert space. -/
theorem exists_unitary_orbit_weak_accumulation_zero :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H) (U : StronglyContinuousGroup H) (x₀ : H),
      ¬ FiniteDimensional ℂ H ∧ U.IsUnitary ∧ ‖x₀‖ = 1 ∧
      (∀ t : ℝ, ‖U t x₀‖ = 1) ∧
      (0 : H) ∉ closure {y : H | ∃ t : ℝ, 0 ≤ t ∧ U.toSemigroup.realOperator t x₀ = y} ∧
      (0 : H) ∈ @closure H (weakTopology ℂ H)
        {y : H | ∃ t : ℝ, 0 ≤ t ∧ U.toSemigroup.realOperator t x₀ = y} := by
  obtain ⟨hsep, hinf, A, x₀, _, hU, hx₀, hnorm, hnot_cl, hweak_cl⟩ := unitary_weak_closure_zero
  exact ⟨UnitIntervalL2, inferInstance, inferInstance, inferInstance, hsep,
    StronglyContinuousGroup.ofBoundedExp A, x₀, hinf, hU, hx₀, hnorm, hnot_cl, hweak_cl⟩

/-- **Complete resolution of `thm:exist_weak_hypercyclic_isometry` (`ex:weak_vs_norm`)**:
1. Separable infinite-dimensional complex Hilbert spaces carrying unitary $C_0$-groups **do** exist
   (and their forward semigroups are neither hypercyclic nor Devaney chaotic in the norm topology).
2. Nevertheless, **no** separable infinite-dimensional complex Hilbert space and unitary $C_0$-group
   can have a weakly hypercyclic forward semigroup. -/
theorem erratum_exist_separable_infiniteDim_weak_hypercyclic_unitary_false :
    (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H) (U : StronglyContinuousGroup H),
      ¬ FiniteDimensional ℂ H ∧ U.IsUnitary ∧
        ¬ IsHypercyclicSemigroup U.toSemigroup ∧ ¬ IsDevaneyChaoticSemigroup U.toSemigroup) ∧
    (¬ ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H) (U : StronglyContinuousGroup H),
      ¬ FiniteDimensional ℂ H ∧ U.IsUnitary ∧ IsWeaklyHypercyclic ℂ U.toSemigroup) := by
  constructor
  · obtain ⟨H, instN, instIP, instC, instSep, U, x₀, hinf, hU, hx₀, _, _, _⟩ :=
      exists_unitary_orbit_weak_accumulation_zero
    have hnt : @Nontrivial H := ⟨⟨x₀, 0, fun h0 ↦ by simp [h0] at hx₀⟩⟩
    have hiso : ∀ t : ℝ, 0 ≤ t → ∀ x : H, ‖U.toSemigroup.realOperator t x‖ = ‖x‖ := fun t ht x ↦ by
      rw [U.toSemigroup_realOperator_of_nonneg ht, hU.norm_map]
    exact ⟨H, instN, instIP, instC, instSep, U, hinf, hU,
      @not_isHypercyclicSemigroup_of_isometry H instN _ hnt U.toSemigroup hiso,
      @not_isDevaneyChaoticSemigroup_of_isometry H instN _ hnt U.toSemigroup hiso⟩
  · rintro ⟨H, instN, instIP, _, _, U, hinf, hU, hwhc⟩
    have hnt : @Nontrivial H := by
      by_contra hsub
      have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hsub
      exact hinf inferInstance
    exact (@erratum_unitary_not_weaklyHypercyclic H instN instIP hnt U hU).1 hwhc

end WeakHypercyclicityObstruction

/-! ### Section 4.1 Step 4: Seminorm Relative Chaos and Isometric Energy Obstruction -/

section SeminormRelativeChaosRemedy

/-- **Deviation-function invariance (`prop:relative_topology_independent`, part 1)**: whether a
trajectory is relatively chaotic with respect to a physical seminorm depends solely on the
nonnegative-time values of `seminormDeviation`. -/
theorem seminormRelativelyChaotic_iff_of_deviation_eq
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    {p₁ : Seminorm ℝ X₁} {p₂ : Seminorm ℝ X₂}
    {S₁ : StronglyContinuousSemigroup X₁} {S₂ : StronglyContinuousSemigroup X₂}
    {u₁ uRef₁ : X₁} {u₂ uRef₂ : X₂}
    (hdev : ∀ t : ℝ, 0 ≤ t →
      seminormDeviation p₁ S₁ u₁ uRef₁ t = seminormDeviation p₂ S₂ u₂ uRef₂ t) :
    IsSeminormRelativelyChaoticTrajectory p₁ S₁ u₁ uRef₁ ↔
      IsSeminormRelativelyChaoticTrajectory p₂ S₂ u₂ uRef₂ := by
  have hev : (fun t : ℝ ↦ (seminormDeviation p₁ S₁ u₁ uRef₁ t : EReal)) =ᶠ[Filter.atTop]
      fun t : ℝ ↦ (seminormDeviation p₂ S₂ u₂ uRef₂ t : EReal) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    rw [hdev t ht]
  simp only [isSeminormRelativelyChaoticTrajectory_def,
    Filter.liminf_congr hev, Filter.limsup_congr hev]

/-- **Topology independence of physical-seminorm relative chaos
(`prop:relative_topology_independent`, part 2)**: if two normed-space realizations `X₁` and `X₂` of
a linear evolution are intertwined by an algebraic linear isomorphism `e : X₁ ≃ₗ[ℝ] X₂` (in
particular, the identity map when changing the ambient topology on the same vector space), then
relative chaos with respect to a physical seminorm `p` on `X₂` and its pullback
`p.comp e.toLinearMap` on `X₁` have the exact same truth value. -/
theorem isSeminormRelativelyChaoticTrajectory_independent_of_topology
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    (e : X₁ ≃ₗ[ℝ] X₂) (p : Seminorm ℝ X₂)
    (S₁ : StronglyContinuousSemigroup X₁) (S₂ : StronglyContinuousSemigroup X₂)
    (hconj : ∀ (t : ℝ≥0) (x : X₁), S₂ t (e x) = e (S₁ t x))
    (u₀ uRef : X₁) :
    IsSeminormRelativelyChaoticTrajectory (p.comp e.toLinearMap) S₁ u₀ uRef ↔
      IsSeminormRelativelyChaoticTrajectory p S₂ (e u₀) (e uRef) := by
  refine seminormRelativelyChaotic_iff_of_deviation_eq fun t _ ↦ ?_
  rw [seminormDeviation_def, seminormDeviation_def, S₁.realOperator_def, S₂.realOperator_def,
    hconj t.toNNReal u₀, hconj t.toNNReal uRef, Seminorm.comp_apply]
  change p (e ((S₁ t.toNNReal) u₀ - (S₁ t.toNNReal) uRef)) = _
  rw [map_sub]

/-- **Constant physical deviation for `p`-isometric semigroups (`cor:weak_devaney_not_physical`,
exact constant case)**: if `S` preserves a physical seminorm `p` (`p (S(t) z) = p z` for all
`t ≥ 0`), then `seminormDeviation p S u₀ uRef t = p (u₀ - uRef)` for all `t ≥ 0`, so both its
`liminf` and `limsup` at `+∞` equal the finite number `(p (u₀ - uRef) : EReal)`. -/
theorem seminormDeviation_eq_const_of_isometry {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (p : Seminorm ℝ X) {S : StronglyContinuousSemigroup X}
    (hp_iso : ∀ t : ℝ, 0 ≤ t → ∀ z : X, p (S.realOperator t z) = p z) (u₀ uRef : X) :
    (∀ t : ℝ, 0 ≤ t → seminormDeviation p S u₀ uRef t = p (u₀ - uRef)) ∧
      Filter.liminf (fun t : ℝ ↦ (seminormDeviation p S u₀ uRef t : EReal)) Filter.atTop =
        (p (u₀ - uRef) : EReal) ∧
      Filter.limsup (fun t : ℝ ↦ (seminormDeviation p S u₀ uRef t : EReal)) Filter.atTop =
        (p (u₀ - uRef) : EReal) := by
  have hconst : ∀ t : ℝ, 0 ≤ t → seminormDeviation p S u₀ uRef t = p (u₀ - uRef) := by
    intro t ht
    rw [seminormDeviation_def, ← map_sub (S.realOperator t), hp_iso t ht]
  have hev : (fun t : ℝ ↦ (seminormDeviation p S u₀ uRef t : EReal)) =ᶠ[Filter.atTop]
      fun _ : ℝ ↦ (p (u₀ - uRef) : EReal) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    rw [hconst t ht]
  exact ⟨hconst, (Filter.liminf_congr hev).trans (Filter.liminf_const (p (u₀ - uRef) : EReal)),
    (Filter.limsup_congr hev).trans (Filter.limsup_const (p (u₀ - uRef) : EReal))⟩

/-- No $C_0$-semigroup preserving a physical seminorm `p` admits a `p`-relatively chaotic
trajectory. -/
theorem not_isSeminormRelativelyChaoticTrajectory_of_isometry {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (p : Seminorm ℝ X) {S : StronglyContinuousSemigroup X}
    (hp_iso : ∀ t : ℝ, 0 ≤ t → ∀ z : X, p (S.realOperator t z) = p z) (u₀ uRef : X) :
    ¬ IsSeminormRelativelyChaoticTrajectory p S u₀ uRef := by
  intro hrel
  have hsup := (seminormDeviation_eq_const_of_isometry p hp_iso u₀ uRef).2.2
  rw [hrel.2] at hsup
  exact EReal.coe_ne_top _ hsup.symm

/-- **No relative chaos in any equivalent physical norm for norm-nonexpansive semigroups
(`cor:weak_devaney_not_physical`)**: if `‖S(t) z‖ ≤ ‖z‖` for all `t ≥ 0` and `z ∈ X` (in
particular if `S` is isometric or unitary in `‖·‖`), then for every seminorm `p` satisfying
`IsEquivalentNorm p` and every `u₀, uRef ∈ X`, the trajectory is neither `p`-relatively chaotic nor
norm-relatively chaotic. -/
theorem not_isSeminormRelativelyChaoticTrajectory_of_equivalent_isometry
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : Seminorm ℝ X}
    (hp : IsEquivalentNorm p) {S : StronglyContinuousSemigroup X}
    (hcontr : ∀ t : ℝ, 0 ≤ t → ∀ z : X, ‖S.realOperator t z‖ ≤ ‖z‖) (u₀ uRef : X) :
    ¬ IsSeminormRelativelyChaoticTrajectory p S u₀ uRef ∧
      ¬ IsRelativelyChaoticTrajectory S u₀ uRef := by
  obtain ⟨c, C, _, hC_pos, hbd⟩ := hp
  constructor
  · intro hp_rel
    rw [isSeminormRelativelyChaoticTrajectory_iff_forall_exists] at hp_rel
    obtain ⟨t, ht0, hgt⟩ := hp_rel.2 (C * ‖u₀ - uRef‖) 0
    have hle : seminormDeviation p S u₀ uRef t ≤ C * ‖u₀ - uRef‖ := by
      rw [seminormDeviation_def, ← map_sub (S.realOperator t)]
      exact (hbd (S.realOperator t (u₀ - uRef))).2.trans
        (mul_le_mul_of_nonneg_left (hcontr t ht0 (u₀ - uRef)) hC_pos.le)
    exact (not_lt_of_ge hle) hgt
  · intro hrel
    rw [isRelativelyChaoticTrajectory_iff_forall_exists] at hrel
    obtain ⟨t, ht0, hgt⟩ := hrel.2 ‖u₀ - uRef‖ 0
    rw [deviation_def, ← map_sub (S.realOperator t)] at hgt
    exact (not_lt_of_ge (hcontr t ht0 (u₀ - uRef))) hgt

/-- Direct specialization of `cor:weak_devaney_not_physical` to unitary $C_0$-groups on complex
Hilbert spaces and any physical norm equivalent to the Hilbert norm. -/
theorem unitary_not_seminormRelativelyChaotic_of_isEquivalentNorm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : StronglyContinuousGroup H) (hU : U.IsUnitary)
    {p : Seminorm ℝ H} (hp : IsEquivalentNorm p) (u₀ uRef : H) :
    ¬ IsSeminormRelativelyChaoticTrajectory p U.toSemigroup u₀ uRef ∧
      ¬ IsRelativelyChaoticTrajectory U.toSemigroup u₀ uRef :=
  not_isSeminormRelativelyChaoticTrajectory_of_equivalent_isometry hp
    (fun t ht z ↦ by rw [U.toSemigroup_realOperator_of_nonneg ht, hU.norm_map]) u₀ uRef

end SeminormRelativeChaosRemedy

/-! ### Section 6: Topology Independence and Physical-Norm Equivalence -/

section TopologyIndependenceAndPhysicalNorm

private lemma deviation_eq_norm_realOperator_sub_aux {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (S : StronglyContinuousSemigroup X) (u₀ uRef : X) (t : ℝ) :
    deviation S u₀ uRef t = ‖S.realOperator t (u₀ - uRef)‖ := by
  rw [deviation_def, ← map_sub (S.realOperator t)]

/-- **Invariance under weaker locally convex topologies (`lem:topology_independence`)**: let `τ`
be any locally convex topology on `X` weaker than the norm topology
(`UniformSpace.toTopologicalSpace ≤ τ`). Then `IsRelativelyChaoticTrajectory S u₀ uRef` is
determined purely by the numerical norm values `t ↦ ‖S.realOperator t (u₀ - uRef)‖`, and when `X`
is viewed with `τ`, every orbit remains continuous at `0` into `(X, τ)` while any relatively
chaotic trajectory visits arbitrarily small convex `τ`-neighborhoods of `0` at arbitrarily large
times alongside unbounded norm excursions. -/
theorem isRelativelyChaoticTrajectory_independent_of_weaker_topology
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (τ : TopologicalSpace X) (hweaker : UniformSpace.toTopologicalSpace ≤ τ)
    (hlc : @LocallyConvexSpace ℝ X _ _ _ _ τ)
    (S : StronglyContinuousSemigroup X) (u₀ uRef : X) :
    (IsRelativelyChaoticTrajectory S u₀ uRef ↔
      Filter.liminf (fun t : ℝ ↦ (‖S.realOperator t (u₀ - uRef)‖ : EReal)) Filter.atTop = 0 ∧
        Filter.limsup (fun t : ℝ ↦ (‖S.realOperator t (u₀ - uRef)‖ : EReal)) Filter.atTop = ⊤) ∧
    (∀ x : X, @ContinuousAt ℝ X inferInstance τ (fun t : ℝ ↦ S.realOperator t x) 0) ∧
    (IsRelativelyChaoticTrajectory S u₀ uRef →
      ∀ U ∈ @nhds X τ 0, ∃ V ∈ @nhds X τ 0, Convex ℝ V ∧ V ⊆ U ∧
        ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ S.realOperator t u₀ - S.realOperator t uRef ∈ V) := by
  refine ⟨?_, fun x ↦ ?_, fun hrel U hU ↦ ?_⟩
  · simp only [isRelativelyChaoticTrajectory_iff, deviation_eq_norm_realOperator_sub_aux]
  · have hcont0 : @ContinuousAt ℝ X inferInstance UniformSpace.toTopologicalSpace
        (fun t : ℝ ↦ S.realOperator t x) 0 := S.realOperator_continuousAt_zero x
    exact (@ContinuousAt.tendsto ℝ X inferInstance UniformSpace.toTopologicalSpace _ 0
      hcont0).mono_right (nhds_mono hweaker)
  · obtain ⟨V, ⟨hV_nhds, hV_conv⟩, hVU⟩ :=
      (@LocallyConvexSpace.convex_basis_zero ℝ X _ _ _ _ τ hlc).mem_iff.mp hU
    refine ⟨V, hV_nhds, hV_conv, hVU, fun T ↦ ?_⟩
    obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (nhds_mono hweaker hV_nhds)
    obtain ⟨t, htT, hlt⟩ := (isRelativelyChaoticTrajectory_iff_forall_exists S u₀ uRef).mp hrel
      |>.1 ε hε_pos T
    refine ⟨t, htT, hball ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    rwa [deviation_def] at hlt

/-- **Relative chaos as a topology-robust remedy (`thm:relative_remedy`)**: for any fixed physical
seminorm `p : Seminorm ℝ X`, `IsSeminormRelativelyChaoticTrajectory p S u₀ uRef` is equivalent to
the pure quantitative attenuation/amplification criterion on `t ↦ p (S.realOperator t (u₀ - uRef))`,
and orbits remain strongly continuous at `0` under every locally convex topology `τ` weaker than
the norm topology without altering the relative-chaos truth value. -/
theorem relative_chaos_remedy_iff
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : Seminorm ℝ X) (S : StronglyContinuousSemigroup X) (u₀ uRef : X) :
    (IsSeminormRelativelyChaoticTrajectory p S u₀ uRef ↔
      (∀ ε : ℝ, 0 < ε → ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ p (S.realOperator t (u₀ - uRef)) < ε) ∧
        (∀ R : ℝ, ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ R < p (S.realOperator t (u₀ - uRef)))) ∧
    (∀ τ : TopologicalSpace X, UniformSpace.toTopologicalSpace ≤ τ →
      @LocallyConvexSpace ℝ X _ _ _ _ τ →
      @ContinuousAt ℝ X inferInstance τ (fun t : ℝ ↦ S.realOperator t (u₀ - uRef)) 0) := by
  refine ⟨?_, fun τ hweaker hlc ↦
    (isRelativelyChaoticTrajectory_independent_of_weaker_topology τ hweaker hlc S u₀ uRef).2.1
      (u₀ - uRef)⟩
  rw [isSeminormRelativelyChaoticTrajectory_iff_forall_exists]
  simp only [seminormDeviation_def, ← map_sub (S.realOperator _)]

/-- **Equivalence of growth, decay, and relative chaos for physical norms (`prop:physical_norm`)**:
if `p : Seminorm ℝ X` is an equivalent norm on `X` (`IsEquivalentNorm p`), then for every
$C_0$-semigroup `S` and every pair `u₀, uRef ∈ X`:
1. unbounded growth in `p` (`limsup = ⊤`) holds if and only if unbounded growth holds in `‖·‖`,
2. repeated arbitrarily small decay in `p` (`liminf = 0`) holds if and only if it holds in `‖·‖`,
3. `p`-relative chaos holds if and only if canonical norm-anchored relative chaos holds. -/
theorem isRelativelyChaoticTrajectory_iff_of_isEquivalentNorm
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : Seminorm ℝ X} (hp : IsEquivalentNorm p)
    (S : StronglyContinuousSemigroup X) (u₀ uRef : X) :
    (Filter.limsup (fun t : ℝ ↦ (seminormDeviation p S u₀ uRef t : EReal)) Filter.atTop = ⊤ ↔
      Filter.limsup (fun t : ℝ ↦ (deviation S u₀ uRef t : EReal)) Filter.atTop = ⊤) ∧
    (Filter.liminf (fun t : ℝ ↦ (seminormDeviation p S u₀ uRef t : EReal)) Filter.atTop = 0 ↔
      Filter.liminf (fun t : ℝ ↦ (deviation S u₀ uRef t : EReal)) Filter.atTop = 0) ∧
    (IsSeminormRelativelyChaoticTrajectory p S u₀ uRef ↔
      IsRelativelyChaoticTrajectory S u₀ uRef) := by
  obtain ⟨c, C, hc_pos, hC_pos, hbd⟩ := hp
  have hpoint : ∀ t : ℝ,
      c * deviation S u₀ uRef t ≤ seminormDeviation p S u₀ uRef t ∧
        seminormDeviation p S u₀ uRef t ≤ C * deviation S u₀ uRef t :=
    fun t ↦ hbd (S.realOperator t u₀ - S.realOperator t uRef)
  have hsup :
      Filter.limsup (fun t : ℝ ↦ (seminormDeviation p S u₀ uRef t : EReal)) Filter.atTop = ⊤ ↔
        Filter.limsup (fun t : ℝ ↦ (deviation S u₀ uRef t : EReal)) Filter.atTop = ⊤ := by
    rw [ereal_limsup_eq_top_iff_forall_exists, ereal_limsup_eq_top_iff_forall_exists]
    constructor
    · intro hp_unb R T
      let R' : ℝ := max R 0
      obtain ⟨t, htT, hgt⟩ := hp_unb (C * R') T
      refine ⟨t, htT, (le_max_left R 0).trans_lt ?_⟩
      exact lt_of_mul_lt_mul_left (hgt.trans_le (hpoint t).2) hC_pos.le
    · intro h_unb R T
      let R' : ℝ := max R 0
      obtain ⟨t, htT, hgt⟩ := h_unb (R' / c) T
      refine ⟨t, htT, (le_max_left R 0).trans_lt ?_⟩
      have hmul : R' < c * deviation S u₀ uRef t := (div_lt_iff₀' hc_pos).mp hgt
      exact hmul.trans_le (hpoint t).1
  have hinf :
      Filter.liminf (fun t : ℝ ↦ (seminormDeviation p S u₀ uRef t : EReal)) Filter.atTop = 0 ↔
        Filter.liminf (fun t : ℝ ↦ (deviation S u₀ uRef t : EReal)) Filter.atTop = 0 := by
    rw [ereal_liminf_eq_zero_iff_forall_exists (fun t _ ↦ seminormDeviation_nonneg p S u₀ uRef t),
      ereal_liminf_eq_zero_iff_forall_exists (fun t _ ↦ deviation_nonneg S u₀ uRef t)]
    constructor
    · intro hp_dec ε hε T
      obtain ⟨t, htT, hlt⟩ := hp_dec (c * ε) (mul_pos hc_pos hε) T
      refine ⟨t, htT, ?_⟩
      exact lt_of_mul_lt_mul_left ((hpoint t).1.trans_lt hlt) hc_pos.le
    · intro h_dec ε hε T
      obtain ⟨t, htT, hlt⟩ := h_dec (ε / C) (div_pos hε hC_pos) T
      refine ⟨t, htT, (hpoint t).2.trans_lt ?_⟩
      exact (lt_div_iff₀' hC_pos).mp hlt
  refine ⟨hsup, hinf, ?_⟩
  rw [isSeminormRelativelyChaoticTrajectory_def, isRelativelyChaoticTrajectory_iff, hinf, hsup]

/-- **Physical-Norm Principle (`Principle` & `IsPhysicalTopology`, Section 6.2)**:
1. Every physical seminorm `p : Seminorm ℝ X` induces a physical locally convex vector
   topology `seminormVectorTopology p` satisfying `IsPhysicalTopology (seminormVectorTopology p)`
   and `WithSeminorms (fun _ : Unit ↦ p)`.
2. Whenever `p` is an equivalent physical norm (`IsEquivalentNorm p`), `seminormVectorTopology p`
   coincides with the canonical norm topology on `X`, so both topological chaos
   (`IsTopologicallyHypercyclic`, `IsTopologicallyDevaneyChaotic`) and trajectory-level relative
   chaos (`IsSeminormRelativelyChaoticTrajectory`) with respect to `p` agree with the canonical
   norm-anchored notions. -/
theorem physical_norm_principle {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : Seminorm ℝ X) :
    IsPhysicalTopology (seminormVectorTopology p) ∧
    @WithSeminorms ℝ X Unit _ _ _ (fun _ : Unit ↦ p) (seminormVectorTopology p) ∧
    @LocallyConvexSpace ℝ X _ _ _ _ (seminormVectorTopology p) ∧
    (IsEquivalentNorm p →
      seminormVectorTopology p = (inferInstance : TopologicalSpace X) ∧
      (∀ S : StronglyContinuousSemigroup X,
        (IsTopologicallyHypercyclic (seminormVectorTopology p) S ↔ IsHypercyclicSemigroup S) ∧
        (IsTopologicallyDevaneyChaotic (seminormVectorTopology p) S ↔
          IsDevaneyChaoticSemigroup S)) ∧
      (∀ (S : StronglyContinuousSemigroup X) (u₀ uRef : X),
        IsSeminormRelativelyChaoticTrajectory p S u₀ uRef ↔
          IsRelativelyChaoticTrajectory S u₀ uRef)) := by
  have hws : @WithSeminorms ℝ X Unit _ _ _ (fun _ : Unit ↦ p) (seminormVectorTopology p) :=
    @WithSeminorms.mk ℝ X Unit _ _ _ (fun _ : Unit ↦ p) (seminormVectorTopology p) rfl
  refine ⟨isPhysicalTopology_seminormVectorTopology p, hws,
    @WithSeminorms.toLocallyConvexSpace ℝ X Unit _ _ _ _ _ _
      (seminormVectorTopology p) (fun _ : Unit ↦ p) hws,
    fun hp ↦ ?_⟩
  obtain ⟨c, C, hc_pos, hC_pos, hbd⟩ := hp
  have hws_norm : WithSeminorms (fun _ : Unit ↦ p) := by
    rw [withSeminorms_iff_mem_nhds_isVonNBounded]
    refine ⟨?_, ?_⟩
    · refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (one_div_pos.mpr hC_pos)) ?_
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      rw [Seminorm.mem_ball_zero]
      calc p x ≤ C * ‖x‖ := (hbd x).2
        _ < C * (1 / C) := mul_lt_mul_of_pos_left hx hC_pos
        _ = 1 := mul_one_div_cancel hC_pos.ne'
    · rw [(norm_withSeminorms ℝ X).isVonNBounded_iff_seminorm_bounded]
      intro _
      refine ⟨1 / c, one_div_pos.mpr hc_pos, fun x hx ↦ ?_⟩
      rw [Seminorm.mem_ball_zero] at hx
      rw [coe_normSeminorm]
      exact (lt_div_iff₀' hc_pos).mpr ((hbd x).1.trans_lt hx)
  have htop_eq : seminormVectorTopology p = (inferInstance : TopologicalSpace X) :=
    hws_norm.withSeminorms_eq.symm
  refine ⟨htop_eq, fun S ↦ ?_, fun S u₀ uRef ↦
    (isRelativelyChaoticTrajectory_iff_of_isEquivalentNorm ⟨c, C, hc_pos, hC_pos, hbd⟩ S u₀
      uRef).2.2⟩
  rw [htop_eq]
  exact ⟨Iff.rfl, Iff.rfl⟩

end TopologyIndependenceAndPhysicalNorm

end Papers.arxiv_2602_11009

end
