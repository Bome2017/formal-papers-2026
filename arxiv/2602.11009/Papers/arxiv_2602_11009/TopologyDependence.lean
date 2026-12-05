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
public import Papers.arxiv_2602_11009.Defs
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic

import PaperLib.Dynamics.LinearDynamics.Chaos.GodefroyShapiro
import Mathlib.Topology.Baire.CompleteMetrizable
import Papers.arxiv_2602_11009.BoundedMarkushevich
import Papers.arxiv_2602_11009.TopologyCoarseEmbedding
import Papers.arxiv_2602_11009.TopologyMarkushevichOperator
import Papers.arxiv_2602_11009.WeightedShiftApproximation

/-!
# Topology Dependence of Devaney Chaos on General Banach Spaces

This module formalizes Section 3 (`sec:topology_dependence`) and Section 6.1
(`prop:topology_sensitivity`) of `arXiv:2602.11009v1`, analyzing how density, hypercyclicity, and
Devaney chaos depend on the ambient topology $\tau$ on a Banach space $X$:

1. **Monotonicity under finer vs. coarser topologies (`lem:finer_coarser`,
   `prop:devaney_topology`)**: density, $\tau$-hypercyclicity, and $\tau$-Devaney chaos transfer
   from any finer topology $\tau_1$ to any coarser topology $\tau_2$, while the converse fails in
   general (`exists_finer_coarser_dense_not_dense`).
2. **Norm-vs.-coarser locally convex topology sensitivity on arbitrary infinite-dimensional
   separable complex Banach spaces (`thm:topology_sensitive`, `cor:not_intrinsic`,
   `prop:topology_sensitivity`)**: combining Pełczyński's bounded Markushevich basis theorem
   (`exists_bounded_markushevich_basis`), the bounded generator `markushevichGenCLM`, the
   injective coarse embedding `markushevichCoarseCLM`, and the weighted backward-shift
   preimage density theorem `dense_weighted_exp_preimage`, every infinite-dimensional separable
   complex Banach space $X$ admits a bounded linear operator $G \in \mathcal{L}(X)$ and a
   strictly coarser Hausdorff locally convex topology $\tau$ on $X$ such that $\exp(t G)$ is
   $\tau$-Devaney chaotic while failing to be hypercyclic, failing to have dense periodic points,
   and failing to be Devaney chaotic in the norm topology.

## Main declarations

- `Papers.arxiv_2602_11009.dense_of_finer_topology`,
  `Papers.arxiv_2602_11009.exists_finer_coarser_dense_not_dense`: `lem:finer_coarser`.
- `Papers.arxiv_2602_11009.isTopologicallyHypercyclic_of_finer`,
  `Papers.arxiv_2602_11009.isTopologicallyDevaneyChaotic_of_finer`,
  `Papers.arxiv_2602_11009.isWeaklyDevaneyChaotic_of_isDevaneyChaoticSemigroup`:
  `prop:devaney_topology`.
- `Papers.arxiv_2602_11009.exists_topology_sensitive_devaney_banach`,
  `Papers.arxiv_2602_11009.devaney_chaos_not_intrinsic`,
  `Papers.arxiv_2602_11009.exists_coarser_locallyConvex_devaney_not_norm`:
  `thm:topology_sensitive`, `cor:not_intrinsic`, and `prop:topology_sensitivity`.

## Source correspondence

- `Chaos_relative_Beyond_topolo.tex` (`arXiv:2602.11009v1`):
  - Section 3 (`sec:topology_dependence`): `lem:finer_coarser`, `prop:devaney_topology`,
    `thm:topology_sensitive`, `cor:not_intrinsic`.
  - Section 6.1 (`TIRCR`): `prop:topology_sensitivity`.
  - See `WeakAndPhysicalTopology.lean` for `ex:weak_vs_norm` and Section 4.1 / Section 6.2.

## Formalization Notes

None in `lem:finer_coarser`, `prop:devaney_topology`, `thm:topology_sensitive`,
`cor:not_intrinsic`, or `prop:topology_sensitivity` when comparing the norm topology with a
strictly coarser Hausdorff locally convex topology; see `WeakAndPhysicalTopology.lean` and
`README.md#formalization-notes` for the refutation of the weak-topology unitary claim in
`ex:weak_vs_norm` and
`thm:exist_weak_hypercyclic_isometry`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2602_11009

open TauCeti.Semigroups

/-! ### Section 3.2: Finer vs. Coarser Topologies (`lem:finer_coarser`, `prop:devaney_topology`) -/

section FinerCoarser

/-- **Monotonicity of density (`lem:finer_coarser`)**: if `τ₁` is finer than `τ₂` (`τ₁ ≤ τ₂` in
Mathlib's lattice of topologies, where `≤` means more open sets), then every `τ₁`-dense subset of
`X` is `τ₂`-dense. -/
theorem dense_of_finer_topology {X : Type*} {τ₁ τ₂ : TopologicalSpace X} (hfiner : τ₁ ≤ τ₂)
    {A : Set X} (hA : @Dense X τ₁ A) :
    @Dense X τ₂ A := by
  rw [@dense_iff_inter_open X τ₂]
  rw [@dense_iff_inter_open X τ₁] at hA
  intro U hU hUne
  exact hA U (hfiner U hU) hUne

/-- Failure of the converse in `lem:finer_coarser`: there exist a type `X`, two topologies
`τ₁ ≤ τ₂` on `X`, and a subset `A ⊆ X` that is `τ₂`-dense but not `τ₁`-dense. -/
theorem exists_finer_coarser_dense_not_dense :
    ∃ (X : Type) (τ₁ τ₂ : TopologicalSpace X) (A : Set X),
      τ₁ ≤ τ₂ ∧ @Dense X τ₂ A ∧ ¬ @Dense X τ₁ A := by
  refine ⟨ℝ, ⊥, ⊤, {(0 : ℝ)}, bot_le, ?_, ?_⟩
  · rw [@dense_iff_inter_open ℝ ⊤]
    intro U hU ⟨x, hxU⟩
    rcases (TopologicalSpace.isOpen_top_iff U).mp hU with h_emp | rfl
    · exact absurd hxU (h_emp ▸ Set.notMem_empty x)
    · exact ⟨0, Set.mem_univ 0, Set.mem_singleton 0⟩
  · intro hA
    rw [@dense_iff_inter_open ℝ ⊥] at hA
    obtain ⟨y, hy1, hy0⟩ := hA {(1 : ℝ)} trivial ⟨1, Set.mem_singleton 1⟩
    rw [Set.mem_singleton_iff] at hy1 hy0
    norm_num [hy0] at hy1

/-- Monotonicity of topological hypercyclicity from a finer topology `τ₁` to a coarser topology
`τ₂`. -/
theorem isTopologicallyHypercyclic_of_finer {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {τ₁ τ₂ : TopologicalSpace X} (hfiner : τ₁ ≤ τ₂) {S : StronglyContinuousSemigroup X}
    (hS : IsTopologicallyHypercyclic τ₁ S) :
    IsTopologicallyHypercyclic τ₂ S := by
  obtain ⟨x, hx⟩ := hS
  exact ⟨x, dense_of_finer_topology hfiner hx⟩

/-- **Monotonicity of topological Devaney chaos (`prop:devaney_topology`)**: if `τ₁` is finer than
`τ₂` (`τ₁ ≤ τ₂`), then `τ₁`-Devaney chaos implies `τ₂`-Devaney chaos. -/
theorem isTopologicallyDevaneyChaotic_of_finer {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {τ₁ τ₂ : TopologicalSpace X} (hfiner : τ₁ ≤ τ₂)
    {S : StronglyContinuousSemigroup X} (hS : IsTopologicallyDevaneyChaotic τ₁ S) :
    IsTopologicallyDevaneyChaotic τ₂ S :=
  ⟨isTopologicallyHypercyclic_of_finer hfiner hS.1, dense_of_finer_topology hfiner hS.2⟩

/-- Specialization of `prop:devaney_topology` from the norm topology to the weak topology
`weakTopology 𝕜 X`. -/
theorem isWeaklyDevaneyChaotic_of_isDevaneyChaoticSemigroup (𝕜 : Type*) {X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace 𝕜 X]
    {S : StronglyContinuousSemigroup X} (hS : IsDevaneyChaoticSemigroup S) :
    IsWeaklyDevaneyChaotic 𝕜 S :=
  isTopologicallyDevaneyChaotic_of_finer (norm_le_weakTopology 𝕜 X) hS

end FinerCoarser

/-! ### Section 3.2 & 6.1: Topology-Sensitive Chaos via Bounded Markushevich Basis -/

section TopologySensitiveBanach

private lemma isTopologicallyHypercyclic_coarseTopology {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedSpace ℂ X] [IsScalarTower ℝ ℂ X] [CompleteSpace X]
    {e : ℕ → X} {f : ℕ → StrongDual ℂ X}
    (he_norm : ∀ n : ℕ, ‖e n‖ ≤ 3) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5)
    (hbi : ∀ i j : ℕ, f i (e j) = if i = j then 1 else 0) :
    IsTopologicallyHypercyclic
      (TopologicalSpace.induced (markushevichCoarseCLM f hf_norm) inferInstance)
      (ofBoundedComplex (markushevichGenCLM e f he_norm hf_norm)) := by
  let J := markushevichCoarseCLM f hf_norm
  let S := ofBoundedComplex (markushevichGenCLM e f he_norm hf_norm)
  let B := Dynamics.lpOneBackwardShift
  have : TopologicalSpace.SeparableSpace Lp1C := Dynamics.separableSpace_lpOne
  obtain ⟨b, hb_cnt, hb_no_empty, hb_basis⟩ := TopologicalSpace.exists_countable_basis Lp1C
  have : Countable b := hb_cnt.to_subtype
  let U : b → Set Lp1C := fun V ↦
    {c : Lp1C | ∃ t : ℝ, 0 ≤ t ∧
      (NormedSpace.exp (((2 * t : ℝ) : ℂ) • B)) (evenWeightCLM c) ∈ (V : Set Lp1C)}
  have hU_open : ∀ V : b, IsOpen (U V) := fun V ↦ by
    have heq : U V = ⋃ t : {t : ℝ // 0 ≤ t},
        (((NormedSpace.exp (((2 * t.1 : ℝ) : ℂ) • B)).comp evenWeightCLM) ⁻¹' (V : Set Lp1C)) := by
      ext c; simp [U]
    rw [heq]
    exact isOpen_iUnion fun t ↦
      (hb_basis.isOpen V.2).preimage
        ((NormedSpace.exp (((2 * t.1 : ℝ) : ℂ) • B)).comp evenWeightCLM).continuous
  have hU_dense : ∀ V : b, Dense (U V) := fun V ↦
    dense_weighted_exp_preimage (hb_basis.isOpen V.2)
      (Set.nonempty_iff_ne_empty.mpr fun h0 ↦ hb_no_empty (h0 ▸ V.2))
  obtain ⟨cStar, hcStar⟩ := (dense_iInter_of_isOpen hU_open hU_dense).nonempty
  refine ⟨evenSynthesisCLM e he_norm cStar, ?_⟩
  rw [@dense_iff_inter_open X (TopologicalSpace.induced J inferInstance)]
  rintro W ⟨W₀, hW₀_open, rfl⟩ ⟨x₀, hx₀⟩
  obtain ⟨V₀, hV₀_b, hJx₀_V₀, hV₀_sub⟩ :=
    hb_basis.mem_nhds_iff.mp (hW₀_open.mem_nhds hx₀)
  obtain ⟨t, ht, ht_mem⟩ := Set.mem_iInter.mp hcStar ⟨V₀, hV₀_b⟩
  refine ⟨S.realOperator t (evenSynthesisCLM e he_norm cStar), ?_, t, ht, rfl⟩
  change J (S.realOperator t (evenSynthesisCLM e he_norm cStar)) ∈ W₀
  rw [intertwine_realOperator_markushevichGen he_norm hf_norm hbi ht cStar]
  exact hV₀_sub ht_mem

/-- **Topology sensitivity of Devaney chaos on infinite-dimensional separable complex Banach spaces
(`thm:topology_sensitive`)**: every infinite-dimensional separable complex Banach space `X` admits
a bounded linear generator `G : X →L[ℂ] X` and a strictly coarser Hausdorff locally convex vector
topology `τ` on `X` such that the norm-continuous semigroup `exp(t G)` is `τ`-Devaney chaotic while
failing to be hypercyclic, failing to have dense periodic points, and failing to be Devaney chaotic
in the norm topology. -/
theorem exists_topology_sensitive_devaney_banach (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedSpace ℂ X] [IsScalarTower ℝ ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (hX : ¬ FiniteDimensional ℂ X) :
    ∃ G : X →L[ℂ] X,
      let S := StronglyContinuousSemigroup.ofBounded (G.restrictScalars ℝ)
      ∃ τ : TopologicalSpace X,
        UniformSpace.toTopologicalSpace < τ ∧
        @T2Space X τ ∧
        @IsTopologicalAddGroup X τ _ ∧
        @ContinuousSMul ℝ X _ _ τ ∧
        @LocallyConvexSpace ℝ X _ _ _ _ τ ∧
        IsTopologicallyDevaneyChaotic τ S ∧
        ¬ IsHypercyclicSemigroup S ∧
        ¬ @Dense X UniformSpace.toTopologicalSpace (periodicPoints S) ∧
        ¬ IsDevaneyChaoticSemigroup S := by
  obtain ⟨e, f, he_norm, hf_norm, hbi, _, hf_tot⟩ := exists_bounded_markushevich_basis ℂ X hX
  let G := markushevichGenCLM e f he_norm hf_norm
  let J := markushevichCoarseCLM f hf_norm
  let J_real : X →L[ℝ] Lp1C := J.restrictScalars ℝ
  let J_rlin : X →ₗ[ℝ] Lp1C := J_real.toLinearMap
  have hJ_inj : Function.Injective J_rlin := markushevichCoarseCLM_injective hf_norm hf_tot
  have hle : (UniformSpace.toTopologicalSpace : TopologicalSpace X) ≤
      TopologicalSpace.induced J_rlin inferInstance :=
    continuous_iff_le_induced.mp J.continuous
  have hhc_tau : IsTopologicallyHypercyclic
      (TopologicalSpace.induced J_rlin inferInstance) (ofBoundedComplex G) :=
    isTopologicallyHypercyclic_coarseTopology he_norm hf_norm hbi
  have hper_tau : @Dense X (TopologicalSpace.induced J_rlin inferInstance)
      (periodicPoints (ofBoundedComplex G)) :=
    dense_periodicPoints_coarseTopology he_norm hf_norm hbi
  have hnot_hc : ¬ IsHypercyclicSemigroup (ofBoundedComplex G) :=
    not_isHypercyclic_markushevichGen he_norm hf_norm hbi
  have hnot_per : ¬ Dense (periodicPoints (ofBoundedComplex G)) :=
    not_dense_periodicPoints_markushevichGen he_norm hf_norm hbi
  rw [ofBoundedComplex_def] at hhc_tau hper_tau hnot_hc hnot_per
  have hlt : (UniformSpace.toTopologicalSpace : TopologicalSpace X) <
      TopologicalSpace.induced J_rlin inferInstance :=
    lt_of_le_of_ne hle fun heq ↦ hnot_per (by rw [← heq] at hper_tau; exact hper_tau)
  have ht2 : @T2Space X (TopologicalSpace.induced J_rlin inferInstance) := by
    let _ : TopologicalSpace X := TopologicalSpace.induced J_rlin inferInstance
    exact (Topology.IsEmbedding.mk ⟨rfl⟩ hJ_inj).t2Space
  have hgrp : @IsTopologicalAddGroup X (TopologicalSpace.induced J_rlin inferInstance) _ := by
    let _ : TopologicalSpace X := TopologicalSpace.induced J_rlin inferInstance
    exact Topology.IsInducing.isTopologicalAddGroup J_rlin.toAddMonoidHom ⟨rfl⟩
  have hsmul : @ContinuousSMul ℝ X _ _ (TopologicalSpace.induced J_rlin inferInstance) := by
    let _ : TopologicalSpace X := TopologicalSpace.induced J_rlin inferInstance
    exact Topology.IsInducing.continuousSMul (g := J_rlin) (f := id) ⟨rfl⟩ continuous_id
      (fun {c x} ↦ map_smul J_rlin c x)
  have hlc : @LocallyConvexSpace ℝ X _ _ _ _
      (TopologicalSpace.induced J_rlin inferInstance) := by
    let _ : TopologicalSpace X := TopologicalSpace.induced J_rlin inferInstance
    have : LocallyConvexSpace ℝ Lp1C := (norm_withSeminorms ℝ Lp1C).toLocallyConvexSpace
    exact Topology.IsInducing.locallyConvexSpace (f := J_rlin) ⟨rfl⟩
  exact ⟨G, TopologicalSpace.induced J_rlin inferInstance, hlt, ht2, hgrp, hsmul, hlc,
    ⟨hhc_tau, hper_tau⟩, hnot_hc, hnot_per, fun hdev ↦ hnot_hc hdev.1⟩

/-- **Devaney chaos is not intrinsic to the linear evolution alone (`cor:not_intrinsic`)**: on any
infinite-dimensional separable complex Banach space `X`, there exist a $C_0$-semigroup `S` and two
comparable Hausdorff locally convex topologies `τ₁ < τ₂` on `X` such that `S` is `τ₂`-Devaney
chaotic but not `τ₁`-Devaney chaotic. -/
theorem devaney_chaos_not_intrinsic (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedSpace ℂ X] [IsScalarTower ℝ ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (hX : ¬ FiniteDimensional ℂ X) :
    ∃ (S : StronglyContinuousSemigroup X) (τ₁ τ₂ : TopologicalSpace X),
      τ₁ < τ₂ ∧
      @T2Space X τ₁ ∧ @IsTopologicalAddGroup X τ₁ _ ∧
      @ContinuousSMul ℝ X _ _ τ₁ ∧ @LocallyConvexSpace ℝ X _ _ _ _ τ₁ ∧
      @T2Space X τ₂ ∧ @IsTopologicalAddGroup X τ₂ _ ∧
      @ContinuousSMul ℝ X _ _ τ₂ ∧ @LocallyConvexSpace ℝ X _ _ _ _ τ₂ ∧
      IsTopologicallyDevaneyChaotic τ₂ S ∧ ¬ IsTopologicallyDevaneyChaotic τ₁ S := by
  have hlc_norm : LocallyConvexSpace ℝ X := (norm_withSeminorms ℝ X).toLocallyConvexSpace
  have ht2_norm : T2Space X := inferInstance
  have hgrp_norm : IsTopologicalAddGroup X := inferInstance
  have hsmul_norm : ContinuousSMul ℝ X := inferInstance
  obtain ⟨G, hG⟩ := exists_topology_sensitive_devaney_banach X hX
  let S := StronglyContinuousSemigroup.ofBounded (G.restrictScalars ℝ)
  obtain ⟨τ, hlt, ht2, hgrp, hsmul, hlc, hdev_tau, _, _, hnot_dev⟩ := hG
  exact ⟨S, UniformSpace.toTopologicalSpace, τ, hlt,
    ht2_norm, hgrp_norm, hsmul_norm, hlc_norm,
    ht2, hgrp, hsmul, hlc, hdev_tau, hnot_dev⟩

/-- **Failure of topology invariance for hypercyclicity and Devaney chaos
(`prop:topology_sensitivity`)**: passing from the norm topology on an infinite-dimensional
separable Banach space `X` to a strictly coarser Hausdorff locally convex topology `τ` can turn a
non-hypercyclic, non-periodic-dense, non-Devaney-chaotic $C_0$-semigroup into a `τ`-hypercyclic and
`τ`-Devaney-chaotic one. -/
theorem exists_coarser_locallyConvex_devaney_not_norm :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : NormedSpace ℂ X)
      (_ : IsScalarTower ℝ ℂ X) (_ : CompleteSpace X) (_ : TopologicalSpace.SeparableSpace X)
      (S : StronglyContinuousSemigroup X) (τ : TopologicalSpace X),
      UniformSpace.toTopologicalSpace < τ ∧
      @T2Space X τ ∧
      @IsTopologicalAddGroup X τ _ ∧
      @ContinuousSMul ℝ X _ _ τ ∧
      @LocallyConvexSpace ℝ X _ _ _ _ τ ∧
      IsTopologicallyHypercyclic τ S ∧ ¬ IsHypercyclicSemigroup S ∧
      @Dense X τ (periodicPoints S) ∧
      ¬ @Dense X UniformSpace.toTopologicalSpace (periodicPoints S) ∧
      IsTopologicallyDevaneyChaotic τ S ∧ ¬ IsDevaneyChaoticSemigroup S := by
  have hsep : TopologicalSpace.SeparableSpace Lp1C := Dynamics.separableSpace_lpOne
  have hinf : ¬ FiniteDimensional ℂ Lp1C := by
    intro hfin
    have hli : LinearIndependent ℂ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 1 n (1 : ℂ)) := by
      rw [linearIndependent_iff']
      intro s g hsum i hi
      have hcoord := congrArg (fun u : Lp1C ↦ u i) hsum
      simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_zero, Pi.zero_apply] at hcoord
      rw [Finset.sum_eq_single i] at hcoord
      · simpa using hcoord
      · intro j _ hji
        rw [lp.coeFn_smul, Pi.smul_apply,
          lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 1 j (1 : ℂ) hji.symm, smul_zero]
      · intro hi'; exact absurd hi hi'
    have : IsNoetherian ℂ Lp1C := IsNoetherian.iff_fg.mpr hfin
    exact Infinite.not_finite hli.finite_of_isNoetherian
  obtain ⟨G, hG⟩ := exists_topology_sensitive_devaney_banach Lp1C hinf
  let S := StronglyContinuousSemigroup.ofBounded (G.restrictScalars ℝ)
  obtain ⟨τ, hlt, ht2, hgrp, hsmul, hlc, hdev_tau, hnot_hc, hnot_per, hnot_dev⟩ := hG
  exact ⟨Lp1C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hsep,
    S, τ, hlt, ht2, hgrp, hsmul, hlc,
    hdev_tau.1, hnot_hc, hdev_tau.2, hnot_per, hdev_tau, hnot_dev⟩

end TopologySensitiveBanach

end Papers.arxiv_2602_11009

end
