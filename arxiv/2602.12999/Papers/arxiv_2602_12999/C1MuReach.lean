module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Borrelli, Jean-Baptiste Follet,
   Boris Thibert, "Submanifolds of class $C^{1,α}$ and sets with positive $μ$-reach",
   arXiv:2602.12999 (v1), https://arxiv.org/abs/2602.12999v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12999.Defs
public import Papers.arxiv_2602_12999.DistanceGradient

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Positive $\mu$-Reach for Compact $C^1$ Submanifolds

This module formalizes Section 3.1 of Borrelli–Follet–Thibert (*Submanifolds of class $C^{1,\alpha}$
and sets with positive $\mu$-reach*, arXiv:2602.12999v1) under standard Lean axioms:

- **Tangent and normal limit lemmas** on $C^1$ embedded submanifolds:
  `mem_normalSubspace_of_tendsto` and `mem_tangentSubspace_of_tendsto_secant`;
- **Theorem 1.1** (`theo_c1_implique_continuite_fonction_crit`): every compact $C^1$ embedded
  submanifold $M \subseteq \mathbb{E}^n$ without boundary has strictly positive $\mu$-reach for
  every $\mu < 1$;
- **Continuity of the critical function at $0$** (`nonempty_offsetBoundary`,
  `tendsto_criticalFunction_zero`, `continuousWithinAt_criticalFunction_zero`);
- **Boundary remark after Lemma 3.1** (`remark_boundary_necessary_for_normal`): for the closed
  segment $[0, 1] \times \{0\} \subseteq \mathbb{E}^2$, the shortest-distance segment to an
  endpoint is not orthogonal to the tangent direction.
-/

public section

namespace Papers.arxiv_2602_12999

open Set Metric Topology Filter
open scoped ENNReal NNReal RealInnerProductSpace Manifold

/-! ### Continuity of normal spaces and secant limits on $C^1$ embedded submanifolds -/

section SubmanifoldLimits

variable {n d : ℕ}

/-- Extract a $C^1$ Euclidean slice chart around a point $p \in M$ of an embedded submanifold. -/
private lemma exists_c1_sliceChart {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 d M)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ M) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))),
      p ∈ e.source ∧
      TauCeti.IsSliceChart e
        (Set.univ ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin (n - d))))) M ∧
      ContDiffOn ℝ 1 e e.source ∧
      ContDiffOn ℝ 1 e.symm e.target := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hfd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hfc : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - d))) = n - d := finrank_euclideanSpace_fin
  have hd : d ≤ n := hfin ▸ ((Manifold.isEmbeddedSubmanifold_def _ _ _ _).mp hM).1
  have hiff := (Manifold.isEmbeddedSubmanifold_iff_of_finrank
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (F := EuclideanSpace ℝ (Fin d))
    (G := EuclideanSpace ℝ (Fin (n - d))) hfd (by rw [hfd, hfc, hfin]; omega)).mp hM
  obtain ⟨e, hpe, hslice, he, hesymm⟩ := hiff p hp
  exact ⟨e, hpe, hslice, (contMDiffOn_iff_contDiffOn).1 he, (contMDiffOn_iff_contDiffOn).1 hesymm⟩

/-- Tangent space characterization inside a $C^1$ Euclidean slice chart. -/
private lemma mem_tangentSubspace_iff_snd_fderiv_eq_zero {M : Set (EuclideanSpace ℝ (Fin n))}
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d)))}
    (hslice : TauCeti.IsSliceChart e
      (Set.univ ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin (n - d))))) M)
    (he : ContDiffOn ℝ 1 e e.source) (hesymm : ContDiffOn ℝ 1 e.symm e.target)
    {q : EuclideanSpace ℝ (Fin n)} (hqe : q ∈ e.source) (hqM : q ∈ M)
    {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ tangentSubspace M q ↔ ((fderiv ℝ e q) v).2 = 0 := by
  have htan := Manifold.submanifoldTangentSubspace_eq_ker_snd_mfderiv (r := 1) le_rfl hqe hqM
    hslice ((contMDiffOn_iff_contDiffOn).2 he) ((contMDiffOn_iff_contDiffOn).2 hesymm)
  rw [tangentSubspace_def, htan]
  change ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin (n - d)))).comp
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))) e q)) v = 0 ↔ _
  rw [mfderiv_eq_fderiv]
  rfl

/-- Inverse derivative identities for a $C^1$ local diffeomorphism. -/
private lemma fderiv_symm_comp_fderiv_c1 {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : OpenPartialHomeomorph E F}
    (he : ContDiffOn ℝ 1 e e.source) (hesymm : ContDiffOn ℝ 1 e.symm e.target)
    {x : E} (hx : x ∈ e.source) :
    (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ E ∧
      (fderiv ℝ e x).comp (fderiv ℝ e.symm (e x)) = ContinuousLinearMap.id ℝ F := by
  have hfe := ((he.differentiableOn one_ne_zero).differentiableAt
    (e.open_source.mem_nhds hx)).hasFDerivAt
  have hfs := ((hesymm.differentiableOn one_ne_zero).differentiableAt
    (e.open_target.mem_nhds (e.mapsTo hx))).hasFDerivAt
  have hleft_eq : (e.symm ∘ e) =ᶠ[𝓝 x] id :=
    Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hx) fun z hz ↦ e.left_inv hz
  have hleft := ((hfs.comp x hfe).congr_of_eventuallyEq hleft_eq.symm).unique (hasFDerivAt_id x)
  have hfe' : HasFDerivAt e (fderiv ℝ e (e.symm (e x))) (e.symm (e x)) := by
    simpa [e.left_inv hx] using hfe
  have hcomp_right :
      HasFDerivAt (e ∘ e.symm) ((fderiv ℝ e x).comp (fderiv ℝ e.symm (e x))) (e x) := by
    simpa [e.left_inv hx] using hfe'.comp (e x) hfs
  have hright_eq : (e ∘ e.symm) =ᶠ[𝓝 (e x)] id :=
    Filter.eventuallyEq_of_mem (e.open_target.mem_nhds (e.mapsTo hx)) fun z hz ↦ e.right_inv hz
  exact ⟨hleft, (hcomp_right.congr_of_eventuallyEq hright_eq.symm).unique (hasFDerivAt_id (e x))⟩

/-- Limits of normal vectors along a convergent sequence on a $C^1$ embedded submanifold belong
to the normal space at the limit point. -/
theorem mem_normalSubspace_of_tendsto {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 d M)
    {q v : ℕ → EuclideanSpace ℝ (Fin n)} {p v₀ : EuclideanSpace ℝ (Fin n)}
    (hqM : ∀ k, q k ∈ M) (hpM : p ∈ M)
    (hq : Tendsto q atTop (𝓝 p)) (hvN : ∀ k, v k ∈ normalSubspace M (q k))
    (hv : Tendsto v atTop (𝓝 v₀)) :
    v₀ ∈ normalSubspace M p := by
  obtain ⟨e, hpe, hslice, he, hesymm⟩ := exists_c1_sliceChart hM hpM
  rw [mem_normalSubspace_iff]
  intro t ht
  have ht_snd : ((fderiv ℝ e p) t).2 = 0 :=
    (mem_tangentSubspace_iff_snd_fderiv_eq_zero hslice he hesymm hpe hpM).mp ht
  set w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d)) := (((fderiv ℝ e p) t).1, 0)
  have hft : (fderiv ℝ e p) t = w := Prod.ext rfl ht_snd
  have ht_eq : (fderiv ℝ e.symm (e p)) w = t := by
    rw [← hft]
    exact DFunLike.congr_fun (fderiv_symm_comp_fderiv_c1 he hesymm hpe).1 t
  let tk : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (fderiv ℝ e.symm (e (q k))) w
  have htk_tend : Tendsto tk atTop (𝓝 t) := by
    have he_cont : ContinuousAt e p := he.continuousOn.continuousAt (e.open_source.mem_nhds hpe)
    have hds_cont : ContinuousAt (fderiv ℝ e.symm) (e p) :=
      (hesymm.continuousOn_fderiv_of_isOpen e.open_target le_rfl).continuousAt
        (e.open_target.mem_nhds (e.mapsTo hpe))
    have hcomp_cont : ContinuousAt (fun x ↦ (fderiv ℝ e.symm (e x)) w) p :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) w).continuous.continuousAt.comp
        hds_cont).comp he_cont
    simpa only [tk, Function.comp_def, ht_eq] using hcomp_cont.tendsto.comp hq
  have hinner_tend : Tendsto (fun k ↦ ⟪tk k, v k⟫) atTop (𝓝 ⟪t, v₀⟫) := htk_tend.inner hv
  have hinner_ev : ∀ᶠ k in atTop, ⟪tk k, v k⟫ = 0 := by
    filter_upwards [hq.eventually (e.open_source.mem_nhds hpe)] with k hqe
    have htk_tan : tk k ∈ tangentSubspace M (q k) := by
      rw [mem_tangentSubspace_iff_snd_fderiv_eq_zero hslice he hesymm hqe (hqM k)]
      have hright := DFunLike.congr_fun (fderiv_symm_comp_fderiv_c1 he hesymm hqe).2 w
      change ((fderiv ℝ e (q k)) ((fderiv ℝ e.symm (e (q k))) w)).2 = 0
      rw [show (fderiv ℝ e (q k)) ((fderiv ℝ e.symm (e (q k))) w) = w from hright]
    exact (mem_normalSubspace_iff.mp (hvN k)) (tk k) htk_tan
  exact tendsto_nhds_unique hinner_tend
    (tendsto_const_nhds.congr' (hinner_ev.mono fun _ h ↦ h.symm))

/-- Limits of unit secant vectors between two sequences converging to $p \in M$ on a $C^1$
embedded submanifold belong to the tangent space $T_p M$. -/
theorem mem_tangentSubspace_of_tendsto_secant {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 d M)
    {q₁ q₂ : ℕ → EuclideanSpace ℝ (Fin n)} {p t : EuclideanSpace ℝ (Fin n)}
    (hq₁M : ∀ k, q₁ k ∈ M) (hq₂M : ∀ k, q₂ k ∈ M) (hpM : p ∈ M)
    (hq₁ : Tendsto q₁ atTop (𝓝 p)) (hq₂ : Tendsto q₂ atTop (𝓝 p))
    (hne : ∀ k, q₁ k ≠ q₂ k)
    (ht : Tendsto (fun k ↦ (‖q₂ k - q₁ k‖)⁻¹ • (q₂ k - q₁ k)) atTop (𝓝 t)) :
    t ∈ tangentSubspace M p := by
  obtain ⟨e, hpe, hslice, he, hesymm⟩ := exists_c1_sliceChart hM hpM
  rw [mem_tangentSubspace_iff_snd_fderiv_eq_zero hslice he hesymm hpe hpM]
  set g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n - d)) := fun z ↦ (e z).2
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - d)) :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin (n - d)))).comp (fderiv ℝ e p)
  have he_strict : HasStrictFDerivAt e (fderiv ℝ e p) p :=
    (he.contDiffAt (e.open_source.mem_nhds hpe)).hasStrictFDerivAt
      ((he.differentiableOn one_ne_zero).differentiableAt (e.open_source.mem_nhds hpe)).hasFDerivAt
      one_ne_zero
  have hg_strict : HasStrictFDerivAt g L p :=
    (ContinuousLinearMap.snd ℝ _ _).hasStrictFDerivAt.comp p he_strict
  have hlo : (fun k ↦ g (q₂ k) - g (q₁ k) - L (q₂ k - q₁ k)) =o[atTop] (fun k ↦ q₂ k - q₁ k) :=
    hg_strict.isLittleO.comp_tendsto (hq₂.prodMk_nhds hq₁)
  have hslice_mem : ∀ z ∈ e.source, z ∈ M ↔ g z = 0 := fun z hz ↦ by
    have := (TauCeti.isSliceChart_iff.mp hslice) z hz
    simpa only [g, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and] using this
  have hnorm_zero : Tendsto (fun k ↦ ‖L ((‖q₂ k - q₁ k‖)⁻¹ • (q₂ k - q₁ k))‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlo_ev := (Asymptotics.isLittleO_iff.mp hlo) (half_pos hε)
    have hq₁_ev := hq₁.eventually (e.open_source.mem_nhds hpe)
    have hq₂_ev := hq₂.eventually (e.open_source.mem_nhds hpe)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlo_ev.and (hq₁_ev.and hq₂_ev))
    refine ⟨N, fun k hk ↦ ?_⟩
    obtain ⟨hbd, h1e, h2e⟩ := hN k hk
    have hg1 : g (q₁ k) = 0 := (hslice_mem _ h1e).mp (hq₁M k)
    have hg2 : g (q₂ k) = 0 := (hslice_mem _ h2e).mp (hq₂M k)
    have hpos : 0 < ‖q₂ k - q₁ k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne k).symm)
    rw [hg1, hg2, sub_zero, zero_sub, norm_neg] at hbd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), map_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    calc (‖q₂ k - q₁ k‖)⁻¹ * ‖L (q₂ k - q₁ k)‖
        ≤ (‖q₂ k - q₁ k‖)⁻¹ * (ε / 2 * ‖q₂ k - q₁ k‖) :=
          mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hpos.le)
      _ = ε / 2 := by field_simp [hpos.ne']
      _ < ε := half_lt_self hε
  have hnorm_Lt : Tendsto (fun k ↦ ‖L ((‖q₂ k - q₁ k‖)⁻¹ • (q₂ k - q₁ k))‖) atTop (𝓝 ‖L t‖) :=
    (L.continuous.tendsto t |>.comp ht).norm
  exact norm_eq_zero.mp (tendsto_nhds_unique hnorm_Lt hnorm_zero)

end SubmanifoldLimits

/-! ### Theorem 1.1: Compact $C^1$ submanifolds have positive $\mu$-reach -/

section PositiveMuReach

/-- Every compact $C^1$ embedded submanifold $M \subseteq \mathbb{E}^n$ without boundary has
strictly positive $\mu$-reach for every $\mu < 1$. -/
theorem theo_c1_implique_continuite_fonction_crit {n d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM_sub : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 d M)
    (hM_comp : IsCompact M) {μ : ℝ} (hμ : μ < 1) :
    0 < muReach μ M := by
  rcases M.eq_empty_or_nonempty with rfl | hM_ne
  · refine lt_of_lt_of_le one_pos (le_muReach_of_forall fun p _ hdist ↦ ?_)
    simp at hdist
  by_cases hμ0 : μ ≤ 0
  · exact lt_of_lt_of_le one_pos (le_muReach_of_forall fun p _ _ ↦ hμ0.trans (norm_nonneg _))
  push Not at hμ0
  by_cases hn0 : n = 0
  · subst hn0
    refine lt_of_lt_of_le one_pos (le_muReach_of_forall fun p hpM _ ↦ ?_)
    obtain ⟨q₀, hq₀⟩ := hM_ne
    exact absurd (Subsingleton.elim p q₀ ▸ hq₀) hpM
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hM_closed : IsClosed M := hM_comp.isClosed
  by_contra hnot_pos
  have hzero : muReach μ M = 0 := le_antisymm (le_of_not_gt hnot_pos) bot_le
  have hex : ∀ k : ℕ, ∃ p : EuclideanSpace ℝ (Fin n),
      p ∉ M ∧ Metric.infDist p M ≤ 1 / ((k : ℝ) + 1) ∧ ‖generalizedGrad M p‖ < μ := by
    intro k
    have hpos_r : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hnot_le : ¬ ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤ muReach μ M := by
      rw [hzero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
      linarith
    have hnot_all : ¬ ∀ p, p ∉ M → Metric.infEDist p M ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) →
        μ ≤ ‖generalizedGrad M p‖ := fun hall ↦ hnot_le (le_muReach_of_forall hall)
    push Not at hnot_all
    obtain ⟨p, hpM, hinfE, hgrad⟩ := hnot_all
    refine ⟨p, hpM, ?_, hgrad⟩
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hinfE
    rwa [ENNReal.toReal_ofReal hpos_r.le] at hto
  choose p hpM hp_dist hp_grad using hex
  have hpair : ∀ k : ℕ, ∃ q₁ ∈ Metric.metricProjSet M (p k), ∃ q₂ ∈ Metric.metricProjSet M (p k),
      dist q₁ q₂ = Metric.diam (Metric.metricProjSet M (p k)) :=
    fun k ↦ exists_diam_metricProjSet hM_ne hM_closed (p k)
  choose q₁ hq₁ q₂ hq₂ hdiam using hpair
  have hq₁_ne_q₂ : ∀ k : ℕ, q₁ k ≠ q₂ k := by
    intro k heq
    have hdiam0 : Metric.diam (Metric.metricProjSet M (p k)) = 0 := by
      rw [← hdiam k, heq, dist_self]
    have hunp : p k ∈ Metric.unpSet M := by
      rw [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff]
      refine ⟨q₁ k, hq₁ k, fun q hq ↦ ?_⟩
      have hle : dist q (q₁ k) ≤ Metric.diam (Metric.metricProjSet M (p k)) :=
        Metric.dist_le_diam_of_mem (isBounded_metricProjSet M (p k)) hq (hq₁ k)
      exact dist_eq_zero.mp (le_antisymm (hle.trans_eq hdiam0) dist_nonneg)
    have h1 : ‖generalizedGrad M (p k)‖ = 1 :=
      (norm_generalizedGrad_eq_one_iff hM_ne hM_closed (hpM k)).mpr hunp
    linarith [hp_grad k]
  have hd_pos : ∀ k : ℕ, 0 < Metric.infDist (p k) M :=
    fun k ↦ infDist_pos_of_notMem hM_ne hM_closed (hpM k)
  have hnorm1 : ∀ k : ℕ, ‖p k - q₁ k‖ = Metric.infDist (p k) M := fun k ↦ by
    rw [← dist_eq_norm]; exact (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp (hq₁ k)).2
  have hnorm2 : ∀ k : ℕ, ‖p k - q₂ k‖ = Metric.infDist (p k) M := fun k ↦ by
    rw [← dist_eq_norm]; exact (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp (hq₂ k)).2
  let n₁ : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (‖p k - q₁ k‖)⁻¹ • (p k - q₁ k)
  let n₂ : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (‖p k - q₂ k‖)⁻¹ • (p k - q₂ k)
  let t : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (‖q₂ k - q₁ k‖)⁻¹ • (q₂ k - q₁ k)
  set S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  have hK_comp : IsCompact (M ×ˢ (S ×ˢ (S ×ˢ S))) :=
    hM_comp.prod (hS_comp.prod (hS_comp.prod hS_comp))
  have hmem_prod : ∀ k : ℕ, (q₁ k, n₁ k, n₂ k, t k) ∈ M ×ˢ (S ×ˢ (S ×ˢ S)) := by
    intro k
    have h1pos : 0 < ‖p k - q₁ k‖ := by rw [hnorm1 k]; exact hd_pos k
    have h2pos : 0 < ‖p k - q₂ k‖ := by rw [hnorm2 k]; exact hd_pos k
    have htpos : 0 < ‖q₂ k - q₁ k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hq₁_ne_q₂ k).symm)
    refine ⟨(Metric.mem_metricProjSet_iff_dist_eq_infDist.mp (hq₁ k)).1, ?_, ?_, ?_⟩
    · simp only [S, Metric.mem_sphere, dist_zero_right, n₁, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ h1pos.ne'
    · simp only [S, Metric.mem_sphere, dist_zero_right, n₂, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ h2pos.ne'
    · simp only [S, Metric.mem_sphere, dist_zero_right, t, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ htpos.ne'
  obtain ⟨⟨p₀, u₁, u₂, t₀⟩, ⟨hp₀M, hu₁S, _, _⟩, φ, hφ_mono, hφ_tend⟩ :=
    hK_comp.tendsto_subseq hmem_prod
  have hq₁_tend : Tendsto (q₁ ∘ φ) atTop (𝓝 p₀) :=
    (continuous_fst.tendsto _).comp hφ_tend
  have hn₁_tend : Tendsto (n₁ ∘ φ) atTop (𝓝 u₁) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hφ_tend
  have hn₂_tend : Tendsto (n₂ ∘ φ) atTop (𝓝 u₂) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hφ_tend
  have ht_tend : Tendsto (t ∘ φ) atTop (𝓝 t₀) :=
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hφ_tend
  have hd_tend : Tendsto (fun k ↦ Metric.infDist (p (φ k)) M) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ Metric.infDist_nonneg) (fun k ↦ hp_dist (φ k)) ?_
    have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact hinv.comp hφ_mono.tendsto_atTop
  have hp_tend : Tendsto (p ∘ φ) atTop (𝓝 p₀) := by
    have hdiff : Tendsto (fun k ↦ p (φ k) - q₁ (φ k)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [hnorm1] using hd_tend)
    simpa [Function.comp_def] using hdiff.add hq₁_tend
  have hq₂_tend : Tendsto (q₂ ∘ φ) atTop (𝓝 p₀) := by
    have hdiff : Tendsto (fun k ↦ q₂ (φ k) - p (φ k)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by
        simpa only [norm_sub_rev, hnorm2] using hd_tend)
    simpa [Function.comp_def] using hdiff.add hp_tend
  have hu₁N : u₁ ∈ normalSubspace M p₀ :=
    mem_normalSubspace_of_tendsto hM_sub
      (fun k ↦ (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp (hq₁ (φ k))).1) hp₀M hq₁_tend
      (fun k ↦ Submodule.smul_mem _ _ (lem_normale_distance_min_variete hM_sub (hq₁ (φ k))))
      hn₁_tend
  have hu₂N : u₂ ∈ normalSubspace M p₀ :=
    mem_normalSubspace_of_tendsto hM_sub
      (fun k ↦ (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp (hq₂ (φ k))).1) hp₀M hq₂_tend
      (fun k ↦ Submodule.smul_mem _ _ (lem_normale_distance_min_variete hM_sub (hq₂ (φ k))))
      hn₂_tend
  have ht₀T : t₀ ∈ tangentSubspace M p₀ :=
    mem_tangentSubspace_of_tendsto_secant hM_sub
      (fun k ↦ (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp (hq₁ (φ k))).1)
      (fun k ↦ (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp (hq₂ (φ k))).1)
      hp₀M hq₁_tend hq₂_tend (fun k ↦ hq₁_ne_q₂ (φ k)) ht_tend
  have halg : ∀ k : ℕ, n₁ k - n₂ k = ‖n₁ k - n₂ k‖ • t k := by
    intro k
    have hsub : n₁ k - n₂ k = (Metric.infDist (p k) M)⁻¹ • (q₂ k - q₁ k) := by
      simp only [n₁, n₂, hnorm1 k, hnorm2 k]
      rw [← smul_sub]
      congr 1; abel
    have hq_ne : ‖q₂ k - q₁ k‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hq₁_ne_q₂ k).symm)
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hd_pos k).le)]
    simp only [t]
    rw [smul_smul]
    congr 1
    field_simp [hq_ne]
  have hlim_eq : u₁ - u₂ = ‖u₁ - u₂‖ • t₀ := by
    have h1 : Tendsto (fun k ↦ n₁ (φ k) - n₂ (φ k)) atTop (𝓝 (u₁ - u₂)) :=
      hn₁_tend.sub hn₂_tend
    have h2 : Tendsto (fun k ↦ ‖n₁ (φ k) - n₂ (φ k)‖ • t (φ k)) atTop (𝓝 (‖u₁ - u₂‖ • t₀)) :=
      h1.norm.smul ht_tend
    exact tendsto_nhds_unique h1 (h2.congr fun k ↦ (halg (φ k)).symm)
  have hu_orth : ⟪u₁ - u₂, u₁ - u₂⟫ = 0 := by
    have htan : u₁ - u₂ ∈ tangentSubspace M p₀ := hlim_eq ▸ Submodule.smul_mem _ _ ht₀T
    have hnorm : u₁ - u₂ ∈ normalSubspace M p₀ := Submodule.sub_mem _ hu₁N hu₂N
    exact (mem_normalSubspace_iff.mp hnorm) (u₁ - u₂) htan
  have hu_eq : u₁ = u₂ := sub_eq_zero.mp (inner_self_eq_zero.mp hu_orth)
  have hinner_lim : ⟪u₁, u₂⟫ = 1 := by
    rw [← hu_eq, real_inner_self_eq_norm_sq]
    have hu1 : ‖u₁‖ = 1 := by simpa [S, Metric.mem_sphere] using hu₁S
    rw [hu1, one_pow]
  have hjung_le : ∀ k : ℕ, ⟪n₁ k, n₂ k⟫ ≤ μ ^ 2 := by
    intro k
    have hj := lem_consequence_jung_of_notMem hn hM_ne hM_closed (hpM k) (hq₁ k) (hq₂ k) (hdiam k)
    have hgrad_sq : ‖generalizedGrad M (p k)‖ ^ 2 ≤ μ ^ 2 := by
      have hlt := hp_grad k
      nlinarith [norm_nonneg (generalizedGrad M (p k))]
    have hden_pos : (0 : ℝ) < 1 + (n : ℝ)⁻¹ := by positivity
    have hden_ge : (1 : ℝ) ≤ 1 + (n : ℝ)⁻¹ := by
      linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n)]
    have h1 : 1 - (1 - ⟪n₁ k, n₂ k⟫) / (1 + (n : ℝ)⁻¹) ≤ μ ^ 2 := hj.trans hgrad_sq
    have h2 : (1 - μ ^ 2) * (1 + (n : ℝ)⁻¹) ≤ 1 - ⟪n₁ k, n₂ k⟫ :=
      (le_div_iff₀ hden_pos).mp (by linarith)
    have hmu_sq : 0 ≤ 1 - μ ^ 2 := by nlinarith
    nlinarith
  have hinner_le : ⟪u₁, u₂⟫ ≤ μ ^ 2 :=
    le_of_tendsto (hn₁_tend.inner hn₂_tend) (Eventually.of_forall fun k ↦ hjung_le (φ k))
  rw [hinner_lim] at hinner_le
  nlinarith

/-! ### Nonemptiness of offset boundaries and continuity of the critical function at $0$ -/

/-- For a nonempty compact subset $K \subseteq \mathbb{E}^n$ ($n \ge 1$) and any $d > 0$,
the level set $\partial K^d = \{x \mid d_K(x) = d\}$ is nonempty. -/
theorem nonempty_offsetBoundary {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    {d : ℝ} (hd : 0 < d) :
    (offsetBoundary K d).Nonempty := by
  obtain ⟨q₀, hq₀⟩ := hK_ne
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall q₀).mp hK_comp.isBounded
  set R' : ℝ := max R 0
  have hR'_sub : K ⊆ Metric.closedBall q₀ R' :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  set f : ℝ → ℝ := fun t ↦ Metric.infDist (q₀ + t • e₀) K
  have hf_cont : Continuous f :=
    (Metric.continuous_infDist_pt K).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hf0 : f 0 = 0 := by
    simp only [f, zero_smul, add_zero]
    exact Metric.infDist_zero_of_mem hq₀
  set T : ℝ := R' + d
  have hT_nonneg : 0 ≤ T := by positivity
  have hfT : d ≤ f T := by
    refine (Metric.le_infDist ⟨q₀, hq₀⟩).mpr fun y hy ↦ ?_
    have hyR : dist y q₀ ≤ R' := Metric.mem_closedBall.mp (hR'_sub hy)
    have hdistT : dist (q₀ + T • e₀) q₀ = T := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he₀_norm, mul_one,
        Real.norm_of_nonneg hT_nonneg]
    linarith [dist_triangle (q₀ + T • e₀) y q₀, dist_comm y q₀]
  have hd_mem : d ∈ Set.Icc (f 0) (f T) := ⟨by linarith, hfT⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hT_nonneg hf_cont.continuousOn hd_mem
  exact ⟨q₀ + t • e₀, mem_offsetBoundary_iff.mpr ht⟩

/-- For a nonempty compact $C^1$ embedded submanifold $M \subseteq \mathbb{E}^n$ ($n \ge 1$),
the critical function satisfies $\lim_{d \to 0^+} \chi_M(d) = 1$. -/
theorem tendsto_criticalFunction_zero {n d : ℕ} (hn : 1 ≤ n)
    {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM_sub : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 d M)
    (hM_comp : IsCompact M) (hM_ne : M.Nonempty) :
    Tendsto (criticalFunction M) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  have hM_closed : IsClosed M := hM_comp.isClosed
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set μ : ℝ := 1 - ε / 2 with hμ_def
  have hμ_lt : μ < 1 := by linarith
  have hreach_pos : 0 < muReach μ M :=
    theo_c1_implique_continuite_fonction_crit hM_sub hM_comp hμ_lt
  obtain ⟨r, hr_pos, hr_lt⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < muReach μ M := by
    rcases eq_or_ne (muReach μ M) ⊤ with htop | hne
    · exact ⟨1, one_pos, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
    · refine ⟨(muReach μ M).toReal / 2, half_pos (ENNReal.toReal_pos hreach_pos.ne' hne), ?_⟩
      calc ENNReal.ofReal ((muReach μ M).toReal / 2)
          < ENNReal.ofReal (muReach μ M).toReal :=
            ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hreach_pos.ne' hne) |>.mpr
              (half_lt_self (ENNReal.toReal_pos hreach_pos.ne' hne))
        _ = muReach μ M := ENNReal.ofReal_toReal hne
  refine ⟨r, hr_pos, fun t ht htdist ↦ ?_⟩
  have ht_pos : 0 < t := ht
  have ht_lt : t < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at htdist
    exact htdist
  rw [criticalFunction_of_ne_zero M ht_pos.ne']
  set S : Set ℝ := (fun p ↦ ‖generalizedGrad M p‖) '' offsetBoundary M t
  have hS_ne : S.Nonempty := (nonempty_offsetBoundary hn hM_ne hM_comp ht_pos).image _
  have hS_lb : ∀ y ∈ S, μ ≤ y := by
    rintro y ⟨p, hp, rfl⟩
    have hp_dist : Metric.infDist p M = t := mem_offsetBoundary_iff.mp hp
    have hpM : p ∉ M := fun hmem ↦ by
      rw [Metric.infDist_zero_of_mem hmem] at hp_dist; linarith
    exact mu_le_norm_generalizedGrad_of_lt_muReach hr_lt hpM (by linarith) hM_ne
  have hS_ub : ∀ y ∈ S, y ≤ 1 := by
    rintro y ⟨p, _, rfl⟩
    exact norm_generalizedGrad_le_one hM_ne hM_closed p
  have hge : μ ≤ sInf S := le_csInf hS_ne hS_lb
  obtain ⟨y₀, hy₀⟩ := hS_ne
  have hle : sInf S ≤ 1 := (csInf_le ⟨μ, hS_lb⟩ hy₀).trans (hS_ub y₀ hy₀)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The critical function $\chi_M$ of a nonempty compact $C^1$ embedded submanifold is continuous
from the right at $0$. -/
theorem continuousWithinAt_criticalFunction_zero {n d : ℕ} (hn : 1 ≤ n)
    {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM_sub : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 d M)
    (hM_comp : IsCompact M) (hM_ne : M.Nonempty) :
    ContinuousWithinAt (criticalFunction M) (Set.Ici (0 : ℝ)) 0 := by
  rw [ContinuousWithinAt, criticalFunction_zero]
  have hsplit : Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 := by
    ext x; simp [le_iff_eq_or_lt, eq_comm]
  rw [hsplit, nhdsWithin_union, tendsto_sup]
  refine ⟨?_, tendsto_criticalFunction_zero hn hM_sub hM_comp hM_ne⟩
  rw [nhdsWithin_singleton, tendsto_pure_left]
  intro s hs
  simpa only [Set.mem_preimage, criticalFunction_zero] using mem_of_mem_nhds hs

end PositiveMuReach

/-! ### Remark after Lemma 3.1: boundary points need not satisfy normality -/

section BoundaryRemark

/-- For the $1$-dimensional compact submanifold with boundary
$M = [0, 1] \times \{0\} \subseteq \mathbb{E}^2$, the unique nearest point $q = (1, 0)$ to
$p = (2, 0)$ admits no boundaryless $C^1$ slice chart, and $p - q$ is not orthogonal to the
tangent direction $(1, 0)$. -/
theorem remark_boundary_necessary_for_normal :
    let M : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 = 0}
    let p : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 0]
    let q : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    let t : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    q ∈ Metric.metricProjSet M p ∧
      ⟪p - q, t⟫ ≠ 0 ∧
      ¬ ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
        q ∈ e.source ∧ ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target ∧
          ∀ z ∈ e.source, z ∈ M ↔ (e z).2 = 0 := by
  intro M p q t
  have hqM : q ∈ M := ⟨⟨by simp [q], by simp [q]⟩, by simp [q]⟩
  have hqp : q ∈ Metric.metricProjSet M p := by
    rw [Metric.mem_metricProjSet_iff_norm]
    refine ⟨hqM, fun x hx ↦ ?_⟩
    have hnorm_pq : ‖p - q‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [p, q, Fin.sum_univ_two]
      norm_num
    rw [hnorm_pq]
    have h0 : 1 ≤ |p 0 - x 0| := by
      have hx0 : x 0 ≤ 1 := hx.1.2
      simp only [p, Matrix.cons_val_zero]
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hle : |p 0 - x 0| ≤ ‖p - x‖ := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (p - x) 0
    exact h0.trans hle
  have hinner : ⟪p - q, t⟫ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [p, q, t]
    norm_num
  have hbd : ¬ ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
      q ∈ e.source ∧ ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target ∧
        ∀ z ∈ e.source, z ∈ M ↔ (e z).2 = 0 := by
    rintro ⟨e, hqe, he, hesymm, hslice⟩
    have hnorm := lem_normale_distance_min_variete_of_sliceChart hqp hqe he hesymm hslice
    have htan : -t ∈ tangentSubspace M q := by
      have hslice' : TauCeti.IsSliceChart e
          (Set.univ ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin (2 - 1))))) M := by
        rw [TauCeti.isSliceChart_iff]
        intro z hz
        simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
        exact hslice z hz
      rw [mem_tangentSubspace_iff_snd_fderiv_eq_zero hslice' he hesymm hqe hqM]
      let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ q + s • (-t)
      have hγ_deriv : HasDerivAt γ (-t) 0 := by
        simpa only [γ, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (-t)).const_add q
      have hγ0 : γ 0 = q := by simp [γ]
      have he_diff := ((he.differentiableOn one_ne_zero).differentiableAt
        (e.open_source.mem_nhds hqe)).hasFDerivAt
      have hcomp := (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp q he_diff
      have hg_deriv : HasDerivAt (fun s ↦ (e (γ s)).2) (((fderiv ℝ e q) (-t)).2) 0 := by
        have h1 := (hγ0.symm ▸ hcomp).comp_hasDerivAt 0 hγ_deriv
        rwa [hγ0] at h1
      have hconst : (fun s ↦ (e (γ s)).2) =ᶠ[𝓝[≥] (0 : ℝ)] fun _ ↦ 0 := by
        have hcont : ContinuousAt γ 0 := hγ_deriv.continuousAt
        have hsrc : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ e.source :=
          hcont.eventually (by simpa [hγ0] using e.open_source.mem_nhds hqe)
        have hIcc : Set.Icc (0 : ℝ) 1 ∈ 𝓝[≥] (0 : ℝ) := Icc_mem_nhdsGE zero_lt_one
        filter_upwards [nhdsWithin_le_nhds hsrc, hIcc] with s hs_src hs_Icc
        refine (hslice (γ s) hs_src).mp ⟨⟨?_, ?_⟩, ?_⟩
        · simp [γ, q, t]; linarith [hs_Icc.2]
        · simp [γ, q, t]; linarith [hs_Icc.1]
        · simp [γ, q, t]
      have h0 : HasDerivWithinAt (fun s ↦ (e (γ s)).2) 0 (Set.Ici 0) 0 :=
        (hasDerivWithinAt_const 0 (Set.Ici (0 : ℝ)) 0).congr_of_eventuallyEq hconst
          (by simp [hγ0, (hslice q hqe).mp hqM])
      exact (hg_deriv.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
        (h0.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)))
    have h0 := (mem_normalSubspace_iff.mp hnorm) (-t) htan
    rw [real_inner_comm, inner_neg_right, hinner] at h0
    norm_num at h0
  exact ⟨hqp, by rw [hinner]; norm_num, hbd⟩

end BoundaryRemark

end Papers.arxiv_2602_12999
