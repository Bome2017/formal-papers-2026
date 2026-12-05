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

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Intersection of a $C^1$ Submanifold with Small Closed Balls

This module formalizes Lemma 4.8 (`lem_intersection_variete_boule`) of Borrelli–Follet–Thibert
(*Submanifolds of class $C^{1,\alpha}$ and sets with positive $\mu$-reach*, arXiv:2602.12999v1)
under standard Lean axioms: for any $m$-dimensional $C^1$ embedded submanifold
$M \subseteq \mathbb{E}^n$ and any $p \in M$, there exists $R > 0$ such that for every
$0 < r \le R$, the intersection $M \cap \overline{B(p, r)}$ is a compact $C^1$ submanifold
with boundary of dimension $m$.
-/

public section

namespace Papers.arxiv_2602_12999

open Set Metric Topology Filter
open scoped RealInnerProductSpace Manifold

section BallIntersectionHelpers

/-- Extract a $C^1$ Euclidean slice chart around `p ∈ M` together with `m ≤ n`. -/
private lemma exists_c1_sliceChart' {n m : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 m M)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ M) :
    m ≤ n ∧
      ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n - m))),
        p ∈ e.source ∧
        (∀ z ∈ e.source, z ∈ M ↔ (e z).2 = 0) ∧
        ContDiffOn ℝ 1 e e.source ∧
        ContDiffOn ℝ 1 e.symm e.target := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hfd : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  have hfc : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - m))) = n - m :=
    finrank_euclideanSpace_fin
  have hmn : m ≤ n := hfin ▸ ((Manifold.isEmbeddedSubmanifold_def _ _ _ _).mp hM).1
  have hiff := (Manifold.isEmbeddedSubmanifold_iff_of_finrank
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (F := EuclideanSpace ℝ (Fin m))
    (G := EuclideanSpace ℝ (Fin (n - m))) hfd (by rw [hfd, hfc, hfin]; omega)).mp hM
  obtain ⟨e, hpe, hslice, he, hesymm⟩ := hiff p hp
  refine ⟨hmn, e, hpe, fun z hz ↦ ?_,
    (contMDiffOn_iff_contDiffOn).1 he, (contMDiffOn_iff_contDiffOn).1 hesymm⟩
  have hz' := (TauCeti.isSliceChart_iff.mp hslice) z hz
  simpa only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and] using hz'

/-- Right inverse derivative identity for a $C^1$ local diffeomorphism. -/
private lemma fderiv_comp_fderiv_symm_c1 {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : OpenPartialHomeomorph E F}
    (he : ContDiffOn ℝ 1 e e.source) (hesymm : ContDiffOn ℝ 1 e.symm e.target)
    {x : E} (hx : x ∈ e.source) :
    (fderiv ℝ e x).comp (fderiv ℝ e.symm (e x)) = ContinuousLinearMap.id ℝ F := by
  have hfe := ((he.differentiableOn one_ne_zero).differentiableAt
    (e.open_source.mem_nhds hx)).hasFDerivAt
  have hfs := ((hesymm.differentiableOn one_ne_zero).differentiableAt
    (e.open_target.mem_nhds (e.mapsTo hx))).hasFDerivAt
  have hfe' : HasFDerivAt e (fderiv ℝ e (e.symm (e x))) (e.symm (e x)) := by
    simpa [e.left_inv hx] using hfe
  have hcomp :
      HasFDerivAt (e ∘ e.symm) ((fderiv ℝ e x).comp (fderiv ℝ e.symm (e x))) (e x) := by
    simpa [e.left_inv hx] using hfe'.comp (e x) hfs
  have hright : (e ∘ e.symm) =ᶠ[𝓝 (e x)] id :=
    Filter.eventuallyEq_of_mem (e.open_target.mem_nhds (e.mapsTo hx)) fun z hz ↦ e.right_inv hz
  exact (hcomp.congr_of_eventuallyEq hright.symm).unique (hasFDerivAt_id (e x))

/-- Whenever `Metric.closedBall p r ⊆ e.source`, `M ∩ Metric.closedBall p r` is compact. -/
private lemma isCompact_inter_closedBall {n m : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))}
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n - m)))}
    (hslice : ∀ z ∈ e.source, z ∈ M ↔ (e z).2 = 0)
    (he : ContDiffOn ℝ 1 e e.source)
    {p : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : Metric.closedBall p r ⊆ e.source) :
    IsCompact (M ∩ Metric.closedBall p r) := by
  have hclosed : IsClosed (M ∩ Metric.closedBall p r) := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    have hxB : x ∈ Metric.closedBall p r :=
      isClosed_closedBall.closure_subset (closure_mono inter_subset_right hx)
    have hxs : x ∈ e.source := hr hxB
    have hsnd : (e x).2 = 0 := by
      by_contra hne
      have hcont : ContinuousAt (fun z ↦ (e z).2) x :=
        continuous_snd.continuousAt.comp (he.continuousOn.continuousAt (e.open_source.mem_nhds hxs))
      have hnhds : e.source ∩ (fun z ↦ (e z).2) ⁻¹' ({0}ᶜ) ∈ 𝓝 x :=
        inter_mem (e.open_source.mem_nhds hxs) (hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hne))
      obtain ⟨z, hz_nhds, hzM, _⟩ := mem_closure_iff_nhds.mp hx _ hnhds
      exact hz_nhds.2 ((hslice z hz_nhds.1).mp hzM)
    exact ⟨(hslice x hxs).mpr hsnd, hxB⟩
  exact (isCompact_closedBall p r).of_isClosed_subset hclosed inter_subset_right

/-- Interior chart around `q ∈ M ∩ Metric.ball p r` when `Metric.closedBall p r ⊆ e.source`. -/
private lemma exists_interior_chart_at {n m : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))}
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n - m)))}
    (hslice : ∀ z ∈ e.source, z ∈ M ↔ (e z).2 = 0)
    (he : ContDiffOn ℝ 1 e e.source) (hesymm : ContDiffOn ℝ 1 e.symm e.target)
    {p q : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hqe : q ∈ e.source) (hq_ball : q ∈ Metric.ball p r) :
    ∃ e' : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n - m))),
      q ∈ e'.source ∧
      ContDiffOn ℝ 1 e' e'.source ∧
      ContDiffOn ℝ 1 e'.symm e'.target ∧
      ((∀ z ∈ e'.source, z ∈ M ∩ Metric.closedBall p r ↔ (e' z).2 = 0) ∨
        ∃ i : Fin m, (e' q).1 i = 0 ∧
          ∀ z ∈ e'.source, z ∈ M ∩ Metric.closedBall p r ↔ (e' z).2 = 0 ∧ 0 ≤ (e' z).1 i) := by
  let e' := e.restrOpen (Metric.ball p r) isOpen_ball
  refine ⟨e', ⟨hqe, hq_ball⟩, he.mono inter_subset_left, hesymm.mono inter_subset_left,
    Or.inl fun z hz ↦ ?_⟩
  have hze : z ∈ e.source := (OpenPartialHomeomorph.restrOpen_source e (Metric.ball p r)
    isOpen_ball ▸ hz).1
  have hzB : z ∈ Metric.closedBall p r := Metric.ball_subset_closedBall
    (OpenPartialHomeomorph.restrOpen_source e (Metric.ball p r) isOpen_ball ▸ hz).2
  change z ∈ M ∧ z ∈ Metric.closedBall p r ↔ (e z).2 = 0
  simp only [hzB, and_true]
  exact hslice z hze

/-- Zero-dimensional case of the small-ball transversal intersection result. -/
private lemma lem_intersection_variete_boule_zero {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 0 M)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ M) :
    ∃ R > 0, ∀ r : ℝ, 0 < r → r ≤ R →
      IsC1SubmanifoldWithBoundary 0 (M ∩ Metric.closedBall p r) ∧
      IsCompact (M ∩ Metric.closedBall p r) := by
  obtain ⟨_, e, hpe, hslice, he, hesymm⟩ := exists_c1_sliceChart' hM hp
  obtain ⟨R, hR, hR_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (e.open_source.mem_nhds hpe)
  refine ⟨R, hR, fun r hr hrR ↦ ?_⟩
  have hr_sub : Metric.closedBall p r ⊆ e.source :=
    (Metric.closedBall_subset_closedBall hrR).trans hR_sub
  rw [isC1SubmanifoldWithBoundary_def]
  refine ⟨⟨Nat.zero_le n, fun q hq ↦ ?_⟩, isCompact_inter_closedBall hslice he hr_sub⟩
  have hqe : q ∈ e.source := hr_sub hq.2
  have heq : e q = e p := by
    ext i
    · exact i.elim0
    · rw [(hslice q hqe).mp hq.1, (hslice p hpe).mp hp]
  have hqp : q = p := by
    rw [← e.left_inv hqe, ← e.left_inv hpe, heq]
  exact exists_interior_chart_at hslice he hesymm hqe (hqp ▸ Metric.mem_ball_self hr)

/-- In slice chart coordinates `ψ u = e.symm (u₀ + u, 0)`, the squared distance function
`g u = ‖ψ u - p‖ ^ 2` is $C^1$ on a small ball `B(0, δ)` and satisfies `0 < (fderiv ℝ g u) u`
for all `0 ≠ u ∈ B(0, δ)`. -/
private lemma exists_slice_rad_deriv_pos {n m : ℕ}
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n - m)))}
    {p : EuclideanSpace ℝ (Fin n)} (hpe : p ∈ e.source) (hp_snd : (e p).2 = 0)
    (he : ContDiffOn ℝ 1 e e.source) (hesymm : ContDiffOn ℝ 1 e.symm e.target) :
    let u₀ : EuclideanSpace ℝ (Fin m) := (e p).1
    let ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) := fun u ↦ e.symm (u₀ + u, 0)
    let g : EuclideanSpace ℝ (Fin m) → ℝ := fun u ↦ ‖ψ u - p‖ ^ 2
    ∃ δ > 0, ContDiffOn ℝ 1 ψ (Metric.ball 0 δ) ∧
      ContDiffOn ℝ 1 g (Metric.ball 0 δ) ∧
      ∀ u ∈ Metric.ball 0 δ, u ≠ 0 → 0 < (fderiv ℝ g u) u := by
  intro u₀ ψ g
  let ι : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n - m)) :=
    fun u ↦ (u₀ + u, 0)
  have hι_cd : ContDiff ℝ 1 ι := (contDiff_const.add contDiff_id).prodMk contDiff_const
  have hι_0 : ι 0 = e p := Prod.ext (add_zero u₀) hp_snd.symm
  have hpre : ι ⁻¹' e.target ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin m)) :=
    hι_cd.continuous.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds (hι_0 ▸ e.mapsTo hpe))
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hpre
  have hψ_cd₁ : ContDiffOn ℝ 1 ψ (Metric.ball 0 δ₁) := hesymm.comp hι_cd.contDiffOn hδ₁_sub
  let J := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin (n - m)))
  have hι_deriv : HasFDerivAt ι J 0 := by
    have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin m) ↦ u₀ + u)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) 0 :=
      (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin m))).const_add u₀
    exact h1.prodMk (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin (n - m))) 0)
  have hsymm_deriv : HasFDerivAt e.symm (fderiv ℝ e.symm (ι 0)) (ι 0) := by
    rw [hι_0]
    exact ((hesymm.differentiableOn one_ne_zero).differentiableAt
      (e.open_target.mem_nhds (e.mapsTo hpe))).hasFDerivAt
  have hψ_deriv0 : HasFDerivAt ψ ((fderiv ℝ e.symm (e p)).comp J) 0 := by
    have hcomp := hsymm_deriv.comp 0 hι_deriv
    rwa [hι_0] at hcomp
  let T := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m))
    (EuclideanSpace ℝ (Fin (n - m)))).comp (fderiv ℝ e p)
  have hleft_inv : ∀ v : EuclideanSpace ℝ (Fin m), T ((fderiv ℝ ψ 0) v) = v := fun v ↦ by
    rw [hψ_deriv0.fderiv]
    have hright := DFunLike.congr_fun (fderiv_comp_fderiv_symm_c1 he hesymm hpe) (v, 0)
    exact congrArg Prod.fst hright
  let c : ℝ := 1 / (‖T‖ + 1)
  have hc_pos : 0 < c := by positivity
  have hlower : ∀ v : EuclideanSpace ℝ (Fin m), c * ‖v‖ ≤ ‖(fderiv ℝ ψ 0) v‖ := fun v ↦ by
    have h1 : ‖v‖ ≤ (‖T‖ + 1) * ‖(fderiv ℝ ψ 0) v‖ := by
      calc ‖v‖ = ‖T ((fderiv ℝ ψ 0) v)‖ := by rw [hleft_inv v]
        _ ≤ ‖T‖ * ‖(fderiv ℝ ψ 0) v‖ := T.le_opNorm _
        _ ≤ (‖T‖ + 1) * ‖(fderiv ℝ ψ 0) v‖ :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    change (1 / (‖T‖ + 1)) * ‖v‖ ≤ _
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact h1
  have hdf_cont : ContinuousAt (fderiv ℝ ψ) 0 :=
    (hψ_cd₁.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).continuousAt
      (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁))
  obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (hdf_cont.preimage_mem_nhds (Metric.ball_mem_nhds (fderiv ℝ ψ 0) (by positivity : 0 < c / 4)))
  let δ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
  have hψ_cd : ContDiffOn ℝ 1 ψ (Metric.ball 0 δ) :=
    hψ_cd₁.mono (Metric.ball_subset_ball (min_le_left _ _))
  have hg_cd : ContDiffOn ℝ 1 g (Metric.ball 0 δ) :=
    (contDiff_norm_sq ℝ).contDiffOn.comp (hψ_cd.sub contDiffOn_const) (mapsTo_univ _ _)
  refine ⟨δ, hδ_pos, hψ_cd, hg_cd, fun u hu hu_ne ↦ ?_⟩
  have hψu : HasFDerivAt ψ (fderiv ℝ ψ u) u :=
    ((hψ_cd.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds hu)).hasFDerivAt
  have hgu : HasFDerivAt g (2 • (innerSL ℝ) (ψ u - p) ∘SL fderiv ℝ ψ u) u :=
    (hψu.sub_const p).norm_sq
  have hdg_eq : (fderiv ℝ g u) u = 2 * ⟪ψ u - p, (fderiv ℝ ψ u) u⟫ := by
    rw [hgu.fderiv, smul_apply, ContinuousLinearMap.comp_apply]
    simp [inner_sub_left, two_mul]
  have hψ0 : ψ 0 = p := by
    simp only [ψ, add_zero, ← hp_snd]
    exact e.left_inv hpe
  have hmvt : ‖(ψ u - p) - (fderiv ℝ ψ 0) u‖ ≤ (c / 4) * ‖u‖ := by
    let φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ ψ x - (fderiv ℝ ψ 0) x
    have hφ_diff : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) δ,
        DifferentiableAt ℝ φ x := fun x hx ↦
      ((hψ_cd.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds hx)).sub (fderiv ℝ ψ 0).differentiableAt
    have hφ_bound : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) δ,
        ‖fderiv ℝ φ x‖ ≤ c / 4 := fun x hx ↦ by
      have hxψ : HasFDerivAt ψ (fderiv ℝ ψ x) x :=
        ((hψ_cd.differentiableOn one_ne_zero).differentiableAt
          (isOpen_ball.mem_nhds hx)).hasFDerivAt
      have hxφ : HasFDerivAt φ (fderiv ℝ ψ x - fderiv ℝ ψ 0) x :=
        hxψ.sub (fderiv ℝ ψ 0).hasFDerivAt
      rw [hxφ.fderiv, ← dist_eq_norm]
      exact (Metric.mem_ball.mp (hδ₂_sub (Metric.ball_subset_ball (min_le_right _ _) hx))).le
    have hle :=
      (convex_ball (0 : EuclideanSpace ℝ (Fin m)) δ).norm_image_sub_le_of_norm_fderiv_le
        hφ_diff hφ_bound (Metric.mem_ball_self hδ_pos) hu
    have hsub : φ u - φ 0 = (ψ u - p) - (fderiv ℝ ψ 0) u := by
      simp only [φ, hψ0, map_zero, sub_zero]
      exact sub_right_comm _ _ _
    rw [← hsub]
    simpa only [sub_zero] using hle
  have hs_bound : ‖(fderiv ℝ ψ u) u - (fderiv ℝ ψ 0) u‖ ≤ (c / 4) * ‖u‖ := by
    have hop : ‖fderiv ℝ ψ u - fderiv ℝ ψ 0‖ ≤ c / 4 := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.mp (hδ₂_sub (Metric.ball_subset_ball (min_le_right _ _) hu))).le
    calc ‖(fderiv ℝ ψ u) u - (fderiv ℝ ψ 0) u‖
        = ‖(fderiv ℝ ψ u - fderiv ℝ ψ 0) u‖ := by rw [sub_apply]
      _ ≤ ‖fderiv ℝ ψ u - fderiv ℝ ψ 0‖ * ‖u‖ := (fderiv ℝ ψ u - fderiv ℝ ψ 0).le_opNorm u
      _ ≤ (c / 4) * ‖u‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg u)
  set A : EuclideanSpace ℝ (Fin n) := (fderiv ℝ ψ 0) u
  set r₀ : EuclideanSpace ℝ (Fin n) := (ψ u - p) - A
  set s₀ : EuclideanSpace ℝ (Fin n) := (fderiv ℝ ψ u) u - A
  have hdecomp : ⟪ψ u - p, (fderiv ℝ ψ u) u⟫ =
      ‖A‖ ^ 2 + ⟪A, s₀⟫ + ⟪r₀, A⟫ + ⟪r₀, s₀⟫ := by
    have h1 : ψ u - p = A + r₀ := (add_sub_cancel A (ψ u - p)).symm
    have h2 : (fderiv ℝ ψ u) u = A + s₀ := (add_sub_cancel A ((fderiv ℝ ψ u) u)).symm
    rw [h1, h2, inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]
    ring
  have hAs : -⟪A, s₀⟫ ≤ (c / 4) * ‖A‖ * ‖u‖ :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm A s₀).trans (by nlinarith [norm_nonneg A]))
  have hrA : -⟪r₀, A⟫ ≤ (c / 4) * ‖A‖ * ‖u‖ :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm r₀ A).trans (by nlinarith [norm_nonneg A]))
  have hrs : -⟪r₀, s₀⟫ ≤ (c ^ 2 / 16) * ‖u‖ ^ 2 :=
    (neg_le_abs _).trans
      ((abs_real_inner_le_norm r₀ s₀).trans (by nlinarith [norm_nonneg r₀, norm_nonneg s₀]))
  have hA_low : c * ‖u‖ ≤ ‖A‖ := hlower u
  have hmain : (c ^ 2 / 2) * ‖u‖ ^ 2 ≤ ‖A‖ ^ 2 - (c / 2) * ‖A‖ * ‖u‖ := by
    rw [show ‖A‖ ^ 2 - (c / 2) * ‖A‖ * ‖u‖ = ‖A‖ * (‖A‖ - (c / 2) * ‖u‖) by ring]
    have hdiff : (c / 2) * ‖u‖ ≤ ‖A‖ - (c / 2) * ‖u‖ := by linarith
    calc (c ^ 2 / 2) * ‖u‖ ^ 2 = (c * ‖u‖) * ((c / 2) * ‖u‖) := by ring
      _ ≤ ‖A‖ * (‖A‖ - (c / 2) * ‖u‖) := mul_le_mul hA_low hdiff (by positivity) (norm_nonneg A)
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hquad_pos : 0 < (7 / 16 : ℝ) * c ^ 2 * ‖u‖ ^ 2 := by positivity
  rw [hdg_eq, hdecomp]
  linarith

/-- If a linear functional `L` on `EuclideanSpace ℝ (Fin m)` does not vanish at `u`, then it does
not vanish on some standard basis vector `EuclideanSpace.single j₀ 1`. -/
private lemma exists_single_ne_zero {m : ℕ} (L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    {u : EuclideanSpace ℝ (Fin m)} (hLu : L u ≠ 0) :
    ∃ j₀ : Fin m, L (EuclideanSpace.single j₀ 1) ≠ 0 := by
  by_contra hnone
  push Not at hnone
  have hu_sum : u = ∑ j : Fin m, u j • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp [EuclideanSpace.single, Pi.single_apply]
  exact hLu (by rw [hu_sum, map_sum]; simp [hnone])

/-- Boundary chart around a point `q ∈ M` with `dist q p = r` when `0 < m`. -/
private lemma exists_boundary_chart_at {n m : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))}
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n - m)))}
    {p : EuclideanSpace ℝ (Fin n)} (hpM : p ∈ M) (hpe : p ∈ e.source)
    (hslice : ∀ z ∈ e.source, z ∈ M ↔ (e z).2 = 0)
    (he : ContDiffOn ℝ 1 e e.source) (hesymm : ContDiffOn ℝ 1 e.symm e.target)
    {δ : ℝ}
    (hg_cd : ContDiffOn ℝ 1 (fun u ↦ ‖e.symm ((e p).1 + u, 0) - p‖ ^ 2) (Metric.ball 0 δ))
    (hg_pos : ∀ u ∈ Metric.ball 0 δ, u ≠ 0 →
      0 < (fderiv ℝ (fun u ↦ ‖e.symm ((e p).1 + u, 0) - p‖ ^ 2) u) u)
    {r : ℝ} (hr : 0 < r) {q : EuclideanSpace ℝ (Fin n)}
    (hqM : q ∈ M) (hqe : q ∈ e.source) (hqr : dist q p = r)
    (hq_ball : (e q).1 - (e p).1 ∈ Metric.ball 0 δ) :
    ∃ e' : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n - m))),
      q ∈ e'.source ∧
      ContDiffOn ℝ 1 e' e'.source ∧
      ContDiffOn ℝ 1 e'.symm e'.target ∧
      ∃ i : Fin m, (e' q).1 i = 0 ∧
        ∀ z ∈ e'.source, z ∈ M ∩ Metric.closedBall p r ↔ (e' z).2 = 0 ∧ 0 ≤ (e' z).1 i := by
  set u₀ : EuclideanSpace ℝ (Fin m) := (e p).1
  let ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) := fun u ↦ e.symm (u₀ + u, 0)
  let g : EuclideanSpace ℝ (Fin m) → ℝ := fun u ↦ ‖ψ u - p‖ ^ 2
  set u₁ : EuclideanSpace ℝ (Fin m) := (e q).1 - u₀
  have hu₁_ne : u₁ ≠ 0 := by
    intro h0
    have heq : e q = e p :=
      Prod.ext (sub_eq_zero.mp h0) (by rw [(hslice q hqe).mp hqM, (hslice p hpe).mp hpM])
    have hqp : q = p := by rw [← e.left_inv hqe, ← e.left_inv hpe, heq]
    rw [hqp, dist_self] at hqr
    exact hr.ne hqr
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := fderiv ℝ g u₁
  obtain ⟨j₀, hj₀⟩ := exists_single_ne_zero L (hg_pos u₁ hq_ball hu₁_ne).ne'
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j₀ (1 : ℝ)
  let P : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) - (EuclideanSpace.proj j₀).smulRight e₀
  have hPj₀ : ∀ v : EuclideanSpace ℝ (Fin m), (P v) j₀ = 0 := fun v ↦ by
    simp [P, e₀, EuclideanSpace.single]
  have hP_eq : ∀ v : EuclideanSpace ℝ (Fin m), P v = v - (v j₀) • e₀ := fun v ↦ by
    ext i; simp [P, e₀]
  let Φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun u ↦ P (u - u₁) + (r ^ 2 - g u) • e₀
  have hΦ_j₀ : ∀ u : EuclideanSpace ℝ (Fin m), (Φ u) j₀ = r ^ 2 - g u := fun u ↦ by
    simp [Φ, hPj₀, e₀, EuclideanSpace.single]
  have hΦ_cd : ContDiffOn ℝ 1 Φ (Metric.ball 0 δ) :=
    (P.contDiff.contDiffOn.comp (contDiffOn_id.sub contDiffOn_const) (mapsTo_univ _ _)).add
      ((contDiffOn_const.sub hg_cd).smul contDiffOn_const)
  have hΦ_at : ContDiffAt ℝ 1 Φ u₁ := hΦ_cd.contDiffAt (isOpen_ball.mem_nhds hq_ball)
  have hg_deriv : HasFDerivAt g L u₁ :=
    ((hg_cd.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds hq_ball)).hasFDerivAt
  let DΦ_lin : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    P + (-L).smulRight e₀
  have hΦ_deriv : HasFDerivAt Φ DΦ_lin u₁ :=
    (P.hasFDerivAt.comp u₁ ((hasFDerivAt_id u₁).sub_const u₁)).add
      ((hg_deriv.const_sub (r ^ 2)).smul_const e₀)
  have hDΦ_inj : Function.Injective DΦ_lin.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv_j₀ : (DΦ_lin v) j₀ = 0 := by change (DΦ_lin.toLinearMap v) j₀ = 0; rw [hv]; rfl
    simp only [DΦ_lin, add_apply, ContinuousLinearMap.smulRight_apply, neg_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, hPj₀, zero_add, e₀, EuclideanSpace.single] at hv_j₀
    have hLv : L v = 0 := by simpa using hv_j₀
    have hPv : P v = 0 := by
      have h1 : DΦ_lin v = 0 := hv
      simp only [DΦ_lin, add_apply, ContinuousLinearMap.smulRight_apply, neg_apply, hLv,
        neg_zero, zero_smul, add_zero] at h1
      exact h1
    have hv_span : v = (v j₀) • e₀ := sub_eq_zero.mp (hP_eq v ▸ hPv)
    have hvj₀ : v j₀ = 0 :=
      (mul_eq_zero.mp (by rw [← smul_eq_mul, ← map_smul, ← hv_span, hLv])).resolve_right hj₀
    rw [hv_span, hvj₀, zero_smul]
  let DΦ : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (LinearEquiv.ofInjectiveEndo DΦ_lin.toLinearMap hDΦ_inj).toContinuousLinearEquiv
  have hDΦ_coe : (DΦ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) = DΦ_lin := by
    ext v; rfl
  have hΦ_deriv' :
      HasFDerivAt Φ (DΦ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) u₁ :=
    hDΦ_coe ▸ hΦ_deriv
  let φ₀ := hΦ_at.toOpenPartialHomeomorph Φ hΦ_deriv' one_ne_zero
  let φ₁ := φ₀.restrContDiff ℝ 1 (by decide)
  have hu₁_φ₀ : u₁ ∈ φ₀.source :=
    hΦ_at.mem_toOpenPartialHomeomorph_source hΦ_deriv' one_ne_zero
  have hu₁_φ₁ : u₁ ∈ φ₁.source := by
    rw [OpenPartialHomeomorph.restrContDiff_source]
    refine ⟨hu₁_φ₀, hΦ_at, ?_⟩
    refine φ₀.contDiffAt_symm (f₀' := DΦ)
      (hΦ_at.image_mem_toOpenPartialHomeomorph_target hΦ_deriv' one_ne_zero) ?_ ?_
    · rw [φ₀.left_inv hu₁_φ₀]; exact hΦ_deriv'
    · rw [φ₀.left_inv hu₁_φ₀]; exact hΦ_at
  let χ₁ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) :=
    (Homeomorph.subRight u₀).toOpenPartialHomeomorph.trans φ₁
  have hχ₁_src : ContDiffOn ℝ 1 χ₁ χ₁.source :=
    (φ₀.contDiffOn_restrContDiff_source ℝ (by decide)).comp
      (contDiff_id.sub contDiff_const).contDiffOn (fun _ hv ↦ hv.2)
  have hχ₁_tgt : ContDiffOn ℝ 1 χ₁.symm χ₁.target :=
    (contDiff_id.add contDiff_const).contDiffOn.comp
      ((φ₀.contDiffOn_restrContDiff_target ℝ (by decide)).mono inter_subset_left)
      (mapsTo_univ _ _)
  let χ := χ₁.prod (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin (n - m))))
  have hχ_src : ContDiffOn ℝ 1 χ χ.source :=
    (hχ₁_src.comp contDiff_fst.contDiffOn (fun x (hx : x ∈ χ.source) ↦ hx.1)).prodMk
      contDiff_snd.contDiffOn
  have hχ_tgt : ContDiffOn ℝ 1 χ.symm χ.target :=
    (hχ₁_tgt.comp contDiff_fst.contDiffOn (fun x (hx : x ∈ χ.target) ↦ hx.1)).prodMk
      contDiff_snd.contDiffOn
  let e' := e.trans χ
  have hψ_eq : ∀ z ∈ e.source, (e z).2 = 0 → ψ ((e z).1 - u₀) = z := fun z hze hsnd ↦ by
    have hpair : (u₀ + ((e z).1 - u₀), (0 : EuclideanSpace ℝ (Fin (n - m)))) = e z :=
      Prod.ext (add_sub_cancel u₀ (e z).1) hsnd.symm
    simp only [ψ, hpair, e.left_inv hze]
  have hψu₁ : ψ u₁ = q := hψ_eq q hqe ((hslice q hqe).mp hqM)
  have hgu₁ : g u₁ = r ^ 2 := by simp only [g, hψu₁, ← dist_eq_norm, hqr]
  have he'q_j₀ : (e' q).1 j₀ = 0 := by
    change (Φ ((e q).1 - u₀)) j₀ = 0
    rw [hΦ_j₀, hgu₁, sub_self]
  refine ⟨e', ⟨hqe, ⟨trivial, hu₁_φ₁⟩, trivial⟩,
    hχ_src.comp (he.mono inter_subset_left) (fun _ hz ↦ hz.2),
    hesymm.comp (hχ_tgt.mono inter_subset_left) (fun _ hw ↦ hw.2), j₀, he'q_j₀, fun z hz ↦ ?_⟩
  have hze : z ∈ e.source := hz.1
  change z ∈ M ∧ z ∈ Metric.closedBall p r ↔ (e z).2 = 0 ∧ 0 ≤ (Φ ((e z).1 - u₀)) j₀
  rw [hΦ_j₀]
  constructor
  · rintro ⟨hzM, hzB⟩
    have hsnd : (e z).2 = 0 := (hslice z hze).mp hzM
    have hnorm : ‖z - p‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hzB
    have hsq : ‖z - p‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    refine ⟨hsnd, ?_⟩
    change 0 ≤ r ^ 2 - ‖ψ ((e z).1 - u₀) - p‖ ^ 2
    rw [hψ_eq z hze hsnd]
    linarith
  · rintro ⟨hsnd, hnonneg⟩
    change 0 ≤ r ^ 2 - ‖ψ ((e z).1 - u₀) - p‖ ^ 2 at hnonneg
    rw [hψ_eq z hze hsnd] at hnonneg
    have hsq : ‖z - p‖ ^ 2 ≤ r ^ 2 := by linarith
    have hnorm : ‖z - p‖ ≤ r := (abs_le_of_sq_le_sq' hsq hr.le).2
    exact ⟨(hslice z hze).mpr hsnd,
      Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hnorm)⟩

end BallIntersectionHelpers

/-- For any $m$-dimensional $C^1$ embedded submanifold $M \subseteq \mathbb{E}^n$ and any
$p \in M$, there exists $R > 0$ such that for all $0 < r \le R$, $M \cap \overline{B(p, r)}$ is a
compact $m$-dimensional $C^1$ submanifold with boundary. -/
theorem lem_intersection_variete_boule {n m : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 m M)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ M) :
    ∃ R > 0, ∀ r : ℝ, 0 < r → r ≤ R →
      IsC1SubmanifoldWithBoundary m (M ∩ Metric.closedBall p r) ∧
      IsCompact (M ∩ Metric.closedBall p r) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact lem_intersection_variete_boule_zero hM hp
  · obtain ⟨hmn, e, hpe, hslice, he, hesymm⟩ := exists_c1_sliceChart' hM hp
    obtain ⟨δ, hδ, _, hg_cd, hg_pos⟩ :=
      exists_slice_rad_deriv_pos hpe ((hslice p hpe).mp hp) he hesymm
    let S : Set (EuclideanSpace ℝ (Fin n)) :=
      e.source ∩ (fun z ↦ (e z).1 - (e p).1) ⁻¹' Metric.ball 0 δ
    have hS_nhds : S ∈ 𝓝 p := by
      refine inter_mem (e.open_source.mem_nhds hpe) ?_
      have hcont : ContinuousAt (fun z ↦ (e z).1 - (e p).1) p :=
        (continuous_fst.continuousAt.comp
          (he.continuousOn.continuousAt (e.open_source.mem_nhds hpe))).sub_const (e p).1
      exact hcont.preimage_mem_nhds
        (by simpa using Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin m)) hδ)
    obtain ⟨R, hR, hR_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hS_nhds
    refine ⟨R, hR, fun r hr hrR ↦ ?_⟩
    have hr_sub : Metric.closedBall p r ⊆ e.source :=
      (Metric.closedBall_subset_closedBall hrR).trans (hR_sub.trans inter_subset_left)
    have hr_ball : ∀ z ∈ Metric.closedBall p r, (e z).1 - (e p).1 ∈ Metric.ball 0 δ :=
      fun z hz ↦ (hR_sub ((Metric.closedBall_subset_closedBall hrR) hz)).2
    refine ⟨?_, isCompact_inter_closedBall hslice he hr_sub⟩
    rw [isC1SubmanifoldWithBoundary_def]
    refine ⟨hmn, fun q ⟨hqM, hqB⟩ ↦ ?_⟩
    rcases lt_or_eq_of_le (Metric.mem_closedBall.mp hqB) with hqr_lt | hqr_eq
    · exact exists_interior_chart_at hslice he hesymm (hr_sub hqB) hqr_lt
    · obtain ⟨e', hqe', he'_src, he'_tgt, i, hi0, hiff⟩ :=
        exists_boundary_chart_at hp hpe hslice he hesymm hg_cd hg_pos hr hqM
          (hr_sub hqB) hqr_eq (hr_ball q hqB)
      exact ⟨e', hqe', he'_src, he'_tgt, Or.inr ⟨i, hi0, hiff⟩⟩

end Papers.arxiv_2602_12999
