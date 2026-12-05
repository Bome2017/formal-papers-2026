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

import Papers.arxiv_2602_12999.C1AlphaAnalysis
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Local Graph Representation of $C^{1,\alpha}$ Submanifolds with Uniform Hölder Constant

This module formalizes Proposition 4.7 (`prop_graph_constant_holder_global`) of
Borrelli–Follet–Thibert (*Submanifolds of class $C^{1,\alpha}$ and sets with positive $\mu$-reach*,
arXiv:2602.12999v1) together with its companion uniform ball-estimate (`prop_graph_uniform_ball`),
showing that near any point $q_0$ of a $C^{1,\alpha}$ submanifold $M \subseteq \mathbb{E}^n$, the
local graph representations $h_q : V_q \subseteq T_q M \to N_q M$ enjoy a uniform $\alpha$-Hölder
constant for $\mathrm{d}h_q$ across all $q \in M \cap U$.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2602_12999

open Set Metric Topology Filter
open scoped NNReal RealInnerProductSpace Manifold

/-! ### Finite-dimensional linear algebra and continuity of orthogonal projections -/

section LinearAlgebraHelpers

/-- If a continuous linear endomorphism `L` on a finite-dimensional real normed space satisfies
`‖L - id‖ ≤ 1 / 2`, then `L` is a continuous linear equivalence with `‖L.symm‖ ≤ 2`. -/
private lemma exists_cle_of_norm_sub_id_le_half {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {L : E →L[ℝ] E}
    (hL : ‖L - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) :
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = L ∧ ‖(e.symm : E →L[ℝ] E)‖ ≤ 2 := by
  have hlower : ∀ v : E, (1 / 2 : ℝ) * ‖v‖ ≤ ‖L v‖ := fun v ↦ by
    have h1 : ‖L v - v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
      simpa using (ContinuousLinearMap.le_opNorm (L - ContinuousLinearMap.id ℝ E) v).trans
        (mul_le_mul_of_nonneg_right hL (norm_nonneg v))
    have h2 : ‖v‖ - ‖L v‖ ≤ ‖L v - v‖ := by
      simpa [norm_sub_rev] using (le_abs_self _).trans (abs_norm_sub_norm_le v (L v))
    linarith
  have hinj : Function.Injective L.toLinearMap := by
    intro x y hxy
    have h0 : L (x - y) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hxy
    have hle := hlower (x - y)
    rw [h0, norm_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
  let eLin : E ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveEndo L.toLinearMap hinj
  let e : E ≃L[ℝ] E := eLin.toContinuousLinearEquiv
  refine ⟨e, by ext v; rfl, ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_⟩
  have hw : L (e.symm w) = w := eLin.apply_symm_apply w
  have hle : (1 / 2 : ℝ) * ‖(e.symm : E →L[ℝ] E) w‖ ≤ ‖w‖ := by
    have := hlower (e.symm w)
    rw [hw] at this
    exact this
  linarith

/-- For an injective continuous linear map `A : E →L[ℝ] F` between finite-dimensional real inner
product spaces, the Gram operator `A† ∘ A` is a continuous linear equivalence. -/
private noncomputable def gramEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {A : E →L[ℝ] F} (hA : Function.Injective A) : E ≃L[ℝ] E := by
  have hinj : Function.Injective ((ContinuousLinearMap.adjoint A).comp A).toLinearMap := by
    intro x y hxy
    have h0 : ((ContinuousLinearMap.adjoint A).comp A) (x - y) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr hxy
    have hsq : ‖A (x - y)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left]
      change ⟪((ContinuousLinearMap.adjoint A).comp A) (x - y), x - y⟫ = 0
      rw [h0, inner_zero_left]
    exact sub_eq_zero.mp <| hA <| by
      rw [map_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  exact (LinearEquiv.ofInjectiveEndo ((ContinuousLinearMap.adjoint A).comp A).toLinearMap
    hinj).toContinuousLinearEquiv

/-- Orthogonal projection onto a submodule annihilates every vector in its orthogonal complement. -/
private lemma starProjection_eq_zero_of_mem_orthogonal {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {W : Submodule ℝ F} [W.HasOrthogonalProjection] {v : F}
    (hv : v ∈ Wᗮ) : W.starProjection v = 0 := by
  have hadd := Submodule.starProjection_add_starProjection_orthogonal v (K := W)
  rw [Submodule.starProjection_eq_self_iff.mpr hv] at hadd
  rw [← add_sub_cancel_right (W.starProjection v) v, hadd, sub_self]

/-- Explicit Gram-matrix formula for the orthogonal projection onto `range A`:
`starProjection (range A) = A ∘ (A† A)⁻¹ ∘ A†`. -/
private lemma starProjection_range_eq_gram {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {A : E →L[ℝ] F} (hA : Function.Injective A) :
    (LinearMap.range A.toLinearMap).starProjection =
      A.comp (((gramEquiv hA).symm : E →L[ℝ] E).comp (ContinuousLinearMap.adjoint A)) := by
  set W : Submodule ℝ F := LinearMap.range A.toLinearMap
  set P : F →L[ℝ] F :=
    A.comp (((gramEquiv hA).symm : E →L[ℝ] E).comp (ContinuousLinearMap.adjoint A))
  ext x
  have hPx_mem : P x ∈ W := ⟨(gramEquiv hA).symm (ContinuousLinearMap.adjoint A x), rfl⟩
  have hsub_orth : x - P x ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩
    change ⟪A v, x - P x⟫ = 0
    rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_right A v x,
      show ⟪A v, P x⟫ = ⟪v, ((ContinuousLinearMap.adjoint A).comp A)
          ((gramEquiv hA).symm (ContinuousLinearMap.adjoint A x))⟫ by
        rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right]; rfl]
    have hinv : ((ContinuousLinearMap.adjoint A).comp A)
        ((gramEquiv hA).symm (ContinuousLinearMap.adjoint A x)) =
        ContinuousLinearMap.adjoint A x := (gramEquiv hA).apply_symm_apply _
    rw [hinv, sub_self]
  have hx : x = P x + (x - P x) := (add_sub_cancel _ _).symm
  conv_lhs => rw [hx]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr hPx_mem,
    starProjection_eq_zero_of_mem_orthogonal hsub_orth, add_zero]

/-- Continuity of the orthogonal projection onto `range (A u)` whenever `A` is continuous and
injective near `u₀`. -/
private lemma continuousAt_starProjection_range {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {A : X → (E →L[ℝ] F)} {u₀ : X} (hA_cont : ContinuousAt A u₀)
    (hA_inj : ∀ᶠ u in 𝓝 u₀, Function.Injective (A u)) :
    ContinuousAt (fun u ↦ (LinearMap.range (A u).toLinearMap).starProjection) u₀ := by
  classical
  let G : X → (E →L[ℝ] E) := fun u ↦ (ContinuousLinearMap.adjoint (A u)).comp (A u)
  have hadj_cont : ContinuousAt (fun u ↦ ContinuousLinearMap.adjoint (A u)) u₀ :=
    (ContinuousLinearMap.adjoint.continuous.continuousAt).comp hA_cont
  have hG_cont : ContinuousAt G u₀ := hadj_cont.clm_comp hA_cont
  have hA₀_inj : Function.Injective (A u₀) := hA_inj.self_of_nhds
  let G₀ : E ≃L[ℝ] E := gramEquiv hA₀_inj
  let invG : X → (E →L[ℝ] E) := fun u ↦
    if h : Function.Injective (A u) then ((gramEquiv h).symm : E →L[ℝ] E) else 0
  have hinvG_cont : ContinuousAt invG u₀ := by
    rw [Metric.continuousAt_iff']
    intro ε hε
    have hcomp_cont : ContinuousAt
        (fun u ↦ (G₀.symm : E →L[ℝ] E).comp (G u) - ContinuousLinearMap.id ℝ E) u₀ :=
      ((ContinuousLinearMap.compL ℝ E E E (G₀.symm : E →L[ℝ] E)).continuous.continuousAt.comp
        hG_cont).sub continuousAt_const
    have h0 : ‖(G₀.symm : E →L[ℝ] E).comp (G u₀) - ContinuousLinearMap.id ℝ E‖ < 1 / 2 := by
      have hid : (G₀.symm : E →L[ℝ] E).comp (G u₀) = ContinuousLinearMap.id ℝ E := by
        ext v; exact G₀.symm_apply_apply v
      rw [hid, sub_self, norm_zero]; norm_num
    have hhalf : ∀ᶠ u in 𝓝 u₀,
        ‖(G₀.symm : E →L[ℝ] E).comp (G u) - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 :=
      ((continuous_norm.continuousAt.comp hcomp_cont).eventually (gt_mem_nhds h0)).mono
        fun _ h ↦ h.le
    set M : ℝ := 2 * ‖(G₀.symm : E →L[ℝ] E)‖ ^ 2 + 1
    have hM_pos : 0 < M := by positivity
    have hG_close : ∀ᶠ u in 𝓝 u₀, ‖G u₀ - G u‖ < ε / M := by
      have hsub := ((continuousAt_const (y := G u₀)).sub hG_cont)
      have h0' : ‖G u₀ - G u₀‖ < ε / M := by rw [sub_self, norm_zero]; positivity
      exact (continuous_norm.continuousAt.comp hsub).eventually (gt_mem_nhds h0')
    filter_upwards [hA_inj, hhalf, hG_close] with u hu hle hclose
    obtain ⟨eu, heu_eq, heu_norm⟩ := exists_cle_of_norm_sub_id_le_half hle
    have hinv_u : invG u = ((gramEquiv hu).symm : E →L[ℝ] E) := dite_eq_left hu
    have hinv_u₀ : invG u₀ = (G₀.symm : E →L[ℝ] E) := dite_eq_left hA₀_inj
    have hinv_factor : ((gramEquiv hu).symm : E →L[ℝ] E) =
        (eu.symm : E →L[ℝ] E).comp (G₀.symm : E →L[ℝ] E) := by
      ext w
      apply (gramEquiv hu).injective
      change (gramEquiv hu) ((gramEquiv hu).symm w) = _
      rw [(gramEquiv hu).apply_symm_apply]
      change w = G u (eu.symm (G₀.symm w))
      symm
      apply G₀.symm.injective
      have h1 : G₀.symm (G u (eu.symm (G₀.symm w))) = eu (eu.symm (G₀.symm w)) := by
        simpa [ContinuousLinearMap.comp_apply] using
          (DFunLike.congr_fun heu_eq (eu.symm (G₀.symm w))).symm
      rw [h1, eu.apply_symm_apply]
    have hnorm_u : ‖invG u‖ ≤ 2 * ‖(G₀.symm : E →L[ℝ] E)‖ := by
      rw [hinv_u, hinv_factor]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right heu_norm (norm_nonneg _))
    have hres : invG u - invG u₀ = (invG u).comp ((G u₀ - G u).comp (invG u₀)) := by
      rw [hinv_u, hinv_u₀]
      ext w
      simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, map_sub]
      have h1 : G u₀ (G₀.symm w) = w := G₀.apply_symm_apply w
      have h2 : (gramEquiv hu).symm (G u (G₀.symm w)) = G₀.symm w :=
        (gramEquiv hu).symm_apply_apply (G₀.symm w)
      rw [h1, h2]
    rw [dist_eq_norm, hres]
    calc ‖(invG u).comp ((G u₀ - G u).comp (invG u₀))‖
        ≤ ‖invG u‖ * (‖G u₀ - G u‖ * ‖invG u₀‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ (2 * ‖(G₀.symm : E →L[ℝ] E)‖) * (‖G u₀ - G u‖ * ‖(G₀.symm : E →L[ℝ] E)‖) := by
          rw [hinv_u₀]
          gcongr
      _ = 2 * ‖(G₀.symm : E →L[ℝ] E)‖ ^ 2 * ‖G u₀ - G u‖ := by ring
      _ ≤ M * ‖G u₀ - G u‖ :=
          mul_le_mul_of_nonneg_right (by simp only [M]; linarith) (norm_nonneg _)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hclose hM_pos
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  have heq : (fun u ↦ (LinearMap.range (A u).toLinearMap).starProjection) =ᶠ[𝓝 u₀]
      fun u ↦ (A u).comp ((invG u).comp (ContinuousLinearMap.adjoint (A u))) := by
    filter_upwards [hA_inj] with u hu
    rw [starProjection_range_eq_gram hu]
    simp only [invG, dite_eq_left hu]
  exact (hA_cont.clm_comp (hinvG_cont.clm_comp hadj_cont)).congr heq.symm

end LinearAlgebraHelpers

/-! ### Global-domain local diffeomorphism from uniform invertibility -/

section OpenLocalDiffeo

/-- If `f : E → E` is $C^1$ on an open set `W`, injective on `W`, and has invertible derivative at
every `x ∈ W`, then `f` restricts to a $C^1$ `OpenPartialHomeomorph` on `W` with $C^1$ inverse. -/
private lemma exists_c1_diffeo_on_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {W : Set E} (hW : IsOpen W) {f : E → E}
    (hf_cd : ContDiffOn ℝ 1 f W) (hf_inj : Set.InjOn f W)
    (hf_inv : ∀ x ∈ W, ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = fderiv ℝ f x) :
    ∃ e : OpenPartialHomeomorph E E,
      e.source = W ∧ e.target = f '' W ∧ (e : E → E) = f ∧
      ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target := by
  classical
  let g : E → E := fun y ↦ if h : ∃ x ∈ W, f x = y then h.choose else 0
  have hg_mem : ∀ y ∈ f '' W, g y ∈ W := fun y hy ↦ by
    have hex : ∃ x ∈ W, f x = y := hy
    simpa only [g, dite_eq_left hex] using hex.choose_spec.1
  have hg_right : ∀ y ∈ f '' W, f (g y) = y := fun y hy ↦ by
    have hex : ∃ x ∈ W, f x = y := hy
    simpa only [g, dite_eq_left hex] using hex.choose_spec.2
  have hg_left : ∀ x ∈ W, g (f x) = x := fun x hx ↦
    hf_inj (hg_mem (f x) ⟨x, hx, rfl⟩) hx (hg_right (f x) ⟨x, hx, rfl⟩)
  have hloc : ∀ x ∈ W, ∃ V : Set E, IsOpen V ∧ f x ∈ V ∧ V ⊆ f '' W ∧
      ContDiffOn ℝ 1 g V := fun x hx ↦ by
    obtain ⟨L, hL⟩ := hf_inv x hx
    have hcd_at : ContDiffAt ℝ 1 f x := hf_cd.contDiffAt (hW.mem_nhds hx)
    have hfd_at : HasFDerivAt f (L : E →L[ℝ] E) x :=
      hL ▸ ((hf_cd.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds hx)).hasFDerivAt
    have hstrict := hcd_at.hasStrictFDerivAt hfd_at one_ne_zero
    let eloc : OpenPartialHomeomorph E E := hstrict.toOpenPartialHomeomorph f
    have heloc_coe : (eloc : E → E) = f := hstrict.toOpenPartialHomeomorph_coe
    have hx_loc : x ∈ eloc.source := hstrict.mem_toOpenPartialHomeomorph_source
    have hinv_cd : ContDiffAt ℝ 1 eloc.symm (f x) := by
      have h : ContDiffAt ℝ 1 (hstrict.localInverse f L x) (f x) :=
        hcd_at.to_localInverse hfd_at one_ne_zero
      rwa [HasStrictFDerivAt.localInverse_def hstrict] at h
    obtain ⟨O, hO_sub, hO_open, hfx_O⟩ :=
      _root_.eventually_nhds_iff.mp (hinv_cd.eventually (by decide))
    let S : Set E := eloc.source ∩ W ∩ eloc ⁻¹' O
    have hS_open : IsOpen S := by
      rw [show S = (eloc.source ∩ eloc ⁻¹' O) ∩ W by ext z; simp [S]; tauto]
      exact (eloc.continuousOn.isOpen_inter_preimage eloc.open_source hO_open).inter hW
    let er : OpenPartialHomeomorph E E := eloc.restrOpen S hS_open
    have her_src : er.source = S := by
      rw [OpenPartialHomeomorph.restrOpen_source]; ext z; simp [S]; tauto
    have her_coe : (er : E → E) = f := by rw [OpenPartialHomeomorph.coe_restrOpen, heloc_coe]
    have her_symm_coe : (er.symm : E → E) = eloc.symm := rfl
    have hx_er : x ∈ er.source := by
      rw [her_src]
      refine ⟨⟨hx_loc, hx⟩, ?_⟩
      simpa [heloc_coe] using hfx_O
    have hV_sub : er.target ⊆ f '' W := fun y hy ↦ by
      have hmem : er.symm y ∈ W := (her_src ▸ er.map_target hy).1.2
      exact ⟨er.symm y, hmem, by simpa [her_coe] using er.right_inv hy⟩
    have hg_eq : Set.EqOn g eloc.symm er.target := fun y hy ↦ by
      have hmem : er.symm y ∈ W := (her_src ▸ er.map_target hy).1.2
      have hfeq : f (er.symm y) = y := by simpa [her_coe] using er.right_inv hy
      calc g y = g (f (er.symm y)) := by rw [hfeq]
        _ = er.symm y := hg_left _ hmem
        _ = eloc.symm y := by rw [her_symm_coe]
    have her_tgt_O : er.target ⊆ O := fun y hy ↦ by
      have hmem : er.symm y ∈ S := her_src ▸ er.map_target hy
      have hinv : eloc (er.symm y) = y := by
        have h1 : er (er.symm y) = y := er.right_inv hy
        rwa [OpenPartialHomeomorph.coe_restrOpen] at h1
      exact hinv ▸ hmem.2
    refine ⟨er.target, er.open_target, ?_, hV_sub, ?_⟩
    · simpa [her_coe] using er.map_source hx_er
    · have hcd_eloc : ContDiffOn ℝ 1 eloc.symm er.target := fun y hy ↦
        (hO_sub y (her_tgt_O hy)).contDiffWithinAt
      exact hcd_eloc.congr hg_eq
  have hopen_tgt : IsOpen (f '' W) := isOpen_iff_mem_nhds.mpr fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨V, hV_open, hfxV, hV_sub, _⟩ := hloc x hx
    exact Filter.mem_of_superset (hV_open.mem_nhds hfxV) hV_sub
  have hg_cd : ContDiffOn ℝ 1 g (f '' W) := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨V, hV_open, hfxV, _, hV_cd⟩ := hloc x hx
    exact (hV_cd.contDiffAt (hV_open.mem_nhds hfxV)).contDiffWithinAt
  let e : OpenPartialHomeomorph E E :=
    { toFun := f
      invFun := g
      source := W
      target := f '' W
      map_source' := fun x hx ↦ ⟨x, hx, rfl⟩
      map_target' := hg_mem
      left_inv' := hg_left
      right_inv' := hg_right
      open_source := hW
      open_target := hopen_tgt
      continuousOn_toFun := hf_cd.continuousOn
      continuousOn_invFun := hg_cd.continuousOn }
  exact ⟨e, rfl, rfl, rfl, hf_cd, hg_cd⟩

end OpenLocalDiffeo

/-! ### Core local graph family with uniform Hölder constant (Proposition 4.7) -/

section LocalGraphCore

/-- Translated slice-chart parametrization `x ↦ e.symm (u₀ + x, 0)`. -/
private def sliceParam {n d : ℕ}
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))))
    (u₀ x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin n) :=
  e.symm (u₀ + x, 0)

/-- Translated slice-chart coordinate projection `z ↦ (e z).1 - u₀`. -/
private def sliceCoord {n d : ℕ}
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))))
    (u₀ : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin d) :=
  (e z).1 - u₀

/-- Derivative identities for a translated slice-chart parametrization `sliceParam e u₀`
and its inverse coordinate map `sliceCoord e u₀`. -/
private lemma slice_chart_tangent_and_deriv {n d : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))}
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d)))}
    (hslice : ∀ z ∈ e.source, z ∈ M ↔ (e z).2 = 0)
    (he : ContDiffOn ℝ 1 e e.source) (hesymm : ContDiffOn ℝ 1 e.symm e.target)
    {u₀ u : EuclideanSpace ℝ (Fin d)}
    (hu : (u₀ + u, (0 : EuclideanSpace ℝ (Fin (n - d)))) ∈ e.target) :
    sliceParam e u₀ u ∈ M ∧ sliceParam e u₀ u ∈ e.source ∧
      sliceCoord e u₀ (sliceParam e u₀ u) = u ∧
      (fderiv ℝ (sliceCoord e u₀) (sliceParam e u₀ u)).comp
        (fderiv ℝ (sliceParam e u₀) u) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) ∧
      tangentSubspace M (sliceParam e u₀ u) =
        LinearMap.range (fderiv ℝ (sliceParam e u₀) u).toLinearMap ∧
      (∀ t ∈ tangentSubspace M (sliceParam e u₀ u),
        (fderiv ℝ (sliceParam e u₀) u)
          ((fderiv ℝ (sliceCoord e u₀) (sliceParam e u₀ u)) t) = t) := by
  have hq_src : sliceParam e u₀ u ∈ e.source := e.map_target hu
  have heq : e (sliceParam e u₀ u) = (u₀ + u, 0) := e.right_inv hu
  have hq_M : sliceParam e u₀ u ∈ M := (hslice (sliceParam e u₀ u) hq_src).mpr (by rw [heq])
  have hinv_val : sliceCoord e u₀ (sliceParam e u₀ u) = u := by simp [sliceCoord, heq]
  have hpair_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      (u₀ + x, (0 : EuclideanSpace ℝ (Fin (n - d))))) := by fun_prop
  have hpair_ev : ∀ᶠ x in 𝓝 u, (u₀ + x, (0 : EuclideanSpace ℝ (Fin (n - d)))) ∈ e.target :=
    hpair_cont.continuousAt.eventually (e.open_target.mem_nhds hu)
  have hpair_fderiv : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (u₀ + x, (0 : EuclideanSpace ℝ (Fin (n - d)))))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin (n - d)))) u := by
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ u₀ + x)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) u :=
      (hasFDerivAt_id u).const_add u₀
    have h2 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : EuclideanSpace ℝ (Fin (n - d))))
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (n - d))) u :=
      hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin (n - d))) u
    exact h1.prodMk h2
  have hesymm_diff : DifferentiableAt ℝ e.symm (u₀ + u, 0) :=
    (hesymm.differentiableOn one_ne_zero).differentiableAt (e.open_target.mem_nhds hu)
  have he_diff : DifferentiableAt ℝ e (sliceParam e u₀ u) :=
    (he.differentiableOn one_ne_zero).differentiableAt (e.open_source.mem_nhds hq_src)
  have hψ_diff : HasFDerivAt (sliceParam e u₀)
      ((fderiv ℝ e.symm (u₀ + u, 0)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin (n - d))))) u :=
    hesymm_diff.hasFDerivAt.comp u hpair_fderiv
  have hψinv_diff : HasFDerivAt (sliceCoord e u₀)
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin (n - d)))).comp (fderiv ℝ e (sliceParam e u₀ u)))
      (sliceParam e u₀ u) :=
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin (n - d)))).hasFDerivAt.comp
        (sliceParam e u₀ u) he_diff.hasFDerivAt).sub_const u₀
  have hcomp_id : (fderiv ℝ (sliceCoord e u₀) (sliceParam e u₀ u)).comp
      (fderiv ℝ (sliceParam e u₀) u) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    have hcomp :=
      hψinv_diff.differentiableAt.hasFDerivAt.comp u hψ_diff.differentiableAt.hasFDerivAt
    have hev : (sliceCoord e u₀ ∘ sliceParam e u₀) =ᶠ[𝓝 u] id := hpair_ev.mono fun x hx ↦ by
      simp [sliceCoord, sliceParam, e.right_inv hx]
    exact hcomp.unique ((hasFDerivAt_id u).congr_of_eventuallyEq hev)
  have he_comp_symm : (fderiv ℝ e (sliceParam e u₀ u)).comp (fderiv ℝ e.symm (u₀ + u, 0)) =
      ContinuousLinearMap.id ℝ _ := by
    have hfe : HasFDerivAt e (fderiv ℝ e (sliceParam e u₀ u)) (e.symm (u₀ + u, 0)) :=
      he_diff.hasFDerivAt
    have hcomp := hfe.comp (u₀ + u, 0) hesymm_diff.hasFDerivAt
    have hev : (e ∘ e.symm) =ᶠ[𝓝 (u₀ + u, 0)] id :=
      Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hu) fun y hy ↦ e.right_inv hy
    exact hcomp.unique ((hasFDerivAt_id _).congr_of_eventuallyEq hev)
  have hsymm_comp_e : (fderiv ℝ e.symm (u₀ + u, 0)).comp (fderiv ℝ e (sliceParam e u₀ u)) =
      ContinuousLinearMap.id ℝ _ := by
    have hfs : HasFDerivAt e.symm (fderiv ℝ e.symm (u₀ + u, 0)) (e (sliceParam e u₀ u)) := by
      rw [heq]; exact hesymm_diff.hasFDerivAt
    have hcomp := hfs.comp (sliceParam e u₀ u) he_diff.hasFDerivAt
    have hev : (e.symm ∘ e) =ᶠ[𝓝 (sliceParam e u₀ u)] id :=
      Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hq_src) fun z hz ↦ e.left_inv hz
    exact hcomp.unique ((hasFDerivAt_id _).congr_of_eventuallyEq hev)
  have hslice' : TauCeti.IsSliceChart e
      (Set.univ ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin (n - d))))) M := by
    rw [TauCeti.isSliceChart_iff]
    intro z hz
    simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
    exact hslice z hz
  have htan_ker : tangentSubspace M (sliceParam e u₀ u) =
      LinearMap.ker ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin (n - d)))).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          𝓘(ℝ, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))) e
          (sliceParam e u₀ u))).toLinearMap := by
    rw [tangentSubspace_def]
    exact Manifold.submanifoldTangentSubspace_eq_ker_snd_mfderiv (r := 1) le_rfl hq_src hq_M
      hslice' ((contMDiffOn_iff_contDiffOn).2 he) ((contMDiffOn_iff_contDiffOn).2 hesymm)
  have hmf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))) e (sliceParam e u₀ u) =
      fderiv ℝ e (sliceParam e u₀ u) := mfderiv_eq_fderiv
  have htan_mem : ∀ t : EuclideanSpace ℝ (Fin n),
      t ∈ tangentSubspace M (sliceParam e u₀ u) ↔ ((fderiv ℝ e (sliceParam e u₀ u)) t).2 = 0 :=
    fun t ↦ by
      rw [htan_ker]
      refine (LinearMap.mem_ker (f := ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin (n - d)))).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          𝓘(ℝ, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))) e
          (sliceParam e u₀ u))).toLinearMap)).trans ?_
      exact iff_of_eq (congrArg (fun x ↦ x.2 = 0) (DFunLike.congr_fun hmf t))
  have htan_eq : tangentSubspace M (sliceParam e u₀ u) =
      LinearMap.range (fderiv ℝ (sliceParam e u₀) u).toLinearMap := by
    apply le_antisymm
    · intro t ht
      have hsnd : ((fderiv ℝ e (sliceParam e u₀ u)) t).2 = 0 := (htan_mem t).mp ht
      refine ⟨((fderiv ℝ e (sliceParam e u₀ u)) t).1, ?_⟩
      change (fderiv ℝ (sliceParam e u₀) u) ((fderiv ℝ e (sliceParam e u₀ u)) t).1 = t
      rw [hψ_diff.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
      have hpair_eq : (((fderiv ℝ e (sliceParam e u₀ u)) t).1,
          (0 : EuclideanSpace ℝ (Fin (n - d)))) =
          (fderiv ℝ e (sliceParam e u₀ u)) t := Prod.ext rfl hsnd.symm
      rw [hpair_eq]
      exact DFunLike.congr_fun hsymm_comp_e t
    · rintro _ ⟨v, rfl⟩
      rw [htan_mem]
      have h1 : (fderiv ℝ e (sliceParam e u₀ u)) ((fderiv ℝ e.symm (u₀ + u, 0)) (v, 0)) = (v, 0) :=
        DFunLike.congr_fun he_comp_symm (v, 0)
      rw [hψ_diff.fderiv, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply]
      exact congrArg Prod.snd h1
  have hright_tan : ∀ t ∈ tangentSubspace M (sliceParam e u₀ u),
      (fderiv ℝ (sliceParam e u₀) u) ((fderiv ℝ (sliceCoord e u₀) (sliceParam e u₀ u)) t) = t :=
    fun t ht ↦ by
      rw [htan_eq] at ht
      obtain ⟨v, rfl⟩ := ht
      have h1 : (fderiv ℝ (sliceCoord e u₀) (sliceParam e u₀ u))
          ((fderiv ℝ (sliceParam e u₀) u) v) = v := DFunLike.congr_fun hcomp_id v
      change (fderiv ℝ (sliceParam e u₀) u)
        ((fderiv ℝ (sliceCoord e u₀) (sliceParam e u₀ u))
          ((fderiv ℝ (sliceParam e u₀) u) v)) = (fderiv ℝ (sliceParam e u₀) u) v
      rw [h1]
  exact ⟨hq_M, hq_src, hinv_val, hcomp_id, htan_eq, hright_tan⟩

/-- Step 1 & 2 of the uniform local graph construction: extracts a slice chart `e` at `q₀ ∈ M`
together with uniform radii `r, r' > 0` and bounds `C₀, M_ψ, M_inv > 0` controlling
`sliceParam e u₀` and `sliceCoord e u₀` on `Metric.ball 0 r` and `Metric.ball q₀ r'`. -/
private lemma exists_local_graph_chart_data {n d : ℕ} {α : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM : IsC1AlphaSubmanifold α d M)
    {q₀ : EuclideanSpace ℝ (Fin n)} (hq₀ : q₀ ∈ M) :
    ∃ (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))))
      (u₀ : EuclideanSpace ℝ (Fin d))
      (C₀ M_ψ M_inv r r' : ℝ),
      (∀ z ∈ e.source, z ∈ M ↔ (e z).2 = 0) ∧
      ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target ∧
      0 < C₀ ∧ 0 < M_ψ ∧ 0 < M_inv ∧ 0 < r ∧ 0 < r' ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
        (u₀ + x, (0 : EuclideanSpace ℝ (Fin (n - d)))) ∈ e.target) ∧
      ContDiffOn ℝ 1 (sliceParam e u₀) (Metric.ball 0 r) ∧
      ContDiffOn ℝ 1 (sliceCoord e u₀) e.source ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
        ‖fderiv ℝ (sliceParam e u₀) x‖ ≤ M_ψ) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
        ‖fderiv ℝ (sliceCoord e u₀) (sliceParam e u₀ x)‖ ≤ M_inv) ∧
      (∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
        ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
          ‖(fderiv ℝ (sliceCoord e u₀) (sliceParam e u₀ u)).comp
            (((tangentSubspace M (sliceParam e u₀ u)).starProjection).comp
              (fderiv ℝ (sliceParam e u₀) x)) -
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ 1 / 2) ∧
      IsHolderOnWith C₀ α (fderiv ℝ (sliceParam e u₀)) (Metric.ball 0 r) ∧
      Metric.ball q₀ r' ⊆ e.source ∧
      (∀ z ∈ Metric.ball q₀ r', sliceCoord e u₀ z ∈ Metric.ball 0 (r / 16)) ∧
      M_inv * r' < r / 16 := by
  classical
  obtain ⟨_, hcharts⟩ := isC1AlphaSubmanifold_iff.mp hM
  obtain ⟨e, hq₀_src, hslice, hdiffeo⟩ := hcharts q₀ hq₀
  obtain ⟨he_c1a, hesymm_c1a⟩ := isC1AlphaDiffeoOn_iff.mp hdiffeo
  obtain ⟨he_cd, _⟩ := isC1AlphaOn_iff.mp he_c1a
  obtain ⟨hesymm_cd, hesymm_loc⟩ := isC1AlphaOn_iff.mp hesymm_c1a
  set u₀ : EuclideanSpace ℝ (Fin d) := (e q₀).1
  have hq₀_snd : (e q₀).2 = 0 := (hslice q₀ hq₀_src).mp hq₀
  have hu₀_tgt : (u₀, (0 : EuclideanSpace ℝ (Fin (n - d)))) ∈ e.target := by
    have : (u₀, (0 : EuclideanSpace ℝ (Fin (n - d)))) = e q₀ := Prod.ext rfl hq₀_snd.symm
    rw [this]; exact e.map_source hq₀_src
  let ι : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d)) := fun x ↦ (u₀ + x, 0)
  have hψ0 : sliceParam e u₀ 0 = q₀ := by
    simp only [sliceParam, add_zero]
    rw [show (u₀, (0 : EuclideanSpace ℝ (Fin (n - d)))) = e q₀ from Prod.ext rfl hq₀_snd.symm]
    exact e.left_inv hq₀_src
  have hψinv0 : sliceCoord e u₀ q₀ = 0 := by simp [sliceCoord, u₀]
  have hι_cont : Continuous ι := by fun_prop
  have hι_cd : ContDiff ℝ 1 ι := (contDiff_const.add contDiff_id).prodMk contDiff_const
  obtain ⟨V₀, hV₀_nhds, _, hV₀_hold⟩ :=
    (isLocallyHolderOn_iff.mp hesymm_loc) (u₀, 0) hu₀_tgt
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := isHolderOn_iff.mp hV₀_hold
  have hι_pre : ι ⁻¹' V₀ ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin d)) :=
    hι_cont.continuousAt.preimage_mem_nhds (by simpa [ι] using hV₀_nhds)
  have hι_tgt : ι ⁻¹' e.target ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin d)) :=
    hι_cont.continuousAt.preimage_mem_nhds (by simpa [ι] using e.open_target.mem_nhds hu₀_tgt)
  obtain ⟨r_a, hr_a_pos, hr_a_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hι_pre hι_tgt)
  have hψ_cd_a : ContDiffOn ℝ 1 (sliceParam e u₀) (Metric.ball 0 r_a) :=
    hesymm_cd.comp hι_cd.contDiffOn fun x hx ↦ (hr_a_sub hx).2
  have hψ_fderiv_eq : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_a,
      fderiv ℝ (sliceParam e u₀) x = (fderiv ℝ e.symm (ι x)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin (n - d)))) := fun x hx ↦ by
    have hs := (hesymm_cd.differentiableOn one_ne_zero).differentiableAt
      (e.open_target.mem_nhds (hr_a_sub hx).2)
    have hιd : HasFDerivAt ι
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin (n - d)))) x :=
      ((hasFDerivAt_id x).const_add u₀).prodMk (hasFDerivAt_const 0 x)
    exact (hs.hasFDerivAt.comp x hιd).fderiv
  have hψ_cont_fd : ContinuousOn (fderiv ℝ (sliceParam e u₀)) (Metric.ball 0 r_a) :=
    hψ_cd_a.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  have hψinv_cd : ContDiffOn ℝ 1 (sliceCoord e u₀) e.source :=
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin (n - d)))).contDiff.contDiffOn.comp he_cd (Set.mapsTo_univ _ _)).sub
      contDiffOn_const
  have hψinv_cont_fd :
      ContinuousOn (fun x ↦ fderiv ℝ (sliceCoord e u₀) (sliceParam e u₀ x)) (Metric.ball 0 r_a) :=
    (hψinv_cd.continuousOn_fderiv_of_isOpen e.open_source le_rfl).comp hψ_cd_a.continuousOn
      fun x hx ↦ e.map_target (hr_a_sub hx).2
  set M_ψ : ℝ := ‖fderiv ℝ (sliceParam e u₀) 0‖ + 1
  set M_inv : ℝ := ‖fderiv ℝ (sliceCoord e u₀) q₀‖ + 1
  have hM_ψ_pos : 0 < M_ψ := by positivity
  have hM_inv_pos : 0 < M_inv := by positivity
  have h0mem : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_a ∈
      𝓝 (0 : EuclideanSpace ℝ (Fin d)) := Metric.ball_mem_nhds 0 hr_a_pos
  have hbd_ψ : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin d)),
      ‖fderiv ℝ (sliceParam e u₀) x‖ ≤ M_ψ :=
    ((continuous_norm.continuousAt.comp (hψ_cont_fd.continuousAt h0mem)).eventually
      (gt_mem_nhds (by simp [M_ψ]))).mono fun _ h ↦ h.le
  have hbd_inv : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin d)),
      ‖fderiv ℝ (sliceCoord e u₀) (sliceParam e u₀ x)‖ ≤ M_inv :=
    ((continuous_norm.continuousAt.comp (hψinv_cont_fd.continuousAt h0mem)).eventually
      (gt_mem_nhds (by simp [M_inv, hψ0]))).mono fun _ h ↦ h.le
  have hproj_cont : ContinuousAt
      (fun u : EuclideanSpace ℝ (Fin d) ↦
        (tangentSubspace M (sliceParam e u₀ u)).starProjection) 0 := by
    have hinj : ∀ᶠ u in 𝓝 (0 : EuclideanSpace ℝ (Fin d)),
        Function.Injective (fderiv ℝ (sliceParam e u₀) u) := by
      filter_upwards [h0mem] with u hu
      have hid := (slice_chart_tangent_and_deriv hslice he_cd hesymm_cd (hr_a_sub hu).2).2.2.2.1
      intro v₁ v₂ hv
      have h1 := DFunLike.congr_fun hid v₁
      have h2 := DFunLike.congr_fun hid v₂
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, hv, h2]
    have hcont_range := continuousAt_starProjection_range
      (hψ_cont_fd.continuousAt h0mem) hinj
    refine hcont_range.congr ?_
    filter_upwards [h0mem] with u hu
    rw [(slice_chart_tangent_and_deriv hslice he_cd hesymm_cd (hr_a_sub hu).2).2.2.2.2.1]
  let D : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun p ↦ (fderiv ℝ (sliceCoord e u₀) (sliceParam e u₀ p.1)).comp
      (((tangentSubspace M (sliceParam e u₀ p.1)).starProjection).comp
        (fderiv ℝ (sliceParam e u₀) p.2)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  have hD_cont : ContinuousAt D (0, 0) := by
    have h1 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (sliceCoord e u₀) (sliceParam e u₀ p.1)) (0, 0) :=
      ContinuousAt.comp (g := fun x ↦ fderiv ℝ (sliceCoord e u₀) (sliceParam e u₀ x))
        (hψinv_cont_fd.continuousAt h0mem) continuousAt_fst
    have h2 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (tangentSubspace M (sliceParam e u₀ p.1)).starProjection) (0, 0) :=
      ContinuousAt.comp (g := fun u ↦ (tangentSubspace M (sliceParam e u₀ u)).starProjection)
        hproj_cont continuousAt_fst
    have h3 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (sliceParam e u₀) p.2) (0, 0) :=
      ContinuousAt.comp (g := fderiv ℝ (sliceParam e u₀))
        (hψ_cont_fd.continuousAt h0mem) continuousAt_snd
    exact (h1.clm_comp (h2.clm_comp h3)).sub continuousAt_const
  have hD_zero : D (0, 0) = 0 := by
    have hdata := slice_chart_tangent_and_deriv hslice he_cd hesymm_cd
      (hr_a_sub (Metric.mem_ball_self hr_a_pos)).2
    have hP : ((tangentSubspace M (sliceParam e u₀ 0)).starProjection).comp
        (fderiv ℝ (sliceParam e u₀) 0) = fderiv ℝ (sliceParam e u₀) 0 := by
      ext v : 1
      have hmem : (fderiv ℝ (sliceParam e u₀) 0) v ∈ tangentSubspace M (sliceParam e u₀ 0) := by
        rw [hdata.2.2.2.2.1]; exact ⟨v, rfl⟩
      exact Submodule.starProjection_eq_self_iff.mpr hmem
    rw [show D (0, 0) = (fderiv ℝ (sliceCoord e u₀) (sliceParam e u₀ 0)).comp
      (((tangentSubspace M (sliceParam e u₀ 0)).starProjection).comp
        (fderiv ℝ (sliceParam e u₀) 0)) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) from rfl,
      hP, hdata.2.2.2.1, sub_self]
  have hD_half : ∀ᶠ p in 𝓝 ((0, 0) : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      ‖D p‖ ≤ 1 / 2 := by
    have h0 : ‖D (0, 0)‖ < 1 / 2 := by rw [hD_zero, norm_zero]; norm_num
    exact ((continuous_norm.continuousAt.comp hD_cont).eventually (gt_mem_nhds h0)).mono
      fun _ h ↦ h.le
  obtain ⟨r₁, hr₁_pos, hr₁_D⟩ := Metric.mem_nhds_iff.mp hD_half
  obtain ⟨r₂, hr₂_pos, hr₂_bd⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem h0mem hbd_ψ) hbd_inv)
  set r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  have hr_sub_a : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r ⊆ Metric.ball 0 r_a :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans (hr₂_bd.trans fun _ h ↦ h.1.1)
  have hr_bd_ψ : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      ‖fderiv ℝ (sliceParam e u₀) x‖ ≤ M_ψ :=
    fun x hx ↦ (hr₂_bd (Metric.ball_subset_ball (min_le_right _ _) hx)).1.2
  have hr_bd_inv : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      ‖fderiv ℝ (sliceCoord e u₀) (sliceParam e u₀ x)‖ ≤ M_inv :=
    fun x hx ↦ (hr₂_bd (Metric.ball_subset_ball (min_le_right _ _) hx)).2
  have hr_D : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, ‖D (u, x)‖ ≤ 1 / 2 := fun u hu x hx ↦ by
    apply hr₁_D
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt ((Metric.mem_ball.mp hu).trans_le (min_le_left _ _))
      ((Metric.mem_ball.mp hx).trans_le (min_le_left _ _))
  have hψ_hold : IsHolderOnWith C₀ α (fderiv ℝ (sliceParam e u₀)) (Metric.ball 0 r) := by
    rw [isHolderOnWith_iff]
    refine ⟨hC₀_pos.le, fun x hx y hy ↦ ?_⟩
    rw [hψ_fderiv_eq x (hr_sub_a hx), hψ_fderiv_eq y (hr_sub_a hy), ← ContinuousLinearMap.sub_comp]
    have hinl : ‖ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin (n - d)))‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      simp [Prod.norm_def]
    have hnorm_ι : ‖ι x - ι y‖ = ‖x - y‖ := by simp [ι, Prod.norm_def]
    calc ‖(fderiv ℝ e.symm (ι x) - fderiv ℝ e.symm (ι y)).comp
            (ContinuousLinearMap.inl ℝ _ _)‖
        ≤ ‖fderiv ℝ e.symm (ι x) - fderiv ℝ e.symm (ι y)‖ *
            ‖ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d))
              (EuclideanSpace ℝ (Fin (n - d)))‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (C₀ * ‖ι x - ι y‖ ^ α) * 1 :=
          mul_le_mul (hC₀ (ι x) (hr_a_sub (hr_sub_a hx)).1 (ι y) (hr_a_sub (hr_sub_a hy)).1)
            hinl (norm_nonneg _) (by positivity)
      _ = C₀ * ‖x - y‖ ^ α := by rw [mul_one, hnorm_ι]
  have hψinv_cont0 : ContinuousAt (sliceCoord e u₀) q₀ :=
    hψinv_cd.continuousOn.continuousAt (e.open_source.mem_nhds hq₀_src)
  have hpre_r16 : sliceCoord e u₀ ⁻¹' Metric.ball 0 (r / 16) ∈ 𝓝 q₀ :=
    hψinv_cont0.preimage_mem_nhds (by rw [hψinv0]; exact Metric.ball_mem_nhds 0 (by positivity))
  obtain ⟨r_b, hr_b_pos, hr_b_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (e.open_source.mem_nhds hq₀_src) hpre_r16)
  set r' : ℝ := min r_b (r / (16 * (M_inv + 1)))
  have hr'_pos : 0 < r' := lt_min hr_b_pos (by positivity)
  have hr'_src : Metric.ball q₀ r' ⊆ e.source :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans (hr_b_sub.trans fun _ h ↦ h.1)
  have hr'_inv : ∀ z ∈ Metric.ball q₀ r', sliceCoord e u₀ z ∈ Metric.ball 0 (r / 16) :=
    fun z hz ↦ (hr_b_sub (Metric.ball_subset_ball (min_le_left _ _) hz)).2
  have hMinv_r' : M_inv * r' < r / 16 := by
    have h1 : r' ≤ r / (16 * (M_inv + 1)) := min_le_right _ _
    have h2 : M_inv * r' ≤ M_inv * (r / (16 * (M_inv + 1))) :=
      mul_le_mul_of_nonneg_left h1 hM_inv_pos.le
    have h3 : M_inv * (r / (16 * (M_inv + 1))) < r / 16 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact h2.trans_lt h3
  exact ⟨e, u₀, C₀, M_ψ, M_inv, r, r', hslice, he_cd, hesymm_cd,
    hC₀_pos, hM_ψ_pos, hM_inv_pos, hr_pos, hr'_pos,
    fun x hx ↦ (hr_a_sub (hr_sub_a hx)).2,
    hψ_cd_a.mono hr_sub_a, hψinv_cd, hr_bd_ψ, hr_bd_inv, hr_D, hψ_hold,
    hr'_src, hr'_inv, hMinv_r'⟩

/-- Step 3a of the uniform local graph construction: constructs the local $C^{1,\alpha}$
coordinate diffeomorphism `e_q` on `Metric.ball 0 (r / 2)` linearizing the tangential projection
at `q`. -/
private lemma exists_local_graph_diffeo_at_point {n d : ℕ} {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {M : Set (EuclideanSpace ℝ (Fin n))}
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d)))}
    {u₀ : EuclideanSpace ℝ (Fin d)} {C₀ M_inv r : ℝ}
    (hslice : ∀ z ∈ e.source, z ∈ M ↔ (e z).2 = 0)
    (he_cd : ContDiffOn ℝ 1 e e.source) (hesymm_cd : ContDiffOn ℝ 1 e.symm e.target)
    (hC₀_pos : 0 < C₀) (hM_inv_pos : 0 < M_inv) (hr_pos : 0 < r)
    (hr_tgt : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      (u₀ + x, (0 : EuclideanSpace ℝ (Fin (n - d)))) ∈ e.target)
    (hψ_cd : ContDiffOn ℝ 1 (sliceParam e u₀) (Metric.ball 0 r))
    (hr_bd_inv : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      ‖fderiv ℝ (sliceCoord e u₀) (sliceParam e u₀ x)‖ ≤ M_inv)
    (hr_D : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
        ‖(fderiv ℝ (sliceCoord e u₀) (sliceParam e u₀ u)).comp
          (((tangentSubspace M (sliceParam e u₀ u)).starProjection).comp
            (fderiv ℝ (sliceParam e u₀) x)) -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ 1 / 2)
    (hψ_hold : IsHolderOnWith C₀ α (fderiv ℝ (sliceParam e u₀)) (Metric.ball 0 r))
    {q : EuclideanSpace ℝ (Fin n)} (hqM : q ∈ M) (hq_src : q ∈ e.source)
    (huq_16 : sliceCoord e u₀ q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / 16)) :
    let f_q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ (fderiv ℝ (sliceCoord e u₀) q)
        ((tangentSubspace M q).starProjection (sliceParam e u₀ x - q))
    ∃ (e_q : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))),
      e_q.source = Metric.ball 0 (r / 2) ∧
      (e_q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = f_q ∧
      ContDiffOn ℝ 1 e_q.symm e_q.target ∧
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / 16) ⊆ e_q.target ∧
      fderiv ℝ e_q.symm (e_q (sliceCoord e u₀ q)) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / 2),
        ‖fderiv ℝ e_q.symm (e_q x)‖ ≤ 2) ∧
      IsHolderOnWith ((2 : ℝ) ^ (2 + α) * (M_inv * C₀)) α (fderiv ℝ e_q.symm) e_q.target ∧
      (∀ x₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
        ∀ x₂ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
          ‖x₁ - x₂‖ ≤ 2 * ‖f_q x₁ - f_q x₂‖) := by
  classical
  intro f_q
  let C_inv : ℝ := (2 : ℝ) ^ (2 + α) * (M_inv * C₀)
  set u_q : EuclideanSpace ℝ (Fin d) := sliceCoord e u₀ q
  have huq_r : u_q ∈ Metric.ball 0 r := Metric.ball_subset_ball (by linarith) huq_16
  have hψ_uq : sliceParam e u₀ u_q = q := by
    have hsnd : (e q).2 = 0 := (hslice q hq_src).mp hqM
    have hpair : (u₀ + u_q, (0 : EuclideanSpace ℝ (Fin (n - d)))) = e q :=
      Prod.ext (by simp [u_q, sliceCoord]) hsnd.symm
    simp only [sliceParam, hpair]
    exact e.left_inv hq_src
  have hq_data := slice_chart_tangent_and_deriv hslice he_cd hesymm_cd (hr_tgt u_q huq_r)
  rw [hψ_uq] at hq_data
  have hnorm_inv_q : ‖fderiv ℝ (sliceCoord e u₀) q‖ ≤ M_inv := by
    simpa [hψ_uq] using hr_bd_inv u_q huq_r
  let P_T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (tangentSubspace M q).starProjection
  let φ_q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ f_q x - x
  have hfq_uq : f_q u_q = 0 := by simp [f_q, hψ_uq]
  have hfq_cd : ContDiffOn ℝ 1 f_q (Metric.ball 0 r) := by
    have hlin : ContDiff ℝ 1 ((fderiv ℝ (sliceCoord e u₀) q).comp P_T) :=
      ContinuousLinearMap.contDiff _
    exact hlin.contDiffOn.comp (hψ_cd.sub contDiffOn_const) (Set.mapsTo_univ _ _)
  have hfq_fderiv : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      fderiv ℝ f_q x = (fderiv ℝ (sliceCoord e u₀) q).comp
        (P_T.comp (fderiv ℝ (sliceParam e u₀) x)) := fun x hx ↦ by
    have hψd : HasFDerivAt (sliceParam e u₀) (fderiv ℝ (sliceParam e u₀) x) x :=
      ((hψ_cd.differentiableOn one_ne_zero).differentiableAt
        (Metric.isOpen_ball.mem_nhds hx)).hasFDerivAt
    have h1 : HasFDerivAt f_q
        (((fderiv ℝ (sliceCoord e u₀) q).comp P_T).comp (fderiv ℝ (sliceParam e u₀) x)) x :=
      ((fderiv ℝ (sliceCoord e u₀) q).comp P_T).hasFDerivAt.comp x (hψd.sub_const q)
    simpa [ContinuousLinearMap.comp_assoc] using h1.fderiv
  have hfq_D : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      ‖fderiv ℝ f_q x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ 1 / 2 :=
    fun x hx ↦ by
      rw [hfq_fderiv x hx]
      simpa [P_T, hψ_uq] using hr_D u_q huq_r x hx
  have hfq_id_uq : fderiv ℝ f_q u_q = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [hfq_fderiv u_q huq_r]
    have hP : P_T.comp (fderiv ℝ (sliceParam e u₀) u_q) = fderiv ℝ (sliceParam e u₀) u_q := by
      ext v : 1
      have hv : (fderiv ℝ (sliceParam e u₀) u_q) v ∈ tangentSubspace M q := by
        rw [hq_data.2.2.2.2.1]; exact ⟨v, rfl⟩
      exact Submodule.starProjection_eq_self_iff.mpr hv
    rw [hP, hq_data.2.2.2.1]
  have hφ_lip : ∀ x₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      ∀ x₂ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      ‖φ_q x₁ - φ_q x₂‖ ≤ (1 / 2 : ℝ) * ‖x₁ - x₂‖ := fun x₁ hx₁ x₂ hx₂ ↦ by
    have hdiff : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, DifferentiableAt ℝ φ_q x :=
      fun x hx ↦ ((hfq_cd.differentiableOn one_ne_zero).differentiableAt
        (Metric.isOpen_ball.mem_nhds hx)).sub differentiableAt_id
    have hnorm : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, ‖fderiv ℝ φ_q x‖ ≤ 1 / 2 :=
      fun x hx ↦ by
        have hf1 := ((hfq_cd.differentiableOn one_ne_zero).differentiableAt
          (Metric.isOpen_ball.mem_nhds hx)).hasFDerivAt
        have hsub : HasFDerivAt φ_q
            (fderiv ℝ f_q x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
          hf1.sub (hasFDerivAt_id x)
        exact (congrArg norm hsub.fderiv).trans_le (hfq_D x hx)
    exact (convex_ball 0 r).norm_image_sub_le_of_norm_fderiv_le hdiff hnorm hx₂ hx₁
  have hfq_exp : ∀ x₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      ∀ x₂ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      ‖x₁ - x₂‖ ≤ 2 * ‖f_q x₁ - f_q x₂‖ := fun x₁ hx₁ x₂ hx₂ ↦ by
    have h1 := hφ_lip x₁ hx₁ x₂ hx₂
    have h2 : ‖x₁ - x₂‖ - ‖f_q x₁ - f_q x₂‖ ≤ ‖(f_q x₁ - f_q x₂) - (x₁ - x₂)‖ := by
      rw [norm_sub_rev (f_q x₁ - f_q x₂) (x₁ - x₂)]
      exact (le_abs_self _).trans (abs_norm_sub_norm_le (x₁ - x₂) (f_q x₁ - f_q x₂))
    have h3 : (f_q x₁ - f_q x₂) - (x₁ - x₂) = φ_q x₁ - φ_q x₂ := by simp only [φ_q]; abel
    rw [h3] at h2
    linarith
  set W : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (r / 2)
  have hW_sub_r : W ⊆ Metric.ball 0 r := Metric.ball_subset_ball (by linarith)
  have hfq_inj : Set.InjOn f_q W := fun x₁ hx₁ x₂ hx₂ hfeq ↦ by
    have hle := hfq_exp x₁ (hW_sub_r hx₁) x₂ (hW_sub_r hx₂)
    rw [hfeq, sub_self, norm_zero, mul_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  obtain ⟨e_q, heq_src, heq_tgt, heq_coe, heq_cd, heq_symm_cd⟩ :=
    exists_c1_diffeo_on_open Metric.isOpen_ball (hfq_cd.mono hW_sub_r) hfq_inj fun x hx ↦ by
      obtain ⟨L, hL, _⟩ := exists_cle_of_norm_sub_id_le_half (hfq_D x (hW_sub_r hx))
      exact ⟨L, hL⟩
  have hball_sub_tgt : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / 16) ⊆ e_q.target := by
    intro y hy
    rw [heq_tgt]
    let CB := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r / 2)
    have hCB_sub : CB ⊆ Metric.ball 0 r := fun x hx ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      have hx' : ‖x‖ ≤ r / 2 := by simpa [CB, Metric.mem_closedBall, dist_zero_right] using hx
      linarith
    have hT_maps : ∀ x ∈ CB, y - φ_q x ∈ W := fun x hx ↦ by
      have hx' : ‖x‖ ≤ r / 2 := by simpa [CB, Metric.mem_closedBall, dist_zero_right] using hx
      have hy' : ‖y‖ < r / 16 := by simpa [Metric.mem_ball, dist_zero_right] using hy
      have huq' : ‖u_q‖ < r / 16 := by simpa [Metric.mem_ball, dist_zero_right] using huq_16
      have hφ_uq : φ_q u_q = -u_q := by simp [φ_q, hfq_uq]
      have hφ_x : ‖φ_q x‖ ≤ ‖φ_q x - φ_q u_q‖ + ‖u_q‖ := by
        calc ‖φ_q x‖ = ‖(φ_q x - φ_q u_q) + φ_q u_q‖ := by abel_nf
          _ ≤ ‖φ_q x - φ_q u_q‖ + ‖φ_q u_q‖ := norm_add_le _ _
          _ = ‖φ_q x - φ_q u_q‖ + ‖u_q‖ := by rw [hφ_uq, norm_neg]
      have hdiff_le : ‖φ_q x - φ_q u_q‖ ≤ (1 / 2 : ℝ) * (‖x‖ + ‖u_q‖) := by
        calc ‖φ_q x - φ_q u_q‖ ≤ (1 / 2 : ℝ) * ‖x - u_q‖ := hφ_lip x (hCB_sub hx) u_q huq_r
          _ ≤ (1 / 2 : ℝ) * (‖x‖ + ‖u_q‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le x u_q) (by norm_num)
      rw [Metric.mem_ball, dist_zero_right]
      have htri : ‖y - φ_q x‖ ≤ ‖y‖ + ‖φ_q x‖ := norm_sub_le y (φ_q x)
      linarith
    let T : CB → CB := fun x ↦ ⟨y - φ_q x.1, Metric.ball_subset_closedBall (hT_maps x.1 x.2)⟩
    have hT_contr : ContractingWith (1 / 2 : ℝ≥0) T := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
      change dist (y - φ_q x₁.1) (y - φ_q x₂.1) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist x₁.1 x₂.1
      rw [dist_eq_norm, dist_eq_norm, show (y - φ_q x₁.1) - (y - φ_q x₂.1) = -(φ_q x₁.1 - φ_q x₂.1)
        by abel, norm_neg]
      simpa using hφ_lip x₁.1 (hCB_sub x₁.2) x₂.1 (hCB_sub x₂.2)
    have : CompleteSpace CB := Metric.isClosed_closedBall.completeSpace_coe
    have : Nonempty CB := ⟨⟨0, Metric.mem_closedBall_self (by positivity)⟩⟩
    let xstar : CB := hT_contr.fixedPoint T
    have hfix : y - φ_q xstar.1 = xstar.1 :=
      congrArg Subtype.val (hT_contr.fixedPoint_isFixedPt)
    refine ⟨xstar.1, hfix ▸ hT_maps xstar.1 xstar.2, ?_⟩
    calc f_q xstar.1 = xstar.1 + (f_q xstar.1 - xstar.1) := (add_sub_cancel _ _).symm
      _ = (y - φ_q xstar.1) + φ_q xstar.1 := by rw [hfix]
      _ = y := sub_add_cancel y (φ_q xstar.1)
  have heq_fderiv_symm_inv : ∀ x ∈ W,
      (fderiv ℝ e_q.symm (e_q x)).comp (fderiv ℝ e_q x) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := fun x hx ↦ by
    have hx' : x ∈ e_q.source := by rw [heq_src]; exact hx
    have hfe := ((heq_cd.differentiableOn one_ne_zero).differentiableAt
      (e_q.open_source.mem_nhds hx')).hasFDerivAt
    have hfs := ((heq_symm_cd.differentiableOn one_ne_zero).differentiableAt
      (e_q.open_target.mem_nhds (e_q.map_source hx'))).hasFDerivAt
    have hev : (e_q.symm ∘ e_q) =ᶠ[𝓝 x] id :=
      Filter.eventuallyEq_of_mem (e_q.open_source.mem_nhds hx') fun z hz ↦ e_q.left_inv hz
    exact ((hfs.comp x hfe).congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id x)
  have huq_W : u_q ∈ W := Metric.ball_subset_ball (by linarith) huq_16
  have heq_symm_uq : fderiv ℝ e_q.symm (e_q u_q) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    have h1 := heq_fderiv_symm_inv u_q huq_W
    rw [heq_coe, hfq_id_uq, ContinuousLinearMap.comp_id] at h1
    rw [heq_coe]
    exact h1
  have heq_symm_norm : ∀ x ∈ W, ‖fderiv ℝ e_q.symm (e_q x)‖ ≤ 2 := fun x hx ↦ by
    obtain ⟨L, hL, hLnorm⟩ := exists_cle_of_norm_sub_id_le_half (hfq_D x (hW_sub_r hx))
    have hinv := heq_fderiv_symm_inv x hx
    rw [heq_coe, ← hL] at hinv
    have hEq : fderiv ℝ e_q.symm (e_q x) = (L.symm : _ →L[ℝ] _) := by
      ext v : 1
      have h1 := DFunLike.congr_fun hinv (L.symm v)
      rw [heq_coe]
      simpa using h1
    rw [hEq]
    exact hLnorm
  have heq_symm_norm_rel : ∀ x ∈ W,
      ‖fderiv ℝ e_q.symm (e_q x)‖ ≤ 2 * ‖fderiv ℝ e_q.symm (e_q u_q)‖ := fun x hx ↦ by
    rw [heq_symm_uq]
    by_cases hsub : Subsingleton (EuclideanSpace ℝ (Fin d))
    · have h0 : fderiv ℝ e_q.symm (e_q x) = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero]; positivity
    · have : Nontrivial (EuclideanSpace ℝ (Fin d)) := not_subsingleton_iff_nontrivial.mp hsub
      rw [ContinuousLinearMap.norm_id, mul_one]
      exact heq_symm_norm x hx
  have heq_hold : IsHolderOnWith (M_inv * C₀) α (fderiv ℝ e_q) W := by
    rw [isHolderOnWith_iff]
    refine ⟨by positivity, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    rw [heq_coe, hfq_fderiv x₁ (hW_sub_r hx₁), hfq_fderiv x₂ (hW_sub_r hx₂),
      ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.comp_sub]
    have hPnorm : ‖P_T‖ ≤ 1 := (tangentSubspace M q).starProjection_norm_le
    have hH := (isHolderOnWith_iff.mp hψ_hold).2 x₁ (hW_sub_r hx₁) x₂ (hW_sub_r hx₂)
    calc ‖(fderiv ℝ (sliceCoord e u₀) q).comp
            (P_T.comp (fderiv ℝ (sliceParam e u₀) x₁ - fderiv ℝ (sliceParam e u₀) x₂))‖
        ≤ ‖fderiv ℝ (sliceCoord e u₀) q‖ *
            (‖P_T‖ * ‖fderiv ℝ (sliceParam e u₀) x₁ - fderiv ℝ (sliceParam e u₀) x₂‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ M_inv * (1 * (C₀ * ‖x₁ - x₂‖ ^ α)) := by gcongr
      _ = M_inv * C₀ * ‖x₁ - x₂‖ ^ α := by ring
  have heq_symm_hold_raw := lem_constant_holder_inversion_local_sharp heq_cd heq_symm_cd
    (convex_ball 0 (r / 2)) heq_src.symm.subset hα heq_hold heq_symm_norm_rel fun x hx ↦ by
      rw [heq_symm_uq, ContinuousLinearMap.id_comp, heq_coe]
      exact hfq_D x (hW_sub_r hx)
  have heq_symm_hold : IsHolderOnWith C_inv α (fderiv ℝ e_q.symm) e_q.target := by
    have hconst : (2 : ℝ) ^ (2 + α) * ‖fderiv ℝ e_q.symm (e_q u_q)‖ ^ (2 + α) * (M_inv * C₀) ≤
        C_inv := by
      have hid_le : ‖fderiv ℝ e_q.symm (e_q u_q)‖ ≤ 1 := by
        rw [heq_symm_uq]
        exact ContinuousLinearMap.norm_id_le
      have hpow : ‖fderiv ℝ e_q.symm (e_q u_q)‖ ^ (2 + α) ≤ 1 :=
        (Real.rpow_le_rpow (norm_nonneg _) hid_le (by linarith [hα.1])).trans_eq (Real.one_rpow _)
      have h1 : (2 : ℝ) ^ (2 + α) * ‖fderiv ℝ e_q.symm (e_q u_q)‖ ^ (2 + α) * (M_inv * C₀) ≤
          (2 : ℝ) ^ (2 + α) * 1 * (M_inv * C₀) := by gcongr
      simpa [C_inv] using h1
    have htgt_eq : e_q '' W = e_q.target := by rw [heq_tgt, heq_coe]
    exact (htgt_eq ▸ heq_symm_hold_raw).mono Set.Subset.rfl hconst
  exact ⟨e_q, heq_src, heq_coe, heq_symm_cd, hball_sub_tgt, heq_symm_uq, heq_symm_norm,
    heq_symm_hold, hfq_exp⟩

/-- Step 3b of the uniform local graph construction: constructs the local graph
`h_q : T_q M → N_q M` on `V_q` at a fixed point `q ∈ M ∩ Metric.ball q₀ (r' / 2)` from the
uniform chart data. -/
private lemma exists_local_graph_at_point {n d : ℕ} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {M : Set (EuclideanSpace ℝ (Fin n))} {q₀ : EuclideanSpace ℝ (Fin n)}
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d)))}
    {u₀ : EuclideanSpace ℝ (Fin d)} {C₀ M_ψ M_inv r r' : ℝ}
    (hslice : ∀ z ∈ e.source, z ∈ M ↔ (e z).2 = 0)
    (he_cd : ContDiffOn ℝ 1 e e.source) (hesymm_cd : ContDiffOn ℝ 1 e.symm e.target)
    (hC₀_pos : 0 < C₀) (hM_ψ_pos : 0 < M_ψ) (hM_inv_pos : 0 < M_inv)
    (hr_pos : 0 < r) (hr'_pos : 0 < r')
    (hr_tgt : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      (u₀ + x, (0 : EuclideanSpace ℝ (Fin (n - d)))) ∈ e.target)
    (hψ_cd : ContDiffOn ℝ 1 (sliceParam e u₀) (Metric.ball 0 r))
    (hr_bd_ψ : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      ‖fderiv ℝ (sliceParam e u₀) x‖ ≤ M_ψ)
    (hr_bd_inv : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      ‖fderiv ℝ (sliceCoord e u₀) (sliceParam e u₀ x)‖ ≤ M_inv)
    (hr_D : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
        ‖(fderiv ℝ (sliceCoord e u₀) (sliceParam e u₀ u)).comp
          (((tangentSubspace M (sliceParam e u₀ u)).starProjection).comp
            (fderiv ℝ (sliceParam e u₀) x)) -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ 1 / 2)
    (hψ_hold : IsHolderOnWith C₀ α (fderiv ℝ (sliceParam e u₀)) (Metric.ball 0 r))
    (hr'_src : Metric.ball q₀ r' ⊆ e.source)
    (hr'_inv : ∀ z ∈ Metric.ball q₀ r', sliceCoord e u₀ z ∈ Metric.ball 0 (r / 16))
    (hMinv_r' : M_inv * r' < r / 16)
    {q : EuclideanSpace ℝ (Fin n)} (hqM : q ∈ M) (hqU : q ∈ Metric.ball q₀ (r' / 2)) :
    let C_inv : ℝ := (2 : ℝ) ^ (2 + α) * (M_inv * C₀)
    let K : ℝ := (2 * C₀ * (2 * M_inv) ^ α + M_ψ * C_inv * M_inv ^ α) * M_inv + 1
    ∃ (V_q : Set (tangentSubspace M q))
      (h_q : tangentSubspace M q → normalSubspace M q),
      IsOpen V_q ∧ (0 : tangentSubspace M q) ∈ V_q ∧
      V_q ⊆ Metric.ball (0 : tangentSubspace M q) r' ∧
      h_q 0 = 0 ∧ fderiv ℝ h_q 0 = 0 ∧
      IsC1AlphaOn α h_q (Metric.ball (0 : tangentSubspace M q) r') ∧
      IsHolderOnWith K α (fderiv ℝ h_q) (Metric.ball (0 : tangentSubspace M q) r') ∧
      M ∩ Metric.ball q₀ (r' / 2) =
        (fun x : tangentSubspace M q ↦ q + (x : EuclideanSpace ℝ (Fin n)) +
          (h_q x : EuclideanSpace ℝ (Fin n))) '' V_q ∧
      ∀ q₂ ∈ M ∩ Metric.ball q (r' / 2),
        (normalSubspace M q).orthogonalProjectionOnto (q₂ - q) =
          h_q ((tangentSubspace M q).orthogonalProjectionOnto (q₂ - q)) := by
  classical
  intro C_inv K
  have hK_pos : 0 < K := by positivity
  have hq_r' : q ∈ Metric.ball q₀ r' := Metric.ball_subset_ball (by linarith) hqU
  have hq_src : q ∈ e.source := hr'_src hq_r'
  set u_q : EuclideanSpace ℝ (Fin d) := sliceCoord e u₀ q
  have huq_16 : u_q ∈ Metric.ball 0 (r / 16) := hr'_inv q hq_r'
  have huq_r : u_q ∈ Metric.ball 0 r := Metric.ball_subset_ball (by linarith) huq_16
  have hψ_uq : sliceParam e u₀ u_q = q := by
    have hsnd : (e q).2 = 0 := (hslice q hq_src).mp hqM
    have hpair : (u₀ + u_q, (0 : EuclideanSpace ℝ (Fin (n - d)))) = e q :=
      Prod.ext (by simp [u_q, sliceCoord]) hsnd.symm
    simp only [sliceParam, hpair]
    exact e.left_inv hq_src
  have hq_data := slice_chart_tangent_and_deriv hslice he_cd hesymm_cd (hr_tgt u_q huq_r)
  rw [hψ_uq] at hq_data
  have hnorm_inv_q : ‖fderiv ℝ (sliceCoord e u₀) q‖ ≤ M_inv := by
    simpa [hψ_uq] using hr_bd_inv u_q huq_r
  let P_T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (tangentSubspace M q).starProjection
  let f_q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (fderiv ℝ (sliceCoord e u₀) q) (P_T (sliceParam e u₀ x - q))
  have hfq_uq : f_q u_q = 0 := by simp [f_q, hψ_uq]
  set W : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (r / 2)
  have hW_sub_r : W ⊆ Metric.ball 0 r := Metric.ball_subset_ball (by linarith)
  have huq_W : u_q ∈ W := Metric.ball_subset_ball (by linarith) huq_16
  obtain ⟨e_q, heq_src, heq_coe, heq_symm_cd, hball_sub_tgt, heq_symm_uq, heq_symm_norm,
    heq_symm_hold, hfq_exp⟩ :=
    exists_local_graph_diffeo_at_point hα hslice he_cd hesymm_cd hC₀_pos hM_inv_pos hr_pos hr_tgt
      hψ_cd hr_bd_inv hr_D hψ_hold hqM hq_src huq_16
  let L_q : tangentSubspace M q →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (fderiv ℝ (sliceCoord e u₀) q).comp (tangentSubspace M q).subtypeL
  have hLq_norm : ‖L_q‖ ≤ M_inv := by
    calc ‖L_q‖ ≤ ‖fderiv ℝ (sliceCoord e u₀) q‖ * ‖(tangentSubspace M q).subtypeL‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M_inv * 1 := mul_le_mul hnorm_inv_q (Submodule.norm_subtypeL_le _)
          (norm_nonneg _) hM_inv_pos.le
      _ = M_inv := mul_one M_inv
  set B_q : Set (tangentSubspace M q) := Metric.ball 0 r'
  have hLq_maps : Set.MapsTo L_q B_q (Metric.ball 0 (r / 16)) := fun v hv ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hv ⊢
    calc ‖L_q v‖ ≤ ‖L_q‖ * ‖v‖ := ContinuousLinearMap.le_opNorm L_q v
      _ ≤ M_inv * ‖v‖ := mul_le_mul_of_nonneg_right hLq_norm (norm_nonneg v)
      _ < M_inv * r' := mul_lt_mul_of_pos_left hv hM_inv_pos
      _ < r / 16 := hMinv_r'
  let g_q : tangentSubspace M q → EuclideanSpace ℝ (Fin n) :=
    fun v ↦ sliceParam e u₀ (e_q.symm (L_q v))
  let h_q : tangentSubspace M q → normalSubspace M q :=
    fun v ↦ (normalSubspace M q).orthogonalProjectionOnto (g_q v - q)
  have hgq_mem_W : ∀ v ∈ B_q, e_q.symm (L_q v) ∈ W := fun v hv ↦ by
    change e_q.symm (L_q v) ∈ Metric.ball 0 (r / 2)
    rw [← heq_src]
    exact e_q.map_target (hball_sub_tgt (hLq_maps hv))
  have hgq_mem_M : ∀ v ∈ B_q, g_q v ∈ M := fun v hv ↦
    (slice_chart_tangent_and_deriv hslice he_cd hesymm_cd
      (hr_tgt _ (hW_sub_r (hgq_mem_W v hv)))).1
  have hgq_0 : g_q 0 = q := by
    have h0 : e_q.symm 0 = u_q := by
      have : e_q u_q = 0 := by rw [heq_coe]; exact hfq_uq
      rw [← this]
      exact e_q.left_inv (by rw [heq_src]; exact huq_W)
    simp only [g_q, map_zero, h0, hψ_uq]
  have hhq_0 : h_q 0 = 0 := by simp [h_q, hgq_0]
  have hgq_projT : ∀ v ∈ B_q, P_T (g_q v - q) = (v : EuclideanSpace ℝ (Fin n)) := fun v hv ↦ by
    set x := e_q.symm (L_q v)
    have hfqx : f_q x = L_q v :=
      (congrFun heq_coe x).symm.trans (e_q.right_inv (hball_sub_tgt (hLq_maps hv)))
    have htan1 : P_T (g_q v - q) ∈ tangentSubspace M q := Submodule.starProjection_apply_mem _ _
    have h1 := hq_data.2.2.2.2.2 (P_T (g_q v - q)) htan1
    have h2 := hq_data.2.2.2.2.2 (v : EuclideanSpace ℝ (Fin n)) v.2
    have h3 : (fderiv ℝ (sliceCoord e u₀) q) (P_T (g_q v - q)) =
        (fderiv ℝ (sliceCoord e u₀) q) (v : EuclideanSpace ℝ (Fin n)) := hfqx
    rw [← h1, h3, h2]
  have hgq_decomp : ∀ v ∈ B_q,
      g_q v = q + (v : EuclideanSpace ℝ (Fin n)) + (h_q v : EuclideanSpace ℝ (Fin n)) :=
    fun v hv ↦ by
      have hadd := Submodule.starProjection_add_starProjection_orthogonal (g_q v - q)
        (K := tangentSubspace M q)
      have hN : ((h_q v : normalSubspace M q) : EuclideanSpace ℝ (Fin n)) =
          (tangentSubspace M q)ᗮ.starProjection (g_q v - q) := by
        change (normalSubspace M q).starProjection (g_q v - q) = _
        rw [normalSubspace_def]
      rw [← hN, hgq_projT v hv] at hadd
      calc g_q v = q + (g_q v - q) := by abel
        _ = q + ((v : EuclideanSpace ℝ (Fin n)) + (h_q v : EuclideanSpace ℝ (Fin n))) := by
            rw [← hadd]
        _ = q + (v : EuclideanSpace ℝ (Fin n)) + (h_q v : EuclideanSpace ℝ (Fin n)) := by abel
  have hgq_cd : ContDiffOn ℝ 1 g_q B_q := by
    have hcomp1 : ContDiffOn ℝ 1 (e_q.symm ∘ L_q) B_q :=
      heq_symm_cd.comp L_q.contDiff.contDiffOn (hLq_maps.mono_right hball_sub_tgt)
    exact hψ_cd.comp hcomp1 fun v hv ↦ hW_sub_r (hgq_mem_W v hv)
  have hhq_cd : ContDiffOn ℝ 1 h_q B_q :=
    ((normalSubspace M q).orthogonalProjectionOnto.contDiff.contDiffOn).comp
      (hgq_cd.sub contDiffOn_const) (Set.mapsTo_univ _ _)
  have hgq_fderiv : ∀ v ∈ B_q,
      fderiv ℝ g_q v = (fderiv ℝ (sliceParam e u₀) (e_q.symm (L_q v))).comp
        ((fderiv ℝ e_q.symm (L_q v)).comp L_q) := fun v hv ↦ by
    have hψd : HasFDerivAt (sliceParam e u₀)
        (fderiv ℝ (sliceParam e u₀) (e_q.symm (L_q v))) (e_q.symm (L_q v)) :=
      ((hψ_cd.differentiableOn one_ne_zero).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hW_sub_r (hgq_mem_W v hv)))).hasFDerivAt
    have hesd : HasFDerivAt e_q.symm (fderiv ℝ e_q.symm (L_q v)) (L_q v) :=
      ((heq_symm_cd.differentiableOn one_ne_zero).differentiableAt
        (e_q.open_target.mem_nhds (hball_sub_tgt (hLq_maps hv)))).hasFDerivAt
    exact (hψd.comp v (hesd.comp v L_q.hasFDerivAt)).fderiv
  have hhq_fderiv : ∀ v ∈ B_q,
      fderiv ℝ h_q v = ((normalSubspace M q).orthogonalProjectionOnto).comp
        ((fderiv ℝ (sliceParam e u₀) (e_q.symm (L_q v))).comp
          ((fderiv ℝ e_q.symm (L_q v)).comp L_q)) :=
    fun v hv ↦ by
      have hgqd : HasFDerivAt g_q (fderiv ℝ g_q v) v :=
        ((hgq_cd.differentiableOn one_ne_zero).differentiableAt
          (Metric.isOpen_ball.mem_nhds hv)).hasFDerivAt
      have h1 : HasFDerivAt h_q
          (((normalSubspace M q).orthogonalProjectionOnto).comp (fderiv ℝ g_q v)) v :=
        (normalSubspace M q).orthogonalProjectionOnto.hasFDerivAt.comp v (hgqd.sub_const q)
      rw [h1.fderiv, hgq_fderiv v hv]
  have hhq_fderiv_0 : fderiv ℝ h_q 0 = 0 := by
    rw [hhq_fderiv 0 (Metric.mem_ball_self hr'_pos)]
    have h0_eq : L_q 0 = 0 := map_zero L_q
    have h0_tgt : (0 : EuclideanSpace ℝ (Fin d)) = e_q u_q := by rw [heq_coe]; exact hfq_uq.symm
    have heq0 : e_q.symm (L_q 0) = u_q := by
      rw [h0_eq, h0_tgt]; exact e_q.left_inv (by rw [heq_src]; exact huq_W)
    ext w : 1
    change ((normalSubspace M q).orthogonalProjectionOnto)
      ((fderiv ℝ (sliceParam e u₀) (e_q.symm (L_q 0))) ((fderiv ℝ e_q.symm (L_q 0)) (L_q w))) =
      (0 : normalSubspace M q)
    rw [heq0, h0_eq, h0_tgt, heq_symm_uq, ContinuousLinearMap.id_apply]
    apply Subtype.ext
    change (normalSubspace M q).starProjection
      ((fderiv ℝ (sliceParam e u₀) u_q)
        ((fderiv ℝ (sliceCoord e u₀) q) (w : EuclideanSpace ℝ (Fin n)))) = 0
    rw [hq_data.2.2.2.2.2 (w : EuclideanSpace ℝ (Fin n)) w.2]
    exact starProjection_eq_zero_of_mem_orthogonal
      (by rw [normalSubspace_def, Submodule.orthogonal_orthogonal]; exact w.2)
  have hhq_hold : IsHolderOnWith K α (fderiv ℝ h_q) B_q := by
    rw [isHolderOnWith_iff]
    refine ⟨hK_pos.le, fun v₁ hv₁ v₂ hv₂ ↦ ?_⟩
    set y₁ := L_q v₁; set y₂ := L_q v₂
    set x₁ := e_q.symm y₁; set x₂ := e_q.symm y₂
    set A₁ := fderiv ℝ (sliceParam e u₀) x₁; set A₂ := fderiv ℝ (sliceParam e u₀) x₂
    set B₁ := fderiv ℝ e_q.symm y₁; set B₂ := fderiv ℝ e_q.symm y₂
    have hy₁ : y₁ ∈ e_q.target := hball_sub_tgt (hLq_maps hv₁)
    have hy₂ : y₂ ∈ e_q.target := hball_sub_tgt (hLq_maps hv₂)
    have hx₁ : x₁ ∈ W := hgq_mem_W v₁ hv₁
    have hx₂ : x₂ ∈ W := hgq_mem_W v₂ hv₂
    have hdy : ‖y₁ - y₂‖ ≤ M_inv * ‖v₁ - v₂‖ := by
      rw [show y₁ - y₂ = L_q (v₁ - v₂) by simp [y₁, y₂, map_sub]]
      exact (ContinuousLinearMap.le_opNorm L_q _).trans
        (mul_le_mul_of_nonneg_right hLq_norm (norm_nonneg _))
    have hdx : ‖x₁ - x₂‖ ≤ 2 * M_inv * ‖v₁ - v₂‖ := by
      have h1 := hfq_exp x₁ (hW_sub_r hx₁) x₂ (hW_sub_r hx₂)
      have hfx₁ : f_q x₁ = y₁ := (congrFun heq_coe x₁).symm.trans (e_q.right_inv hy₁)
      have hfx₂ : f_q x₂ = y₂ := (congrFun heq_coe x₂).symm.trans (e_q.right_inv hy₂)
      change ‖x₁ - x₂‖ ≤ 2 * ‖f_q x₁ - f_q x₂‖ at h1
      rw [hfx₁, hfx₂] at h1
      linarith
    have hA_diff : ‖A₁ - A₂‖ ≤ C₀ * (2 * M_inv) ^ α * ‖v₁ - v₂‖ ^ α := by
      have h1 := (isHolderOnWith_iff.mp hψ_hold).2 x₁ (hW_sub_r hx₁) x₂ (hW_sub_r hx₂)
      have h2 : ‖x₁ - x₂‖ ^ α ≤ (2 * M_inv) ^ α * ‖v₁ - v₂‖ ^ α := by
        rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
        exact Real.rpow_le_rpow (norm_nonneg _) hdx hα.1
      calc ‖A₁ - A₂‖ ≤ C₀ * ‖x₁ - x₂‖ ^ α := h1
        _ ≤ C₀ * ((2 * M_inv) ^ α * ‖v₁ - v₂‖ ^ α) :=
          mul_le_mul_of_nonneg_left h2 hC₀_pos.le
        _ = C₀ * (2 * M_inv) ^ α * ‖v₁ - v₂‖ ^ α := by ring
    have hB_diff : ‖B₁ - B₂‖ ≤ C_inv * M_inv ^ α * ‖v₁ - v₂‖ ^ α := by
      have h1 := (isHolderOnWith_iff.mp heq_symm_hold).2 y₁ hy₁ y₂ hy₂
      have h2 : ‖y₁ - y₂‖ ^ α ≤ M_inv ^ α * ‖v₁ - v₂‖ ^ α := by
        rw [← Real.mul_rpow hM_inv_pos.le (norm_nonneg _)]
        exact Real.rpow_le_rpow (norm_nonneg _) hdy hα.1
      calc ‖B₁ - B₂‖ ≤ C_inv * ‖y₁ - y₂‖ ^ α := h1
        _ ≤ C_inv * (M_inv ^ α * ‖v₁ - v₂‖ ^ α) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = C_inv * M_inv ^ α * ‖v₁ - v₂‖ ^ α := by ring
    have hB₁_norm : ‖B₁‖ ≤ 2 := by
      have h1 : y₁ = e_q x₁ := (e_q.right_inv hy₁).symm
      simpa [B₁, h1] using heq_symm_norm x₁ hx₁
    have hA₂_norm : ‖A₂‖ ≤ M_ψ := hr_bd_ψ x₂ (hW_sub_r hx₂)
    have hPN_norm : ‖(normalSubspace M q).orthogonalProjectionOnto‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
      have h1 : ‖(normalSubspace M q).orthogonalProjectionOnto w‖ =
          ‖(normalSubspace M q).starProjection w‖ := rfl
      rw [h1, one_mul]
      exact (ContinuousLinearMap.le_opNorm _ w).trans
        (mul_le_of_le_one_left (norm_nonneg w) (normalSubspace M q).starProjection_norm_le)
    rw [hhq_fderiv v₁ hv₁, hhq_fderiv v₂ hv₂]
    have hsplit : ((normalSubspace M q).orthogonalProjectionOnto).comp (A₁.comp (B₁.comp L_q)) -
        ((normalSubspace M q).orthogonalProjectionOnto).comp (A₂.comp (B₂.comp L_q)) =
        ((normalSubspace M q).orthogonalProjectionOnto).comp
          ((((A₁ - A₂).comp B₁) + A₂.comp (B₁ - B₂)).comp L_q) := by
      ext w : 1
      simp only [sub_apply, ContinuousLinearMap.comp_apply, add_apply, map_sub, map_add]
      abel
    rw [hsplit]
    have hmid : ‖(A₁ - A₂).comp B₁ + A₂.comp (B₁ - B₂)‖ ≤
        (2 * C₀ * (2 * M_inv) ^ α + M_ψ * C_inv * M_inv ^ α) * ‖v₁ - v₂‖ ^ α := by
      have ht1 : ‖(A₁ - A₂).comp B₁‖ ≤ 2 * C₀ * (2 * M_inv) ^ α * ‖v₁ - v₂‖ ^ α :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
          (mul_le_mul hA_diff hB₁_norm (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have ht2 : ‖A₂.comp (B₁ - B₂)‖ ≤ M_ψ * C_inv * M_inv ^ α * ‖v₁ - v₂‖ ^ α :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
          (mul_le_mul hA₂_norm hB_diff (norm_nonneg _) hM_ψ_pos.le).trans_eq (by ring)
      calc ‖(A₁ - A₂).comp B₁ + A₂.comp (B₁ - B₂)‖
          ≤ ‖(A₁ - A₂).comp B₁‖ + ‖A₂.comp (B₁ - B₂)‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    calc ‖((normalSubspace M q).orthogonalProjectionOnto).comp
            ((((A₁ - A₂).comp B₁) + A₂.comp (B₁ - B₂)).comp L_q)‖
        ≤ ‖(normalSubspace M q).orthogonalProjectionOnto‖ *
            (‖(A₁ - A₂).comp B₁ + A₂.comp (B₁ - B₂)‖ * ‖L_q‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (((2 * C₀ * (2 * M_inv) ^ α + M_ψ * C_inv * M_inv ^ α) *
            ‖v₁ - v₂‖ ^ α) * M_inv) := by gcongr
      _ ≤ K * ‖v₁ - v₂‖ ^ α := by
          have hpow_nn : 0 ≤ ‖v₁ - v₂‖ ^ α := Real.rpow_nonneg (norm_nonneg _) α
          simp only [K]; nlinarith
  have hrecover : ∀ z ∈ M ∩ Metric.ball q₀ r', ‖z - q‖ < r' →
      g_q ((tangentSubspace M q).orthogonalProjectionOnto (z - q)) = z :=
    fun z ⟨hzM, hzr'⟩ _ ↦ by
      have hz_src : z ∈ e.source := hr'_src hzr'
      set x := sliceCoord e u₀ z
      have hx_16 : x ∈ Metric.ball 0 (r / 16) := hr'_inv z hzr'
      have hx_W : x ∈ W := Metric.ball_subset_ball (by linarith) hx_16
      have hψx : sliceParam e u₀ x = z := by
        have hsnd : (e z).2 = 0 := (hslice z hz_src).mp hzM
        have hpair : (u₀ + x, (0 : EuclideanSpace ℝ (Fin (n - d)))) = e z :=
          Prod.ext (by simp [x, sliceCoord]) hsnd.symm
        simp only [sliceParam, hpair]
        exact e.left_inv hz_src
      have hfx : f_q x = L_q ((tangentSubspace M q).orthogonalProjectionOnto (z - q)) := by
        simp [f_q, L_q, P_T, hψx]
      have hsymm : e_q.symm (L_q ((tangentSubspace M q).orthogonalProjectionOnto (z - q))) = x := by
        rw [← hfx, show f_q x = e_q x from (congrFun heq_coe x).symm]
        exact e_q.left_inv (by rw [heq_src]; exact hx_W)
      simp only [g_q, hsymm, hψx]
  set V_q : Set (tangentSubspace M q) := B_q ∩ g_q ⁻¹' Metric.ball q₀ (r' / 2)
  have hVq_open : IsOpen V_q :=
    hgq_cd.continuousOn.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
  have h0_Vq : (0 : tangentSubspace M q) ∈ V_q :=
    ⟨Metric.mem_ball_self hr'_pos, by simpa [hgq_0] using hqU⟩
  have hhq_c1a : IsC1AlphaOn α h_q B_q := by
    rw [isC1AlphaOn_iff, isLocallyHolderOn_iff]
    exact ⟨hhq_cd, fun v hv ↦ ⟨B_q, Metric.isOpen_ball.mem_nhds hv, Set.Subset.rfl,
      isHolderOn_iff.mpr ⟨K, hK_pos, (isHolderOnWith_iff.mp hhq_hold).2⟩⟩⟩
  refine ⟨V_q, h_q, hVq_open, h0_Vq, Set.inter_subset_left, hhq_0, hhq_fderiv_0,
    hhq_c1a, hhq_hold, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨hzM, hzU⟩
      have hzq : ‖z - q‖ < r' := by
        rw [← dist_eq_norm]
        have h1 : dist z q₀ < r' / 2 := Metric.mem_ball.mp hzU
        have h2 : dist q q₀ < r' / 2 := Metric.mem_ball.mp hqU
        linarith [dist_triangle_right z q q₀]
      set v := (tangentSubspace M q).orthogonalProjectionOnto (z - q)
      have hv_Bq : v ∈ B_q := by
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : ‖v‖ = ‖P_T (z - q)‖ := rfl
        rw [h1]
        exact ((ContinuousLinearMap.le_opNorm P_T _).trans
          (mul_le_of_le_one_left (norm_nonneg _)
            (tangentSubspace M q).starProjection_norm_le)).trans_lt hzq
      have hgv : g_q v = z := hrecover z ⟨hzM, Metric.ball_subset_ball (by linarith) hzU⟩ hzq
      exact ⟨v, ⟨hv_Bq, by simpa [hgv] using hzU⟩, (hgq_decomp v hv_Bq).symm.trans hgv⟩
    · rintro ⟨v, ⟨hv_Bq, hv_U⟩, rfl⟩
      dsimp only
      rw [← hgq_decomp v hv_Bq]
      exact ⟨hgq_mem_M v hv_Bq, hv_U⟩
  · intro q₂ ⟨hq₂M, hq₂ball⟩
    have hq₂_r' : q₂ ∈ Metric.ball q₀ r' := by
      rw [Metric.mem_ball] at hq₂ball hqU ⊢
      linarith [dist_triangle q₂ q q₀]
    have hq₂q : ‖q₂ - q‖ < r' := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.mp hq₂ball).trans (by linarith)
    have hgv := hrecover q₂ ⟨hq₂M, hq₂_r'⟩ hq₂q
    dsimp only [h_q]
    rw [hgv]

/-- Core uniform local graph family near `q₀ ∈ M`: produces a radius `r' > 0` and a uniform
constant `K > 0` such that for every `q ∈ M ∩ B(q₀, r'/2)` there is a $C^{1,\alpha}$ graph map
`h_q : T_q M → N_q M` on the convex open ball `B(0, r') ⊆ T_q M` whose derivative is uniformly
`K`-`α`-Hölder on `B(0, r')`, and which represents both `M ∩ B(q₀, r'/2)` (on an open subset
`V_q ⊆ B(0, r')`) and every `q₂ ∈ M ∩ B(q, r'/2)`. -/
private lemma exists_local_graph_family {n d : ℕ} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM : IsC1AlphaSubmanifold α d M)
    {q₀ : EuclideanSpace ℝ (Fin n)} (hq₀ : q₀ ∈ M) :
    ∃ (r' K : ℝ), 0 < r' ∧ 0 < K ∧
      ∀ q ∈ M ∩ Metric.ball q₀ (r' / 2),
        ∃ (V_q : Set (tangentSubspace M q))
          (h_q : tangentSubspace M q → normalSubspace M q),
          IsOpen V_q ∧ (0 : tangentSubspace M q) ∈ V_q ∧
          V_q ⊆ Metric.ball (0 : tangentSubspace M q) r' ∧
          h_q 0 = 0 ∧ fderiv ℝ h_q 0 = 0 ∧
          IsC1AlphaOn α h_q (Metric.ball (0 : tangentSubspace M q) r') ∧
          IsHolderOnWith K α (fderiv ℝ h_q) (Metric.ball (0 : tangentSubspace M q) r') ∧
          M ∩ Metric.ball q₀ (r' / 2) =
            (fun x : tangentSubspace M q ↦ q + (x : EuclideanSpace ℝ (Fin n)) +
              (h_q x : EuclideanSpace ℝ (Fin n))) '' V_q ∧
          ∀ q₂ ∈ M ∩ Metric.ball q (r' / 2),
            (normalSubspace M q).orthogonalProjectionOnto (q₂ - q) =
              h_q ((tangentSubspace M q).orthogonalProjectionOnto (q₂ - q)) := by
  obtain ⟨e, u₀, C₀, M_ψ, M_inv, r, r', hslice, he_cd, hesymm_cd,
    hC₀_pos, hM_ψ_pos, hM_inv_pos, hr_pos, hr'_pos, hr_tgt,
    hψ_cd, _, hr_bd_ψ, hr_bd_inv, hr_D, hψ_hold, hr'_src, hr'_inv, hMinv_r'⟩ :=
    exists_local_graph_chart_data hM hq₀
  set K : ℝ := (2 * C₀ * (2 * M_inv) ^ α + M_ψ * ((2 : ℝ) ^ (2 + α) * (M_inv * C₀)) * M_inv ^ α) *
    M_inv + 1
  have hK_pos : 0 < K := by positivity
  refine ⟨r', K, hr'_pos, hK_pos, fun q ⟨hqM, hqU⟩ ↦ ?_⟩
  exact exists_local_graph_at_point hα hslice he_cd hesymm_cd hC₀_pos hM_ψ_pos hM_inv_pos
    hr_pos hr'_pos hr_tgt hψ_cd hr_bd_ψ hr_bd_inv hr_D hψ_hold hr'_src hr'_inv hMinv_r'
    hqM hqU

end LocalGraphCore

/-! ### Public Theorems: Local Graph Representation and Uniform Ball Estimate -/

/-- Near any point $q_0$ of a $C^{1,\alpha}$ submanifold $M \subseteq \mathbb{E}^n$, there exist
an open neighborhood $U$ of $q_0$ and a uniform constant $K > 0$ such that for every
$q \in M \cap U$, $M \cap U$ is the graph over an open set $V_q \subseteq T_q M$ of a $C^{1,\alpha}$
map $h_q : V_q \to N_q M$ satisfying $h_q(0) = 0$, $\mathrm{d}h_{q, 0} = 0$, and
$\|\mathrm{d}h_{q, x} - \mathrm{d}h_{q, y}\| \le K \|x - y\|^\alpha$ on $V_q$. -/
theorem prop_graph_constant_holder_global {n d : ℕ} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM : IsC1AlphaSubmanifold α d M)
    {q₀ : EuclideanSpace ℝ (Fin n)} (hq₀ : q₀ ∈ M) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (K : ℝ),
      IsOpen U ∧ q₀ ∈ U ∧ 0 < K ∧
      ∀ q ∈ M ∩ U,
        ∃ (V_q : Set (tangentSubspace M q))
          (h_q : tangentSubspace M q → normalSubspace M q),
          IsOpen V_q ∧ (0 : tangentSubspace M q) ∈ V_q ∧
          h_q 0 = 0 ∧ fderiv ℝ h_q 0 = 0 ∧
          IsC1AlphaOn α h_q V_q ∧
          IsHolderOnWith K α (fderiv ℝ h_q) V_q ∧
          M ∩ U = (fun x : tangentSubspace M q ↦ q + (x : EuclideanSpace ℝ (Fin n)) +
            (h_q x : EuclideanSpace ℝ (Fin n))) '' V_q := by
  obtain ⟨r', K, hr'_pos, hK_pos, hfam⟩ := exists_local_graph_family hα hM hq₀
  refine ⟨Metric.ball q₀ (r' / 2), K, Metric.isOpen_ball, Metric.mem_ball_self (by positivity),
    hK_pos, fun q hq ↦ ?_⟩
  obtain ⟨V_q, h_q, hVq_open, h0_Vq, hVq_sub, h0, hd0, hc1a, hhold, hgraph, _⟩ := hfam q hq
  refine ⟨V_q, h_q, hVq_open, h0_Vq, h0, hd0, ?_, hhold.mono hVq_sub le_rfl, hgraph⟩
  rw [isC1AlphaOn_iff] at hc1a ⊢
  exact ⟨hc1a.1.mono hVq_sub, hc1a.2.mono hVq_sub hVq_open⟩

/-- Uniform local normal-deviation estimate for $C^{1,\alpha}$ submanifolds: near any $q_0 \in M$,
there exist $R > 0$ and $K > 0$ such that for all $q_1 \in M \cap B(q_0, R)$ and
$q_2 \in M \cap B(q_1, R)$, the normal projection of $q_2 - q_1$ satisfies
$\|\mathrm{proj}_{N_{q_1} M}(q_2 - q_1)\| \le \frac{K}{1+\alpha}
\|\mathrm{proj}_{T_{q_1} M}(q_2 - q_1)\|^{1+\alpha}$. -/
theorem prop_graph_uniform_ball {n d : ℕ} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM : IsC1AlphaSubmanifold α d M)
    {q₀ : EuclideanSpace ℝ (Fin n)} (hq₀ : q₀ ∈ M) :
    ∃ (R K : ℝ), 0 < R ∧ 0 < K ∧
      ∀ q₁ ∈ M ∩ Metric.ball q₀ R, ∀ q₂ ∈ M ∩ Metric.ball q₁ R,
        ‖(normalSubspace M q₁).orthogonalProjectionOnto (q₂ - q₁)‖ ≤
          (K / (1 + α)) *
            ‖(tangentSubspace M q₁).orthogonalProjectionOnto (q₂ - q₁)‖ ^ (1 + α) := by
  obtain ⟨r', K, hr'_pos, hK_pos, hfam⟩ := exists_local_graph_family hα hM hq₀
  refine ⟨r' / 2, K, by positivity, hK_pos, fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
  obtain ⟨_, h_q, _, _, _, h0, hd0, hc1a, hhold, _, hproj⟩ := hfam q₁ hq₁
  set v : tangentSubspace M q₁ := (tangentSubspace M q₁).orthogonalProjectionOnto (q₂ - q₁)
  have hv_mem : v ∈ Metric.ball (0 : tangentSubspace M q₁) r' := by
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖v‖ = ‖(tangentSubspace M q₁).starProjection (q₂ - q₁)‖ := rfl
    have h2 : ‖q₂ - q₁‖ < r' / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hq₂.2
    rw [h1]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _)
        (tangentSubspace M q₁).starProjection_norm_le)).trans_lt
      (h2.trans (by linarith))
  have hrem := lem_carac_c1alpha_forward Metric.isOpen_ball (convex_ball 0 r')
    (isC1AlphaOn_iff.mp hc1a).1 hα (isHolderOnWith_iff.mp hhold).2
    0 (Metric.mem_ball_self hr'_pos) v hv_mem
  rw [h0, hd0, zero_apply, sub_zero, sub_zero, sub_zero] at hrem
  rw [hproj q₂ hq₂]
  exact hrem

end Papers.arxiv_2602_12999
