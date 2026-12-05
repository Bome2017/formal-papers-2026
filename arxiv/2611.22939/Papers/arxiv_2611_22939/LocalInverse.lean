module

/- Source paper attribution (adapted work): M. Hamamdjiev, N. Zlateva,
   "Hadamard inverse mapping theorem for certain continuously Gateaux differentiable mappings",
   arXiv:2611.22939 (v1), https://arxiv.org/abs/2611.22939.
   Copyright © 2026 M. Hamamdjiev, N. Zlateva.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/ (legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Provided without warranty (CC BY 4.0 Section 5 disclaimer of warranties).
   This Lean 4 formalization is an AI-generated adapted work derived from the source preprint;
   attribution does not imply endorsement by the authors or licensor. -/

public import Papers.arxiv_2611_22939.ContGateaux

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# Local Inverse Mapping Theorem for Gâteaux Differentiable Mappings

This module formalizes Section 4, Theorem 4.2 (`\label{thm:local}`, `\cite[Theorem 10]{IJLZ}`)
of M. Hamamdjiev and N. Zlateva, *Hadamard inverse mapping theorem for certain continuously
Gâteaux differentiable mappings* (`arXiv:2611.22939v1`).

We prove that if `f : X → Y` is a continuous, everywhere Gâteaux differentiable mapping between
real Banach spaces and at `x : X` its Gâteaux derivative `gateauxDeriv ℝ f x` is a continuous
linear equivalence `e : X ≃L[ℝ] Y` satisfying the local oscillation bound
`limsup_{x' → x} ‖gateauxDeriv ℝ f x' - e‖₊ < ‖e.symm‖₊⁻¹`, then `f` restricts to a
bi-Lipschitz homeomorphism between open neighborhoods `U` of `x` and `V` of `f x`, whose local
inverse `g` is Gâteaux differentiable on `V` with `gateauxDeriv ℝ g y = (gateauxDeriv ℝ f (g y))⁻¹`,
and if `f` is `C^1_G` on `U` then `g` is `C^1_G` on `V`.

## Main declarations

* `local_inverse_of_gateauxDeriv`: local inverse mapping theorem for Gâteaux differentiable
  mappings (`\label{thm:local}`, `\eqref{loc}`).

## Source correspondence

* `main_NNNMC.tex` (`arXiv:2611.22939v1`, Section 4):
  - Theorem 4.2 (`\label{thm:local}`, `\cite[Theorem 10]{IJLZ}`, `\eqref{loc}`):
    `local_inverse_of_gateauxDeriv`
-/

@[expose] public section

open Filter Metric Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2611_22939

section LocalInverse

private lemma exists_cle_of_nnnorm_sub_lt
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃L[ℝ] Y) {c : ℝ≥0} (hc : c < ‖(e.symm : Y →L[ℝ] X)‖₊⁻¹)
    {f' : X →L[ℝ] Y} (hf' : ‖f' - (e : X →L[ℝ] Y)‖₊ < c) :
    ∃ ey : X ≃L[ℝ] Y,
      (ey : X →L[ℝ] Y) = f' ∧
      ‖(ey.symm : Y →L[ℝ] X)‖ ≤
        (1 - (‖(e.symm : Y →L[ℝ] X)‖₊ : ℝ) * c)⁻¹ * ‖(e.symm : Y →L[ℝ] X)‖₊ := by
  set N : ℝ≥0 := ‖(e.symm : Y →L[ℝ] X)‖₊
  have hN_ne : N ≠ 0 := by
    intro h0
    simp [N, h0] at hc
  have hN_pos : (0 : ℝ) < N := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hN_ne)
  have hNc_lt : (N : ℝ) * c < 1 := by
    have hc' : (c : ℝ) < (N : ℝ)⁻¹ := by simpa [N] using NNReal.coe_lt_coe.mpr hc
    calc (N : ℝ) * c < (N : ℝ) * (N : ℝ)⁻¹ := mul_lt_mul_of_pos_left hc' hN_pos
      _ = 1 := mul_inv_cancel₀ hN_pos.ne'
  set T : X →L[ℝ] X := (e.symm : Y →L[ℝ] X).comp f'
  have h1T_eq : 1 - T = (e.symm : Y →L[ℝ] X).comp ((e : X →L[ℝ] Y) - f') := by
    ext v
    simp [T]
  have h1T_le : ‖1 - T‖ ≤ (N : ℝ) * c := by
    rw [h1T_eq]
    calc ‖(e.symm : Y →L[ℝ] X).comp ((e : X →L[ℝ] Y) - f')‖
      _ ≤ ‖(e.symm : Y →L[ℝ] X)‖ * ‖(e : X →L[ℝ] Y) - f'‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ = (N : ℝ) * ‖f' - (e : X →L[ℝ] Y)‖ := by rw [norm_sub_rev]; rfl
      _ ≤ (N : ℝ) * c := by
        gcongr
        exact (NNReal.coe_lt_coe.mpr hf').le
  have h1T_lt : ‖1 - T‖ < 1 := h1T_le.trans_lt hNc_lt
  set uT : (X →L[ℝ] X)ˣ := Units.oneSub (1 - T) h1T_lt
  have huT_val : (uT : X →L[ℝ] X) = T := by
    simp [uT, Units.val_oneSub]
  set S : X →L[ℝ] X := ((uT⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X)
  have hST : S * T = 1 := by
    rw [← huT_val]
    exact Units.inv_mul uT
  have hTS : T * S = 1 := by
    rw [← huT_val]
    exact Units.mul_inv uT
  set R : Y →L[ℝ] X := S.comp (e.symm : Y →L[ℝ] X)
  have hleft : R.comp f' = ContinuousLinearMap.id ℝ X := by
    ext v
    have hSTv : (S * T) v = v := by rw [hST]; rfl
    simpa [R, T, ContinuousLinearMap.mul_def] using hSTv
  have hright : f'.comp R = ContinuousLinearMap.id ℝ Y := by
    ext y
    apply e.symm.injective
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    have hcomp : e.symm (f' (R y)) = (T * S) (e.symm y) := by
      simp [T, R]
    rw [hcomp, hTS]
    simp
  refine ⟨ContinuousLinearEquiv.equivOfInverse' f' R hright hleft,
    ContinuousLinearEquiv.toContinuousLinearMap_equivOfInverse' f' R hright hleft, ?_⟩
  have hS_eq : S = 1 + S * (1 - T) := by
    calc S = S * 1 := (mul_one S).symm
      _ = S * (T + (1 - T)) := by abel_nf
      _ = S * T + S * (1 - T) := mul_add S T (1 - T)
      _ = 1 + S * (1 - T) := by rw [hST]
  have hS_norm_le : ‖S‖ ≤ 1 + ‖S‖ * ((N : ℝ) * c) := by
    calc ‖S‖ = ‖1 + S * (1 - T)‖ := by rw [← hS_eq]
      _ ≤ ‖(1 : X →L[ℝ] X)‖ + ‖S * (1 - T)‖ := norm_add_le _ _
      _ ≤ 1 + ‖S‖ * ‖1 - T‖ := by
        gcongr
        · exact ContinuousLinearMap.norm_id_le
        · exact norm_mul_le S (1 - T)
      _ ≤ 1 + ‖S‖ * ((N : ℝ) * c) := by gcongr
  have hS_mul : (1 - (N : ℝ) * c) * ‖S‖ ≤ 1 := by linarith
  have hS_bound : ‖S‖ ≤ (1 - (N : ℝ) * c)⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀' (sub_pos.mpr hNc_lt)).mpr hS_mul
  change ‖R‖ ≤ (1 - (N : ℝ) * c)⁻¹ * N
  calc ‖R‖ = ‖S.comp (e.symm : Y →L[ℝ] X)‖ := rfl
    _ ≤ ‖S‖ * ‖(e.symm : Y →L[ℝ] X)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 - (N : ℝ) * c)⁻¹ * N := by gcongr; exact le_rfl

private lemma hasGateauxDerivAt_inv_of_lipschitz
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {g : Y → X} {U : Set X} {V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : f '' U = V)
    (hgf : ∀ x' ∈ U, g (f x') = x') (hfg : ∀ y ∈ V, f (g y) = y)
    (hg_maps : ∀ y ∈ V, g y ∈ U)
    {L₂ : ℝ≥0} (hg_lip : LipschitzOnWith L₂ g V)
    (hgat : ∀ z : X, GateauxDifferentiableAt ℝ f z)
    {y : Y} (hy : y ∈ V) {ey : X ≃L[ℝ] Y}
    (hey : (ey : X →L[ℝ] Y) = gateauxDeriv ℝ f (g y)) :
    HasGateauxDerivAt g (ey.symm : Y →L[ℝ] X) y := by
  intro h
  rw [HasLineDerivAt, hasDerivAt_iff_tendsto_slope_zero]
  set x' : X := g y
  have hx'U : x' ∈ U := hg_maps y hy
  have hfx' : f x' = y := hfg y hy
  set v : X := (ey.symm : Y →L[ℝ] X) h
  have heyv : gateauxDeriv ℝ f x' v = h := by
    rw [← hey]
    simp [v]
  have hline : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x' + t • v) - f x') - h) (𝓝[≠] 0) (𝓝 0) := by
    have hfline := (hgat x').hasGateauxDerivAt v
    rw [HasLineDerivAt, hasDerivAt_iff_tendsto_slope_zero] at hfline
    rw [heyv] at hfline
    have hfline' : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x' + t • v) - f x')) (𝓝[≠] 0) (𝓝 h) := by
      simpa only [zero_add, zero_smul, add_zero, slope_def_module, vsub_eq_sub, sub_zero]
        using hfline
    simpa [sub_self] using hfline'.sub (tendsto_const_nhds (x := h))
  have hscaled : Tendsto (fun t : ℝ ↦ (L₂ : ℝ) * ‖t⁻¹ • (f (x' + t • v) - f x') - h‖)
      (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (L₂ : ℝ))).mul hline.norm
  have hy_ev : ∀ᶠ t : ℝ in 𝓝[≠] 0, y + t • h ∈ V := by
    have hc : ContinuousAt (fun t : ℝ ↦ y + t • h) 0 := (by fun_prop : Continuous _).continuousAt
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (by simpa using hV.mem_nhds hy)
  have hx_ev : ∀ᶠ t : ℝ in 𝓝[≠] 0, x' + t • v ∈ U := by
    have hc : ContinuousAt (fun t : ℝ ↦ x' + t • v) 0 := (by fun_prop : Continuous _).continuousAt
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (by simpa using hU.mem_nhds hx'U)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hscaled
  filter_upwards [hy_ev, hx_ev, self_mem_nhdsWithin] with t hy_t hx_t (ht : t ≠ 0)
  have hfx_tV : f (x' + t • v) ∈ V := by
    rw [← hUV]
    exact mem_image_of_mem f hx_t
  have hgfx_t : g (f (x' + t • v)) = x' + t • v := hgf (x' + t • v) hx_t
  have hslope_eq : t⁻¹ • (g (y + (0 + t) • h) - g (y + (0 : ℝ) • h)) - v =
      t⁻¹ • (g (y + t • h) - g (f (x' + t • v))) := by
    simp only [zero_add, zero_smul, add_zero]
    change t⁻¹ • (g (y + t • h) - x') - v = t⁻¹ • (g (y + t • h) - g (f (x' + t • v)))
    rw [hgfx_t, smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ ht, one_smul]
    abel
  have hdiff_eq : t⁻¹ • (y + t • h - f (x' + t • v)) = h - t⁻¹ • (f (x' + t • v) - f x') := by
    rw [hfx', smul_sub, smul_add, smul_smul, inv_mul_cancel₀ ht, one_smul, smul_sub]
    abel
  calc ‖t⁻¹ • (g (y + (0 + t) • h) - g (y + (0 : ℝ) • h)) - v‖
    _ = ‖t⁻¹ • (g (y + t • h) - g (f (x' + t • v)))‖ := by rw [hslope_eq]
    _ = |t|⁻¹ * ‖g (y + t • h) - g (f (x' + t • v))‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv]
    _ ≤ |t|⁻¹ * ((L₂ : ℝ) * ‖(y + t • h) - f (x' + t • v)‖) := by
      gcongr
      exact lipschitzOnWith_iff_norm_sub_le.mp hg_lip hy_t hfx_tV
    _ = (L₂ : ℝ) * ‖t⁻¹ • (y + t • h - f (x' + t • v))‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv]
      ring
    _ = (L₂ : ℝ) * ‖t⁻¹ • (f (x' + t • v) - f x') - h‖ := by rw [hdiff_eq, norm_sub_rev]

private lemma continuousOn_gateauxDeriv_inv_prod
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : X → Y} {g : Y → X} {U : Set X} {V : Set Y}
    (hfU : IsContGateauxDiffOn f U)
    (hg_cont : ContinuousOn g V) (hg_maps : ∀ y ∈ V, g y ∈ U)
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hder : ∀ y ∈ V, ∃ ey : X ≃L[ℝ] Y,
      (ey : X →L[ℝ] Y) = gateauxDeriv ℝ f (g y) ∧
      gateauxDeriv ℝ g y = (ey.symm : Y →L[ℝ] X) ∧
      ‖(ey.symm : Y →L[ℝ] X)‖ ≤ K₀) :
    ContinuousOn (fun p : Y × Y ↦ gateauxDeriv ℝ g p.1 p.2) (V ×ˢ univ) := by
  intro p₀ hp₀
  rcases p₀ with ⟨y₀, h₀⟩
  have hy₀ : y₀ ∈ V := hp₀.1
  set v₀ : X := gateauxDeriv ℝ g y₀ h₀
  obtain ⟨ey₀, hey₀, hgy₀, _⟩ := hder y₀ hy₀
  have hfv₀ : gateauxDeriv ℝ f (g y₀) v₀ = h₀ := by
    change gateauxDeriv ℝ f (g y₀) (gateauxDeriv ℝ g y₀ h₀) = h₀
    rw [hgy₀, ← hey₀]
    simp
  have hprod_f : ContinuousWithinAt
      (fun p : Y × Y ↦ gateauxDeriv ℝ f (g p.1) v₀) (V ×ˢ univ) (y₀, h₀) := by
    have hg_fst : ContinuousOn (fun p : Y × Y ↦ (g p.1, v₀)) (V ×ˢ univ) :=
      (hg_cont.comp continuous_fst.continuousOn
        (fun (p : Y × Y) (hp : p ∈ V ×ˢ univ) ↦ hp.1)).prodMk continuousOn_const
    exact (hfU.continuousOn_gateauxDeriv_prod.comp hg_fst
      (fun p hp ↦ ⟨hg_maps p.1 hp.1, mem_univ _⟩)) (y₀, h₀) hp₀
  have hbound : Tendsto (fun p : Y × Y ↦
      K₀ * (‖p.2 - h₀‖ + ‖gateauxDeriv ℝ f (g y₀) v₀ - gateauxDeriv ℝ f (g p.1) v₀‖))
      (𝓝[V ×ˢ univ] (y₀, h₀)) (𝓝 0) := by
    have hsnd : Tendsto (fun p : Y × Y ↦ ‖p.2 - h₀‖) (𝓝[V ×ˢ univ] (y₀, h₀)) (𝓝 0) := by
      have h0 : ContinuousWithinAt (fun p : Y × Y ↦ p.2) (V ×ˢ univ) (y₀, h₀) :=
        continuous_snd.continuousWithinAt
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp h0)
    have hfv : Tendsto (fun p : Y × Y ↦
        ‖gateauxDeriv ℝ f (g y₀) v₀ - gateauxDeriv ℝ f (g p.1) v₀‖)
        (𝓝[V ×ˢ univ] (y₀, h₀)) (𝓝 0) := by
      simpa [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp hprod_f
    simpa using (tendsto_const_nhds (x := K₀)).mul (hsnd.add hfv)
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hpV : p.1 ∈ V := hp.1
  obtain ⟨ey, hey, hgy, hey_bound⟩ := hder p.1 hpV
  set v : X := gateauxDeriv ℝ g p.1 p.2
  have hfv_p : gateauxDeriv ℝ f (g p.1) v = p.2 := by
    change gateauxDeriv ℝ f (g p.1) (gateauxDeriv ℝ g p.1 p.2) = p.2
    rw [hgy, ← hey]
    simp
  have hey_diff : (ey : X →L[ℝ] Y) (v - v₀) =
      (p.2 - h₀) + (gateauxDeriv ℝ f (g y₀) v₀ - gateauxDeriv ℝ f (g p.1) v₀) := by
    simp only [map_sub, hey, hfv_p, hfv₀]
    abel
  have hv_diff : v - v₀ =
      (ey.symm : Y →L[ℝ] X)
        ((p.2 - h₀) + (gateauxDeriv ℝ f (g y₀) v₀ - gateauxDeriv ℝ f (g p.1) v₀)) := by
    rw [← hey_diff]
    simp
  calc ‖gateauxDeriv ℝ g p.1 p.2 - gateauxDeriv ℝ g y₀ h₀‖
    _ = ‖v - v₀‖ := rfl
    _ = ‖(ey.symm : Y →L[ℝ] X)
        ((p.2 - h₀) + (gateauxDeriv ℝ f (g y₀) v₀ - gateauxDeriv ℝ f (g p.1) v₀))‖ := by
      rw [hv_diff]
    _ ≤ ‖(ey.symm : Y →L[ℝ] X)‖ *
        ‖(p.2 - h₀) + (gateauxDeriv ℝ f (g y₀) v₀ - gateauxDeriv ℝ f (g p.1) v₀)‖ :=
      (ey.symm : Y →L[ℝ] X).le_opNorm _
    _ ≤ K₀ * (‖p.2 - h₀‖ + ‖gateauxDeriv ℝ f (g y₀) v₀ - gateauxDeriv ℝ f (g p.1) v₀‖) := by
      gcongr
      exact norm_add_le _ _

/-- **Local inverse mapping theorem for Gâteaux differentiable mappings**: Let `f : X → Y` be a
continuous, everywhere Gâteaux differentiable mapping between real Banach spaces. If at `x : X`
the Gâteaux derivative `gateauxDeriv ℝ f x` is a continuous linear equivalence `e : X ≃L[ℝ] Y`
satisfying `limsup_{x' → x} ‖gateauxDeriv ℝ f x' - e‖₊ < ‖e.symm‖₊⁻¹`, then there exist open
neighborhoods `U` of `x` and `V` of `f x` and a map `g : Y → X` such that `f` maps `U`
bijectively onto `V` with continuous inverse `g`, both `f|_U` and `g|_V` are Lipschitz, `g` is
Gâteaux differentiable on `V` with `gateauxDeriv ℝ g y = (gateauxDeriv ℝ f (g y))⁻¹`, and if `f`
is `C^1_G` on `U` then `g` is `C^1_G` on `V`. -/
theorem local_inverse_of_gateauxDeriv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : X → Y} (hcont : Continuous f)
    (hgat : ∀ z : X, GateauxDifferentiableAt ℝ f z)
    {x : X} {e : X ≃L[ℝ] Y} (he : (e : X →L[ℝ] Y) = gateauxDeriv ℝ f x)
    (hloc : Filter.limsup
      (fun x' ↦ (‖gateauxDeriv ℝ f x' - (e : X →L[ℝ] Y)‖₊ : ℝ≥0∞)) (𝓝 x) <
      (‖(e.symm : Y →L[ℝ] X)‖₊ : ℝ≥0∞)⁻¹) :
    ∃ (U : Set X) (V : Set Y) (g : Y → X),
      IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ f x ∈ V ∧
      f '' U = V ∧ Set.InjOn f U ∧
      (∀ x' ∈ U, g (f x') = x') ∧ (∀ y ∈ V, f (g y) = y) ∧
      ContinuousOn g V ∧
      (∃ L₁ L₂ : ℝ≥0, LipschitzOnWith L₁ f U ∧ LipschitzOnWith L₂ g V) ∧
      (∀ y ∈ V, ∃ ey : X ≃L[ℝ] Y,
        (ey : X →L[ℝ] Y) = gateauxDeriv ℝ f (g y) ∧
        HasGateauxDerivAt g (ey.symm : Y →L[ℝ] X) y ∧
        gateauxDeriv ℝ g y = (ey.symm : Y →L[ℝ] X)) ∧
      (IsContGateauxDiffOn f U → IsContGateauxDiffOn g V) := by
  rcases subsingleton_or_nontrivial X with hX_sub | hX_nt
  · have hY_sub : ∀ y₁ y₂ : Y, y₁ = y₂ := fun y₁ y₂ ↦
      e.symm.injective (Subsingleton.elim _ _)
    refine ⟨univ, univ, fun _ ↦ 0, isOpen_univ, mem_univ x, isOpen_univ, mem_univ (f x),
      ?_, fun a _ b _ _ ↦ Subsingleton.elim a b, fun x' _ ↦ Subsingleton.elim _ _,
      fun y _ ↦ hY_sub _ _, continuous_const.continuousOn, ⟨0, 0, ?_, ?_⟩,
      fun y _ ↦ ⟨e, ?_, ?_, ?_⟩, fun _ ↦ isContGateauxDiff_const (0 : X)⟩
    · ext y
      simp only [mem_image, mem_univ, true_and, iff_true]
      exact ⟨x, hY_sub _ _⟩
    · exact lipschitzOnWith_iff_norm_sub_le.mpr fun a _ b _ ↦ by
        simp [hY_sub (f a) (f b)]
    · exact lipschitzOnWith_iff_norm_sub_le.mpr fun a _ b _ ↦ by simp
    · rw [Subsingleton.elim (0 : X) x, ← he]
    · have he0 : (e.symm : Y →L[ℝ] X) = 0 := by ext y; exact Subsingleton.elim _ _
      rw [he0]
      exact hasGateauxDerivAt_const 0 y
    · ext v
      exact Subsingleton.elim _ _
  · set N : ℝ≥0 := ‖(e.symm : Y →L[ℝ] X)‖₊
    have hN_ne : N ≠ 0 := by
      intro hN0
      have hsymm0 : (e.symm : Y →L[ℝ] X) = 0 := nnNorm_eq_zero.mp hN0
      obtain ⟨x₁, x₂, hx₁₂⟩ := exists_pair_ne X
      have hx_eq : x₁ = x₂ := by
        calc x₁ = e.symm (e x₁) := (e.symm_apply_apply x₁).symm
          _ = 0 := by change (e.symm : Y →L[ℝ] X) (e x₁) = 0; simp [hsymm0]
          _ = e.symm (e x₂) := by change 0 = (e.symm : Y →L[ℝ] X) (e x₂); simp [hsymm0]
          _ = x₂ := e.symm_apply_apply x₂
      exact hx₁₂ hx_eq
    have hN_pos : (0 : ℝ) < N := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hN_ne)
    set L : ℝ≥0∞ :=
      Filter.limsup (fun x' ↦ (‖gateauxDeriv ℝ f x' - (e : X →L[ℝ] Y)‖₊ : ℝ≥0∞)) (𝓝 x)
    have hL_lt : L < ((N⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      simpa [L, N, ENNReal.coe_inv hN_ne] using hloc
    have hL_ne_top : L ≠ ⊤ := (hL_lt.trans ENNReal.coe_lt_top).ne
    have hL_toNNReal : L.toNNReal < N⁻¹ := by
      rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hL_ne_top]
      exact hL_lt
    set c : ℝ≥0 := (L.toNNReal + N⁻¹) / 2
    have hc_gt : L.toNNReal < c := by
      rw [← NNReal.coe_lt_coe]
      change (L.toNNReal : ℝ) < ((L.toNNReal : ℝ) + (N⁻¹ : ℝ≥0)) / 2
      linarith [NNReal.coe_lt_coe.mpr hL_toNNReal]
    have hc_lt : c < N⁻¹ := by
      rw [← NNReal.coe_lt_coe]
      change ((L.toNNReal : ℝ) + (N⁻¹ : ℝ≥0)) / 2 < (N⁻¹ : ℝ≥0)
      linarith [NNReal.coe_lt_coe.mpr hL_toNNReal]
    have hL_lt_c : L < (c : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal hL_ne_top, ENNReal.coe_lt_coe]
      exact hc_gt
    have hev : ∀ᶠ x' in 𝓝 x, (‖gateauxDeriv ℝ f x' - (e : X →L[ℝ] Y)‖₊ : ℝ≥0∞) < (c : ℝ≥0∞) :=
      eventually_lt_of_limsup_lt hL_lt_c (by isBoundedDefault)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
    set U : Set X := ball x δ
    have hU_open : IsOpen U := isOpen_ball
    have hxU : x ∈ U := mem_ball_self hδ_pos
    have hU_bound : ∀ x' ∈ U, ‖gateauxDeriv ℝ f x' - (e : X →L[ℝ] Y)‖₊ < c := fun x' hx' ↦ by
      rw [← ENNReal.coe_lt_coe]
      exact hball x' hx'
    have hf_approx : ApproximatesLinearOn f (e : X →L[ℝ] Y) U c := by
      intro x₁ hx₁ x₂ hx₂
      let φ : X → Y := fun z ↦ f z - (e : X →L[ℝ] Y) z
      have hφ_eq : φ x₁ - φ x₂ = f x₁ - f x₂ - (e : X →L[ℝ] Y) (x₁ - x₂) := by
        simp only [φ, map_sub]
        abel
      rw [← hφ_eq]
      have hseg : segment ℝ x₂ x₁ ⊆ U := (convex_ball x δ).segment_subset hx₂ hx₁
      refine (convex_ball x δ).norm_image_sub_le_of_norm_hasGateauxDerivWithinAt_le hx₂ hx₁
        (f' := fun z ↦ gateauxDeriv ℝ f z - (e : X →L[ℝ] Y)) ?_ ?_
      · intro z _
        exact ((hgat z).hasGateauxDerivAt.sub
          (e : X →L[ℝ] Y).hasGateauxDerivAt).hasGateauxDerivWithinAt U
      · intro z hz
        exact (NNReal.coe_lt_coe.mpr (hU_bound z (hseg hz))).le
    let φ : OpenPartialHomeomorph X Y :=
      { toPartialEquiv := hf_approx.toPartialEquiv (Or.inr hc_lt)
        open_source := hU_open
        open_target := (hf_approx.toOpenPartialHomeomorph f U (Or.inr hc_lt) hU_open).open_target
        continuousOn_toFun := hcont.continuousOn
        continuousOn_invFun := hf_approx.inverse_continuousOn (Or.inr hc_lt) }
    set V : Set Y := φ.target
    set g : Y → X := fun y ↦ φ.symm y
    have hV_open : IsOpen V := φ.open_target
    have hUV : f '' U = V := rfl
    have hfxV : f x ∈ V := mem_image_of_mem f hxU
    have hInj : Set.InjOn f U := hf_approx.injOn (Or.inr hc_lt)
    have hgf : ∀ x' ∈ U, g (f x') = x' := fun x' hx' ↦ φ.left_inv hx'
    have hfg : ∀ y ∈ V, f (g y) = y := fun y hy ↦ φ.right_inv hy
    have hg_maps : ∀ y ∈ V, g y ∈ U := fun y hy ↦ φ.map_target hy
    have hg_cont : ContinuousOn g V := φ.continuousOn_invFun
    have hf_lip : LipschitzOnWith (‖(e : X →L[ℝ] Y)‖₊ + c) f U :=
      lipschitzOnWith_iff_norm_sub_le.mpr fun x₁ hx₁ x₂ hx₂ ↦ by
        simpa [Subtype.dist_eq, dist_eq_norm] using
          hf_approx.lipschitzWith.dist_le_mul ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
    set L₂ : ℝ≥0 := (N⁻¹ - c)⁻¹
    have hg_lip : LipschitzOnWith L₂ g V := by
      have hanti := hf_approx.antilipschitzWith (Or.inr hc_lt)
      refine lipschitzOnWith_iff_norm_sub_le.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
      have hdist := hanti.le_mul_dist ⟨g y₁, hg_maps y₁ hy₁⟩ ⟨g y₂, hg_maps y₂ hy₂⟩
      simpa [L₂, N, Subtype.dist_eq, dist_eq_norm, hfg y₁ hy₁, hfg y₂ hy₂] using hdist
    have hNc_lt : (N : ℝ) * c < 1 := by
      have hc' : (c : ℝ) < (N : ℝ)⁻¹ := NNReal.coe_lt_coe.mpr hc_lt
      calc (N : ℝ) * c < (N : ℝ) * (N : ℝ)⁻¹ := mul_lt_mul_of_pos_left hc' hN_pos
        _ = 1 := mul_inv_cancel₀ hN_pos.ne'
    set K₀ : ℝ := (1 - (N : ℝ) * c)⁻¹ * N
    have hK₀ : 0 ≤ K₀ := mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hNc_lt.le)) N.coe_nonneg
    have hder_all : ∀ y ∈ V, ∃ ey : X ≃L[ℝ] Y,
        (ey : X →L[ℝ] Y) = gateauxDeriv ℝ f (g y) ∧
        HasGateauxDerivAt g (ey.symm : Y →L[ℝ] X) y ∧
        gateauxDeriv ℝ g y = (ey.symm : Y →L[ℝ] X) ∧
        ‖(ey.symm : Y →L[ℝ] X)‖ ≤ K₀ := by
      intro y hy
      obtain ⟨ey, hey, hey_bound⟩ :=
        exists_cle_of_nnnorm_sub_lt e hc_lt (hU_bound (g y) (hg_maps y hy))
      have hgat_g : HasGateauxDerivAt g (ey.symm : Y →L[ℝ] X) y :=
        hasGateauxDerivAt_inv_of_lipschitz hU_open hV_open hUV hgf hfg hg_maps hg_lip hgat hy hey
      exact ⟨ey, hey, hgat_g, hgat_g.gateauxDeriv, hey_bound⟩
    refine ⟨U, V, g, hU_open, hxU, hV_open, hfxV, hUV, hInj, hgf, hfg, hg_cont,
      ⟨‖(e : X →L[ℝ] Y)‖₊ + c, L₂, hf_lip, hg_lip⟩, ?_, ?_⟩
    · intro y hy
      obtain ⟨ey, hey, hgat_g, hgd_g, _⟩ := hder_all y hy
      exact ⟨ey, hey, hgat_g, hgd_g⟩
    · intro hfU
      refine IsContGateauxDiffOn.of_hasGateauxDerivAt (g' := gateauxDeriv ℝ g) hV_open hg_cont ?_ ?_
      · intro y hy
        obtain ⟨ey, _, hgat_g, hgd_g, _⟩ := hder_all y hy
        rw [hgd_g]
        exact hgat_g
      · refine continuousOn_gateauxDeriv_inv_prod hfU hg_cont hg_maps hK₀ ?_
        intro y hy
        obtain ⟨ey, hey, _, hgd_g, hey_bound⟩ := hder_all y hy
        exact ⟨ey, hey, hgd_g, hey_bound⟩

end LocalInverse

end Papers.arxiv_2611_22939
