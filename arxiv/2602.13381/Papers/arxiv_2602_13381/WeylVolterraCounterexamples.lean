/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Kostic, "Multidimensional
   vector-valued $Z$-transform and its applications", arXiv:2602.13381,
   https://arxiv.org/abs/2602.13381v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13381.OperatorKernels

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples for Generalized Weyl Fractional Equations (`arXiv:2602.13381`)

This module formalizes the Section 4.3 (`ljeb`) counterexamples from Kostic's paper under
standard Lean axioms inside `namespace Papers.arxiv_2602_13381`:

* `movesvoltw_counterexample`: refutes the literal existence claim when the open-set resolvent
  $Z$-transform identity `zTransform1D D' S = Res` is omitted.
* `iniqvoltw_existence_counterexample`: refutes the existence half of the literal uniqueness
  claim when forcing-sequence growth hypotheses are omitted.
-/

public noncomputable section

namespace Papers.arxiv_2602_13381

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Pointwise

section Counterexamples

private lemma isClosed_graph_subtype_top {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [T2Space X] :
    IsClosed ((LinearPMap.mk (⊤ : Submodule ℂ X)
      (Submodule.subtype (⊤ : Submodule ℂ X))).graph : Set (X × X)) := by
  have heq : ((LinearPMap.mk (⊤ : Submodule ℂ X)
      (Submodule.subtype (⊤ : Submodule ℂ X))).graph : Set (X × X)) =
      {p : X × X | p.1 = p.2} := by
    ext ⟨x, y⟩; simp [LinearPMap.mem_graph_iff, eq_comm]
  rw [heq]
  exact isClosed_eq continuous_fst continuous_snd

private lemma isClosed_graph_zero_top {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [T2Space X] :
    IsClosed ((LinearPMap.mk (⊤ : Submodule ℂ X) (0 : (⊤ : Submodule ℂ X) →ₗ[ℂ] X)).graph :
      Set (X × X)) := by
  have heq : ((LinearPMap.mk (⊤ : Submodule ℂ X) (0 : (⊤ : Submodule ℂ X) →ₗ[ℂ] X)).graph :
      Set (X × X)) = {p : X × X | p.2 = 0} := by
    ext ⟨x, y⟩; simp [LinearPMap.mem_graph_iff, eq_comm]
  rw [heq]
  exact isClosed_eq continuous_snd continuous_const

private lemma resolventKernel1DVec_id_one (x : ℂ) :
    resolventKernel1DVec 1 (fun _ ↦ ContinuousLinearMap.id ℂ ℂ) 1 x = 0 := by
  rw [resolventKernel1DVec_apply]
  have hcont : ContinuousOn (fun z : ℂ ↦ z ^ ((1 : ℤ) - 1) • ContinuousLinearMap.id ℂ ℂ x)
      (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
    simpa only [sub_self, zpow_zero, one_smul] using continuousOn_const
  rw [LocallyConvex.lcsContourIntegral_circleMap_eq_lcsIntervalIntegral_of_seqComplete hcont]
  have hderiv_cont : Continuous (deriv (circleMap (0 : ℂ) 1)) := by
    rw [show deriv (circleMap (0 : ℂ) 1) = fun θ ↦ circleMap 0 1 θ * Complex.I from
      funext (deriv_circleMap 0 1)]
    fun_prop
  have hint_cont : ContinuousOn
      (fun θ ↦ deriv (circleMap (0 : ℂ) 1) θ •
        ((circleMap 0 1 θ) ^ ((1 : ℤ) - 1) • ContinuousLinearMap.id ℂ ℂ x))
      (Set.uIcc 0 (2 * Real.pi)) := by
    simpa only [sub_self, zpow_zero, one_smul] using
      hderiv_cont.continuousOn.fun_smul continuousOn_const
  have hmap := LocallyConvex.map_lcsIntervalIntegral_of_seqComplete hint_cont
    (ContinuousLinearMap.id ℂ ℂ)
  simp only [ContinuousLinearMap.id_apply, sub_self, zpow_zero, smul_eq_mul, one_mul] at hmap ⊢
  rw [hmap, intervalIntegral.integral_mul_const]
  have hftc : (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (circleMap (0 : ℂ) 1) θ) =
      circleMap (0 : ℂ) 1 (2 * Real.pi) - circleMap (0 : ℂ) 1 0 :=
    intervalIntegral.integral_deriv_eq_sub
      (fun θ _ ↦ (hasDerivAt_circleMap 0 1 θ).differentiableAt)
      (hderiv_cont.intervalIntegrable 0 (2 * Real.pi))
  rw [hftc]
  simp [circleMap, Complex.exp_two_pi_mul_I]

/-- Counterexample refuting the literal existence theorem for generalized Weyl fractional
difference equations when `zTransform1D D' S = Res` is not assumed: on `X = ℂ` with `s = 1`,
`A0 = id`, `A 0 = 0` (domain `⊤`), `C = id`, `a = 0`, `m = 1`, `k0 = 0`, `kshift = 0`, `D' = {1}`,
`r = 1`, `Ω = {z | 1 / 2 < ‖z‖ < 2}`, `f = δ_0`, and `Res z = id`, every standing and local
hypothesis holds, yet `S 1 = 0`, `u = opDiscreteConv1D D' Set.univ S f = 0`, and `u` is not a
strong solution. -/
theorem movesvoltw_counterexample :
    let A0 : ℂ →ₗ.[ℂ] ℂ := { domain := ⊤, toFun := Submodule.subtype ⊤ }
    let A : Fin 1 → (ℂ →ₗ.[ℂ] ℂ) := fun _ ↦ { domain := ⊤, toFun := 0 }
    let C : ℂ →L[ℂ] ℂ := ContinuousLinearMap.id ℂ ℂ
    let a : Fin 1 → ℕ → ℂ := fun _ _ ↦ 0
    let m : Fin 1 → ℕ := fun _ ↦ 1
    let k0 : ℤ := 0
    let kshift : Fin 1 → ℤ := fun _ ↦ 0
    let D' : Set ℤ := {1}
    let r : ℝ := 1
    let Ω : Set ℂ := {z : ℂ | (1 / 2 : ℝ) < ‖z‖ ∧ ‖z‖ < 2}
    let f : ℤ → ℂ := fun k ↦ if k = 0 then 1 else 0
    let Res : ℂ → (ℂ →L[ℂ] ℂ) := fun _ ↦ ContinuousLinearMap.id ℂ ℂ
    let hRes_cont : ∀ x : ℂ, ContinuousOn (fun z ↦ Res z x) (Metric.sphere 0 r) :=
      fun _ ↦ continuousOn_const
    let S : ℤ → (ℂ →L[ℂ] ℂ) := resolventKernel1D r Res zero_lt_one hRes_cont
    IsClosed (A0.graph : Set (ℂ × ℂ)) ∧
      (∀ w, IsClosed ((A w).graph : Set (ℂ × ℂ))) ∧
      IsOpen Ω ∧ Metric.sphere (0 : ℂ) r ⊆ Ω ∧ D'.Nonempty ∧
      (∀ z ∈ Ω, IsCResolvent (weylVolterraPencilOp A0 A a m k0 kshift z) C (Res z)) ∧
      (∀ x : ℂ, DifferentiableOn ℂ (fun z ↦ Res z x) Ω) ∧
      (∀ (k : ℤ) (p : Seminorm ℂ ℂ), Continuous p →
        Summable fun l : {l : ℤ // k - l ∈ D'} ↦
          r ^ (k - l.1) * sSup ((fun lam ↦ p (Res lam (f l.1))) '' Metric.sphere 0 r)) ∧
      (∀ (k : ℤ) (p : Seminorm ℂ ℂ), Continuous p →
        Summable fun l : {l : ℤ // k - l ∈ D'} ↦
          r ^ (k - l.1) *
            sSup ((fun lam ↦ p (applyLinearPMap A0 (Res lam (f l.1)))) '' Metric.sphere 0 r)) ∧
      (∀ (w : Fin 1) (k : ℤ) (p : Seminorm ℂ ℂ), Continuous p →
        Summable fun l : {l : ℤ // k - l ∈ D'} ↦
          r ^ (k - l.1) *
            sSup ((fun lam ↦ p (applyLinearPMap (A w) (Res lam (f l.1)))) '' Metric.sphere 0 r)) ∧
      (∀ (k : ℤ) (w : Fin 1) (p : Seminorm ℂ ℂ), Continuous p →
        Summable fun q : ℕ ↦ ‖a w q‖ *
          ∑' l : {l : ℤ // k - (q : ℤ) - l ∈ D'},
            r ^ (k - l.1 - (q : ℤ)) *
              sSup ((fun lam ↦ p (Res lam (f l.1))) '' Metric.sphere 0 r)) ∧
      HasZTransform1DOn Set.univ Ω f ∧
      (∀ w, HasScalarZTransform1DOn (Set.Ici 0) Ω (fun k ↦ a w k.toNat)) ∧
      HasZTransform1DOn D' Ω S ∧
      HasZTransform1DOn D' Ω (fun k ↦ S k) ∧
      (∀ _w : Fin 1, HasZTransform1DOn D' Ω (fun _ ↦ (0 : ℂ →L[ℂ] ℂ))) ∧
      ¬ IsWeylVolterraSol A0 A C a m k0 kshift f (opDiscreteConv1D D' Set.univ S f) := by
  intro A0 A C a m k0 kshift D' r Ω f Res hRes_cont S
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hΩ_ne : Ω.Nonempty := ⟨1, by norm_num [Ω]⟩
  have hΩ_ne0 : ∀ z ∈ Ω, z ≠ 0 := fun z hz h0 ↦ by
    have h1 := hz.1; rw [h0, norm_zero] at h1; linarith
  have hsphere : Metric.sphere (0 : ℂ) r ⊆ Ω := fun z hz ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hz; exact ⟨by linarith, by linarith⟩
  have hfin_fiber (c : ℤ) : Finite {l : ℤ // c - l ∈ D'} :=
    ((Set.finite_singleton (c - 1)).subset (show {l : ℤ | c - l ∈ D'} ⊆ {c - 1} from fun l hl ↦ by
      simp only [Set.mem_ofPred_eq, D', Set.mem_singleton_iff] at hl ⊢; omega)).to_subtype
  have hS1 : ∀ x : ℂ, S 1 x = 0 := fun x ↦ by
    rw [show S 1 x = resolventKernel1DVec 1 Res 1 x from resolventKernel1D_apply _ _ _ _ 1 x]
    exact resolventKernel1DVec_id_one x
  have hres : ∀ z ∈ Ω, IsCResolvent (weylVolterraPencilOp A0 A a m k0 kshift z) C (Res z) := by
    intro z _
    have hpencil : ∀ (x : ℂ) (hx : x ∈ (weylVolterraPencilOp A0 A a m k0 kshift z).domain),
        weylVolterraPencilOp A0 A a m k0 kshift z ⟨x, hx⟩ = x := fun x hx ↦ by
      rw [weylVolterraPencilOp_apply]; simp [A0, A, k0]
    refine (isCResolvent_def _ _ _).2 ⟨?_, fun x ↦ ⟨?_, ?_⟩⟩
    · rw [Submodule.eq_bot_iff]
      rintro x ⟨⟨y, hy⟩, hy0, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hy0
      simpa [hpencil y hy] using hy0
    · rw [mem_weylVolterraPencilOp_domain_iff]; exact ⟨trivial, fun _ ↦ trivial⟩
    · exact hpencil x _
  have hf_zt : HasZTransform1DOn Set.univ Ω f :=
    (hasZTransform1DOn_def _ _ _).2 ⟨⟨0, trivial⟩, hΩ_ne,
      fun z hz _ _ h0 ↦ absurd h0 (hΩ_ne0 z hz), fun p _ z _ ↦
        summable_of_ne_finset_zero (s := {(⟨0, trivial⟩ : (Set.univ : Set ℤ))}) fun k hk ↦ by
          have hk0 : k.1 ≠ 0 := fun h ↦ hk (Finset.mem_singleton.2 (Subtype.ext h))
          simp [f, hk0]⟩
  have ha_zt : ∀ w, HasScalarZTransform1DOn (Set.Ici 0) Ω (fun k ↦ a w k.toNat) := fun _ ↦
    (hasScalarZTransform1DOn_def _ _ _).2 ⟨⟨0, Set.mem_Ici.2 le_rfl⟩, hΩ_ne,
      fun z hz _ _ h0 ↦ absurd h0 (hΩ_ne0 z hz), fun _ _ ↦ by simp [a]⟩
  have _ : Finite D' := (Set.finite_singleton (1 : ℤ)).to_subtype
  have hS_zt : HasZTransform1DOn D' Ω S := (hasZTransform1DOn_def _ _ _).2
    ⟨⟨1, rfl⟩, hΩ_ne, fun z hz _ _ h0 ↦ absurd h0 (hΩ_ne0 z hz), fun _ _ _ _ ↦ Summable.of_finite⟩
  have h0_zt : HasZTransform1DOn D' Ω (fun _ ↦ (0 : ℂ →L[ℂ] ℂ)) := (hasZTransform1DOn_def _ _ _).2
    ⟨⟨1, rfl⟩, hΩ_ne, fun z hz _ _ h0 ↦ absurd h0 (hΩ_ne0 z hz), fun _ _ _ _ ↦ Summable.of_finite⟩
  refine ⟨isClosed_graph_subtype_top, fun _ ↦ isClosed_graph_zero_top, hΩ_open, hsphere,
    ⟨1, rfl⟩, hres, fun _ ↦ differentiableOn_const _,
    fun k _ _ ↦ by have _ := hfin_fiber k; exact Summable.of_finite,
    fun k _ _ ↦ by have _ := hfin_fiber k; exact Summable.of_finite,
    fun _ k _ _ ↦ by have _ := hfin_fiber k; exact Summable.of_finite,
    fun _ _ _ _ ↦ by simp [a], hf_zt, ha_zt, hS_zt, hS_zt, fun _ ↦ h0_zt, fun hsol ↦ ?_⟩
  obtain ⟨_, _, _, heq⟩ := (isWeylVolterraSol_def _ _ _ _ _ _ _ _ _).1 hsol
  obtain ⟨hdom, h0, heq0⟩ := heq 0
  have hu0 : opDiscreteConv1D D' Set.univ S f k0 = 0 := by
    rw [opDiscreteConv1D_apply]
    refine (tsum_congr fun l ↦ ?_).trans tsum_zero
    have hl1 : k0 - l.1 = 1 := Set.mem_singleton_iff.1 l.2.2
    rw [hl1, hS1]
  simp only [Fin.sum_univ_one, A, A0, LinearPMap.mk_apply, LinearMap.zero_apply, zero_add,
    Submodule.coe_subtype, hu0, C, ContinuousLinearMap.id_apply, f, ↓reduceIte] at heq0
  exact zero_ne_one heq0

/-- Counterexample refuting the existence half of the literal uniqueness theorem for generalized
Weyl fractional difference equations: with `X = ℂ`, `s = 1`, `A0 = id`, `A 0 = 0` (domain `⊤`),
`C = id`, `a = 0`, `m = 1`, `k0 = 0`, `kshift = 0`, `Ω = {z | 1 / 2 < ‖z‖ < 2}`, and `f ≡ 1`,
the pencil is injective on `Ω`, yet no solution exists in `uniqWeylVolterraOn A0 A Ω`. -/
theorem iniqvoltw_existence_counterexample :
    let A0 : ℂ →ₗ.[ℂ] ℂ := { domain := ⊤, toFun := Submodule.subtype ⊤ }
    let A : Fin 1 → (ℂ →ₗ.[ℂ] ℂ) := fun _ ↦ { domain := ⊤, toFun := 0 }
    let C : ℂ →L[ℂ] ℂ := ContinuousLinearMap.id ℂ ℂ
    let a : Fin 1 → ℕ → ℂ := fun _ _ ↦ 0
    let m : Fin 1 → ℕ := fun _ ↦ 1
    let k0 : ℤ := 0
    let kshift : Fin 1 → ℤ := fun _ ↦ 0
    let Ω : Set ℂ := {z : ℂ | (1 / 2 : ℝ) < ‖z‖ ∧ ‖z‖ < 2}
    let f : ℤ → ℂ := fun _ ↦ 1
    IsClosed (A0.graph : Set (ℂ × ℂ)) ∧
      (∀ w, IsClosed ((A w).graph : Set (ℂ × ℂ))) ∧
      IsOpen Ω ∧ Ω.Nonempty ∧
      (∀ w, HasScalarZTransform1DOn (Set.Ici 0) Ω (fun k ↦ a w k.toNat)) ∧
      (∀ z ∈ Ω, (weylVolterraPencilOp A0 A a m k0 kshift z).ker = ⊥) ∧
      ¬ ∃ u ∈ uniqWeylVolterraOn A0 A Ω, IsWeylVolterraSol A0 A C a m k0 kshift f u := by
  intro A0 A C a m k0 kshift Ω f
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hΩ_ne : Ω.Nonempty := ⟨1, by norm_num [Ω]⟩
  have hΩ_ne0 : ∀ z ∈ Ω, z ≠ 0 := fun z hz h0 ↦ by
    have h1 := hz.1; rw [h0, norm_zero] at h1; linarith
  have ha_zt : ∀ w, HasScalarZTransform1DOn (Set.Ici 0) Ω (fun k ↦ a w k.toNat) := fun _ ↦
    (hasScalarZTransform1DOn_def _ _ _).2 ⟨⟨0, Set.mem_Ici.2 le_rfl⟩, hΩ_ne,
      fun z hz _ _ h0 ↦ absurd h0 (hΩ_ne0 z hz), fun _ _ ↦ by simp [a]⟩
  have hinj : ∀ z ∈ Ω, (weylVolterraPencilOp A0 A a m k0 kshift z).ker = ⊥ := fun z _ ↦ by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨⟨y, hy⟩, hy0, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hy0
    change weylVolterraPencilOp A0 A a m k0 kshift z ⟨y, hy⟩ = 0 at hy0
    rw [weylVolterraPencilOp_apply] at hy0
    simpa [A0, A, k0] using hy0
  refine ⟨isClosed_graph_subtype_top, fun _ ↦ isClosed_graph_zero_top, hΩ_open, hΩ_ne,
    ha_zt, hinj, ?_⟩
  rintro ⟨u, hu_mem, hu_sol⟩
  obtain ⟨_, _, _, heq⟩ := (isWeylVolterraSol_def _ _ _ _ _ _ _ _ _).1 hu_sol
  have hu_one : ∀ k : ℤ, u k = 1 := fun k ↦ by
    obtain ⟨_, _, hk⟩ := heq k; simpa [A0, A, k0, C, f] using hk
  have hsum := ((hasZTransform1DOn_def _ _ _).1 (mem_uniqWeylVolterraOn_iff.1 hu_mem).1).2.2.2
    (normSeminorm ℂ ℂ) continuous_norm 1 (by norm_num [Ω])
  let g : ℕ → (Set.univ : Set ℤ) := fun n ↦ ⟨(n : ℤ), trivial⟩
  have h1 : Summable (fun _ : ℕ ↦ (1 : ℝ)) :=
    (hsum.comp_injective (i := g) fun _ _ h ↦ Int.ofNat.inj (congrArg Subtype.val h)).congr
      fun n ↦ by simp [g, hu_one]
  have hlim := h1.tendsto_atTop_zero
  simp at hlim

end Counterexamples

end Papers.arxiv_2602_13381
