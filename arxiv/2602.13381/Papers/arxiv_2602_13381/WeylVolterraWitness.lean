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

public import Papers.arxiv_2602_13381.WeylVolterra

/-!
# Weyl-Volterra Existence Non-Vacuity Witness (`arXiv:2602.13381`)

This module formalizes the concrete Banach-space non-vacuity witness
`movesvoltw_repaired_nonvacuous` for the sharp repaired existence theorem `movesvoltw_repaired` in
Section 4.3 (`ljeb`) of Kostic's paper under standard Lean axioms inside
`namespace Papers.arxiv_2602_13381`.
-/

public noncomputable section

namespace Papers.arxiv_2602_13381

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Pointwise

section Helpers

private lemma isClosed_graph_smul_subtype {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [ContinuousSMul ℂ X] [T2Space X] (c : ℂ) :
    IsClosed ((LinearPMap.mk (⊤ : Submodule ℂ X)
      (c • Submodule.subtype (⊤ : Submodule ℂ X))).graph : Set (X × X)) := by
  have heq : ((LinearPMap.mk (⊤ : Submodule ℂ X)
      (c • Submodule.subtype (⊤ : Submodule ℂ X))).graph : Set (X × X)) =
      {p : X × X | c • p.1 = p.2} := by
    ext ⟨x, y⟩; simp [LinearPMap.mem_graph_iff, eq_comm]
  rw [heq]
  exact isClosed_eq ((continuous_const_smul c).comp continuous_fst) continuous_snd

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

end Helpers

section NonVacuityWitness

private def iciOneEquivNat : ℕ ≃ Set.Ici (1 : ℤ) where
  toFun j := ⟨(j : ℤ) + 1, Set.mem_Ici.2 (by omega)⟩
  invFun k := (k.1 - 1).toNat
  left_inv j := by simp
  right_inv k := Subtype.ext (by
    have hk : 1 ≤ k.1 := Set.mem_Ici.1 k.2
    have := Int.toNat_of_nonneg (show 0 ≤ k.1 - 1 by omega); dsimp; omega)

private abbrev witnessA0 (X : Type*) [AddCommGroup X] [Module ℂ X] : X →ₗ.[ℂ] X :=
  LinearPMap.mk ⊤ ((2 : ℂ) • Submodule.subtype ⊤)

private abbrev witnessA (X : Type*) [AddCommGroup X] [Module ℂ X] : Fin 1 → (X →ₗ.[ℂ] X) :=
  fun _ ↦ LinearPMap.mk ⊤ (Submodule.subtype ⊤)

private abbrev witnessa : Fin 1 → ℕ → ℂ :=
  fun _ q ↦ if q = 0 then 1 else 0

private abbrev witnessRes (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (z : ℂ) :
    X →L[ℂ] X :=
  (z + 1)⁻¹ • ContinuousLinearMap.id ℂ X

private abbrev witnessG (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (k : ℤ) :
    X →L[ℂ] X :=
  ((-1 : ℂ) ^ (k - 1).toNat) • ContinuousLinearMap.id ℂ X

private abbrev witnessf {X : Type*} [Zero X] (x₀ : X) (k : ℤ) : X :=
  if k = 0 then x₀ else 0

private abbrev witnessΩ : Set ℂ :=
  {z : ℂ | (2 : ℝ) < ‖z‖}

private lemma nonvacuous_isCResolvent {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] :
    (∀ z ∈ witnessΩ,
      IsCResolvent
        (weylVolterraPencilOp (witnessA0 X) (witnessA X) witnessa
          (fun _ ↦ 1) 0 (fun _ ↦ 0) z)
        (ContinuousLinearMap.id ℂ X) (witnessRes X z)) ∧
      (∀ (x : X) (ℓ : StrongDual ℂ X),
        DifferentiableOn ℂ (fun z ↦ ℓ (witnessRes X z x)) witnessΩ) := by
  have hz_add_ne : ∀ z ∈ witnessΩ, z + 1 ≠ 0 := fun z hz h0 ↦ by
    have h1 : (2 : ℝ) < ‖z‖ := hz
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_one] at h1; linarith
  have ha_eval : ∀ z : ℂ,
      scalarZTransform1D (Set.Ici 0) (fun k ↦ witnessa 0 k.toNat) z = 1 := fun z ↦ by
    rw [scalarZTransform1D_apply, tsum_eq_single (⟨0, Set.mem_Ici.2 le_rfl⟩ : Set.Ici (0 : ℤ))]
    · simp [witnessa]
    · intro k hk
      have hk0 : k.1.toNat ≠ 0 := fun h ↦ hk (Subtype.ext (by
        have h1 := Int.toNat_of_nonneg (Set.mem_Ici.1 k.2); change k.1 = 0; omega))
      simp [witnessa, hk0]
  have hres : ∀ z ∈ witnessΩ,
      IsCResolvent
        (weylVolterraPencilOp (witnessA0 X) (witnessA X) witnessa
          (fun _ ↦ 1) 0 (fun _ ↦ 0) z)
        (ContinuousLinearMap.id ℂ X) (witnessRes X z) := by
    intro z hz
    have hpencil : ∀ (x : X)
        (hx : x ∈ (weylVolterraPencilOp (witnessA0 X) (witnessA X) witnessa
          (fun _ ↦ 1) 0 (fun _ ↦ 0) z).domain),
        weylVolterraPencilOp (witnessA0 X) (witnessA X) witnessa
          (fun _ ↦ 1) 0 (fun _ ↦ 0) z ⟨x, hx⟩ = (z + 1) • x := fun x hx ↦ by
      rw [weylVolterraPencilOp_apply, Fin.sum_univ_one, ha_eval z]
      simp only [witnessA0, witnessA, zpow_zero, one_smul, LinearPMap.mk_apply,
        LinearMap.smul_apply, Submodule.coe_subtype, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, tsub_zero, pow_one, Nat.choose_zero_right, Nat.cast_one, mul_one, tsub_self,
        pow_zero, Nat.choose_self, zpow_one, one_mul, Nat.cast_zero]
      rw [← add_smul]; congr 1; ring
    refine (isCResolvent_def _ _ _).2 ⟨?_, fun x ↦ ⟨?_, ?_⟩⟩
    · rw [Submodule.eq_bot_iff]
      rintro x ⟨⟨y, hy⟩, hy0, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hy0
      change weylVolterraPencilOp (witnessA0 X) (witnessA X) witnessa
        (fun _ ↦ 1) 0 (fun _ ↦ 0) z ⟨y, hy⟩ = 0 at hy0
      rw [hpencil y hy, smul_eq_zero] at hy0
      exact hy0.resolve_left (hz_add_ne z hz)
    · rw [mem_weylVolterraPencilOp_domain_iff]; exact ⟨trivial, fun _ ↦ trivial⟩
    · rw [hpencil, show witnessRes X z x = (z + 1)⁻¹ • x from rfl, smul_smul,
        mul_inv_cancel₀ (hz_add_ne z hz), one_smul]; rfl
  have hRes_wholo : ∀ (x : X) (ℓ : StrongDual ℂ X),
      DifferentiableOn ℂ (fun z ↦ ℓ (witnessRes X z x)) witnessΩ := fun x ℓ ↦ by
    rw [show (fun z ↦ ℓ (witnessRes X z x)) = fun z ↦ (z + 1)⁻¹ * ℓ x from
      funext fun z ↦ by simp [witnessRes, map_smul, smul_eq_mul]]
    exact ((differentiableOn_id.add (differentiableOn_const 1)).inv
      (fun z hz ↦ hz_add_ne z hz)).mul (differentiableOn_const _)
  exact ⟨hres, hRes_wholo⟩

private lemma nonvacuous_zTransform_kernel {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] [CompleteSpace X] (hr : (0 : ℝ) < 3)
    (hRes_cont : ∀ x : X,
      ContinuousOn (fun z ↦ witnessRes X z x) (Metric.sphere (0 : ℂ) (3 : ℝ))) :
    (∀ k ∈ Set.Ici (1 : ℤ), ∀ x : X,
      resolventKernel1DVec 3 (witnessRes X) k x ∈ (witnessA0 X).domain ∧
        applyLinearPMap (witnessA0 X) (resolventKernel1DVec 3 (witnessRes X) k x) =
          ((2 : ℂ) • witnessG X k) x) ∧
      (∀ w : Fin 1, ∀ k ∈ Set.Ici (1 : ℤ), ∀ x : X,
        resolventKernel1DVec 3 (witnessRes X) k x ∈ (witnessA X w).domain ∧
          applyLinearPMap (witnessA X w) (resolventKernel1DVec 3 (witnessRes X) k x) =
            witnessG X k x) ∧
      HasZTransform1DOn (Set.Ici 1) witnessΩ
        (resolventKernel1D 3 (witnessRes X) hr hRes_cont) ∧
      HasZTransform1DOn (Set.Ici 1) witnessΩ (fun k ↦ (2 : ℂ) • witnessG X k) ∧
      HasZTransform1DOn (Set.Ici 1) witnessΩ (witnessG X) ∧
      (∃ U ⊆ witnessΩ, IsOpen U ∧ U.Nonempty ∧
        ∀ z ∈ U, zTransform1D (Set.Ici 1) (resolventKernel1D 3 (witnessRes X) hr hRes_cont) z =
          witnessRes X z) := by
  have hΩ_open : IsOpen witnessΩ := isOpen_lt continuous_const continuous_norm
  have hΩ_ne : witnessΩ.Nonempty := ⟨(3 : ℂ), show (2 : ℝ) < ‖(3 : ℂ)‖ by norm_num⟩
  have hsphere : Metric.sphere (0 : ℂ) 3 ⊆ witnessΩ := fun z hz ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hz; change (2 : ℝ) < ‖z‖; linarith
  have hz_ne0 : ∀ z ∈ witnessΩ, z ≠ 0 := fun z hz h0 ↦ by
    have h1 : (2 : ℝ) < ‖z‖ := hz; rw [h0, norm_zero] at h1; linarith
  have hG_zt : HasZTransform1DOn (Set.Ici 1) witnessΩ (witnessG X) := by
    refine (hasZTransform1DOn_def _ _ _).2
      ⟨⟨1, Set.mem_Ici.2 le_rfl⟩, hΩ_ne, fun z hz _ _ h0 ↦ absurd h0 (hz_ne0 z hz),
        fun p _ z hz ↦ ?_⟩
    have hz1 : 1 < ‖z‖ := by have h1 : (2 : ℝ) < ‖z‖ := hz; linarith
    have hz_pos : 0 < ‖z‖ := by linarith
    rw [← iciOneEquivNat.summable_iff]
    refine ((summable_geometric_of_lt_one (inv_nonneg.2 hz_pos.le)
      (inv_lt_one_of_one_lt₀ hz1)).mul_left (p (ContinuousLinearMap.id ℂ X) * ‖z‖⁻¹)).congr
      fun j ↦ ?_
    dsimp only [Function.comp_apply, witnessG, iciOneEquivNat, Equiv.coe_fn_mk]
    rw [map_smul_eq_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      show -((j : ℤ) + 1) = -((j + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, inv_pow, pow_succ']; ring
  have hG_eval : ∀ z ∈ witnessΩ, zTransform1D (Set.Ici 1) (witnessG X) z = witnessRes X z :=
    fun z hz ↦ by
    ext x
    rw [zTransform1D_eval_of_clm hG_zt hz x, zTransform1D_apply, ← iciOneEquivNat.tsum_eq]
    have hz1 : 1 < ‖z‖ := by have h1 : (2 : ℝ) < ‖z‖ := hz; linarith
    have hlt1 : ‖-z⁻¹‖ < 1 := by rw [norm_neg, norm_inv]; exact inv_lt_one_of_one_lt₀ hz1
    have hrew : (fun j : ℕ ↦
        z ^ (-(iciOneEquivNat j).1) • witnessG X (iciOneEquivNat j).1 x) =
        fun j : ℕ ↦ (z⁻¹ * (-z⁻¹) ^ j) • x := funext fun j ↦ by
      dsimp only [iciOneEquivNat, Equiv.coe_fn_mk, witnessG]
      rw [show (j : ℤ) + 1 - 1 = (j : ℤ) by omega, Int.toNat_natCast, smul_apply,
        ContinuousLinearMap.id_apply, smul_smul,
        show -((j : ℤ) + 1) = -((j + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, ← inv_pow, pow_succ', neg_eq_neg_one_mul, mul_pow]
      congr 1; ring
    rw [hrew, ((summable_geometric_of_norm_lt_one hlt1).mul_left z⁻¹).tsum_smul_const x,
      tsum_mul_left, tsum_geometric_of_norm_lt_one hlt1]
    change (z⁻¹ * (1 - -z⁻¹)⁻¹) • x = (z + 1)⁻¹ • x
    congr 1
    rw [sub_neg_eq_add, ← mul_inv, mul_add, mul_one, mul_inv_cancel₀ (hz_ne0 z hz), add_comm]
  have hS_eq_G : ∀ k ∈ Set.Ici (1 : ℤ),
      resolventKernel1D 3 (witnessRes X) hr hRes_cont k = witnessG X k := fun k hk ↦ by
    ext x
    have hGx := inversion_zTransform1D hr hsphere (hasZTransform1DOn_eval_of_clm hG_zt x) k hk
    rw [resolventKernel1D_apply, resolventKernel1DVec_apply, hGx]
    congr 1
    refine LocallyConvex.lcsContourIntegral_congr_of_seqComplete
      (LocallyConvex.isPiecewiseC1On_circleMap 0 3) ?_ fun z hz ↦ ?_
    · refine ((continuousOn_id.zpow₀ (k - 1) fun z hz ↦ Or.inl (hz_ne0 z (hsphere hz))).fun_smul
        (hRes_cont x)).mono ?_
      rintro _ ⟨θ, _, rfl⟩; simp
    · obtain ⟨θ, _, rfl⟩ := hz
      have hmem : circleMap (0 : ℂ) 3 θ ∈ witnessΩ := hsphere (by simp)
      rw [← zTransform1D_eval_of_clm hG_zt hmem x, hG_eval _ hmem]
  have hS_zt : HasZTransform1DOn (Set.Ici 1) witnessΩ
      (resolventKernel1D 3 (witnessRes X) hr hRes_cont) := by
    have h1 := (hasZTransform1DOn_def _ _ _).1 hG_zt
    exact (hasZTransform1DOn_def _ _ _).2 ⟨h1.1, h1.2.1, h1.2.2.1, fun p hp z hz ↦
      (h1.2.2.2 p hp z hz).congr fun k ↦ by rw [hS_eq_G k.1 k.2]⟩
  have hA0S_zt : HasZTransform1DOn (Set.Ici 1) witnessΩ (fun k ↦ (2 : ℂ) • witnessG X k) := by
    have h1 := (hasZTransform1DOn_def _ _ _).1 hG_zt
    exact (hasZTransform1DOn_def _ _ _).2 ⟨h1.1, h1.2.1, h1.2.2.1, fun p hp z hz ↦
      ((h1.2.2.2 p hp z hz).mul_left ‖(2 : ℂ)‖).congr fun k ↦ by
        rw [show p ((2 : ℂ) • witnessG X k.1) = ‖(2 : ℂ)‖ * p (witnessG X k.1) from
          map_smul_eq_mul p (2 : ℂ) (witnessG X k.1), mul_assoc]⟩
  have hA0S_eq : ∀ k ∈ Set.Ici (1 : ℤ), ∀ x : X,
      resolventKernel1DVec 3 (witnessRes X) k x ∈ (witnessA0 X).domain ∧
        applyLinearPMap (witnessA0 X) (resolventKernel1DVec 3 (witnessRes X) k x) =
          ((2 : ℂ) • witnessG X k) x :=
    fun k hk x ↦ ⟨trivial, by
      rw [← resolventKernel1D_apply 3 (witnessRes X) hr hRes_cont k x, hS_eq_G k hk,
        applyLinearPMap_of_mem (show witnessG X k x ∈ (witnessA0 X).domain from trivial)]
      rfl⟩
  have hAS_eq : ∀ w : Fin 1, ∀ k ∈ Set.Ici (1 : ℤ), ∀ x : X,
      resolventKernel1DVec 3 (witnessRes X) k x ∈ (witnessA X w).domain ∧
        applyLinearPMap (witnessA X w) (resolventKernel1DVec 3 (witnessRes X) k x) =
          witnessG X k x :=
    fun w k hk x ↦ ⟨trivial, by
      rw [Subsingleton.elim w 0, ← resolventKernel1D_apply 3 (witnessRes X) hr hRes_cont k x,
        hS_eq_G k hk,
        applyLinearPMap_of_mem (show witnessG X k x ∈ (witnessA X 0).domain from trivial)]
      rfl⟩
  have hU_eq : ∃ U ⊆ witnessΩ, IsOpen U ∧ U.Nonempty ∧
      ∀ z ∈ U, zTransform1D (Set.Ici 1) (resolventKernel1D 3 (witnessRes X) hr hRes_cont) z =
        witnessRes X z :=
    ⟨witnessΩ, Subset.rfl, hΩ_open, hΩ_ne, fun z hz ↦ by
      rw [zTransform1D_apply, ← hG_eval z hz, zTransform1D_apply]
      exact tsum_congr fun k ↦ by rw [hS_eq_G k.1 k.2]⟩
  exact ⟨hA0S_eq, hAS_eq, hS_zt, hA0S_zt, hG_zt, hU_eq⟩

private lemma nonvacuous_summability_bounds {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x₀ : X) :
    HasZTransform1DOn Set.univ witnessΩ (witnessf x₀) ∧
      (∀ w, HasScalarZTransform1DOn (Set.Ici 0) witnessΩ (fun k ↦ witnessa w k.toNat)) := by
  have hΩ_ne : witnessΩ.Nonempty := ⟨(3 : ℂ), show (2 : ℝ) < ‖(3 : ℂ)‖ by norm_num⟩
  have hz_ne0 : ∀ z ∈ witnessΩ, z ≠ 0 := fun z hz h0 ↦ by
    have h1 : (2 : ℝ) < ‖z‖ := hz; rw [h0, norm_zero] at h1; linarith
  have hf_zt : HasZTransform1DOn Set.univ witnessΩ (witnessf x₀) :=
    (hasZTransform1DOn_def _ _ _).2
      ⟨⟨0, trivial⟩, hΩ_ne, fun z hz _ _ h0 ↦ absurd h0 (hz_ne0 z hz), fun p _ z _ ↦
        summable_of_ne_finset_zero (s := {(⟨0, trivial⟩ : (Set.univ : Set ℤ))}) fun k hk ↦ by
          have hk0 : k.1 ≠ 0 := fun h ↦ hk (Finset.mem_singleton.2 (Subtype.ext h))
          simp [witnessf, hk0]⟩
  have ha_zt : ∀ w, HasScalarZTransform1DOn (Set.Ici 0) witnessΩ (fun k ↦ witnessa w k.toNat) :=
    fun _ ↦ (hasScalarZTransform1DOn_def _ _ _).2 ⟨⟨0, Set.mem_Ici.2 le_rfl⟩, hΩ_ne,
      fun z hz _ _ h0 ↦ absurd h0 (hz_ne0 z hz), fun _ _ ↦
        summable_of_ne_finset_zero (s := {(⟨0, Set.mem_Ici.2 le_rfl⟩ : Set.Ici (0 : ℤ))})
          fun k hk ↦ by
            have hk0 : k.1.toNat ≠ 0 := fun h ↦ hk (Finset.mem_singleton.2 (Subtype.ext (by
              have h1 := Int.toNat_of_nonneg (Set.mem_Ici.1 k.2); change k.1 = 0; omega)))
            simp [witnessa, hk0]⟩
  exact ⟨hf_zt, ha_zt⟩

/-- Concrete non-vacuity witness for `movesvoltw_repaired`: in any complex Banach space `X` with
`s = 1`, `A0 = 2 • id`, `A 0 = id`, `C = id`, `a 0 = δ_0`, `m 0 = 1`, `k0 = 0`, `kshift 0 = 0`,
`D' = Set.Ici 1`, `r = 3`, `Ω = V = {z | 2 < ‖z‖}`, `Res z = (z + 1)⁻¹ • id`, and `f = δ_0 • x₀`,
every hypothesis of `movesvoltw_repaired` is jointly satisfied and yields a strong solution. -/
theorem movesvoltw_repaired_nonvacuous {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] [CompleteSpace X] (x₀ : X) :
    let A0 : X →ₗ.[ℂ] X := LinearPMap.mk ⊤ ((2 : ℂ) • Submodule.subtype ⊤)
    let A : Fin 1 → (X →ₗ.[ℂ] X) := fun _ ↦ LinearPMap.mk ⊤ (Submodule.subtype ⊤)
    let C : X →L[ℂ] X := ContinuousLinearMap.id ℂ X
    let a : Fin 1 → ℕ → ℂ := fun _ q ↦ if q = 0 then 1 else 0
    let m : Fin 1 → ℕ := fun _ ↦ 1
    let k0 : ℤ := 0
    let kshift : Fin 1 → ℤ := fun _ ↦ 0
    let r : ℝ := 3
    let D' : Set ℤ := Set.Ici 1
    let f : ℤ → X := fun k ↦ if k = 0 then x₀ else 0
    let Res : ℂ → (X →L[ℂ] X) := fun z ↦ (z + 1)⁻¹ • ContinuousLinearMap.id ℂ X
    have hRes_cont : ∀ x : X, ContinuousOn (fun z ↦ Res z x) (Metric.sphere 0 r) := fun _ ↦ by
      refine ((continuousOn_id.add continuousOn_const).inv₀ fun z hz h0 ↦ ?_).smul
        continuousOn_const
      have h0' : z + 1 = 0 := h0
      rw [Metric.mem_sphere, dist_zero_right, eq_neg_of_add_eq_zero_left h0', norm_neg,
        norm_one] at hz
      norm_num [r] at hz
    IsWeylVolterraSol A0 A C a m k0 kshift f
      (opDiscreteConv1D D' Set.univ (resolventKernel1D r Res (by norm_num) hRes_cont) f) := by
  intro A0 A C a m k0 kshift r D' f Res hRes_cont
  let Ω : Set ℂ := witnessΩ
  have hr : 0 < r := by norm_num [r]
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  have hsphere : Metric.sphere (0 : ℂ) r ⊆ Ω := fun z hz ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hz; change (2 : ℝ) < ‖z‖; linarith
  obtain ⟨hres, hRes_wholo⟩ := nonvacuous_isCResolvent (X := X)
  obtain ⟨hA0S_eq, hAS_eq, hS_zt, hA0S_zt, hG_zt, hU_eq⟩ :=
    nonvacuous_zTransform_kernel hr hRes_cont
  obtain ⟨hf_zt, ha_zt⟩ := nonvacuous_summability_bounds x₀
  have hmain := movesvoltw_repaired (s := 1) (Ω := Ω) (V := Ω)
    (isClosed_graph_smul_subtype (2 : ℂ))
    (fun _ ↦ isClosed_graph_subtype_top) C a m k0 kshift f hr hΩ_open Subset.rfl hsphere
    ⟨1, Set.mem_Ici.2 le_rfl⟩ Res hres hRes_wholo
    (fun k ↦ (2 : ℂ) • witnessG X k) (fun _ ↦ witnessG X) hA0S_eq hAS_eq
    hf_zt ha_zt hS_zt hA0S_zt (fun _ ↦ hG_zt) hU_eq
  convert hmain

end NonVacuityWitness

end Papers.arxiv_2602_13381
