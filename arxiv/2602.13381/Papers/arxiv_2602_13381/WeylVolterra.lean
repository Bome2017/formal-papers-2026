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
public import Papers.arxiv_2602_13381.WeylVolterraUniq

/-!
# Existence for Generalized Weyl Fractional Difference Equations (`arXiv:2602.13381`)

This module formalizes the sharp repaired existence theorem for generalized Weyl fractional
difference equations from Section 4.3 (`ljeb`) of Kostic's paper under standard Lean axioms inside
`namespace Papers.arxiv_2602_13381`:

* `movesvoltw_repaired`: the sharp repaired existence theorem via operator discrete convolution
  with the resolvent kernel.

See `WeylVolterraUniq.lean` for `uniqWeylVolterraOn_submodule` and `iniqvoltw_repaired`,
`WeylVolterraCounterexamples.lean` for counterexamples refuting the literal un-repaired claims,
`WeylVolterraWitness.lean` for the non-vacuity witness, and `WeylVolterraExamples.lean` for the
two-term examples.
-/

public noncomputable section

namespace Papers.arxiv_2602_13381

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Pointwise

section RepairedSection43

private lemma add_univ_of_nonempty_1d {D' : Set ℤ} (hD' : D'.Nonempty) :
    D' + (Set.univ : Set ℤ) = Set.univ := by
  ext k; obtain ⟨d, hd⟩ := hD'
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨d, hd, k - d, trivial, add_sub_cancel d k⟩⟩

private lemma seminorm_tsum_le {ι X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (p : Seminorm ℂ X) (hp : Continuous p) {v : ι → X} (hv : Summable v)
    (hpv : Summable fun i ↦ p (v i)) : p (∑' i, v i) ≤ ∑' i, p (v i) :=
  le_of_tendsto (hp.continuousAt.tendsto.comp hv.hasSum) (Eventually.of_forall fun s ↦
    (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) s _).trans
      (hpv.sum_le_tsum s fun _ _ ↦ apply_nonneg p _))

private lemma ne_zero_of_hasZTransform1DOn_univ_loc {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {Ω : Set ℂ} {u : ℤ → X}
    (hu : HasZTransform1DOn Set.univ Ω u) {z : ℂ} (hz : z ∈ Ω) : z ≠ 0 := fun hz0 ↦ by
  have hle : (1 : ℤ) ≤ 0 :=
    ((hasZTransform1DOn_def Set.univ Ω u).1 hu).2.2.1 z hz 1 (Set.mem_univ 1) hz0
  omega

private def shiftUnivEquiv_loc (j : ℤ) : (Set.univ : Set ℤ) ≃ (Set.univ : Set ℤ) where
  toFun k := ⟨k.1 + j, trivial⟩
  invFun m := ⟨m.1 - j, trivial⟩
  left_inv k := Subtype.ext (add_sub_cancel_right k.1 j)
  right_inv m := Subtype.ext (sub_add_cancel m.1 j)

private lemma hasZTransform1DOn_shift_univ_loc {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {Ω : Set ℂ} {g : ℤ → X}
    (hg : HasZTransform1DOn Set.univ Ω g) (j : ℤ) :
    HasZTransform1DOn Set.univ Ω (fun k ↦ g (k + j)) := by
  have hg_def := (hasZTransform1DOn_def Set.univ Ω g).1 hg
  refine (hasZTransform1DOn_def Set.univ Ω _).2
    ⟨hg_def.1, hg_def.2.1, hg_def.2.2.1, fun p hp z hz ↦ ?_⟩
  have hnorm0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 (ne_zero_of_hasZTransform1DOn_univ_loc hg hz)
  exact (((shiftUnivEquiv_loc j).summable_iff.2 (hg_def.2.2.2 p hp z hz)).mul_left
    (‖z‖ ^ j)).congr fun k ↦ by
      dsimp only [Function.comp_apply, shiftUnivEquiv_loc, Equiv.coe_fn_mk]
      rw [mul_left_comm, ← zpow_add₀ hnorm0, show j + -(k.1 + j) = -k.1 by ring]

private lemma hasZTransform1DOn_sub_univ_loc {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {Ω : Set ℂ} {u v : ℤ → X}
    (hu : HasZTransform1DOn Set.univ Ω u) (hv : HasZTransform1DOn Set.univ Ω v) :
    HasZTransform1DOn Set.univ Ω (fun k ↦ u k - v k) := by
  have hu' := (hasZTransform1DOn_def _ _ _).1 hu
  have hv' := (hasZTransform1DOn_def _ _ _).1 hv
  refine (hasZTransform1DOn_def _ _ _).2 ⟨hu'.1, hu'.2.1, hu'.2.2.1, fun p hp z hz ↦
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (apply_nonneg p _)
      (zpow_nonneg (norm_nonneg _) _)) (fun k ↦ ?_)
      ((hu'.2.2.2 p hp z hz).add (hv'.2.2.2 p hp z hz))⟩
  calc p (u k.1 - v k.1) * ‖z‖ ^ (-k.1)
      ≤ (p (u k.1) + p (v k.1)) * ‖z‖ ^ (-k.1) :=
        mul_le_mul_of_nonneg_right (map_sub_le_add p _ _) (zpow_nonneg (norm_nonneg _) _)
    _ = p (u k.1) * ‖z‖ ^ (-k.1) + p (v k.1) * ‖z‖ ^ (-k.1) := by ring

private def iciZeroEquivNat_loc : ℕ ≃ Set.Ici (0 : ℤ) where
  toFun j := ⟨(j : ℤ), Set.mem_Ici.2 (Int.natCast_nonneg j)⟩
  invFun k := k.1.toNat
  left_inv j := Int.toNat_natCast j
  right_inv k := Subtype.ext (Int.toNat_of_nonneg (Set.mem_Ici.1 k.2))

private def weylZShiftEquiv_loc : ↥(Set.univ : Set ℤ) × ℕ ≃ ↥(Set.univ : Set ℤ) × ℕ where
  toFun p := (⟨p.1.1 - (p.2 : ℤ), trivial⟩, p.2)
  invFun q := (⟨q.1.1 + (q.2 : ℤ), trivial⟩, q.2)
  left_inv p := Prod.ext (Subtype.ext (sub_add_cancel p.1.1 (p.2 : ℤ))) rfl
  right_inv q := Prod.ext (Subtype.ext (add_sub_cancel_right q.1.1 (q.2 : ℤ))) rfl

private lemma summable_weylDeriv_prod_loc {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {Ω : Set ℂ} {a : ℕ → ℂ} {v : ℤ → X}
    (ha : HasScalarZTransform1DOn (Set.Ici (0 : ℤ)) Ω (fun k ↦ a k.toNat))
    (hv : HasZTransform1DOn Set.univ Ω v) (p : Seminorm ℂ X) (hp : Continuous p)
    {z : ℂ} (hz : z ∈ Ω) :
    (∀ k : ℤ, Summable fun s : ℕ ↦ p (a s • v (k - (s : ℤ)))) ∧
      (∀ k : ℤ, Summable fun s : ℕ ↦ ‖a s‖ * p (v (k - (s : ℤ))) * ‖z‖ ^ (-k)) ∧
      Summable fun k : (Set.univ : Set ℤ) ↦
        ∑' s : ℕ, ‖a s‖ * p (v (k.1 - (s : ℤ))) * ‖z‖ ^ (-k.1) := by
  have hv' := (hasZTransform1DOn_def Set.univ Ω v).1 hv
  have ha' := (hasScalarZTransform1DOn_def (Set.Ici 0) Ω _).1 ha
  have hnorm0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 (ne_zero_of_hasZTransform1DOn_univ_loc hv hz)
  have ha_nat : Summable fun s : ℕ ↦ ‖a s‖ * ‖z‖ ^ (-(s : ℤ)) :=
    (iciZeroEquivNat_loc.summable_iff.2 (ha'.2.2.2 z hz)).congr fun s ↦ by
      simp [iciZeroEquivNat_loc]
  have hprod : Summable fun q : ↥(Set.univ : Set ℤ) × ℕ ↦
      (p (v q.1.1) * ‖z‖ ^ (-q.1.1)) * (‖a q.2‖ * ‖z‖ ^ (-(q.2 : ℤ))) :=
    (hv'.2.2.2 p hp z hz).mul_of_nonneg ha_nat
      (fun _ ↦ mul_nonneg (apply_nonneg p _) (zpow_nonneg (norm_nonneg _) _))
      (fun _ ↦ mul_nonneg (norm_nonneg _) (zpow_nonneg (norm_nonneg _) _))
  have hjoint : Summable fun q : ↥(Set.univ : Set ℤ) × ℕ ↦
      ‖a q.2‖ * p (v (q.1.1 - (q.2 : ℤ))) * ‖z‖ ^ (-q.1.1) :=
    (weylZShiftEquiv_loc.summable_iff.2 hprod).congr fun q ↦ by
      dsimp only [Function.comp_apply, weylZShiftEquiv_loc, Equiv.coe_fn_mk]
      calc (p (v (q.1.1 - (q.2 : ℤ))) * ‖z‖ ^ (-(q.1.1 - (q.2 : ℤ)))) *
            (‖a q.2‖ * ‖z‖ ^ (-(q.2 : ℤ)))
          = ‖a q.2‖ * p (v (q.1.1 - (q.2 : ℤ))) *
              (‖z‖ ^ (-(q.1.1 - (q.2 : ℤ))) * ‖z‖ ^ (-(q.2 : ℤ))) := by ring
        _ = ‖a q.2‖ * p (v (q.1.1 - (q.2 : ℤ))) * ‖z‖ ^ (-q.1.1) := by
            rw [← zpow_add₀ hnorm0, show -(q.1.1 - (q.2 : ℤ)) + -(q.2 : ℤ) = -q.1.1 by ring]
  have hnn : 0 ≤ fun q : ↥(Set.univ : Set ℤ) × ℕ ↦
      ‖a q.2‖ * p (v (q.1.1 - (q.2 : ℤ))) * ‖z‖ ^ (-q.1.1) := fun _ ↦
    mul_nonneg (mul_nonneg (norm_nonneg _) (apply_nonneg p _)) (zpow_nonneg (norm_nonneg _) _)
  obtain ⟨hcol, houter⟩ := (summable_prod_of_nonneg hnn).1 hjoint
  refine ⟨fun k ↦ ((hcol ⟨k, trivial⟩).mul_right (‖z‖ ^ k)).congr fun s ↦ by
      rw [map_smul_eq_mul, mul_assoc, ← zpow_add₀ hnorm0, neg_add_cancel, zpow_zero, mul_one],
    fun k ↦ hcol ⟨k, trivial⟩, houter⟩

private lemma hasZTransform1DOn_weylDeriv_loc {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X]
    [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X] [SeqCompleteSpace X]
    {Ω : Set ℂ} {a : ℕ → ℂ} {v : ℤ → X}
    (ha : HasScalarZTransform1DOn (Set.Ici (0 : ℤ)) Ω (fun k ↦ a k.toNat))
    (hv : HasZTransform1DOn Set.univ Ω v) :
    HasZTransform1DOn Set.univ Ω (weylDeriv a v) := by
  have hv' := (hasZTransform1DOn_def Set.univ Ω v).1 hv
  refine (hasZTransform1DOn_def Set.univ Ω _).2 ⟨hv'.1, hv'.2.1, hv'.2.2.1, fun p hp z hz ↦ ?_⟩
  obtain ⟨hpk, _, houter⟩ := summable_weylDeriv_prod_loc ha hv p hp hz
  refine Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (apply_nonneg p _) (zpow_nonneg (norm_nonneg _) _))
    (fun k ↦ ?_) houter
  have hv_sum : Summable fun s : ℕ ↦ a s • v (k.1 - (s : ℤ)) :=
    LocallyConvex.summable_of_countable_of_continuous_seminorm fun q hq ↦
      (summable_weylDeriv_prod_loc ha hv q hq hz).1 k.1
  rw [weylDeriv_apply]
  calc p (∑' s : ℕ, a s • v (k.1 - (s : ℤ))) * ‖z‖ ^ (-k.1)
      ≤ (∑' s : ℕ, p (a s • v (k.1 - (s : ℤ)))) * ‖z‖ ^ (-k.1) :=
        mul_le_mul_of_nonneg_right (seminorm_tsum_le p hp hv_sum (hpk k.1))
          (zpow_nonneg (norm_nonneg _) _)
    _ = ∑' s : ℕ, ‖a s‖ * p (v (k.1 - (s : ℤ))) * ‖z‖ ^ (-k.1) := by
        rw [← tsum_mul_right]
        exact tsum_congr fun s ↦ by rw [map_smul_eq_mul]

private lemma hasZTransform1DOn_weylFracDeriv_loc {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X]
    [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X] [SeqCompleteSpace X]
    {Ω : Set ℂ} {a : ℕ → ℂ} (m : ℕ) {v : ℤ → X}
    (ha : HasScalarZTransform1DOn (Set.Ici (0 : ℤ)) Ω (fun k ↦ a k.toNat))
    (hv : HasZTransform1DOn Set.univ Ω v) :
    HasZTransform1DOn Set.univ Ω (weylFracDeriv a m v) := by
  induction m with
  | zero =>
    rw [weylFracDeriv_def, Function.iterate_zero]
    change HasZTransform1DOn Set.univ Ω (weylDeriv a v)
    exact hasZTransform1DOn_weylDeriv_loc ha hv
  | succ m ih =>
    have hstep : weylFracDeriv a (m + 1) v =
        fun k ↦ weylFracDeriv a m v (k + 1) - weylFracDeriv a m v k := funext fun k ↦ by
      rw [weylFracDeriv_apply, Function.iterate_succ_apply', ← weylFracDeriv_def]; rfl
    rw [hstep]
    exact hasZTransform1DOn_sub_univ_loc (hasZTransform1DOn_shift_univ_loc ih 1) ih

private lemma summable_opDiscreteConv1D_of_hasZTransform {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [SeqCompleteSpace X] [BarrelledSpace ℂ X] {D' : Set ℤ} {Ω : Set ℂ}
    {G : ℤ → (X →L[ℂ] X)} {f : ℤ → X} (hD' : D'.Nonempty) (hG : HasZTransform1DOn D' Ω G)
    (hf : HasZTransform1DOn Set.univ Ω f) (hΩ_pt : ∃ z ∈ Ω, z ≠ 0) (k : ℤ) :
    Summable fun l : {l : ℤ // l ∈ (Set.univ : Set ℤ) ∧ k - l ∈ D'} ↦ G (k - l.1) (f l.1) := by
  obtain ⟨z₀, hz₀, hz₀_ne⟩ := hΩ_pt
  have hG_mv := (hasZTransform1DOn_iff_mv D' Ω G).1 hG
  have hf_mv := (hasZTransform1DOn_iff_mv Set.univ Ω f).1 hf
  have hΩ0_mv : ∃ z ∈ (fun z : Fin 1 → ℂ ↦ z 0) ⁻¹' Ω, ∀ i : Fin 1, z i ≠ 0 :=
    ⟨fun _ ↦ z₀, hz₀, fun _ ↦ hz₀_ne⟩
  have hk_mem : (fun _ : Fin 1 ↦ k) ∈
      (fun m : Fin 1 → ℤ ↦ m 0) ⁻¹' D' + (fun m : Fin 1 → ℤ ↦ m 0) ⁻¹' Set.univ := by
    obtain ⟨d, hd⟩ := hD'
    exact ⟨fun _ ↦ d, hd, fun _ ↦ k - d, trivial,
      funext fun i ↦ by rw [Subsingleton.elim i 0]; exact add_sub_cancel d k⟩
  let e : {l : Fin 1 → ℤ // l ∈ (fun m : Fin 1 → ℤ ↦ m 0) ⁻¹' Set.univ ∧
      (fun _ ↦ k) - l ∈ (fun m : Fin 1 → ℤ ↦ m 0) ⁻¹' D'} ≃
      {l : ℤ // l ∈ (Set.univ : Set ℤ) ∧ k - l ∈ D'} :=
    { toFun := fun l ↦ ⟨l.1 0, l.2⟩
      invFun := fun l ↦ ⟨fun _ ↦ l.1, l.2⟩
      left_inv := fun l ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
      right_inv := fun _ ↦ rfl }
  refine LocallyConvex.summable_of_countable_of_continuous_seminorm fun p hp ↦ ?_
  have hmv := hasOpDiscreteConv_of_hasZTransform hG_mv hf_mv hΩ0_mv (fun _ ↦ k) hk_mem p hp
  exact (e.symm.summable_iff.2 hmv).congr fun _ ↦ rfl

private lemma hasWeylDeriv_of_hasZTransform1DOn {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {Ω : Set ℂ} {a : ℕ → ℂ} {v : ℤ → X}
    (ha : HasScalarZTransform1DOn (Set.Ici (0 : ℤ)) Ω (fun k ↦ a k.toNat))
    (hv : HasZTransform1DOn Set.univ Ω v) {z : ℂ} (hz : z ∈ Ω) :
    HasWeylDeriv a v :=
  (hasWeylDeriv_def a v).2 fun p hp k ↦
    ((summable_weylDeriv_prod_loc ha hv p hp hz).1 k).congr fun s ↦ map_smul_eq_mul p (a s) _

private lemma movesvoltw_repaired_uniq_LHS_zt {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X]
    [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X] [SeqCompleteSpace X] [BarrelledSpace ℂ X]
    {s : ℕ} (A0 : X →ₗ.[ℂ] X) (A : Fin s → (X →ₗ.[ℂ] X)) (a : Fin s → ℕ → ℂ)
    (m : Fin s → ℕ) (k0 : ℤ) (kshift : Fin s → ℤ) (f : ℤ → X) {Ω : Set ℂ} {D' : Set ℤ}
    (hD' : D'.Nonempty) (S A0S : ℤ → (X →L[ℂ] X)) (AS : Fin s → ℤ → (X →L[ℂ] X))
    (hu_A0 : ∀ k : ℤ, opDiscreteConv1D D' Set.univ S f k ∈ A0.domain ∧
      applyLinearPMap A0 (opDiscreteConv1D D' Set.univ S f k) =
        opDiscreteConv1D D' Set.univ A0S f k)
    (hu_A : ∀ (w : Fin s) (k : ℤ), opDiscreteConv1D D' Set.univ S f k ∈ (A w).domain ∧
      applyLinearPMap (A w) (opDiscreteConv1D D' Set.univ S f k) =
        opDiscreteConv1D D' Set.univ (AS w) f k)
    (hf_zt : HasZTransform1DOn Set.univ Ω f)
    (ha_zt : ∀ w, HasScalarZTransform1DOn (Set.Ici 0) Ω (fun k ↦ a w k.toNat))
    (hS_zt : HasZTransform1DOn D' Ω S) (hA0S_zt : HasZTransform1DOn D' Ω A0S)
    (hAS_zt : ∀ w, HasZTransform1DOn D' Ω (AS w)) :
    let u : ℤ → X := opDiscreteConv1D D' Set.univ S f
    u ∈ uniqWeylVolterraOn A0 A Ω ∧
      HasZTransform1DOn Set.univ Ω (fun k ↦ (∑ w : Fin s, weylFracDeriv (a w) (m w)
        (fun j ↦ applyLinearPMap (A w) (u j)) (k + kshift w)) +
        applyLinearPMap A0 (u (k + k0))) := by
  intro u
  have hD'_add : D' + (Set.univ : Set ℤ) = Set.univ := add_univ_of_nonempty_1d hD'
  have hu_zt : HasZTransform1DOn Set.univ Ω u := by
    have h := hasZTransform1DOn_opDiscreteConv1D hS_zt hf_zt; rwa [hD'_add] at h
  have hA0u_zt : HasZTransform1DOn Set.univ Ω (fun k ↦ applyLinearPMap A0 (u k)) := by
    rw [show (fun k ↦ applyLinearPMap A0 (u k)) = opDiscreteConv1D D' Set.univ A0S f from
      funext fun k ↦ (hu_A0 k).2]
    have h := hasZTransform1DOn_opDiscreteConv1D hA0S_zt hf_zt; rwa [hD'_add] at h
  have hAwu_zt : ∀ w : Fin s,
      HasZTransform1DOn Set.univ Ω (fun k ↦ applyLinearPMap (A w) (u k)) := fun w ↦ by
    rw [show (fun k ↦ applyLinearPMap (A w) (u k)) = opDiscreteConv1D D' Set.univ (AS w) f from
      funext fun k ↦ (hu_A w k).2]
    have h := hasZTransform1DOn_opDiscreteConv1D (hAS_zt w) hf_zt; rwa [hD'_add] at h
  have hΩ_ne : Ω.Nonempty := ((hasZTransform1DOn_def Set.univ Ω f).1 hf_zt).2.1
  have hΩ0 : (0 : ℂ) ∉ Ω := fun h0 ↦ ne_zero_of_hasZTransform1DOn_univ_loc hf_zt h0 rfl
  refine ⟨mem_uniqWeylVolterraOn_iff.2 ⟨hu_zt, fun k ↦ (hu_A0 k).1, hA0u_zt,
      fun w ↦ ⟨fun k ↦ (hu_A w k).1, hAwu_zt w⟩⟩,
    hasZTransform1DOn_add_univ
      (hasZTransform1DOn_finset_sum_univ hΩ_ne hΩ0 Finset.univ _ fun w _ ↦
        hasZTransform1DOn_shift_univ_loc
          (hasZTransform1DOn_weylFracDeriv_loc (m w) (ha_zt w) (hAwu_zt w)) (kshift w))
      (hasZTransform1DOn_shift_univ_loc hA0u_zt k0)⟩

private lemma movesvoltw_repaired_eq {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] [BarrelledSpace ℂ X] {s : ℕ}
    {A0 : X →ₗ.[ℂ] X} {A : Fin s → (X →ₗ.[ℂ] X)} (hA0 : IsClosed (A0.graph : Set (X × X)))
    (hA : ∀ w, IsClosed ((A w).graph : Set (X × X))) (C : X →L[ℂ] X) (a : Fin s → ℕ → ℂ)
    (m : Fin s → ℕ) (k0 : ℤ) (kshift : Fin s → ℤ) (f : ℤ → X) {Ω : Set ℂ} {D' : Set ℤ}
    (hD' : D'.Nonempty) (Res : ℂ → (X →L[ℂ] X)) (S A0S : ℤ → (X →L[ℂ] X))
    (AS : Fin s → ℤ → (X →L[ℂ] X))
    (hres : ∀ z ∈ Ω, IsCResolvent (weylVolterraPencilOp A0 A a m k0 kshift z) C (Res z))
    (hu_A0 : ∀ k : ℤ, opDiscreteConv1D D' Set.univ S f k ∈ A0.domain ∧
      applyLinearPMap A0 (opDiscreteConv1D D' Set.univ S f k) =
        opDiscreteConv1D D' Set.univ A0S f k)
    (hu_A : ∀ (w : Fin s) (k : ℤ), opDiscreteConv1D D' Set.univ S f k ∈ (A w).domain ∧
      applyLinearPMap (A w) (opDiscreteConv1D D' Set.univ S f k) =
        opDiscreteConv1D D' Set.univ (AS w) f k)
    (hwd_u : ∀ w : Fin s, HasWeylDeriv (a w) (opDiscreteConv1D D' Set.univ S f))
    (hwd_Au : ∀ w : Fin s,
      HasWeylDeriv (a w) (fun k ↦ applyLinearPMap (A w) (opDiscreteConv1D D' Set.univ S f k)))
    (hf_zt : HasZTransform1DOn Set.univ Ω f)
    (ha_zt : ∀ w, HasScalarZTransform1DOn (Set.Ici 0) Ω (fun k ↦ a w k.toNat))
    (hS_zt : HasZTransform1DOn D' Ω S) (hA0S_zt : HasZTransform1DOn D' Ω A0S)
    (hAS_zt : ∀ w, HasZTransform1DOn D' Ω (AS w))
    (hU : ∃ U ⊆ Ω, IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U, zTransform1D D' S z = Res z) :
    IsWeylVolterraSol A0 A C a m k0 kshift f (opDiscreteConv1D D' Set.univ S f) := by
  let u : ℤ → X := opDiscreteConv1D D' Set.univ S f
  obtain ⟨hu_mem, hLHS_zt⟩ := movesvoltw_repaired_uniq_LHS_zt A0 A a m k0 kshift f hD' S A0S AS
    hu_A0 hu_A hf_zt ha_zt hS_zt hA0S_zt hAS_zt
  obtain ⟨U, hU_sub, hU_open, hU_ne, hU_eq⟩ := hU
  let LHS : ℤ → X := fun k ↦ (∑ w : Fin s,
    weylFracDeriv (a w) (m w) (fun j ↦ applyLinearPMap (A w) (u j)) (k + kshift w)) +
      applyLinearPMap A0 (u (k + k0))
  have heq_U : ∀ z ∈ U,
      zTransform1D Set.univ LHS z = zTransform1D Set.univ (fun k ↦ C (f k)) z := fun z hz ↦ by
    have hzΩ : z ∈ Ω := hU_sub hz
    obtain ⟨hx, hlhs⟩ := zTransform1D_weylVolterra_lhs hA0 hA ha_zt hu_mem hzΩ
    have hu_val : zTransform1D Set.univ u z = Res z (zTransform1D Set.univ f z) := by
      have hconv := zTransform1D_opDiscreteConv1D hS_zt hf_zt hzΩ
      rw [add_univ_of_nonempty_1d hD'] at hconv
      rw [hconv, ← zTransform1D_eval_of_clm hS_zt hzΩ (zTransform1D Set.univ f z), hU_eq z hz]
    obtain ⟨hx', hPR⟩ := ((isCResolvent_def _ _ _).1 (hres z hzΩ)).2 (zTransform1D Set.univ f z)
    rw [hlhs, zTransform1D_clm_comp C hf_zt hzΩ,
      show (⟨zTransform1D Set.univ u z, hx⟩ :
        (weylVolterraPencilOp A0 A a m k0 kshift z).domain) =
        ⟨Res z (zTransform1D Set.univ f z), hx'⟩ from Subtype.ext hu_val, hPR]
  have hLHS_eq_RHS : ∀ k : ℤ, LHS k = C (f k) := fun k ↦
    zTransform1D_injOn_of_isOpen hU_open hU_ne (hasZTransform1DOn_mono hU_sub hU_ne hLHS_zt)
      (hasZTransform1DOn_mono hU_sub hU_ne (hasZTransform1DOn_clm_comp C hf_zt)) heq_U
      (Set.mem_univ k)
  refine (isWeylVolterraSol_def _ _ _ _ _ _ _ _ _).2
    ⟨fun k ↦ ⟨(hu_A0 k).1, fun w ↦ (hu_A w k).1⟩, hwd_u, hwd_Au, fun k ↦ ?_⟩
  have hfrac (w : Fin s) := applyLinearPMap_weylFracDeriv_of_isClosed (hA w) (m w)
    (fun j ↦ (hu_A w j).1) (hwd_u w) (hwd_Au w) (k + kshift w)
  refine ⟨fun w ↦ (hfrac w).1, (hu_A0 (k + k0)).1, ?_⟩
  have hrew : (∑ w : Fin s, A w ⟨weylFracDeriv (a w) (m w) u (k + kshift w), (hfrac w).1⟩) +
      A0 ⟨u (k + k0), (hu_A0 (k + k0)).1⟩ = LHS k := by
    simp only [LHS]; congr 1
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← applyLinearPMap_of_mem (hfrac w).1, (hfrac w).2]
    · exact (applyLinearPMap_of_mem (hu_A0 (k + k0)).1).symm
  rw [hrew, hLHS_eq_RHS k]

/-- Sharp repaired existence theorem for the generalized Weyl fractional difference equation in a
barrelled `SCLCS`: given closed operators `A0` and `A w`, a weakly holomorphic `C`-resolvent `Res`
on an open neighborhood `V ⊆ Ω` of `Metric.sphere 0 r`, its Cauchy resolvent kernel `S`, bounded
operator compositions `A0S = A0 ∘ S` and `AS w = A w ∘ S` on `D'` whose `Z`-transforms exist on
`Ω`, and the minimal open-set resolvent $Z$-transform identification `∃ U ⊆ Ω, IsOpen U ∧
U.Nonempty ∧ ∀ z ∈ U, zTransform1D D' S z = Res z`, the operator convolution
`u = opDiscreteConv1D D' Set.univ S f` is a strong solution. -/
theorem movesvoltw_repaired {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] [BarrelledSpace ℂ X] {s : ℕ}
    {A0 : X →ₗ.[ℂ] X} {A : Fin s → (X →ₗ.[ℂ] X)} (hA0 : IsClosed (A0.graph : Set (X × X)))
    (hA : ∀ w, IsClosed ((A w).graph : Set (X × X))) (C : X →L[ℂ] X) (a : Fin s → ℕ → ℂ)
    (m : Fin s → ℕ) (k0 : ℤ) (kshift : Fin s → ℤ) (f : ℤ → X) {r : ℝ} (hr : 0 < r)
    {Ω V : Set ℂ} (hV_open : IsOpen V) (hV_sub : V ⊆ Ω) (hsphere : Metric.sphere (0 : ℂ) r ⊆ V)
    {D' : Set ℤ} (hD' : D'.Nonempty) (Res : ℂ → (X →L[ℂ] X))
    (hres : ∀ z ∈ Ω, IsCResolvent (weylVolterraPencilOp A0 A a m k0 kshift z) C (Res z))
    (hRes_wholo : ∀ (x : X) (ℓ : StrongDual ℂ X), DifferentiableOn ℂ (fun z ↦ ℓ (Res z x)) V)
    (A0S : ℤ → (X →L[ℂ] X)) (AS : Fin s → ℤ → (X →L[ℂ] X))
    (hA0S_eq : ∀ k ∈ D', ∀ x : X,
      resolventKernel1DVec r Res k x ∈ A0.domain ∧
        applyLinearPMap A0 (resolventKernel1DVec r Res k x) = A0S k x)
    (hAS_eq : ∀ w, ∀ k ∈ D', ∀ x : X,
      resolventKernel1DVec r Res k x ∈ (A w).domain ∧
        applyLinearPMap (A w) (resolventKernel1DVec r Res k x) = AS w k x)
    (hf_zt : HasZTransform1DOn Set.univ Ω f)
    (ha_zt : ∀ w, HasScalarZTransform1DOn (Set.Ici 0) Ω (fun k ↦ a w k.toNat))
    (hS_zt : HasZTransform1DOn D' Ω
      (resolventKernel1D r Res hr fun x ↦
        (((differentiableOn_iff_forall_strongDual_of_seqComplete hV_open).2
          (hRes_wholo x)).continuousOn).mono hsphere))
    (hA0S_zt : HasZTransform1DOn D' Ω A0S)
    (hAS_zt : ∀ w, HasZTransform1DOn D' Ω (AS w))
    (hU : ∃ U ⊆ Ω, IsOpen U ∧ U.Nonempty ∧
      ∀ z ∈ U,
        zTransform1D D'
          (resolventKernel1D r Res hr fun x ↦
            (((differentiableOn_iff_forall_strongDual_of_seqComplete hV_open).2
              (hRes_wholo x)).continuousOn).mono hsphere) z = Res z) :
    IsWeylVolterraSol A0 A C a m k0 kshift f
      (opDiscreteConv1D D' Set.univ
        (resolventKernel1D r Res hr fun x ↦
          (((differentiableOn_iff_forall_strongDual_of_seqComplete hV_open).2
            (hRes_wholo x)).continuousOn).mono hsphere) f) := by
  let hRes_cont : ∀ x : X, ContinuousOn (fun z ↦ Res z x) (Metric.sphere 0 r) := fun x ↦
    (((differentiableOn_iff_forall_strongDual_of_seqComplete hV_open).2
      (hRes_wholo x)).continuousOn).mono hsphere
  let S : ℤ → (X →L[ℂ] X) := resolventKernel1D r Res hr hRes_cont
  have hr_sphere : (r : ℂ) ∈ Metric.sphere (0 : ℂ) r := by
    simp [abs_of_pos hr]
  have hr_mem : (r : ℂ) ∈ Ω := hV_sub (hsphere hr_sphere)
  have hΩ_pt : ∃ z ∈ Ω, z ≠ 0 := ⟨(r : ℂ), hr_mem, Complex.ofReal_ne_zero.2 hr.ne'⟩
  have hS_sum : ∀ k : ℤ,
      Summable fun l : {l : ℤ // l ∈ (Set.univ : Set ℤ) ∧ k - l ∈ D'} ↦ S (k - l.1) (f l.1) :=
    summable_opDiscreteConv1D_of_hasZTransform hD' hS_zt hf_zt hΩ_pt
  have hA0S_sum : ∀ k : ℤ,
      Summable fun l : {l : ℤ // l ∈ (Set.univ : Set ℤ) ∧ k - l ∈ D'} ↦ A0S (k - l.1) (f l.1) :=
    summable_opDiscreteConv1D_of_hasZTransform hD' hA0S_zt hf_zt hΩ_pt
  have hAS_sum : ∀ (w : Fin s) (k : ℤ),
      Summable fun l : {l : ℤ // l ∈ (Set.univ : Set ℤ) ∧ k - l ∈ D'} ↦
        AS w (k - l.1) (f l.1) :=
    fun w ↦ summable_opDiscreteConv1D_of_hasZTransform hD' (hAS_zt w) hf_zt hΩ_pt
  have hu_A0 : ∀ k : ℤ, opDiscreteConv1D D' Set.univ S f k ∈ A0.domain ∧
      applyLinearPMap A0 (opDiscreteConv1D D' Set.univ S f k) =
        opDiscreteConv1D D' Set.univ A0S f k := fun k ↦ by
    have hdom : ∀ l : {l : ℤ // l ∈ (Set.univ : Set ℤ) ∧ k - l ∈ D'},
        S (k - l.1) (f l.1) ∈ A0.domain := fun l ↦ by
      rw [resolventKernel1D_apply]
      exact (hA0S_eq (k - l.1) l.2.2 (f l.1)).1
    have hsum_A0 : Summable fun l : {l : ℤ // l ∈ (Set.univ : Set ℤ) ∧ k - l ∈ D'} ↦
        applyLinearPMap A0 (S (k - l.1) (f l.1)) :=
      (hA0S_sum k).congr fun l ↦ by
        rw [resolventKernel1D_apply]
        exact (hA0S_eq (k - l.1) l.2.2 (f l.1)).2.symm
    have hts := applyLinearPMap_tsum_of_isClosed hA0 (hS_sum k) hdom hsum_A0
    rw [opDiscreteConv1D_apply, opDiscreteConv1D_apply]
    refine ⟨hts.1, hts.2.trans (tsum_congr fun l ↦ ?_)⟩
    rw [resolventKernel1D_apply]
    exact (hA0S_eq (k - l.1) l.2.2 (f l.1)).2
  have hu_A : ∀ (w : Fin s) (k : ℤ), opDiscreteConv1D D' Set.univ S f k ∈ (A w).domain ∧
      applyLinearPMap (A w) (opDiscreteConv1D D' Set.univ S f k) =
        opDiscreteConv1D D' Set.univ (AS w) f k := fun w k ↦ by
    have hdom : ∀ l : {l : ℤ // l ∈ (Set.univ : Set ℤ) ∧ k - l ∈ D'},
        S (k - l.1) (f l.1) ∈ (A w).domain := fun l ↦ by
      rw [resolventKernel1D_apply]
      exact (hAS_eq w (k - l.1) l.2.2 (f l.1)).1
    have hsum_A : Summable fun l : {l : ℤ // l ∈ (Set.univ : Set ℤ) ∧ k - l ∈ D'} ↦
        applyLinearPMap (A w) (S (k - l.1) (f l.1)) :=
      (hAS_sum w k).congr fun l ↦ by
        rw [resolventKernel1D_apply]
        exact (hAS_eq w (k - l.1) l.2.2 (f l.1)).2.symm
    have hts := applyLinearPMap_tsum_of_isClosed (hA w) (hS_sum k) hdom hsum_A
    rw [opDiscreteConv1D_apply, opDiscreteConv1D_apply]
    refine ⟨hts.1, hts.2.trans (tsum_congr fun l ↦ ?_)⟩
    rw [resolventKernel1D_apply]
    exact (hAS_eq w (k - l.1) l.2.2 (f l.1)).2
  obtain ⟨hu_mem, _⟩ := movesvoltw_repaired_uniq_LHS_zt A0 A a m k0 kshift f hD' S A0S AS
    hu_A0 hu_A hf_zt ha_zt hS_zt hA0S_zt hAS_zt
  have hu_zt : HasZTransform1DOn Set.univ Ω (opDiscreteConv1D D' Set.univ S f) :=
    (mem_uniqWeylVolterraOn_iff.1 hu_mem).1
  have hAwu_zt : ∀ w : Fin s,
      HasZTransform1DOn Set.univ Ω
        (fun k ↦ applyLinearPMap (A w) (opDiscreteConv1D D' Set.univ S f k)) :=
    fun w ↦ ((mem_uniqWeylVolterraOn_iff.1 hu_mem).2.2.2 w).2
  have hwd_u : ∀ w : Fin s, HasWeylDeriv (a w) (opDiscreteConv1D D' Set.univ S f) :=
    fun w ↦ hasWeylDeriv_of_hasZTransform1DOn (ha_zt w) hu_zt hr_mem
  have hwd_Au : ∀ w : Fin s,
      HasWeylDeriv (a w) (fun k ↦ applyLinearPMap (A w) (opDiscreteConv1D D' Set.univ S f k)) :=
    fun w ↦ hasWeylDeriv_of_hasZTransform1DOn (ha_zt w) (hAwu_zt w) hr_mem
  exact movesvoltw_repaired_eq hA0 hA C a m k0 kshift f hD' Res S A0S AS hres
    hu_A0 hu_A hwd_u hwd_Au hf_zt ha_zt hS_zt hA0S_zt hAS_zt hU

end RepairedSection43

end Papers.arxiv_2602_13381
