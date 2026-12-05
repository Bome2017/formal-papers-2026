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
public import Papers.arxiv_2602_13381.Inversion

/-!
# Generalized Weyl Fractional Uniqueness Theory (`arXiv:2602.13381`)

This module formalizes the uniqueness-space API and the sharp repaired uniqueness theorem for the
generalized Weyl fractional difference equations from Section 4.3 (`ljeb`) of Kostic's paper under
standard Lean axioms inside `namespace Papers.arxiv_2602_13381`:

* `uniqWeylVolterraOn_submodule`: the complex submodule structure on `uniqWeylVolterraOn A0 A Ω`.
* `hasZTransform1DOn_add_univ`, `hasZTransform1DOn_finset_sum_univ`, `hasZTransform1DOn_mono`:
  closure and domain-monotonicity lemmas for bilateral 1D $Z$-transforms.
* `applyLinearPMap_weylFracDeriv_of_isClosed`: closed-operator commutation with generalized Weyl
  fractional derivatives.
* `zTransform1D_weylVolterra_lhs`: $Z$-transform evaluation of the generalized Weyl fractional
  difference operator via the pencil `weylVolterraPencilOp`.
* `iniqvoltw_repaired`: the sharp repaired uniqueness theorem for generalized Weyl fractional
  difference equations.
-/

public noncomputable section

namespace Papers.arxiv_2602_13381

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Pointwise

section UniquenessSpaceAPI

private lemma applyLinearPMap_zero_val {X : Type*} [AddCommGroup X] [Module ℂ X]
    (T : X →ₗ.[ℂ] X) : applyLinearPMap T 0 = 0 := by
  rw [applyLinearPMap_of_mem T.domain.zero_mem]; exact T.map_zero

private lemma applyLinearPMap_add_of_mem {X : Type*} [AddCommGroup X] [Module ℂ X]
    {T : X →ₗ.[ℂ] X} {x y : X} (hx : x ∈ T.domain) (hy : y ∈ T.domain) :
    applyLinearPMap T (x + y) = applyLinearPMap T x + applyLinearPMap T y := by
  rw [applyLinearPMap_of_mem (T.domain.add_mem hx hy), applyLinearPMap_of_mem hx,
    applyLinearPMap_of_mem hy]
  exact T.map_add ⟨x, hx⟩ ⟨y, hy⟩

private lemma applyLinearPMap_sub_of_mem {X : Type*} [AddCommGroup X] [Module ℂ X]
    {T : X →ₗ.[ℂ] X} {x y : X} (hx : x ∈ T.domain) (hy : y ∈ T.domain) :
    applyLinearPMap T (x - y) = applyLinearPMap T x - applyLinearPMap T y := by
  rw [applyLinearPMap_of_mem (T.domain.sub_mem hx hy), applyLinearPMap_of_mem hx,
    applyLinearPMap_of_mem hy]
  exact T.map_sub ⟨x, hx⟩ ⟨y, hy⟩

private lemma applyLinearPMap_smul_of_mem {X : Type*} [AddCommGroup X] [Module ℂ X]
    {T : X →ₗ.[ℂ] X} {x : X} (c : ℂ) (hx : x ∈ T.domain) :
    applyLinearPMap T (c • x) = c • applyLinearPMap T x := by
  rw [applyLinearPMap_of_mem (T.domain.smul_mem c hx), applyLinearPMap_of_mem hx]
  exact T.map_smul c ⟨x, hx⟩

private lemma hasZTransform1DOn_zero_univ {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {Ω : Set ℂ} (hΩ_ne : Ω.Nonempty) (hΩ0 : (0 : ℂ) ∉ Ω) :
    HasZTransform1DOn Set.univ Ω (fun _ : ℤ ↦ (0 : X)) :=
  (hasZTransform1DOn_def _ _ _).2 ⟨⟨0, trivial⟩, hΩ_ne,
    fun _ hz _ _ hz0 ↦ absurd (hz0 ▸ hz) hΩ0, fun _ _ _ _ ↦ by simp [map_zero]⟩

/-- Pointwise sums of sequences having a bilateral 1D $Z$-transform on `Ω` again have a
bilateral 1D $Z$-transform on `Ω`. -/
theorem hasZTransform1DOn_add_univ {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {Ω : Set ℂ} {u v : ℤ → X}
    (hu : HasZTransform1DOn Set.univ Ω u) (hv : HasZTransform1DOn Set.univ Ω v) :
    HasZTransform1DOn Set.univ Ω (fun k ↦ u k + v k) := by
  have hu' := (hasZTransform1DOn_def _ _ _).1 hu
  have hv' := (hasZTransform1DOn_def _ _ _).1 hv
  refine (hasZTransform1DOn_def _ _ _).2 ⟨hu'.1, hu'.2.1, hu'.2.2.1, fun p hp z hz ↦
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (apply_nonneg p _)
      (zpow_nonneg (norm_nonneg _) _)) (fun k ↦ ?_)
      ((hu'.2.2.2 p hp z hz).add (hv'.2.2.2 p hp z hz))⟩
  calc p (u k.1 + v k.1) * ‖z‖ ^ (-k.1)
      ≤ (p (u k.1) + p (v k.1)) * ‖z‖ ^ (-k.1) :=
        mul_le_mul_of_nonneg_right (map_add_le_add p _ _) (zpow_nonneg (norm_nonneg _) _)
    _ = p (u k.1) * ‖z‖ ^ (-k.1) + p (v k.1) * ‖z‖ ^ (-k.1) := by ring

private lemma hasZTransform1DOn_sub_univ {X : Type*} [AddCommGroup X] [Module ℂ X]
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

private lemma hasZTransform1DOn_smul_univ {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {Ω : Set ℂ} (c : ℂ) {u : ℤ → X}
    (hu : HasZTransform1DOn Set.univ Ω u) :
    HasZTransform1DOn Set.univ Ω (fun k ↦ c • u k) := by
  have hu' := (hasZTransform1DOn_def _ _ _).1 hu
  refine (hasZTransform1DOn_def _ _ _).2 ⟨hu'.1, hu'.2.1, hu'.2.2.1, fun p hp z hz ↦
    ((hu'.2.2.2 p hp z hz).mul_left ‖c‖).congr fun k ↦ by rw [map_smul_eq_mul, mul_assoc]⟩

/-- Finite pointwise sums of sequences having a bilateral 1D $Z$-transform on `Ω` again have a
bilateral 1D $Z$-transform on `Ω`, provided `Ω` is nonempty and avoids `0`. -/
theorem hasZTransform1DOn_finset_sum_univ {ι X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {Ω : Set ℂ} (hΩ_ne : Ω.Nonempty) (hΩ0 : (0 : ℂ) ∉ Ω)
    (t : Finset ι) (g : ι → ℤ → X) (hg : ∀ i ∈ t, HasZTransform1DOn Set.univ Ω (g i)) :
    HasZTransform1DOn Set.univ Ω (fun k ↦ ∑ i ∈ t, g i k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using hasZTransform1DOn_zero_univ (X := X) hΩ_ne hΩ0
  | @insert i t hi ih =>
    rw [show (fun k ↦ ∑ j ∈ insert i t, g j k) = fun k ↦ g i k + ∑ j ∈ t, g j k from
      funext fun k ↦ Finset.sum_insert hi]
    exact hasZTransform1DOn_add_univ (hg i (Finset.mem_insert_self i t))
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Monotonicity of `HasZTransform1DOn` under shrinking the complex domain `Ω` to a nonempty
subset `U`. -/
theorem hasZTransform1DOn_mono {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {D : Set ℤ} {U Ω : Set ℂ} {u : ℤ → X} (hU_sub : U ⊆ Ω) (hU_ne : U.Nonempty)
    (hu : HasZTransform1DOn D Ω u) : HasZTransform1DOn D U u := by
  have h := (hasZTransform1DOn_def _ _ _).1 hu
  exact (hasZTransform1DOn_def _ _ _).2 ⟨h.1, hU_ne, fun z hz ↦ h.2.2.1 z (hU_sub hz),
    fun p hp z hz ↦ h.2.2.2 p hp z (hU_sub hz)⟩

private lemma summable_zTransform1D_univ {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [SeqCompleteSpace X] {Ω : Set ℂ} {g : ℤ → X}
    (hg : HasZTransform1DOn Set.univ Ω g) {z : ℂ} (hz : z ∈ Ω) :
    Summable fun k : (Set.univ : Set ℤ) ↦ z ^ (-k.1) • g k.1 :=
  LocallyConvex.summable_of_countable_of_continuous_seminorm fun p hp ↦ by
    simpa only [map_smul_eq_mul, norm_zpow, mul_comm] using
      ((hasZTransform1DOn_def Set.univ Ω g).1 hg).2.2.2 p hp z hz

private lemma zTransform1D_add_univ {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {Ω : Set ℂ} {u v : ℤ → X}
    (hu : HasZTransform1DOn Set.univ Ω u) (hv : HasZTransform1DOn Set.univ Ω v)
    {z : ℂ} (hz : z ∈ Ω) :
    zTransform1D Set.univ (fun k ↦ u k + v k) z =
      zTransform1D Set.univ u z + zTransform1D Set.univ v z := by
  rw [zTransform1D_apply, zTransform1D_apply, zTransform1D_apply,
    show (fun k : (Set.univ : Set ℤ) ↦ z ^ (-k.1) • (u k.1 + v k.1)) =
      fun k ↦ z ^ (-k.1) • u k.1 + z ^ (-k.1) • v k.1 from funext fun k ↦ smul_add _ _ _,
    (summable_zTransform1D_univ hu hz).tsum_add (summable_zTransform1D_univ hv hz)]

private lemma zTransform1D_finset_sum_univ {ι X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {Ω : Set ℂ}
    (t : Finset ι) (g : ι → ℤ → X) (hg : ∀ i ∈ t, HasZTransform1DOn Set.univ Ω (g i))
    {z : ℂ} (hz : z ∈ Ω) :
    zTransform1D Set.univ (fun k ↦ ∑ i ∈ t, g i k) z =
      ∑ i ∈ t, zTransform1D Set.univ (g i) z := by
  classical
  rw [zTransform1D_apply, show (fun k : (Set.univ : Set ℤ) ↦ z ^ (-k.1) • ∑ i ∈ t, g i k.1) =
      fun k ↦ ∑ i ∈ t, z ^ (-k.1) • g i k.1 from funext fun k ↦ Finset.smul_sum,
    Summable.tsum_finsetSum fun i hi ↦ summable_zTransform1D_univ (hg i hi) hz]
  exact Finset.sum_congr rfl fun i _ ↦ (zTransform1D_apply Set.univ (g i) z).symm

private lemma ne_zero_of_hasZTransform1DOn_univ_loc {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {Ω : Set ℂ} {u : ℤ → X}
    (hu : HasZTransform1DOn Set.univ Ω u) {z : ℂ} (hz : z ∈ Ω) : z ≠ 0 := fun hz0 ↦ by
  have := ((hasZTransform1DOn_def Set.univ Ω u).1 hu).2.2.1 z hz 1 (Set.mem_univ 1) hz0; omega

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
  rw [hasZTransform1DOn_def]; refine ⟨hg_def.1, hg_def.2.1, hg_def.2.2.1, fun p hp z hz ↦ ?_⟩
  have hnorm0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 (ne_zero_of_hasZTransform1DOn_univ_loc hg hz)
  exact (((shiftUnivEquiv_loc j).summable_iff.2 (hg_def.2.2.2 p hp z hz)).mul_left
    (‖z‖ ^ j)).congr fun k ↦ by
      dsimp only [Function.comp_apply, shiftUnivEquiv_loc, Equiv.coe_fn_mk]
      rw [mul_left_comm, ← zpow_add₀ hnorm0, show j + -(k.1 + j) = -k.1 by ring]

private lemma zTransform1D_shift_univ_loc {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {Ω : Set ℂ} {g : ℤ → X}
    (hg : HasZTransform1DOn Set.univ Ω g) (j : ℤ) {z : ℂ} (hz : z ∈ Ω) :
    zTransform1D Set.univ (fun k ↦ g (k + j)) z = z ^ j • zTransform1D Set.univ g z := by
  have hz0 : z ≠ 0 := ne_zero_of_hasZTransform1DOn_univ_loc hg hz
  rw [zTransform1D_apply, zTransform1D_apply,
    ← (summable_zTransform1D_univ hg hz).tsum_const_smul (z ^ j),
    ← (shiftUnivEquiv_loc j).tsum_eq (fun m ↦ z ^ j • (z ^ (-m.1) • g m.1))]
  exact tsum_congr fun k ↦ by
    rw [show -k.1 = j + -(k.1 + j) by ring, zpow_add₀ hz0]
    simp only [shiftUnivEquiv_loc, Equiv.coe_fn_mk, smul_smul]

/-- Submodule structure on the generalized Weyl uniqueness space `uniqWeylVolterraOn A0 A Ω`
whenever `Ω` is nonempty and avoids the origin (necessary and sufficient for `0` to have a
bilateral $Z$-transform on `Ω`). -/
def uniqWeylVolterraOn_submodule {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {s : ℕ} (A0 : X →ₗ.[ℂ] X) (A : Fin s → (X →ₗ.[ℂ] X)) {Ω : Set ℂ}
    (hΩ_ne : Ω.Nonempty) (hΩ0 : (0 : ℂ) ∉ Ω) : Submodule ℂ (ℤ → X) where
  carrier := uniqWeylVolterraOn A0 A Ω
  zero_mem' := by
    rw [mem_uniqWeylVolterraOn_iff]
    refine ⟨hasZTransform1DOn_zero_univ hΩ_ne hΩ0, fun _ ↦ A0.domain.zero_mem, ?_, fun w ↦
      ⟨fun _ ↦ (A w).domain.zero_mem, ?_⟩⟩
    · simpa only [Pi.zero_apply, applyLinearPMap_zero_val] using
        hasZTransform1DOn_zero_univ (X := X) hΩ_ne hΩ0
    · simpa only [Pi.zero_apply, applyLinearPMap_zero_val] using
        hasZTransform1DOn_zero_univ (X := X) hΩ_ne hΩ0
  add_mem' := fun {u v} hu hv ↦ by
    rw [mem_uniqWeylVolterraOn_iff] at hu hv ⊢
    refine ⟨hasZTransform1DOn_add_univ hu.1 hv.1,
      fun k ↦ A0.domain.add_mem (hu.2.1 k) (hv.2.1 k), ?_, fun w ↦
      ⟨fun k ↦ (A w).domain.add_mem ((hu.2.2.2 w).1 k) ((hv.2.2.2 w).1 k), ?_⟩⟩
    · rw [show (fun k ↦ applyLinearPMap A0 ((u + v) k)) =
          fun k ↦ applyLinearPMap A0 (u k) + applyLinearPMap A0 (v k) from
        funext fun k ↦ applyLinearPMap_add_of_mem (hu.2.1 k) (hv.2.1 k)]
      exact hasZTransform1DOn_add_univ hu.2.2.1 hv.2.2.1
    · rw [show (fun k ↦ applyLinearPMap (A w) ((u + v) k)) =
          fun k ↦ applyLinearPMap (A w) (u k) + applyLinearPMap (A w) (v k) from
        funext fun k ↦ applyLinearPMap_add_of_mem ((hu.2.2.2 w).1 k) ((hv.2.2.2 w).1 k)]
      exact hasZTransform1DOn_add_univ (hu.2.2.2 w).2 (hv.2.2.2 w).2
  smul_mem' := fun c {u} hu ↦ by
    rw [mem_uniqWeylVolterraOn_iff] at hu ⊢
    refine ⟨hasZTransform1DOn_smul_univ c hu.1,
      fun k ↦ A0.domain.smul_mem c (hu.2.1 k), ?_, fun w ↦
      ⟨fun k ↦ (A w).domain.smul_mem c ((hu.2.2.2 w).1 k), ?_⟩⟩
    · rw [show (fun k ↦ applyLinearPMap A0 ((c • u) k)) =
          fun k ↦ c • applyLinearPMap A0 (u k) from
        funext fun k ↦ applyLinearPMap_smul_of_mem c (hu.2.1 k)]
      exact hasZTransform1DOn_smul_univ c hu.2.2.1
    · rw [show (fun k ↦ applyLinearPMap (A w) ((c • u) k)) =
          fun k ↦ c • applyLinearPMap (A w) (u k) from
        funext fun k ↦ applyLinearPMap_smul_of_mem c ((hu.2.2.2 w).1 k)]
      exact hasZTransform1DOn_smul_univ c (hu.2.2.2 w).2

end UniquenessSpaceAPI

section RepairedSection43

private lemma weylFracDeriv_eq_sum_loc {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] (a : ℕ → ℂ) (m : ℕ) (u : ℤ → X) (k : ℤ) :
    weylFracDeriv a m u k = ∑ j ∈ Finset.range (m + 1),
      ((-1 : ℂ) ^ (m - j) * (m.choose j : ℂ)) • weylDeriv a u (k + (j : ℤ)) := by
  rw [weylFracDeriv_apply, fwdDiff_iter_eq_sum_shift (1 : ℤ) (weylDeriv a u) m k]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← Int.cast_smul_eq_zsmul ℂ, nsmul_eq_mul, mul_one]; push_cast; rfl

private lemma applyLinearPMap_weylDeriv_of_isClosed {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [SeqCompleteSpace X] {A : X →ₗ.[ℂ] X}
    (hA : IsClosed (A.graph : Set (X × X))) {a : ℕ → ℂ} {u : ℤ → X}
    (hdom : ∀ k, u k ∈ A.domain) (hu : HasWeylDeriv a u)
    (hAu : HasWeylDeriv a (fun k ↦ applyLinearPMap A (u k))) (k : ℤ) :
    weylDeriv a u k ∈ A.domain ∧
      applyLinearPMap A (weylDeriv a u k) =
        weylDeriv a (fun j ↦ applyLinearPMap A (u j)) k := by
  have hu_sum : Summable fun s : ℕ ↦ a s • u (k - (s : ℤ)) :=
    LocallyConvex.summable_of_countable_of_continuous_seminorm fun p hp ↦ by
      simpa only [map_smul_eq_mul] using (hasWeylDeriv_def a u).1 hu p hp k
  have hAu_sum : Summable fun s : ℕ ↦ applyLinearPMap A (a s • u (k - (s : ℤ))) :=
    (LocallyConvex.summable_of_countable_of_continuous_seminorm fun p hp ↦ by
      simpa only [map_smul_eq_mul] using (hasWeylDeriv_def a _).1 hAu p hp k).congr fun s ↦
      (applyLinearPMap_smul_of_mem (a s) (hdom _)).symm
  have hts := applyLinearPMap_tsum_of_isClosed hA hu_sum (fun s ↦ A.domain.smul_mem _ (hdom _))
    hAu_sum
  rw [weylDeriv_apply, weylDeriv_apply]
  exact ⟨hts.1, hts.2.trans (tsum_congr fun s ↦ applyLinearPMap_smul_of_mem (a s) (hdom _))⟩

/-- Closed-operator commutation with the generalized Weyl fractional derivative `weylFracDeriv`:
if `A` has closed graph and both `u` and `A ∘ u` admit Weyl derivatives for kernel `a`, then
`weylFracDeriv a m u k` lies in `A.domain` and commutes with `applyLinearPMap A`. -/
theorem applyLinearPMap_weylFracDeriv_of_isClosed {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [SeqCompleteSpace X] {A : X →ₗ.[ℂ] X}
    (hA : IsClosed (A.graph : Set (X × X))) {a : ℕ → ℂ} (m : ℕ) {u : ℤ → X}
    (hdom : ∀ k, u k ∈ A.domain) (hu : HasWeylDeriv a u)
    (hAu : HasWeylDeriv a (fun k ↦ applyLinearPMap A (u k))) (k : ℤ) :
    weylFracDeriv a m u k ∈ A.domain ∧
      applyLinearPMap A (weylFracDeriv a m u k) =
        weylFracDeriv a m (fun j ↦ applyLinearPMap A (u j)) k := by
  let c : ℕ → ℂ := fun j ↦ (-1 : ℂ) ^ (m - j) * (m.choose j : ℂ)
  have hwd (j : ℕ) := applyLinearPMap_weylDeriv_of_isClosed hA hdom hu hAu (k + (j : ℤ))
  have hfs := applyLinearPMap_finset_sum A (Finset.range (m + 1))
    (fun j ↦ c j • weylDeriv a u (k + (j : ℤ))) fun j _ ↦ A.domain.smul_mem (c j) (hwd j).1
  rw [weylFracDeriv_eq_sum_loc, weylFracDeriv_eq_sum_loc]
  exact ⟨hfs.1, hfs.2.trans (Finset.sum_congr rfl fun j _ ↦ by
    rw [applyLinearPMap_smul_of_mem (c j) (hwd j).1, (hwd j).2])⟩

private lemma weylFracDeriv_sub {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {a : ℕ → ℂ} (m : ℕ)
    {u₁ u₂ : ℤ → X} (h₁ : HasWeylDeriv a u₁) (h₂ : HasWeylDeriv a u₂) (k : ℤ) :
    weylFracDeriv a m (fun j ↦ u₁ j - u₂ j) k =
      weylFracDeriv a m u₁ k - weylFracDeriv a m u₂ k := by
  have hwd : ∀ j : ℤ, weylDeriv a (fun l ↦ u₁ l - u₂ l) j = weylDeriv a u₁ j - weylDeriv a u₂ j :=
    fun j ↦ by
      have hs₁ : Summable fun s : ℕ ↦ a s • u₁ (j - (s : ℤ)) :=
        LocallyConvex.summable_of_countable_of_continuous_seminorm fun p hp ↦ by
          simpa only [map_smul_eq_mul] using (hasWeylDeriv_def a u₁).1 h₁ p hp j
      have hs₂ : Summable fun s : ℕ ↦ a s • u₂ (j - (s : ℤ)) :=
        LocallyConvex.summable_of_countable_of_continuous_seminorm fun p hp ↦ by
          simpa only [map_smul_eq_mul] using (hasWeylDeriv_def a u₂).1 h₂ p hp j
      rw [weylDeriv_apply, weylDeriv_apply, weylDeriv_apply, ← hs₁.tsum_sub hs₂]
      exact tsum_congr fun s ↦ smul_sub _ _ _
  rw [weylFracDeriv_eq_sum_loc, weylFracDeriv_eq_sum_loc, weylFracDeriv_eq_sum_loc,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hwd, smul_sub]

private def iciZeroEquivNat_loc : ℕ ≃ Set.Ici (0 : ℤ) where
  toFun s := ⟨(s : ℤ), Int.natCast_nonneg s⟩
  invFun k := k.1.toNat
  left_inv s := Int.toNat_natCast s
  right_inv k := Subtype.ext (Int.toNat_of_nonneg k.2)

private def univEquivInt_loc : (Set.univ : Set ℤ) ≃ ℤ where
  toFun k := k.1
  invFun l := ⟨l, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def weylProdEquiv_loc : ↥(Set.univ : Set ℤ) × ℕ ≃ ℕ × ℤ where
  toFun p := (p.2, p.1.1 - (p.2 : ℤ))
  invFun q := (⟨q.2 + (q.1 : ℤ), trivial⟩, q.1)
  left_inv p := Prod.ext (Subtype.ext (sub_add_cancel p.1.1 (p.2 : ℤ))) rfl
  right_inv q := Prod.ext rfl (add_sub_cancel_right q.2 (q.1 : ℤ))

private lemma summable_scalarZ_nat_loc {Ω : Set ℂ} {a : ℕ → ℂ}
    (ha : HasScalarZTransform1DOn (Set.Ici (0 : ℤ)) Ω (fun k ↦ a k.toNat))
    {z : ℂ} (hz : z ∈ Ω) :
    Summable fun s : ℕ ↦ ‖a s‖ * ‖z‖ ^ (-(s : ℤ)) :=
  (iciZeroEquivNat_loc.summable_iff.2
    (((hasScalarZTransform1DOn_def _ _ _).1 ha).2.2.2 z hz)).congr fun s ↦ by
      dsimp only [Function.comp_apply, iciZeroEquivNat_loc, Equiv.coe_fn_mk]
      rw [Int.toNat_natCast]

private lemma weyl_prod_summable_norm_loc {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {Ω : Set ℂ} {a : ℕ → ℂ} {u : ℤ → X}
    (ha : HasScalarZTransform1DOn (Set.Ici (0 : ℤ)) Ω (fun k ↦ a k.toNat))
    (hu : HasZTransform1DOn Set.univ Ω u) (p : Seminorm ℂ X) (hp : Continuous p)
    {z : ℂ} (hz : z ∈ Ω) :
    Summable fun q : ℕ × ℤ ↦
      (‖a q.1‖ * ‖z‖ ^ (-(q.1 : ℤ))) * (p (u q.2) * ‖z‖ ^ (-q.2)) := by
  have hu_norm : Summable fun l : ℤ ↦ p (u l) * ‖z‖ ^ (-l) :=
    univEquivInt_loc.symm.summable_iff.2
      (((hasZTransform1DOn_def Set.univ Ω u).1 hu).2.2.2 p hp z hz)
  exact (summable_scalarZ_nat_loc ha hz).mul_of_nonneg hu_norm
    (fun s ↦ mul_nonneg (norm_nonneg _) (zpow_nonneg (norm_nonneg _) _))
    (fun l ↦ mul_nonneg (apply_nonneg p _) (zpow_nonneg (norm_nonneg _) _))

private lemma seminorm_tsum_le_loc {ι X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] (p : Seminorm ℂ X) (hp : Continuous p) {v : ι → X} (hv : Summable v)
    (hpv : Summable fun i ↦ p (v i)) : p (∑' i, v i) ≤ ∑' i, p (v i) :=
  le_of_tendsto (hp.continuousAt.tendsto.comp hv.hasSum) (Eventually.of_forall fun s ↦
    (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) s _).trans
      (hpv.sum_le_tsum s fun _ _ ↦ apply_nonneg p _))

private lemma hasWeylDeriv_of_hasZTransform1D_loc {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {Ω : Set ℂ} {a : ℕ → ℂ} {u : ℤ → X}
    (ha : HasScalarZTransform1DOn (Set.Ici (0 : ℤ)) Ω (fun k ↦ a k.toNat))
    (hu : HasZTransform1DOn Set.univ Ω u) : HasWeylDeriv a u := by
  obtain ⟨_, ⟨z, hz⟩, _⟩ := (hasZTransform1DOn_def Set.univ Ω u).1 hu
  have hnorm0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 (ne_zero_of_hasZTransform1DOn_univ_loc hu hz)
  rw [hasWeylDeriv_def]; intro p hp k
  have hcomp : Summable fun s : ℕ ↦
      (‖a s‖ * ‖z‖ ^ (-(s : ℤ))) * (p (u (k - (s : ℤ))) * ‖z‖ ^ (-(k - (s : ℤ)))) :=
    (weyl_prod_summable_norm_loc ha hu p hp hz).comp_injective (i := fun s : ℕ ↦ (s, k - (s : ℤ)))
      fun _ _ h ↦ (Prod.ext_iff.1 h).1
  exact (hcomp.mul_right (‖z‖ ^ k)).congr fun s ↦ by
    have hzpow : ‖z‖ ^ (-(s : ℤ)) * (‖z‖ ^ (-(k - (s : ℤ))) * ‖z‖ ^ k) = 1 := by
      rw [← zpow_add₀ hnorm0, ← zpow_add₀ hnorm0,
        show -(s : ℤ) + (-(k - (s : ℤ)) + k) = 0 by ring, zpow_zero]
    calc (‖a s‖ * ‖z‖ ^ (-(s : ℤ))) * (p (u (k - (s : ℤ))) * ‖z‖ ^ (-(k - (s : ℤ)))) * ‖z‖ ^ k
        = (‖a s‖ * p (u (k - (s : ℤ)))) *
            (‖z‖ ^ (-(s : ℤ)) * (‖z‖ ^ (-(k - (s : ℤ))) * ‖z‖ ^ k)) := by ring
      _ = ‖a s‖ * p (u (k - (s : ℤ))) := by rw [hzpow, mul_one]

private lemma hasZTransform1DOn_weylDeriv_loc {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [SeqCompleteSpace X] {Ω : Set ℂ} {a : ℕ → ℂ} {u : ℤ → X}
    (ha : HasScalarZTransform1DOn (Set.Ici (0 : ℤ)) Ω (fun k ↦ a k.toNat))
    (hu : HasZTransform1DOn Set.univ Ω u) : HasZTransform1DOn Set.univ Ω (weylDeriv a u) := by
  have hu_def := (hasZTransform1DOn_def Set.univ Ω u).1 hu
  have hwd := hasWeylDeriv_of_hasZTransform1D_loc ha hu
  refine (hasZTransform1DOn_def Set.univ Ω (weylDeriv a u)).2
    ⟨⟨0, trivial⟩, hu_def.2.1, hu_def.2.2.1, fun p hp z hz ↦ ?_⟩
  have hnorm0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 (ne_zero_of_hasZTransform1DOn_univ_loc hu hz)
  have hmaj : Summable fun k : (Set.univ : Set ℤ) ↦
      ∑' s : ℕ, (‖a s‖ * ‖z‖ ^ (-(s : ℤ))) * (p (u (k.1 - (s : ℤ))) * ‖z‖ ^ (-(k.1 - (s : ℤ)))) :=
    (weylProdEquiv_loc.summable_iff.2 (weyl_prod_summable_norm_loc ha hu p hp hz)).prod
  refine Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (apply_nonneg p _) (zpow_nonneg (norm_nonneg _) _)) (fun k ↦ ?_) hmaj
  have hs_norm : Summable fun s : ℕ ↦ ‖a s‖ * p (u (k.1 - (s : ℤ))) :=
    (hasWeylDeriv_def a u).1 hwd p hp k.1
  have hs_vec : Summable fun s : ℕ ↦ a s • u (k.1 - (s : ℤ)) :=
    LocallyConvex.summable_of_countable_of_continuous_seminorm fun q hq ↦ by
      simpa only [map_smul_eq_mul] using (hasWeylDeriv_def a u).1 hwd q hq k.1
  have hs_p : Summable fun s : ℕ ↦ p (a s • u (k.1 - (s : ℤ))) :=
    hs_norm.congr fun s ↦ (map_smul_eq_mul p _ _).symm
  have hle_p : p (weylDeriv a u k.1) ≤ ∑' s : ℕ, ‖a s‖ * p (u (k.1 - (s : ℤ))) := by
    rw [weylDeriv_apply]
    exact (seminorm_tsum_le_loc p hp hs_vec hs_p).trans_eq
      (tsum_congr fun s ↦ map_smul_eq_mul p (a s) (u (k.1 - (s : ℤ))))
  refine (mul_le_mul_of_nonneg_right hle_p (zpow_nonneg (norm_nonneg _) _)).trans_eq ?_
  rw [← hs_norm.tsum_mul_right (‖z‖ ^ (-k.1))]
  refine tsum_congr fun s ↦ ?_
  have hzpow : ‖z‖ ^ (-(s : ℤ)) * ‖z‖ ^ (-(k.1 - (s : ℤ))) = ‖z‖ ^ (-k.1) := by
    rw [← zpow_add₀ hnorm0, show -(s : ℤ) + -(k.1 - (s : ℤ)) = -k.1 by ring]
  calc (‖a s‖ * p (u (k.1 - (s : ℤ)))) * ‖z‖ ^ (-k.1)
      = (‖a s‖ * p (u (k.1 - (s : ℤ)))) * (‖z‖ ^ (-(s : ℤ)) * ‖z‖ ^ (-(k.1 - (s : ℤ)))) := by
        rw [hzpow]
    _ = (‖a s‖ * ‖z‖ ^ (-(s : ℤ))) * (p (u (k.1 - (s : ℤ))) * ‖z‖ ^ (-(k.1 - (s : ℤ)))) := by
        ring

private lemma zTransform1D_weylDeriv_loc {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {Ω : Set ℂ} {a : ℕ → ℂ}
    {u : ℤ → X} (ha : HasScalarZTransform1DOn (Set.Ici (0 : ℤ)) Ω (fun k ↦ a k.toNat))
    (hu : HasZTransform1DOn Set.univ Ω u) {z : ℂ} (hz : z ∈ Ω) :
    zTransform1D Set.univ (weylDeriv a u) z =
      scalarZTransform1D (Set.Ici (0 : ℤ)) (fun k ↦ a k.toNat) z •
        zTransform1D Set.univ u z := by
  have hz0 : z ≠ 0 := ne_zero_of_hasZTransform1DOn_univ_loc hu hz
  have hwd := hasWeylDeriv_of_hasZTransform1D_loc ha hu
  let f : ℕ → ℂ := fun s ↦ a s * z ^ (-(s : ℤ))
  let g : ℤ → X := fun l ↦ z ^ (-l) • u l
  let F : ℕ × ℤ → X := fun q ↦ f q.1 • g q.2
  have ha_nat : Summable f := Summable.of_norm <|
    (summable_scalarZ_nat_loc ha hz).congr fun s ↦ by
      dsimp only [f]; rw [norm_mul, norm_zpow]
  have hu_int : Summable g :=
    univEquivInt_loc.symm.summable_iff.2 (summable_zTransform1D_univ hu hz)
  have hF_summ : Summable F :=
    LocallyConvex.summable_of_countable_of_continuous_seminorm fun p hp ↦
      (weyl_prod_summable_norm_loc ha hu p hp hz).congr fun q ↦ by
        dsimp only [F, f, g]
        rw [map_smul_eq_mul, map_smul_eq_mul, norm_mul, norm_zpow, norm_zpow,
          mul_comm (‖z‖ ^ (-q.2))]
  have hG_summ : Summable (F ∘ weylProdEquiv_loc) := weylProdEquiv_loc.summable_iff.2 hF_summ
  have hs_vec (k : (Set.univ : Set ℤ)) : Summable fun s : ℕ ↦ a s • u (k.1 - (s : ℤ)) :=
    LocallyConvex.summable_of_countable_of_continuous_seminorm fun q hq ↦ by
      simpa only [map_smul_eq_mul] using (hasWeylDeriv_def a u).1 hwd q hq k.1
  have hG_eq (k : (Set.univ : Set ℤ)) (s : ℕ) :
      (F ∘ weylProdEquiv_loc) (k, s) = z ^ (-k.1) • (a s • u (k.1 - (s : ℤ))) := by
    dsimp only [Function.comp_apply, F, f, g, weylProdEquiv_loc, Equiv.coe_fn_mk]
    rw [smul_smul, smul_smul, mul_assoc, ← zpow_add₀ hz0,
      show -(s : ℤ) + -(k.1 - (s : ℤ)) = -k.1 by ring, mul_comm]
  have hG_row (k : (Set.univ : Set ℤ)) :
      Summable fun s : ℕ ↦ (F ∘ weylProdEquiv_loc) (k, s) :=
    ((hs_vec k).const_smul (z ^ (-k.1))).congr fun s ↦ (hG_eq k s).symm
  have htsum_lhs : zTransform1D Set.univ (weylDeriv a u) z = ∑' q : ℕ × ℤ, F q := by
    rw [zTransform1D_apply]
    calc ∑' k : (Set.univ : Set ℤ), z ^ (-k.1) • weylDeriv a u k.1
        = ∑' k : (Set.univ : Set ℤ), ∑' s : ℕ, z ^ (-k.1) • (a s • u (k.1 - (s : ℤ))) := by
          refine tsum_congr fun k ↦ ?_
          rw [weylDeriv_apply, ← (hs_vec k).tsum_const_smul (z ^ (-k.1))]
      _ = ∑' k : (Set.univ : Set ℤ), ∑' s : ℕ, (F ∘ weylProdEquiv_loc) (k, s) :=
          tsum_congr fun k ↦ tsum_congr fun s ↦ (hG_eq k s).symm
      _ = ∑' q : ↥(Set.univ : Set ℤ) × ℕ, (F ∘ weylProdEquiv_loc) q :=
          (hG_summ.tsum_prod' hG_row).symm
      _ = ∑' q : ℕ × ℤ, F q := weylProdEquiv_loc.tsum_eq F
  have hscalar_eq : ∑' s : ℕ, f s =
      scalarZTransform1D (Set.Ici (0 : ℤ)) (fun k ↦ a k.toNat) z := by
    rw [scalarZTransform1D_apply, ← iciZeroEquivNat_loc.tsum_eq
      (fun k : Set.Ici (0 : ℤ) ↦ a k.1.toNat * z ^ (-k.1))]
    rfl
  have hvec_eq : ∑' l : ℤ, g l = zTransform1D Set.univ u z := by
    rw [zTransform1D_apply, ← univEquivInt_loc.tsum_eq g]
    rfl
  rw [htsum_lhs, ← hscalar_eq, ← hvec_eq]
  exact (tsum_smul_tsum ha_nat hu_int hF_summ).symm

private lemma hasZTransform1DOn_weylFracDeriv_loc {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [SeqCompleteSpace X] {Ω : Set ℂ} {a : ℕ → ℂ} (m : ℕ)
    {u : ℤ → X} (ha : HasScalarZTransform1DOn (Set.Ici (0 : ℤ)) Ω (fun k ↦ a k.toNat))
    (hu : HasZTransform1DOn Set.univ Ω u) : HasZTransform1DOn Set.univ Ω (weylFracDeriv a m u) := by
  have hg := hasZTransform1DOn_weylDeriv_loc ha hu
  have hg_def := (hasZTransform1DOn_def Set.univ Ω (weylDeriv a u)).1 hg
  rw [hasZTransform1DOn_def]; refine ⟨hg_def.1, hg_def.2.1, hg_def.2.2.1, fun p hp z hz ↦ ?_⟩
  let c : ℕ → ℂ := fun j ↦ (-1 : ℂ) ^ (m - j) * (m.choose j : ℂ)
  refine Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (apply_nonneg p _) (zpow_nonneg (norm_nonneg _) _)) (fun k ↦ ?_)
    (summable_sum fun j (_ : j ∈ Finset.range (m + 1)) ↦ (((hasZTransform1DOn_def _ _ _).1
      (hasZTransform1DOn_shift_univ_loc hg (j : ℤ))).2.2.2 p hp z hz).mul_left ‖c j‖)
  rw [weylFracDeriv_eq_sum_loc]; refine (mul_le_mul_of_nonneg_right
    ((Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _).trans_eq
      (Finset.sum_congr rfl fun _ _ ↦ map_smul_eq_mul p _ _))
    (zpow_nonneg (norm_nonneg _) _)).trans_eq ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [c]; ring

private lemma zTransform1D_weylFracDeriv_loc {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X]
    [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X]
    {Ω : Set ℂ} {a : ℕ → ℂ} (m : ℕ) {u : ℤ → X}
    (ha : HasScalarZTransform1DOn (Set.Ici (0 : ℤ)) Ω (fun k ↦ a k.toNat))
    (hu : HasZTransform1DOn Set.univ Ω u) {z : ℂ} (hz : z ∈ Ω) :
    zTransform1D Set.univ (weylFracDeriv a m u) z =
      (∑ j ∈ Finset.range (m + 1), ((-1 : ℂ) ^ (m - j) * (m.choose j : ℂ)) * z ^ j) •
        (scalarZTransform1D (Set.Ici (0 : ℤ)) (fun k ↦ a k.toNat) z •
          zTransform1D Set.univ u z) := by
  have hg := hasZTransform1DOn_weylDeriv_loc ha hu
  let c : ℕ → ℂ := fun j ↦ (-1 : ℂ) ^ (m - j) * (m.choose j : ℂ)
  have hsj (j : ℕ) := summable_zTransform1D_univ (hasZTransform1DOn_shift_univ_loc hg (j : ℤ)) hz
  rw [zTransform1D_apply, show (fun k : (Set.univ : Set ℤ) ↦ z ^ (-k.1) • weylFracDeriv a m u k.1)
      = fun k ↦ ∑ j ∈ Finset.range (m + 1), c j • (z ^ (-k.1) • weylDeriv a u (k.1 + (j : ℤ)))
      from funext fun k ↦ by
        rw [weylFracDeriv_eq_sum_loc, Finset.smul_sum]
        dsimp [c]; simp_rw [smul_comm (z ^ (-k.1))],
    Summable.tsum_finsetSum fun j _ ↦ (hsj j).const_smul (c j),
    Finset.sum_congr rfl fun j _ ↦ by
      rw [(hsj j).tsum_const_smul,
        ← zTransform1D_apply Set.univ (fun k ↦ weylDeriv a u (k + (j : ℤ))) z,
        zTransform1D_shift_univ_loc hg (j : ℤ) hz, smul_smul, zpow_natCast],
    ← Finset.sum_smul, zTransform1D_weylDeriv_loc ha hu hz]

/-- Evaluation of the bilateral 1D $Z$-transform of the left-hand side of the generalized Weyl
fractional difference equation via `weylVolterraPencilOp` for `u ∈ uniqWeylVolterraOn A0 A Ω`.
-/
theorem zTransform1D_weylVolterra_lhs {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {s : ℕ} {A0 : X →ₗ.[ℂ] X}
    {A : Fin s → (X →ₗ.[ℂ] X)} (hA0 : IsClosed (A0.graph : Set (X × X)))
    (hA : ∀ w, IsClosed ((A w).graph : Set (X × X))) {a : Fin s → ℕ → ℂ} {m : Fin s → ℕ}
    {k0 : ℤ} {kshift : Fin s → ℤ} {Ω : Set ℂ} {u : ℤ → X}
    (ha : ∀ w, HasScalarZTransform1DOn (Set.Ici 0) Ω (fun k ↦ a w k.toNat))
    (hu : u ∈ uniqWeylVolterraOn A0 A Ω) {z : ℂ} (hz : z ∈ Ω) :
    ∃ hx : zTransform1D Set.univ u z ∈ (weylVolterraPencilOp A0 A a m k0 kshift z).domain,
      zTransform1D Set.univ
          (fun k ↦ (∑ w : Fin s, weylFracDeriv (a w) (m w)
            (fun j ↦ applyLinearPMap (A w) (u j)) (k + kshift w)) +
              applyLinearPMap A0 (u (k + k0))) z =
        weylVolterraPencilOp A0 A a m k0 kshift z ⟨zTransform1D Set.univ u z, hx⟩ := by
  obtain ⟨hu_zt, hu_dom0, hA0u_zt, hu_A⟩ := mem_uniqWeylVolterraOn_iff.1 hu
  have hz0 : z ≠ 0 := ne_zero_of_hasZTransform1DOn_univ_loc hu_zt hz
  have hΩ0 : (0 : ℂ) ∉ Ω := fun h0 ↦ ne_zero_of_hasZTransform1DOn_univ_loc hu_zt h0 rfl
  have h0_zt := zTransform1D_applyLinearPMap_of_isClosed hA0 hu_zt hA0u_zt (fun k _ ↦ hu_dom0 k) hz
  have hA_zt (w : Fin s) := zTransform1D_applyLinearPMap_of_isClosed (hA w) hu_zt (hu_A w).2
    (fun k _ ↦ (hu_A w).1 k) hz
  have hx : zTransform1D Set.univ u z ∈ (weylVolterraPencilOp A0 A a m k0 kshift z).domain :=
    mem_weylVolterraPencilOp_domain_iff.2 ⟨h0_zt.1, fun w ↦ (hA_zt w).1⟩
  refine ⟨hx, ?_⟩
  have hterm_zt : ∀ w : Fin s, HasZTransform1DOn Set.univ Ω
      (fun k ↦ weylFracDeriv (a w) (m w) (fun j ↦ applyLinearPMap (A w) (u j)) (k + kshift w)) :=
    fun w ↦ hasZTransform1DOn_shift_univ_loc
      (hasZTransform1DOn_weylFracDeriv_loc (m w) (ha w) (hu_A w).2) (kshift w)
  have hsum_zt := hasZTransform1DOn_finset_sum_univ ⟨z, hz⟩ hΩ0 Finset.univ _ fun w _ ↦ hterm_zt w
  rw [zTransform1D_add_univ hsum_zt (hasZTransform1DOn_shift_univ_loc hA0u_zt k0) hz,
    zTransform1D_finset_sum_univ Finset.univ _ (fun w _ ↦ hterm_zt w) hz,
    zTransform1D_shift_univ_loc hA0u_zt k0 hz, ← h0_zt.2, applyLinearPMap_of_mem h0_zt.1,
    weylVolterraPencilOp_apply hx, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [zTransform1D_shift_univ_loc (hasZTransform1DOn_weylFracDeriv_loc (m w) (ha w) (hu_A w).2)
      (kshift w) hz,
    zTransform1D_weylFracDeriv_loc (m w) (ha w) (hu_A w).2 hz, ← (hA_zt w).2,
    applyLinearPMap_of_mem (hA_zt w).1, smul_smul, smul_smul]
  congr 1; congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← zpow_natCast z j, ← mul_assoc, mul_comm (z ^ kshift w), mul_assoc, ← zpow_add₀ hz0]

/-- Repaired uniqueness theorem for the generalized Weyl fractional difference equation: when `A0`
and all `A w` are closed, `Ω` is open and nonempty, each scalar kernel `a w` has a 1D $Z$-transform
on `Ω`, and the operator pencil is injective on `Ω`, there is at most one strong solution in
`uniqWeylVolterraOn A0 A Ω`. -/
theorem iniqvoltw_repaired {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {s : ℕ} {A0 : X →ₗ.[ℂ] X}
    {A : Fin s → (X →ₗ.[ℂ] X)} (hA0 : IsClosed (A0.graph : Set (X × X)))
    (hA : ∀ w, IsClosed ((A w).graph : Set (X × X))) {C : X →L[ℂ] X} {a : Fin s → ℕ → ℂ}
    {m : Fin s → ℕ} {k0 : ℤ} {kshift : Fin s → ℤ} {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (ha : ∀ w, HasScalarZTransform1DOn (Set.Ici 0) Ω (fun k ↦ a w k.toNat))
    (hinj : ∀ z ∈ Ω, (weylVolterraPencilOp A0 A a m k0 kshift z).ker = ⊥) {f u₁ u₂ : ℤ → X}
    (hu₁_mem : u₁ ∈ uniqWeylVolterraOn A0 A Ω) (hu₂_mem : u₂ ∈ uniqWeylVolterraOn A0 A Ω)
    (hu₁_sol : IsWeylVolterraSol A0 A C a m k0 kshift f u₁)
    (hu₂_sol : IsWeylVolterraSol A0 A C a m k0 kshift f u₂) : u₁ = u₂ := by
  let u : ℤ → X := fun k ↦ u₁ k - u₂ k
  have hu₁' := mem_uniqWeylVolterraOn_iff.1 hu₁_mem
  have hu₂' := mem_uniqWeylVolterraOn_iff.1 hu₂_mem
  have hu_mem : u ∈ uniqWeylVolterraOn A0 A Ω := by
    rw [mem_uniqWeylVolterraOn_iff]
    refine ⟨hasZTransform1DOn_sub_univ hu₁'.1 hu₂'.1,
      fun k ↦ A0.domain.sub_mem (hu₁'.2.1 k) (hu₂'.2.1 k), ?_, fun w ↦
      ⟨fun k ↦ (A w).domain.sub_mem ((hu₁'.2.2.2 w).1 k) ((hu₂'.2.2.2 w).1 k), ?_⟩⟩
    · rw [show (fun k ↦ applyLinearPMap A0 (u k)) =
          fun k ↦ applyLinearPMap A0 (u₁ k) - applyLinearPMap A0 (u₂ k) from
        funext fun k ↦ applyLinearPMap_sub_of_mem (hu₁'.2.1 k) (hu₂'.2.1 k)]
      exact hasZTransform1DOn_sub_univ hu₁'.2.2.1 hu₂'.2.2.1
    · rw [show (fun k ↦ applyLinearPMap (A w) (u k)) =
          fun k ↦ applyLinearPMap (A w) (u₁ k) - applyLinearPMap (A w) (u₂ k) from
        funext fun k ↦ applyLinearPMap_sub_of_mem ((hu₁'.2.2.2 w).1 k) ((hu₂'.2.2.2 w).1 k)]
      exact hasZTransform1DOn_sub_univ (hu₁'.2.2.2 w).2 (hu₂'.2.2.2 w).2
  have hu' := mem_uniqWeylVolterraOn_iff.1 hu_mem
  have hlhs_zero : ∀ k : ℤ,
      (∑ w : Fin s, weylFracDeriv (a w) (m w) (fun j ↦ applyLinearPMap (A w) (u j))
        (k + kshift w)) + applyLinearPMap A0 (u (k + k0)) = 0 := fun k ↦ by
    obtain ⟨hdom₁, h0₁, hk₁⟩ := ((isWeylVolterraSol_def _ _ _ _ _ _ _ _ _).1 hu₁_sol).2.2.2 k
    obtain ⟨hdom₂, h0₂, hk₂⟩ := ((isWeylVolterraSol_def _ _ _ _ _ _ _ _ _).1 hu₂_sol).2.2.2 k
    have hsub_eq :
        ((∑ w : Fin s, A w ⟨weylFracDeriv (a w) (m w) u₁ (k + kshift w), hdom₁ w⟩) +
            A0 ⟨u₁ (k + k0), h0₁⟩) -
          ((∑ w : Fin s, A w ⟨weylFracDeriv (a w) (m w) u₂ (k + kshift w), hdom₂ w⟩) +
            A0 ⟨u₂ (k + k0), h0₂⟩) = 0 := by rw [hk₁, hk₂, sub_self]
    rw [← hsub_eq]
    have h0_eq : applyLinearPMap A0 (u (k + k0)) =
        A0 ⟨u₁ (k + k0), h0₁⟩ - A0 ⟨u₂ (k + k0), h0₂⟩ := by
      rw [applyLinearPMap_sub_of_mem h0₁ h0₂, applyLinearPMap_of_mem h0₁,
        applyLinearPMap_of_mem h0₂]
    have hw_eq : ∀ w : Fin s,
        weylFracDeriv (a w) (m w) (fun j ↦ applyLinearPMap (A w) (u j)) (k + kshift w) =
          A w ⟨weylFracDeriv (a w) (m w) u₁ (k + kshift w), hdom₁ w⟩ -
            A w ⟨weylFracDeriv (a w) (m w) u₂ (k + kshift w), hdom₂ w⟩ := fun w ↦ by
      rw [← (applyLinearPMap_weylFracDeriv_of_isClosed (hA w) (m w) (hu'.2.2.2 w).1
          (hasWeylDeriv_of_hasZTransform1D_loc (ha w) hu'.1)
          (hasWeylDeriv_of_hasZTransform1D_loc (ha w) (hu'.2.2.2 w).2) (k + kshift w)).2,
        weylFracDeriv_sub (m w) (hasWeylDeriv_of_hasZTransform1D_loc (ha w) hu₁'.1)
          (hasWeylDeriv_of_hasZTransform1D_loc (ha w) hu₂'.1),
        applyLinearPMap_sub_of_mem (hdom₁ w) (hdom₂ w), applyLinearPMap_of_mem (hdom₁ w),
        applyLinearPMap_of_mem (hdom₂ w)]
    simp_rw [hw_eq, h0_eq, Finset.sum_sub_distrib]; abel
  have hzt_zero : ∀ z ∈ Ω, zTransform1D Set.univ u z = 0 := fun z hz ↦ by
    obtain ⟨hx, hlhs⟩ := zTransform1D_weylVolterra_lhs hA0 hA ha hu_mem hz
    rw [show (fun k ↦ (∑ w : Fin s, weylFracDeriv (a w) (m w)
        (fun j ↦ applyLinearPMap (A w) (u j)) (k + kshift w)) +
        applyLinearPMap A0 (u (k + k0))) = fun _ ↦ (0 : X) from funext hlhs_zero,
      zTransform1D_apply] at hlhs
    simp only [smul_zero, tsum_zero] at hlhs
    have hker : zTransform1D Set.univ u z ∈ (weylVolterraPencilOp A0 A a m k0 kshift z).ker :=
      ⟨⟨zTransform1D Set.univ u z, hx⟩, hlhs.symm, rfl⟩
    rwa [hinj z hz, Submodule.mem_bot] at hker
  funext k
  exact sub_eq_zero.1 (zTransform1D_eq_zero_of_isOpen hΩ_open hΩ_ne hu'.1 hzt_zero k trivial)

end RepairedSection43

end Papers.arxiv_2602_13381
