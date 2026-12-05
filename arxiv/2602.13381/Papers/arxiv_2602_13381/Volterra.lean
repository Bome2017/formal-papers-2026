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
public import Papers.arxiv_2602_13381.Convolution
public import Papers.arxiv_2602_13381.Transforms

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Abstract Multi-Term Volterra Difference Equations on `ℤⁿ` (`arXiv:2602.13381`)

This module formalizes the abstract multi-term Volterra difference equation results in barrelled
and sequentially complete Hausdorff locally convex complex spaces (`SCLCS`) inside
`namespace Papers.arxiv_2602_13381`, under standard Lean axioms:

- Counterexamples to the literal existence and uniqueness formulations:
  `movesvolt_counterexample`, `movesvolt_rhs_mismatch_counterexample`, and
  `iniqvolt_existence_counterexample`.
- Vector-space structure of the fixed-region uniqueness space `uniqVolterraOn_submodule`.
- Sharp uniqueness theorem `iniqvolt_repaired`.
- Sharp existence theorem `movesvolt_repaired` (with the Laurent representation hypothesis and
  `C f` right-hand side) and its concrete non-vacuity witness `movesvolt_repaired_nonvacuous`.
-/

public noncomputable section

namespace Papers.arxiv_2602_13381

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Pointwise

section PrivateVolterraHelpers

private lemma add_univ_eq_univ {α : Type*} [AddCommGroup α] {D : Set α} (hD : D.Nonempty) :
    D + Set.univ = Set.univ := by
  ext k
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  obtain ⟨d, hd⟩ := hD
  exact ⟨d, hd, k - d, trivial, add_sub_cancel d k⟩

private lemma hasZTransformOn_zero_univ {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} {Ω : Set (Fin n → ℂ)} (hΩ_ne : Ω.Nonempty)
    (hΩ_nz : ∀ z ∈ Ω, ∀ i : Fin n, z i ≠ 0) :
    HasZTransformOn Set.univ Ω (0 : (Fin n → ℤ) → X) := by
  refine (hasZTransformOn_def Set.univ Ω 0).2 ⟨⟨0, trivial⟩, hΩ_ne, fun z hz ↦ ?_⟩
  refine (hasZTransformAt_def Set.univ 0 z).2 ⟨fun k _ ↦ zPowDefined_of_ne_zero (hΩ_nz z hz) (-k),
    fun p _ ↦ by simp⟩

private lemma zTransform_zero_univ {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (z : Fin n → ℂ) :
    zTransform Set.univ (0 : (Fin n → ℤ) → X) z = 0 := by
  rw [zTransform_apply]
  simp

private lemma hasZTransformOn_finset_sum {ι X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} {Ω : Set (Fin n → ℂ)} (hΩ_ne : Ω.Nonempty)
    (hΩ_nz : ∀ z ∈ Ω, ∀ i : Fin n, z i ≠ 0) (s : Finset ι) (g : ι → (Fin n → ℤ) → X)
    (hg : ∀ i ∈ s, HasZTransformOn Set.univ Ω (g i)) :
    HasZTransformOn Set.univ Ω (fun k ↦ ∑ i ∈ s, g i k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hasZTransformOn_zero_univ (X := X) hΩ_ne hΩ_nz
  | @insert a s ha ih =>
    have hsum : (fun k ↦ ∑ i ∈ insert a s, g i k) =
        (1 : ℂ) • g a + (1 : ℂ) • (fun k ↦ ∑ i ∈ s, g i k) := by
      ext k
      simp [Finset.sum_insert ha]
    rw [hsum]
    exact hasZTransformOn_linear 1 1 (hg a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma zTransform_finset_sum {ι X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hΩ_ne : Ω.Nonempty) (hΩ_nz : ∀ z ∈ Ω, ∀ i : Fin n, z i ≠ 0) (s : Finset ι)
    (g : ι → (Fin n → ℤ) → X) (hg : ∀ i ∈ s, HasZTransformOn Set.univ Ω (g i))
    {z : Fin n → ℂ} (hz : z ∈ Ω) :
    zTransform Set.univ (fun k ↦ ∑ i ∈ s, g i k) z =
      ∑ i ∈ s, zTransform Set.univ (g i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zTransform_zero_univ (X := X) z
  | @insert a s ha ih =>
    have hsub : ∀ i ∈ s, HasZTransformOn Set.univ Ω (g i) :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum : (fun k ↦ ∑ i ∈ insert a s, g i k) =
        (1 : ℂ) • g a + (1 : ℂ) • (fun k ↦ ∑ i ∈ s, g i k) := by
      ext k
      simp [Finset.sum_insert ha]
    rw [hsum, zTransform_linear 1 1 (hg a (Finset.mem_insert_self a s))
      (hasZTransformOn_finset_sum hΩ_ne hΩ_nz s g hsub) hz, one_smul, one_smul,
      Finset.sum_insert ha, ih hsub]

private lemma hasZTransformOn_shift_univ {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} {Ω : Set (Fin n → ℂ)} {g : (Fin n → ℤ) → X}
    (hg : HasZTransformOn Set.univ Ω g) (a : Fin n → ℤ) :
    HasZTransformOn Set.univ Ω (fun k ↦ g (k + a)) := by
  have hza : ∀ z ∈ Ω, ZPowDefined z a := fun z hz ↦
    zPowDefined_of_ne_zero
      (forall_ne_zero_of_hasZTransformAt_univ (((hasZTransformOn_def Set.univ Ω g).1 hg).2.2 z hz))
      a
  simpa only [add_comm _ a] using hasZTransformOn_shift a (fun _ _ ↦ trivial) hg hza

private lemma zTransform_shift_univ {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {n : ℕ} {Ω : Set (Fin n → ℂ)}
    {g : (Fin n → ℤ) → X} (hg : HasZTransformOn Set.univ Ω g) (a : Fin n → ℤ)
    {z : Fin n → ℂ} (hz : z ∈ Ω) :
    zTransform Set.univ (fun k ↦ g (k + a)) z = mvZPow z a • zTransform Set.univ g z := by
  have hza : ∀ w ∈ Ω, ZPowDefined w a := fun w hw ↦
    zPowDefined_of_ne_zero
      (forall_ne_zero_of_hasZTransformAt_univ (((hasZTransformOn_def Set.univ Ω g).1 hg).2.2 w hw))
      a
  have hsh := zTransform_shift a (fun _ _ ↦ trivial) hg hza hz
  have hempty : (Set.univ : Set (Fin n → ℤ)) \ ((fun k ↦ a + k) '' Set.univ) = ∅ := by
    ext k
    simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_image, true_and, Set.mem_empty_iff_false,
      iff_false, not_not]
    exact ⟨k - a, add_sub_cancel a k⟩
  have hbd0 : (∑' k : ↑((Set.univ : Set (Fin n → ℤ)) \ ((fun k ↦ a + k) '' Set.univ)),
      mvZPow z (-k.1) • g k.1) = 0 := by
    have : IsEmpty ↑((Set.univ : Set (Fin n → ℤ)) \ ((fun k ↦ a + k) '' Set.univ)) := by
      rw [hempty]
      exact Set.isEmpty_coe_sort.2 rfl
    exact tsum_empty
  rw [hbd0, sub_zero] at hsh
  simpa only [add_comm _ a] using hsh

private lemma hasZTransformOn_mono_region {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} {D : Set (Fin n → ℤ)} {U Ω : Set (Fin n → ℂ)}
    {f : (Fin n → ℤ) → X} (hU_sub : U ⊆ Ω) (hU_ne : U.Nonempty) (hf : HasZTransformOn D Ω f) :
    HasZTransformOn D U f :=
  let hf' := (hasZTransformOn_def D Ω f).1 hf
  (hasZTransformOn_def D U f).2 ⟨hf'.1, hU_ne, fun z hz ↦ hf'.2.2 z (hU_sub hz)⟩

private lemma applyLinearPMap_discreteConv_of_isClosed {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [SeqCompleteSpace X] {n : ℕ} {D' : Set (Fin n → ℤ)}
    {A : X →ₗ.[ℂ] X} (hA : IsClosed (A.graph : Set (X × X))) {a : (Fin n → ℤ) → ℂ}
    {v : (Fin n → ℤ) → X} {k : Fin n → ℤ} (hdom : ∀ m, v m ∈ A.domain)
    (hv : HasDiscreteConvAt D' Set.univ a v k)
    (hAv : HasDiscreteConvAt D' Set.univ a (fun m ↦ applyLinearPMap A (v m)) k) :
    discreteConv D' Set.univ a v k ∈ A.domain ∧
      applyLinearPMap A (discreteConv D' Set.univ a v k) =
        discreteConv D' Set.univ a (fun m ↦ applyLinearPMap A (v m)) k := by
  have hsum_v : Summable fun m : {m : Fin n → ℤ // m ∈ Set.univ ∧ k - m ∈ D'} ↦
      a (k - m.1) • v m.1 :=
    LocallyConvex.summable_of_countable_of_continuous_seminorm fun p hp ↦ by
      simpa only [map_smul_eq_mul] using (hasDiscreteConvAt_def D' Set.univ a v k).1 hv p hp
  have hdom' : ∀ m : {m : Fin n → ℤ // m ∈ Set.univ ∧ k - m ∈ D'},
      a (k - m.1) • v m.1 ∈ A.domain := fun m ↦ A.domain.smul_mem _ (hdom m.1)
  have hmap : ∀ m : {m : Fin n → ℤ // m ∈ Set.univ ∧ k - m ∈ D'},
      applyLinearPMap A (a (k - m.1) • v m.1) =
        a (k - m.1) • applyLinearPMap A (v m.1) := fun m ↦ by
    rw [applyLinearPMap_of_mem (hdom' m), applyLinearPMap_of_mem (hdom m.1)]
    exact A.map_smul (a (k - m.1)) ⟨v m.1, hdom m.1⟩
  have hsum_Av : Summable fun m : {m : Fin n → ℤ // m ∈ Set.univ ∧ k - m ∈ D'} ↦
      applyLinearPMap A (a (k - m.1) • v m.1) := by
    refine (LocallyConvex.summable_of_countable_of_continuous_seminorm fun p hp ↦ by
      simpa only [map_smul_eq_mul] using
        (hasDiscreteConvAt_def D' Set.univ a (fun m ↦ applyLinearPMap A (v m)) k).1 hAv p hp).congr
      fun m ↦ (hmap m).symm
  have hts := applyLinearPMap_tsum_of_isClosed hA hsum_v hdom' hsum_Av
  rw [discreteConv_apply, discreteConv_apply]
  exact ⟨hts.1, hts.2.trans (tsum_congr hmap)⟩

private lemma volterra_lhs_zTransform {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {n s : ℕ} {l : Fin s → ℕ}
    {Dker : Fin s → Set (Fin n → ℤ)} {B : X →ₗ.[ℂ] X}
    {A : (i : Fin s) → Fin (l i + 1) → (X →ₗ.[ℂ] X)}
    {a : (i : Fin s) → Fin (l i + 1) → (Fin n → ℤ) → ℂ}
    {kshift : (i : Fin s) → Fin (l i + 1) → Fin n → ℤ} {Ω : Set (Fin n → ℂ)}
    (hB_closed : IsClosed (B.graph : Set (X × X)))
    (hA_closed : ∀ i j, IsClosed ((A i j).graph : Set (X × X)))
    (hDker_ne : ∀ i, (Dker i).Nonempty)
    (ha_zt : ∀ i j, HasScalarZTransformOn (Dker i) Ω (a i j))
    {u : (Fin n → ℤ) → X} (hu : u ∈ uniqVolterraOn l B A Ω) :
    let LHS : (Fin n → ℤ) → X := fun k ↦
      applyLinearPMap B (u k) +
        ∑ i : Fin s, ∑ j : Fin (l i + 1),
          discreteConv (Dker i) Set.univ (a i j)
            (fun m ↦ applyLinearPMap (A i j) (u m)) (k + kshift i j)
    HasZTransformOn Set.univ Ω LHS ∧
      ∀ z ∈ Ω, ∃ hdom : zTransform Set.univ u z ∈ (volterraPencilOp l Dker B A a kshift z).domain,
        zTransform Set.univ LHS z =
          volterraPencilOp l Dker B A a kshift z ⟨zTransform Set.univ u z, hdom⟩ := by
  intro LHS
  obtain ⟨hu_zt, hu_Bdom, hBu_zt, hu_A⟩ := (mem_uniqVolterraOn_iff).1 hu
  have hΩ_ne : Ω.Nonempty := ((hasZTransformOn_def Set.univ Ω u).1 hu_zt).2.1
  have hΩ_nz : ∀ z ∈ Ω, ∀ i : Fin n, z i ≠ 0 := fun z hz ↦
    forall_ne_zero_of_hasZTransformAt_univ (((hasZTransformOn_def Set.univ Ω u).1 hu_zt).2.2 z hz)
  have hterm_zt : ∀ (i : Fin s) (j : Fin (l i + 1)),
      HasZTransformOn Set.univ Ω (fun k ↦
        discreteConv (Dker i) Set.univ (a i j)
          (fun m ↦ applyLinearPMap (A i j) (u m)) (k + kshift i j)) := fun i j ↦ by
    have hconv := hasZTransformOn_discreteConv (ha_zt i j) (hu_A i j).2
    rw [add_univ_eq_univ (hDker_ne i)] at hconv
    exact hasZTransformOn_shift_univ hconv (kshift i j)
  have hinner_zt : ∀ i : Fin s,
      HasZTransformOn Set.univ Ω (fun k ↦ ∑ j : Fin (l i + 1),
        discreteConv (Dker i) Set.univ (a i j)
          (fun m ↦ applyLinearPMap (A i j) (u m)) (k + kshift i j)) := fun i ↦
    hasZTransformOn_finset_sum hΩ_ne hΩ_nz Finset.univ _ fun j _ ↦ hterm_zt i j
  have houter_zt :
      HasZTransformOn Set.univ Ω (fun k ↦ ∑ i : Fin s, ∑ j : Fin (l i + 1),
        discreteConv (Dker i) Set.univ (a i j)
          (fun m ↦ applyLinearPMap (A i j) (u m)) (k + kshift i j)) :=
    hasZTransformOn_finset_sum hΩ_ne hΩ_nz Finset.univ _ fun i _ ↦ hinner_zt i
  have hLHS_eq : LHS = (1 : ℂ) • (fun k ↦ applyLinearPMap B (u k)) +
      (1 : ℂ) • (fun k ↦ ∑ i : Fin s, ∑ j : Fin (l i + 1),
        discreteConv (Dker i) Set.univ (a i j)
          (fun m ↦ applyLinearPMap (A i j) (u m)) (k + kshift i j)) := by
    ext k
    simp [LHS]
  have hLHS_zt : HasZTransformOn Set.univ Ω LHS := by
    rw [hLHS_eq]
    exact hasZTransformOn_linear 1 1 hBu_zt houter_zt
  refine ⟨hLHS_zt, fun z hz ↦ ?_⟩
  have hBcomm := zTransform_applyLinearPMap_of_isClosed hB_closed hu_zt hBu_zt
    (fun k _ ↦ hu_Bdom k) hz
  have hAcomm : ∀ i j, zTransform Set.univ u z ∈ (A i j).domain ∧
      applyLinearPMap (A i j) (zTransform Set.univ u z) =
        zTransform Set.univ (fun k ↦ applyLinearPMap (A i j) (u k)) z := fun i j ↦
    zTransform_applyLinearPMap_of_isClosed (hA_closed i j) hu_zt (hu_A i j).2
      (fun k _ ↦ (hu_A i j).1 k) hz
  have hdom : zTransform Set.univ u z ∈ (volterraPencilOp l Dker B A a kshift z).domain :=
    mem_volterraPencilOp_domain_iff.2 ⟨hBcomm.1, fun i j ↦ (hAcomm i j).1⟩
  refine ⟨hdom, ?_⟩
  rw [hLHS_eq, zTransform_linear 1 1 hBu_zt houter_zt hz, one_smul, one_smul,
    zTransform_finset_sum hΩ_ne hΩ_nz Finset.univ _ (fun i _ ↦ hinner_zt i) hz,
    volterraPencilOp_apply hdom, ← applyLinearPMap_of_mem hBcomm.1, hBcomm.2]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zTransform_finset_sum hΩ_ne hΩ_nz Finset.univ _ (fun j _ ↦ hterm_zt i j) hz]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconv_zt := hasZTransformOn_discreteConv (ha_zt i j) (hu_A i j).2
  rw [add_univ_eq_univ (hDker_ne i)] at hconv_zt
  have hconv_val := zTransform_discreteConv (ha_zt i j) (hu_A i j).2 hz
  rw [add_univ_eq_univ (hDker_ne i)] at hconv_val
  rw [zTransform_shift_univ hconv_zt (kshift i j) hz, hconv_val, smul_smul,
    ← applyLinearPMap_of_mem (hAcomm i j).1, (hAcomm i j).2]

private lemma applyLinearPMap_toPMap_top {X : Type*} [AddCommGroup X] [Module ℂ X]
    (T : X →ₗ[ℂ] X) (x : X) :
    applyLinearPMap (T.toPMap ⊤) x = T x := by
  have hx : x ∈ (T.toPMap ⊤).domain := by rw [LinearMap.toPMap_domain]; trivial
  rw [applyLinearPMap_of_mem hx]
  exact LinearMap.toPMap_apply T ⊤ ⟨x, trivial⟩

private lemma isClosed_graph_toPMap_top {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [T2Space X] (T : X →L[ℂ] X) :
    IsClosed ((T.toLinearMap.toPMap ⊤).graph : Set (X × X)) := by
  have heq : ((T.toLinearMap.toPMap ⊤).graph : Set (X × X)) = {p : X × X | T p.1 = p.2} := by
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨x', hx'⟩, h1, h2⟩
      dsimp only at h1 h2
      subst h1
      simpa [LinearMap.toPMap_apply] using h2
    · intro h
      refine ⟨⟨x, trivial⟩, rfl, ?_⟩
      simpa [LinearMap.toPMap_apply] using h
  rw [heq]
  exact isClosed_eq (T.continuous.comp continuous_fst) continuous_snd

private lemma circleIntegral_zero_zpow_loc {r : ℝ} (hr : 0 < r) (m : ℤ) :
    (∮ z in C(0, r), z ^ m) = if m = -1 then 2 * Real.pi * Complex.I else 0 := by
  by_cases hm : m = -1
  · subst hm
    simp only [↓reduceIte, zpow_neg_one]
    simpa only [sub_zero] using
      circleIntegral.integral_sub_inv_of_mem_ball (c := 0) (Metric.mem_ball_self hr)
  · simp only [hm, ↓reduceIte]
    simpa only [sub_zero] using circleIntegral.integral_sub_zpow_of_ne hm 0 0 r

private lemma resolventKernel_const_clm_fin1 (r : Fin 1 → ℝ) (hr : ∀ i, 0 < r i)
    (T : ℂ →L[ℂ] ℂ) (hcont : ∀ x : ℂ, ContinuousOn (fun _ : Fin 1 → ℂ ↦ T x) (torus r))
    (k : Fin 1 → ℤ) (x : ℂ) :
    resolventKernel r (fun _ ↦ T) hr hcont k x = if k = 0 then T x else 0 := by
  rw [resolventKernel_apply, resolventKernelVec_apply, pow_one, iteratedCircleIntegral_def]
  have hcont_pow : ContinuousOn (fun z : Fin 1 → ℂ ↦ ∏ i : Fin 1, z i ^ (k i - 1))
      (Set.pi Set.univ fun i : Fin 1 ↦ Metric.sphere (0 : ℂ) |r i|) :=
    continuousOn_finsetProd Finset.univ fun i _ ↦
      (continuous_apply i).continuousOn.zpow₀ (k i - 1) fun z hz ↦ by
        have hzi := hz i (Set.mem_univ i)
        rw [Metric.mem_sphere, dist_zero_right, abs_of_pos (hr i)] at hzi
        exact Or.inl (norm_pos_iff.1 (hzi.symm ▸ hr i))
  have hsmul : (fun z : Fin 1 → ℂ ↦ (∏ i : Fin 1, z i ^ (k i - 1)) • T x) =
      fun z : Fin 1 → ℂ ↦ T x • (∏ i : Fin 1, z i ^ (k i - 1)) :=
    funext fun z ↦ by simp [smul_eq_mul, mul_comm]
  rw [hsmul, iteratedCircleIntegralAt_const_smul (T x) 0 r hcont_pow]
  have hprod := iteratedCircleIntegralAt_prod_scalar (0 : Fin 1 → ℂ) r
    (f := fun i w ↦ w ^ (k i - 1)) fun i ↦
      continuousOn_id.zpow₀ (k i - 1) fun w hw ↦ by
        rw [Metric.mem_sphere, Pi.zero_apply, dist_zero_right, abs_of_pos (hr i)] at hw
        exact Or.inl (norm_pos_iff.1 (hw.symm ▸ hr i))
  rw [hprod, Fin.prod_univ_one, Pi.zero_apply, circleIntegral_zero_zpow_loc (hr 0)]
  have hpi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      Complex.I_ne_zero
  by_cases hk : k = 0
  · subst hk
    simp only [Pi.zero_apply, zero_sub, ↓reduceIte, smul_eq_mul]
    field_simp [hpi_ne]
  · have hk0 : k 0 - 1 ≠ -1 := fun h ↦ hk (funext fun i ↦ by
      rw [Subsingleton.elim i 0]; simp only [Pi.zero_apply]; omega)
    simp [hk, hk0]

private lemma hasZTransformOn_singleton_clm {D' : Set (Fin 1 → ℤ)} {k₀ : Fin 1 → ℤ}
    (hD' : D' = {k₀}) {Ω : Set (Fin 1 → ℂ)} (hΩ_ne : Ω.Nonempty)
    (hΩ_nz : ∀ z ∈ Ω, ∀ i : Fin 1, z i ≠ 0) (G : (Fin 1 → ℤ) → (ℂ →L[ℂ] ℂ)) :
    HasZTransformOn D' Ω G := by
  subst hD'
  refine (hasZTransformOn_def {k₀} Ω G).2 ⟨⟨k₀, rfl⟩, hΩ_ne, fun z hz ↦ ?_⟩
  refine (hasZTransformAt_def {k₀} G z).2 ⟨fun k _ ↦ zPowDefined_of_ne_zero (hΩ_nz z hz) (-k),
    fun p _ ↦ Summable.of_finite⟩

private lemma hasZTransformOn_delta_fin1 {Ω : Set (Fin 1 → ℂ)} (hΩ_ne : Ω.Nonempty)
    (hΩ_nz : ∀ z ∈ Ω, ∀ i : Fin 1, z i ≠ 0) :
    HasZTransformOn Set.univ Ω (fun k : Fin 1 → ℤ ↦ if k = 0 then (1 : ℂ) else 0) := by
  refine (hasZTransformOn_def Set.univ Ω _).2 ⟨⟨0, trivial⟩, hΩ_ne, fun z hz ↦ ?_⟩
  refine (hasZTransformAt_def Set.univ _ z).2 ⟨fun k _ ↦ zPowDefined_of_ne_zero (hΩ_nz z hz) (-k),
    fun p _ ↦ ?_⟩
  refine summable_of_ne_finset_zero (s := {(⟨0, trivial⟩ : (Set.univ : Set (Fin 1 → ℤ)))})
    fun k hk ↦ ?_
  have hk0 : k.1 ≠ 0 := fun h ↦ hk (Finset.mem_singleton.2 (Subtype.ext h))
  simp [hk0]

private lemma isWeaklyHolomorphicOnMV_const {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} {V : Set (Fin n → ℂ)} (hV : IsOpen V) (x : X) :
    IsWeaklyHolomorphicOnMV (fun _ : Fin n → ℂ ↦ x) V :=
  (isWeaklyHolomorphicOnMV_def _ V).2 ⟨hV, fun _ ↦ differentiableOn_const _⟩

private lemma ce_annulus_props :
    let Ω : Set (Fin 1 → ℂ) := {z | 1 / 2 < ‖z 0‖ ∧ ‖z 0‖ < 2}
    IsOpen Ω ∧ torus (fun _ : Fin 1 ↦ (1 : ℝ)) ⊆ Ω ∧ Ω.Nonempty ∧
      ∀ z ∈ Ω, ∀ i : Fin 1, z i ≠ 0 := by
  intro Ω
  refine ⟨(isOpen_lt continuous_const (continuous_norm.comp (continuous_apply 0))).inter
      (isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const),
    fun z hz ↦ by
      have h0 : ‖z 0‖ = 1 := mem_torus.1 hz 0
      exact ⟨by linarith, by linarith⟩,
    ⟨fun _ ↦ (1 : ℂ), by simp [Ω]; norm_num⟩,
    fun z hz i ↦ by rw [Subsingleton.elim i 0]; exact norm_pos_iff.1 (by linarith [hz.1])⟩

private lemma ce_id_zero_setup :
    IsClosed (((LinearMap.id : ℂ →ₗ[ℂ] ℂ).toPMap ⊤).graph : Set (ℂ × ℂ)) ∧
      (∀ (i : Fin 1) (_ : Fin ((fun _ : Fin 1 ↦ (0 : ℕ)) i + 1)),
        IsClosed (((0 : ℂ →ₗ[ℂ] ℂ).toPMap ⊤).graph : Set (ℂ × ℂ))) ∧
      (∀ _ : Fin 1, (natOrthant 1).Nonempty) ∧
      (∀ (i : Fin 1) (_ : Fin ((fun _ : Fin 1 ↦ (0 : ℕ)) i + 1)),
        HasScalarZTransformOn (natOrthant 1) {z : Fin 1 → ℂ | 1 / 2 < ‖z 0‖ ∧ ‖z 0‖ < 2}
          (fun _ ↦ (0 : ℂ))) ∧
      (∀ z ∈ ({z : Fin 1 → ℂ | 1 / 2 < ‖z 0‖ ∧ ‖z 0‖ < 2} : Set (Fin 1 → ℂ)),
        (volterraPencilOp (fun _ : Fin 1 ↦ (0 : ℕ)) (fun _ ↦ natOrthant 1)
          ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).toPMap ⊤)
          (fun _ _ ↦ (0 : ℂ →ₗ[ℂ] ℂ).toPMap ⊤) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) z).ker = ⊥) := by
  obtain ⟨_, _, hΩ_ne, hΩ_nz⟩ := ce_annulus_props
  have hDker_ne : ∀ _ : Fin 1, (natOrthant 1).Nonempty :=
    fun _ ↦ ⟨0, mem_natOrthant.2 fun _ ↦ le_rfl⟩
  refine ⟨isClosed_graph_toPMap_top (ContinuousLinearMap.id ℂ ℂ),
    fun _ _ ↦ isClosed_graph_toPMap_top (0 : ℂ →L[ℂ] ℂ), hDker_ne,
    fun i _ ↦ (hasScalarZTransformOn_def _ _ _).2
      ⟨hDker_ne i, hΩ_ne, fun z hz k _ ↦ zPowDefined_of_ne_zero (hΩ_nz z hz) (-k),
        fun _ _ ↦ by simp⟩,
    fun z _ ↦ LinearPMap.ker_eq_bot.2 fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq ↦
      Subtype.ext (by simpa [volterraPencilOp_apply, LinearMap.toPMap_apply] using heq)⟩

end PrivateVolterraHelpers

section Counterexamples

/-- Counterexample refuting the literal multidimensional Volterra existence theorem: on `X = ℂ`,
`n = 1`, `s = 1`, `B = id`, `A = 0`, `a = 0`, `C = id`, `D' = {1}`, `r = 1`, and
`Ω = {z | 1/2 < ‖z 0‖ < 2}`, all standing and local hypotheses (closedness, `C`-resolvent
holomorphicity, torus supremum bounds, iterated convolution bounds, and `Z`-transform existence)
hold, yet `u = R * f` vanishes identically and fails to solve the Volterra equation for both
right-hand sides `f` and `C ∘ f`. -/
theorem movesvolt_counterexample :
    let l : Fin 1 → ℕ := fun _ ↦ 0
    let Dker : Fin 1 → Set (Fin 1 → ℤ) := fun _ ↦ natOrthant 1
    let B : ℂ →ₗ.[ℂ] ℂ := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).toPMap ⊤
    let A : (i : Fin 1) → Fin (l i + 1) → (ℂ →ₗ.[ℂ] ℂ) :=
      fun _ _ ↦ (0 : ℂ →ₗ[ℂ] ℂ).toPMap ⊤
    let a : (i : Fin 1) → Fin (l i + 1) → (Fin 1 → ℤ) → ℂ := fun _ _ _ ↦ 0
    let kshift : (i : Fin 1) → Fin (l i + 1) → Fin 1 → ℤ := fun _ _ _ ↦ 0
    let C : ℂ →L[ℂ] ℂ := ContinuousLinearMap.id ℂ ℂ
    let D' : Set (Fin 1 → ℤ) := {fun _ ↦ (1 : ℤ)}
    let r : Fin 1 → ℝ := fun _ ↦ 1
    let Ω : Set (Fin 1 → ℂ) := {z | 1 / 2 < ‖z 0‖ ∧ ‖z 0‖ < 2}
    let f : (Fin 1 → ℤ) → ℂ := fun k ↦ if k = 0 then (1 : ℂ) else 0
    let Res : (Fin 1 → ℂ) → (ℂ →L[ℂ] ℂ) := fun _ ↦ ContinuousLinearMap.id ℂ ℂ
    have hr : ∀ i : Fin 1, 0 < r i := fun _ ↦ zero_lt_one
    have hR_cont : ∀ x : ℂ, ContinuousOn (fun z ↦ Res z x) (torus r) :=
      fun _ ↦ continuousOn_const
    let R : (Fin 1 → ℤ) → (ℂ →L[ℂ] ℂ) := resolventKernel r Res hr hR_cont
    let BR : (Fin 1 → ℤ) → (ℂ →L[ℂ] ℂ) := R
    let AR : (i : Fin 1) → Fin (l i + 1) → (Fin 1 → ℤ) → (ℂ →L[ℂ] ℂ) := fun _ _ _ ↦ 0
    let u : (Fin 1 → ℤ) → ℂ := opDiscreteConv D' Set.univ R f
    IsClosed (B.graph : Set (ℂ × ℂ)) ∧
      (∀ i j, IsClosed ((A i j).graph : Set (ℂ × ℂ))) ∧
      (∀ i, (Dker i).Nonempty) ∧
      IsOpen Ω ∧
      torus r ⊆ Ω ∧
      D'.Nonempty ∧
      (∀ z ∈ Ω, IsCResolvent (volterraPencilOp l Dker B A a kshift z) C (Res z)) ∧
      (∀ x : ℂ, IsWeaklyHolomorphicOnMV (fun z ↦ Res z x) Ω) ∧
      (∀ k (p : Seminorm ℂ ℂ), Continuous p →
        Summable fun m : {m : Fin 1 → ℤ // m ∈ Set.univ ∧ k - m ∈ D'} ↦
          (∏ i : Fin 1, r i ^ (k i - m.1 i)) * sSup ((fun w ↦ p (Res w (f m.1))) '' torus r)) ∧
      (∀ k (p : Seminorm ℂ ℂ), Continuous p →
        Summable fun m : {m : Fin 1 → ℤ // m ∈ Set.univ ∧ k - m ∈ D'} ↦
          (∏ i : Fin 1, r i ^ (k i - m.1 i)) *
            sSup ((fun w ↦ p (applyLinearPMap B (Res w (f m.1)))) '' torus r)) ∧
      (∀ i j k (p : Seminorm ℂ ℂ), Continuous p →
        Summable fun m : {m : Fin 1 → ℤ // m ∈ Set.univ ∧ k - m ∈ D'} ↦
          (∏ idx : Fin 1, r idx ^ (k idx - m.1 idx)) *
            sSup ((fun w ↦ p (applyLinearPMap (A i j) (Res w (f m.1)))) '' torus r)) ∧
      (∀ k i j (p : Seminorm ℂ ℂ), Continuous p →
        Summable fun m : {m : Fin 1 → ℤ // m ∈ Set.univ ∧ k - m ∈ Dker i} ↦
          ‖a i j (k - m.1)‖ * ∑' q : {q : Fin 1 → ℤ // q ∈ Set.univ ∧ m.1 - q ∈ D'},
            (∏ idx : Fin 1, r idx ^ (m.1 idx - q.1 idx)) *
              sSup ((fun w ↦ p (Res w (f q.1))) '' torus r)) ∧
      (∀ k i j (p : Seminorm ℂ ℂ), Continuous p →
        Summable fun m : {m : Fin 1 → ℤ // m ∈ Set.univ ∧ k - m ∈ Dker i} ↦
          ‖a i j (k - m.1)‖ * ∑' q : {q : Fin 1 → ℤ // q ∈ Set.univ ∧ m.1 - q ∈ D'},
            (∏ idx : Fin 1, r idx ^ (m.1 idx - q.1 idx)) *
              sSup ((fun w ↦ p (applyLinearPMap B (Res w (f q.1)))) '' torus r)) ∧
      (∀ k i j i' j' (p : Seminorm ℂ ℂ), Continuous p →
        Summable fun m : {m : Fin 1 → ℤ // m ∈ Set.univ ∧ k - m ∈ Dker i} ↦
          ‖a i j (k - m.1)‖ * ∑' q : {q : Fin 1 → ℤ // q ∈ Set.univ ∧ m.1 - q ∈ D'},
            (∏ idx : Fin 1, r idx ^ (m.1 idx - q.1 idx)) *
              sSup ((fun w ↦ p (applyLinearPMap (A i' j') (Res w (f q.1)))) '' torus r)) ∧
      (∀ k ∈ D', ∀ x : ℂ, R k x ∈ B.domain ∧ applyLinearPMap B (R k x) = BR k x) ∧
      (∀ i j, ∀ k ∈ D', ∀ x : ℂ, R k x ∈ (A i j).domain ∧
        applyLinearPMap (A i j) (R k x) = AR i j k x) ∧
      HasZTransformOn Set.univ Ω f ∧
      (∀ i j, HasScalarZTransformOn (Dker i) Ω (a i j)) ∧
      HasZTransformOn D' Ω R ∧
      HasZTransformOn D' Ω BR ∧
      (∀ i j, HasZTransformOn D' Ω (AR i j)) ∧
      ¬ IsVolterraSol l Dker B A a kshift f u ∧
      ¬ IsVolterraSol l Dker B A a kshift (fun k ↦ C (f k)) u := by
  intro l Dker B A a kshift C D' r Ω f Res hr hR_cont R BR AR u
  obtain ⟨hΩ_open, htorus_sub, hΩ_ne, hΩ_nz⟩ := ce_annulus_props
  obtain ⟨hB_closed, hA_closed, hDker_ne, ha_zt, hker_bot⟩ := ce_id_zero_setup
  have hCRes : ∀ z ∈ Ω, IsCResolvent (volterraPencilOp l Dker B A a kshift z) C (Res z) :=
    fun z hz ↦ (isCResolvent_def _ _ _).2 ⟨hker_bot z hz,
      fun x ↦ ⟨mem_volterraPencilOp_domain_iff.2 ⟨trivial, fun _ _ ↦ trivial⟩,
        by simp [volterraPencilOp_apply, B, A, Res, C, LinearMap.toPMap_apply]⟩⟩
  have hfib_fin : ∀ k : Fin 1 → ℤ, Finite {m : Fin 1 → ℤ // m ∈ Set.univ ∧ k - m ∈ D'} :=
    fun k ↦ ((Set.finite_singleton (k - fun _ ↦ (1 : ℤ))).subset
      (t := {m : Fin 1 → ℤ | m ∈ Set.univ ∧ k - m ∈ D'}) fun m hm ↦
      Set.mem_singleton_iff.2 (eq_sub_of_add_eq (by
        have h1 : k - m = fun _ ↦ (1 : ℤ) := hm.2
        rw [← h1, add_sub_cancel]))).to_subtype
  have hR_val : ∀ k ∈ D', R k = 0 := fun k hk ↦ ContinuousLinearMap.ext fun x ↦ by
    have hk_ne : k ≠ 0 := fun h0 ↦ by have := congr_fun (hk.symm.trans h0) 0; norm_num at this
    simpa [R, hk_ne] using resolventKernel_const_clm_fin1 r hr C hR_cont k x
  have hu_zero : ∀ k, u k = 0 := fun k ↦ by
    rw [show u k = opDiscreteConv D' Set.univ R f k from rfl, opDiscreteConv_apply]
    exact (tsum_congr fun m ↦ by rw [hR_val (k - m.1) m.2.2, zero_apply]).trans tsum_zero
  have hnot_sol : ¬ IsVolterraSol l Dker B A a kshift f u := fun hsol ↦ by
    obtain ⟨_, h0⟩ := ((isVolterraSol_def _ _ _ _ _ _ _ _).1 hsol).2.2.2 0
    simp [hu_zero, B, A, f, applyLinearPMap_toPMap_top, LinearMap.toPMap_apply] at h0
  refine ⟨hB_closed, hA_closed, hDker_ne, hΩ_open, htorus_sub, ⟨fun _ ↦ 1, rfl⟩, hCRes,
    fun x ↦ isWeaklyHolomorphicOnMV_const hΩ_open (Res 0 x),
    fun k _ _ ↦ by have := hfib_fin k; exact Summable.of_finite,
    fun k _ _ ↦ by have := hfib_fin k; exact Summable.of_finite,
    fun _ _ k _ _ ↦ by have := hfib_fin k; exact Summable.of_finite,
    fun _ _ _ _ _ ↦ by simp [a],
    fun _ _ _ _ _ ↦ by simp [a],
    fun _ _ _ _ _ _ _ ↦ by simp [a],
    fun _ _ x ↦ ⟨trivial, by simp [B, BR, applyLinearPMap_toPMap_top]⟩,
    fun _ _ _ _ x ↦ ⟨trivial, by simp [A, AR, applyLinearPMap_toPMap_top]⟩,
    hasZTransformOn_delta_fin1 hΩ_ne hΩ_nz, ha_zt,
    hasZTransformOn_singleton_clm rfl hΩ_ne hΩ_nz R,
    hasZTransformOn_singleton_clm rfl hΩ_ne hΩ_nz BR,
    fun i j ↦ hasZTransformOn_singleton_clm rfl hΩ_ne hΩ_nz (AR i j),
    hnot_sol, by simpa [C] using hnot_sol⟩

/-- Counterexample witnessing the right-hand-side `f(k)` versus `C f(k)` mismatch in the
multidimensional Volterra existence theorem: with `D' = {0}`, `C = 0`, `Res = 0`, and `f = δ₀`,
all hypotheses and even the exact Laurent representation `zTransform D' R z = Res z` hold on all
of `Ω`, yet `u = R * f ≡ 0` fails `IsVolterraSol` for the unscaled right-hand side `f`. -/
theorem movesvolt_rhs_mismatch_counterexample :
    let l : Fin 1 → ℕ := fun _ ↦ 0
    let B : ℂ →ₗ.[ℂ] ℂ := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).toPMap ⊤
    let C : ℂ →L[ℂ] ℂ := 0
    let A : (i : Fin 1) → Fin (l i + 1) → (ℂ →ₗ.[ℂ] ℂ) :=
      fun _ _ ↦ (0 : ℂ →ₗ[ℂ] ℂ).toPMap ⊤
    let Res : (Fin 1 → ℂ) → (ℂ →L[ℂ] ℂ) := fun _ ↦ 0
    let D' : Set (Fin 1 → ℤ) := {0}
    let Dker : Fin 1 → Set (Fin 1 → ℤ) := fun _ ↦ natOrthant 1
    let r : Fin 1 → ℝ := fun _ ↦ 1
    let Ω : Set (Fin 1 → ℂ) := {z | 1 / 2 < ‖z 0‖ ∧ ‖z 0‖ < 2}
    let a : (i : Fin 1) → Fin (l i + 1) → (Fin 1 → ℤ) → ℂ := fun _ _ _ ↦ 0
    let kshift : (i : Fin 1) → Fin (l i + 1) → Fin 1 → ℤ := fun _ _ _ ↦ 0
    let f : (Fin 1 → ℤ) → ℂ := fun k ↦ if k = 0 then (1 : ℂ) else 0
    have hr : ∀ i : Fin 1, 0 < r i := fun _ ↦ zero_lt_one
    have hR_cont : ∀ x : ℂ, ContinuousOn (fun z ↦ Res z x) (torus r) :=
      fun _ ↦ continuousOn_const
    let R : (Fin 1 → ℤ) → (ℂ →L[ℂ] ℂ) := resolventKernel r Res hr hR_cont
    let BR : (Fin 1 → ℤ) → (ℂ →L[ℂ] ℂ) := 0
    let AR : (i : Fin 1) → Fin (l i + 1) → (Fin 1 → ℤ) → (ℂ →L[ℂ] ℂ) := fun _ _ _ ↦ 0
    let u : (Fin 1 → ℤ) → ℂ := opDiscreteConv D' Set.univ R f
    IsClosed (B.graph : Set (ℂ × ℂ)) ∧
      (∀ i j, IsClosed ((A i j).graph : Set (ℂ × ℂ))) ∧
      (∀ i, (Dker i).Nonempty) ∧
      IsOpen Ω ∧
      torus r ⊆ Ω ∧
      D'.Nonempty ∧
      (∀ z ∈ Ω, IsCResolvent (volterraPencilOp l Dker B A a kshift z) C (Res z)) ∧
      (∀ x : ℂ, IsWeaklyHolomorphicOnMV (fun z ↦ Res z x) Ω) ∧
      (∀ k (p : Seminorm ℂ ℂ), Continuous p →
        Summable fun m : {m : Fin 1 → ℤ // m ∈ Set.univ ∧ k - m ∈ D'} ↦
          (∏ i : Fin 1, r i ^ (k i - m.1 i)) * sSup ((fun w ↦ p (Res w (f m.1))) '' torus r)) ∧
      (∀ k (p : Seminorm ℂ ℂ), Continuous p →
        Summable fun m : {m : Fin 1 → ℤ // m ∈ Set.univ ∧ k - m ∈ D'} ↦
          (∏ i : Fin 1, r i ^ (k i - m.1 i)) *
            sSup ((fun w ↦ p (applyLinearPMap B (Res w (f m.1)))) '' torus r)) ∧
      (∀ i j k (p : Seminorm ℂ ℂ), Continuous p →
        Summable fun m : {m : Fin 1 → ℤ // m ∈ Set.univ ∧ k - m ∈ D'} ↦
          (∏ idx : Fin 1, r idx ^ (k idx - m.1 idx)) *
            sSup ((fun w ↦ p (applyLinearPMap (A i j) (Res w (f m.1)))) '' torus r)) ∧
      (∀ k i j (p : Seminorm ℂ ℂ), Continuous p →
        Summable fun m : {m : Fin 1 → ℤ // m ∈ Set.univ ∧ k - m ∈ Dker i} ↦
          ‖a i j (k - m.1)‖ * ∑' q : {q : Fin 1 → ℤ // q ∈ Set.univ ∧ m.1 - q ∈ D'},
            (∏ idx : Fin 1, r idx ^ (m.1 idx - q.1 idx)) *
              sSup ((fun w ↦ p (Res w (f q.1))) '' torus r)) ∧
      (∀ k i j (p : Seminorm ℂ ℂ), Continuous p →
        Summable fun m : {m : Fin 1 → ℤ // m ∈ Set.univ ∧ k - m ∈ Dker i} ↦
          ‖a i j (k - m.1)‖ * ∑' q : {q : Fin 1 → ℤ // q ∈ Set.univ ∧ m.1 - q ∈ D'},
            (∏ idx : Fin 1, r idx ^ (m.1 idx - q.1 idx)) *
              sSup ((fun w ↦ p (applyLinearPMap B (Res w (f q.1)))) '' torus r)) ∧
      (∀ k i j i' j' (p : Seminorm ℂ ℂ), Continuous p →
        Summable fun m : {m : Fin 1 → ℤ // m ∈ Set.univ ∧ k - m ∈ Dker i} ↦
          ‖a i j (k - m.1)‖ * ∑' q : {q : Fin 1 → ℤ // q ∈ Set.univ ∧ m.1 - q ∈ D'},
            (∏ idx : Fin 1, r idx ^ (m.1 idx - q.1 idx)) *
              sSup ((fun w ↦ p (applyLinearPMap (A i' j') (Res w (f q.1)))) '' torus r)) ∧
      (∀ k ∈ D', ∀ x : ℂ, R k x ∈ B.domain ∧ applyLinearPMap B (R k x) = BR k x) ∧
      (∀ i j, ∀ k ∈ D', ∀ x : ℂ, R k x ∈ (A i j).domain ∧
        applyLinearPMap (A i j) (R k x) = AR i j k x) ∧
      HasZTransformOn Set.univ Ω f ∧
      (∀ i j, HasScalarZTransformOn (Dker i) Ω (a i j)) ∧
      HasZTransformOn D' Ω R ∧
      HasZTransformOn D' Ω BR ∧
      (∀ i j, HasZTransformOn D' Ω (AR i j)) ∧
      (∀ z ∈ Ω, zTransform D' R z = Res z) ∧
      IsVolterraSol l Dker B A a kshift (fun k ↦ C (f k)) u ∧
      ¬ IsVolterraSol l Dker B A a kshift f u := by
  intro l B C A Res D' Dker r Ω a kshift f hr hR_cont R BR AR u
  obtain ⟨hΩ_open, htorus_sub, hΩ_ne, hΩ_nz⟩ := ce_annulus_props
  obtain ⟨hB_closed, hA_closed, hDker_ne, ha_zt, hker_bot⟩ := ce_id_zero_setup
  have hCRes : ∀ z ∈ Ω, IsCResolvent (volterraPencilOp l Dker B A a kshift z) C (Res z) :=
    fun z hz ↦ (isCResolvent_def _ _ _).2 ⟨hker_bot z hz,
      fun x ↦ ⟨mem_volterraPencilOp_domain_iff.2 ⟨trivial, fun _ _ ↦ trivial⟩,
        by simp [volterraPencilOp_apply, B, A, Res, C, LinearMap.toPMap_apply]⟩⟩
  have hfib_fin : ∀ k : Fin 1 → ℤ, Finite {m : Fin 1 → ℤ // m ∈ Set.univ ∧ k - m ∈ D'} :=
    fun k ↦ ((Set.finite_singleton k).subset
      (t := {m : Fin 1 → ℤ | m ∈ Set.univ ∧ k - m ∈ D'}) fun m hm ↦
      Set.mem_singleton_iff.2 (sub_eq_zero.1 hm.2).symm).to_subtype
  have hR_zero : ∀ k, R k = 0 := fun k ↦ ContinuousLinearMap.ext fun x ↦ by
    simpa [R] using resolventKernel_const_clm_fin1 r hr 0 hR_cont k x
  have hu_zero : ∀ k, u k = 0 := fun k ↦ by
    rw [show u k = opDiscreteConv D' Set.univ R f k from rfl, opDiscreteConv_apply]
    exact (tsum_congr fun m ↦ by rw [hR_zero (k - m.1), zero_apply]).trans tsum_zero
  have hLaurent : ∀ z ∈ Ω, zTransform D' R z = Res z := fun z _ ↦ by
    rw [zTransform_apply]
    exact (tsum_congr fun k ↦ by rw [hR_zero k.1, smul_zero]).trans tsum_zero
  have hsol_Cf : IsVolterraSol l Dker B A a kshift (fun k ↦ C (f k)) u :=
    (isVolterraSol_def _ _ _ _ _ _ _ _).2 ⟨fun _ ↦ ⟨trivial, fun _ _ ↦ trivial⟩,
      fun _ _ _ ↦ (hasDiscreteConvAt_def _ _ _ _ _).2 fun _ _ ↦ by simp [a],
      fun _ _ _ ↦ (hasDiscreteConvAt_def _ _ _ _ _).2 fun _ _ ↦ by simp [a],
      fun k ↦ ⟨fun _ _ ↦ trivial,
        by simp [hu_zero, B, A, C, applyLinearPMap_toPMap_top, LinearMap.toPMap_apply]⟩⟩
  have hnot_sol : ¬ IsVolterraSol l Dker B A a kshift f u := fun hsol ↦ by
    obtain ⟨_, h0⟩ := ((isVolterraSol_def _ _ _ _ _ _ _ _).1 hsol).2.2.2 0
    simp [hu_zero, B, A, f, applyLinearPMap_toPMap_top, LinearMap.toPMap_apply] at h0
  refine ⟨hB_closed, hA_closed, hDker_ne, hΩ_open, htorus_sub, ⟨0, rfl⟩, hCRes,
    fun x ↦ isWeaklyHolomorphicOnMV_const hΩ_open (Res 0 x),
    fun k _ _ ↦ by have := hfib_fin k; exact Summable.of_finite,
    fun k _ _ ↦ by have := hfib_fin k; exact Summable.of_finite,
    fun _ _ k _ _ ↦ by have := hfib_fin k; exact Summable.of_finite,
    fun _ _ _ _ _ ↦ by simp [a],
    fun _ _ _ _ _ ↦ by simp [a],
    fun _ _ _ _ _ _ _ ↦ by simp [a],
    fun k _ x ↦ ⟨trivial, by simp [B, BR, hR_zero k, applyLinearPMap_toPMap_top]⟩,
    fun _ _ _ _ x ↦ ⟨trivial, by simp [A, AR, applyLinearPMap_toPMap_top]⟩,
    hasZTransformOn_delta_fin1 hΩ_ne hΩ_nz, ha_zt,
    hasZTransformOn_singleton_clm rfl hΩ_ne hΩ_nz R,
    hasZTransformOn_singleton_clm rfl hΩ_ne hΩ_nz BR,
    fun i j ↦ hasZTransformOn_singleton_clm rfl hΩ_ne hΩ_nz (AR i j),
    hLaurent, hsol_Cf, hnot_sol⟩

/-- Counterexample refuting the existence claim in the literal Volterra uniqueness theorem: on
`X = ℂ`, `n = 1`, `s = 1`, `B = id`, `A = 0`, `a = 0`, `Ω = {z | 1/2 < ‖z 0‖ < 2}`, and constant
forcing `f ≡ 1`, the pencil is injective everywhere on `Ω`, yet no strong solution belongs to
`uniqVolterraOn l B A Ω` because the unique pointwise solution `u ≡ 1` fails to admit a
bilateral `Z`-transform on `Ω`. -/
theorem iniqvolt_existence_counterexample :
    let Ω : Set (Fin 1 → ℂ) := {z | 1 / 2 < ‖z 0‖ ∧ ‖z 0‖ < 2}
    let f : (Fin 1 → ℤ) → ℂ := fun _ ↦ 1
    let B : ℂ →ₗ.[ℂ] ℂ := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).toPMap ⊤
    let l : Fin 1 → ℕ := fun _ ↦ 0
    let A : (i : Fin 1) → Fin (l i + 1) → (ℂ →ₗ.[ℂ] ℂ) :=
      fun _ _ ↦ (0 : ℂ →ₗ[ℂ] ℂ).toPMap ⊤
    let Dker : Fin 1 → Set (Fin 1 → ℤ) := fun _ ↦ natOrthant 1
    let a : (i : Fin 1) → Fin (l i + 1) → (Fin 1 → ℤ) → ℂ := fun _ _ _ ↦ 0
    let kshift : (i : Fin 1) → Fin (l i + 1) → Fin 1 → ℤ := fun _ _ _ ↦ 0
    IsClosed (B.graph : Set (ℂ × ℂ)) ∧
      (∀ i j, IsClosed ((A i j).graph : Set (ℂ × ℂ))) ∧
      (∀ i, (Dker i).Nonempty) ∧
      IsOpen Ω ∧
      Ω.Nonempty ∧
      (∀ i j, HasScalarZTransformOn (Dker i) Ω (a i j)) ∧
      (∀ z ∈ Ω, (volterraPencilOp l Dker B A a kshift z).ker = ⊥) ∧
      ¬ ∃ u ∈ uniqVolterraOn l B A Ω, IsVolterraSol l Dker B A a kshift f u := by
  intro Ω f B l A Dker a kshift
  obtain ⟨hΩ_open, _, hΩ_ne, _⟩ := ce_annulus_props
  obtain ⟨hB_closed, hA_closed, hDker_ne, ha_zt, hinj⟩ := ce_id_zero_setup
  refine ⟨hB_closed, hA_closed, hDker_ne, hΩ_open, hΩ_ne, ha_zt, hinj, ?_⟩
  rintro ⟨u, hu_mem, hu_sol⟩
  have hu_eq : ∀ k : Fin 1 → ℤ, u k = 1 := fun k ↦ by
    obtain ⟨_, hk⟩ := ((isVolterraSol_def _ _ _ _ _ _ _ _).1 hu_sol).2.2.2 k
    simpa [B, A, f, applyLinearPMap_toPMap_top, LinearMap.toPMap_apply] using hk
  have hu_zt : HasZTransformOn Set.univ Ω u := ((mem_uniqVolterraOn_iff).1 hu_mem).1
  have hz1 : (fun _ : Fin 1 ↦ (1 : ℂ)) ∈ Ω := by simp [Ω]; norm_num
  have hsum := ((hasZTransformAt_def Set.univ u (fun _ ↦ (1 : ℂ))).1
    (((hasZTransformOn_def Set.univ Ω u).1 hu_zt).2.2 (fun _ ↦ (1 : ℂ)) hz1)).2
    (normSeminorm ℂ ℂ) continuous_norm
  have hconst : (fun k : (Set.univ : Set (Fin 1 → ℤ)) ↦
      (normSeminorm ℂ ℂ) (u k.1) * mvNormZPow (fun _ ↦ (1 : ℂ)) (-k.1)) = fun _ ↦ (1 : ℝ) :=
    funext fun k ↦ by simp [hu_eq k.1, mvNormZPow_def]
  rw [hconst] at hsum
  have : Infinite (Set.univ : Set (Fin 1 → ℤ)) :=
    Infinite.of_injective (fun m : ℤ ↦ ⟨fun _ ↦ m, trivial⟩)
      fun _ _ h ↦ congr_fun (congrArg Subtype.val h) 0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_cofinite_zero)

end Counterexamples

section RepairedVolterraTheorems

/-- The fixed-region uniqueness space `uniqVolterraOn l B A Ω` packaged as a complex vector
subspace of `(Fin n → ℤ) → X`, whenever `Ω` is nonempty and avoids the coordinate hyperplanes. -/
def uniqVolterraOn_submodule {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n s : ℕ} (l : Fin s → ℕ) (B : X →ₗ.[ℂ] X)
    (A : (i : Fin s) → Fin (l i + 1) → (X →ₗ.[ℂ] X)) {Ω : Set (Fin n → ℂ)}
    (hΩ : Ω.Nonempty) (hΩ_nz : ∀ z ∈ Ω, ∀ i : Fin n, z i ≠ 0) :
    Submodule ℂ ((Fin n → ℤ) → X) where
  carrier := uniqVolterraOn l B A Ω
  zero_mem' := by
    rw [mem_uniqVolterraOn_iff]
    have h0 := hasZTransformOn_zero_univ (X := X) hΩ hΩ_nz
    have hB0 : (fun k : Fin n → ℤ ↦ applyLinearPMap B ((0 : (Fin n → ℤ) → X) k)) = 0 :=
      funext fun _ ↦ by
        rw [Pi.zero_apply, applyLinearPMap_of_mem B.domain.zero_mem]; exact B.map_zero
    have hA0 : ∀ i j,
        (fun k : Fin n → ℤ ↦ applyLinearPMap (A i j) ((0 : (Fin n → ℤ) → X) k)) = 0 :=
      fun i j ↦ funext fun _ ↦ by
        rw [Pi.zero_apply, applyLinearPMap_of_mem (A i j).domain.zero_mem]; exact (A i j).map_zero
    refine ⟨h0, fun _ ↦ B.domain.zero_mem, ?_, fun i j ↦ ⟨fun _ ↦ (A i j).domain.zero_mem, ?_⟩⟩
    · rw [hB0]; exact h0
    · rw [hA0 i j]; exact h0
  add_mem' := fun {u v} hu hv ↦ by
    rw [mem_uniqVolterraOn_iff] at hu hv ⊢
    obtain ⟨hu_zt, hu_Bdom, hBu_zt, hu_A⟩ := hu
    obtain ⟨hv_zt, hv_Bdom, hBv_zt, hv_A⟩ := hv
    have huv_zt : HasZTransformOn Set.univ Ω (u + v) := by
      simpa only [one_smul] using hasZTransformOn_linear 1 1 hu_zt hv_zt
    have hB_eq : (fun k ↦ applyLinearPMap B ((u + v) k)) =
        (1 : ℂ) • (fun k ↦ applyLinearPMap B (u k)) +
          (1 : ℂ) • (fun k ↦ applyLinearPMap B (v k)) := funext fun k ↦ by
      have hmem : u k + v k ∈ B.domain := B.domain.add_mem (hu_Bdom k) (hv_Bdom k)
      simp only [Pi.add_apply, one_smul]
      rw [applyLinearPMap_of_mem hmem, applyLinearPMap_of_mem (hu_Bdom k),
        applyLinearPMap_of_mem (hv_Bdom k)]
      exact B.map_add ⟨u k, hu_Bdom k⟩ ⟨v k, hv_Bdom k⟩
    refine ⟨huv_zt, fun k ↦ B.domain.add_mem (hu_Bdom k) (hv_Bdom k),
      hB_eq ▸ hasZTransformOn_linear 1 1 hBu_zt hBv_zt, fun i j ↦ ?_⟩
    have hA_eq : (fun k ↦ applyLinearPMap (A i j) ((u + v) k)) =
        (1 : ℂ) • (fun k ↦ applyLinearPMap (A i j) (u k)) +
          (1 : ℂ) • (fun k ↦ applyLinearPMap (A i j) (v k)) := funext fun k ↦ by
      have hmem : u k + v k ∈ (A i j).domain :=
        (A i j).domain.add_mem ((hu_A i j).1 k) ((hv_A i j).1 k)
      simp only [Pi.add_apply, one_smul]
      rw [applyLinearPMap_of_mem hmem, applyLinearPMap_of_mem ((hu_A i j).1 k),
        applyLinearPMap_of_mem ((hv_A i j).1 k)]
      exact (A i j).map_add ⟨u k, (hu_A i j).1 k⟩ ⟨v k, (hv_A i j).1 k⟩
    exact ⟨fun k ↦ (A i j).domain.add_mem ((hu_A i j).1 k) ((hv_A i j).1 k),
      hA_eq ▸ hasZTransformOn_linear 1 1 (hu_A i j).2 (hv_A i j).2⟩
  smul_mem' := fun c {u} hu ↦ by
    rw [mem_uniqVolterraOn_iff] at hu ⊢
    obtain ⟨hu_zt, hu_Bdom, hBu_zt, hu_A⟩ := hu
    have hcu_zt : HasZTransformOn Set.univ Ω (c • u) := by
      simpa only [zero_smul, add_zero] using hasZTransformOn_linear c 0 hu_zt hu_zt
    have hB_eq : (fun k ↦ applyLinearPMap B ((c • u) k)) =
        c • (fun k ↦ applyLinearPMap B (u k)) + (0 : ℂ) • (fun k ↦ applyLinearPMap B (u k)) :=
      funext fun k ↦ by
        have hmem : c • u k ∈ B.domain := B.domain.smul_mem c (hu_Bdom k)
        simp only [Pi.add_apply, Pi.smul_apply, zero_smul, Pi.zero_apply, add_zero]
        rw [applyLinearPMap_of_mem hmem, applyLinearPMap_of_mem (hu_Bdom k)]
        exact B.map_smul c ⟨u k, hu_Bdom k⟩
    refine ⟨hcu_zt, fun k ↦ B.domain.smul_mem c (hu_Bdom k),
      hB_eq ▸ hasZTransformOn_linear c 0 hBu_zt hBu_zt, fun i j ↦ ?_⟩
    have hA_eq : (fun k ↦ applyLinearPMap (A i j) ((c • u) k)) =
        c • (fun k ↦ applyLinearPMap (A i j) (u k)) +
          (0 : ℂ) • (fun k ↦ applyLinearPMap (A i j) (u k)) := funext fun k ↦ by
      have hmem : c • u k ∈ (A i j).domain := (A i j).domain.smul_mem c ((hu_A i j).1 k)
      simp only [Pi.add_apply, Pi.smul_apply, zero_smul, Pi.zero_apply, add_zero]
      rw [applyLinearPMap_of_mem hmem, applyLinearPMap_of_mem ((hu_A i j).1 k)]
      exact (A i j).map_smul c ⟨u k, (hu_A i j).1 k⟩
    exact ⟨fun k ↦ (A i j).domain.smul_mem c ((hu_A i j).1 k),
      hA_eq ▸ hasZTransformOn_linear c 0 (hu_A i j).2 (hu_A i j).2⟩

@[simp]
theorem coe_uniqVolterraOn_submodule {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n s : ℕ} (l : Fin s → ℕ) (B : X →ₗ.[ℂ] X)
    (A : (i : Fin s) → Fin (l i + 1) → (X →ₗ.[ℂ] X)) {Ω : Set (Fin n → ℂ)}
    (hΩ : Ω.Nonempty) (hΩ_nz : ∀ z ∈ Ω, ∀ i : Fin n, z i ≠ 0) :
    (uniqVolterraOn_submodule l B A hΩ hΩ_nz : Set ((Fin n → ℤ) → X)) =
      uniqVolterraOn l B A Ω := by
  rfl

@[simp]
theorem mem_uniqVolterraOn_submodule {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n s : ℕ} (l : Fin s → ℕ) (B : X →ₗ.[ℂ] X)
    (A : (i : Fin s) → Fin (l i + 1) → (X →ₗ.[ℂ] X)) {Ω : Set (Fin n → ℂ)}
    (hΩ : Ω.Nonempty) (hΩ_nz : ∀ z ∈ Ω, ∀ i : Fin n, z i ≠ 0) {u : (Fin n → ℤ) → X} :
    u ∈ uniqVolterraOn_submodule l B A hΩ hΩ_nz ↔ u ∈ uniqVolterraOn l B A Ω := by
  rfl

/-- Repaired uniqueness theorem for abstract multi-term Volterra difference equations on `ℤⁿ`:
under closedness of `B` and `A i j`, scalar `Z`-transform existence of the kernels `a i j` on a
nonempty open set `Ω`, and injectivity of the Volterra operator pencil on `Ω`, any two strong
solutions belonging to `uniqVolterraOn l B A Ω` coincide. -/
theorem iniqvolt_repaired {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {n s : ℕ} {l : Fin s → ℕ}
    {Dker : Fin s → Set (Fin n → ℤ)} {B : X →ₗ.[ℂ] X}
    {A : (i : Fin s) → Fin (l i + 1) → (X →ₗ.[ℂ] X)}
    {a : (i : Fin s) → Fin (l i + 1) → (Fin n → ℤ) → ℂ}
    {kshift : (i : Fin s) → Fin (l i + 1) → Fin n → ℤ} {f : (Fin n → ℤ) → X}
    {Ω : Set (Fin n → ℂ)} (hB_closed : IsClosed (B.graph : Set (X × X)))
    (hA_closed : ∀ i j, IsClosed ((A i j).graph : Set (X × X)))
    (hDker_ne : ∀ i, (Dker i).Nonempty) (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (ha_zt : ∀ i j, HasScalarZTransformOn (Dker i) Ω (a i j))
    (hinj : ∀ z ∈ Ω, (volterraPencilOp l Dker B A a kshift z).ker = ⊥)
    {u₁ u₂ : (Fin n → ℤ) → X} (hu₁_mem : u₁ ∈ uniqVolterraOn l B A Ω)
    (hu₂_mem : u₂ ∈ uniqVolterraOn l B A Ω)
    (hu₁_sol : IsVolterraSol l Dker B A a kshift f u₁)
    (hu₂_sol : IsVolterraSol l Dker B A a kshift f u₂) :
    u₁ = u₂ := by
  have hΩ_nz : ∀ z ∈ Ω, ∀ i : Fin n, z i ≠ 0 := fun z hz ↦
    forall_ne_zero_of_hasZTransformAt_univ
      (((hasZTransformOn_def Set.univ Ω u₁).1 ((mem_uniqVolterraOn_iff).1 hu₁_mem).1).2.2 z hz)
  let S := uniqVolterraOn_submodule l B A hΩ_ne hΩ_nz
  let u : (Fin n → ℤ) → X := u₁ - u₂
  have hu_mem : u ∈ uniqVolterraOn l B A Ω := S.sub_mem hu₁_mem hu₂_mem
  have hsol_comm : ∀ v ∈ uniqVolterraOn l B A Ω, IsVolterraSol l Dker B A a kshift f v →
      ∀ k : Fin n → ℤ, applyLinearPMap B (v k) +
        ∑ i : Fin s, ∑ j : Fin (l i + 1),
          discreteConv (Dker i) Set.univ (a i j)
            (fun m ↦ applyLinearPMap (A i j) (v m)) (k + kshift i j) = f k := by
    intro v hv_mem hv_sol k
    obtain ⟨hv_zt, _, _, hv_A⟩ := (mem_uniqVolterraOn_iff).1 hv_mem
    obtain ⟨_, _, _, hveq⟩ := (isVolterraSol_def _ _ _ _ _ _ _ _).1 hv_sol
    obtain ⟨hconv, hk⟩ := hveq k
    rw [← hk]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hv_c := (hasDiscreteConv_def _ _ _ _).1
      (hasDiscreteConv_of_hasZTransform_of_univ_right (ha_zt i j) hv_zt) (k + kshift i j)
      (by rw [add_univ_eq_univ (hDker_ne i)]; trivial)
    have hAv_c := (hasDiscreteConv_def _ _ _ _).1
      (hasDiscreteConv_of_hasZTransform_of_univ_right (ha_zt i j) (hv_A i j).2) (k + kshift i j)
      (by rw [add_univ_eq_univ (hDker_ne i)]; trivial)
    have hcomm := applyLinearPMap_discreteConv_of_isClosed (hA_closed i j) (hv_A i j).1 hv_c hAv_c
    rw [← applyLinearPMap_of_mem (hconv i j), hcomm.2]
  have hu_eq_zero : ∀ k : Fin n → ℤ,
      applyLinearPMap B (u k) +
        ∑ i : Fin s, ∑ j : Fin (l i + 1),
          discreteConv (Dker i) Set.univ (a i j)
            (fun m ↦ applyLinearPMap (A i j) (u m)) (k + kshift i j) = 0 := fun k ↦ by
    obtain ⟨_, hu₁_Bdom, _, hu₁_A⟩ := (mem_uniqVolterraOn_iff).1 hu₁_mem
    obtain ⟨_, hu₂_Bdom, _, hu₂_A⟩ := (mem_uniqVolterraOn_iff).1 hu₂_mem
    have hBsub : applyLinearPMap B (u k) =
        applyLinearPMap B (u₁ k) - applyLinearPMap B (u₂ k) := by
      have hdom : u₁ k - u₂ k ∈ B.domain := B.domain.sub_mem (hu₁_Bdom k) (hu₂_Bdom k)
      change applyLinearPMap B (u₁ k - u₂ k) = _
      rw [applyLinearPMap_of_mem hdom, applyLinearPMap_of_mem (hu₁_Bdom k),
        applyLinearPMap_of_mem (hu₂_Bdom k)]
      exact B.map_sub ⟨u₁ k, hu₁_Bdom k⟩ ⟨u₂ k, hu₂_Bdom k⟩
    have hconv_sub : ∀ i j,
        discreteConv (Dker i) Set.univ (a i j)
            (fun m ↦ applyLinearPMap (A i j) (u m)) (k + kshift i j) =
          discreteConv (Dker i) Set.univ (a i j)
              (fun m ↦ applyLinearPMap (A i j) (u₁ m)) (k + kshift i j) -
            discreteConv (Dker i) Set.univ (a i j)
              (fun m ↦ applyLinearPMap (A i j) (u₂ m)) (k + kshift i j) := fun i j ↦ by
      have h1 := (hasDiscreteConv_def _ _ _ _).1
        (hasDiscreteConv_of_hasZTransform_of_univ_right (ha_zt i j) (hu₁_A i j).2) (k + kshift i j)
        (by rw [add_univ_eq_univ (hDker_ne i)]; trivial)
      have h2 := (hasDiscreteConv_def _ _ _ _).1
        (hasDiscreteConv_of_hasZTransform_of_univ_right (ha_zt i j) (hu₂_A i j).2) (k + kshift i j)
        (by rw [add_univ_eq_univ (hDker_ne i)]; trivial)
      have hs1 : Summable fun m : {m : Fin n → ℤ // m ∈ Set.univ ∧ k + kshift i j - m ∈ Dker i} ↦
          a i j (k + kshift i j - m.1) • applyLinearPMap (A i j) (u₁ m.1) :=
        LocallyConvex.summable_of_countable_of_continuous_seminorm fun p hp ↦ by
          simpa only [map_smul_eq_mul] using (hasDiscreteConvAt_def _ _ _ _ _).1 h1 p hp
      have hs2 : Summable fun m : {m : Fin n → ℤ // m ∈ Set.univ ∧ k + kshift i j - m ∈ Dker i} ↦
          a i j (k + kshift i j - m.1) • applyLinearPMap (A i j) (u₂ m.1) :=
        LocallyConvex.summable_of_countable_of_continuous_seminorm fun p hp ↦ by
          simpa only [map_smul_eq_mul] using (hasDiscreteConvAt_def _ _ _ _ _).1 h2 p hp
      rw [discreteConv_apply, discreteConv_apply, discreteConv_apply, ← hs1.tsum_sub hs2]
      refine tsum_congr fun m ↦ ?_
      have hdom : u₁ m.1 - u₂ m.1 ∈ (A i j).domain :=
        (A i j).domain.sub_mem ((hu₁_A i j).1 m.1) ((hu₂_A i j).1 m.1)
      have hAsub : applyLinearPMap (A i j) (u m.1) =
          applyLinearPMap (A i j) (u₁ m.1) - applyLinearPMap (A i j) (u₂ m.1) := by
        change applyLinearPMap (A i j) (u₁ m.1 - u₂ m.1) = _
        rw [applyLinearPMap_of_mem hdom, applyLinearPMap_of_mem ((hu₁_A i j).1 m.1),
          applyLinearPMap_of_mem ((hu₂_A i j).1 m.1)]
        exact (A i j).map_sub ⟨u₁ m.1, (hu₁_A i j).1 m.1⟩ ⟨u₂ m.1, (hu₂_A i j).1 m.1⟩
      rw [hAsub, smul_sub]
    have h1 := hsol_comm u₁ hu₁_mem hu₁_sol k
    have h2 := hsol_comm u₂ hu₂_mem hu₂_sol k
    rw [hBsub]
    simp_rw [hconv_sub, Finset.sum_sub_distrib]
    calc applyLinearPMap B (u₁ k) - applyLinearPMap B (u₂ k) +
          ((∑ i : Fin s, ∑ j : Fin (l i + 1),
              discreteConv (Dker i) Set.univ (a i j)
                (fun m ↦ applyLinearPMap (A i j) (u₁ m)) (k + kshift i j)) -
            ∑ i : Fin s, ∑ j : Fin (l i + 1),
              discreteConv (Dker i) Set.univ (a i j)
                (fun m ↦ applyLinearPMap (A i j) (u₂ m)) (k + kshift i j))
        = (applyLinearPMap B (u₁ k) + ∑ i : Fin s, ∑ j : Fin (l i + 1),
              discreteConv (Dker i) Set.univ (a i j)
                (fun m ↦ applyLinearPMap (A i j) (u₁ m)) (k + kshift i j)) -
          (applyLinearPMap B (u₂ k) + ∑ i : Fin s, ∑ j : Fin (l i + 1),
              discreteConv (Dker i) Set.univ (a i j)
                (fun m ↦ applyLinearPMap (A i j) (u₂ m)) (k + kshift i j)) := by abel
      _ = f k - f k := by rw [h1, h2]
      _ = 0 := sub_self (f k)
  have hLHS :=
    (volterra_lhs_zTransform (kshift := kshift) hB_closed hA_closed hDker_ne ha_zt hu_mem).2
  have hzt_zero : ∀ z ∈ Ω, zTransform Set.univ u z = 0 := fun z hz ↦ by
    obtain ⟨hdom, hzeq⟩ := hLHS z hz
    have h0 : zTransform Set.univ (fun k ↦
        applyLinearPMap B (u k) + ∑ i : Fin s, ∑ j : Fin (l i + 1),
          discreteConv (Dker i) Set.univ (a i j)
            (fun m ↦ applyLinearPMap (A i j) (u m)) (k + kshift i j)) z = 0 := by
      rw [show (fun k ↦ applyLinearPMap B (u k) + ∑ i : Fin s, ∑ j : Fin (l i + 1),
          discreteConv (Dker i) Set.univ (a i j)
            (fun m ↦ applyLinearPMap (A i j) (u m)) (k + kshift i j)) = 0 from
          funext hu_eq_zero]
      exact zTransform_zero_univ z
    have hker : zTransform Set.univ u z ∈ (volterraPencilOp l Dker B A a kshift z).ker :=
      LinearPMap.mem_ker_iff.2 ⟨⟨zTransform Set.univ u z, hdom⟩, rfl, hzeq.symm.trans h0⟩
    rw [hinj z hz] at hker
    exact (Submodule.mem_bot ℂ).1 hker
  have hu0 := zTransform_eq_zero_of_isOpen hΩ_open hΩ_ne ((mem_uniqVolterraOn_iff).1 hu_mem).1
    hzt_zero
  ext k
  exact sub_eq_zero.1 (hu0 k trivial)

/-- Repaired existence theorem for abstract multi-term Volterra difference equations on `ℤⁿ` in a
barrelled `SCLCS`: given closed operators `B` and `A i j`, a weakly holomorphic `C`-resolvent
`Res` on an open neighborhood `V ⊆ Ω` of `torus r`, its Cauchy resolvent kernel `R`, bounded
operator compositions `BR = B ∘ R` and `AR i j = A i j ∘ R` whose `Z`-transforms exist on `Ω`,
and the sharp Laurent representation `zTransform D' R z = Res z` on a nonempty open subset
`U ⊆ Ω`, the operator convolution `u = R *_{(D', ℤⁿ)} f` belongs to `uniqVolterraOn l B A Ω` and
is a strong solution of the Volterra problem with right-hand side `C ∘ f`.

Note that the paper's explicit torus-supremum and iterated-convolution bounds are automatically
superseded in a barrelled `SCLCS` by `hasOpDiscreteConv_of_hasZTransform` and
`hasDiscreteConv_of_hasZTransform_of_univ_right`, yielding a strictly stronger theorem. -/
theorem movesvolt_repaired {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] [BarrelledSpace ℂ X] {n s : ℕ}
    {l : Fin s → ℕ} {Dker : Fin s → Set (Fin n → ℤ)} {B : X →ₗ.[ℂ] X}
    {A : (i : Fin s) → Fin (l i + 1) → (X →ₗ.[ℂ] X)}
    {a : (i : Fin s) → Fin (l i + 1) → (Fin n → ℤ) → ℂ}
    {kshift : (i : Fin s) → Fin (l i + 1) → Fin n → ℤ} {C : X →L[ℂ] X}
    {f : (Fin n → ℤ) → X} {r : Fin n → ℝ} {V Ω : Set (Fin n → ℂ)} {D' : Set (Fin n → ℤ)}
    {Res : (Fin n → ℂ) → (X →L[ℂ] X)}
    (hB_closed : IsClosed (B.graph : Set (X × X)))
    (hA_closed : ∀ i j, IsClosed ((A i j).graph : Set (X × X)))
    (hDker_ne : ∀ i, (Dker i).Nonempty)
    (hr : ∀ i : Fin n, 0 < r i)
    (hV_sub : V ⊆ Ω)
    (hV_torus : torus r ⊆ V)
    (hD'_ne : D'.Nonempty)
    (hRes_C : ∀ z ∈ Ω, IsCResolvent (volterraPencilOp l Dker B A a kshift z) C (Res z))
    (hRes_holo : ∀ x : X, IsWeaklyHolomorphicOnMV (fun z ↦ Res z x) V)
    {BR : (Fin n → ℤ) → (X →L[ℂ] X)}
    {AR : (i : Fin s) → Fin (l i + 1) → (Fin n → ℤ) → (X →L[ℂ] X)}
    (hBR : ∀ k ∈ D', ∀ x : X,
      resolventKernel r Res hr
        (fun y ↦ (continuousOn_of_isWeaklyHolomorphicOnMV (hRes_holo y)).mono hV_torus) k x ∈
          B.domain ∧
      applyLinearPMap B (resolventKernel r Res hr
        (fun y ↦ (continuousOn_of_isWeaklyHolomorphicOnMV (hRes_holo y)).mono hV_torus) k x) =
        BR k x)
    (hAR : ∀ i j, ∀ k ∈ D', ∀ x : X,
      resolventKernel r Res hr
        (fun y ↦ (continuousOn_of_isWeaklyHolomorphicOnMV (hRes_holo y)).mono hV_torus) k x ∈
          (A i j).domain ∧
      applyLinearPMap (A i j) (resolventKernel r Res hr
        (fun y ↦ (continuousOn_of_isWeaklyHolomorphicOnMV (hRes_holo y)).mono hV_torus) k x) =
        AR i j k x)
    (hf_zt : HasZTransformOn Set.univ Ω f)
    (ha_zt : ∀ i j, HasScalarZTransformOn (Dker i) Ω (a i j))
    (hR_zt : HasZTransformOn D' Ω (resolventKernel r Res hr
      (fun y ↦ (continuousOn_of_isWeaklyHolomorphicOnMV (hRes_holo y)).mono hV_torus)))
    (hBR_zt : HasZTransformOn D' Ω BR)
    (hAR_zt : ∀ i j, HasZTransformOn D' Ω (AR i j))
    (hLaurent : ∃ U ⊆ Ω, IsOpen U ∧ U.Nonempty ∧
      ∀ z ∈ U, zTransform D' (resolventKernel r Res hr
        (fun y ↦ (continuousOn_of_isWeaklyHolomorphicOnMV (hRes_holo y)).mono hV_torus)) z =
        Res z) :
    let R := resolventKernel r Res hr
      (fun y ↦ (continuousOn_of_isWeaklyHolomorphicOnMV (hRes_holo y)).mono hV_torus)
    opDiscreteConv D' Set.univ R f ∈ uniqVolterraOn l B A Ω ∧
      IsVolterraSol l Dker B A a kshift (fun k ↦ C (f k)) (opDiscreteConv D' Set.univ R f) := by
  intro R
  let u : (Fin n → ℤ) → X := opDiscreteConv D' Set.univ R f
  have hz₀_torus : (fun i : Fin n ↦ (r i : ℂ)) ∈ torus r := mem_torus.2 fun i ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr i)]
  have hΩ_pt : ∃ z ∈ Ω, ∀ i : Fin n, z i ≠ 0 :=
    ⟨fun i ↦ (r i : ℂ), hV_sub (hV_torus hz₀_torus),
      fun i ↦ Complex.ofReal_ne_zero.2 (hr i).ne'⟩
  have hD'_univ : D' + Set.univ = Set.univ := add_univ_eq_univ hD'_ne
  have hk_mem : ∀ k : Fin n → ℤ, k ∈ D' + Set.univ := fun k ↦ by rw [hD'_univ]; trivial
  have hR_sum : ∀ k : Fin n → ℤ,
      Summable fun m : {m : Fin n → ℤ // m ∈ Set.univ ∧ k - m ∈ D'} ↦ R (k - m.1) (f m.1) :=
    fun k ↦ LocallyConvex.summable_of_countable_of_continuous_seminorm
      (hasOpDiscreteConv_of_hasZTransform hR_zt hf_zt hΩ_pt k (hk_mem k))
  have hBR_sum : ∀ k : Fin n → ℤ,
      Summable fun m : {m : Fin n → ℤ // m ∈ Set.univ ∧ k - m ∈ D'} ↦ BR (k - m.1) (f m.1) :=
    fun k ↦ LocallyConvex.summable_of_countable_of_continuous_seminorm
      (hasOpDiscreteConv_of_hasZTransform hBR_zt hf_zt hΩ_pt k (hk_mem k))
  have hAR_sum : ∀ i j (k : Fin n → ℤ),
      Summable fun m : {m : Fin n → ℤ // m ∈ Set.univ ∧ k - m ∈ D'} ↦
        AR i j (k - m.1) (f m.1) := fun i j k ↦
    LocallyConvex.summable_of_countable_of_continuous_seminorm
      (hasOpDiscreteConv_of_hasZTransform (hAR_zt i j) hf_zt hΩ_pt k (hk_mem k))
  have hu_B : ∀ k : Fin n → ℤ,
      u k ∈ B.domain ∧ applyLinearPMap B (u k) = opDiscreteConv D' Set.univ BR f k := fun k ↦ by
    have hdom : ∀ m : {m : Fin n → ℤ // m ∈ Set.univ ∧ k - m ∈ D'},
        R (k - m.1) (f m.1) ∈ B.domain := fun m ↦ (hBR (k - m.1) m.2.2 (f m.1)).1
    have hsum_B : Summable fun m : {m : Fin n → ℤ // m ∈ Set.univ ∧ k - m ∈ D'} ↦
        applyLinearPMap B (R (k - m.1) (f m.1)) :=
      (hBR_sum k).congr fun m ↦ (hBR (k - m.1) m.2.2 (f m.1)).2.symm
    have hts := applyLinearPMap_tsum_of_isClosed hB_closed (hR_sum k) hdom hsum_B
    rw [show u k = opDiscreteConv D' Set.univ R f k from rfl, opDiscreteConv_apply,
      opDiscreteConv_apply]
    exact ⟨hts.1, hts.2.trans (tsum_congr fun m ↦ (hBR (k - m.1) m.2.2 (f m.1)).2)⟩
  have hu_A : ∀ i j (k : Fin n → ℤ),
      u k ∈ (A i j).domain ∧
        applyLinearPMap (A i j) (u k) = opDiscreteConv D' Set.univ (AR i j) f k := fun i j k ↦ by
    have hdom : ∀ m : {m : Fin n → ℤ // m ∈ Set.univ ∧ k - m ∈ D'},
        R (k - m.1) (f m.1) ∈ (A i j).domain := fun m ↦ (hAR i j (k - m.1) m.2.2 (f m.1)).1
    have hsum_A : Summable fun m : {m : Fin n → ℤ // m ∈ Set.univ ∧ k - m ∈ D'} ↦
        applyLinearPMap (A i j) (R (k - m.1) (f m.1)) :=
      (hAR_sum i j k).congr fun m ↦ (hAR i j (k - m.1) m.2.2 (f m.1)).2.symm
    have hts := applyLinearPMap_tsum_of_isClosed (hA_closed i j) (hR_sum k) hdom hsum_A
    rw [show u k = opDiscreteConv D' Set.univ R f k from rfl, opDiscreteConv_apply,
      opDiscreteConv_apply]
    exact ⟨hts.1, hts.2.trans (tsum_congr fun m ↦ (hAR i j (k - m.1) m.2.2 (f m.1)).2)⟩
  have hu_zt : HasZTransformOn Set.univ Ω u := by
    have h := hasZTransformOn_opDiscreteConv hR_zt hf_zt
    rwa [hD'_univ] at h
  have hBu_zt : HasZTransformOn Set.univ Ω (fun k ↦ applyLinearPMap B (u k)) := by
    rw [show (fun k ↦ applyLinearPMap B (u k)) = opDiscreteConv D' Set.univ BR f from
      funext fun k ↦ (hu_B k).2]
    have h := hasZTransformOn_opDiscreteConv hBR_zt hf_zt
    rwa [hD'_univ] at h
  have hAu_zt : ∀ i j, HasZTransformOn Set.univ Ω (fun k ↦ applyLinearPMap (A i j) (u k)) :=
    fun i j ↦ by
      rw [show (fun k ↦ applyLinearPMap (A i j) (u k)) = opDiscreteConv D' Set.univ (AR i j) f from
        funext fun k ↦ (hu_A i j k).2]
      have h := hasZTransformOn_opDiscreteConv (hAR_zt i j) hf_zt
      rwa [hD'_univ] at h
  have hu_mem : u ∈ uniqVolterraOn l B A Ω :=
    mem_uniqVolterraOn_iff.2 ⟨hu_zt, fun k ↦ (hu_B k).1, hBu_zt,
      fun i j ↦ ⟨fun k ↦ (hu_A i j k).1, hAu_zt i j⟩⟩
  refine ⟨hu_mem, ?_⟩
  have hconv_u : ∀ k i j, HasDiscreteConvAt (Dker i) Set.univ (a i j) u (k + kshift i j) :=
    fun k i j ↦ (hasDiscreteConv_def _ _ _ _).1
      (hasDiscreteConv_of_hasZTransform_of_univ_right (ha_zt i j) hu_zt) (k + kshift i j)
      (by rw [add_univ_eq_univ (hDker_ne i)]; trivial)
  have hconv_Au : ∀ k i j, HasDiscreteConvAt (Dker i) Set.univ (a i j)
      (fun m ↦ applyLinearPMap (A i j) (u m)) (k + kshift i j) :=
    fun k i j ↦ (hasDiscreteConv_def _ _ _ _).1
      (hasDiscreteConv_of_hasZTransform_of_univ_right (ha_zt i j) (hAu_zt i j)) (k + kshift i j)
      (by rw [add_univ_eq_univ (hDker_ne i)]; trivial)
  obtain ⟨hLHS_zt, hLHS_val⟩ :=
    volterra_lhs_zTransform (kshift := kshift) hB_closed hA_closed hDker_ne ha_zt hu_mem
  obtain ⟨U, hU_sub, hU_open, hU_ne, hU_eq⟩ := hLaurent
  let LHS : (Fin n → ℤ) → X := fun k ↦
    applyLinearPMap B (u k) +
      ∑ i : Fin s, ∑ j : Fin (l i + 1),
        discreteConv (Dker i) Set.univ (a i j)
          (fun m ↦ applyLinearPMap (A i j) (u m)) (k + kshift i j)
  have hzt_eq : ∀ z ∈ U, zTransform Set.univ LHS z =
      zTransform Set.univ (fun k ↦ C (f k)) z := fun z hz ↦ by
    have hzΩ : z ∈ Ω := hU_sub hz
    obtain ⟨hdom, hL⟩ := hLHS_val z hzΩ
    have hu_z : zTransform Set.univ u z = Res z (zTransform Set.univ f z) := by
      have hconv := zTransform_opDiscreteConv hR_zt hf_zt hzΩ
      rw [hD'_univ] at hconv
      rw [hconv, ← zTransform_eval_of_clm hR_zt hzΩ (zTransform Set.univ f z), hU_eq z hz]
    obtain ⟨hdom_res, hRes_eq⟩ := ((isCResolvent_def _ _ _).1 (hRes_C z hzΩ)).2
      (zTransform Set.univ f z)
    have hsub : (⟨zTransform Set.univ u z, hdom⟩ :
        (volterraPencilOp l Dker B A a kshift z).domain) =
        ⟨Res z (zTransform Set.univ f z), hdom_res⟩ := Subtype.ext hu_z
    rw [hL, hsub, hRes_eq, zTransform_clm_comp C hf_zt hzΩ]
  have hLHS_eq_Cf := zTransform_injOn_of_isOpen hU_open hU_ne
    (hasZTransformOn_mono_region hU_sub hU_ne hLHS_zt)
    (hasZTransformOn_mono_region hU_sub hU_ne (hasZTransformOn_clm_comp C hf_zt))
    hzt_eq
  rw [isVolterraSol_def]
  refine ⟨fun k ↦ ⟨(hu_B k).1, fun i j ↦ (hu_A i j k).1⟩, hconv_u, hconv_Au, fun k ↦ ?_⟩
  have hcomm : ∀ i j, discreteConv (Dker i) Set.univ (a i j) u (k + kshift i j) ∈ (A i j).domain ∧
      applyLinearPMap (A i j) (discreteConv (Dker i) Set.univ (a i j) u (k + kshift i j)) =
        discreteConv (Dker i) Set.univ (a i j)
          (fun m ↦ applyLinearPMap (A i j) (u m)) (k + kshift i j) := fun i j ↦
    applyLinearPMap_discreteConv_of_isClosed (hA_closed i j) (fun m ↦ (hu_A i j m).1)
      (hconv_u k i j) (hconv_Au k i j)
  refine ⟨fun i j ↦ (hcomm i j).1, ?_⟩
  have hk_eq : LHS k = C (f k) := hLHS_eq_Cf trivial
  change applyLinearPMap B (u k) +
      ∑ i : Fin s, ∑ j : Fin (l i + 1),
        (A i j) ⟨discreteConv (Dker i) Set.univ (a i j) u (k + kshift i j), (hcomm i j).1⟩ =
      C (f k)
  rw [← hk_eq]
  dsimp only [LHS]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← applyLinearPMap_of_mem (hcomm i j).1, (hcomm i j).2]

/-- Concrete non-vacuity witness for `movesvolt_repaired` and `iniqvolt_repaired` on a
non-degenerate Volterra difference equation `2 u(k) + (δ₀ * u)(k) = f(k)` over `ℂ` with `f = δ₀`
and unique strong solution `u = (1/3) δ₀`. -/
theorem movesvolt_repaired_nonvacuous :
    let l : Fin 1 → ℕ := fun _ ↦ 0
    let Dker : Fin 1 → Set (Fin 1 → ℤ) := fun _ ↦ natOrthant 1
    let B : ℂ →ₗ.[ℂ] ℂ := ((2 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).toPMap ⊤
    let A : (i : Fin 1) → Fin (l i + 1) → (ℂ →ₗ.[ℂ] ℂ) :=
      fun _ _ ↦ (LinearMap.id : ℂ →ₗ[ℂ] ℂ).toPMap ⊤
    let a : (i : Fin 1) → Fin (l i + 1) → (Fin 1 → ℤ) → ℂ :=
      fun _ _ k ↦ if k = 0 then (1 : ℂ) else 0
    let kshift : (i : Fin 1) → Fin (l i + 1) → Fin 1 → ℤ := fun _ _ _ ↦ 0
    let C : ℂ →L[ℂ] ℂ := ContinuousLinearMap.id ℂ ℂ
    let D' : Set (Fin 1 → ℤ) := {0}
    let r : Fin 1 → ℝ := fun _ ↦ 1
    let Ω : Set (Fin 1 → ℂ) := {z | 1 / 2 < ‖z 0‖ ∧ ‖z 0‖ < 2}
    let f : (Fin 1 → ℤ) → ℂ := fun k ↦ if k = 0 then (1 : ℂ) else 0
    let Res : (Fin 1 → ℂ) → (ℂ →L[ℂ] ℂ) := fun _ ↦ (3⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ
    have hr : ∀ i : Fin 1, 0 < r i := fun _ ↦ zero_lt_one
    have hR_cont : ∀ x : ℂ, ContinuousOn (fun z ↦ Res z x) (torus r) :=
      fun _ ↦ continuousOn_const
    let R := resolventKernel r Res hr hR_cont
    let u := opDiscreteConv D' Set.univ R f
    u ∈ uniqVolterraOn l B A Ω ∧
      IsVolterraSol l Dker B A a kshift (fun k ↦ C (f k)) u ∧
      u 0 = 3⁻¹ := by
  intro l Dker B A a kshift C D' r Ω f Res hr hR_cont R u
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const (continuous_norm.comp (continuous_apply 0))).inter
      (isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const)
  have htorus_sub : torus r ⊆ Ω := fun z hz ↦ by
    have h0 : ‖z 0‖ = 1 := mem_torus.1 hz 0
    exact ⟨by linarith, by linarith⟩
  have hΩ_ne : Ω.Nonempty := ⟨fun _ ↦ (1 : ℂ), by simp [Ω]; norm_num⟩
  have hΩ_nz : ∀ z ∈ Ω, ∀ i : Fin 1, z i ≠ 0 := fun z hz i ↦ by
    rw [Subsingleton.elim i 0]
    exact norm_pos_iff.1 (by linarith [hz.1])
  have hDker_ne : ∀ i, (Dker i).Nonempty := fun _ ↦ ⟨0, mem_natOrthant.2 fun _ ↦ le_rfl⟩
  have hB_closed : IsClosed (B.graph : Set (ℂ × ℂ)) :=
    isClosed_graph_toPMap_top ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ)
  have hA_closed : ∀ i j, IsClosed ((A i j).graph : Set (ℂ × ℂ)) :=
    fun _ _ ↦ isClosed_graph_toPMap_top (ContinuousLinearMap.id ℂ ℂ)
  have ha_szt : ∀ (i : Fin 1) (j : Fin (l i + 1)) (z : Fin 1 → ℂ),
      scalarZTransform (Dker i) (a i j) z = 1 := fun i j z ↦ by
    rw [scalarZTransform_apply, tsum_eq_single ⟨0, mem_natOrthant.2 fun _ ↦ le_rfl⟩]
    · simp [a]
    · intro k hk
      have hk0 : k.1 ≠ 0 := fun h ↦ hk (Subtype.ext h)
      simp [a, hk0]
  have hpencil_val : ∀ (z : Fin 1 → ℂ) (x : ℂ)
      (hx : x ∈ (volterraPencilOp l Dker B A a kshift z).domain),
      volterraPencilOp l Dker B A a kshift z ⟨x, hx⟩ = (3 : ℂ) * x := fun z x hx ↦ by
    rw [volterraPencilOp_apply hx]
    have h0 : (fun _ : Fin 1 ↦ (0 : ℤ)) = 0 := rfl
    have hB_eval : B ⟨x, (mem_volterraPencilOp_domain_iff.1 hx).1⟩ = (2 : ℂ) * x := by
      rw [← applyLinearPMap_of_mem (mem_volterraPencilOp_domain_iff.1 hx).1,
        applyLinearPMap_toPMap_top]
      simp
    have hA_eval : ∀ j : Fin (l 0 + 1),
        A 0 j ⟨x, (mem_volterraPencilOp_domain_iff.1 hx).2 0 j⟩ = x := fun j ↦ by
      rw [← applyLinearPMap_of_mem ((mem_volterraPencilOp_domain_iff.1 hx).2 0 j),
        applyLinearPMap_toPMap_top]
      simp
    simp only [Fin.sum_univ_one, kshift, ha_szt, h0, mvZPow_zero_right, mul_one, one_smul]
    rw [hB_eval, Finset.sum_congr rfl fun j _ ↦ hA_eval j]
    simp [l]
    ring
  have hCRes : ∀ z ∈ Ω, IsCResolvent (volterraPencilOp l Dker B A a kshift z) C (Res z) :=
    fun z _ ↦ by
      rw [isCResolvent_def]
      refine ⟨?_, fun x ↦ ?_⟩
      · rw [LinearPMap.ker_eq_bot]
        intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
        apply Subtype.ext
        rw [hpencil_val z x₁ hx₁, hpencil_val z x₂ hx₂] at heq
        exact mul_left_cancel₀ (by norm_num) heq
      · refine ⟨mem_volterraPencilOp_domain_iff.2 ⟨trivial, fun _ _ ↦ trivial⟩, ?_⟩
        rw [hpencil_val]
        simp only [Res, C, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        ring
  have hRes_holo : ∀ x : ℂ, IsWeaklyHolomorphicOnMV (fun z ↦ Res z x) Ω :=
    fun x ↦ isWeaklyHolomorphicOnMV_const hΩ_open (Res 0 x)
  have hR_eq : ∀ k : Fin 1 → ℤ,
      R k = if k = 0 then (3⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ else 0 := fun k ↦ by
    apply ContinuousLinearMap.ext
    intro x
    have h1 := resolventKernel_const_clm_fin1 r hr ((3⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ)
      hR_cont k x
    change resolventKernel r (fun _ ↦ (3⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ) hr hR_cont k x = _
    rw [h1]
    by_cases hk : k = 0 <;> simp [hk]
  let BR : (Fin 1 → ℤ) → (ℂ →L[ℂ] ℂ) := fun k ↦ (2 : ℂ) • R k
  let AR : (i : Fin 1) → Fin (l i + 1) → (Fin 1 → ℤ) → (ℂ →L[ℂ] ℂ) := fun _ _ ↦ R
  have ha_zt : ∀ i j, HasScalarZTransformOn (Dker i) Ω (a i j) := fun i j ↦
    (hasScalarZTransformOn_def (Dker i) Ω (a i j)).2
      ⟨hDker_ne i, hΩ_ne, fun z hz k _ ↦ zPowDefined_of_ne_zero (hΩ_nz z hz) (-k),
        fun z _ ↦ summable_of_ne_finset_zero
          (s := {(⟨0, mem_natOrthant.2 fun _ ↦ le_rfl⟩ : Dker i)}) fun k hk ↦ by
            have hk0 : k.1 ≠ 0 := fun h ↦ hk (Finset.mem_singleton.2 (Subtype.ext h))
            simp [a, hk0]⟩
  have hLaurent : ∃ U ⊆ Ω, IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U, zTransform D' R z = Res z :=
    ⟨Ω, Subset.rfl, hΩ_open, hΩ_ne, fun z _ ↦ by
      rw [zTransform_apply, tsum_eq_single ⟨0, rfl⟩]
      · simp [hR_eq 0, Res]
      · intro k hk
        exact absurd (Subtype.ext (Set.mem_singleton_iff.1 k.2)) hk⟩
  have hmain := movesvolt_repaired hB_closed hA_closed hDker_ne hr Subset.rfl htorus_sub ⟨0, rfl⟩
    hCRes hRes_holo (BR := BR) (AR := AR)
    (fun k _ x ↦ ⟨trivial, by
      change applyLinearPMap B (R k x) = BR k x
      simp [B, BR, applyLinearPMap_toPMap_top]⟩)
    (fun _ _ k _ x ↦ ⟨trivial, by
      change applyLinearPMap (A 0 0) (R k x) = AR 0 0 k x
      simp [A, AR, applyLinearPMap_toPMap_top]⟩)
    (hasZTransformOn_delta_fin1 hΩ_ne hΩ_nz) ha_zt
    (hasZTransformOn_singleton_clm rfl hΩ_ne hΩ_nz R)
    (hasZTransformOn_singleton_clm rfl hΩ_ne hΩ_nz BR)
    (fun i j ↦ hasZTransformOn_singleton_clm rfl hΩ_ne hΩ_nz (AR i j))
    hLaurent
  refine ⟨hmain.1, hmain.2, ?_⟩
  rw [show u 0 = opDiscreteConv D' Set.univ R f 0 from rfl, opDiscreteConv_apply,
    tsum_eq_single ⟨0, trivial, by simp [D']⟩]
  · simp [hR_eq 0, f]
  · intro m hm
    have hm0 : m.1 = 0 := by
      have hsub : (0 : Fin 1 → ℤ) - m.1 = 0 := m.2.2
      simpa using (sub_eq_zero.1 hsub).symm
    exact absurd (Subtype.ext hm0) hm

end RepairedVolterraTheorems

end Papers.arxiv_2602_13381
