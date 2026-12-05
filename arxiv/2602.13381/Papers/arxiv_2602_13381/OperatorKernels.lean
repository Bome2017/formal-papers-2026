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

public import Papers.arxiv_2602_13381.HolomorphicMV
public import Papers.arxiv_2602_13381.ProblemDefs

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Closed Operators, Resolvent Kernels, and Operator Convolutions (`arXiv:2602.13381`)

Proves closed-operator sum/integral commutation, constructs Cauchy resolvent kernels
`\eqref{ge}`/`\eqref{gevolt}`/`S(k)` in barrelled SCLCS, and proves operator-vector discrete
convolution theorems for Section 4 (`subs2`, `subs1`, `ljeb`) inside
`namespace Papers.arxiv_2602_13381`.
-/

public noncomputable section

namespace Papers.arxiv_2602_13381

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Pointwise

section ClosedOperators

private lemma seqCompleteSpace_prod {X : Type*} [UniformSpace X] [SeqCompleteSpace X] :
    SeqCompleteSpace (X × X) :=
  ⟨fun _ hu ↦
    let ⟨a, ha⟩ := SeqCompleteSpace.cauchySeq_tendsto _ (uniformContinuous_fst.comp_cauchySeq hu)
    let ⟨b, hb⟩ := SeqCompleteSpace.cauchySeq_tendsto _ (uniformContinuous_snd.comp_cauchySeq hu)
    ⟨(a, b), ha.prodMk_nhds hb⟩⟩

/-- Finite sums of elements in `A.domain` remain in `A.domain`, and `applyLinearPMap A` commutes
with finite sums. -/
theorem applyLinearPMap_finset_sum {ι X : Type*} [AddCommGroup X] [Module ℂ X]
    (A : X →ₗ.[ℂ] X) (s : Finset ι) (u : ι → X) (hdom : ∀ i ∈ s, u i ∈ A.domain) :
    (∑ i ∈ s, u i) ∈ A.domain ∧
      applyLinearPMap A (∑ i ∈ s, u i) = ∑ i ∈ s, applyLinearPMap A (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨by simp, by
      rw [Finset.sum_empty, Finset.sum_empty, applyLinearPMap_of_mem A.domain.zero_mem]
      exact A.map_zero⟩
  | @insert a s ha ih =>
    have has : a ∈ insert a s := Finset.mem_insert_self a s
    have hsub : ∀ i ∈ s, u i ∈ A.domain := fun i hi ↦ hdom i (Finset.mem_insert_of_mem hi)
    obtain ⟨hs_dom, hs_eq⟩ := ih hsub
    have ha_dom : u a ∈ A.domain := hdom a has
    have hsum_dom : u a + ∑ i ∈ s, u i ∈ A.domain := A.domain.add_mem ha_dom hs_dom
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨hsum_dom, ?_⟩
    have hadd : A ⟨u a + ∑ i ∈ s, u i, hsum_dom⟩ =
        A ⟨u a, ha_dom⟩ + A ⟨∑ i ∈ s, u i, hs_dom⟩ :=
      A.map_add ⟨u a, ha_dom⟩ ⟨∑ i ∈ s, u i, hs_dom⟩
    rw [applyLinearPMap_of_mem hsum_dom, hadd, ← applyLinearPMap_of_mem ha_dom,
      ← applyLinearPMap_of_mem hs_dom, hs_eq]

/-- Closed-operator commutation with unconditionally convergent sums: if `A.graph` is closed, `u`
takes values in `A.domain`, and both `u` and `applyLinearPMap A ∘ u` are summable, then
`∑' i, u i ∈ A.domain` and `applyLinearPMap A (∑' i, u i) = ∑' i, applyLinearPMap A (u i)`. -/
theorem applyLinearPMap_tsum_of_isClosed {ι X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {A : X →ₗ.[ℂ] X} (hA : IsClosed (A.graph : Set (X × X))) {u : ι → X}
    (hu : Summable u) (hdom : ∀ i, u i ∈ A.domain)
    (hAu : Summable fun i ↦ applyLinearPMap A (u i)) :
    (∑' i, u i) ∈ A.domain ∧ applyLinearPMap A (∑' i, u i) = ∑' i, applyLinearPMap A (u i) := by
  let v : ι → X × X := fun i ↦ (u i, applyLinearPMap A (u i))
  have hv_sum : HasSum v (∑' i, u i, ∑' i, applyLinearPMap A (u i)) :=
    hu.hasSum.prodMk hAu.hasSum
  have hv_mem : ∀ s : Finset ι, (∑ i ∈ s, v i) ∈ (A.graph : Set (X × X)) := fun s ↦ by
    refine A.graph.sum_mem fun i _ ↦ ?_
    rw [LinearPMap.mem_graph_iff]
    exact ⟨⟨u i, hdom i⟩, rfl, (applyLinearPMap_of_mem (hdom i)).symm⟩
  have hmem : (∑' i, u i, ∑' i, applyLinearPMap A (u i)) ∈ (A.graph : Set (X × X)) :=
    hA.mem_of_tendsto hv_sum (Eventually.of_forall hv_mem)
  rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hmem
  obtain ⟨⟨x, hx⟩, hxeq, hyeq⟩ := hmem
  dsimp only at hxeq hyeq
  subst hxeq
  refine ⟨hx, ?_⟩
  rw [applyLinearPMap_of_mem hx, hyeq]

/-- Commutation of a closed operator with the multidimensional $Z$-transform. -/
theorem zTransform_applyLinearPMap_of_isClosed {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [SeqCompleteSpace X] {n : ℕ} {D : Set (Fin n → ℤ)}
    {Ω : Set (Fin n → ℂ)} {A : X →ₗ.[ℂ] X} (hA : IsClosed (A.graph : Set (X × X)))
    {u : (Fin n → ℤ) → X} (hu : HasZTransformOn D Ω u)
    (hAu : HasZTransformOn D Ω (fun k ↦ applyLinearPMap A (u k)))
    (hdom : ∀ k ∈ D, u k ∈ A.domain) {z : Fin n → ℂ} (hz : z ∈ Ω) :
    zTransform D u z ∈ A.domain ∧
      applyLinearPMap A (zTransform D u z) =
        zTransform D (fun k ↦ applyLinearPMap A (u k)) z := by
  have hu_at := ((hasZTransformOn_def D Ω u).1 hu).2.2 z hz
  have hAu_at := ((hasZTransformOn_def D Ω _).1 hAu).2.2 z hz
  have hdom' : ∀ k : D, mvZPow z (-k.1) • u k.1 ∈ A.domain := fun k ↦
    A.domain.smul_mem _ (hdom k.1 k.2)
  have hAu_sum : Summable fun k : D ↦ applyLinearPMap A (mvZPow z (-k.1) • u k.1) := by
    refine hAu_at.summable.congr fun k ↦ ?_
    rw [applyLinearPMap_of_mem (hdom' k), applyLinearPMap_of_mem (hdom k.1 k.2)]
    exact (A.map_smul (mvZPow z (-k.1)) ⟨u k.1, hdom k.1 k.2⟩).symm
  have hts := applyLinearPMap_tsum_of_isClosed hA hu_at.summable hdom' hAu_sum
  rw [zTransform_apply, zTransform_apply]
  refine ⟨hts.1, hts.2.trans (tsum_congr fun k ↦ ?_)⟩
  rw [applyLinearPMap_of_mem (hdom' k), applyLinearPMap_of_mem (hdom k.1 k.2)]
  exact A.map_smul (mvZPow z (-k.1)) ⟨u k.1, hdom k.1 k.2⟩

/-- Commutation of a closed operator with the 1D $Z$-transform. -/
theorem zTransform1D_applyLinearPMap_of_isClosed {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [SeqCompleteSpace X] {D : Set ℤ} {Ω : Set ℂ}
    {A : X →ₗ.[ℂ] X} (hA : IsClosed (A.graph : Set (X × X))) {u : ℤ → X}
    (hu : HasZTransform1DOn D Ω u) (hAu : HasZTransform1DOn D Ω (fun k ↦ applyLinearPMap A (u k)))
    (hdom : ∀ k ∈ D, u k ∈ A.domain) {z : ℂ} (hz : z ∈ Ω) :
    zTransform1D D u z ∈ A.domain ∧
      applyLinearPMap A (zTransform1D D u z) =
        zTransform1D D (fun k ↦ applyLinearPMap A (u k)) z := by
  have hu_mv := (hasZTransform1DOn_iff_mv D Ω u).1 hu
  have hAu_mv := (hasZTransform1DOn_iff_mv D Ω _).1 hAu
  have hres := zTransform_applyLinearPMap_of_isClosed hA hu_mv hAu_mv
    (fun k hk ↦ hdom (k 0) hk) (z := fun _ ↦ z) hz
  rw [zTransform1D_eq_zTransform, zTransform1D_eq_zTransform]
  exact hres

/-- A weak interval integral of a continuous function taking values in a closed `ℂ`-submodule
remains in that submodule (via geometric Hahn-Banach separation). -/
theorem mem_closedSubmodule_lcsIntervalIntegral {E : Type*} [AddCommGroup E] [Module ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
    [LocallyConvexSpace ℝ E] [SeqCompleteSpace E]
    (K : Submodule ℂ E) (hK : IsClosed (K : Set E)) {g : ℝ → E} {a b : ℝ}
    (hg : ContinuousOn g (Set.uIcc a b)) (hgK : ∀ t ∈ Set.uIcc a b, g t ∈ K) :
    LocallyConvex.lcsIntervalIntegral g a b ∈ K := by
  by_contra hnot
  let I : E := LocallyConvex.lcsIntervalIntegral g a b
  have _ : PolynormableSpace ℂ E := LocallyConvex.polynormableSpace_complex
  have hnot' : I + 0 ∈ (K : Set E)ᶜ := by simpa [I] using hnot
  have hnhds : (fun y : E ↦ I + y) ⁻¹' (K : Set E)ᶜ ∈ 𝓝 (0 : E) :=
    (continuous_const_add I).continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hnot')
  obtain ⟨p, hp, hp_sub⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ E).mem_iff.1 hnhds
  have hdisj : Disjoint (p.ball I 1) (K : Set E) := by
    rw [Set.disjoint_left]
    intro y hy hyK
    have hy0 : y - I ∈ p.ball 0 1 := by rwa [Seminorm.mem_ball_zero, ← Seminorm.mem_ball]
    exact hp_sub hy0 (by simpa [add_sub_cancel] using hyK)
  have hopen : IsOpen (p.ball I 1) := by
    have heq : p.ball I 1 = (fun y ↦ p (y - I)) ⁻¹' Iio 1 := by
      ext y; simp [Seminorm.mem_ball]
    rw [heq]
    exact isOpen_Iio.preimage (hp.comp (continuous_id.sub continuous_const))
  obtain ⟨ℓ, u, hℓs, hℓt⟩ := RCLike.geometric_hahn_banach_open (𝕜 := ℂ) (p.convex_ball I 1) hopen
    (K.restrictScalars ℝ).convex hdisj
  have hu0 : u ≤ 0 := by simpa using hℓt 0 K.zero_mem
  have hI_re : (ℓ I).re < 0 :=
    lt_of_lt_of_le (hℓs I (by simp [Seminorm.mem_ball])) hu0
  have hK_zero : ∀ x ∈ K, ℓ x = 0 := fun x hx ↦ by
    have hre : (ℓ x).re = 0 := by
      by_contra hne
      have hmem : (((u - 1) / (ℓ x).re : ℝ) : ℂ) • x ∈ (K : Set E) := K.smul_mem _ hx
      have h1 := hℓt _ hmem
      rw [map_smul, smul_eq_mul] at h1
      simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, div_mul_cancel₀ _ hne] at h1
      linarith
    have him : (ℓ x).im = 0 := by
      have hreI : (ℓ (Complex.I • x)).re = 0 := by
        by_contra hne
        have hmem : (((u - 1) / (ℓ (Complex.I • x)).re : ℝ) : ℂ) • (Complex.I • x) ∈ (K : Set E) :=
          K.smul_mem _ (K.smul_mem Complex.I hx)
        have h1 := hℓt _ hmem
        rw [map_smul, smul_eq_mul] at h1
        simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, div_mul_cancel₀ _ hne] at h1
        linarith
      simpa [map_smul] using hreI
    exact Complex.ext hre him
  have hℓI : ℓ I = 0 := by
    rw [LocallyConvex.map_lcsIntervalIntegral_of_seqComplete hg ℓ]
    calc ∫ t in a..b, ℓ (g t)
        = ∫ _t in a..b, (0 : ℂ) :=
          intervalIntegral.integral_congr fun t ht ↦ hK_zero (g t) (hgK t ht)
      _ = 0 := by simp
  have hzero_re : (ℓ I).re = 0 := congrArg Complex.re hℓI
  linarith

/-- A weak circle contour integral of a continuous function taking values in a closed `ℂ`-submodule
remains in that submodule. -/
theorem mem_closedSubmodule_lcsContourIntegral_circleMap {E : Type*} [AddCommGroup E] [Module ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
    [LocallyConvexSpace ℝ E] [T2Space E] [SeqCompleteSpace E]
    (K : Submodule ℂ E) (hK : IsClosed (K : Set E)) {f : ℂ → E} {c : ℂ} {r : ℝ}
    (hf : ContinuousOn f (Metric.sphere c |r|)) (hfK : ∀ z ∈ Metric.sphere c |r|, f z ∈ K) :
    LocallyConvex.lcsContourIntegral f (circleMap c r) 0 (2 * Real.pi) ∈ K := by
  rw [LocallyConvex.lcsContourIntegral_circleMap_eq_lcsIntervalIntegral_of_seqComplete hf]
  have hd_cont : Continuous (deriv (circleMap c r)) := by
    rw [show deriv (circleMap c r) = fun θ ↦ circleMap 0 r θ * Complex.I from
      funext (deriv_circleMap c r)]
    fun_prop
  have hint_cont : ContinuousOn (fun θ ↦ deriv (circleMap c r) θ • f (circleMap c r θ))
      (Set.uIcc 0 (2 * Real.pi)) :=
    hd_cont.continuousOn.smul (hf.comp (continuous_circleMap c r).continuousOn fun θ _ ↦
      circleMap_mem_sphere' c r θ)
  exact mem_closedSubmodule_lcsIntervalIntegral K hK hint_cont fun θ _ ↦
    K.smul_mem _ (hfK _ (circleMap_mem_sphere' c r θ))

/-- An iterated circle integral of a continuous function taking values in a closed `ℂ`-submodule
remains in that submodule. -/
theorem mem_closedSubmodule_iteratedCircleIntegralAt {E : Type*} [AddCommGroup E] [Module ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
    [LocallyConvexSpace ℝ E] [T2Space E] [SeqCompleteSpace E] (K : Submodule ℂ E)
    (hK : IsClosed (K : Set E)) {n : ℕ} (c : Fin n → ℂ) (r : Fin n → ℝ) {F : (Fin n → ℂ) → E}
    (hF : ContinuousOn F (Set.pi Set.univ fun i ↦ Metric.sphere (c i) |r i|))
    (hFK : ∀ z ∈ Set.pi Set.univ fun i ↦ Metric.sphere (c i) |r i|, F z ∈ K) :
    iteratedCircleIntegralAt c r F ∈ K := by
  induction n with
  | zero =>
    rw [iteratedCircleIntegralAt_zero]
    exact hFK Fin.elim0 fun i _ ↦ Fin.elim0 i
  | succ n ih =>
    rw [iteratedCircleIntegralAt_succ]
    refine mem_closedSubmodule_lcsContourIntegral_circleMap K hK
      (continuousOn_iteratedCircleIntegralAt_slice c r hF) fun ζ₀ hζ₀ ↦ ?_
    refine ih (Fin.tail c) (Fin.tail r) ?_ fun ζ' hζ' ↦ hFK (Fin.cons ζ₀ ζ') ?_
    · exact hF.comp (continuous_pi fun i ↦ Fin.cases continuous_const
          (fun j ↦ continuous_apply j) i).continuousOn fun ζ' hζ' i _ ↦
        Fin.cases hζ₀ (fun j ↦ hζ' j (Set.mem_univ j)) i
    · intro i _
      exact Fin.cases hζ₀ (fun j ↦ hζ' j (Set.mem_univ j)) i

private lemma pi_sphere_zero_abs_eq_torus_loc {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) :
    (Set.pi Set.univ fun i ↦ Metric.sphere (0 : ℂ) |r i|) = torus r := by
  ext z
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Metric.mem_sphere, dist_zero_right,
    mem_torus]
  exact forall_congr' fun i ↦ by rw [abs_of_pos (hr i)]

/-- Commutation of a closed linear operator with an iterated circle integral over `torus r`. -/
theorem applyLinearPMap_iteratedCircleIntegral_of_isClosed {X : Type*} [AddCommGroup X]
    [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X]
    [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {n : ℕ}
    {A : X →ₗ.[ℂ] X} (hA : IsClosed (A.graph : Set (X × X))) (r : Fin n → ℝ)
    (hr : ∀ i : Fin n, 0 < r i) {F : (Fin n → ℂ) → X}
    (hF_dom : ∀ z ∈ torus r, F z ∈ A.domain) (hF_cont : ContinuousOn F (torus r))
    (hAF_cont : ContinuousOn (fun z ↦ applyLinearPMap A (F z)) (torus r)) :
    iteratedCircleIntegral r F ∈ A.domain ∧
      applyLinearPMap A (iteratedCircleIntegral r F) =
        iteratedCircleIntegral r (fun z ↦ applyLinearPMap A (F z)) := by
  let : SeqCompleteSpace (X × X) := seqCompleteSpace_prod
  let S : Set (Fin n → ℂ) := Set.pi Set.univ fun i ↦ Metric.sphere (0 : ℂ) |r i|
  have hS_eq : S = torus r := pi_sphere_zero_abs_eq_torus_loc hr
  let G : (Fin n → ℂ) → X × X := fun z ↦ (F z, applyLinearPMap A (F z))
  have hG_cont : ContinuousOn G S := hS_eq.symm ▸ hF_cont.prodMk hAF_cont
  have hG_mem : ∀ z ∈ S, G z ∈ A.graph := fun z hz ↦ by
    rw [LinearPMap.mem_graph_iff]
    have hzd : F z ∈ A.domain := hF_dom z (hS_eq ▸ hz)
    exact ⟨⟨F z, hzd⟩, rfl, (applyLinearPMap_of_mem hzd).symm⟩
  have hIG : iteratedCircleIntegralAt 0 r G ∈ A.graph :=
    mem_closedSubmodule_iteratedCircleIntegralAt A.graph hA 0 r hG_cont hG_mem
  have hfst : ContinuousLinearMap.fst ℂ X X (iteratedCircleIntegralAt 0 r G) =
      iteratedCircleIntegral r F := by
    rw [map_iteratedCircleIntegralAt_clm (ContinuousLinearMap.fst ℂ X X) 0 r hG_cont,
      iteratedCircleIntegral_def]
    rfl
  have hsnd : ContinuousLinearMap.snd ℂ X X (iteratedCircleIntegralAt 0 r G) =
      iteratedCircleIntegral r (fun z ↦ applyLinearPMap A (F z)) := by
    rw [map_iteratedCircleIntegralAt_clm (ContinuousLinearMap.snd ℂ X X) 0 r hG_cont,
      iteratedCircleIntegral_def]
    rfl
  rw [LinearPMap.mem_graph_iff] at hIG
  obtain ⟨⟨y, hy⟩, hyeq, hay⟩ := hIG
  change y = ContinuousLinearMap.fst ℂ X X (iteratedCircleIntegralAt 0 r G) at hyeq
  change (A ⟨y, hy⟩) = ContinuousLinearMap.snd ℂ X X (iteratedCircleIntegralAt 0 r G) at hay
  rw [hfst] at hyeq
  rw [hsnd] at hay
  subst hyeq
  refine ⟨hy, ?_⟩
  rw [applyLinearPMap_of_mem hy, hay]

/-- Commutation of a closed linear operator with a 1D circle contour integral along `circleMap`.
-/
theorem applyLinearPMap_lcsContourIntegral_circleMap_of_isClosed {X : Type*} [AddCommGroup X]
    [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X]
    [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X]
    {A : X →ₗ.[ℂ] X} (hA : IsClosed (A.graph : Set (X × X))) (c : ℂ) (r : ℝ)
    {F : ℂ → X} (hF_dom : ∀ z ∈ Metric.sphere c |r|, F z ∈ A.domain)
    (hF_cont : ContinuousOn F (Metric.sphere c |r|))
    (hAF_cont : ContinuousOn (fun z ↦ applyLinearPMap A (F z)) (Metric.sphere c |r|)) :
    LocallyConvex.lcsContourIntegral F (circleMap c r) 0 (2 * Real.pi) ∈ A.domain ∧
      applyLinearPMap A (LocallyConvex.lcsContourIntegral F (circleMap c r) 0 (2 * Real.pi)) =
        LocallyConvex.lcsContourIntegral (fun z ↦ applyLinearPMap A (F z))
          (circleMap c r) 0 (2 * Real.pi) := by
  let : SeqCompleteSpace (X × X) := seqCompleteSpace_prod
  let G : ℂ → X × X := fun z ↦ (F z, applyLinearPMap A (F z))
  have hG_cont : ContinuousOn G (Metric.sphere c |r|) := hF_cont.prodMk hAF_cont
  have hG_mem : ∀ z ∈ Metric.sphere c |r|, G z ∈ A.graph := fun z hz ↦ by
    rw [LinearPMap.mem_graph_iff]
    exact ⟨⟨F z, hF_dom z hz⟩, rfl, (applyLinearPMap_of_mem (hF_dom z hz)).symm⟩
  have hIG : LocallyConvex.lcsContourIntegral G (circleMap c r) 0 (2 * Real.pi) ∈ A.graph :=
    mem_closedSubmodule_lcsContourIntegral_circleMap A.graph hA hG_cont hG_mem
  have hfst : ContinuousLinearMap.fst ℂ X X
      (LocallyConvex.lcsContourIntegral G (circleMap c r) 0 (2 * Real.pi)) =
      LocallyConvex.lcsContourIntegral F (circleMap c r) 0 (2 * Real.pi) := by
    rw [LocallyConvex.map_lcsContourIntegral_circleMap_clm_of_seqComplete
      (ContinuousLinearMap.fst ℂ X X) hG_cont]
    rfl
  have hsnd : ContinuousLinearMap.snd ℂ X X
      (LocallyConvex.lcsContourIntegral G (circleMap c r) 0 (2 * Real.pi)) =
      LocallyConvex.lcsContourIntegral (fun z ↦ applyLinearPMap A (F z))
        (circleMap c r) 0 (2 * Real.pi) := by
    rw [LocallyConvex.map_lcsContourIntegral_circleMap_clm_of_seqComplete
      (ContinuousLinearMap.snd ℂ X X) hG_cont]
    rfl
  rw [LinearPMap.mem_graph_iff] at hIG
  obtain ⟨⟨y, hy⟩, hyeq, hay⟩ := hIG
  change y = ContinuousLinearMap.fst ℂ X X _ at hyeq
  change (A ⟨y, hy⟩) = ContinuousLinearMap.snd ℂ X X _ at hay
  rw [hfst] at hyeq
  rw [hsnd] at hay
  subst hyeq
  refine ⟨hy, ?_⟩
  rw [applyLinearPMap_of_mem hy, hay]

end ClosedOperators

section OperatorConvolutionAndKernels

/-- Pointwise Cauchy contour formula `\eqref{ge}` / `\eqref{gevolt}` for `G(k) x`. -/
def resolventKernelVec {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] {n : ℕ} (r : Fin n → ℝ) (R : (Fin n → ℂ) → (X →L[ℂ] X))
    (k : Fin n → ℤ) (x : X) : X :=
  ((2 * (Real.pi : ℂ) * Complex.I) ^ n)⁻¹ •
    iteratedCircleIntegral r fun z ↦ (∏ i : Fin n, z i ^ (k i - 1)) • R z x

theorem resolventKernelVec_apply {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] {n : ℕ} (r : Fin n → ℝ) (R : (Fin n → ℂ) → (X →L[ℂ] X))
    (k : Fin n → ℤ) (x : X) :
    resolventKernelVec r R k x =
      ((2 * (Real.pi : ℂ) * Complex.I) ^ n)⁻¹ •
        iteratedCircleIntegral r fun z ↦ (∏ i : Fin n, z i ^ (k i - 1)) • R z x := by
  rfl

private lemma continuousOn_torus_zpow_smul {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [ContinuousSMul ℂ X] {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (k : Fin n → ℤ) {g : (Fin n → ℂ) → X} (hg : ContinuousOn g (torus r)) :
    ContinuousOn (fun z ↦ (∏ i : Fin n, z i ^ (k i - 1)) • g z)
      (Set.pi Set.univ fun i ↦ Metric.sphere (0 : ℂ) |r i|) := by
  rw [pi_sphere_zero_abs_eq_torus_loc hr]
  refine (continuousOn_finsetProd Finset.univ fun i _ ↦
    (continuous_apply i).continuousOn.zpow₀ (k i - 1) fun z hz ↦
      Or.inl (norm_pos_iff.1 ((mem_torus.1 hz i).symm ▸ hr i))).fun_smul hg

/-- Seminorm bound on `resolventKernelVec r R k x` from a uniform torus bound on `R · x`. -/
theorem seminorm_resolventKernelVec_le {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {n : ℕ} {r : Fin n → ℝ}
    (hr : ∀ i : Fin n, 0 < r i) {R : (Fin n → ℂ) → (X →L[ℂ] X)} {x : X}
    (hR_cont : ContinuousOn (fun z ↦ R z x) (torus r)) (k : Fin n → ℤ) (p : Seminorm ℂ X)
    (hp : Continuous p) {M : ℝ} (hM : ∀ z ∈ torus r, p (R z x) ≤ M) :
    p (resolventKernelVec r R k x) ≤ (∏ i : Fin n, r i ^ k i) * M := by
  have hnorm_fac : ‖((2 * (Real.pi : ℂ) * Complex.I) ^ n)⁻¹‖ = (2 * Real.pi)⁻¹ ^ n := by
    rw [norm_inv, norm_pow, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, inv_pow]
  have hS_eq : (Set.pi Set.univ fun i : Fin n ↦ Metric.sphere (0 : ℂ) |r i|) = torus r :=
    pi_sphere_zero_abs_eq_torus_loc hr
  have hcont := continuousOn_torus_zpow_smul hr k hR_cont
  have hbd : ∀ z ∈ Set.pi Set.univ fun i : Fin n ↦ Metric.sphere (0 : ℂ) |r i|,
      p ((∏ i : Fin n, z i ^ (k i - 1)) • R z x) ≤ (∏ i : Fin n, r i ^ (k i - 1)) * M := by
    intro z hz
    have hzt : z ∈ torus r := hS_eq ▸ hz
    rw [map_smul_eq_mul, norm_prod]
    have hpow : ∏ i : Fin n, ‖z i ^ (k i - 1)‖ = ∏ i : Fin n, r i ^ (k i - 1) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [norm_zpow, mem_torus.1 hzt i]
    rw [hpow]
    exact mul_le_mul_of_nonneg_left (hM z hzt)
      (Finset.prod_nonneg fun i _ ↦ zpow_nonneg (hr i).le _)
  have hci := seminorm_iteratedCircleIntegralAt_le 0 r hcont p hp hbd
  have hprod_id : (2 * Real.pi)⁻¹ ^ n * ((∏ i : Fin n, 2 * Real.pi * |r i|) *
      ((∏ i : Fin n, r i ^ (k i - 1)) * M)) = (∏ i : Fin n, r i ^ k i) * M := by
    have hprod_2pi : ∏ i : Fin n, 2 * Real.pi * |r i| =
        (2 * Real.pi) ^ n * ∏ i : Fin n, r i := by
      simp_rw [fun i ↦ abs_of_pos (hr i), Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← mul_pow]
    have hprod_rk : (∏ i : Fin n, r i) * (∏ i : Fin n, r i ^ (k i - 1)) =
        ∏ i : Fin n, r i ^ k i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      nth_rw 1 [← zpow_one (r i)]
      rw [← zpow_add₀ (hr i).ne']
      congr 1; omega
    have hpi : (2 * Real.pi) ^ n ≠ 0 := by positivity
    rw [hprod_2pi]
    calc (2 * Real.pi)⁻¹ ^ n * (((2 * Real.pi) ^ n * ∏ i, r i) *
          ((∏ i, r i ^ (k i - 1)) * M))
        = ((2 * Real.pi)⁻¹ ^ n * (2 * Real.pi) ^ n) *
            (((∏ i, r i) * (∏ i, r i ^ (k i - 1))) * M) := by ring
      _ = 1 * ((∏ i, r i ^ k i) * M) := by rw [inv_pow, inv_mul_cancel₀ hpi, hprod_rk]
      _ = (∏ i, r i ^ k i) * M := one_mul _
  rw [resolventKernelVec_apply, map_smul_eq_mul, hnorm_fac, iteratedCircleIntegral_def]
  exact (mul_le_mul_of_nonneg_left hci (by positivity)).trans_eq hprod_id

/-- Closed-operator domain membership and seminorm bound on `A (resolventKernelVec r R k x)`. -/
theorem seminorm_applyLinearPMap_resolventKernelVec_le {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {n : ℕ} {A : X →ₗ.[ℂ] X}
    (hA : IsClosed (A.graph : Set (X × X))) {r : Fin n → ℝ} (hr : ∀ i : Fin n, 0 < r i)
    {R : (Fin n → ℂ) → (X →L[ℂ] X)} {x : X} (hR_cont : ContinuousOn (fun z ↦ R z x) (torus r))
    (hAR_dom : ∀ z ∈ torus r, R z x ∈ A.domain)
    (hAR_cont : ContinuousOn (fun z ↦ applyLinearPMap A (R z x)) (torus r))
    (k : Fin n → ℤ) (p : Seminorm ℂ X) (hp : Continuous p) {M : ℝ}
    (hM : ∀ z ∈ torus r, p (applyLinearPMap A (R z x)) ≤ M) :
    resolventKernelVec r R k x ∈ A.domain ∧
      p (applyLinearPMap A (resolventKernelVec r R k x)) ≤ (∏ i : Fin n, r i ^ k i) * M := by
  have hS_eq : (Set.pi Set.univ fun i : Fin n ↦ Metric.sphere (0 : ℂ) |r i|) = torus r :=
    pi_sphere_zero_abs_eq_torus_loc hr
  let F : (Fin n → ℂ) → X := fun z ↦ (∏ i : Fin n, z i ^ (k i - 1)) • R z x
  have hF_dom : ∀ z ∈ torus r, F z ∈ A.domain := fun z hz ↦ A.domain.smul_mem _ (hAR_dom z hz)
  have hF_cont : ContinuousOn F (torus r) := hS_eq ▸ continuousOn_torus_zpow_smul hr k hR_cont
  have hAF_eq : ∀ z ∈ torus r,
      applyLinearPMap A (F z) = (∏ i : Fin n, z i ^ (k i - 1)) • applyLinearPMap A (R z x) :=
    fun z hz ↦ by
      rw [applyLinearPMap_of_mem (hF_dom z hz), applyLinearPMap_of_mem (hAR_dom z hz)]
      exact A.map_smul _ ⟨R z x, hAR_dom z hz⟩
  have hAF_cont : ContinuousOn (fun z ↦ applyLinearPMap A (F z)) (torus r) :=
    (hS_eq ▸ continuousOn_torus_zpow_smul hr k hAR_cont).congr hAF_eq
  obtain ⟨hI_dom, hI_eq⟩ := applyLinearPMap_iteratedCircleIntegral_of_isClosed hA r hr hF_dom
    hF_cont hAF_cont
  have hK_dom : resolventKernelVec r R k x ∈ A.domain := A.domain.smul_mem _ hI_dom
  refine ⟨hK_dom, ?_⟩
  have hcomm : applyLinearPMap A (resolventKernelVec r R k x) =
      ((2 * (Real.pi : ℂ) * Complex.I) ^ n)⁻¹ •
        iteratedCircleIntegral r fun z ↦
          (∏ i : Fin n, z i ^ (k i - 1)) • applyLinearPMap A (R z x) := by
    have hsub : (⟨resolventKernelVec r R k x, hK_dom⟩ : A.domain) =
        ((2 * (Real.pi : ℂ) * Complex.I) ^ n)⁻¹ • ⟨iteratedCircleIntegral r F, hI_dom⟩ :=
      Subtype.ext (resolventKernelVec_apply r R k x)
    rw [applyLinearPMap_of_mem hK_dom, hsub, A.map_smul, ← applyLinearPMap_of_mem hI_dom, hI_eq]
    congr 1
    rw [iteratedCircleIntegral_def, iteratedCircleIntegral_def]
    exact iteratedCircleIntegralAt_congr 0 r (hS_eq.symm ▸ hAF_cont)
      (fun z hz ↦ hAF_eq z (hS_eq ▸ hz))
  rw [hcomm]
  have hnorm_fac : ‖((2 * (Real.pi : ℂ) * Complex.I) ^ n)⁻¹‖ = (2 * Real.pi)⁻¹ ^ n := by
    rw [norm_inv, norm_pow, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, inv_pow]
  have hbd : ∀ z ∈ Set.pi Set.univ fun i : Fin n ↦ Metric.sphere (0 : ℂ) |r i|,
      p ((∏ i : Fin n, z i ^ (k i - 1)) • applyLinearPMap A (R z x)) ≤
        (∏ i : Fin n, r i ^ (k i - 1)) * M := by
    intro z hz
    have hzt : z ∈ torus r := hS_eq ▸ hz
    rw [map_smul_eq_mul, norm_prod]
    have hpow : ∏ i : Fin n, ‖z i ^ (k i - 1)‖ = ∏ i : Fin n, r i ^ (k i - 1) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [norm_zpow, mem_torus.1 hzt i]
    rw [hpow]
    exact mul_le_mul_of_nonneg_left (hM z hzt)
      (Finset.prod_nonneg fun i _ ↦ zpow_nonneg (hr i).le _)
  have hci := seminorm_iteratedCircleIntegralAt_le 0 r (continuousOn_torus_zpow_smul hr k hAR_cont)
    p hp hbd
  have hprod_id : (2 * Real.pi)⁻¹ ^ n * ((∏ i : Fin n, 2 * Real.pi * |r i|) *
      ((∏ i : Fin n, r i ^ (k i - 1)) * M)) = (∏ i : Fin n, r i ^ k i) * M := by
    have hprod_2pi : ∏ i : Fin n, 2 * Real.pi * |r i| =
        (2 * Real.pi) ^ n * ∏ i : Fin n, r i := by
      simp_rw [fun i ↦ abs_of_pos (hr i), Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← mul_pow]
    have hprod_rk : (∏ i : Fin n, r i) * (∏ i : Fin n, r i ^ (k i - 1)) =
        ∏ i : Fin n, r i ^ k i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      nth_rw 1 [← zpow_one (r i)]
      rw [← zpow_add₀ (hr i).ne']
      congr 1; omega
    have hpi : (2 * Real.pi) ^ n ≠ 0 := by positivity
    rw [hprod_2pi]
    calc (2 * Real.pi)⁻¹ ^ n * (((2 * Real.pi) ^ n * ∏ i, r i) *
          ((∏ i, r i ^ (k i - 1)) * M))
        = ((2 * Real.pi)⁻¹ ^ n * (2 * Real.pi) ^ n) *
            (((∏ i, r i) * (∏ i, r i ^ (k i - 1))) * M) := by ring
      _ = 1 * ((∏ i, r i ^ k i) * M) := by rw [inv_pow, inv_mul_cancel₀ hpi, hprod_rk]
      _ = (∏ i, r i ^ k i) * M := one_mul _
  rw [map_smul_eq_mul, hnorm_fac, iteratedCircleIntegral_def]
  exact (mul_le_mul_of_nonneg_left hci (by positivity)).trans_eq hprod_id

/-- Continuous linear operator `G(k) ∈ L(X)` defined by `\eqref{ge}` / `\eqref{gevolt}` when `X`
is a barrelled SCLCS and `z ↦ R z x` is continuous on `torus r`. -/
def resolventKernel {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] [BarrelledSpace ℂ X] {n : ℕ}
    (r : Fin n → ℝ) (R : (Fin n → ℂ) → (X →L[ℂ] X)) (hr : ∀ i : Fin n, 0 < r i)
    (hR_cont : ∀ x : X, ContinuousOn (fun z ↦ R z x) (torus r)) (k : Fin n → ℤ) :
    X →L[ℂ] X := by
  let L : X →ₗ[ℂ] X :=
    { toFun := resolventKernelVec r R k
      map_add' := fun x y ↦ by
        have hS_eq := pi_sphere_zero_abs_eq_torus_loc hr
        rw [resolventKernelVec_apply, resolventKernelVec_apply, resolventKernelVec_apply,
          ← smul_add]
        congr 1
        rw [iteratedCircleIntegral_def, iteratedCircleIntegral_def, iteratedCircleIntegral_def,
          ← iteratedCircleIntegralAt_add 0 r (continuousOn_torus_zpow_smul hr k (hR_cont x))
            (continuousOn_torus_zpow_smul hr k (hR_cont y))]
        refine iteratedCircleIntegralAt_congr 0 r
          (continuousOn_torus_zpow_smul hr k (hR_cont (x + y))) fun z _ ↦ ?_
        simp only [map_add, smul_add]
      map_smul' := fun c x ↦ by
        have hS_eq := pi_sphere_zero_abs_eq_torus_loc hr
        rw [resolventKernelVec_apply, resolventKernelVec_apply, RingHom.id_apply, smul_comm]
        congr 1
        rw [iteratedCircleIntegral_def, iteratedCircleIntegral_def,
          ← iteratedCircleIntegralAt_const_smul c 0 r (continuousOn_torus_zpow_smul hr k
            (hR_cont x))]
        refine iteratedCircleIntegralAt_congr 0 r
          (continuousOn_torus_zpow_smul hr k (hR_cont (c • x))) fun z _ ↦ ?_
        simp only [map_smul, smul_comm c] }
  refine ⟨L, continuous_of_continuousAt_zero L ?_⟩
  rw [ContinuousAt, map_zero]
  have _ : PolynormableSpace ℂ X := LocallyConvex.polynormableSpace_complex
  rw [(PolynormableSpace.hasBasis_zero_ball ℂ X).tendsto_iff
    (PolynormableSpace.hasBasis_zero_ball ℂ X)]
  intro p hp
  let fam : torus r → Seminorm ℂ X := fun w ↦ p.comp (R w.1).toLinearMap
  have hbdd : BddAbove (Set.range fam) := by
    rw [Seminorm.bddAbove_range_iff]
    intro x
    obtain ⟨B, hB⟩ := (isCompact_torus r).bddAbove_image (hp.comp_continuousOn (hR_cont x))
    refine ⟨B, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact hB ⟨w.1, w.2, rfl⟩
  let q₀ : Seminorm ℂ X := ⨆ w : torus r, fam w
  have hq₀ : Continuous q₀ := (Seminorm.continuous_iSup fam
    (fun w ↦ hp.comp (R w.1).continuous) hbdd).congr fun x ↦ by
    rw [iSup_apply, Seminorm.iSup_apply hbdd]
  let C : NNReal := ⟨(∏ i : Fin n, r i ^ k i) + 1,
    add_nonneg (Finset.prod_nonneg fun _ _ ↦ zpow_nonneg (hr _).le _) zero_le_one⟩
  refine ⟨C • q₀, continuous_const.mul hq₀, fun x hx ↦ ?_⟩
  rw [Seminorm.mem_ball_zero] at hx ⊢
  have hM : ∀ z ∈ torus r, p (R z x) ≤ q₀ x := fun z hz ↦
    (Seminorm.le_def.1 (le_ciSup hbdd ⟨z, hz⟩) x)
  have hle := seminorm_resolventKernelVec_le hr (hR_cont x) k p hp hM
  have hC_ge : ∏ i : Fin n, r i ^ k i ≤ (C : ℝ) := le_add_of_nonneg_right zero_le_one
  calc p (L x)
      ≤ (∏ i : Fin n, r i ^ k i) * q₀ x := hle
    _ ≤ (C : ℝ) * q₀ x := mul_le_mul_of_nonneg_right hC_ge (apply_nonneg q₀ x)
    _ < 1 := hx

@[simp]
theorem resolventKernel_apply {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] [BarrelledSpace ℂ X] {n : ℕ}
    (r : Fin n → ℝ) (R : (Fin n → ℂ) → (X →L[ℂ] X)) (hr : ∀ i : Fin n, 0 < r i)
    (hR_cont : ∀ x : X, ContinuousOn (fun z ↦ R z x) (torus r)) (k : Fin n → ℤ) (x : X) :
    resolventKernel r R hr hR_cont k x = resolventKernelVec r R k x := by
  rfl

/-- Pointwise 1D Cauchy contour formula (`movesvoltw`, `L901–L902`) for `S(k) x`. -/
def resolventKernel1DVec {X : Type*} [AddCommGroup X] [Module ℂ X]
    [UniformSpace X] (r : ℝ) (R : ℂ → (X →L[ℂ] X)) (k : ℤ) (x : X) : X :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    LocallyConvex.lcsContourIntegral (fun z ↦ z ^ (k - 1) • R z x) (circleMap 0 r) 0 (2 * Real.pi)

theorem resolventKernel1DVec_apply {X : Type*} [AddCommGroup X] [Module ℂ X]
    [UniformSpace X] (r : ℝ) (R : ℂ → (X →L[ℂ] X)) (k : ℤ) (x : X) :
    resolventKernel1DVec r R k x =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        LocallyConvex.lcsContourIntegral (fun z ↦ z ^ (k - 1) • R z x)
          (circleMap 0 r) 0 (2 * Real.pi) := by
  rfl

private lemma continuousOn_sphere_zpow_smul {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [ContinuousSMul ℂ X] {r : ℝ} (hr : 0 < r) (k : ℤ) {g : ℂ → X}
    (hg : ContinuousOn g (Metric.sphere (0 : ℂ) r)) :
    ContinuousOn (fun z ↦ z ^ (k - 1) • g z) (Metric.sphere (0 : ℂ) |r|) := by
  rw [abs_of_pos hr]
  refine (continuousOn_id.zpow₀ (k - 1) fun z hz ↦ Or.inl (norm_pos_iff.1 (by
    rw [Metric.mem_sphere, dist_zero_right] at hz; exact hz ▸ hr))).fun_smul hg

/-- Seminorm bound on `resolventKernel1DVec r R k x` from a uniform sphere bound on `R · x`. -/
theorem seminorm_resolventKernel1DVec_le {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {r : ℝ} (hr : 0 < r)
    {R : ℂ → (X →L[ℂ] X)} {x : X} (hR_cont : ContinuousOn (fun z ↦ R z x) (Metric.sphere 0 r))
    (k : ℤ) (p : Seminorm ℂ X) (hp : Continuous p) {M : ℝ}
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) r, p (R z x) ≤ M) :
    p (resolventKernel1DVec r R k x) ≤ r ^ k * M := by
  have hnorm_fac : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hcont := continuousOn_sphere_zpow_smul hr k hR_cont
  have hbd : ∀ z ∈ Metric.sphere (0 : ℂ) |r|, p (z ^ (k - 1) • R z x) ≤ r ^ (k - 1) * M := by
    intro z hz
    rw [abs_of_pos hr] at hz
    have hzn : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    rw [map_smul_eq_mul, norm_zpow, hzn]
    exact mul_le_mul_of_nonneg_left (hM z hz) (zpow_nonneg hr.le _)
  have hci := LocallyConvex.seminorm_lcsContourIntegral_circleMap_le_of_seqComplete hcont p hp hbd
  rw [abs_of_pos hr] at hci
  rw [resolventKernel1DVec_apply, map_smul_eq_mul, hnorm_fac]
  calc (2 * Real.pi)⁻¹ * p _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * (r ^ (k - 1) * M)) :=
        mul_le_mul_of_nonneg_left hci (by positivity)
    _ = ((2 * Real.pi)⁻¹ * (2 * Real.pi)) * ((r ^ (1 : ℤ) * r ^ (k - 1)) * M) := by
        rw [zpow_one]; ring
    _ = r ^ k * M := by
        have hpi : 2 * Real.pi ≠ 0 := by positivity
        rw [inv_mul_cancel₀ hpi, one_mul, ← zpow_add₀ hr.ne', show (1 : ℤ) + (k - 1) = k by omega]

/-- Closed-operator domain membership and seminorm bound on
`A (resolventKernel1DVec r R k x)`. -/
theorem seminorm_applyLinearPMap_resolventKernel1DVec_le {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {A : X →ₗ.[ℂ] X}
    (hA : IsClosed (A.graph : Set (X × X))) {r : ℝ} (hr : 0 < r) {R : ℂ → (X →L[ℂ] X)}
    {x : X} (hR_cont : ContinuousOn (fun z ↦ R z x) (Metric.sphere 0 r))
    (hAR_dom : ∀ z ∈ Metric.sphere (0 : ℂ) r, R z x ∈ A.domain)
    (hAR_cont : ContinuousOn (fun z ↦ applyLinearPMap A (R z x)) (Metric.sphere 0 r))
    (k : ℤ) (p : Seminorm ℂ X) (hp : Continuous p) {M : ℝ}
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) r, p (applyLinearPMap A (R z x)) ≤ M) :
    resolventKernel1DVec r R k x ∈ A.domain ∧
      p (applyLinearPMap A (resolventKernel1DVec r R k x)) ≤ r ^ k * M := by
  let F : ℂ → X := fun z ↦ z ^ (k - 1) • R z x
  have hF_dom : ∀ z ∈ Metric.sphere (0 : ℂ) |r|, F z ∈ A.domain := fun z hz ↦
    A.domain.smul_mem _ (hAR_dom z (abs_of_pos hr ▸ hz))
  have hF_cont : ContinuousOn F (Metric.sphere (0 : ℂ) |r|) :=
    continuousOn_sphere_zpow_smul hr k hR_cont
  have hAF_eq : ∀ z ∈ Metric.sphere (0 : ℂ) |r|,
      applyLinearPMap A (F z) = z ^ (k - 1) • applyLinearPMap A (R z x) := fun z hz ↦ by
    have hzd := hAR_dom z (abs_of_pos hr ▸ hz)
    rw [applyLinearPMap_of_mem (hF_dom z hz), applyLinearPMap_of_mem hzd]
    exact A.map_smul _ ⟨R z x, hzd⟩
  have hAF_cont : ContinuousOn (fun z ↦ applyLinearPMap A (F z)) (Metric.sphere (0 : ℂ) |r|) :=
    (continuousOn_sphere_zpow_smul hr k hAR_cont).congr hAF_eq
  obtain ⟨hI_dom, hI_eq⟩ := applyLinearPMap_lcsContourIntegral_circleMap_of_isClosed hA 0 r
    hF_dom hF_cont hAF_cont
  have hK_dom : resolventKernel1DVec r R k x ∈ A.domain := A.domain.smul_mem _ hI_dom
  refine ⟨hK_dom, ?_⟩
  have hcomm : applyLinearPMap A (resolventKernel1DVec r R k x) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • LocallyConvex.lcsContourIntegral
        (fun z ↦ z ^ (k - 1) • applyLinearPMap A (R z x)) (circleMap 0 r) 0 (2 * Real.pi) := by
    have hsub : (⟨resolventKernel1DVec r R k x, hK_dom⟩ : A.domain) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          ⟨LocallyConvex.lcsContourIntegral F (circleMap 0 r) 0 (2 * Real.pi), hI_dom⟩ :=
      Subtype.ext (resolventKernel1DVec_apply r R k x)
    rw [applyLinearPMap_of_mem hK_dom, hsub, A.map_smul, ← applyLinearPMap_of_mem hI_dom, hI_eq]
    congr 1
    refine LocallyConvex.lcsContourIntegral_congr_of_seqComplete
      (LocallyConvex.isPiecewiseC1On_circleMap 0 r)
      (hAF_cont.mono fun _ ⟨θ, _, hθ⟩ ↦ hθ ▸ circleMap_mem_sphere' 0 r θ) fun z hz ↦ ?_
    obtain ⟨θ, _, rfl⟩ := hz
    exact hAF_eq _ (circleMap_mem_sphere' 0 r θ)
  rw [hcomm]
  have hnorm_fac : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hbd : ∀ z ∈ Metric.sphere (0 : ℂ) |r|,
      p (z ^ (k - 1) • applyLinearPMap A (R z x)) ≤ r ^ (k - 1) * M := by
    intro z hz
    rw [abs_of_pos hr] at hz
    have hzn : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    rw [map_smul_eq_mul, norm_zpow, hzn]
    exact mul_le_mul_of_nonneg_left (hM z hz) (zpow_nonneg hr.le _)
  have hci := LocallyConvex.seminorm_lcsContourIntegral_circleMap_le_of_seqComplete
    (continuousOn_sphere_zpow_smul hr k hAR_cont) p hp hbd
  rw [abs_of_pos hr] at hci
  rw [map_smul_eq_mul, hnorm_fac]
  calc (2 * Real.pi)⁻¹ * p _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * (r ^ (k - 1) * M)) :=
        mul_le_mul_of_nonneg_left hci (by positivity)
    _ = ((2 * Real.pi)⁻¹ * (2 * Real.pi)) * ((r ^ (1 : ℤ) * r ^ (k - 1)) * M) := by
        rw [zpow_one]; ring
    _ = r ^ k * M := by
        have hpi : 2 * Real.pi ≠ 0 := by positivity
        rw [inv_mul_cancel₀ hpi, one_mul, ← zpow_add₀ hr.ne', show (1 : ℤ) + (k - 1) = k by omega]

/-- Continuous linear operator `S(k) ∈ L(X)` given by the 1D Cauchy resolvent integral
(`movesvoltw`, `L901–L902`). -/
def resolventKernel1D {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] [BarrelledSpace ℂ X]
    (r : ℝ) (R : ℂ → (X →L[ℂ] X)) (hr : 0 < r)
    (hR_cont : ∀ x : X, ContinuousOn (fun z ↦ R z x) (Metric.sphere 0 r)) (k : ℤ) :
    X →L[ℂ] X := by
  have himg : circleMap 0 r '' Set.uIcc 0 (2 * Real.pi) ⊆ Metric.sphere (0 : ℂ) |r| := by
    rintro _ ⟨θ, _, rfl⟩; exact circleMap_mem_sphere' 0 r θ
  let L : X →ₗ[ℂ] X :=
    { toFun := resolventKernel1DVec r R k
      map_add' := fun x y ↦ by
        rw [resolventKernel1DVec_apply, resolventKernel1DVec_apply, resolventKernel1DVec_apply,
          ← smul_add]
        congr 1
        rw [← LocallyConvex.lcsContourIntegral_add_of_seqComplete
          (LocallyConvex.isPiecewiseC1On_circleMap 0 r)
          ((continuousOn_sphere_zpow_smul hr k (hR_cont x)).mono himg)
          ((continuousOn_sphere_zpow_smul hr k (hR_cont y)).mono himg)]
        refine LocallyConvex.lcsContourIntegral_congr_of_seqComplete
          (LocallyConvex.isPiecewiseC1On_circleMap 0 r)
          ((continuousOn_sphere_zpow_smul hr k (hR_cont (x + y))).mono himg) fun z _ ↦ ?_
        simp only [map_add, smul_add]
      map_smul' := fun c x ↦ by
        rw [resolventKernel1DVec_apply, resolventKernel1DVec_apply, RingHom.id_apply, smul_comm]
        congr 1
        rw [← LocallyConvex.lcsContourIntegral_const_smul_of_seqComplete c
          (LocallyConvex.isPiecewiseC1On_circleMap 0 r)
          ((continuousOn_sphere_zpow_smul hr k (hR_cont x)).mono himg)]
        refine LocallyConvex.lcsContourIntegral_congr_of_seqComplete
          (LocallyConvex.isPiecewiseC1On_circleMap 0 r)
          ((continuousOn_sphere_zpow_smul hr k (hR_cont (c • x))).mono himg) fun z _ ↦ ?_
        simp only [map_smul, smul_comm c] }
  refine ⟨L, continuous_of_continuousAt_zero L ?_⟩
  rw [ContinuousAt, map_zero]
  have _ : PolynormableSpace ℂ X := LocallyConvex.polynormableSpace_complex
  rw [(PolynormableSpace.hasBasis_zero_ball ℂ X).tendsto_iff
    (PolynormableSpace.hasBasis_zero_ball ℂ X)]
  intro p hp
  let fam : Metric.sphere (0 : ℂ) r → Seminorm ℂ X := fun w ↦ p.comp (R w.1).toLinearMap
  have hbdd : BddAbove (Set.range fam) := by
    rw [Seminorm.bddAbove_range_iff]
    intro x
    obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) r).bddAbove_image
      (hp.comp_continuousOn (hR_cont x))
    refine ⟨B, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact hB ⟨w.1, w.2, rfl⟩
  let q₀ : Seminorm ℂ X := ⨆ w : Metric.sphere (0 : ℂ) r, fam w
  have hq₀ : Continuous q₀ := (Seminorm.continuous_iSup fam
    (fun w ↦ hp.comp (R w.1).continuous) hbdd).congr fun x ↦ by
    rw [iSup_apply, Seminorm.iSup_apply hbdd]
  let C : NNReal := ⟨r ^ k + 1, add_nonneg (zpow_nonneg hr.le _) zero_le_one⟩
  refine ⟨C • q₀, continuous_const.mul hq₀, fun x hx ↦ ?_⟩
  rw [Seminorm.mem_ball_zero] at hx ⊢
  have hM : ∀ z ∈ Metric.sphere (0 : ℂ) r, p (R z x) ≤ q₀ x := fun z hz ↦
    Seminorm.le_def.1 (le_ciSup hbdd ⟨z, hz⟩) x
  have hle := seminorm_resolventKernel1DVec_le hr (hR_cont x) k p hp hM
  have hC_ge : r ^ k ≤ (C : ℝ) := le_add_of_nonneg_right zero_le_one
  calc p (L x)
      ≤ r ^ k * q₀ x := hle
    _ ≤ (C : ℝ) * q₀ x := mul_le_mul_of_nonneg_right hC_ge (apply_nonneg q₀ x)
    _ < 1 := hx

@[simp]
theorem resolventKernel1D_apply {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] [BarrelledSpace ℂ X]
    (r : ℝ) (R : ℂ → (X →L[ℂ] X)) (hr : 0 < r)
    (hR_cont : ∀ x : X, ContinuousOn (fun z ↦ R z x) (Metric.sphere 0 r)) (k : ℤ) (x : X) :
    resolventKernel1D r R hr hR_cont k x = resolventKernel1DVec r R k x := by
  rfl

end OperatorConvolutionAndKernels

section OperatorConvolutionTransforms

/-- Post-composing a vector sequence with `C : X →L[ℂ] X` preserves `HasZTransformOn`. -/
theorem hasZTransformOn_clm_comp {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} {D : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)} {f : (Fin n → ℤ) → X}
    (C : X →L[ℂ] X) (hf : HasZTransformOn D Ω f) :
    HasZTransformOn D Ω (fun k ↦ C (f k)) := by
  have hf' := (hasZTransformOn_def D Ω f).1 hf
  refine (hasZTransformOn_def D Ω _).2 ⟨hf'.1, hf'.2.1, fun z hz ↦ ?_⟩
  have hfz := (hasZTransformAt_def D f z).1 (hf'.2.2 z hz)
  refine (hasZTransformAt_def D _ z).2 ⟨hfz.1, fun p hp ↦ ?_⟩
  exact (hfz.2 (p.comp C.toLinearMap) (hp.comp C.continuous)).congr fun _ ↦ rfl

/-- Post-composition with `C : X →L[ℂ] X` commutes with `zTransform`. -/
theorem zTransform_clm_comp {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {n : ℕ} {D : Set (Fin n → ℤ)}
    {Ω : Set (Fin n → ℂ)} {f : (Fin n → ℤ) → X} (C : X →L[ℂ] X)
    (hf : HasZTransformOn D Ω f) {z : Fin n → ℂ} (hz : z ∈ Ω) :
    zTransform D (fun k ↦ C (f k)) z = C (zTransform D f z) := by
  have hsum := (((hasZTransformOn_def D Ω f).1 hf).2.2 z hz).summable
  rw [zTransform_apply, zTransform_apply, ← (hsum.hasSum.map C C.continuous).tsum_eq]
  exact tsum_congr fun k ↦ (map_smul C _ _).symm

/-- Pointwise evaluation of a `L(X)`-valued sequence at `x : X` preserves `HasZTransformAt`. -/
theorem hasZTransformAt_eval_of_clm {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] {n : ℕ} {D' : Set (Fin n → ℤ)}
    {G : (Fin n → ℤ) → (X →L[ℂ] X)} {z : Fin n → ℂ} (hG : HasZTransformAt D' G z) (x : X) :
    HasZTransformAt D' (fun k ↦ G k x) z := by
  have hG' := (hasZTransformAt_def D' G z).1 hG
  refine (hasZTransformAt_def D' _ z).2 ⟨hG'.1, fun p hp ↦ ?_⟩
  let ev : (X →L[ℂ] X) →L[ℂ] X := ContinuousLinearMap.applyₗ X (RingHom.id ℂ) x
  exact (hG'.2 (p.comp ev.toLinearMap) (hp.comp ev.continuous)).congr fun _ ↦ rfl

/-- Pointwise evaluation of a `L(X)`-valued sequence at `x : X` preserves `HasZTransformOn`. -/
theorem hasZTransformOn_eval_of_clm {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] {n : ℕ} {D' : Set (Fin n → ℤ)}
    {Ω : Set (Fin n → ℂ)} {G : (Fin n → ℤ) → (X →L[ℂ] X)} (hG : HasZTransformOn D' Ω G)
    (x : X) :
    HasZTransformOn D' Ω (fun k ↦ G k x) :=
  let hG' := (hasZTransformOn_def D' Ω G).1 hG
  (hasZTransformOn_def D' Ω _).2 ⟨hG'.1, hG'.2.1, fun z hz ↦
    hasZTransformAt_eval_of_clm (hG'.2.2 z hz) x⟩

/-- In a barrelled SCLCS, `(zTransform D' G z) x = zTransform D' (fun k ↦ G k x) z`. -/
theorem zTransform_eval_of_clm {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] [BarrelledSpace ℂ X] {n : ℕ}
    {D' : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)} {G : (Fin n → ℤ) → (X →L[ℂ] X)}
    (hG : HasZTransformOn D' Ω G) {z : Fin n → ℂ} (hz : z ∈ Ω) (x : X) :
    zTransform D' G z x = zTransform D' (fun k ↦ G k x) z := by
  have _ : ContinuousConstSMul ℝ X := ⟨fun c ↦
    (continuous_const_smul (c • (1 : ℂ) : ℂ)).congr fun y ↦ by rw [smul_assoc, one_smul]⟩
  have _ : LocallyConvexSpace ℝ (X →L[ℂ] X) := locallyConvexSpace_clm
  have _ : SeqCompleteSpace (X →L[ℂ] X) := seqCompleteSpace_clm_of_barrelled
  have hsum : Summable fun k : D' ↦ mvZPow z (-k.1) • G k.1 :=
    (((hasZTransformOn_def D' Ω G).1 hG).2.2 z hz).summable
  let ev : (X →L[ℂ] X) →L[ℂ] X := ContinuousLinearMap.applyₗ X (RingHom.id ℂ) x
  rw [zTransform_apply, zTransform_apply]
  change ev (∑' k : D', mvZPow z (-k.1) • G k.1) = ∑' k : D', mvZPow z (-k.1) • G k.1 x
  rw [← (hsum.hasSum.map ev ev.continuous).tsum_eq]
  exact tsum_congr fun _ ↦ rfl

/-- Joint barrelled operator-vector seminorm summability for `G : ℤⁿ → L(X)` and `f : ℤⁿ → X`.
-/
theorem joint_summable_op_of_hasZTransform {X : Type*} [AddCommGroup X] [Module ℂ X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X] [BarrelledSpace ℂ X] {n : ℕ}
    {D' D'' : Set (Fin n → ℤ)} {G : (Fin n → ℤ) → (X →L[ℂ] X)} {f : (Fin n → ℤ) → X}
    {z : Fin n → ℂ} (hG : HasZTransformAt D' G z) (hf : HasZTransformAt D'' f z)
    (p : Seminorm ℂ X) (hp : Continuous p) :
    Summable fun kl : D' × D'' ↦ p (G kl.1.1 (f kl.2.1)) * mvNormZPow z (-(kl.1.1 + kl.2.1)) := by
  have hG' := (hasZTransformAt_def D' G z).1 hG
  have hf' := (hasZTransformAt_def D'' f z).1 hf
  let fam : Finset D' → Seminorm ℂ X := fun S ↦
    ∑ k ∈ S, (mvNormZPow z (-k.1)).toNNReal • p.comp (G k.1).toLinearMap
  have hfam_cont : ∀ S : Finset D', Continuous (fam S) := fun S ↦
    Seminorm.continuous_finsetSum fun k _ ↦ continuous_const.mul (hp.comp (G k.1).continuous)
  have hbdd : BddAbove (Set.range fam) := by
    rw [Seminorm.bddAbove_range_iff]
    intro x
    have hs := ((hasZTransformAt_def D' _ z).1 (hasZTransformAt_eval_of_clm hG x)).2 p hp
    refine ⟨∑' k : D', p (G k.1 x) * mvNormZPow z (-k.1), ?_⟩
    rintro _ ⟨S, rfl⟩
    simp only [fam, sum_apply, smul_apply, NNReal.smul_def, Real.coe_toNNReal',
      Seminorm.comp_apply, ContinuousLinearMap.coe_coe, max_eq_left (mvNormZPow_nonneg _ _),
      smul_eq_mul]
    calc ∑ k ∈ S, mvNormZPow z (-k.1) * p (G k.1 x)
        = ∑ k ∈ S, p (G k.1 x) * mvNormZPow z (-k.1) :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ ∑' k : D', p (G k.1 x) * mvNormZPow z (-k.1) :=
          hs.sum_le_tsum S fun _ _ ↦ mul_nonneg (apply_nonneg p _) (mvNormZPow_nonneg _ _)
  let q : Seminorm ℂ X := ⨆ S : Finset D', fam S
  have hq_cont : Continuous q := (Seminorm.continuous_iSup fam hfam_cont hbdd).congr fun x ↦ by
    rw [iSup_apply, Seminorm.iSup_apply hbdd]
  have hq_sum : Summable fun l : D'' ↦ q (f l.1) * mvNormZPow z (-l.1) := hf'.2 q hq_cont
  let g : D' × D'' → ℝ := fun kl ↦ p (G kl.1.1 (f kl.2.1)) * mvNormZPow z (-(kl.1.1 + kl.2.1))
  have hg_nn : 0 ≤ g := fun _ ↦ mul_nonneg (apply_nonneg p _) (mvNormZPow_nonneg _ _)
  let e : D' × D'' ≃ D'' × D' := Equiv.prodComm D' D''
  rw [← e.symm.summable_iff]
  have hg_swap_nn : 0 ≤ g ∘ e.symm := fun _ ↦ hg_nn _
  rw [summable_prod_of_nonneg hg_swap_nn]
  have hcol : ∀ l : D'', Summable fun k : D' ↦ (g ∘ e.symm) (l, k) := fun l ↦ by
    have hkl := ((hasZTransformAt_def D' _ z).1 (hasZTransformAt_eval_of_clm hG (f l.1))).2 p hp
    refine (hkl.mul_right (mvNormZPow z (-l.1))).congr fun k ↦ ?_
    dsimp only [Function.comp_apply, e, Equiv.coe_fn_symm_mk, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Prod.swap_prod_mk, g]
    rw [neg_add, mvNormZPow_add (hG'.1 k.1 k.2) (hf'.1 l.1 l.2), mul_assoc]
  refine ⟨hcol, Summable.of_nonneg_of_le (fun l ↦ tsum_nonneg fun k ↦ hg_swap_nn (l, k))
    (fun l ↦ ?_) hq_sum⟩
  have hcol_le : ∀ S : Finset D',
      ∑ k ∈ S, (g ∘ e.symm) (l, k) ≤ q (f l.1) * mvNormZPow z (-l.1) := fun S ↦ by
    have hsum_eq : ∑ k ∈ S, (g ∘ e.symm) (l, k) = fam S (f l.1) * mvNormZPow z (-l.1) := by
      simp only [fam, sum_apply, smul_apply, NNReal.smul_def, Real.coe_toNNReal',
        Seminorm.comp_apply, ContinuousLinearMap.coe_coe, max_eq_left (mvNormZPow_nonneg _ _),
        smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [Function.comp_apply, e, Equiv.coe_fn_symm_mk, Equiv.prodComm_symm,
        Equiv.prodComm_apply, Prod.swap_prod_mk, g]
      rw [neg_add, mvNormZPow_add (hG'.1 k.1 k.2) (hf'.1 l.1 l.2)]
      ring
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_right (Seminorm.le_def.1 (le_ciSup hbdd S) (f l.1))
      (mvNormZPow_nonneg _ _)
  exact (hcol l).tsum_le_of_sum_le hcol_le

private def opProdEquiv {n : ℕ} (D' D'' : Set (Fin n → ℤ)) :
    D' × D'' ≃ Σ m : ↑(D' + D''), {l : Fin n → ℤ // l ∈ D'' ∧ m.1 - l ∈ D'} where
  toFun p := ⟨⟨p.1.1 + p.2.1, p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩,
    ⟨p.2.1, p.2.2, by simpa only [add_sub_cancel_right] using p.1.2⟩⟩
  invFun q := (⟨q.1.1 - q.2.1, q.2.2.2⟩, ⟨q.2.1, q.2.2.1⟩)
  left_inv p := Prod.ext (Subtype.ext (add_sub_cancel_right p.1.1 p.2.1)) (Subtype.ext rfl)
  right_inv q := by
    rcases q with ⟨⟨m, hm⟩, ⟨l, hl⟩⟩
    exact Sigma.ext (Subtype.ext (sub_add_cancel m l))
      ((Subtype.heq_iff_coe_eq fun _ ↦ by dsimp only; rw [sub_add_cancel]).2 rfl)

private lemma opProd_summable_of_hasZTransform {X : Type*} [AddCommGroup X] [Module ℂ X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X] [BarrelledSpace ℂ X] {n : ℕ}
    {D' D'' : Set (Fin n → ℤ)} {G : (Fin n → ℤ) → (X →L[ℂ] X)} {f : (Fin n → ℤ) → X}
    {z : Fin n → ℂ} (hG : HasZTransformAt D' G z) (hf : HasZTransformAt D'' f z)
    (p : Seminorm ℂ X) (hp : Continuous p) :
    Summable fun q : Σ m : ↑(D' + D''), {l : Fin n → ℤ // l ∈ D'' ∧ m.1 - l ∈ D'} ↦
      p (G (q.1.1 - q.2.1) (f q.2.1)) * mvNormZPow z (-q.1.1) := by
  refine ((opProdEquiv D' D'').symm.summable_iff.2
    (joint_summable_op_of_hasZTransform hG hf p hp)).congr fun q ↦ ?_
  dsimp only [Function.comp_apply, opProdEquiv, Equiv.coe_fn_symm_mk]
  rw [sub_add_cancel]

private lemma mvNormZPow_ne_zero_of_forall_op {n : ℕ} {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0)
    (k : Fin n → ℤ) : mvNormZPow z k ≠ 0 := by
  rw [mvNormZPow_def]
  exact Finset.prod_ne_zero_iff.2 fun i _ ↦ zpow_ne_zero _ (norm_ne_zero_iff.2 (hz i))

private lemma hasOpDiscreteConvAt_of_mvNormZPow_ne_zero {X : Type*} [AddCommGroup X] [Module ℂ X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X] [BarrelledSpace ℂ X] {n : ℕ}
    {D' D'' : Set (Fin n → ℤ)} {G : (Fin n → ℤ) → (X →L[ℂ] X)} {f : (Fin n → ℤ) → X}
    {z : Fin n → ℂ} (hG : HasZTransformAt D' G z) (hf : HasZTransformAt D'' f z)
    {m : Fin n → ℤ} (hm : m ∈ D' + D'') (hnz : mvNormZPow z (-m) ≠ 0) :
    ∀ p : Seminorm ℂ X, Continuous p →
      Summable fun l : {l : Fin n → ℤ // l ∈ D'' ∧ m - l ∈ D'} ↦ p (G (m - l.1) (f l.1)) :=
  fun p hp ↦ (((opProd_summable_of_hasZTransform hG hf p hp).sigma_factor ⟨m, hm⟩).mul_right
    (mvNormZPow z (-m))⁻¹).congr fun l ↦ by
      dsimp only
      rw [mul_assoc, mul_inv_cancel₀ hnz, mul_one]

/-- Pointwise convergence of `opDiscreteConv D' D'' G f` at `m ∈ D' + D''` when `z ∈ Ω` has all
coordinates nonzero. -/
theorem hasOpDiscreteConv_of_hasZTransform {X : Type*} [AddCommGroup X] [Module ℂ X]
    [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X] [BarrelledSpace ℂ X] {n : ℕ}
    {D' D'' : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)} {G : (Fin n → ℤ) → (X →L[ℂ] X)}
    {f : (Fin n → ℤ) → X} (hG : HasZTransformOn D' Ω G) (hf : HasZTransformOn D'' Ω f)
    (hΩ0 : ∃ z ∈ Ω, ∀ i : Fin n, z i ≠ 0) :
    ∀ m ∈ D' + D'', ∀ p : Seminorm ℂ X, Continuous p →
      Summable fun l : {l : Fin n → ℤ // l ∈ D'' ∧ m - l ∈ D'} ↦ p (G (m - l.1) (f l.1)) := by
  obtain ⟨z, hz, hzi⟩ := hΩ0
  exact fun m hm ↦ hasOpDiscreteConvAt_of_mvNormZPow_ne_zero
    (((hasZTransformOn_def D' Ω G).1 hG).2.2 z hz)
    (((hasZTransformOn_def D'' Ω f).1 hf).2.2 z hz) hm (mvNormZPow_ne_zero_of_forall_op hzi (-m))

/-- Well-definedness of the multidimensional $Z$-transform of `opDiscreteConv D' D'' G f` on
`D' + D''` in `Ω` in a barrelled SCLCS. -/
theorem hasZTransformOn_opDiscreteConv {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [SeqCompleteSpace X] [BarrelledSpace ℂ X] {n : ℕ}
    {D' D'' : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)} {G : (Fin n → ℤ) → (X →L[ℂ] X)}
    {f : (Fin n → ℤ) → X} (hG : HasZTransformOn D' Ω G) (hf : HasZTransformOn D'' Ω f) :
    HasZTransformOn (D' + D'') Ω (opDiscreteConv D' D'' G f) := by
  have hG' := (hasZTransformOn_def D' Ω G).1 hG
  have hf' := (hasZTransformOn_def D'' Ω f).1 hf
  refine (hasZTransformOn_def _ _ _).2 ⟨hG'.1.add hf'.1, hG'.2.1, fun z hz ↦ ?_⟩
  have hGz := (hasZTransformAt_def D' G z).1 (hG'.2.2 z hz)
  have hfz := (hasZTransformAt_def D'' f z).1 (hf'.2.2 z hz)
  refine (hasZTransformAt_def _ _ z).2 ⟨?_, fun p hp ↦ ?_⟩
  · rintro m ⟨k, hk, l, hl, rfl⟩
    simpa only [← neg_add] using (hGz.1 k hk).add (hfz.1 l hl)
  · refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (apply_nonneg p _) (mvNormZPow_nonneg _ _))
      (fun m ↦ ?_) (opProd_summable_of_hasZTransform (hG'.2.2 z hz) (hf'.2.2 z hz) p hp).sigma
    by_cases hnz : mvNormZPow z (-m.1) = 0
    · rw [hnz, mul_zero]
      exact tsum_nonneg fun _ ↦ mul_nonneg (apply_nonneg p _) (mvNormZPow_nonneg _ _)
    · have hc := hasOpDiscreteConvAt_of_mvNormZPow_ne_zero (hG'.2.2 z hz) (hf'.2.2 z hz)
        m.2 hnz p hp
      have hvec : Summable fun l : {l : Fin n → ℤ // l ∈ D'' ∧ m.1 - l ∈ D'} ↦
          G (m.1 - l.1) (f l.1) :=
        LocallyConvex.summable_of_countable_of_continuous_seminorm
          (hasOpDiscreteConvAt_of_mvNormZPow_ne_zero (hG'.2.2 z hz) (hf'.2.2 z hz) m.2 hnz)
      have hle : p (opDiscreteConv D' D'' G f m.1) ≤
          ∑' l : {l : Fin n → ℤ // l ∈ D'' ∧ m.1 - l ∈ D'}, p (G (m.1 - l.1) (f l.1)) := by
        rw [opDiscreteConv_apply]
        refine le_of_tendsto (hp.continuousAt.tendsto.comp hvec.hasSum)
          (Eventually.of_forall fun s ↦ ?_)
        exact (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) s _).trans
          (hc.sum_le_tsum s fun _ _ ↦ apply_nonneg p _)
      exact (mul_le_mul_of_nonneg_right hle (mvNormZPow_nonneg _ _)).trans_eq tsum_mul_right.symm

/-- Operator-vector multidimensional $Z$-transform convolution theorem in a barrelled SCLCS. -/
theorem zTransform_opDiscreteConv {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] [BarrelledSpace ℂ X] {n : ℕ}
    {D' D'' : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)} {G : (Fin n → ℤ) → (X →L[ℂ] X)}
    {f : (Fin n → ℤ) → X} (hG : HasZTransformOn D' Ω G) (hf : HasZTransformOn D'' Ω f)
    {z : Fin n → ℂ} (hz : z ∈ Ω) :
    zTransform (D' + D'') (opDiscreteConv D' D'' G f) z =
      zTransform D' (fun k ↦ G k (zTransform D'' f z)) z := by
  have hGz := ((hasZTransformOn_def D' Ω G).1 hG).2.2 z hz
  have hfz := ((hasZTransformOn_def D'' Ω f).1 hf).2.2 z hz
  have hGz' := (hasZTransformAt_def D' G z).1 hGz
  have hfz' := (hasZTransformAt_def D'' f z).1 hfz
  let F : D' × D'' → X := fun kl ↦ mvZPow z (-kl.1.1) • (mvZPow z (-kl.2.1) • G kl.1.1 (f kl.2.1))
  have hF_norm : ∀ p : Seminorm ℂ X, Continuous p → Summable fun kl : D' × D'' ↦ p (F kl) :=
    fun p hp ↦ (joint_summable_op_of_hasZTransform hGz hfz p hp).congr fun kl ↦ by
      dsimp only [F]
      rw [map_smul_eq_mul, map_smul_eq_mul, norm_mvZPow, norm_mvZPow, neg_add,
        mvNormZPow_add (hGz'.1 kl.1.1 kl.1.2) (hfz'.1 kl.2.1 kl.2.2)]
      ring
  have hF_sum : Summable F := LocallyConvex.summable_of_countable_of_continuous_seminorm hF_norm
  have hrow : ∀ k : D', Summable fun l : D'' ↦ F (k, l) := fun k ↦ by
    have hGk : Summable fun l : D'' ↦ (G k.1) (mvZPow z (-l.1) • f l.1) :=
      (hfz.summable.hasSum.map (G k.1) (G k.1).continuous).summable
    exact (hGk.hasSum.const_smul (mvZPow z (-k.1))).summable.congr fun l ↦ by
      dsimp [F]; rw [map_smul]
  have hLHS : ∑' kl : D' × D'', F kl = zTransform D' (fun k ↦ G k (zTransform D'' f z)) z := by
    rw [hF_sum.tsum_prod' hrow, zTransform_apply]
    refine tsum_congr fun k ↦ ?_
    have hGk : Summable fun l : D'' ↦ (G k.1) (mvZPow z (-l.1) • f l.1) :=
      (hfz.summable.hasSum.map (G k.1) (G k.1).continuous).summable
    have h1 : (∑' l : D'', F (k, l)) =
        mvZPow z (-k.1) • ∑' l : D'', (G k.1) (mvZPow z (-l.1) • f l.1) := by
      rw [← (hGk.hasSum.const_smul (mvZPow z (-k.1))).tsum_eq]
      exact tsum_congr fun l ↦ by dsimp [F]; rw [map_smul]
    rw [h1, zTransform_apply, ← (hfz.summable.hasSum.map (G k.1) (G k.1).continuous).tsum_eq]
    rfl
  let e := opProdEquiv D' D''
  have hF_sig : Summable fun q : Σ m : ↑(D' + D''), {l : Fin n → ℤ // l ∈ D'' ∧ m.1 - l ∈ D'} ↦
      F (e.symm q) := e.symm.summable_iff.2 hF_sum
  have hcol : ∀ m : ↑(D' + D''), Summable fun l : {l : Fin n → ℤ // l ∈ D'' ∧ m.1 - l ∈ D'} ↦
      F (e.symm ⟨m, l⟩) := fun m ↦
    LocallyConvex.summable_of_countable_of_continuous_seminorm fun p hp ↦
      (e.symm.summable_iff.2 (hF_norm p hp)).sigma_factor m
  have hRHS : ∑' kl : D' × D'', F kl = zTransform (D' + D'') (opDiscreteConv D' D'' G f) z := by
    rw [← e.symm.tsum_eq F, hF_sig.tsum_sigma' hcol, zTransform_apply]
    refine tsum_congr fun m ↦ ?_
    have hrew : (fun l : {l : Fin n → ℤ // l ∈ D'' ∧ m.1 - l ∈ D'} ↦ F (e.symm ⟨m, l⟩)) =
        fun l ↦ mvZPow z (-m.1) • G (m.1 - l.1) (f l.1) := funext fun l ↦ by
      dsimp only [F, e, opProdEquiv, Equiv.coe_fn_symm_mk]
      rw [smul_smul, ← mvZPow_add (hGz'.1 (m.1 - l.1) l.2.2) (hfz'.1 l.1 l.2.1),
        show -(m.1 - l.1) + -l.1 = -m.1 from funext fun i ↦ by
          simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply]; ring]
    rw [hrew]
    by_cases hnz : mvZPow z (-m.1) = 0
    · simp [hnz]
    · have hvec : Summable fun l : {l : Fin n → ℤ // l ∈ D'' ∧ m.1 - l ∈ D'} ↦
          G (m.1 - l.1) (f l.1) :=
        LocallyConvex.summable_of_countable_of_continuous_seminorm
          (hasOpDiscreteConvAt_of_mvNormZPow_ne_zero hGz hfz m.2
            (by rw [← norm_mvZPow]; exact norm_ne_zero_iff.2 hnz))
      rw [(hvec.hasSum.const_smul (mvZPow z (-m.1))).tsum_eq, opDiscreteConv_apply]
  exact hRHS.symm.trans hLHS

/-- Post-composing a 1D vector sequence with `C : X →L[ℂ] X` preserves `HasZTransform1DOn`. -/
theorem hasZTransform1DOn_clm_comp {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {D : Set ℤ} {Ω : Set ℂ} {f : ℤ → X} (C : X →L[ℂ] X) (hf : HasZTransform1DOn D Ω f) :
    HasZTransform1DOn D Ω (fun k ↦ C (f k)) := by
  rw [hasZTransform1DOn_iff_mv] at hf ⊢
  exact hasZTransformOn_clm_comp C hf

/-- Post-composition with `C : X →L[ℂ] X` commutes with `zTransform1D`. -/
theorem zTransform1D_clm_comp {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {D : Set ℤ} {Ω : Set ℂ}
    {f : ℤ → X} (C : X →L[ℂ] X) (hf : HasZTransform1DOn D Ω f) {z : ℂ} (hz : z ∈ Ω) :
    zTransform1D D (fun k ↦ C (f k)) z = C (zTransform1D D f z) := by
  rw [zTransform1D_eq_zTransform, zTransform1D_eq_zTransform]
  exact zTransform_clm_comp C ((hasZTransform1DOn_iff_mv D Ω f).1 hf) hz

/-- Pointwise evaluation of a 1D `L(X)`-valued sequence at `x : X` preserves `HasZTransform1DOn`.
-/
theorem hasZTransform1DOn_eval_of_clm {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] {D' : Set ℤ}
    {Ω : Set ℂ} {G : ℤ → (X →L[ℂ] X)} (hG : HasZTransform1DOn D' Ω G) (x : X) :
    HasZTransform1DOn D' Ω (fun k ↦ G k x) := by
  rw [hasZTransform1DOn_iff_mv] at hG ⊢
  exact hasZTransformOn_eval_of_clm hG x

/-- In a barrelled SCLCS, `(zTransform1D D' G z) x = zTransform1D D' (fun k ↦ G k x) z`. -/
theorem zTransform1D_eval_of_clm {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] [BarrelledSpace ℂ X] {D' : Set ℤ}
    {Ω : Set ℂ} {G : ℤ → (X →L[ℂ] X)} (hG : HasZTransform1DOn D' Ω G) {z : ℂ} (hz : z ∈ Ω)
    (x : X) :
    zTransform1D D' G z x = zTransform1D D' (fun k ↦ G k x) z := by
  rw [zTransform1D_eq_zTransform, zTransform1D_eq_zTransform]
  exact zTransform_eval_of_clm ((hasZTransform1DOn_iff_mv D' Ω G).1 hG) hz x

private lemma preimage_fin1_add (D' D'' : Set ℤ) :
    (fun k : Fin 1 → ℤ ↦ k 0) ⁻¹' (D' + D'') =
      (fun k : Fin 1 → ℤ ↦ k 0) ⁻¹' D' + (fun k : Fin 1 → ℤ ↦ k 0) ⁻¹' D'' := by
  ext k
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨fun _ ↦ a, ha, fun _ ↦ b, hb, funext fun i ↦ by rw [Subsingleton.elim i 0]; exact hab⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a 0, ha, b 0, hb, rfl⟩

private lemma opDiscreteConv1D_eq_mv {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (D' D'' : Set ℤ) (G : ℤ → (X →L[ℂ] X)) (f : ℤ → X) (k : Fin 1 → ℤ) :
    opDiscreteConv1D D' D'' G f (k 0) =
      opDiscreteConv ((fun m : Fin 1 → ℤ ↦ m 0) ⁻¹' D') ((fun m : Fin 1 → ℤ ↦ m 0) ⁻¹' D'')
        (fun m ↦ G (m 0)) (fun m ↦ f (m 0)) k := by
  let e : {l : Fin 1 → ℤ // l ∈ (fun m : Fin 1 → ℤ ↦ m 0) ⁻¹' D'' ∧
      k - l ∈ (fun m : Fin 1 → ℤ ↦ m 0) ⁻¹' D'} ≃ {l : ℤ // l ∈ D'' ∧ k 0 - l ∈ D'} :=
    { toFun := fun l ↦ ⟨l.1 0, l.2⟩
      invFun := fun l ↦ ⟨fun _ ↦ l.1, l.2⟩
      left_inv := fun l ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
      right_inv := fun _ ↦ rfl }
  rw [opDiscreteConv1D_apply, opDiscreteConv_apply, ← e.tsum_eq]
  rfl

/-- Well-definedness of the 1D $Z$-transform of `opDiscreteConv1D D' D'' G f` on `D' + D''` in `Ω`
in a barrelled SCLCS. -/
theorem hasZTransform1DOn_opDiscreteConv1D {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [SeqCompleteSpace X] [BarrelledSpace ℂ X] {D' D'' : Set ℤ}
    {Ω : Set ℂ} {G : ℤ → (X →L[ℂ] X)} {f : ℤ → X} (hG : HasZTransform1DOn D' Ω G)
    (hf : HasZTransform1DOn D'' Ω f) :
    HasZTransform1DOn (D' + D'') Ω (opDiscreteConv1D D' D'' G f) := by
  rw [hasZTransform1DOn_iff_mv, preimage_fin1_add]
  have hmv := hasZTransformOn_opDiscreteConv ((hasZTransform1DOn_iff_mv D' Ω G).1 hG)
    ((hasZTransform1DOn_iff_mv D'' Ω f).1 hf)
  have hcongr : (fun k ↦ opDiscreteConv1D D' D'' G f (k 0)) =
      opDiscreteConv ((fun m : Fin 1 → ℤ ↦ m 0) ⁻¹' D') ((fun m : Fin 1 → ℤ ↦ m 0) ⁻¹' D'')
        (fun m ↦ G (m 0)) (fun m ↦ f (m 0)) :=
    funext (opDiscreteConv1D_eq_mv D' D'' G f)
  rwa [hcongr]

/-- Operator-vector 1D $Z$-transform convolution theorem in a barrelled SCLCS. -/
theorem zTransform1D_opDiscreteConv1D {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] [BarrelledSpace ℂ X]
    {D' D'' : Set ℤ} {Ω : Set ℂ} {G : ℤ → (X →L[ℂ] X)} {f : ℤ → X}
    (hG : HasZTransform1DOn D' Ω G) (hf : HasZTransform1DOn D'' Ω f) {z : ℂ} (hz : z ∈ Ω) :
    zTransform1D (D' + D'') (opDiscreteConv1D D' D'' G f) z =
      zTransform1D D' (fun k ↦ G k (zTransform1D D'' f z)) z := by
  have hmv := zTransform_opDiscreteConv ((hasZTransform1DOn_iff_mv D' Ω G).1 hG)
    ((hasZTransform1DOn_iff_mv D'' Ω f).1 hf) (z := fun _ ↦ z) hz
  rw [← preimage_fin1_add] at hmv
  have hcongr : (fun k ↦ opDiscreteConv1D D' D'' G f (k 0)) =
      opDiscreteConv ((fun m : Fin 1 → ℤ ↦ m 0) ⁻¹' D') ((fun m : Fin 1 → ℤ ↦ m 0) ⁻¹' D'')
        (fun m ↦ G (m 0)) (fun m ↦ f (m 0)) :=
    funext (opDiscreteConv1D_eq_mv D' D'' G f)
  rw [zTransform1D_eq_zTransform, zTransform1D_eq_zTransform, zTransform1D_eq_zTransform, hcongr]
  exact hmv

end OperatorConvolutionTransforms

end Papers.arxiv_2602_13381
